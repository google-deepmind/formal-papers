/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceHardy

import Mathlib.MeasureTheory.Function.Holder

/-!
# Symmetric Integration-by-Parts Duality on the Dirichlet Domain

This module establishes the symmetric `|α| = m + m` integration-by-parts duality identity on
`dirichletDomainSubmodule` for arbitrary open sets `Ω ⊆ ℝ^N`, and specializes it to constant
top-order elliptic operators `L_0 + μ^{2m} I` on the upper half-space `halfSpaceOpen d`.

## Main declarations

* `HigherOrderElliptic.integral_weakMultiDeriv_dirichlet_symm`: for conjugate exponents `p, q`,
  `|α| = 2m`, `u ∈ dirichletDomainSubmodule volume Ω p m`, and
  `ϕ ∈ dirichletDomainSubmodule volume Ω q m`,
  `∫_Ω u · D^α ϕ = ∫_Ω D^α u · ϕ`.
* `HigherOrderElliptic.integral_ellipticOpLpL_dirichlet_halfSpace_symm`: symmetric duality on
  `halfSpaceOpen d` for `(L_0 + μ^{2m} I)`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

private lemma exists_multiIndex_split {N : ℕ} (α : MultiIndex N) :
    ∀ k : ℕ, k ≤ MultiIndex.degree α →
      ∃ α₁ α₂ : MultiIndex N, α = α₁ + α₂ ∧ MultiIndex.degree α₁ = k := by
  intro k; induction k with
  | zero => intro _; exact ⟨0, α, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨β₁, β₂, hsum, hdeg1⟩ := ih (Nat.le_of_succ_le hk)
    have hdeg2 : 0 < MultiIndex.degree β₂ := by
      have := congrArg MultiIndex.degree hsum; rw [MultiIndex.degree_add] at this; omega
    have hex : ∃ i : Fin N, 0 < β₂ i := by
      by_contra hall; push Not at hall
      have : MultiIndex.degree β₂ = 0 := by
        rw [MultiIndex.degree_def]
        exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨β₁ + Pi.single i 1, Function.update β₂ i (β₂ i - 1), ?_, ?_⟩
    · ext j; rw [hsum]; by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, Function.update_of_ne hj, add_zero]
    · simp only [MultiIndex.degree_add, MultiIndex.degree_single, hdeg1]

private lemma integrable_mul_lp_holder {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (f : Lp ℂ p μ) (g : Lp ℂ q μ) :
    Integrable (fun x ↦ (f : E → ℂ) x * (g : E → ℂ) x) μ := by
  let hB := (ContinuousLinearMap.mul ℂ ℂ).holder (r := 1) f g
  have h1 : MemLp (fun x ↦ (f : E → ℂ) x * (g : E → ℂ) x) 1 μ := by
    refine (Lp.memLp hB).ae_eq ?_
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) f g] with x hx
    simpa [hB] using hx
  exact memLp_one_iff_integrable.1 h1

private lemma continuous_integral_mul_lp_left {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (g : Lp ℂ q μ) :
    Continuous (fun f : Lp ℂ p μ ↦ ∫ x, (f : E → ℂ) x * (g : E → ℂ) x ∂μ) := by
  let L : Lp ℂ p μ →L[ℂ] Lp ℂ 1 μ :=
    ((ContinuousLinearMap.mul ℂ ℂ).holderL μ p q 1).flip g
  have heq : (fun f : Lp ℂ p μ ↦ ∫ x, (f : E → ℂ) x * (g : E → ℂ) x ∂μ) =
      (fun h : Lp ℂ 1 μ ↦ ∫ x, (h : E → ℂ) x ∂μ) ∘ L := funext fun f ↦
    integral_congr_ae <| ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) f g).mono
      fun _ hx ↦ by simpa [L] using hx.symm
  have hcont_int : Continuous (fun h : Lp ℂ 1 μ ↦ ∫ x, (h : E → ℂ) x ∂μ) := by
    rw [Metric.continuous_iff]
    intro h ε hε
    refine ⟨ε, hε, fun h' hh' ↦ ?_⟩
    rw [dist_eq_norm] at hh' ⊢
    have hsub_eq : ∫ x, ((h' : E → ℂ) x - (h : E → ℂ) x) ∂μ =
        ∫ x, ((h' - h : Lp ℂ 1 μ) : E → ℂ) x ∂μ :=
      integral_congr_ae ((Lp.coeFn_sub h' h).mono fun _ hx ↦ hx.symm)
    calc ‖(∫ x, (h' : E → ℂ) x ∂μ) - ∫ x, (h : E → ℂ) x ∂μ‖
        = ‖∫ x, ((h' : E → ℂ) x - (h : E → ℂ) x) ∂μ‖ := by
          rw [integral_sub (L1.integrable_coeFn h') (L1.integrable_coeFn h)]
      _ = ‖∫ x, ((h' - h : Lp ℂ 1 μ) : E → ℂ) x ∂μ‖ := by rw [hsub_eq]
      _ ≤ ∫ x, ‖((h' - h : Lp ℂ 1 μ) : E → ℂ) x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ‖h' - h‖ := (L1.norm_eq_integral_norm (h' - h)).symm
      _ < ε := hh'
  rw [heq]
  exact hcont_int.comp L.continuous

private lemma toLp_weakMultiDerivL_eq {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp volume Ω p k) :
    ComplexWkp.toLp (weakMultiDerivL α hα u) = weakMultiDeriv α hα u := by
  have h := weakMultiDeriv_add_index 0 α (by simpa using hα) hα (by simp) u
  rw [weakMultiDeriv_zero] at h
  simpa using h.symm

private lemma integral_toLp_mul_weakMultiDeriv_of_mem_wkp0 {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (β : MultiIndex N) (hβ : MultiIndex.degree β ≤ m)
    {w : ComplexWkp volume Ω p m} (hw : w ∈ complexWkp0Submodule volume Ω p m)
    (v : ComplexWkp volume Ω q m) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) x *
          (weakMultiDeriv β hβ v : EuclideanSpace ℝ (Fin N) → ℂ) x =
      (-1 : ℂ) ^ MultiIndex.degree β *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (weakMultiDeriv β hβ w : EuclideanSpace ℝ (Fin N) → ℂ) x *
            (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  let S : Set (ComplexWkp volume Ω p m) :=
    {u | ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin N) → ℂ) x *
            (weakMultiDeriv β hβ v : EuclideanSpace ℝ (Fin N) → ℂ) x =
        (-1 : ℂ) ^ MultiIndex.degree β *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            (weakMultiDeriv β hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x *
              (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ) x}
  have hS_closed : IsClosed S := isClosed_eq
    ((continuous_integral_mul_lp_left (weakMultiDeriv β hβ v)).comp ComplexWkp.toLp.continuous)
    (continuous_const.mul
      ((continuous_integral_mul_lp_left (ComplexWkp.toLp v)).comp (weakMultiDeriv β hβ).continuous))
  have hS_range : Set.range (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := Ω) (p := p) m) ⊆
      S := by
    rintro _ ⟨ψ, rfl⟩
    have hto := ComplexWkp.toLp_ofComplexTestFunction_ae (μ := volume) (Ω := Ω) (p := p) m ψ
    have hwd := weakMultiDeriv_contDiff_compat β hβ
      (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := Ω) (p := p) m ψ)
      (ψ.contDiff.of_le (by simp)).contDiffOn hto
    have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (ComplexWkp.toLp (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := Ω) (p := p) m ψ) :
            EuclideanSpace ℝ (Fin N) → ℂ) x *
            (weakMultiDeriv β hβ v : EuclideanSpace ℝ (Fin N) → ℂ) x =
        ∫ x, (weakMultiDeriv β hβ v : EuclideanSpace ℝ (Fin N) → ℂ) x * (ψ x) := by
      rw [integral_congr_ae (hto.mono fun x hx ↦ by rw [hx, mul_comm]),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (ψ.tsupport_subset hmem), mul_zero]
    have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (weakMultiDeriv β hβ
            (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := Ω) (p := p) m ψ) :
            EuclideanSpace ℝ (Fin N) → ℂ) x *
            (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ) x =
        ∫ x, (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ) x *
          coordMultiDeriv β (ψ : _ → ℂ) x := by
      rw [integral_congr_ae (hwd.mono fun x hx ↦ by rw [hx, mul_comm]),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hzero : coordMultiDeriv β (ψ : _ → ℂ) x = 0 := by
        rw [← coe_coordMultiDerivTest]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦
          hx ((coordMultiDerivTest β ψ).tsupport_subset hmem)
      rw [hzero, mul_zero]
    change _ = _
    rw [hlhs, hrhs, weakMultiDeriv_ibp β hβ v ψ, ← mul_assoc, ← mul_pow]
    simp
  have hmem : w ∈ closure (Set.range (ComplexWkp.ofComplexTestFunction
      (μ := volume) (Ω := Ω) (p := p) m)) := by
    rw [← complexWkp0Submodule_eq_closure_range]; exact hw
  exact closure_minimal hS_range hS_closed hmem

/-- Symmetric `|α| = m + m` integration-by-parts duality on `dirichletDomainSubmodule` for any
open set `Ω ⊆ ℝ^N` and conjugate exponents `p, q`. -/
theorem integral_weakMultiDeriv_dirichlet_symm {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (α : MultiIndex N) (hα : MultiIndex.degree α = 2 * m)
    (u : dirichletDomainSubmodule volume Ω p m)
    (ϕ : dirichletDomainSubmodule volume Ω q m) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (ComplexWkp.toLp u.val : EuclideanSpace ℝ (Fin N) → ℂ) x *
          (weakMultiDeriv α hα.le ϕ.val : EuclideanSpace ℝ (Fin N) → ℂ) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (weakMultiDeriv α hα.le u.val : EuclideanSpace ℝ (Fin N) → ℂ) x *
          (ComplexWkp.toLp ϕ.val : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  obtain ⟨α₁, α₂, hsum, hdeg1⟩ := exists_multiIndex_split α m (by omega)
  have hdeg2 : MultiIndex.degree α₂ = m := by
    have := congrArg MultiIndex.degree hsum; rw [MultiIndex.degree_add] at this; omega
  have hα₁_le : MultiIndex.degree α₁ ≤ m := hdeg1.le
  have hα₂_le : MultiIndex.degree α₂ ≤ m := hdeg2.le
  have hα₂_2m : MultiIndex.degree α₂ ≤ 2 * m := by omega
  have hα₁_2m : MultiIndex.degree α₁ ≤ 2 * m := by omega
  have hsub2 : 2 * m - MultiIndex.degree α₂ = m := by omega
  have hsub1 : 2 * m - MultiIndex.degree α₁ = m := by omega
  let vϕ : ComplexWkp volume Ω q m :=
    ComplexWkp.castOrder hsub2 (weakMultiDerivL α₂ hα₂_2m ϕ.val)
  have hvϕ_d : weakMultiDeriv α₁ hα₁_le vϕ = weakMultiDeriv α hα.le ϕ.val := by
    have h1 := weakMultiDeriv_add_index α₁ α₂ (hsum ▸ hα.le) hα₂_2m (by omega) ϕ.val
    have h2 : weakMultiDeriv α₁ hα₁_le vϕ =
        weakMultiDeriv α₁ (by omega) (weakMultiDerivL α₂ hα₂_2m ϕ.val) := by
      symm; rw [weakMultiDeriv_eq_iff_integral]; intro ψ
      have := weakMultiDeriv_ibp_real α₁ (by omega) (weakMultiDerivL α₂ hα₂_2m ϕ.val) ψ
      rw [← ComplexWkp.toLp_castOrder hsub2] at this; exact this
    rw [h2, ← h1]; subst hsum; rfl
  let u_m := ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left m two_pos) u.val
  have hu_m : u_m ∈ complexWkp0Submodule volume Ω p m :=
    (hasZeroDirichletTraceM_def _ _ _).1 (mem_dirichletDomainSubmodule_iff.1 u.property)
  have hstep1 := integral_toLp_mul_weakMultiDeriv_of_mem_wkp0 α₁ hα₁_le hu_m vϕ
  rw [ComplexWkp.toLp_lowerOrderLe, hvϕ_d, weakMultiDeriv_lowerOrder,
    ComplexWkp.toLp_castOrder, toLp_weakMultiDerivL_eq] at hstep1
  let vu : ComplexWkp volume Ω p m :=
    ComplexWkp.castOrder hsub1 (weakMultiDerivL α₁ hα₁_2m u.val)
  have hvu_d : weakMultiDeriv α₂ hα₂_le vu = weakMultiDeriv α hα.le u.val := by
    have hsum' : α = α₂ + α₁ := by rw [hsum, add_comm]
    have h1 := weakMultiDeriv_add_index α₂ α₁ (hsum' ▸ hα.le) hα₁_2m (by omega) u.val
    have h2 : weakMultiDeriv α₂ hα₂_le vu =
        weakMultiDeriv α₂ (by omega) (weakMultiDerivL α₁ hα₁_2m u.val) := by
      symm; rw [weakMultiDeriv_eq_iff_integral]; intro ψ
      have := weakMultiDeriv_ibp_real α₂ (by omega) (weakMultiDerivL α₁ hα₁_2m u.val) ψ
      rw [← ComplexWkp.toLp_castOrder hsub1] at this; exact this
    rw [h2, ← h1]; subst hsum'; rfl
  let ϕ_m := ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left m two_pos) ϕ.val
  have hϕ_m : ϕ_m ∈ complexWkp0Submodule volume Ω q m :=
    (hasZeroDirichletTraceM_def _ _ _).1 (mem_dirichletDomainSubmodule_iff.1 ϕ.property)
  have hqp : q.HolderConjugate p := hpq.symm
  have hstep2 :=
    @integral_toLp_mul_weakMultiDeriv_of_mem_wkp0 N m Ω q p _ _ hqp α₂ hα₂_le _ hϕ_m vu
  rw [ComplexWkp.toLp_lowerOrderLe, hvu_d, weakMultiDeriv_lowerOrder,
    ComplexWkp.toLp_castOrder, toLp_weakMultiDerivL_eq] at hstep2
  have hcomm1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (weakMultiDeriv α hα.le u.val : EuclideanSpace ℝ (Fin N) → ℂ) x *
          (ComplexWkp.toLp ϕ.val : EuclideanSpace ℝ (Fin N) → ℂ) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (ComplexWkp.toLp ϕ.val : EuclideanSpace ℝ (Fin N) → ℂ) x *
          (weakMultiDeriv α hα.le u.val : EuclideanSpace ℝ (Fin N) → ℂ) x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hcomm2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (weakMultiDeriv α₁ (hα₁_le.trans (Nat.le_mul_of_pos_left m two_pos)) u.val :
          EuclideanSpace ℝ (Fin N) → ℂ) x *
          (weakMultiDeriv α₂ hα₂_2m ϕ.val : EuclideanSpace ℝ (Fin N) → ℂ) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (weakMultiDeriv α₂ (hα₂_le.trans (Nat.le_mul_of_pos_left m two_pos)) ϕ.val :
          EuclideanSpace ℝ (Fin N) → ℂ) x *
          (weakMultiDeriv α₁ hα₁_2m u.val : EuclideanSpace ℝ (Fin N) → ℂ) x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hstep1, hcomm1, hstep2]
  exact congrArg₂ (· * ·) (by rw [hdeg1, hdeg2]) hcomm2

private lemma integral_finset_sum_aux {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (F : ι → E → ℂ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, (∑ i ∈ s, F i x) ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
      have : ∀ t : Finset ι, (∀ i ∈ t, Integrable (F i) μ) →
          Integrable (fun x ↦ ∑ i ∈ t, F i x) μ := by
        intro t; induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert b t hb iht =>
          intro ht
          have hadd := (ht b (Finset.mem_insert_self b t)).add
            (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
          have hfn : (fun x ↦ ∑ i ∈ insert b t, F i x) =
              F b + (fun x ↦ ∑ i ∈ t, F i x) := funext fun x ↦ Finset.sum_insert hb
          rw [hfn]; exact hadd
      exact this s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hstep := integral_add (hF a (Finset.mem_insert_self a s)) hsum
    simpa [Finset.sum_insert ha, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)] using hstep

private lemma integral_lp_mul_ellipticOpLpL_add_smul {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ≥0∞}
    [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (c : MultiIndex N → ℂ)
    (a_const : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_eq : ∀ α : MultiIndex N,
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_q : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (μ : ℝ) (f : Lp ℂ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (ϕ : ComplexWkp volume Ω q (2 * m)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (f : EuclideanSpace ℝ (Fin N) → ℂ) x *
          ((ellipticOpLpL Ω q m a_const ha_q ϕ + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ϕ :
            Lp ℂ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
            EuclideanSpace ℝ (Fin N) → ℂ) x =
      ((-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        (if MultiIndex.degree α.val = 2 * m then c α.val else 0) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            (f : EuclideanSpace ℝ (Fin N) → ℂ) x *
              (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) ϕ :
                EuclideanSpace ℝ (Fin N) → ℂ) x) +
      (μ : ℂ) ^ (2 * m) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (f : EuclideanSpace ℝ (Fin N) → ℂ) x *
            (ComplexWkp.toLp ϕ : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h1 : ∀ᵐ x ∂ν, (f : _ → ℂ) x *
      ((ellipticOpLpL Ω q m a_const ha_q ϕ + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ϕ :
        Lp ℂ q ν) : _ → ℂ) x =
      (f : _ → ℂ) x * (ellipticOpLpL Ω q m a_const ha_q ϕ : _ → ℂ) x +
        (μ : ℂ) ^ (2 * m) * ((f : _ → ℂ) x * (ComplexWkp.toLp ϕ : _ → ℂ) x) := by
    filter_upwards [Lp.coeFn_add (ellipticOpLpL Ω q m a_const ha_q ϕ)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ϕ),
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp ϕ)] with x ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : ∀ᵐ x ∂ν, (f : _ → ℂ) x * (ellipticOpLpL Ω q m a_const ha_q ϕ : _ → ℂ) x =
      (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        (if MultiIndex.degree α.val = 2 * m then c α.val else 0) *
          ((f : _ → ℂ) x * (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) ϕ : _ →
              ℂ) x) := by
    filter_upwards [coeFn_ellipticOpLpL_ae Ω q m a_const ha_q ϕ] with x hop
    rw [hop, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [ha_eq α.val]; ring
  have hint_l : ∀ α ∈ (multiIndicesLe N (2 * m)).attach,
      Integrable (fun x ↦ (if MultiIndex.degree α.val = 2 * m then c α.val else 0) *
        ((f : _ → ℂ) x * (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) ϕ : _ → ℂ) x)) ν :=
    fun α _ ↦
      (integrable_mul_lp_holder f (weakMultiDeriv α.val
          (mem_multiIndicesLe.1 α.property) ϕ)).const_mul _
  rw [integral_congr_ae h1,
    integral_add (integrable_mul_lp_holder f (ellipticOpLpL Ω q m a_const ha_q ϕ))
      ((integrable_mul_lp_holder f (ComplexWkp.toLp ϕ)).const_mul _),
    integral_const_mul, integral_congr_ae h2, integral_const_mul,
    integral_finset_sum_aux _ _ hint_l]
  refine congrArg₂ ((· + ·) : ℂ → ℂ → ℂ) ?_ rfl
  exact congrArg ((-1 : ℂ) ^ m * ·) (Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _)

/-- Symmetric integration-by-parts duality on `halfSpaceOpen d` for the constant top-order
elliptic operator `L_0 + μ^{2m} I` acting on `dirichletDomainSubmodule`. -/
theorem integral_ellipticOpLpL_dirichlet_halfSpace_symm {d m : ℕ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (c : MultiIndex (d + 1) → ℂ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_p : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (ha_q : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (μ : ℝ)
    (u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m)
    (ϕ : dirichletDomainSubmodule volume (halfSpaceOpen d) q m) :
    ∫ x in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (ComplexWkp.toLp u.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x *
          ((ellipticOpLpL (halfSpaceOpen d) q m a_const ha_q ϕ.val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ϕ.val :
              Lp ℂ q
                (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
            EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x =
      ∫ x in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ((ellipticOpLpL (halfSpaceOpen d) p m a_const ha_p u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val :
            Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
          EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x *
          (ComplexWkp.toLp ϕ.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x := by
  have hqp : q.HolderConjugate p := hpq.symm
  rw [integral_lp_mul_ellipticOpLpL_add_smul c a_const ha_eq ha_q μ (ComplexWkp.toLp u.val) ϕ.val]
  have hrhs_comm :
      ∫ x in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          ((ellipticOpLpL (halfSpaceOpen d) p m a_const ha_p u.val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val :
              Lp ℂ p
                (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
            EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x *
            (ComplexWkp.toLp ϕ.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x =
        ∫ x in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          (ComplexWkp.toLp ϕ.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x *
            ((ellipticOpLpL (halfSpaceOpen d) p m a_const ha_p u.val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val :
                Lp ℂ p
                  (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
              EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hrhs_comm,
    @integral_lp_mul_ellipticOpLpL_add_smul (d + 1) m (halfSpaceOpen d) q p _ hqp
      c a_const ha_eq ha_p μ (ComplexWkp.toLp ϕ.val) u.val]
  refine congrArg₂ ((· + ·) : ℂ → ℂ → ℂ) ?_ ?_
  · refine congrArg ((-1 : ℂ) ^ m * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    by_cases hdeg : MultiIndex.degree α.val = 2 * m
    · simp only [hdeg, ↓reduceIte]
      refine congrArg (c α.val * ·) ?_
      rw [integral_weakMultiDeriv_dirichlet_symm α.val hdeg u ϕ]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    · simp [hdeg]
  · exact congrArg ((μ : ℂ) ^ (2 * m) * ·)
      (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

end HigherOrderElliptic

end
