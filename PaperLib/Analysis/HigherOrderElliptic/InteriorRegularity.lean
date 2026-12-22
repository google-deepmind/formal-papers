/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.WholeSpacePerturbation

import PaperLib.Analysis.HigherOrderElliptic.InteriorCommutator
import PaperLib.Analysis.HigherOrderElliptic.SobolevEmbeddings
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Interior `L^p` Elliptic Regularity for Higher-Order Strongly Elliptic Operators

This module establishes Agmon's interior `L^p` elliptic regularity theorem unconditionally under
standard Lean axioms on `EuclideanSpace ℝ (Fin N)`:

1. Cutoff commutator representation and the `+1` local Sobolev regularity step
   `memComplexWkpLoc_succ_of_distributional` (`0 ≤ k < 2m`) combining the local weak Leibniz rule,
   coefficient freezing, and finite-cover Sobolev gluing from `InteriorCommutator` with the
   whole-space variable-coefficient regularity upgrade from `WholeSpacePerturbation`.
2. Equal-exponent interior regularity `memComplexWkpLoc_of_distributional_same_exp` (`k = 0` to
   `k = 2m`) by induction on the Sobolev order.
3. Sobolev exponent bootstrap (`q → p`) yielding the unconditional proof
   `agmon_interior_lp_regularity_proof` of Agmon's interior `L^p` regularity theorem.

## Main declarations

* `HigherOrderElliptic.memComplexWkpLoc_succ_of_distributional`
* `HigherOrderElliptic.memComplexWkpLoc_of_distributional_same_exp`
* `HigherOrderElliptic.agmon_interior_lp_regularity_proof`

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### 1. Local Cutoff and Integrability Helpers -/

section Helpers

private lemma degree_le_of_le {N : ℕ} {α β : MultiIndex N} (h : α ≤ β) :
    MultiIndex.degree α ≤ MultiIndex.degree β :=
  Finset.sum_le_sum fun i _ ↦ h i

private lemma degree_lt_of_mem_erase_iicFinset {N : ℕ} {β γ : MultiIndex N}
    (hγ : γ ∈ (MultiIndex.iicFinset β).erase β) :
    MultiIndex.degree γ < MultiIndex.degree β := by
  have hne : γ ≠ β := (Finset.mem_erase.1 hγ).1
  have hle : γ ≤ β := MultiIndex.mem_iicFinset_iff.1 (Finset.mem_erase.1 hγ).2
  refine lt_of_le_of_ne (degree_le_of_le hle) fun hdeg ↦ hne ?_
  have h0 : β - γ = 0 := MultiIndex.eq_zero_of_degree_eq_zero
    (by rw [MultiIndex.degree_sub hle]; omega)
  ext i
  have hi : (β - γ) i = 0 := congrFun h0 i
  have hgi : γ i ≤ β i := hle i
  simp only [Pi.sub_apply] at hi
  omega

private lemma tsupport_coordMultiDeriv_subset {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : MultiIndex N) (f : Euc N → F) :
    tsupport (coordMultiDeriv α f) ⊆ tsupport f := by
  rw [coordMultiDeriv_def]
  have aux : ∀ l : List (Fin N), tsupport (TauCeti.coordinateDeriv l f) ⊆ tsupport f := by
    intro l
    induction l with
    | nil => rw [TauCeti.coordinateDeriv_nil]
    | cons j js ih =>
      have hcons : TauCeti.coordinateDeriv (j :: js) f =
          fun x ↦ fderiv ℝ (TauCeti.coordinateDeriv js f) x (EuclideanSpace.single j 1) :=
        funext (TauCeti.coordinateDeriv_cons j js f)
      rw [hcons]
      exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans ih
  exact aux (multiIndexCoordList α)

private lemma contDiff_of_contDiffOn_tsupport_subset {N d : ℕ} {Ω : Opens (Euc N)}
    {f : Euc N → ℂ} (hf : ContDiffOn ℝ d f Ω) (hsupp : tsupport f ⊆ (Ω : Set (Euc N))) :
    ContDiff ℝ d f := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set (Euc N))
  · exact hf.contDiffAt (Ω.isOpen.mem_nhds hx)
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (hsupp hm)
    exact contDiffAt_const.congr_of_eventuallyEq h0

private lemma memLp_cutoff_mul_of_memLp_restrict {N : ℕ} {Ω : Opens (Euc N)} {p : ℝ≥0∞}
    {η : Euc N → ℝ} (hη_cont : Continuous η) (hη_bd : ∀ x, |η x| ≤ 1)
    (hη_sub : tsupport η ⊆ (Ω : Set (Euc N)))
    {g : Euc N → ℂ} (hg : MemLp g p (volume.restrict (Ω : Set (Euc N)))) :
    MemLp (fun x ↦ (η x : ℂ) * g x) p volume := by
  have hind : (fun x ↦ (η x : ℂ) * g x) =
      (Ω : Set (Euc N)).indicator (fun x ↦ (η x : ℂ) * g x) := by
    funext x
    by_cases hx : x ∈ (Ω : Set (Euc N))
    · simp [Set.indicator_of_mem hx]
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_sub hm)
      simp [Set.indicator_of_notMem hx, h0]
  rw [hind, memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  have hη_aesm : AEStronglyMeasurable (fun x ↦ (η x : ℂ)) (volume.restrict (Ω : Set (Euc N))) :=
    (Complex.continuous_ofReal.comp hη_cont).aestronglyMeasurable
  exact hg.norm.mono' (hη_aesm.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη_bd x))

private lemma integrable_sum_finset {N : ℕ} {ι : Type} (s : Finset ι)
    (F : ι → Euc N → ℂ) (hF : ∀ i ∈ s, Integrable (F i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {N : ℕ} {ι : Type} (s : Finset ι)
    (F : ι → Euc N → ℂ) (hF : ∀ i ∈ s, Integrable (F i) volume) :
    ∫ x, (∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
        funext fun x ↦ Finset.sum_insert ha,
      integral_add (hF a (Finset.mem_insert_self a s))
        (integrable_sum_finset s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_u_mul_cont_compactSupport {N : ℕ} {Ω : Opens (Euc N)}
    {u ϕ : Euc N → ℂ} (hu : LocallyIntegrableOn u Ω volume)
    (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    (hϕ_sub : tsupport ϕ ⊆ (Ω : Set (Euc N))) :
    Integrable (fun x ↦ u x * ϕ x) volume := by
  have hint_on : IntegrableOn (fun x ↦ u x * ϕ x) (tsupport ϕ) volume := by
    have hu_int : IntegrableOn u (tsupport ϕ) volume :=
      (hu.mono_set hϕ_sub).integrableOn_isCompact hϕ_supp.isCompact
    obtain ⟨C, hC⟩ := hϕ_cont.norm.bddAbove_range_of_hasCompactSupport hϕ_supp.norm
    have hmul : (fun x ↦ u x * ϕ x) = fun x ↦ ϕ x • u x :=
      funext fun x ↦ by rw [smul_eq_mul, mul_comm]
    rw [hmul]
    exact hu_int.bdd_smul (max 0 C) hϕ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hC ⟨x, rfl⟩).trans (le_max_right 0 C))
  have hind : (fun x ↦ u x * ϕ x) = (tsupport ϕ).indicator (fun x ↦ u x * ϕ x) := by
    funext x
    by_cases hx : x ∈ tsupport ϕ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  rw [hind, integrable_indicator_iff (isClosed_tsupport ϕ).measurableSet]
  exact hint_on

end Helpers

/-! ### 2. Cutoff Commutator Representation and `+1` Local Regularity Step -/

section LocalRegularityStep

private lemma integrable_lp_mul_test {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (g : Lp ℂ r (volume : Measure (Euc N))) (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    Integrable (fun x ↦ (g : Euc N → ℂ) x * ψ x) volume := by
  have hg1 : IntegrableOn (g : Euc N → ℂ) (tsupport (ψ : Euc N → ℂ)) volume := by
    have : IsFiniteMeasure (volume.restrict (tsupport (ψ : Euc N → ℂ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact ψ.hasCompactSupport.isCompact.measure_lt_top⟩
    exact memLp_one_iff_integrable.1 (((Lp.memLp g).restrict _).mono_exponent Fact.out)
  obtain ⟨C, hC⟩ := ψ.contDiff.continuous.norm.bddAbove_range_of_hasCompactSupport
    ψ.hasCompactSupport.norm
  have hint_on : IntegrableOn (fun x ↦ (g : Euc N → ℂ) x * ψ x)
      (tsupport (ψ : Euc N → ℂ)) volume := by
    have hmul : (fun x ↦ (g : Euc N → ℂ) x * ψ x) = fun x ↦ ψ x • (g : Euc N → ℂ) x :=
      funext fun x ↦ by rw [smul_eq_mul, mul_comm]
    rw [hmul]
    exact hg1.bdd_smul (max 0 C) ψ.contDiff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hC ⟨x, rfl⟩).trans (le_max_right 0 C))
  have hind : (fun x ↦ (g : Euc N → ℂ) x * ψ x) =
      (tsupport (ψ : Euc N → ℂ)).indicator (fun x ↦ (g : Euc N → ℂ) x * ψ x) := by
    funext x
    by_cases hx : x ∈ tsupport (ψ : Euc N → ℂ)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  rw [hind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
  exact hint_on

private lemma integral_lp_add_mul_test {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (g₁ g₂ : Lp ℂ r (volume : Measure (Euc N))) (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    ∫ x, ((g₁ + g₂ : Lp ℂ r volume) : Euc N → ℂ) x * ψ x =
      (∫ x, (g₁ : Euc N → ℂ) x * ψ x) + ∫ x, (g₂ : Euc N → ℂ) x * ψ x := by
  rw [← integral_add (integrable_lp_mul_test g₁ ψ) (integrable_lp_mul_test g₂ ψ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
  simp only [hx, Pi.add_apply, add_mul]

private lemma integral_lp_smul_mul_test {N : ℕ} {r : ℝ≥0∞}
    (c : ℂ) (g : Lp ℂ r (volume : Measure (Euc N))) (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    ∫ x, ((c • g : Lp ℂ r volume) : Euc N → ℂ) x * ψ x =
      c * ∫ x, (g : Euc N → ℂ) x * ψ x := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c g] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma integral_lp_zero_mul_test {N : ℕ} {r : ℝ≥0∞}
    (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    ∫ x, ((0 : Lp ℂ r (volume : Measure (Euc N))) : Euc N → ℂ) x * ψ x = 0 := by
  have h0 : (fun x ↦ ((0 : Lp ℂ r (volume : Measure (Euc N))) : Euc N → ℂ) x * ψ x) =ᵐ[volume]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [Lp.coeFn_zero ℂ r (volume : Measure (Euc N))] with x hx
    rw [hx]; simp
  rw [integral_congr_ae h0, integral_zero]

private lemma integral_lp_sum_mul_test {N : ℕ} {ι : Type} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (s : Finset ι) (F : ι → Lp ℂ r (volume : Measure (Euc N))) (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    ∫ x, ((∑ i ∈ s, F i : Lp ℂ r volume) : Euc N → ℂ) x * ψ x =
      ∑ i ∈ s, ∫ x, (F i : Euc N → ℂ) x * ψ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_lp_zero_mul_test]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_lp_add_mul_test, ih, Finset.sum_insert ha]

private lemma memLp_mul_cont_compactSupport_of_memLp_restrict {N : ℕ} {Ω : Opens (Euc N)}
    {r : ℝ≥0∞} {f ϕ : Euc N → ℂ} (hf : MemLp f r (volume.restrict (Ω : Set (Euc N))))
    (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    (hϕ_sub : tsupport ϕ ⊆ (Ω : Set (Euc N))) :
    MemLp (fun x ↦ f x * ϕ x) r volume := by
  have hind : (fun x ↦ f x * ϕ x) = (Ω : Set (Euc N)).indicator (fun x ↦ f x * ϕ x) := by
    funext x
    by_cases hx : x ∈ (Ω : Set (Euc N))
    · simp [Set.indicator_of_mem hx]
    · have h0 : ϕ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hϕ_sub hm)
      simp [Set.indicator_of_notMem hx, h0]
  rw [hind, memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  obtain ⟨C, hC⟩ := hϕ_cont.norm.bddAbove_range_of_hasCompactSupport hϕ_supp.norm
  let M : ℝ := max 0 C
  have hM : 0 ≤ M := le_max_left 0 C
  refine (hf.norm.const_mul M).mono'
    (hf.aestronglyMeasurable.mul hϕ_cont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC ⟨x, rfl⟩).trans (le_max_right 0 C)) (norm_nonneg _)

/-- **Local `+1` Sobolev regularity upgrade (`0 ≤ k < 2m`).** If `u ∈ W^{k, r}_loc(G; ℂ)` solves
the strongly elliptic distributional equation `L'^* u = f ∈ L^r_loc(G; ℂ)` (`1 < r < ∞`) with
`L^∞` lower-order coefficients, continuous top-order coefficients, and `b_β ∈ C^{|β|}(G; ℂ)` for
`0 < |β| ≤ 2m`, then `u ∈ W^{k + 1, r}_loc(G; ℂ)`. -/
theorem memComplexWkpLoc_succ_of_distributional {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hk : k < 2 * m) (G : Opens (EuclideanSpace ℝ (Fin N)))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_bdd : ∀ β : MultiIndex N, MultiIndex.degree β ≤ 2 * m →
      MemLp (b β) ⊤ (volume.restrict (G : Set (EuclideanSpace ℝ (Fin N)))))
    (hb_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m →
      ContinuousOn (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hb_cd : ∀ β : MultiIndex N, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree β) (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hell : IsStronglyEllipticOn (G : Set (EuclideanSpace ℝ (Fin N))) m b)
    {u f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpLoc G r k u) (hf : MemComplexLpLoc G r f)
    (hsol : ∀ φ : 𝓓(G, ℂ),
      (∫ x, u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
        b β x * coordMultiDeriv β (φ : _ → ℂ) x)) = ∫ x, f x * φ x) :
    MemComplexWkpLoc G r (k + 1) u := by
  classical
  refine memComplexWkpLoc_of_forall_mem_exists_ball fun x₀ hx₀ ↦ ?_
  have hc : IsStronglyEllipticConst m (fun β ↦ b β x₀) := by
    rw [isStronglyEllipticConst_iff]
    obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hell
    exact ⟨lam, hlam, fun ξ ↦ by
      simpa [constPrincipalSymbol_def, principalSymbol_def] using hbound x₀ hx₀ ξ⟩
  obtain ⟨ε₀, hε₀, hws⟩ := exists_complexWkp_succ_of_distributional_wholeSpace
    (r := r) hN hm hk hr1 hr_top (fun β ↦ b β x₀) hc
  obtain ⟨_, ρ, bTilde, hρ, hcb_sub_G, hb_eq_ball, hbT_bdd, hbT_osc, hbT_cd, hbT_deriv⟩ :=
    exists_frozen_wholeSpace_coeffs G hx₀ b hb_bdd hb_cont hb_cd hell hε₀
  obtain ⟨μ, hμ1, hws_μ⟩ := hws bTilde hbT_bdd hbT_osc hbT_cd hbT_deriv
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_closedBall x₀ (ρ / 2)).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : ρ / 2 < ρ))
  have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ hχ_range (Set.mem_range_self x)
  have hχ_abs : ∀ x, |χ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hχ_mem x).1]; exact (hχ_mem x).2
  let Bρ : Opens (Euc N) := ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩
  have hBρ_cc : IsCompactlyContained Bρ G :=
    isCompactlyContained_ball ((Metric.closedBall_subset_closedBall (by linarith : ρ ≤ 2 * ρ)).trans
      hcb_sub_G)
  have hχ_sub_G : tsupport χ ⊆ (G : Set (Euc N)) := hχ_tsupp.trans hBρ_cc.le
  have hv_mem : MemLp (fun x ↦ (χ x : ℂ) * u x) r volume :=
    memLp_cutoff_mul_of_memLp_restrict (Ω := Bρ) hχ_cd.continuous hχ_abs hχ_tsupp
      (hu.memComplexLpLoc Bρ hBρ_cc)
  have hf_mem : MemLp (fun x ↦ (χ x : ℂ) * f x) r volume :=
    memLp_cutoff_mul_of_memLp_restrict (Ω := Bρ) hχ_cd.continuous hχ_abs hχ_tsupp
      (hf Bρ hBρ_cc)
  let v : Lp ℂ r (volume : Measure (Euc N)) := hv_mem.toLp _
  let fCut : Lp ℂ r (volume : Measure (Euc N)) := hf_mem.toLp _
  obtain ⟨w_Bρ, hw_Bρ⟩ := hu Bρ hBρ_cc
  let j : ℕ := 2 * m - 1 - k
  have hcomm_rep : ∀ (β : {β // β ∈ multiIndicesLe N (2 * m)})
      (γ : {γ // γ ∈ (MultiIndex.iicFinset β.val).erase β.val}),
      ∃ g : Lp ℂ r (volume : Measure (Euc N)), ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ),
        (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
          ∫ x, u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
            coordMultiDeriv γ.val (φ : Euc N → ℂ) x) =
          ∫ x, (g : Euc N → ℂ) x *
            coordMultiDeriv (splitMultiIndex γ.val j).1 (φ : Euc N → ℂ) x := by
    intro β γ
    have hβle : MultiIndex.degree β.val ≤ 2 * m := mem_multiIndicesLe.1 β.property
    have hγlt : MultiIndex.degree γ.val < MultiIndex.degree β.val :=
      degree_lt_of_mem_erase_iicFinset γ.property
    have hβpos : 0 < MultiIndex.degree β.val := Nat.pos_of_ne_zero (by omega)
    let δ : MultiIndex N := (splitMultiIndex γ.val j).1
    let γ₂ : MultiIndex N := (splitMultiIndex γ.val j).2
    have hγ₂_k : MultiIndex.degree γ₂ ≤ k := by
      have h1 := degree_splitMultiIndex_snd γ.val j
      dsimp only [γ₂, j] at h1 ⊢; omega
    have hγ₂_β : MultiIndex.degree γ₂ ≤ MultiIndex.degree β.val := by
      have h1 := degree_splitMultiIndex_snd γ.val j; dsimp only [γ₂] at h1 ⊢; omega
    let aFun : Euc N → ℂ := fun x ↦
      b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x
    have ha_cd : ContDiffOn ℝ (MultiIndex.degree γ₂) aFun G :=
      ((hb_cd β.val hβpos hβle).of_le (by norm_cast)).mul
        ((contDiff_coordMultiDeriv (Complex.ofRealCLM.contDiff.comp hχ_cd) (β.val -
          γ.val)).contDiffOn.of_le
          (WithTop.coe_le_coe.2 le_top))
    have ha_ts_Bρ : tsupport aFun ⊆ (Bρ : Set (Euc N)) :=
      (tsupport_mul_subset_right).trans
        ((tsupport_coordMultiDeriv_subset _ _).trans
          ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_tsupp))
    have ha_ts_G : tsupport aFun ⊆ (G : Set (Euc N)) := ha_ts_Bρ.trans hBρ_cc.le
    have ha_supp : HasCompactSupport aFun :=
      HasCompactSupport.of_support_subset_isCompact hχ_cpt.isCompact
        ((subset_tsupport _).trans
          ((tsupport_mul_subset_right).trans
            ((tsupport_coordMultiDeriv_subset _ _).trans
              (tsupport_comp_subset Complex.ofReal_zero χ))))
    have ha_global : ContDiff ℝ (MultiIndex.degree γ₂) aFun :=
      contDiff_of_contDiffOn_tsupport_subset ha_cd ha_ts_G
    have hterm_mem : ∀ σ : {σ // σ ∈ MultiIndex.iicFinset γ₂},
        MemLp (fun x ↦ localWeakMultiDeriv σ.val
          ((degree_le_of_le (MultiIndex.mem_iicFinset_iff.1 σ.property)).trans hγ₂_k) hu x *
          coordMultiDeriv (γ₂ - σ.val) aFun x) r volume := fun σ ↦ by
      have hσle : σ.val ≤ γ₂ := MultiIndex.mem_iicFinset_iff.1 σ.property
      have hσdeg : MultiIndex.degree σ.val ≤ MultiIndex.degree γ₂ := degree_le_of_le hσle
      have hloc_mem : MemLp (localWeakMultiDeriv σ.val (hσdeg.trans hγ₂_k) hu) r
          (volume.restrict (Bρ : Set (Euc N))) :=
        (Lp.memLp (weakMultiDeriv σ.val (hσdeg.trans hγ₂_k) w_Bρ)).ae_eq
          (localWeakMultiDeriv_ae_eq σ.val (hσdeg.trans hγ₂_k) hu hBρ_cc w_Bρ hw_Bρ).symm
      have hd_cont : Continuous (coordMultiDeriv (γ₂ - σ.val) aFun) :=
        (contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_coordMultiDeriv (k := 0) (γ₂ - σ.val)
          ha_global.contDiffAt (by rw [MultiIndex.degree_sub hσle]; omega)).continuous
      have hd_supp : HasCompactSupport (coordMultiDeriv (γ₂ - σ.val) aFun) :=
        HasCompactSupport.of_support_subset_isCompact ha_supp.isCompact
          ((subset_tsupport _).trans (tsupport_coordMultiDeriv_subset (γ₂ - σ.val) aFun))
      have hd_ts : tsupport (coordMultiDeriv (γ₂ - σ.val) aFun) ⊆ (Bρ : Set (Euc N)) :=
        (tsupport_coordMultiDeriv_subset (γ₂ - σ.val) aFun).trans ha_ts_Bρ
      exact memLp_mul_cont_compactSupport_of_memLp_restrict hloc_mem hd_cont hd_supp hd_ts
    let g : Lp ℂ r (volume : Measure (Euc N)) :=
      (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ) * (-1 : ℂ) ^ MultiIndex.degree γ₂) •
        ∑ σ ∈ (MultiIndex.iicFinset γ₂).attach,
          (γ₂.choose σ.val : ℂ) • (hterm_mem σ).toLp _
    refine ⟨g, fun φ ↦ ?_⟩
    have hsplit_φ : ∀ x : Euc N,
        coordMultiDeriv γ.val (φ : Euc N → ℂ) x =
          coordMultiDeriv γ₂ (coordMultiDeriv δ (φ : Euc N → ℂ)) x := fun x ↦ by
      have hcd_φ : ContDiffAt ℝ (MultiIndex.degree γ₂ + MultiIndex.degree δ : ℕ)
          (φ : Euc N → ℂ) x :=
        φ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
      rw [← coordMultiDeriv_add_index γ₂ δ hcd_φ, add_comm γ₂ δ, splitMultiIndex_add]
    have hrewrite : ∫ x, u x * (aFun x * coordMultiDeriv γ.val (φ : Euc N → ℂ) x) =
        ∫ x, u x * (aFun x * coordMultiDeriv γ₂ (coordMultiDeriv δ (φ : Euc N → ℂ)) x) :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hsplit_φ x])
    have hibp := integral_localWeakMultiDeriv_mul_contDiffOn_leibniz hr_top hu γ₂ hγ₂_k ha_cd
      ha_supp ha_ts_G (contDiff_coordMultiDeriv φ.contDiff δ)
    change (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
        ∫ x, u x * (aFun x * coordMultiDeriv γ.val (φ : Euc N → ℂ) x) =
      ∫ x, (g : Euc N → ℂ) x * (coordMultiDerivTest δ φ : Euc N → ℂ) x
    rw [hrewrite, hibp]
    dsimp only [g]
    rw [integral_lp_smul_mul_test, integral_lp_sum_mul_test, ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_lp_smul_mul_test]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hterm_mem σ).coeFn_toLp] with x hx
    rw [hx, coe_coordMultiDerivTest]; ring
  choose commG hcommG using hcomm_rep
  let Gfun : MultiIndex N → Lp ℂ r (volume : Measure (Euc N)) := fun δ ↦
    (if δ = 0 then fCut + ((μ : ℂ) ^ (2 * m)) • v else 0) +
      ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
        ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
          if (splitMultiIndex γ.val j).1 = δ then commG β γ else 0
  have hv_pde : ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ),
      ∫ x, (v : Euc N → ℂ) x *
          (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
              bTilde β x * coordMultiDeriv β (φ : Euc N → ℂ) x) +
            (μ : ℂ) ^ (2 * m) * φ x) =
        ∑ δ ∈ multiIndicesLe N j,
          ∫ x, (Gfun δ : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N → ℂ) x := by
    intro φ
    let χφ : 𝓓(G, ℂ) :=
      ⟨fun x ↦ (χ x : ℂ) * φ x,
        (Complex.ofRealCLM.contDiff.comp hχ_cd).mul φ.contDiff,
        (hχ_cpt.comp_left Complex.ofReal_zero).mul_right,
        (tsupport_mul_subset_left).trans
          ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_sub_G)⟩
    have hlhs_ae : ∫ x, (v : Euc N → ℂ) x *
          (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
              bTilde β x * coordMultiDeriv β (φ : Euc N → ℂ) x) +
            (μ : ℂ) ^ (2 * m) * φ x) =
        ∫ x, ((χ x : ℂ) * u x) *
          (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
              b β x * coordMultiDeriv β (φ : Euc N → ℂ) x) +
            (μ : ℂ) ^ (2 * m) * φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxt : x ∈ tsupport χ
      · have hxb : x ∈ Metric.ball x₀ ρ := hχ_tsupp hxt
        congr 1; congr 1; congr 1
        exact Finset.sum_congr rfl fun β _ ↦ by rw [hb_eq_ball β x hxb]
      · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxt
        simp [h0]
    have hleib_χφ : ∀ (β : MultiIndex N) (x : Euc N),
        (χ x : ℂ) * coordMultiDeriv β (φ : Euc N → ℂ) x =
          coordMultiDeriv β (χφ : Euc N → ℂ) x -
            ∑ γ ∈ (MultiIndex.iicFinset β).erase β,
              (β.choose γ : ℂ) * coordMultiDeriv (β - γ) (fun y ↦ (χ y : ℂ)) x *
                coordMultiDeriv γ (φ : Euc N → ℂ) x := fun β x ↦ by
      have hmul_eq : (χφ : Euc N → ℂ) = (φ : Euc N → ℂ) * (fun y ↦ (χ y : ℂ)) :=
        funext fun y ↦ mul_comm _ _
      have hcd_φ : ContDiffAt ℝ (MultiIndex.degree β) (φ : Euc N → ℂ) x :=
        φ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
      have hcd_χ : ContDiffAt ℝ (MultiIndex.degree β) (fun y ↦ (χ y : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
      have hL := coordMultiDeriv_mul_complex β hcd_φ hcd_χ
      rw [← hmul_eq] at hL
      have hsplit := Finset.add_sum_erase (MultiIndex.iicFinset β)
        (fun γ ↦ (β.choose γ : ℂ) * coordMultiDeriv γ (φ : Euc N → ℂ) x *
          coordMultiDeriv (β - γ) (fun y ↦ (χ y : ℂ)) x)
        (MultiIndex.self_mem_iicFinset β)
      have hself : (β.choose β : ℂ) * coordMultiDeriv β (φ : Euc N → ℂ) x *
          coordMultiDeriv (β - β) (fun y ↦ (χ y : ℂ)) x =
          (χ x : ℂ) * coordMultiDeriv β (φ : Euc N → ℂ) x := by
        have h0 : β - β = 0 := funext fun i ↦ Nat.sub_self (β i)
        rw [MultiIndex.choose_self, Nat.cast_one, one_mul, h0, coordMultiDeriv_zero, mul_comm]
      rw [hself] at hsplit
      rw [hL, ← hsplit]
      have hsum_comm :
          ∑ γ ∈ (MultiIndex.iicFinset β).erase β,
            (β.choose γ : ℂ) * coordMultiDeriv γ (φ : Euc N → ℂ) x *
              coordMultiDeriv (β - γ) (fun y ↦ (χ y : ℂ)) x =
          ∑ γ ∈ (MultiIndex.iicFinset β).erase β,
            (β.choose γ : ℂ) * coordMultiDeriv (β - γ) (fun y ↦ (χ y : ℂ)) x *
              coordMultiDeriv γ (φ : Euc N → ℂ) x :=
        Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hsum_comm, add_sub_cancel_right]
    have hpt_split : ∀ x : Euc N,
        ((χ x : ℂ) * u x) *
            (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
                b β x * coordMultiDeriv β (φ : Euc N → ℂ) x) +
              (μ : ℂ) ^ (2 * m) * φ x) =
          (u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
              b β x * coordMultiDeriv β (χφ : Euc N → ℂ) x) +
            (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x)) +
          ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
            ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
              (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
                (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
                  coordMultiDeriv γ.val (φ : Euc N → ℂ) x)) := fun x ↦ by
      have hsum_eq : ∑ β ∈ multiIndicesLe N (2 * m),
          ((χ x : ℂ) * u x) * ((-1 : ℂ) ^ m * (b β x * coordMultiDeriv β (φ : Euc N → ℂ) x)) =
          ∑ β ∈ multiIndicesLe N (2 * m),
            u x * ((-1 : ℂ) ^ m * (b β x * coordMultiDeriv β (χφ : Euc N → ℂ) x)) +
          ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
            ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
              (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
                (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
                  coordMultiDeriv γ.val (φ : Euc N → ℂ) x)) := by
        rw [← Finset.sum_attach (multiIndicesLe N (2 * m)),
          ← Finset.sum_attach (multiIndicesLe N (2 * m)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_attach ((MultiIndex.iicFinset β.val).erase β.val) fun γ ↦
          (- (-1 : ℂ) ^ m * (β.val.choose γ : ℂ)) *
            (u x * (b β.val x * coordMultiDeriv (β.val - γ) (fun y ↦ (χ y : ℂ)) x *
              coordMultiDeriv γ (φ : Euc N → ℂ) x))]
        have h1 := hleib_χφ β.val x
        calc ((χ x : ℂ) * u x) * ((-1 : ℂ) ^ m * (b β.val x * coordMultiDeriv β.val (φ : _ → ℂ) x))
            = u x * ((-1 : ℂ) ^ m * (b β.val x *
                ((χ x : ℂ) * coordMultiDeriv β.val (φ : _ → ℂ) x))) := by ring
          _ = u x * ((-1 : ℂ) ^ m * (b β.val x *
                (coordMultiDeriv β.val (χφ : _ → ℂ) x -
                  ∑ γ ∈ (MultiIndex.iicFinset β.val).erase β.val,
                    (β.val.choose γ : ℂ) * coordMultiDeriv (β.val - γ) (fun y ↦ (χ y : ℂ)) x *
                      coordMultiDeriv γ (φ : _ → ℂ) x))) := by rw [h1]
          _ = u x * ((-1 : ℂ) ^ m * (b β.val x * coordMultiDeriv β.val (χφ : _ → ℂ) x)) +
              ∑ γ ∈ (MultiIndex.iicFinset β.val).erase β.val,
                (- (-1 : ℂ) ^ m * (β.val.choose γ : ℂ)) *
                  (u x * (b β.val x * coordMultiDeriv (β.val - γ) (fun y ↦ (χ y : ℂ)) x *
                    coordMultiDeriv γ (φ : _ → ℂ) x)) := by
              rw [mul_sub, mul_sub, mul_sub, sub_eq_add_neg]
              congr 1
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun γ _ ↦ by ring
      calc ((χ x : ℂ) * u x) *
              (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
                  b β x * coordMultiDeriv β (φ : _ → ℂ) x) + (μ : ℂ) ^ (2 * m) * φ x)
          = (∑ β ∈ multiIndicesLe N (2 * m),
              ((χ x : ℂ) * u x) * ((-1 : ℂ) ^ m * (b β x * coordMultiDeriv β (φ : _ → ℂ) x))) +
            (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            ring
        _ = (∑ β ∈ multiIndicesLe N (2 * m),
              u x * ((-1 : ℂ) ^ m * (b β x * coordMultiDeriv β (χφ : _ → ℂ) x)) +
            ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
              ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
                (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
                  (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
                    coordMultiDeriv γ.val (φ : _ → ℂ) x))) +
            (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x) := by rw [hsum_eq]
        _ = (u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
              b β x * coordMultiDeriv β (χφ : _ → ℂ) x) +
            (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x)) +
          ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
            ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
              (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
                (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
                  coordMultiDeriv γ.val (φ : _ → ℂ) x)) := by
            have h2 : ∑ β ∈ multiIndicesLe N (2 * m),
                u x * ((-1 : ℂ) ^ m * (b β x * coordMultiDeriv β (χφ : _ → ℂ) x)) =
                u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
                  b β x * coordMultiDeriv β (χφ : _ → ℂ) x) := by
              rw [Finset.mul_sum, Finset.mul_sum]
            rw [h2]; ring
    have hint_sol : Integrable (fun x ↦ u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
        b β x * coordMultiDeriv β (χφ : Euc N → ℂ) x)) volume := by
      have hterm : ∀ β ∈ multiIndicesLe N (2 * m),
          Integrable (fun x ↦ (-1 : ℂ) ^ m * (u x * (b β x * coordMultiDeriv β (χφ : _ → ℂ) x)))
            volume := fun β hβ ↦ by
        have hts : tsupport (coordMultiDeriv β (χφ : Euc N → ℂ)) ⊆ (Bρ : Set (Euc N)) :=
          (tsupport_coordMultiDeriv_subset β _).trans
            ((tsupport_mul_subset_left).trans
              ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_tsupp))
        have hsupp : HasCompactSupport (coordMultiDeriv β (χφ : Euc N → ℂ)) :=
          HasCompactSupport.of_support_subset_isCompact hχ_cpt.isCompact
            ((subset_tsupport _).trans
              ((tsupport_coordMultiDeriv_subset β _).trans
                ((tsupport_mul_subset_left).trans
                  (tsupport_comp_subset Complex.ofReal_zero χ))))
        have hcont : Continuous (coordMultiDeriv β (χφ : Euc N → ℂ)) :=
          (contDiff_coordMultiDeriv χφ.contDiff β).continuous
        have hb_Bρ : MemLp (b β) ⊤ (volume.restrict (Bρ : Set (Euc N))) :=
          (hb_bdd β (mem_multiIndicesLe.1 hβ)).mono_measure
            (Measure.restrict_mono (SetLike.coe_subset_coe.2 hBρ_cc.le) le_rfl)
        have hu_1 : MemLp u 1 (volume.restrict (Bρ : Set (Euc N))) := by
          have : IsFiniteMeasure (volume.restrict (Bρ : Set (Euc N))) :=
            ⟨by rw [Measure.restrict_apply_univ]
                exact (measure_mono subset_closure).trans_lt hBρ_cc.1.measure_lt_top⟩
          exact (hu.memComplexLpLoc Bρ hBρ_cc).mono_exponent Fact.out
        have hbu_1 : MemLp (fun x ↦ u x * b β x) 1 (volume.restrict (Bρ : Set (Euc N))) := by
          let prod := (ContinuousLinearMap.mul ℂ ℂ).holder 1 (hb_Bρ.toLp (b β)) (hu_1.toLp u)
          refine (Lp.memLp prod).ae_eq ?_
          filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1)
              (hb_Bρ.toLp (b β)) (hu_1.toLp u),
            hb_Bρ.coeFn_toLp, hu_1.coeFn_toLp] with x h1 h2 h3
          rw [h1, ContinuousLinearMap.mul_apply', h2, h3, mul_comm]
        have hmem1 : MemLp (fun x ↦ (u x * b β x) * coordMultiDeriv β (χφ : Euc N → ℂ) x)
            1 volume :=
          memLp_mul_cont_compactSupport_of_memLp_restrict hbu_1 hcont hsupp hts
        exact ((memLp_one_iff_integrable.1 hmem1).const_mul ((-1 : ℂ) ^ m)).congr
          (.of_forall fun x ↦ by dsimp only; ring)
      exact (integrable_sum_finset _ _ hterm).congr (.of_forall fun x ↦ by
        dsimp only
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by ring)
    have hint_mu : Integrable (fun x ↦ (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x)) volume :=
      ((integrable_lp_mul_test v φ).congr (hv_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx])).const_mul _
    have hint_comm : ∀ β ∈ (multiIndicesLe N (2 * m)).attach,
        ∀ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
          Integrable (fun x ↦ (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
            (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
              coordMultiDeriv γ.val (φ : Euc N → ℂ) x))) volume := fun β _ γ _ ↦ by
      have hβle : MultiIndex.degree β.val ≤ 2 * m := mem_multiIndicesLe.1 β.property
      have hγlt : MultiIndex.degree γ.val < MultiIndex.degree β.val :=
        degree_lt_of_mem_erase_iicFinset γ.property
      have hβpos : 0 < MultiIndex.degree β.val := Nat.pos_of_ne_zero (by omega)
      have ha_cd0 : ContDiffOn ℝ (0 : ℕ)
          (fun x ↦ b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x) G :=
        ((hb_cd β.val hβpos hβle).of_le (by norm_cast; omega)).mul
          ((contDiff_coordMultiDeriv (Complex.ofRealCLM.contDiff.comp hχ_cd)
            (β.val - γ.val)).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
      have ha_ts : tsupport
          (fun x ↦ b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x) ⊆
          (G : Set (Euc N)) :=
        (tsupport_mul_subset_right).trans
          ((tsupport_coordMultiDeriv_subset _ _).trans
            ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_sub_G))
      have hcont : Continuous (fun x ↦
          b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
            coordMultiDeriv γ.val (φ : Euc N → ℂ) x) :=
        (contDiff_of_contDiffOn_tsupport_subset ha_cd0 ha_ts).continuous.mul
          (contDiff_coordMultiDeriv φ.contDiff γ.val).continuous
      have hts : tsupport (fun x ↦
          b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
            coordMultiDeriv γ.val (φ : Euc N → ℂ) x) ⊆ (G : Set (Euc N)) :=
        (tsupport_mul_subset_left).trans ha_ts
      have hsupp : HasCompactSupport (fun x ↦
          b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
            coordMultiDeriv γ.val (φ : Euc N → ℂ) x) :=
        HasCompactSupport.of_support_subset_isCompact hχ_cpt.isCompact
          ((subset_tsupport _).trans
            ((tsupport_mul_subset_left).trans
              ((tsupport_mul_subset_right).trans
                ((tsupport_coordMultiDeriv_subset _ _).trans
                  (tsupport_comp_subset Complex.ofReal_zero χ)))))
      exact (integrable_u_mul_cont_compactSupport
        (hu.memComplexLpLoc.locallyIntegrableOn Fact.out) hcont hsupp hts).const_mul _
    have hint_comm_sum : Integrable (fun x ↦ ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
        ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
          (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
            (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
              coordMultiDeriv γ.val (φ : Euc N → ℂ) x))) volume :=
      integrable_sum_finset _ _ fun β hβ ↦ integrable_sum_finset _ _ fun γ hγ ↦
        hint_comm β hβ γ hγ
    have hint_12 : Integrable (fun x ↦
        u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
            b β x * coordMultiDeriv β (χφ : Euc N → ℂ) x) +
          (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x)) volume :=
      hint_sol.add hint_mu
    rw [hlhs_ae, integral_congr_ae (.of_forall hpt_split),
      integral_add hint_12 hint_comm_sum,
      integral_add hint_sol hint_mu, hsol χφ,
      integral_sum_finset _ _ fun β hβ ↦ integrable_sum_finset _ _ fun γ hγ ↦ hint_comm β hβ γ hγ]
    have h1 : ∫ x, f x * χφ x = ∫ x, (fCut : Euc N → ℂ) x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      rw [hx]; change f x * ((χ x : ℂ) * φ x) = (χ x : ℂ) * f x * φ x; ring
    have h2 : ∫ x, (μ : ℂ) ^ (2 * m) * (((χ x : ℂ) * u x) * φ x) =
        ∫ x, (((μ : ℂ) ^ (2 * m) • v : Lp ℂ r volume) : Euc N → ℂ) x * φ x := by
      rw [integral_const_mul, integral_lp_smul_mul_test]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp] with x hx
      rw [hx]
    have h3 : ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
          ∫ x, ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
            (- (-1 : ℂ) ^ m * (β.val.choose γ.val : ℂ)) *
              (u x * (b β.val x * coordMultiDeriv (β.val - γ.val) (fun y ↦ (χ y : ℂ)) x *
                coordMultiDeriv γ.val (φ : Euc N → ℂ) x)) =
        ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
          ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
            ∫ x, (commG β γ : Euc N → ℂ) x *
              coordMultiDeriv (splitMultiIndex γ.val j).1 (φ : Euc N → ℂ) x := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [integral_sum_finset _ _ fun γ hγ ↦ hint_comm β hβ γ hγ]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [integral_const_mul, hcommG β γ φ]
    rw [h1, h2, h3]
    -- Now expand RHS and match
    have hrhs : ∑ δ ∈ multiIndicesLe N j,
        ∫ x, (Gfun δ : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N → ℂ) x =
      ((∫ x, (fCut : Euc N → ℂ) x * φ x) +
        ∫ x, (((μ : ℂ) ^ (2 * m) • v : Lp ℂ r volume) : Euc N → ℂ) x * φ x) +
      ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
        ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
          ∫ x, (commG β γ : Euc N → ℂ) x *
            coordMultiDeriv (splitMultiIndex γ.val j).1 (φ : Euc N → ℂ) x := by
      have hterm_G : ∀ δ ∈ multiIndicesLe N j,
          ∫ x, (Gfun δ : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N → ℂ) x =
            (if δ = 0 then (∫ x, (fCut : Euc N → ℂ) x * φ x) +
                ∫ x, (((μ : ℂ) ^ (2 * m) • v : Lp ℂ r volume) : Euc N → ℂ) x * φ x else 0) +
            ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
              ∑ γ ∈ ((MultiIndex.iicFinset β.val).erase β.val).attach,
                if (splitMultiIndex γ.val j).1 = δ then
                  ∫ x, (commG β γ : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N → ℂ) x
                else 0 := fun δ _ ↦ by
        change ∫ x, (Gfun δ : Euc N → ℂ) x * (coordMultiDerivTest δ φ : Euc N → ℂ) x = _
        dsimp only [Gfun]
        rw [integral_lp_add_mul_test, integral_lp_sum_mul_test]
        congr 1
        · split_ifs with hδ0
          · subst δ
            rw [integral_lp_add_mul_test]
            simp [coe_coordMultiDerivTest, coordMultiDeriv_zero]
          · exact integral_lp_zero_mul_test _
        · refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [integral_lp_sum_mul_test]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          split_ifs
          · rfl
          · exact integral_lp_zero_mul_test _
      rw [Finset.sum_congr rfl hterm_G, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_ite_eq' (multiIndicesLe N j) 0]
        simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_ite_eq (multiIndicesLe N j) (splitMultiIndex γ.val j).1]
        have hmem : (splitMultiIndex γ.val j).1 ∈ multiIndicesLe N j :=
          mem_multiIndicesLe.2 (degree_splitMultiIndex_fst_le γ.val j)
        simp [hmem]
    exact hrhs.symm
  obtain ⟨w_top, hw_top⟩ := hws_μ le_rfl v Gfun hv_pde
  let B_half : Opens (Euc N) := ⟨Metric.ball x₀ (ρ / 2), Metric.isOpen_ball⟩
  let w_loc : ComplexWkp volume B_half r (k + 1) :=
    ComplexWkp.restrictL (le_top : B_half ≤ ⊤) (k + 1) w_top
  refine ⟨ρ / 2, half_pos hρ,
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hcb_sub_G,
    w_loc, ?_⟩
  have hw_ae_vol : (ComplexWkp.toLp w_top : Euc N → ℂ) =ᵐ[volume] fun x ↦ (χ x : ℂ) * u x :=
    hw_top.trans hv_mem.coeFn_toLp
  have hw_ae_ball : (ComplexWkp.toLp w_loc : Euc N → ℂ) =ᵐ[volume.restrict (Metric.ball x₀ (ρ / 2))]
      fun x ↦ (χ x : ℂ) * u x :=
    (ComplexWkp.toLp_restrictL_ae (le_top : B_half ≤ ⊤) (k + 1) w_top).trans
      (ae_restrict_of_ae hw_ae_vol)
  filter_upwards [hw_ae_ball, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx1 hx2
  have hχ1 : χ x = 1 := interior_subset (hχ_one (Metric.ball_subset_closedBall hx2))
  simpa [hχ1] using hx1

end LocalRegularityStep

/-! ### 3. Equal-Exponent Interior Regularity (`k = 0 → 2m`) -/

section EqualExponentRegularity

/-- **Equal-exponent interior `W^{2m, r}_loc` regularity.** If `u, f ∈ L^r_loc(G; ℂ)`
(`1 < r < ∞`) solve the strongly elliptic distributional equation `L'^* u = f` on `G`, then
`u ∈ W^{2m, r}_loc(G; ℂ)`. -/
theorem memComplexWkpLoc_of_distributional_same_exp {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (G : Opens (EuclideanSpace ℝ (Fin N)))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_bdd : ∀ β : MultiIndex N, MultiIndex.degree β ≤ 2 * m →
      MemLp (b β) ⊤ (volume.restrict (G : Set (EuclideanSpace ℝ (Fin N)))))
    (hb_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m →
      ContinuousOn (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hb_cd : ∀ β : MultiIndex N, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree β) (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hell : IsStronglyEllipticOn (G : Set (EuclideanSpace ℝ (Fin N))) m b)
    {u f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexLpLoc G r u) (hf : MemComplexLpLoc G r f)
    (hsol : ∀ φ : 𝓓(G, ℂ),
      (∫ x, u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
        b β x * coordMultiDeriv β (φ : _ → ℂ) x)) = ∫ x, f x * φ x) :
    MemComplexWkpLoc G r (2 * m) u := by
  have hind : ∀ k : ℕ, k ≤ 2 * m → MemComplexWkpLoc G r k u := by
    intro k
    induction k with
    | zero => intro _; exact memComplexWkpLoc_zero_iff.2 hu
    | succ k ih =>
      intro hk
      exact memComplexWkpLoc_succ_of_distributional hN hm (by omega) G hr1 hr_top b
        hb_bdd hb_cont hb_cd hell (ih (by omega)) hf hsol
  exact hind (2 * m) le_rfl

end EqualExponentRegularity

/-! ### 4. Sobolev Exponent Bootstrap and Agmon's Interior `L^p` Regularity Theorem -/

section AgmonBootstrap

/-- **Agmon's Interior `L^p` Elliptic Regularity Theorem (Unconditional Proof).**
For `N ≥ 1`, `m ≥ 1`, bounded open `G ⊆ ℝ^N`, and `1 < p, q < ∞`, every distributional solution
`u ∈ L^q_loc(G; ℂ)` of `L'^* u = f ∈ L^p_loc(G; ℂ)` for a uniformly strongly elliptic operator of
order `2m` with `b_β ∈ L^∞(G)` (`|β| ≤ 2m`), `b_β ∈ C^0(G)` (`|β| = 2m`), and `b_β ∈ C^{|β|}(G)`
(`0 < |β| ≤ 2m`) belongs to `W^{2m, p}_loc(G; ℂ)`. Proved unconditionally under standard Lean
axioms. -/
theorem agmon_interior_lp_regularity_proof {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (G : Opens (EuclideanSpace ℝ (Fin N)))
    (_hG_bdd : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_bdd : ∀ β : MultiIndex N, MultiIndex.degree β ≤ 2 * m →
      MemLp (b β) ⊤ (volume.restrict (G : Set (EuclideanSpace ℝ (Fin N)))))
    (hb_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m →
      ContinuousOn (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hb_cd : ∀ β : MultiIndex N, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree β) (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hell : IsStronglyEllipticOn (G : Set (EuclideanSpace ℝ (Fin N))) m b)
    {u f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexLpLoc G q u) (hf : MemComplexLpLoc G p f)
    (hsol : ∀ φ : 𝓓(G, ℂ),
      (∫ x, u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
        b β x * coordMultiDeriv β (φ : _ → ℂ) x)) = ∫ x, f x * φ x) :
    MemComplexWkpLoc G p (2 * m) u := by
  have hu_p : MemComplexLpLoc G p u := by
    by_cases hpq : p ≤ q
    · exact hu.mono_exponent hpq
    · have hqp : q ≤ p := le_of_not_ge hpq
      have hN_pos : 0 < (N : ℝ) := by positivity
      have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hboot : ∀ (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)],
          1 < r → r ≠ ⊤ → r ≤ p →
          1 / r.toReal - 1 / p.toReal ≤ (n : ℝ) / (N : ℝ) →
          MemComplexLpLoc G r u → MemComplexLpLoc G p u := by
        intro n
        induction n with
        | zero =>
          intro r _ hr1 hr_top _ hgap hu_r
          have hr_pos : 0 < r.toReal :=
            ENNReal.toReal_pos (zero_lt_one.trans hr1).ne' hr_top
          have hle : p.toReal ≤ r.toReal := by
            have h1 : 1 / r.toReal ≤ 1 / p.toReal := by
              simp only [Nat.cast_zero, zero_div] at hgap; linarith
            exact (one_div_le_one_div hr_pos hp_pos).1 h1
          have hpr : p ≤ r := by
            rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_toReal hr_top]
            exact ENNReal.ofReal_le_ofReal hle
          exact hu_r.mono_exponent hpr
        | succ n ih =>
          intro r _ hr1 hr_top hrp hgap hu_r
          have hr_pos : 0 < r.toReal :=
            ENNReal.toReal_pos (zero_lt_one.trans hr1).ne' hr_top
          have hr_gt1 : 1 < r.toReal := by
            have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).2 hr1
            simpa using this
          have hu_w2m : MemComplexWkpLoc G r (2 * m) u :=
            memComplexWkpLoc_of_distributional_same_exp hN hm G hr1 hr_top b
              hb_bdd hb_cont hb_cd hell hu_r (hf.mono_exponent hrp) hsol
          have hu_w1 : MemComplexWkpLoc G r 1 u := hu_w2m.mono_order (by omega)
          rcases lt_trichotomy r.toReal (N : ℝ) with hlt | heq | hgt
          · let rStar : ℝ := (N : ℝ) * r.toReal / ((N : ℝ) - r.toReal)
            have hden : 0 < (N : ℝ) - r.toReal := sub_pos.2 hlt
            have hr_lt_rStar : r.toReal < rStar := by
              dsimp only [rStar]
              rw [lt_div_iff₀ hden]
              nlinarith
            let rNext_real : ℝ := min p.toReal rStar
            have hrNext_gt1 : 1 < rNext_real := by
              refine lt_min ?_ (hr_gt1.trans hr_lt_rStar)
              have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
              simpa using this
            let rNext : ℝ≥0∞ := ENNReal.ofReal rNext_real
            have hrNext_top : rNext ≠ ⊤ := ENNReal.ofReal_ne_top
            have hrNext_toReal : rNext.toReal = rNext_real :=
              ENNReal.toReal_ofReal (zero_le_one.trans hrNext_gt1.le)
            have hrNext_gt_one : 1 < rNext := by
              rw [← ENNReal.ofReal_one]
              exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hrNext_gt1)).2 hrNext_gt1
            have : Fact (1 ≤ rNext) := ⟨hrNext_gt_one.le⟩
            have hrNext_le_p : rNext ≤ p := by
              rw [← ENNReal.ofReal_toReal hp_top]
              exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
            have hu_rNext : MemComplexLpLoc G rNext u :=
              hu_w1.memComplexLpLoc_of_subcritical hN hr_top hrNext_top
                (by simpa using hlt)
                (by simp [hrNext_toReal, rNext_real, rStar])
            by_cases hp_le_star : p.toReal ≤ rStar
            · have hrNext_eq : rNext = p := by
                dsimp only [rNext, rNext_real]
                rw [min_eq_left hp_le_star, ENNReal.ofReal_toReal hp_top]
              rwa [hrNext_eq] at hu_rNext
            · have hrNext_eq_star : rNext.toReal = rStar := by
                rw [hrNext_toReal]; exact min_eq_right (le_of_not_ge hp_le_star)
              have hinv_step : 1 / rNext.toReal = 1 / r.toReal - 1 / (N : ℝ) := by
                rw [hrNext_eq_star]
                dsimp only [rStar]
                field_simp [hN_pos.ne', hr_pos.ne', hden.ne']
              have hgap' : 1 / rNext.toReal - 1 / p.toReal ≤ (n : ℝ) / (N : ℝ) := by
                rw [hinv_step]
                have hsucc : ((n + 1 : ℕ) : ℝ) / (N : ℝ) = (n : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
                  push_cast; ring
                linarith
              exact ih rNext hrNext_gt_one hrNext_top hrNext_le_p hgap' hu_rNext
          · have h1N : 1 < N := by
              have : (1 : ℝ) < (N : ℝ) := heq ▸ hr_gt1
              exact_mod_cast this
            exact hu_w1.memComplexLpLoc_of_supercritical (q := p) h1N hr_top hp_top
              (by simpa using heq.ge)
          · let γ_real : ℝ := (1 - (N : ℝ) / r.toReal) / 2
            have hdiv_lt : (N : ℝ) / r.toReal < 1 := (div_lt_one hr_pos).2 hgt
            have hγ_pos : 0 < γ_real := by dsimp [γ_real]; linarith
            have hγ_lt1 : γ_real < 1 := by
              have hdiv_pos : 0 < (N : ℝ) / r.toReal := by positivity
              dsimp [γ_real]; linarith
            let γ : ℝ≥0 := ⟨γ_real, hγ_pos.le⟩
            have hrγ : (N : ℝ) / (1 - (γ : ℝ)) < r.toReal := by
              have h1γ : 0 < 1 - (γ : ℝ) := sub_pos.2 hγ_lt1
              rw [div_lt_iff₀ h1γ]
              have hval : (γ : ℝ) = (1 - (N : ℝ) / r.toReal) / 2 := rfl
              rw [hval]
              have hmul : (N : ℝ) / r.toReal * r.toReal = (N : ℝ) := div_mul_cancel₀ _ hr_pos.ne'
              nlinarith
            have hhold : MemComplexCkHolderLoc G 0 γ u :=
              hu_w1.memComplexCkHolderLoc_of_morrey hN hr_top (by exact_mod_cast hγ_pos)
                (show (γ : ℝ) < 1 from hγ_lt1) hrγ
            exact (hhold.memComplexWkpLoc (p := p)).memComplexLpLoc
      obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) * (1 / q.toReal - 1 / p.toReal))
      have hgap : 1 / q.toReal - 1 / p.toReal ≤ (n : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos, mul_comm]
        exact hn.le
      exact hboot n q hq1 hq_top hqp hgap hu
  exact memComplexWkpLoc_of_distributional_same_exp hN hm G hp1 hp_top b
    hb_bdd hb_cont hb_cd hell hu_p hf hsol

end AgmonBootstrap

end HigherOrderElliptic
