/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceMihlin

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# Local Weak Leibniz Integration by Parts, Sobolev Gluing, and Coefficient Freezing

This module provides the localization toolkit needed for interior `L^p` regularity of higher-order
strongly elliptic operators on `EuclideanSpace ℝ (Fin N)`, proved unconditionally under standard
Lean axioms:

* `HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_leibniz`:
  local weak Leibniz integration by parts moving `D^α` off a smooth function across a compactly
  supported `C^{|α|}` multiplier onto a `W^{k, r}_loc` function (`|α| ≤ k`, `1 ≤ r < ∞`).
* `HigherOrderElliptic.memComplexWkpLoc_of_forall_mem_exists_ball`:
  local-to-global finite-cover gluing criterion for `MemComplexWkpLoc`.
* `HigherOrderElliptic.memComplexWkpLoc_zero_iff`:
  equivalence `W^{0, p}_loc(Ω; ℂ) ↔ L^p_loc(Ω; ℂ)`.
* `HigherOrderElliptic.exists_frozen_wholeSpace_coeffs`:
  local ball-to-whole-space coefficient freezing around any interior point `x₀ ∈ G` preserving
  strong ellipticity, small top-order oscillation, and global `L^∞` bounds on positive-order
  derivatives.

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

/-! ### 1. Multi-Index Combinatorial and Cutoff Calculus Helpers -/

section Helpers

private lemma degree_le_of_le {N : ℕ} {α β : MultiIndex N} (h : α ≤ β) :
    MultiIndex.degree α ≤ MultiIndex.degree β :=
  Finset.sum_le_sum fun i _ ↦ h i

private lemma alternating_sum_iicFinset_choose {N : ℕ} (μ : MultiIndex N) :
    ∑ ρ ∈ MultiIndex.iicFinset μ, (-1 : ℂ) ^ MultiIndex.degree ρ * (μ.choose ρ : ℂ) =
      if μ = 0 then 1 else 0 := by
  have hadd := MultiIndex.monomial_add (R := ℂ) (fun _ : Fin N ↦ (-1 : ℂ))
    (fun _ : Fin N ↦ (1 : ℂ)) μ
  have hzero : (fun _ : Fin N ↦ (-1 : ℂ)) + (fun _ : Fin N ↦ (1 : ℂ)) = 0 := by
    ext i; simp
  rw [hzero, MultiIndex.monomial_zero_left] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have h1 : MultiIndex.monomial (fun _ : Fin N ↦ (1 : ℂ)) (μ - ρ) = 1 :=
    MultiIndex.monomial_one_left (μ - ρ)
  have hneg : MultiIndex.monomial (fun _ : Fin N ↦ (-1 : ℂ)) ρ =
      (-1 : ℂ) ^ MultiIndex.degree ρ := by
    rw [MultiIndex.monomial_def, MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
  rw [h1, mul_one, hneg, mul_comm]

private lemma multiIndex_choose_mul {N : ℕ} {α σ τ : MultiIndex N} (hτσ : τ ≤ σ) :
    α.choose σ * σ.choose τ = α.choose τ * (α - τ).choose (σ - τ) := by
  simp only [MultiIndex.choose_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [Pi.sub_apply] using Nat.choose_mul (n := α i) (hτσ i)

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

private lemma coordMultiDeriv_const_of_pos {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : MultiIndex N} (hα : 0 < MultiIndex.degree α) (c : F) :
    coordMultiDeriv α (fun _ : Euc N ↦ c) = 0 := by
  rw [coordMultiDeriv_def]
  have hne : multiIndexCoordList α ≠ [] := by
    intro hnil
    have hdeg := length_multiIndexCoordList α
    rw [hnil, List.length_nil] at hdeg
    omega
  have aux : ∀ l : List (Fin N), l ≠ [] → TauCeti.coordinateDeriv l (fun _ : Euc N ↦ c) = 0 := by
    intro l
    induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons j js ih =>
      intro _
      funext x
      rw [TauCeti.coordinateDeriv_cons]
      cases js with
      | nil =>
        rw [TauCeti.coordinateDeriv_nil, fderiv_const_apply]
        simp
      | cons k ks =>
        rw [ih (List.cons_ne_nil k ks), show (0 : Euc N → F) = fun _ ↦ (0 : F) from rfl,
          fderiv_const_apply]
        simp
  exact aux (multiIndexCoordList α) hne

private lemma contDiff_of_contDiffOn_tsupport_subset {N d : ℕ} {Ω : Opens (Euc N)}
    {f : Euc N → ℂ} (hf : ContDiffOn ℝ d f Ω) (hsupp : tsupport f ⊆ (Ω : Set (Euc N))) :
    ContDiff ℝ d f := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set (Euc N))
  · exact hf.contDiffAt (Ω.isOpen.mem_nhds hx)
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (hsupp hm)
    exact contDiffAt_const.congr_of_eventuallyEq h0

private lemma contDiff_cutoff_mul_of_contDiffOn {N d : ℕ} {Ω : Opens (Euc N)}
    {η : Euc N → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_sub : tsupport η ⊆ (Ω : Set (Euc N)))
    {g : Euc N → ℂ} (hg : ContDiffOn ℝ d g Ω) :
    ContDiff ℝ d (fun x ↦ (η x : ℂ) * g x) := by
  refine contDiff_of_contDiffOn_tsupport_subset (Ω := Ω) ?_ ?_
  · exact ((Complex.ofRealCLM.contDiff.comp hη_cd).contDiffOn.of_le
      (WithTop.coe_le_coe.2 le_top)).mul hg
  · refine (tsupport_mul_subset_left (f := fun x ↦ (η x : ℂ)) (g := g)).trans ?_
    exact (tsupport_comp_subset Complex.ofReal_zero η).trans hη_sub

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

/-! ### 2. Local Weak Leibniz Integration by Parts, Gluing, and Zero-Order Equivalence -/

section LocalLeibnizAndGluing

/-- **Local weak Leibniz integration by parts.** For `u ∈ W^{k, r}_loc(Ω; ℂ)` (`1 ≤ r < ∞`),
`|α| ≤ k`, a compactly supported `C^{|α|}(Ω; ℂ)` multiplier `a` with `tsupport a ⊆ Ω`, and any
smooth `ψ ∈ C^∞(ℝ^N; ℂ)`, integrating `u · a · D^α ψ` transfers `D^α` onto `u · a` via the
multi-index Leibniz expansion in terms of `localWeakMultiDeriv`. -/
theorem integral_localWeakMultiDeriv_mul_contDiffOn_leibniz {N k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω r k u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k)
    {a ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (ha_cd : ContDiffOn ℝ (MultiIndex.degree α) a Ω)
    (ha_supp : HasCompactSupport a) (ha_sub : tsupport a ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hψ_cd : ContDiff ℝ ∞ ψ) :
    ∫ x, u x * (a x * coordMultiDeriv α ψ x) =
      (-1 : ℂ) ^ MultiIndex.degree α *
        ∑ σ ∈ (MultiIndex.iicFinset α).attach,
          (α.choose σ.val : ℂ) *
            ∫ x, localWeakMultiDeriv σ.val
              ((Finset.sum_le_sum fun i _ ↦ (MultiIndex.mem_iicFinset_iff.1 σ.property) i).trans hα)
              hu x *
              (coordMultiDeriv (α - σ.val) a x * ψ x) := by
  have ha_global : ContDiff ℝ (MultiIndex.degree α) a :=
    contDiff_of_contDiffOn_tsupport_subset ha_cd ha_sub
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu.memComplexLpLoc.locallyIntegrableOn Fact.out
  have hterm_ibp : ∀ σ ∈ (MultiIndex.iicFinset α).attach,
      ∫ x, localWeakMultiDeriv σ.val
        ((Finset.sum_le_sum fun i _ ↦
            (MultiIndex.mem_iicFinset_iff.1 σ.property) i).trans hα) hu x *
        (coordMultiDeriv (α - σ.val) a x * ψ x) =
      (-1 : ℂ) ^ MultiIndex.degree σ.val *
        ∫ x, u x * coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) x := by
    intro σ _
    have hσle : σ.val ≤ α := MultiIndex.mem_iicFinset_iff.1 σ.property
    have hσdeg : MultiIndex.degree σ.val ≤ MultiIndex.degree α := degree_le_of_le hσle
    have hda_cd : ContDiffOn ℝ (MultiIndex.degree σ.val) (coordMultiDeriv (α - σ.val) a) Ω :=
      contDiffOn_coordMultiDeriv Ω.isOpen ha_cd (α - σ.val)
        (by rw [MultiIndex.degree_sub hσle]; omega)
    have hprod_cd : ContDiffOn ℝ (MultiIndex.degree σ.val)
        (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) Ω :=
      hda_cd.mul (hψ_cd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
    have hprod_ts : tsupport (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) ⊆
        (Ω : Set (Euc N)) :=
      (tsupport_mul_subset_left).trans ((tsupport_coordMultiDeriv_subset (α -
          σ.val) a).trans ha_sub)
    have hprod_supp : HasCompactSupport (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) :=
      HasCompactSupport.of_support_subset_isCompact ha_supp.isCompact
        ((subset_tsupport _).trans
          ((tsupport_mul_subset_left).trans (tsupport_coordMultiDeriv_subset (α - σ.val) a)))
    exact integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport hr_top hu σ.val
      (hσdeg.trans hα) hprod_cd hprod_supp hprod_ts
  have hleib_pt : ∀ σ ∈ (MultiIndex.iicFinset α).attach, ∀ x : Euc N,
      coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) x =
        ∑ τ ∈ MultiIndex.iicFinset σ.val,
          (σ.val.choose τ : ℂ) * coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x := by
    intro σ _ x
    have hσle : σ.val ≤ α := MultiIndex.mem_iicFinset_iff.1 σ.property
    have hσdeg : MultiIndex.degree σ.val ≤ MultiIndex.degree α := degree_le_of_le hσle
    have hda_at : ContDiffAt ℝ (MultiIndex.degree σ.val) (coordMultiDeriv (α - σ.val) a) x :=
      contDiffAt_coordMultiDeriv (α - σ.val) ha_global.contDiffAt
        (by rw [MultiIndex.degree_sub hσle]; omega)
    have hψ_at : ContDiffAt ℝ (MultiIndex.degree σ.val) ψ x :=
      hψ_cd.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    change coordMultiDeriv σ.val (coordMultiDeriv (α - σ.val) a * ψ) x = _
    rw [coordMultiDeriv_mul_complex σ.val hda_at hψ_at]
    have hswap := (MultiIndex.subIicFinsetEquiv σ.val).sum_comp fun τ ↦
      (σ.val.choose τ.val : ℂ) * coordMultiDeriv τ.val (coordMultiDeriv (α - σ.val) a) x *
        coordMultiDeriv (σ.val - τ.val) ψ x
    rw [← Finset.sum_coe_sort (MultiIndex.iicFinset σ.val), ← hswap,
      ← Finset.sum_coe_sort (MultiIndex.iicFinset σ.val)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hτle : τ.val ≤ σ.val := MultiIndex.mem_iicFinset_iff.1 τ.property
    have hsub_eq : (σ.val - τ.val) + (α - σ.val) = α - τ.val := by
      ext i
      have h1 : τ.val i ≤ σ.val i := hτle i
      have h2 : σ.val i ≤ α i := hσle i
      simp only [Pi.add_apply, Pi.sub_apply]; omega
    have hdeg_add : MultiIndex.degree (σ.val - τ.val) + MultiIndex.degree (α - σ.val) ≤
        MultiIndex.degree α := by
      rw [MultiIndex.degree_sub hτle, MultiIndex.degree_sub hσle]
      have := degree_le_of_le hτle; omega
    have hch : σ.val.choose (σ.val - τ.val) = σ.val.choose τ.val := by
      simp only [MultiIndex.choose_def]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [Pi.sub_apply]; exact Nat.choose_symm (hτle i)
    simp only [MultiIndex.subIicFinsetEquiv_apply, MultiIndex.sub_sub_self hτle, hch]
    rw [← coordMultiDeriv_add_index (σ.val - τ.val) (α - σ.val)
      (ha_global.contDiffAt.of_le (by norm_cast)), hsub_eq]
  have hint_σ : ∀ σ ∈ (MultiIndex.iicFinset α).attach,
      Integrable (fun x ↦ (-1 : ℂ) ^ MultiIndex.degree α * (α.choose σ.val : ℂ) *
        (-1 : ℂ) ^ MultiIndex.degree σ.val *
        (u x * coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α -
            σ.val) a y * ψ y) x)) volume := by
    intro σ _
    have hσle : σ.val ≤ α := MultiIndex.mem_iicFinset_iff.1 σ.property
    have hσdeg : MultiIndex.degree σ.val ≤ MultiIndex.degree α := degree_le_of_le hσle
    have hf_cd : ContDiff ℝ (MultiIndex.degree σ.val)
        (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) :=
      (contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_coordMultiDeriv (α - σ.val)
        ha_global.contDiffAt (by rw [MultiIndex.degree_sub hσle]; omega)).mul
          (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top))
    have hcont : Continuous (coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α -
        σ.val) a y * ψ y)) :=
      (contDiff_iff_contDiffAt.2 fun x ↦
        contDiffAt_coordMultiDeriv (k := 0) σ.val hf_cd.contDiffAt (by omega)).continuous
    have hts : tsupport (coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y)) ⊆
        (Ω : Set (Euc N)) :=
      (tsupport_coordMultiDeriv_subset σ.val _).trans
        ((tsupport_mul_subset_left).trans
          ((tsupport_coordMultiDeriv_subset (α - σ.val) a).trans ha_sub))
    have hsupp : HasCompactSupport
        (coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y)) :=
      HasCompactSupport.of_support_subset_isCompact ha_supp.isCompact
        ((subset_tsupport _).trans
          ((tsupport_coordMultiDeriv_subset σ.val _).trans
            ((tsupport_mul_subset_left).trans (tsupport_coordMultiDeriv_subset (α - σ.val) a))))
    exact (integrable_u_mul_cont_compactSupport hu_loc hcont hsupp hts).const_mul _
  symm
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [hterm_ibp σ hσ], Finset.mul_sum]
  have hrhs_rew : ∑ σ ∈ (MultiIndex.iicFinset α).attach,
      (-1 : ℂ) ^ MultiIndex.degree α *
        ((α.choose σ.val : ℂ) * ((-1 : ℂ) ^ MultiIndex.degree σ.val *
          ∫ x, u x * coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) x)) =
      ∑ σ ∈ (MultiIndex.iicFinset α).attach,
        ∫ x, (-1 : ℂ) ^ MultiIndex.degree α * (α.choose σ.val : ℂ) *
          (-1 : ℂ) ^ MultiIndex.degree σ.val *
          (u x * coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) x) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [integral_const_mul]; ring
  rw [hrhs_rew, ← integral_sum_finset _ _ hint_σ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hpt : ∑ σ ∈ (MultiIndex.iicFinset α).attach,
      (-1 : ℂ) ^ MultiIndex.degree α * (α.choose σ.val : ℂ) *
        (-1 : ℂ) ^ MultiIndex.degree σ.val *
        (u x * coordMultiDeriv σ.val (fun y ↦ coordMultiDeriv (α - σ.val) a y * ψ y) x) =
      u x * (∑ σ ∈ MultiIndex.iicFinset α, ∑ τ ∈ MultiIndex.iicFinset σ,
        (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree σ *
          ((α.choose σ * σ.choose τ : ℕ) : ℂ) *
          (coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x)) := by
    rw [Finset.mul_sum, ← Finset.sum_attach (MultiIndex.iicFinset α)]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [hleib_pt σ hσ x, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    push_cast; ring
  rw [hpt]; congr 1
  have hswap_sum :
      ∑ σ ∈ MultiIndex.iicFinset α, ∑ τ ∈ MultiIndex.iicFinset σ,
        (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree σ *
          ((α.choose σ * σ.choose τ : ℕ) : ℂ) *
          (coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x) =
      ∑ τ ∈ MultiIndex.iicFinset α,
        (∑ ρ ∈ MultiIndex.iicFinset (α - τ),
          (-1 : ℂ) ^ MultiIndex.degree ρ * ((α - τ).choose ρ : ℂ)) *
        ((-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree τ *
          (α.choose τ : ℂ) * (coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x)) := by
    have h1 : ∀ σ ∈ MultiIndex.iicFinset α,
        ∑ τ ∈ MultiIndex.iicFinset σ,
          (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree σ *
            ((α.choose σ * σ.choose τ : ℕ) : ℂ) *
            (coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x) =
        ∑ τ ∈ MultiIndex.iicFinset α,
          if τ ≤ σ then
            (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree σ *
              ((α.choose σ * σ.choose τ : ℕ) : ℂ) *
              (coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x)
          else 0 := fun σ hσ ↦ by
      rw [← Finset.sum_filter]
      have hf : (MultiIndex.iicFinset α).filter (fun τ ↦ τ ≤ σ) = MultiIndex.iicFinset σ := by
        ext τ; simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, and_iff_right_iff_imp]
        exact fun h ↦ h.trans (MultiIndex.mem_iicFinset_iff.1 hσ)
      rw [hf]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτα : τ ≤ α := MultiIndex.mem_iicFinset_iff.1 hτ
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_bij (fun σ _ ↦ σ - τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hσ ⊢
      intro i; have h1 : σ i ≤ α i := hσ.1 i; simp only [Pi.sub_apply]; omega
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      simp only [Finset.mem_filter] at hσ₁ hσ₂
      ext i; have hi : σ₁ i - τ i = σ₂ i - τ i := congrFun heq i
      have h1 : τ i ≤ σ₁ i := hσ₁.2 i; have h2 : τ i ≤ σ₂ i := hσ₂.2 i
      omega
    · intro ρ hρ
      have hρle : ρ ≤ α - τ := MultiIndex.mem_iicFinset_iff.1 hρ
      refine ⟨τ + ρ, ?_, by ext i; simp⟩
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ Nat.le_add_right _ _⟩
      have h1 : ρ i ≤ α i - τ i := hρle i; have h2 : τ i ≤ α i := hτα i
      simp only [Pi.add_apply]; omega
    · intro σ hσ
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hσ
      rw [multiIndex_choose_mul hσ.2,
        show MultiIndex.degree σ = MultiIndex.degree τ + MultiIndex.degree (σ - τ) by
          rw [MultiIndex.degree_sub hσ.2]; have := degree_le_of_le hσ.2; omega,
        pow_add]
      push_cast; ring
  rw [hswap_sum]
  have hcollapse : ∀ τ ∈ MultiIndex.iicFinset α,
      (∑ ρ ∈ MultiIndex.iicFinset (α - τ),
        (-1 : ℂ) ^ MultiIndex.degree ρ * ((α - τ).choose ρ : ℂ)) *
      ((-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree τ *
        (α.choose τ : ℂ) * (coordMultiDeriv (α - τ) a x * coordMultiDeriv τ ψ x)) =
      if τ = α then a x * coordMultiDeriv α ψ x else 0 := fun τ hτ ↦ by
    have hτα : τ ≤ α := MultiIndex.mem_iicFinset_iff.1 hτ
    rw [alternating_sum_iicFinset_choose (α - τ)]
    by_cases hτeq : τ = α
    · subst τ
      have hsub0 : α - α = 0 := funext fun i ↦ Nat.sub_self (α i)
      have hsq : (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree α = 1 := by
        rw [← mul_pow]; norm_num
      simp only [hsub0, ↓reduceIte, one_mul, MultiIndex.choose_self, Nat.cast_one,
        coordMultiDeriv_zero]
      rw [hsq, one_mul, one_mul]
    · have hne0 : α - τ ≠ 0 := by
        intro h0
        apply hτeq
        ext i; have hi : α i - τ i = 0 := congrFun h0 i; have hti : τ i ≤ α i := hτα i
        omega
      simp [hne0, hτeq]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq' (MultiIndex.iicFinset α) α]
  simp [MultiIndex.self_mem_iicFinset α]

/-- **Local-to-global gluing for `MemComplexWkpLoc`.** If every point of `Ω` admits an open ball
inside `Ω` on which `u` agrees a.e. with an element of `ComplexWkp`, then `u ∈ W^{k, p}_loc(Ω)`. -/
theorem memComplexWkpLoc_of_forall_mem_exists_ball {N k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hloc : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∃ r₀ : ℝ, 0 < r₀ ∧
      Metric.ball x₀ r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∃ w : ComplexWkp volume ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩ p k,
        (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ)
          =ᵐ[volume.restrict (Metric.ball x₀ r₀)] u) :
    MemComplexWkpLoc Ω p k u := by
  classical
  intro U hU
  choose rad hrad_pos hrad_sub hw_ex using fun x : {x // x ∈ (Ω : Set
      (Euc N))} ↦ hloc x.val x.property
  let ballOf (x : Euc N) : Set (Euc N) :=
    if hx : x ∈ (Ω : Set (Euc N)) then Metric.ball x (rad ⟨x, hx⟩) else ∅
  obtain ⟨s, hsc, hs⟩ := hU.1.elim_nhds_subcover ballOf fun x hx ↦ by
    have hxΩ : x ∈ (Ω : Set (Euc N)) := hU.2 hx
    simpa only [ballOf, dite_eq_left hxΩ] using
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrad_pos ⟨x, hxΩ⟩))
  have hsΩ : ∀ x : s, x.val ∈ (Ω : Set (Euc N)) := fun x ↦ hU.2 (hsc x.val x.property)
  let B : s → Opens (Euc N) := fun x ↦ ⟨Metric.ball x.val (rad ⟨x.val, hsΩ x⟩), Metric.isOpen_ball⟩
  let V : s → Opens (Euc N) := fun x ↦ U ⊓ B x
  have hV_le : ∀ x : s, V x ≤ U := fun _ ↦ inf_le_left
  have hU_le : U ≤ ⨆ x : s, V x := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hy))
    have hxΩ : x ∈ (Ω : Set (Euc N)) := hU.2 (hsc x hx)
    have hyB : y ∈ (B ⟨x, hx⟩ : Set (Euc N)) := by
      change y ∈ Metric.ball x (rad ⟨x, hxΩ⟩)
      simpa only [ballOf, dite_eq_left hxΩ] using hyx
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hy, hyB⟩
  choose wB hwB using fun x : s ↦ hw_ex ⟨x.val, hsΩ x⟩
  let wV : ∀ x : s, ComplexWkp volume (V x) p k := fun x ↦
    ComplexWkp.restrictL inf_le_right k (wB x)
  have hwV_ae : ∀ x : s,
      (ComplexWkp.toLp (wV x) : Euc N → ℂ) =ᵐ[volume.restrict (V x : Set (Euc N))] u :=
    fun x ↦ (ComplexWkp.toLp_restrictL_ae inf_le_right k (wB x)).trans
      (ae_restrict_of_ae_restrict_of_subset inf_le_right (hwB x))
  have hwre_ae : ∀ x : s,
      (Wkp.value k (wV x).re : Euc N → ℝ) =ᵐ[volume.restrict (V x : Set (Euc N))]
        fun z ↦ (u z).re := fun x ↦ by
    filter_upwards [ComplexWkp.toLp_ae_eq (wV x), hwV_ae x] with z h1 h2
    simpa using congrArg Complex.re (h1.symm.trans h2)
  have hwim_ae : ∀ x : s,
      (Wkp.value k (wV x).im : Euc N → ℝ) =ᵐ[volume.restrict (V x : Set (Euc N))]
        fun z ↦ (u z).im := fun x ↦ by
    filter_upwards [ComplexWkp.toLp_ae_eq (wV x), hwV_ae x] with z h1 h2
    simpa using congrArg Complex.im (h1.symm.trans h2)
  obtain ⟨wre, hwre, -, _⟩ := Wkp.exists_glue hV_le hU_le k (fun x ↦ (wV x).re) hwre_ae
  obtain ⟨wim, hwim, -, _⟩ := Wkp.exists_glue hV_le hU_le k (fun x ↦ (wV x).im) hwim_ae
  refine ⟨⟨wre, wim⟩, ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq (⟨wre, wim⟩ : ComplexWkp volume U p k), hwre, hwim]
    with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, mul_comm Complex.I _]
  exact Complex.re_add_im (u z)

/-- Equivalence between `W^{0, p}_loc(Ω; ℂ)` and `L^p_loc(Ω; ℂ)`. -/
theorem memComplexWkpLoc_zero_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : EuclideanSpace ℝ (Fin N) → ℂ} :
    MemComplexWkpLoc Ω p 0 u ↔ MemComplexLpLoc Ω p u := by
  refine ⟨fun hu ↦ hu.memComplexLpLoc, fun hu U hU ↦ ?_⟩
  have hre : MemLp (fun x ↦ (u x).re) p (volume.restrict (U : Set (Euc N))) :=
    (hu U hU).norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable
      (hu U hU).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (u x))
  have him : MemLp (fun x ↦ (u x).im) p (volume.restrict (U : Set (Euc N))) :=
    (hu U hU).norm.mono' (Complex.continuous_im.comp_aestronglyMeasurable
      (hu U hU).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (u x))
  let w : ComplexWkp volume U p 0 := ⟨hre.toLp _, him.toLp _⟩
  refine ⟨w, ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq w, hre.coeFn_toLp, him.coeFn_toLp] with x h1 h2 h3
  have hval_re : Wkp.value 0 w.re = hre.toLp _ := Wkp.value_zero w.re
  have hval_im : Wkp.value 0 w.im = him.toLp _ := Wkp.value_zero w.im
  rw [h1, hval_re, hval_im, h2, h3, mul_comm Complex.I _]
  exact Complex.re_add_im (u x)

end LocalLeibnizAndGluing

/-! ### 3. Local Ball-to-Whole-Space Coefficient Freezing -/

section CoefficientFreezing

/-- **Local ball-to-whole-space coefficient freezing.** Given an interior point `x₀ ∈ G` and
tolerance `ε₀ > 0`, produces a radius `ρ > 0` with `Metric.closedBall x₀ (2 * ρ) ⊆ G` and globally
defined frozen coefficients `bTilde` agreeing with `b` on `Metric.ball x₀ ρ`, remaining within `ε₀`
of `b β x₀` everywhere for `|β| = 2m`, and satisfying all `L^∞` and `C^{|β|}` global derivative
bounds required for whole-space variable-coefficient regularity. -/
theorem exists_frozen_wholeSpace_coeffs {N m : ℕ}
    (G : Opens (EuclideanSpace ℝ (Fin N)))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ (G : Set (EuclideanSpace ℝ (Fin N))))
    (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_bdd : ∀ β : MultiIndex N, MultiIndex.degree β ≤ 2 * m →
      MemLp (b β) ⊤ (volume.restrict (G : Set (EuclideanSpace ℝ (Fin N)))))
    (hb_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m →
      ContinuousOn (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hb_cd : ∀ β : MultiIndex N, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree β) (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hell : IsStronglyEllipticOn (G : Set (EuclideanSpace ℝ (Fin N))) m b)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsStronglyEllipticConst m (fun β ↦ b β x₀) ∧
    ∃ (ρ : ℝ) (bTilde : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ),
      0 < ρ ∧ Metric.closedBall x₀ (2 * ρ) ⊆ (G : Set (EuclideanSpace ℝ (Fin N))) ∧
      (∀ β, ∀ x ∈ Metric.ball x₀ ρ, bTilde β x = b β x) ∧
      (∀ β, MultiIndex.degree β ≤ 2 * m →
        MemLp (bTilde β) ⊤
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))) ∧
      (∀ β, MultiIndex.degree β = 2 * m →
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), ‖bTilde β x - b β x₀‖ ≤ ε₀) ∧
      (∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
        ContDiff ℝ (MultiIndex.degree β) (bTilde β)) ∧
      (∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
        ∀ γ, γ ≤ β → MemLp (coordMultiDeriv γ (bTilde β)) ⊤
          (volume : Measure (EuclideanSpace ℝ (Fin N)))) := by
  classical
  have hell_const : IsStronglyEllipticConst m (fun β ↦ b β x₀) := by
    rw [isStronglyEllipticConst_iff]
    obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hell
    refine ⟨lam, hlam, fun ξ ↦ ?_⟩
    simpa [constPrincipalSymbol_def, principalSymbol_def] using hbound x₀ hx₀ ξ
  have hnhds : ∀ᶠ x in 𝓝 x₀, x ∈ (G : Set (Euc N)) ∧
      ∀ β ∈ multiIndicesEq N (2 * m), ‖b β x - b β x₀‖ < ε₀ := by
    refine Filter.Eventually.and (G.isOpen.mem_nhds hx₀) ?_
    refine Filter.eventually_all_finset (multiIndicesEq N (2 * m)) |>.2 fun β hβ ↦ ?_
    have hcontAt : ContinuousAt (b β) x₀ :=
      (hb_cont β (mem_multiIndicesEq.1 hβ)).continuousAt (G.isOpen.mem_nhds hx₀)
    have hball := Metric.continuousAt_iff.1 hcontAt ε₀ hε₀
    obtain ⟨δ, hδ, hδ_bound⟩ := hball
    exact Filter.mem_of_superset (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦ by
      simpa [dist_eq_norm] using hδ_bound hx
  obtain ⟨R, hR, hR_prop⟩ := Metric.nhds_basis_ball.eventually_iff.1 hnhds
  let ρ : ℝ := R / 3
  have hρ : 0 < ρ := by positivity
  have hcb_sub_ball : Metric.closedBall x₀ (2 * ρ) ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)
  have hcb_sub_G : Metric.closedBall x₀ (2 * ρ) ⊆ (G : Set (Euc N)) := fun x hx ↦
    (hR_prop (hcb_sub_ball hx)).1
  have hosc_cb : ∀ β, MultiIndex.degree β = 2 * m → ∀ x ∈ Metric.closedBall x₀ (2 * ρ),
      ‖b β x - b β x₀‖ ≤ ε₀ := fun β hβ x hx ↦
    ((hR_prop (hcb_sub_ball hx)).2 β (mem_multiIndicesEq.2 hβ)).le
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_tsupp⟩ :=
    (isCompact_closedBall x₀ ρ).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : ρ < 2 * ρ))
  have hη_mem : ∀ x, η x ∈ Icc (0 : ℝ) 1 := fun x ↦ hη_range (Set.mem_range_self x)
  have hη_abs : ∀ x, |η x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hη_mem x).1]; exact (hη_mem x).2
  have hη_sub_G : tsupport η ⊆ (G : Set (Euc N)) :=
    hη_tsupp.trans (Metric.ball_subset_closedBall.trans hcb_sub_G)
  let bTilde : MultiIndex N → Euc N → ℂ := fun β x ↦
    if MultiIndex.degree β = 2 * m then b β x₀ + (η x : ℂ) * (b β x - b β x₀)
    else (η x : ℂ) * b β x
  refine ⟨hell_const, ρ, bTilde, hρ, hcb_sub_G, ?_, ?_, ?_, ?_, ?_⟩
  · intro β x hx
    have hη1 : η x = 1 := interior_subset (hη_one (Metric.ball_subset_closedBall hx))
    dsimp only [bTilde]
    split_ifs <;> simp [hη1]
  · intro β hβ
    rw [Opens.coe_top, Measure.restrict_univ]
    dsimp only [bTilde]
    split_ifs with htop
    · exact (memLp_top_const (b β x₀)).add (memLp_cutoff_mul_of_memLp_restrict
        hη_cd.continuous hη_abs hη_sub_G ((hb_bdd β hβ).sub (memLp_top_const (b β x₀))))
    · exact memLp_cutoff_mul_of_memLp_restrict hη_cd.continuous hη_abs hη_sub_G (hb_bdd β hβ)
  · intro β hβ
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [bTilde]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ), add_sub_cancel_left]
    by_cases hx : x ∈ tsupport η
    · have hx_cb : x ∈ Metric.closedBall x₀ (2 * ρ) :=
        Metric.ball_subset_closedBall (hη_tsupp hx)
      calc ‖(η x : ℂ) * (b β x - b β x₀)‖
          = |η x| * ‖b β x - b β x₀‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * ε₀ := mul_le_mul (hη_abs x) (hosc_cb β hβ x hx_cb) (norm_nonneg _) zero_le_one
        _ = ε₀ := one_mul ε₀
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simpa [h0] using hε₀.le
  · intro β hβ_pos hβ_le
    dsimp only [bTilde]
    split_ifs with htop
    · exact contDiff_const.add (contDiff_cutoff_mul_of_contDiffOn hη_cd hη_sub_G
        ((hb_cd β hβ_pos hβ_le).sub contDiffOn_const))
    · exact contDiff_cutoff_mul_of_contDiffOn hη_cd hη_sub_G (hb_cd β hβ_pos hβ_le)
  · intro β hβ_pos hβ_le γ hγβ
    have hγdeg : MultiIndex.degree γ ≤ MultiIndex.degree β := degree_le_of_le hγβ
    let hcut : Euc N → ℂ := fun x ↦
      (η x : ℂ) * (if MultiIndex.degree β = 2 * m then b β x - b β x₀ else b β x)
    let c₀ : ℂ := if MultiIndex.degree β = 2 * m then b β x₀ else 0
    have hb_eq : bTilde β = (fun _ ↦ c₀) + hcut := by
      funext x
      dsimp only [bTilde, hcut, c₀, Pi.add_apply]
      split_ifs <;> ring
    have hhcut_cd : ContDiff ℝ (MultiIndex.degree β) hcut := by
      dsimp only [hcut]
      split_ifs with htop
      · exact contDiff_cutoff_mul_of_contDiffOn hη_cd hη_sub_G
          ((hb_cd β hβ_pos hβ_le).sub contDiffOn_const)
      · exact contDiff_cutoff_mul_of_contDiffOn hη_cd hη_sub_G (hb_cd β hβ_pos hβ_le)
    have hhcut_supp : HasCompactSupport hcut :=
      HasCompactSupport.of_support_subset_isCompact hη_cpt.isCompact
        ((subset_tsupport _).trans
          ((tsupport_mul_subset_left).trans (tsupport_comp_subset Complex.ofReal_zero η)))
    have hd_eq : coordMultiDeriv γ (bTilde β) =
        coordMultiDeriv γ (fun _ : Euc N ↦ c₀) + coordMultiDeriv γ hcut := by
      funext x
      rw [hb_eq, coordMultiDeriv_add γ contDiffAt_const
        (hhcut_cd.contDiffAt.of_le (by norm_cast))]
      rfl
    rw [hd_eq]
    have hconst_mem : MemLp (coordMultiDeriv γ (fun _ : Euc N ↦ c₀)) ⊤ volume := by
      by_cases hγ0 : MultiIndex.degree γ = 0
      · rw [MultiIndex.eq_zero_of_degree_eq_zero hγ0, coordMultiDeriv_zero]
        exact memLp_top_const c₀
      · rw [coordMultiDeriv_const_of_pos (Nat.pos_of_ne_zero hγ0) c₀]
        exact MemLp.zero
    have hd_cont : Continuous (coordMultiDeriv γ hcut) :=
      (contDiff_iff_contDiffAt.2 fun x ↦
        contDiffAt_coordMultiDeriv (k := 0) γ hhcut_cd.contDiffAt (by omega)).continuous
    have hd_supp : HasCompactSupport (coordMultiDeriv γ hcut) :=
      HasCompactSupport.of_support_subset_isCompact hhcut_supp.isCompact
        ((subset_tsupport _).trans (tsupport_coordMultiDeriv_subset γ hcut))
    exact hconst_mem.add (hd_cont.memLp_of_hasCompactSupport hd_supp)

end CoefficientFreezing

end HigherOrderElliptic
