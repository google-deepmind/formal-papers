/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.GreenRestriction
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Geometry.Complex.ProjectiveSpan

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Hyperplane Restriction for Holomorphic Projective Maps

This module develops the holomorphic hyperplane restriction theory on complex projective spaces
$\mathbb{P}^n(\mathbb{C}) \to \mathbb{P}^M(\mathbb{C})$ under standard Lean axioms (with zero
`megatheorem`
axioms) on top of the projective-span foundations in `PaperLib.Geometry.Complex.ProjectiveSpan`:

1. **Taylor filtration and scaled polynomial lift (`Section 3`)**:
   for any holomorphic map on an open ball $B(0, r) \subset \mathbb{C}^n$ whose image spans a
   vector subspace of dimension at least $N + 1$, construction of $N + 1$ linearly independent
   component combinations filtered by vanishing order $d_0 \le \dots \le d_N \le K$ ($K \ge 1$) with
   homogeneous leading terms producing linearly independent degree-$K$ homogeneous polynomials
   $X_0^{K - d_r} P_r$ (`Projectivization.exists_taylorFiltration_of_differentiableOn`).
2. **Holomorphic Green hyperplane restriction**: proved under standard Lean axioms, extension of
   Green's hyperplane restriction bound (`PaperLib.Nat.macaulayLowerDual n N + 1 ≤
   spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))`) to a dense open locus of hyperplanes
   meeting a connected nonempty open set $U \subseteq \mathbb{P}^n(\mathbb{C})$ ($1 \le n$) for
   every holomorphic map $f : U \to \mathbb{P}^M(\mathbb{C})$
   (`Projectivization.hyperplane_restriction_holomorphic`,
   `Projectivization.dense_hyperplane_restriction_holomorphic`,
   `Projectivization.exists_hyperplane_restriction_holomorphic`, and
   `Projectivization.exists_hyperplane_restriction_holomorphic_homogeneous`).
3. **Base cases and sharpness witnesses**:
   unconditional proof for the identity map on $\mathbb{P}^n(\mathbb{C})$, plus explicit
   sharpness counterexamples showing failure when connectedness is dropped or when a non-general
   hyperplane is chosen on the Veronese-type cubic-span map on $\mathbb{P}^2(\mathbb{C})$.

## Main declarations

* `Projectivization.exists_taylorFiltration_of_differentiableOn`,
  `Projectivization.local_ball_hyperplane_restriction`,
  `Projectivization.hyperplane_restriction_holomorphic`,
  `Projectivization.dense_hyperplane_restriction_holomorphic`,
  `Projectivization.exists_hyperplane_restriction_holomorphic`,
  `Projectivization.exists_hyperplane_restriction_holomorphic_homogeneous`.
* `Projectivization.spanFinrank_map_id_hyperplane`,
  `Projectivization.exists_not_hyperplane_restriction_of_disconnected`,
  `Projectivization.exists_non_general_hyperplane_lt_macaulayLowerDual`.

## References

* Yun Gao, Sui-Chung Ng, *A hyperplane restriction theorem for holomorphic mappings and its
  application for the gap conjecture*, arXiv:2110.07673 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace Projectivization

/-! ### 3. Taylor filtration and scaled polynomial lift on a ball -/

section TaylorFiltration

private noncomputable def finsuppDegreeLe (n K : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (K + 1)).biUnion fun d ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag d

private lemma mem_finsuppDegreeLe {n K : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ finsuppDegreeLe n K ↔ α.degree ≤ K := by
  simp only [finsuppDegreeLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finsupp.degree_eq_sum]
  exact ⟨fun ⟨d, hd, hsum', _⟩ ↦ by have : ∑ i, α i = d := (by simpa using hsum'); omega,
    fun hle ↦ ⟨∑ i, α i, Nat.lt_succ_of_le hle, rfl, Finset.subset_univ _⟩⟩

private noncomputable def taylorPoly {n : ℕ} (f : (Fin n → ℂ) → ℂ) (K : ℕ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ α ∈ finsuppDegreeLe n K, monomial α (Complex.holomorphicTaylorCoeff f 0 α)

private lemma holomorphicTaylorCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {f : ι → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) (α : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (fun z ↦ ∑ i ∈ s, c i * f i z) 0 α =
      ∑ i ∈ s, c i * Complex.holomorphicTaylorCoeff (f i) 0 α := by
  have hcd (i : ι) : ContDiffAt ℂ (∑ j, α j : ℕ) (f i) 0 :=
    (DifferentiableOn.analyticOnNhd_of_finiteDimensional (hf i) hU 0 h0).contDiffAt
  have hiter : iteratedFDeriv ℂ (∑ j, α j) (fun z ↦ ∑ i ∈ s, c i * f i z) 0 =
      ∑ i ∈ s, c i • iteratedFDeriv ℂ (∑ j, α j) (f i) 0 := by
    rw [show (fun z ↦ ∑ i ∈ s, c i * f i z) = ∑ i ∈ s, (fun y ↦ c i • f i y) from
      funext fun z ↦ by simp [Finset.sum_apply, smul_eq_mul],
      iteratedFDeriv_sum_apply (fun i _ ↦ (hcd i).const_smul (c i))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change iteratedFDeriv ℂ _ (c i • f i) 0 = _
      exact iteratedFDeriv_const_smul_apply (hcd i)
  simp only [Complex.holomorphicTaylorCoeff_def, hiter, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]; ring

private lemma taylorPoly_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {f : ι → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) (K : ℕ) :
    taylorPoly (fun z ↦ ∑ i ∈ s, c i * f i z) K = ∑ i ∈ s, c i • taylorPoly (f i) K := by
  simp only [taylorPoly]
  simp_rw [holomorphicTaylorCoeff_sum s c hU h0 hf, map_sum, ← smul_eq_mul, ← smul_monomial,
    Finset.smul_sum]
  exact Finset.sum_comm

private lemma coeff_taylorPoly {n : ℕ} (f : (Fin n → ℂ) → ℂ) (K : ℕ) (α : Fin n →₀ ℕ) :
    (taylorPoly f K).coeff α =
      if α.degree ≤ K then Complex.holomorphicTaylorCoeff f 0 α else 0 := by
  classical
  simp only [taylorPoly, coeff_sum, coeff_monomial]
  by_cases h : α.degree ≤ K
  · rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα.symm])
      (fun hnot ↦ absurd (mem_finsuppDegreeLe.mpr h) hnot)]
    simp [h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    split_ifs with hαβ
    · subst hαβ; exact absurd (mem_finsuppDegreeLe.mp hβ) h
    · rfl

private lemma totalDegree_taylorPoly_le {n : ℕ} (f : (Fin n → ℂ) → ℂ) (K : ℕ) :
    (taylorPoly f K).totalDegree ≤ K := by
  refine Finset.sup_le fun α hα ↦ ?_
  have hcoeff := mem_support_iff.mp hα; rw [coeff_taylorPoly] at hcoeff
  split_ifs at hcoeff with h
  · exact (Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)).symm ▸ (Finsupp.degree_eq_sum α ▸ h)
  · exact absurd rfl hcoeff

private lemma homogeneousComponent_taylorPoly {n : ℕ} (f : (Fin n → ℂ) → ℂ) {K d : ℕ}
    (hd : d ≤ K) :
    homogeneousComponent d (taylorPoly f K) =
      ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d,
        monomial α (Complex.holomorphicTaylorCoeff f 0 α) := by
  classical
  ext β; rw [coeff_homogeneousComponent, coeff_sum]; simp only [coeff_monomial]
  by_cases hβ : β.degree = d
  · rw [Finset.sum_eq_single β (fun α _ hαβ ↦ by simp [hαβ.symm])
      (fun hnot ↦ absurd (Finset.mem_finsuppAntidiag.mpr
        ⟨by simpa [Finsupp.degree_eq_sum] using hβ, Finset.subset_univ _⟩) hnot)]
    simp [hβ, coeff_taylorPoly, hd]
  · simp only [hβ, ↓reduceIte]
    exact (Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun hαβ ↦ absurd
      (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_finsuppAntidiag.mp hα).1)
      (hαβ ▸ hβ)).symm

private lemma coeff_X_pow_mul_rename_succ {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (k : ℕ)
    (β : Fin (n + 1) →₀ ℕ) :
    (X (0 : Fin (n + 1)) ^ k * rename Fin.succ q).coeff β =
      if β 0 = k then q.coeff (Finsupp.equivFunOnFinite.symm (β ∘ Fin.succ)) else 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [mul_comm, rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      coeff_monomial]
    by_cases h1 : β = s.mapDomain Fin.succ + Finsupp.single (0 : Fin (n + 1)) k
    · have hβ_k : β 0 = k := by
        simpa [Finsupp.mapDomain_apply, Fin.succ_ne_zero] using
          congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) h1
      have hβ_s : Finsupp.equivFunOnFinite.symm (β ∘ Fin.succ) = s := by
        ext j
        have hmap : (s.mapDomain Fin.succ) j.succ = s j :=
          Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n) s j
        simpa [hmap, Fin.succ_ne_zero] using
          congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f j.succ) h1
      rw [ite_eq_left h1, ite_eq_left hβ_k, hβ_s, coeff_monomial, ite_eq_left rfl]
    · simp only [h1, ↓reduceIte]
      by_cases hbk : β 0 = k
      · simp only [hbk, ↓reduceIte, coeff_monomial]; split_ifs with h2
        · exfalso; apply h1; ext i
          refine Fin.cases (by simp [Finsupp.mapDomain_apply, Fin.succ_ne_zero, hbk])
            (fun j ↦ ?_) i
          have hmap : (s.mapDomain Fin.succ) j.succ = s j :=
            Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n) s j
          simpa [hmap, Fin.succ_ne_zero] using congrArg (fun f : Fin n →₀ ℕ ↦ f j) h2
        · rfl
      · simp [hbk]
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, add_apply]; split_ifs <;> simp

private lemma iSupIndep_linearIndependent_sigma {n K : ℕ}
    (W : Fin (K + 1) → Submodule ℂ (MvPolynomial (Fin n) ℂ)) (hW : iSupIndep W)
    (bW : ∀ d : Fin (K + 1), Module.Basis (Fin (Module.finrank ℂ (W d))) ℂ (W d)) :
    LinearIndependent ℂ (fun x : Σ d : Fin (K + 1), Fin (Module.finrank ℂ (W d)) ↦
      (bW x.1 x.2 : MvPolynomial (Fin n) ℂ)) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hW
  refine linearIndependent_iff'.mpr fun s c hc ⟨d, k⟩ hdk ↦ ?_
  let f : Fin (K + 1) → MvPolynomial (Fin n) ℂ := fun d₀ ↦
    ∑ x ∈ s.filter (fun x ↦ x.1 = d₀), c x • (bW x.1 x.2 : MvPolynomial (Fin n) ℂ)
  have hd0 : f d = 0 := hW Finset.univ f
    (fun _ _ ↦ Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ ((Finset.mem_filter.mp hx).2 ▸ (bW x.1 x.2).property))
    ((Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ x.1) _).trans hc) d
    (Finset.mem_univ d)
  let c_d : Fin (Module.finrank ℂ (W d)) → ℂ := fun j ↦ if ⟨d, j⟩ ∈ s then c ⟨d, j⟩ else 0
  have hd_sum : ∑ j, c_d j • (bW d j : MvPolynomial (Fin n) ℂ) = 0 := by
    rw [show ∑ j, c_d j • (bW d j : MvPolynomial (Fin n) ℂ) = f d by
      simp only [c_d, ite_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero, f]
      exact Finset.sum_bij (fun j _ ↦ ⟨d, j⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
        (fun _ _ _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2)
        (fun ⟨_, j⟩ hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxs, rfl⟩; exact ⟨j, by simpa using hxs, rfl⟩)
        (fun _ _ ↦ rfl)]; exact hd0
  simpa [c_d, hdk] using Fintype.linearIndependent_iff.mp
    ((bW d).linearIndependent.map' (W d).subtype (Submodule.ker_subtype _)) c_d hd_sum k

private lemma taylor_filtration_splitting {n N : ℕ}
    (q₀ : Fin (N + 1) → MvPolynomial (Fin n) ℂ) (K : ℕ)
    (hq₀_deg : ∀ a, (q₀ a).totalDegree ≤ K) :
    let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range q₀)
    let Vfilt : ℕ → Submodule ℂ (MvPolynomial (Fin n) ℂ) := fun d ↦
      V ⊓ ⨅ m < d, LinearMap.ker (homogeneousComponent m : MvPolynomial (Fin n) ℂ →ₗ[ℂ] _)
    ∃ W : ℕ → Submodule ℂ (MvPolynomial (Fin n) ℂ),
      (∀ d ≤ K, W d ≤ Vfilt d) ∧ (∀ d ≤ K, Disjoint (Vfilt (d + 1)) (W d)) ∧
      (∀ d, Module.Finite ℂ (W d)) ∧ V = ⨆ d : Fin (K + 1), W d.val ∧
      iSupIndep (fun d : Fin (K + 1) ↦ W d.val) := by
  intro V Vfilt
  have hVfilt_antitone : Antitone Vfilt := fun _ _ h12 ↦
    inf_le_inf_left V (biInf_mono fun _ hm ↦ hm.trans_le h12)
  have hV0 : Vfilt 0 = V := by simp [Vfilt]
  have hV_top_bot : Vfilt (K + 1) = ⊥ := eq_bot_iff.mpr fun p ⟨hpV, hpker⟩ ↦ by
    have hp_deg : p.totalDegree ≤ K := Submodule.span_induction (fun _ ⟨a, ha⟩ ↦ ha ▸ hq₀_deg a)
      (by simp) (fun _ _ _ _ ha hb ↦ (totalDegree_add _ _).trans (max_le ha hb))
      (fun c _ _ ha ↦ (totalDegree_smul_le c _).trans ha) hpV
    rw [← sum_homogeneousComponent p]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmK : m ≤ K
    · exact LinearMap.mem_ker.mp
        ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hpker m) (Nat.lt_succ_of_le hmK))
    · exact homogeneousComponent_eq_zero m p (by omega)
  have hcomp_exists : ∀ d ≤ K, ∃ W : Submodule ℂ (MvPolynomial (Fin n) ℂ),
      W ≤ Vfilt d ∧ Disjoint (Vfilt (d + 1)) W ∧ Vfilt d ≤ Vfilt (d + 1) ⊔ W := by
    intro d _
    let U' : Submodule ℂ (Vfilt d) := (Vfilt (d + 1)).comap (Vfilt d).subtype
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl U'
    refine ⟨W'.map (Vfilt d).subtype, Submodule.map_subtype_le _ _, ?_, fun x hx ↦ ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨hx1, y, hyW', rfl⟩
      have hy_bot : y ∈ U' ⊓ W' := ⟨hx1, hyW'⟩
      rw [hW'.disjoint.eq_bot, Submodule.mem_bot] at hy_bot; simp [hy_bot]
    · obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
        (hW'.codisjoint.eq_top ▸ Submodule.mem_top : (⟨x, hx⟩ : Vfilt d) ∈ U' ⊔ W')
      rw [← show (u : MvPolynomial (Fin n) ℂ) + w = x from congrArg Subtype.val huw]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right ⟨w, hw, rfl⟩)
  choose W_raw hW_le hW_disj hW_sup using hcomp_exists
  let W : ℕ → Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    fun d ↦ if hd : d ≤ K then W_raw d hd else ⊥
  have hW_sub (d : ℕ) (hd : d ≤ K) : W d ≤ Vfilt d := by simpa [W, hd] using hW_le d hd
  have hW_disjoint (d : ℕ) (hd : d ≤ K) : Disjoint (Vfilt (d + 1)) (W d) := by
    simpa [W, hd] using hW_disj d hd
  have hV_eq_sup (k : ℕ) (hk : k ≤ K + 1) :
      Vfilt (K + 1 - k) = ⨆ d ∈ Finset.Ico (K + 1 - k) (K + 1), W d := by
    induction k with
    | zero => simp [hV_top_bot]
    | succ k ih =>
      have hd_le : K + 1 - (k + 1) ≤ K := by omega
      set d := K + 1 - (k + 1)
      rw [show Finset.Ico d (K + 1) = insert d (Finset.Ico (d + 1) (K + 1)) by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [← show Vfilt (d + 1) = ⨆ x ∈ Finset.Ico (d + 1) (K + 1), W x by
        simpa [show d + 1 = K + 1 - k by omega] using ih (by omega), sup_comm]
      exact le_antisymm (by simpa [W, hd_le] using hW_sup d hd_le)
        (sup_le (hVfilt_antitone (Nat.le_succ d)) (hW_sub d hd_le))
  have hW_fin (d : ℕ) : Module.Finite ℂ (W d) := by
    by_cases hd : d ≤ K
    · have hle : W d ≤ V :=
        (hW_sub d hd).trans (by rw [← hV0]; exact hVfilt_antitone (Nat.zero_le _))
      have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range q₀)
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    · rw [show W d = ⊥ by simp [W, hd]]; infer_instance
  have hV_eq_fin : V = ⨆ d : Fin (K + 1), W d.val := by
    rw [show V = ⨆ d ∈ Finset.range (K + 1), W d by
      simpa [Nat.sub_self, hV0] using hV_eq_sup (K + 1) le_rfl]
    exact le_antisymm
      (iSup₂_le fun d hd ↦ le_iSup (fun d : Fin (K + 1) ↦ W d.val) ⟨d, Finset.mem_range.mp hd⟩)
      (iSup_le fun d ↦ le_iSup₂ (f := fun d _ ↦ W d) d.val (Finset.mem_range.mpr d.isLt))
  have hW_indep : iSupIndep (fun d : Fin (K + 1) ↦ W d.val) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf_mem hf_sum
    have hzero : ∀ m : ℕ, ∀ d ∈ s, d.val < m → f d = 0 := fun m ↦ by
      induction m with
      | zero => intro d _ hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ m ih =>
        intro d hds hdm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hdm with hlt | heq
        · exact ih d hds hlt
        · have hrest : ∑ j ∈ s.filter (fun j ↦ d.val < j.val), f j ∈ Vfilt (d.val + 1) :=
            Submodule.sum_mem _ fun j hj ↦ hVfilt_antitone (Finset.mem_filter.mp hj).2
              (hW_sub j.val (Nat.lt_succ_iff.mp j.isLt) (hf_mem j (Finset.mem_filter.mp hj).1))
          have hlt_zero : ∑ j ∈ s.filter (fun j ↦ j.val < d.val), f j = 0 := Finset.sum_eq_zero
            fun j hj ↦ ih j (Finset.mem_filter.mp hj).1 (heq ▸ (Finset.mem_filter.mp hj).2)
          have hpart : s = insert d (s.filter (fun j ↦ d.val < j.val)) ∪
              s.filter (fun j ↦ j.val < d.val) := by
            ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
            refine ⟨fun hjs ↦ ?_, fun h ↦ by
              rcases h with (rfl | ⟨hjs, _⟩) | ⟨hjs, _⟩ <;> [exact hds; exact hjs; exact hjs]⟩
            rcases lt_trichotomy j.val d.val with h1 | h2 | h3
            · exact Or.inr ⟨hjs, h1⟩
            · exact Or.inl (Or.inl (Fin.ext h2))
            · exact Or.inl (Or.inr ⟨hjs, h3⟩)
          have hdisj1 : Disjoint (insert d (s.filter (fun j ↦ d.val < j.val)))
              (s.filter (fun j ↦ j.val < d.val)) := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
            rw [Finset.mem_insert, Finset.mem_filter] at hj1; rw [Finset.mem_filter] at hj2
            rcases hj1 with rfl | ⟨_, hdj⟩ <;> omega
          rw [hpart, Finset.sum_union hdisj1,
            Finset.sum_insert (fun h ↦ (Finset.mem_filter.mp h).2.false), hlt_zero, add_zero]
            at hf_sum
          have hfd_mem : f d ∈ Vfilt (d.val + 1) ⊓ W d.val :=
            ⟨eq_neg_of_add_eq_zero_left hf_sum ▸ Submodule.neg_mem _ hrest, hf_mem d hds⟩
          rwa [(hW_disjoint d.val (Nat.lt_succ_iff.mp d.isLt)).eq_bot, Submodule.mem_bot] at hfd_mem
    exact fun d hds ↦ hzero (K + 1) d hds d.isLt
  exact ⟨W, hW_sub, hW_disjoint, hW_fin, hV_eq_fin, hW_indep⟩

private lemma basis_change_isUnit_det {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {q₀ pV : Fin (N + 1) → V} (hq₀_li : LinearIndependent ℂ q₀)
    (hpV_li : LinearIndependent ℂ pV) (hpV_mem : ∀ r, pV r ∈ Submodule.span ℂ (Set.range q₀))
    (hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun r ↦
      (⟨pV r, hpV_mem r⟩ : Submodule.span ℂ (Set.range q₀)))) :
    ∃ C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      IsUnit C.det ∧ ∀ r, ∑ a, C r a • q₀ a = pV r := by
  let S := Submodule.span ℂ (Set.range q₀)
  let bV : Module.Basis (Fin (N + 1)) ℂ S := Module.Basis.span hq₀_li
  let pS (r : Fin (N + 1)) : S := ⟨pV r, hpV_mem r⟩
  let C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := fun r a ↦ bV.repr (pS r) a
  have hC_apply (r : Fin (N + 1)) : ∑ a, C r a • q₀ a = pV r := by
    have h2 : ∑ x, bV.repr (pS r) x • (bV x : V) = pV r := by
      have h1 := congrArg Subtype.val (bV.linearCombination_repr (pS r))
      rwa [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
        Submodule.coe_sum] at h1
    have hb_eq (x : Fin (N + 1)) : (bV x : V) = q₀ x := Module.Basis.coe_span_apply hq₀_li x
    simpa [C, hb_eq] using h2
  have hpS_li : LinearIndependent ℂ pS := hpV_li.of_comp S.subtype
  let bP : Module.Basis (Fin (N + 1)) ℂ S := Module.Basis.mk hpS_li hspan
  have hmat : C.transpose = bV.toMatrix bP := by
    ext a r; rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply,
      show bP r = pS r from Module.Basis.mk_apply hpS_li hspan r]
  have hdet_ne : (bV.toMatrix bP).det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congrArg Matrix.det (bV.toMatrix_mul_toMatrix_flip bP)
    rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact ⟨C, by rw [← Matrix.det_transpose, hmat]; exact isUnit_iff_ne_zero.mpr hdet_ne, hC_apply⟩

private lemma exists_taylor_filtration_polys {n N : ℕ}
    (q₀ : Fin (N + 1) → MvPolynomial (Fin n) ℂ) (K : ℕ)
    (hq₀_deg : ∀ a, (q₀ a).totalDegree ≤ K) (hq₀_li : LinearIndependent ℂ q₀) :
    ∃ (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (d : Fin (N + 1) → ℕ),
      IsUnit C.det ∧ (∀ r, d r ≤ K) ∧
      (∀ r, ∀ m < d r, homogeneousComponent m (∑ a, C r a • q₀ a) = 0) ∧
      LinearIndependent ℂ (fun r : Fin (N + 1) ↦
        X (0 : Fin (n + 1)) ^ (K - d r) *
          rename Fin.succ (homogeneousComponent (d r) (∑ a, C r a • q₀ a))) := by
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range q₀)
  let Vfilt : ℕ → Submodule ℂ (MvPolynomial (Fin n) ℂ) := fun d ↦
    V ⊓ ⨅ m < d, LinearMap.ker (homogeneousComponent m : MvPolynomial (Fin n) ℂ →ₗ[ℂ] _)
  obtain ⟨W, hW_sub, hW_disjoint, hW_fin, hV_eq_fin, hW_indep⟩ :=
    taylor_filtration_splitting q₀ K hq₀_deg
  let bW (d : Fin (K + 1)) : Module.Basis (Fin (Module.finrank ℂ (W d.val))) ℂ (W d.val) :=
    Module.finBasis ℂ (W d.val)
  let ι := Σ d : Fin (K + 1), Fin (Module.finrank ℂ (W d.val))
  let vι : ι → MvPolynomial (Fin n) ℂ := fun x ↦ (bW x.1 x.2 : MvPolynomial (Fin n) ℂ)
  have hvι_li : LinearIndependent ℂ vι :=
    iSupIndep_linearIndependent_sigma (fun d ↦ W d.val) hW_indep bW
  have hvι_span : Submodule.span ℂ (Set.range vι) = V := by
    change Submodule.span ℂ (Set.range vι) = Submodule.span ℂ (Set.range q₀); rw [hV_eq_fin]
    refine le_antisymm
      (Submodule.span_le.mpr fun _ ⟨⟨d, k⟩, hx⟩ ↦ hx ▸ Submodule.mem_iSup_of_mem d
          (bW d k).property)
      (iSup_le fun d p hp ↦ ?_)
    have hmap : p ∈ (Submodule.span ℂ (Set.range (bW d))).map (W d.val).subtype :=
      Submodule.mem_map.mpr ⟨⟨p, hp⟩, (bW d).span_eq.symm ▸ Submodule.mem_top, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr (fun _ hx ↦ ?_) hmap
    rcases hx with ⟨_, ⟨k, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨⟨d, k⟩, rfl⟩
  have hcard_ι : Fintype.card ι = N + 1 := by
    have h1 := finrank_span_eq_card hvι_li
    rw [hvι_span, finrank_span_eq_card hq₀_li, Fintype.card_fin] at h1; exact h1.symm
  let e : Fin (N + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
  have hpV_mem (r : Fin (N + 1)) : vι (e r) ∈ V := hvι_span ▸ Submodule.subset_span ⟨e r, rfl⟩
  have hpV_span : ⊤ ≤ Submodule.span ℂ (Set.range fun r ↦ (⟨vι (e r), hpV_mem r⟩ : V)) := by
    intro x _
    have hxV : (x : MvPolynomial (Fin n) ℂ) ∈ Submodule.span ℂ (Set.range (fun r ↦ vι (e r))) := by
      rw [show Set.range (fun r ↦ vι (e r)) = Set.range vι from
        Set.range_comp vι e ▸ by rw [e.range_eq_univ, Set.image_univ], hvι_span]; exact x.property
    rw [show (fun r ↦ vι (e r)) = V.subtype ∘ (fun r ↦ ⟨vι (e r), hpV_mem r⟩) from rfl,
      Set.range_comp, ← Submodule.map_span] at hxV
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hxV; rwa [← Subtype.ext hzy]
  obtain ⟨C, hC_unit, hC_apply⟩ :=
    basis_change_isUnit_det hq₀_li (hvι_li.comp e e.injective) hpV_mem hpV_span
  let d : Fin (N + 1) → ℕ := fun r ↦ (e r).1.val
  have hd_le (r : Fin (N + 1)) : d r ≤ K := Nat.lt_succ_iff.mp (e r).1.isLt
  have hvan (r : Fin (N + 1)) (m : ℕ) (hm : m < d r) :
      homogeneousComponent m (∑ a, C r a • q₀ a) = 0 := by
    rw [hC_apply r]
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
      (hW_sub (d r) (hd_le r) (bW (e r).1 (e r).2).property).2 m) hm)
  have hhom_li : LinearIndependent ℂ (fun r : Fin (N + 1) ↦
      X (0 : Fin (n + 1)) ^ (K - d r) *
        rename Fin.succ (homogeneousComponent (d r) (∑ a, C r a • q₀ a))) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc r₀ ↦ ?_
    have hdeg_split : ∀ m ≤ K, ∑ r ∈ Finset.univ.filter (fun r ↦ d r = m),
        c r • (X (0 : Fin (n + 1)) ^ (K - m) *
          rename Fin.succ (homogeneousComponent m (∑ a, C r a • q₀ a))) = 0 := fun m _ ↦ by
      ext β; rw [AddMonoidAlgebra.coeff_zero, zero_apply]
      by_cases hβ0 : β 0 = K - m
      · have htot := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ ↦ p.coeff β) hc
        rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_sum] at htot
        rw [Finset.sum_filter, coeff_sum, ← htot]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hdr
        · subst hdr; rfl
        · rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
            coeff_X_pow_mul_rename_succ]
          simp [show β 0 ≠ K - d r by have := hd_le r; omega]
      · refine (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun r _ ↦ ?_)
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
          coeff_X_pow_mul_rename_succ]; simp [hβ0]
    set m := d r₀; have hmK : m ≤ K := hd_le r₀
    have hfac : X (0 : Fin (n + 1)) ^ (K - m) * rename Fin.succ (homogeneousComponent m
        (∑ s ∈ Finset.univ.filter (fun s ↦ d s = m), c s • ∑ a, C s a • q₀ a)) = 0 := by
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) (hdeg_split m hmK)
      rw [LinearMap.map_smul_of_tower, map_smul, mul_smul_comm]
    have hzero_comp : homogeneousComponent m
        (∑ s ∈ Finset.univ.filter (fun s ↦ d s = m), c s • ∑ a, C s a • q₀ a) = 0 :=
      (rename_injective Fin.succ (Fin.succ_injective n)) <| by
        simpa using (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (X_ne_zero 0))
    let g : MvPolynomial (Fin n) ℂ :=
      ∑ s ∈ Finset.univ.filter (fun s ↦ d s = m), c s • ∑ a, C s a • q₀ a
    have hg_W : g ∈ W m := Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ <| by
      rw [hC_apply s]; exact (Finset.mem_filter.mp hs).2 ▸ (bW (e s).1 (e s).2).property
    have hg_zero : g = 0 := by
      have hbot : g ∈ Vfilt (m + 1) ⊓ W m := ⟨⟨(hW_sub m hmK hg_W).1,
        (Submodule.mem_iInf _).mpr fun j ↦ (Submodule.mem_iInf _).mpr fun hj ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (hW_sub m hmK hg_W).2 j) hlt
          · exact LinearMap.mem_ker.mpr hzero_comp⟩, hg_W⟩
      rwa [(hW_disjoint m hmK).eq_bot, Submodule.mem_bot] at hbot
    rw [show g = ∑ s ∈ Finset.univ.filter (fun s ↦ d s = m), c s • vι (e s) from
      Finset.sum_congr rfl fun s _ ↦ by rw [hC_apply s]; rfl] at hg_zero
    simpa [m] using Fintype.linearIndependent_iff.mp (hvι_li.comp e e.injective)
      (fun s ↦ if d s = m then c s else 0) (by simpa [Finset.sum_filter] using hg_zero) r₀
  exact ⟨C, d, hC_unit, hd_le, hvan, hhom_li⟩

/-- **Taylor filtration and scaled polynomial lift on a ball**: if `F` is holomorphic on
`Metric.ball 0 r₀` (`0 < r₀`) and its image spans a complex vector subspace of dimension at least
`N + 1`, then there exist `K ≥ 1`, linear functionals
`φ : Fin (N + 1) → (Fin (M + 1) → ℂ) →ₗ[ℂ] ℂ`, and vanishing orders `d : Fin (N + 1) → ℕ` with
`d r ≤ K` such that the Taylor coefficients of `φ r ∘ F` at `0` vanish strictly below order `d r`,
and the homogeneous lifts `X 0 ^ (K - d r) * rename Fin.succ (P r)` (where `P r` is the
degree-`d r` homogeneous Taylor polynomial of `φ r ∘ F`) are linearly independent in
`homogeneousSubmodule (Fin (n + 1)) ℂ K`. -/
theorem exists_taylorFiltration_of_differentiableOn {n M N : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F : (Fin n → ℂ) → (Fin (M + 1) → ℂ)} (hF : DifferentiableOn ℂ F (Metric.ball 0 r₀))
    (hN : N + 1 ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun z : Metric.ball (0 : Fin n → ℂ) r₀ ↦ F z.val))) :
    ∃ (K : ℕ) (φ : Fin (N + 1) → (Fin (M + 1) → ℂ) →ₗ[ℂ] ℂ)
      (d : Fin (N + 1) → ℕ) (P : Fin (N + 1) → MvPolynomial (Fin n) ℂ),
      1 ≤ K ∧ (∀ r, d r ≤ K) ∧
      (∀ r, ∀ α : Fin n → ℕ, (∑ j, α j) < d r →
        Complex.holomorphicTaylorCoeff (fun z ↦ φ r (F z)) 0 α = 0) ∧
      (∀ r, P r = ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag (d r),
        monomial α (Complex.holomorphicTaylorCoeff (fun z ↦ φ r (F z)) 0 α)) ∧
      (∀ r, P r ≠ 0) ∧
      LinearIndependent ℂ (fun r : Fin (N + 1) ↦
        X (0 : Fin (n + 1)) ^ (K - d r) * rename Fin.succ (P r)) := by
  classical
  obtain ⟨zpts, hFz_li⟩ := exists_linearIndependent_comp_of_le_finrank_span hN
  let Wspan : Submodule ℂ (Fin (M + 1) → ℂ) :=
    Submodule.span ℂ (Set.range fun a : Fin (N + 1) ↦ F (zpts a).val)
  obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl Wspan
  let bWspan : Module.Basis (Fin (N + 1)) ℂ Wspan := Module.Basis.span hFz_li
  let projW : (Fin (M + 1) → ℂ) →ₗ[ℂ] Wspan := Wspan.projectionOnto Wcomp hWcomp
  let ψ : Fin (N + 1) → (Fin (M + 1) → ℂ) →ₗ[ℂ] ℂ := fun a ↦ bWspan.coord a ∘ₗ projW
  have hψ_delta (a b : Fin (N + 1)) : ψ a (F (zpts b).val) = if a = b then 1 else 0 := by
    have hmem : F (zpts b).val ∈ Wspan := Submodule.subset_span ⟨b, rfl⟩
    have hbas : (⟨F (zpts b).val, hmem⟩ : Wspan) = bWspan b :=
      Subtype.ext (Module.Basis.coe_span_apply hFz_li b).symm
    simp only [ψ, projW, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hWcomp ⟨_, hmem⟩,
      hbas, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let g₀ : Fin (N + 1) → (Fin n → ℂ) → ℂ := fun a z ↦ ψ a (F z)
  have hg₀_diff (a : Fin (N + 1)) : DifferentiableOn ℂ (g₀ a) (Metric.ball 0 r₀) :=
    (⟨ψ a, LinearMap.continuous_of_finiteDimensional (ψ a)⟩ :
      (Fin (M + 1) → ℂ) →L[ℂ] ℂ).differentiable.comp_differentiableOn hF
  have hcoeff_inj : ∀ c : Fin (N + 1) → ℂ,
      (∀ α : Fin n → ℕ, Complex.holomorphicTaylorCoeff (fun z ↦ ∑ a, c a * g₀ a z) 0 α = 0) →
      c = 0 := fun c hc ↦ by
    let hfun : (Fin n → ℂ) → ℂ := fun z ↦ ∑ a, c a * g₀ a z
    have hh_diff : DifferentiableOn ℂ hfun (Metric.ball 0 r₀) :=
      DifferentiableOn.fun_sum fun a _ ↦ (differentiableOn_const (c a)).mul (hg₀_diff a)
    have hsub : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) (r₀ / 2)) ⊆ Metric.ball 0 r₀ :=
      fun z hz ↦ mem_ball_zero_iff.mpr <| (pi_norm_lt_iff hr₀).mpr fun j ↦
        (mem_closedBall_zero_iff.mp (hz j trivial)).trans_lt (half_lt_self hr₀)
    have hvan : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), hfun z = 0 :=
      Eventually.mono ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball).mem_nhds
        fun j _ ↦ mem_ball_self (half_pos hr₀)) fun z hz ↦
        (Complex.hasSum_holomorphicTaylorCoeff isOpen_ball hh_diff (fun _ ↦ half_pos hr₀) hsub
          hz).unique (hasSum_zero.congr_fun fun α ↦ by
            have hcα : Complex.holomorphicTaylorCoeff hfun 0 α = 0 := hc α
            rw [show (fun _ : Fin n ↦ (0 : ℂ)) = 0 from rfl, hcα, smul_zero])
    have hball_eq := (DifferentiableOn.analyticOnNhd_of_finiteDimensional hh_diff isOpen_ball)
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : Fin n → ℂ) r₀).isPreconnected (mem_ball_self hr₀) hvan
    ext b; simpa [hfun, g₀, hψ_delta] using hball_eq (zpts b).property
  let kerAt (K : ℕ) : Submodule ℂ (Fin (N + 1) → ℂ) :=
    { carrier := {c | ∑ a, c a • taylorPoly (g₀ a) K = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hx hy ⊢
        rw [hx, hy, add_zero]
      smul_mem' := fun k {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum] at hx ⊢; rw [hx, smul_zero] }
  have hker_anti : Antitone kerAt := fun K₁ K₂ hK c hc ↦ by
    change ∑ a, c a • taylorPoly (g₀ a) K₁ = 0
    change ∑ a, c a • taylorPoly (g₀ a) K₂ = 0 at hc
    rw [← taylorPoly_sum Finset.univ c isOpen_ball (mem_ball_self hr₀) hg₀_diff K₁]
    rw [← taylorPoly_sum Finset.univ c isOpen_ball (mem_ball_self hr₀) hg₀_diff K₂] at hc
    ext α; rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_taylorPoly]
    split_ifs with hα
    · have h0 := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff α) hc
      rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_taylorPoly] at h0
      simpa [hα.trans hK] using h0
    · rfl
  have hker_inf_bot : (⨅ K : ℕ, kerAt K) = ⊥ := eq_bot_iff.mpr fun c hc ↦ by
    rw [Submodule.mem_iInf] at hc; rw [Submodule.mem_bot]
    refine hcoeff_inj c fun α ↦ ?_
    let K := ∑ j, α j
    have hK : ∑ a, c a • taylorPoly (g₀ a) K = 0 := hc K
    rw [← taylorPoly_sum Finset.univ c isOpen_ball (mem_ball_self hr₀) hg₀_diff K] at hK
    have h0 := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦
      p.coeff (Finsupp.equivFunOnFinite.symm α)) hK
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_taylorPoly] at h0
    simpa [show (Finsupp.equivFunOnFinite.symm α).degree ≤ K by simp [K, Finsupp.degree_eq_sum]]
      using h0
  have hker_ex : ∃ K : ℕ, 1 ≤ K ∧ kerAt K = ⊥ := by
    by_contra hno; push Not at hno
    obtain ⟨m, ⟨K₀, rfl⟩, hm⟩ := WellFounded.has_min Nat.lt_wfRel.wf
      (Set.range fun K : ℕ ↦ Module.finrank ℂ (kerAt (K + 1))) ⟨_, ⟨0, rfl⟩⟩
    have hinf_eq : (⨅ K : ℕ, kerAt K) = kerAt (K₀ + 1) :=
      le_antisymm (iInf_le kerAt (K₀ + 1)) <| le_iInf fun K ↦ by
        rcases le_or_gt K (K₀ + 1) with hle | hgt
        · exact hker_anti hle
        · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
          exact le_of_eq (Submodule.eq_of_le_of_finrank_eq (hker_anti hgt.le)
            (le_antisymm (Submodule.finrank_mono (hker_anti hgt.le))
              (not_lt.mp fun hlt ↦ hm _ ⟨m, rfl⟩ hlt))).symm
    exact (hno (K₀ + 1) (by omega)) (hinf_eq ▸ hker_inf_bot)
  obtain ⟨K, hK1, hkerK⟩ := hker_ex
  let q₀ : Fin (N + 1) → MvPolynomial (Fin n) ℂ := fun a ↦ taylorPoly (g₀ a) K
  have hq₀_li : LinearIndependent ℂ q₀ := Fintype.linearIndependent_iff.mpr fun c hc a ↦ by
    have hcmem : c ∈ kerAt K := hc; rw [hkerK, Submodule.mem_bot] at hcmem; exact congrFun hcmem a
  obtain ⟨C, d, _, hd_le, hvan, hhom_li⟩ :=
    exists_taylor_filtration_polys q₀ K (fun a ↦ totalDegree_taylorPoly_le (g₀ a) K) hq₀_li
  let φ : Fin (N + 1) → (Fin (M + 1) → ℂ) →ₗ[ℂ] ℂ := fun r ↦ ∑ a, C r a • ψ a
  have htp_eq (r : Fin (N + 1)) : taylorPoly (fun z ↦ φ r (F z)) K = ∑ a, C r a • q₀ a := by
    rw [show (fun z ↦ φ r (F z)) = fun z ↦ ∑ a, C r a * g₀ a z from
      funext fun z ↦ by simp [φ, g₀, smul_eq_mul]]
    exact taylorPoly_sum Finset.univ (C r) isOpen_ball (mem_ball_self hr₀) hg₀_diff K
  let P : Fin (N + 1) → MvPolynomial (Fin n) ℂ := fun r ↦
    homogeneousComponent (d r) (taylorPoly (fun z ↦ φ r (F z)) K)
  have hhom_eq : LinearIndependent ℂ (fun s : Fin (N + 1) ↦
      X (0 : Fin (n + 1)) ^ (K - d s) * rename Fin.succ (P s)) := by
    simpa [P, htp_eq] using hhom_li
  refine ⟨K, φ, d, P, hK1, hd_le, ?_, fun r ↦ homogeneousComponent_taylorPoly _ (hd_le r),
    fun r hPr0 ↦ hhom_eq.ne_zero r (by simp [hPr0]), hhom_eq⟩
  · intro r α hα
    let α' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    have hα'_deg : α'.degree < d r := by simpa [α', Finsupp.degree_eq_sum] using hα
    have h0 := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff α')
      ((htp_eq r).symm ▸ hvan r α'.degree hα'_deg)
    rw [coeff_homogeneousComponent, coeff_taylorPoly] at h0
    simp only [↓reduceIte, hα'_deg.le.trans (hd_le r),
      AddMonoidAlgebra.coeff_zero, zero_apply] at h0
    simpa [α'] using h0

end TaylorFiltration

/-! ### 4. Holomorphic Green hyperplane restriction -/

section HolomorphicGreen

private lemma exists_points_det_ne_zero_of_linearIndependent {α : Type*} :
    ∀ {k : ℕ} {u : Fin k → α → ℂ}, LinearIndependent ℂ u →
      ∃ y : Fin k → α, (Matrix.of fun s t : Fin k ↦ u s (y t)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | k + 1, u, hu => by
    obtain ⟨y', hy'⟩ := exists_points_det_ne_zero_of_linearIndependent
      (hu.comp Fin.succ (Fin.succ_injective k))
    let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun s t ↦ u s.succ (y' t)
    let row0 : Fin k → ℂ := fun t ↦ u 0 (y' t)
    let coeffVec : Fin k → ℂ := A⁻¹.transpose.mulVec row0
    let g : α → ℂ := fun x ↦ u 0 x - ∑ r : Fin k, coeffVec r * u r.succ x
    have hg_ne : g ≠ 0 := fun hg0 ↦ by
      let c0 : Fin (k + 1) → ℂ := Fin.cons (1 : ℂ) (fun r : Fin k ↦ -coeffVec r)
      have hcomb : ∑ s : Fin (k + 1), c0 s • u s = 0 := by
        rw [Fin.sum_univ_succ]; ext x
        have hx := congrFun hg0 x
        simpa [c0, g, sub_eq_add_neg, Finset.sum_neg_distrib] using hx
      simpa [c0] using Fintype.linearIndependent_iff.mp hu c0 hcomb 0
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg_ne
    let y : Fin (k + 1) → α := Fin.cons y₀ y'
    refine ⟨y, ?_⟩
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun s t ↦ u s (y t)
    have hA_row : A.vecMul coeffVec = row0 := by
      have hmul : A.transpose * (A⁻¹).transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hy'),
          Matrix.transpose_one]
      rw [← Matrix.mulVec_transpose]; dsimp only [coeffVec]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have hM_li : LinearIndependent ℂ M.row := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hc0 : c 0 * u 0 y₀ + ∑ r : Fin k, c r.succ * u r.succ y₀ = 0 := by
        simpa [M, y, Fin.sum_univ_succ] using congrFun hc 0
      have hct (t : Fin k) : c 0 * u 0 (y' t) + ∑ r : Fin k, c r.succ * u r.succ (y' t) = 0 := by
        simpa [M, y, Fin.sum_univ_succ] using congrFun hc t.succ
      have hkill (t : Fin k) :
          ∑ r : Fin k, (c r.succ + c 0 * coeffVec r) * u r.succ (y' t) = 0 := by
        have hdot : ∑ r : Fin k, coeffVec r * u r.succ (y' t) = u 0 (y' t) := by
          simpa [A, Matrix.vecMul, dotProduct, Matrix.of_apply, row0] using congrFun hA_row t
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
        rw [← Finset.mul_sum, hdot, add_comm]; exact hct t
      have hc'_zero : ∀ r : Fin k, c r.succ + c 0 * coeffVec r = 0 := by
        have hA_li : LinearIndependent ℂ (fun r : Fin k ↦ A r) :=
          Matrix.linearIndependent_rows_of_det_ne_zero hy'
        exact Fintype.linearIndependent_iff.mp hA_li (fun r ↦ c r.succ + c 0 * coeffVec r)
          (funext fun t ↦ by simpa [A] using hkill t)
      have hc_succ (r : Fin k) : c r.succ = -(c 0 * coeffVec r) :=
        eq_neg_of_add_eq_zero_left (hc'_zero r)
      have hc0_g : c 0 * g y₀ = 0 := by
        calc c 0 * g y₀ = c 0 * u 0 y₀ + ∑ r : Fin k, (-(c 0 * coeffVec r)) * u r.succ y₀ := by
              simp only [g, sub_eq_add_neg, mul_add, mul_neg, Finset.mul_sum,
                Finset.sum_neg_distrib, neg_mul, mul_assoc]
          _ = c 0 * u 0 y₀ + ∑ r : Fin k, c r.succ * u r.succ y₀ := by
              congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hc_succ r]
          _ = 0 := hc0
      have hc0_eq : c 0 = 0 := (mul_eq_zero.mp hc0_g).resolve_right hy₀
      exact Fin.cases hc0_eq (fun r ↦ by simp [hc_succ r, hc0_eq])
    exact ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hM_li)).ne_zero

private lemma dehomog_homogeneous_linearIndependent {n' k K : ℕ}
    {q : Fin k → MvPolynomial (Fin (n' + 1)) ℂ} (hq_hom : ∀ s, (q s).IsHomogeneous K)
    (hq_li : LinearIndependent ℂ q) {j₀ : Fin (n' + 1)} :
    LinearIndependent ℂ (fun s : Fin k ↦ fun y : Fin n' → ℂ ↦
      eval (j₀.insertNth (1 : ℂ) y) (q s)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc s ↦ ?_
  let Q : MvPolynomial (Fin (n' + 1)) ℂ := ∑ r, c r • q r
  have hQ_eval : ∀ x : Fin (n' + 1) → ℂ, x j₀ ≠ 0 → eval x Q = 0 := fun x hxj₀ ↦ by
    let y : Fin n' → ℂ := fun m ↦ x (j₀.succAbove m) / x j₀
    have hx_eq : x = x j₀ • j₀.insertNth (1 : ℂ) y := by
      ext i; refine Fin.succAboveCases j₀ (by simp) (fun m ↦ ?_) i
      simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, y]; field_simp [hxj₀]
    have hsmul_eval : eval (x j₀ • j₀.insertNth (1 : ℂ) y) Q =
        x j₀ ^ K * eval (j₀.insertNth (1 : ℂ) y) Q := by
      simp only [eval_eq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hdeg : (∑ i ∈ α.support, α i) = K := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using
          (IsHomogeneous.sum _ _ _ fun r _ ↦ by rw [smul_eq_C_mul]; exact (hq_hom r).C_mul (c r))
            (mem_support_iff.mp hα)
      rw [Finset.prod_pow_eq_pow_sum, hdeg]; ring
    rw [hx_eq, hsmul_eval, show eval (j₀.insertNth (1 : ℂ) y) Q = 0 by
      simpa [Q] using congrFun hc y, mul_zero]
  have hQ_poly : Q = 0 := by
    by_contra hQ0; obtain ⟨x, hx⟩ := (MvPolynomial.dense_setOf_eval_ne_zero Q hQ0).nonempty
    refine hx (if hxj₀ : x j₀ = 0 then ?_ else hQ_eval x hxj₀)
    have hcont : Continuous fun t : ℂ ↦ eval (Function.update x j₀ t) Q :=
      continuous_finsetSum _ fun α _ ↦ continuous_const.mul <| continuous_finsetProd _ fun i _ ↦ by
        by_cases hij : i = j₀
        · subst hij; simpa using (continuous_pow (α i) : Continuous fun t : ℂ ↦ t ^ α i)
        · simp only [Function.update_of_ne hij]; exact continuous_const
    have h0 := tendsto_nhds_unique
      ((hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((eventually_nhdsWithin_of_forall
        fun t (ht : t ∈ ({(0 : ℂ)}ᶜ : Set ℂ)) ↦ hQ_eval _ (by simpa using ht)).mono
        fun _ ht ↦ ht.symm))
    rwa [show Function.update x j₀ 0 = x by ext i; by_cases hi : i = j₀ <;> simp [hi, hxj₀]] at h0
  exact Fintype.linearIndependent_iff.mp hq_li c hQ_poly s

private lemma tendsto_inv_pow_mul_taylor_ball {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : (Fin n → ℂ) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 r₀))
    {d : ℕ} (hvan : ∀ α : Fin n → ℕ, (∑ j, α j) < d → Complex.holomorphicTaylorCoeff g 0 α = 0)
    (w : Fin n → ℂ) :
    let P : MvPolynomial (Fin n) ℂ :=
      ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d,
        monomial α (Complex.holomorphicTaylorCoeff g 0 α)
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ ^ d * g ((t : ℂ) • w)) (𝓝[>] 0) (𝓝 (eval w P)) := by
  intro P
  let M : ℝ := ‖w‖ + 1; have hM : 0 < M := by positivity
  let R : ℝ := r₀ / (2 * M); have hR_pos : 0 < R := by positivity
  let Rvec : Fin n → ℝ := fun _ ↦ R * M
  have hRvec_pos (j : Fin n) : 0 < Rvec j := mul_pos hR_pos hM
  have hsub : (univ.pi fun j : Fin n ↦ closedBall (0 : ℂ) (Rvec j)) ⊆ Metric.ball 0 r₀ := by
    intro z hz; rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]; intro j
    have hzj : ‖z j‖ ≤ R * M := mem_closedBall_zero_iff.mp (hz j trivial)
    rw [show R * M = r₀ / 2 by dsimp [R]; field_simp [hM.ne']] at hzj; linarith [half_lt_self hr₀]
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun j ↦
    isCompact_sphere (0 : ℂ) (Rvec j)).exists_bound_of_continuousOn
    (hg.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  let B₀ := max B 0
  have hcauchy (α : Fin n → ℕ) :
      ‖Complex.holomorphicTaylorCoeff g 0 α‖ ≤ B₀ * (R * M)⁻¹ ^ (∑ j, α j) := by
    have h1 := Complex.norm_holomorphicTaylorCoeff_le isOpen_ball hg hRvec_pos hsub
      (fun ζ hζ ↦ (hB ζ hζ).trans (le_max_left B 0)) α
    dsimp only [Rvec] at h1; rwa [Finset.prod_pow_eq_pow_sum] at h1
  have hw_lt (j : Fin n) : ‖w j‖ < M := (norm_le_pi_norm w j).trans_lt (lt_add_one _)
  let q : (Fin n → ℕ) → ℂ := fun α ↦ (∏ j, w j ^ α j) * Complex.holomorphicTaylorCoeff g 0 α
  have hq_bound (α : Fin n → ℕ) : ‖q α‖ ≤ B₀ * R⁻¹ ^ (∑ j, α j) := by
    have hprod : ‖∏ j, w j ^ α j‖ ≤ M ^ (∑ j, α j) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      gcongr with j; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw_lt j).le _
    calc ‖q α‖ = ‖∏ j, w j ^ α j‖ * ‖Complex.holomorphicTaylorCoeff g 0 α‖ := norm_mul _ _
      _ ≤ M ^ (∑ j, α j) * (B₀ * (R * M)⁻¹ ^ (∑ j, α j)) :=
        mul_le_mul hprod (hcauchy α) (norm_nonneg _) (by positivity)
      _ = B₀ * R⁻¹ ^ (∑ j, α j) := by
        rw [mul_left_comm, ← mul_pow, show M * (R * M)⁻¹ = R⁻¹ by field_simp [hM.ne']]
  have hq_summable {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
      Summable (fun α : Fin n → ℕ ↦ r ^ (∑ j, α j) * ‖q α‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hr0 _) (norm_nonneg _))
      (fun α ↦ (mul_le_mul_of_nonneg_left (hq_bound α) (pow_nonneg hr0 _)).trans_eq (by
        rw [Finset.prod_pow_eq_pow_sum, div_eq_mul_inv, mul_pow]; ring))
      ((TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin n ↦ r / R) fun _ ↦ by
        rw [Real.norm_of_nonneg (div_nonneg hr0 hR_pos.le), div_lt_one hR_pos]
        exact hrR).summable.mul_left B₀)
  have hg_hasSum (z : ℂ) (hz : ‖z‖ < R) :
      HasSum (fun α : Fin n → ℕ ↦ z ^ (∑ j, α j) * q α) (g (z • w)) := by
    have hzm : z • w ∈ univ.pi fun j : Fin n ↦ ball (0 : ℂ) (Rvec j) := fun j _ ↦ by
      rw [mem_ball_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hw_lt j).le (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hz hM)
    refine (Complex.hasSum_holomorphicTaylorCoeff isOpen_ball hg hRvec_pos hsub hzm).congr_fun
      fun α ↦ ?_
    simp only [sub_zero, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, q]
    rw [mul_assoc]; rfl
  let Sd : Finset (Fin n → ℕ) := ((Finset.univ : Finset (Fin n)).finsuppAntidiag d).map
    ⟨Finsupp.equivFunOnFinite, Finsupp.equivFunOnFinite.injective⟩
  have hmem_Sd (α : Fin n → ℕ) : α ∈ Sd ↔ ∑ j, α j = d := by
    simp only [Sd, Finset.mem_map, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hβ, heq⟩ ↦ heq ▸ hβ,
      fun hsum ↦ ⟨Finsupp.equivFunOnFinite.symm α, by simpa using hsum, by simp⟩⟩
  have hg_split (z : ℂ) (hz0 : z ≠ 0) (hzR : ‖z‖ < R) :
      z⁻¹ ^ d * g (z • w) - eval w P =
        ∑' α : Fin n → ℕ, if ∑ j, α j ≤ d then (0 : ℂ) else z ^ (∑ j, α j - d) * q α := by
    have hp_eval : eval w P = ∑ α ∈ Sd, q α := by
      simp only [P, Sd, map_sum, eval_monomial, Finset.sum_map, Function.Embedding.coeFn_mk]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_comm]; congr 1; rw [Finsupp.prod_fintype _ _ (by simp)]; rfl
    have hsum2 : HasSum (fun α : Fin n → ℕ ↦ if α ∈ Sd then q α else 0) (eval w P) := by
      rw [← show ∑ α ∈ Sd, (if α ∈ Sd then q α else 0) = eval w P from
        (Finset.sum_congr rfl fun α hα ↦ by simp [hα]).trans hp_eval.symm]
      exact hasSum_sum_of_ne_finset_zero fun α hα ↦ by simp [hα]
    refine (((hg_hasSum z hzR).mul_left (z⁻¹ ^ d)).sub hsum2).tsum_eq.symm.trans
      (tsum_congr fun α ↦ ?_)
    by_cases hlt : ∑ j, α j < d
    · simp [hlt.le, show α ∉ Sd from fun hm ↦ by linarith [(hmem_Sd α).mp hm], q, hvan α hlt]
    · by_cases heq : ∑ j, α j = d
      · simp only [heq, le_refl, ↓reduceIte, (hmem_Sd α).mpr heq]
        rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, one_mul, sub_self]
      · have hgt : d < ∑ j, α j := by omega
        simp only [not_le.mpr hgt, ↓reduceIte,
          show α ∉ Sd from fun hm ↦ heq ((hmem_Sd α).mp hm), sub_zero]
        rw [← mul_assoc, inv_pow, mul_comm (z ^ d)⁻¹, pow_sub₀ _ hz0 hgt.le]
  let S_tail : ℝ := ∑' α : Fin n → ℕ, (R / 2) ^ (∑ j, α j) * ‖q α‖
  have hS_tail_sum := hq_summable (by positivity) (half_lt_self hR_pos)
  have hbound (t : ℝ) (ht0 : 0 < t) (htR : t ≤ R / 2) :
      ‖(t : ℂ)⁻¹ ^ d * g ((t : ℂ) • w) - eval w P‖ ≤ t * (2 / R) ^ (d + 1) * S_tail := by
    rw [hg_split (t : ℂ) (Complex.ofReal_ne_zero.mpr ht0.ne') (by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact htR.trans_lt (half_lt_self hR_pos))]
    let tailTerm : (Fin n → ℕ) → ℂ := fun α ↦
      if ∑ j, α j ≤ d then 0 else (t : ℂ) ^ (∑ j, α j - d) * q α
    have htail_norm (α : Fin n → ℕ) :
        ‖tailTerm α‖ ≤ t * (2 / R) ^ (d + 1) * ((R / 2) ^ (∑ j, α j) * ‖q α‖) := by
      dsimp only [tailTerm]; split_ifs with hle
      · rw [norm_zero]; positivity
      · have hgt : d + 1 ≤ ∑ j, α j := by omega
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        have hpow : t ^ (∑ j, α j - d) ≤ t * (R / 2) ^ (∑ j, α j - (d + 1)) := by
          rw [show ∑ j, α j - d = 1 + (∑ j, α j - (d + 1)) by omega, pow_add, pow_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htR _) ht0.le
        have hinv : (2 / R) ^ (d + 1) * (R / 2) ^ (d + 1) = 1 := by
          rw [← mul_pow, show (2 / R) * (R / 2) = 1 by field_simp [hR_pos.ne'], one_pow]
        calc t ^ (∑ j, α j - d) * ‖q α‖ ≤ t * (R / 2) ^ (∑ j, α j - (d + 1)) * ‖q α‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = t * (2 / R) ^ (d + 1) * ((R / 2) ^ (∑ j, α j) * ‖q α‖) := by
              rw [show (R / 2) ^ (∑ j, α j) = (R / 2) ^ (d + 1) * (R / 2) ^ (∑ j, α j - (d + 1))
                by rw [← pow_add, Nat.add_sub_cancel' hgt],
                show t * (R / 2) ^ (∑ j, α j - (d + 1)) * ‖q α‖ =
                  t * ((2 / R) ^ (d + 1) * (R / 2) ^ (d + 1)) *
                    ((R / 2) ^ (∑ j, α j - (d + 1)) * ‖q α‖) by rw [hinv]; ring]; ring
    have htail_sum : Summable (fun α ↦ ‖tailTerm α‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_norm (hS_tail_sum.mul_left _)
    calc ‖∑' α, tailTerm α‖ ≤ ∑' α, ‖tailTerm α‖ := norm_tsum_le_tsum_norm htail_sum
      _ ≤ ∑' α, t * (2 / R) ^ (d + 1) * ((R / 2) ^ (∑ j, α j) * ‖q α‖) :=
        htail_sum.tsum_le_tsum htail_norm (hS_tail_sum.mul_left _)
      _ = t * (2 / R) ^ (d + 1) * S_tail := tsum_mul_left
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_nhdsWithin_iff.mpr ?_
  let C := (2 / R) ^ (d + 1) * S_tail + 1
  have hC : 0 < C := by
    have hS_nn : 0 ≤ S_tail :=
      tsum_nonneg fun α : Fin n → ℕ ↦ mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg (q α))
    positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (lt_min (half_pos hR_pos) (div_pos hε hC))] with t ht ht0
  have ht_lt : t < min (R / 2) (ε / C) := by
    simpa [Real.norm_of_nonneg ht0.le] using mem_ball_zero_iff.mp ht
  rw [dist_eq_norm]
  calc ‖(t : ℂ)⁻¹ ^ d * g ((t : ℂ) • w) - eval w P‖
      ≤ t * (2 / R) ^ (d + 1) * S_tail := hbound t ht0 (ht_lt.trans_le (min_le_left _ _)).le
    _ ≤ t * C := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) ht0.le
    _ < (ε / C) * C := mul_lt_mul_of_pos_right (ht_lt.trans_le (min_le_right _ _)) hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

private lemma isHomogeneous_sum_finsuppAntidiag {n d : ℕ} (c : (Fin n → ℕ) → ℂ) :
    (∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d, monomial α (c α)).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hdeg : α.degree = d := by
    simpa [Finsupp.degree_eq_sum] using (Finset.mem_finsuppAntidiag.mp hα).1
  exact isHomogeneous_monomial (c α)
    (by simpa [Finsupp.weight_apply, Finsupp.degree_eq_sum] using hdeg)

private lemma isHomogeneous_X_zero_pow_mul_rename_succ {n K d : ℕ} (hd : d ≤ K)
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d) :
    (X (0 : Fin (n + 1)) ^ (K - d) * rename Fin.succ P).IsHomogeneous K := by
  have h1 : ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ (K - d)).IsHomogeneous
      (K - d) := by simpa using (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow (K - d)
  simpa [Nat.sub_add_cancel hd] using h1.mul (hP.rename_isHomogeneous :
    (rename (Fin.succ : Fin n → Fin (n + 1)) P).IsHomogeneous d)

/-- **Local ball holomorphic Green hyperplane restriction**: on a ball `Metric.ball 0 r₀ ⊂ ℂⁿ`
(`1 ≤ n`), if `F : (Fin n → ℂ) → (Fin (M + 1) → ℂ)` is holomorphic and its image spans a complex
subspace of dimension at least `N + 1`, then near any nonzero `b' : Fin n → ℂ` (meaning in any open
neighborhood `V_a` of `Fin.cons 0 b'` in `ℂ^{n+1}`) there exists `a ∈ V_a` with `Fin.tail a ≠ 0`
and `k = PaperLib.Nat.macaulayLowerDual n N + 1` points `z t ∈ ball 0 r₀` on the affine hyperplane
`a 0 + ∑ j, a (Fin.succ j) * z t j = 0` whose images `F (z t)` are `ℂ`-linearly independent. -/
theorem local_ball_hyperplane_restriction {n M N : ℕ} (hn : 1 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F : (Fin n → ℂ) → (Fin (M + 1) → ℂ)} (hF : DifferentiableOn ℂ F (Metric.ball 0 r₀))
    (hN : N + 1 ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun z : Metric.ball (0 : Fin n → ℂ) r₀ ↦ F z.val)))
    {b' : Fin n → ℂ} (hb' : b' ≠ 0) {V_a : Set (Fin (n + 1) → ℂ)} (hVa_open : IsOpen V_a)
    (hVa_mem : Fin.cons (0 : ℂ) b' ∈ V_a) :
    ∃ (a : Fin (n + 1) → ℂ) (z : Fin (PaperLib.Nat.macaulayLowerDual n N + 1) → Fin n → ℂ),
      a ∈ V_a ∧ Fin.tail a ≠ 0 ∧ (∀ t, z t ∈ Metric.ball 0 r₀) ∧
      (∀ t, a 0 + ∑ j : Fin n, a (Fin.succ j) * z t j = 0) ∧
      LinearIndependent ℂ (fun t ↦ F (z t)) := by
  classical
  obtain ⟨K, φ, d, P, hK1, hd_le, hvan, hP_eq, _, hhom_li⟩ :=
    exists_taylorFiltration_of_differentiableOn hr₀ hF hN
  let Q₀ : Fin (N + 1) → homogeneousSubmodule (Fin (n + 1)) ℂ K := fun r ↦
    ⟨X (0 : Fin (n + 1)) ^ (K - d r) * rename Fin.succ (P r),
      (mem_homogeneousSubmodule K _).mpr (isHomogeneous_X_zero_pow_mul_rename_succ (hd_le r)
        (by rw [hP_eq r]; exact isHomogeneous_sum_finsuppAntidiag _))⟩
  let W : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ K) := Submodule.span ℂ (Set.range Q₀)
  have hQ₀_li : LinearIndependent ℂ Q₀ :=
    hhom_li.of_comp (homogeneousSubmodule (Fin (n + 1)) ℂ K).subtype
  obtain ⟨Qpoly, hQpoly_ne, hQpoly_gen⟩ :=
    PaperLib.MvPolynomial.exists_eval_ne_zero_hyperplaneRestrict_finrank_ge
      hn hK1 (by rw [finrank_span_eq_card hQ₀_li, Fintype.card_fin])
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb'
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hVa_open (Fin.cons 0 b') hVa_mem
  let δ := min δ₀ ‖b' j₀‖
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (norm_pos_iff.mpr hj₀)
  obtain ⟨a, ha_ball, ha_Q⟩ :=
    (MvPolynomial.dense_setOf_eval_ne_zero Qpoly hQpoly_ne).inter_open_nonempty
      (Metric.ball (Fin.cons 0 b') (δ / 2)) isOpen_ball
      ⟨Fin.cons 0 b', mem_ball_self (half_pos hδ_pos)⟩
  have haj₀ : a (Fin.succ j₀) ≠ 0 := fun h0 ↦ by
    have hle : ‖b' j₀‖ ≤ dist a (Fin.cons (0 : ℂ) b') := by
      simpa [dist_eq_norm, h0] using dist_le_pi_dist a (Fin.cons (0 : ℂ) b') (Fin.succ j₀)
    linarith [mem_ball.mp ha_ball, min_le_right δ₀ ‖b' j₀‖]
  let Rpoly : Fin (N + 1) → homogeneousSubmodule (Fin n) ℂ K := fun r ↦
    PaperLib.MvPolynomial.hyperplaneSubstHomogeneous a (Fin.succ j₀) K (Q₀ r)
  have hk_le_span : PaperLib.Nat.macaulayLowerDual n N + 1 ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun r ↦ (Rpoly r : MvPolynomial (Fin n) ℂ))) := by
    have hfin_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range Rpoly)) = Module.finrank ℂ
        (Submodule.span ℂ (Set.range fun r ↦ (Rpoly r : MvPolynomial (Fin n) ℂ))) := by
      rw [(Submodule.equivMapOfInjective (homogeneousSubmodule (Fin n) ℂ K).subtype
        Subtype.coe_injective (Submodule.span ℂ (Set.range Rpoly))).finrank_eq,
        Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hfin_eq, show Submodule.span ℂ (Set.range Rpoly) =
        W.map (PaperLib.MvPolynomial.hyperplaneSubstHomogeneous a (Fin.succ j₀) K) by
        rw [Submodule.map_span, ← Set.range_comp]; rfl,
      ← PaperLib.MvPolynomial.finrank_hyperplaneRestrictImage_eq_finrank_map a haj₀ W]
    exact hQpoly_gen a (fun h ↦ haj₀ (congrFun h _)) ha_Q
  obtain ⟨idx, hidx_li⟩ := exists_linearIndependent_comp_of_le_finrank_span hk_le_span
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hdehomog := dehomog_homogeneous_linearIndependent (j₀ := (0 : Fin (n' + 1)))
    (q := fun s ↦ (Rpoly (idx s) : MvPolynomial (Fin (n' + 1)) ℂ))
    (fun s ↦ (mem_homogeneousSubmodule K _).mp (Rpoly (idx s)).property) hidx_li
  obtain ⟨y_t, hy_det⟩ := exists_points_det_ne_zero_of_linearIndependent hdehomog
  let k := PaperLib.Nat.macaulayLowerDual (n' + 1) N + 1
  let w : Fin k → Fin (n' + 1) → ℂ := fun t ↦ j₀.insertNth
    (-(a (Fin.succ j₀))⁻¹ * (a 0 + ∑ m : Fin n', a (Fin.succ (j₀.succAbove m)) * y_t t m)) (y_t t)
  have hw_orth (t : Fin k) : a 0 + ∑ j : Fin (n' + 1), a (Fin.succ j) * w t j = 0 := by
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    field_simp [haj₀]; ring
  have heval_R_eq_P (s : Fin k) (t : Fin k) :
      eval ((0 : Fin (n' + 1)).insertNth (1 : ℂ) (y_t t))
        (Rpoly (idx s) : MvPolynomial (Fin (n' + 1)) ℂ) = eval (w t) (P (idx s)) := by
    let xLift : Fin (n' + 2) → ℂ := Fin.cons (1 : ℂ) (w t)
    have h0 : (Fin.succ j₀).succAbove (0 : Fin (n' + 1)) = (0 : Fin (n' + 2)) := by
      simp [Fin.succAbove]
    have hsucc (m : Fin n') :
        (Fin.succ j₀).succAbove (Fin.succ m) = Fin.succ (j₀.succAbove m) := by
      simp [Fin.succAbove]; split_ifs <;> simp_all [Fin.lt_def]
    have hxLift_orth : xLift (Fin.succ j₀) = -(a (Fin.succ j₀))⁻¹ *
        ∑ m : Fin (n' + 1), a ((Fin.succ j₀).succAbove m) * xLift ((Fin.succ j₀).succAbove m) := by
      simp only [xLift, Fin.cons_succ, w, Fin.insertNth_apply_same, Fin.sum_univ_succ, h0,
        Fin.cons_zero]
      simp_rw [hsucc, Fin.cons_succ, Fin.insertNth_apply_succAbove]; ring
    have hsub_val (m : Fin (n' + 1)) :
        Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) (y_t t) m = xLift ((Fin.succ j₀).succAbove m) :=
      Fin.cases (by simp [h0, xLift]) (fun m' ↦ by simp [hsucc, xLift, w]) m
    have hhom : ((eval (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (n' + 1)) (1 : ℂ) (y_t t))).comp
        (PaperLib.MvPolynomial.hyperplaneSubst a (Fin.succ j₀)).toRingHom) = eval xLift :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦
        Fin.succAboveCases (Fin.succ j₀) (by simp [hxLift_orth, hsub_val])
          (fun m ↦ by simp [hsub_val]) i
    have heval_subst : eval (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (n' + 1)) (1 : ℂ) (y_t t))
        (PaperLib.MvPolynomial.hyperplaneSubst a (Fin.succ j₀) (Q₀ (idx s)).val) =
        eval xLift (Q₀ (idx s)).val :=
      RingHom.congr_fun hhom (Q₀ (idx s)).val
    simp only [Rpoly, PaperLib.MvPolynomial.coe_hyperplaneSubstHomogeneous]
    rw [heval_subst]
    simp only [Q₀, map_mul, map_pow, eval_X, xLift, Fin.cons_zero, one_pow, one_mul, eval_rename]
    rw [show xLift ∘ Fin.succ = w t from funext fun j ↦ by simp [xLift]]
  have hP_det : (Matrix.of fun s t : Fin k ↦ eval (w t) (P (idx s))).det ≠ 0 := by
    convert hy_det using 2; ext s t; exact (heval_R_eq_P s t).symm
  have hdet_cont : Continuous fun A : Fin k → Fin k → ℂ ↦ (Matrix.of A).det := by
    simp_rw [Matrix.det_apply']
    exact continuous_finsetSum _ fun σ _ ↦ Continuous.mul continuous_const <|
      continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i))
  let Mval : ℝ → Fin k → Fin k → ℂ := fun eps s t ↦
    (eps : ℂ)⁻¹ ^ d (idx s) * φ (idx s) (F ((eps : ℂ) • w t))
  have hM_tend : Tendsto Mval (𝓝[>] (0 : ℝ))
      (𝓝 (fun s t : Fin k ↦ eval (w t) (P (idx s)))) := tendsto_pi_nhds.mpr fun s ↦
    tendsto_pi_nhds.mpr fun t ↦ by
      rw [hP_eq (idx s)]
      exact tendsto_inv_pow_mul_taylor_ball hr₀
        ((⟨φ (idx s), LinearMap.continuous_of_finiteDimensional _⟩ :
          (Fin (M + 1) → ℂ) →L[ℂ] ℂ).differentiable.comp_differentiableOn hF) (hvan (idx s)) (w t)
  let aEps : ℝ → Fin (n' + 2) → ℂ := fun eps ↦ Fin.cons ((eps : ℂ) * a 0) (Fin.tail a)
  have hev_va : ∀ᶠ eps : ℝ in 𝓝[>] 0, aEps eps ∈ V_a := by
    let target : Fin (n' + 2) → ℂ := Fin.cons (0 : ℂ) b'
    have ha0_mem : aEps 0 ∈ V_a := hδ₀_sub <| mem_ball.mpr <|
      (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr <| Fin.cases (by simp [aEps])
        (fun j ↦ by simpa [aEps, target, Fin.tail] using dist_le_pi_dist a target j.succ))
        (mem_ball.mp ha_ball)).trans_le ((half_le_self hδ_pos.le).trans (min_le_left _ _))
    exact nhdsWithin_le_nhds ((continuous_pi <| Fin.cases
      (Continuous.mul Complex.continuous_ofReal continuous_const)
      (fun _ ↦ continuous_const)).continuousAt.preimage_mem_nhds (hVa_open.mem_nhds ha0_mem))
  have hev_ball : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ t : Fin k, (eps : ℂ) • w t ∈ Metric.ball (0 : Fin (n' + 1) → ℂ) r₀ :=
    eventually_all.mpr fun t ↦ nhdsWithin_le_nhds <|
      (Complex.continuous_ofReal.smul continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x := (0 : Fin (n' + 1) → ℂ)) hr₀))
  obtain ⟨eps, ⟨hdet_eps, hball_eps, hva_eps⟩, _⟩ :=
    ((((hdet_cont.continuousAt.tendsto.comp hM_tend).eventually
      (isOpen_ne.mem_nhds hP_det)).and (hev_ball.and hev_va)).and self_mem_nhdsWithin).exists
  refine ⟨aEps eps, fun t ↦ (eps : ℂ) • w t, hva_eps,
    fun htail ↦ haj₀ (by simpa [aEps, Fin.tail] using congrFun htail j₀), hball_eps, fun t ↦ ?_, ?_⟩
  · simp only [aEps, Fin.cons_zero, Fin.cons_succ, Fin.tail, Pi.smul_apply, smul_eq_mul]
    rw [show (eps : ℂ) * a 0 + ∑ j : Fin (n' + 1), a j.succ * ((eps : ℂ) * w t j) =
        (eps : ℂ) * (a 0 + ∑ j : Fin (n' + 1), a j.succ * w t j) by
        rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      hw_orth t, mul_zero]
  · let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun s t ↦ φ (idx s) (F ((eps : ℂ) • w t))
    have hB_det : B.det ≠ 0 := fun hB0 ↦ hdet_eps <| by
      dsimp only [Function.comp_apply]
      rw [show Matrix.of (Mval eps) = Matrix.diagonal (fun s ↦ (eps : ℂ)⁻¹ ^ d (idx s)) * B by
        ext s t; simp [Mval, B, Matrix.diagonal_mul], Matrix.det_mul, hB0, mul_zero]
    have hB_li := Matrix.linearIndependent_cols_of_det_ne_zero hB_det
    refine Fintype.linearIndependent_iff.mpr fun c hc t ↦
      Fintype.linearIndependent_iff.mp hB_li c ?_ t
    ext s
    have hcs := congrArg (φ (idx s)) hc
    simp only [map_sum, map_smul, map_zero] at hcs
    simpa [B] using hcs

private noncomputable def coordMoveEquiv {n : ℕ} (v₀ : Fin (n + 1) → ℂ) (hv₀ : v₀ ≠ 0) :
    (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Function.ne_iff.mp hv₀).choose
  let w₀ : Fin (n + 1) → ℂ := v₀ ∘ σ
  have hw₀ : w₀ 0 ≠ 0 := by simpa [w₀, σ] using (Function.ne_iff.mp hv₀).choose_spec
  let S : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun x i ↦ if i = 0 then x 0 * w₀ 0 else x i + x 0 * w₀ i
      invFun := fun y i ↦ if i = 0 then y 0 / w₀ 0 else y i - (y 0 / w₀ 0) * w₀ i
      left_inv := fun x ↦ by ext i; dsimp only; by_cases hi : i = 0 <;> simp [hi, hw₀]
      right_inv := fun y ↦ by ext i; dsimp only; by_cases hi : i = 0 <;> simp [hi, hw₀]
      map_add' := fun x y ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring }
  S.trans (LinearEquiv.funCongrLeft ℂ ℂ σ)

private lemma coordMoveEquiv_single_zero {n : ℕ} (v₀ : Fin (n + 1) → ℂ) (hv₀ : v₀ ≠ 0) :
    coordMoveEquiv v₀ hv₀ (Pi.single 0 1) = v₀ := by
  ext i
  dsimp only [coordMoveEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    LinearEquiv.coe_mk, Equiv.Perm.inv_def]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Function.ne_iff.mp hv₀).choose
  change (if σ.symm i = 0 then (Pi.single (M := fun _ ↦ ℂ) 0 1 0) * v₀ (σ 0)
    else Pi.single (M := fun _ ↦ ℂ) 0 1 (σ.symm i) +
      (Pi.single (M := fun _ ↦ ℂ) 0 1 0) * v₀ (σ (σ.symm i))) = v₀ i
  split_ifs with h
  · simp [← h]
  · simp [Pi.single_eq_of_ne h]

private lemma pi_eq_sum_single {n : ℕ} (w : Fin (n + 1) → ℂ) :
    w = ∑ j, w j • Pi.single j (1 : ℂ) := by ext r; simp [Finset.sum_apply, Pi.single_apply]

private lemma dualLinearEquiv_aux {n : ℕ} (T S : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hTS : ∀ w, T (S w) = w) (b : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∑ j, (∑ k, b k * T (Pi.single j 1) k) * S (Pi.single i 1) j = b i := by
  have hsum (w : Fin (n + 1) → ℂ) : T w = ∑ j, w j • T (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_single w, map_sum]; simp only [map_smul]
  calc ∑ j, (∑ k, b k * T (Pi.single j 1) k) * S (Pi.single i 1) j
      = ∑ k, b k * (∑ j, S (Pi.single i 1) j * T (Pi.single j 1) k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k, b k * T (S (Pi.single i 1)) k := by
        congr 1; ext k; rw [hsum (S (Pi.single i 1))]; simp [Finset.sum_apply, smul_eq_mul]
    _ = b i := by simp [hTS, Pi.single_apply]

private noncomputable def dualLinearEquiv {n : ℕ} (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) :
    (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun b j := ∑ i, b i * T (Pi.single j 1) i
  invFun a i := ∑ j, a j * T.symm (Pi.single i 1) j
  left_inv b := funext fun i ↦ dualLinearEquiv_aux T T.symm T.apply_symm_apply b i
  right_inv a := funext fun j ↦ dualLinearEquiv_aux T.symm T T.symm_apply_apply a j
  map_add' b₁ b₂ := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c b := by ext j; simp [mul_assoc, Finset.mul_sum]

private lemma sum_mul_linearEquiv_eq {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) (b w : Fin (n + 1) → ℂ) :
    ∑ i, b i * T w i = ∑ j, dualLinearEquiv T b j * w j := by
  calc ∑ i, b i * T w i
      = ∑ i, b i * T (∑ j, w j • Pi.single j (1 : ℂ)) i := by rw [← pi_eq_sum_single w]
    _ = ∑ i, ∑ j, b i * (w j * T (Pi.single j 1) i) := by
        congr 1; ext i; rw [map_sum]; simp [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    _ = ∑ j, (∑ i, b i * T (Pi.single j 1) i) * w j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hyperplane_mk_rep {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    hyperplane (mk ℂ v hv).rep = hyperplane v := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← hc, Units.smul_def, hyperplane_smul (Units.ne_zero c)]

private lemma isOpen_affineChart_symm_image_ball {n : ℕ} (c : Fin n → ℂ) (r : ℝ) :
    IsOpen ((affineChart 0).symm '' Metric.ball c r : Set (ℙ ℂ (Fin (n + 1) → ℂ))) := by
  rw [show (affineChart 0).symm '' Metric.ball c r =
      affineOpen 0 ∩ affineChart 0 ⁻¹' Metric.ball c r by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨hzy ▸ by simp, hzy ▸ by simpa using hz⟩,
      fun ⟨hy0, hyb⟩ ↦ ⟨affineChart 0 y, hyb, (affineChart 0).left_inv (by simpa using hy0)⟩⟩]
  exact (continuousOn_affineChart 0).isOpen_inter_preimage (isOpen_affineOpen 0) isOpen_ball

/-- **Holomorphic Green hyperplane restriction**: for `1 ≤ n`, a connected open set
`U ⊆ ℙ ℂ (Fin (n + 1) → ℂ)`, and a holomorphic map
`f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)` on `U` with `N + 1 ≤ spanFinrank (f '' U)`,
the set of hyperplanes `p` meeting `U` with
`PaperLib.Nat.macaulayLowerDual n N + 1 ≤ spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))` is
open and intersects every open set `W` meeting `{p | ((hyperplane p.rep : Set _) ∩ U).Nonempty}`. -/
theorem hyperplane_restriction_holomorphic {n M N : ℕ} (hn : 1 ≤ n)
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U)
    (hN : N + 1 ≤ spanFinrank (f '' U)) :
    IsOpen {p : ℙ ℂ (Fin (n + 1) → ℂ) |
      ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
      PaperLib.Nat.macaulayLowerDual n N + 1 ≤
        spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))} ∧
    ∀ W : Set (ℙ ℂ (Fin (n + 1) → ℂ)), IsOpen W →
      (W ∩ {p | ((hyperplane p.rep : Set _) ∩ U).Nonempty}).Nonempty →
      (W ∩ {p : ℙ ℂ (Fin (n + 1) → ℂ) |
        ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
        PaperLib.Nat.macaulayLowerDual n N + 1 ≤
          spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))}).Nonempty := by
  refine ⟨isOpen_hyperplane_spanFinrank_ge hU hf.continuousOn _, fun W hW hWU ↦ ?_⟩
  obtain ⟨p₀, hp₀W, x₀, hx₀H, hx₀U⟩ := hWU
  let T := coordMoveEquiv x₀.rep x₀.rep_ne_zero
  let φ := mapDiffeomorph T ω
  let g : (Fin n → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ) := fun z ↦ f (φ ((affineChart 0).symm z))
  have hφ0 : φ ((affineChart 0).symm 0) = x₀ := by
    rw [affineChart_symm_zero, coe_mapDiffeomorph, map_mk]; simp [T, coordMoveEquiv_single_zero]
  obtain ⟨j₀, hj₀⟩ := exists_mem_affineOpen (f x₀)
  let V₀ : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := U ∩ f ⁻¹' affineOpen j₀
  have hV₀_open : IsOpen V₀ := hf.continuousOn.isOpen_inter_preimage hU (isOpen_affineOpen j₀)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp
    ((hV₀_open.preimage φ.continuous).preimage (continuous_affineChart_symm 0)) 0
    (by simp only [Set.mem_preimage, hφ0]; exact ⟨hx₀U, hj₀⟩)
  let B' : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := (affineChart 0).symm '' Metric.ball (0 : Fin n → ℂ) r₀
  have hB'_open : IsOpen B' := isOpen_affineChart_symm_image_ball 0 r₀
  let B : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := φ '' B'
  have hB_open : IsOpen B := by
    rw [show B = φ.symm ⁻¹' B' by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
        fun hy ↦ ⟨φ.symm y, hy, φ.right_inv y⟩⟩]
    exact hB'_open.preimage φ.symm.continuous
  have hB_finrank : N + 1 ≤ spanFinrank (f '' B) := by
    rwa [spanFinrank_image_eq_of_isOpen_of_isPreconnected hU hUc hB_open
      ⟨x₀, ⟨(affineChart 0).symm 0, ⟨0, mem_ball_self hr₀, rfl⟩, hφ0⟩⟩
      (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (hr₀_sub hz).1) hf]
  let F : (Fin n → ℂ) → (Fin (M + 1) → ℂ) := fun z ↦
    Fin.insertNth (α := fun _ ↦ ℂ) j₀ 1 (affineChart j₀ (g z))
  have hg_mdiff : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ)
      (fun z ↦ affineChart j₀ (g z)) (Metric.ball 0 r₀) := fun z hz ↦
    ((((contMDiffOn_affineChart j₀ ω).contMDiffAt ((isOpen_affineOpen j₀).mem_nhds
      (hr₀_sub hz).2)).mdifferentiableAt (by simp)).comp z
      ((hf.mdifferentiableAt (hU.mem_nhds (hr₀_sub hz).1)).comp z
        ((φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp z
          ((contMDiff_affineChart_symm 0 ω).contMDiffAt.mdifferentiableAt
            (by simp))))).mdifferentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 r₀) :=
    (((contDiff_const (n := 1) (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) j₀
      contDiff_id).differentiable (by simp)).comp_differentiableOn
        fun z hz ↦ (hg_mdiff z hz).differentiableWithinAt
  have hF_mk (z : Fin n → ℂ) (hz : z ∈ Metric.ball 0 r₀) :
      mk ℂ (F z) (Fin.insertNth_one_ne_zero j₀ _) = g z := by
    dsimp only [F]; rw [← affineChart_symm_apply]
    dsimp only [g]; exact (affineChart j₀).left_inv (by simpa using (hr₀_sub hz).2)
  have hF_span : N + 1 ≤ Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun z : Metric.ball (0 : Fin n → ℂ) r₀ ↦ F z.val)) := by
    have hsub_eq : (Subspace.span (f '' B)).submodule =
        Submodule.span ℂ (Set.range fun z : Metric.ball (0 : Fin n → ℂ) r₀ ↦ F z.val) := by
      rw [show f '' B = g '' Metric.ball (0 : Fin n → ℂ) r₀ by ext y; simp [B, B', g],
        Subspace.submodule_span, Submodule.span_eq_iSup_of_singleton_spans,
        iSup_image, iSup_range, iSup_subtype]
      refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
      conv_lhs => rw [← hF_mk z hz, submodule_mk]
    rwa [spanFinrank_def, hsub_eq] at hB_finrank
  let a₀' := dualLinearEquiv T p₀.rep
  have ha₀'_0 : a₀' 0 = 0 := by
    change ∑ i, p₀.rep i * T (Pi.single 0 1) i = 0
    rw [coordMoveEquiv_single_zero]; exact (rep_mem_hyperplane_iff x₀).mp hx₀H
  have ha₀'_ne : a₀' ≠ 0 :=
    fun h ↦ p₀.rep_ne_zero <| (dualLinearEquiv T).injective <| by simpa [a₀'] using h
  let b' : Fin n → ℂ := Fin.tail a₀'
  have hb' : b' ≠ 0 := fun h ↦ ha₀'_ne <| by
    ext i; refine Fin.cases ha₀'_0 (fun j ↦ by simpa [b', Fin.tail] using congrFun h j) i
  let liftW : Set (Fin (n + 1) → ℂ) := {v | ∃ hv : v ≠ 0, mk ℂ v hv ∈ W}
  have hliftW_open : IsOpen liftW := by
    have h1 : IsOpen (Subtype.val '' ((mk' ℂ : {v : Fin (n + 1) → ℂ // v ≠ 0} → _) ⁻¹' W)) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _
        (hW.preimage (continuous_mk' (K := ℂ)))
    convert h1 using 1; ext v; simp [liftW, mk'_eq_mk]
  let V_a : Set (Fin (n + 1) → ℂ) := (dualLinearEquiv T).symm ⁻¹' liftW
  have hVa_open : IsOpen V_a := hliftW_open.preimage
    (LinearMap.continuous_of_finiteDimensional (dualLinearEquiv T).symm.toLinearMap)
  have hVa_mem : Fin.cons (0 : ℂ) b' ∈ V_a := by
    rw [Set.mem_preimage, show Fin.cons (0 : ℂ) b' = a₀' by
      ext i; exact Fin.cases ha₀'_0.symm (fun _ ↦ rfl) i, LinearEquiv.symm_apply_apply]
    exact ⟨p₀.rep_ne_zero, by simpa using hp₀W⟩
  obtain ⟨a, z, ⟨hb_ne, hpW⟩, _, hz_ball, hz_orth, hz_li⟩ :=
    local_ball_hyperplane_restriction hn hr₀ hF_diff hF_span hb' hVa_open hVa_mem
  let b : Fin (n + 1) → ℂ := (dualLinearEquiv T).symm a
  let p : ℙ ℂ (Fin (n + 1) → ℂ) := mk ℂ b hb_ne
  have hp_rep : hyperplane p.rep = hyperplane b := hyperplane_mk_rep b hb_ne
  have hpt_mem (t : Fin (PaperLib.Nat.macaulayLowerDual n N + 1)) :
      φ ((affineChart 0).symm (z t)) ∈ (hyperplane p.rep : Set _) ∩ U := by
    refine ⟨?_, (hr₀_sub (hz_ball t)).1⟩
    rw [hp_rep, SetLike.mem_coe, coe_mapDiffeomorph, affineChart_symm_apply, map_mk,
      mem_hyperplane_iff]
    change ∑ i, b i * T (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z t)) i = 0
    rw [sum_mul_linearEquiv_eq T b (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z t)),
      LinearEquiv.apply_symm_apply, Fin.sum_univ_succ]
    simpa [Fin.insertNth_zero] using hz_orth t
  have hrank : PaperLib.Nat.macaulayLowerDual n N + 1 ≤
      spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U)) := by
    have hle_sub : Submodule.span ℂ (Set.range fun t ↦ F (z t)) ≤
        (Subspace.span (f '' ((hyperplane p.rep : Set _) ∩ U))).submodule :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨t, rfl⟩
        have hmem_sp : g (z t) ∈ Subspace.span (f '' ((hyperplane p.rep : Set _) ∩ U)) :=
          Subspace.subset_span _ ⟨_, hpt_mem t, rfl⟩
        rw [← hF_mk (z t) (hz_ball t)] at hmem_sp
        exact (Subspace.mem_submodule_iff _ (Fin.insertNth_one_ne_zero j₀ _)).mpr hmem_sp
    rw [spanFinrank_def, ← Fintype.card_fin (PaperLib.Nat.macaulayLowerDual n N + 1),
      ← finrank_span_eq_card hz_li]
    exact Submodule.finrank_mono hle_sub
  exact ⟨p, hpW, ⟨_, hpt_mem 0⟩, hrank⟩

/-- **Dense open hyperplane restriction locus**: inside
`{p | ((hyperplane p.rep : Set _) ∩ U).Nonempty}`, the subset of hyperplanes satisfying
`PaperLib.Nat.macaulayLowerDual n N + 1 ≤ spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))` is
dense for any holomorphic map on a connected open set `U` (`1 ≤ n`) with
`N + 1 ≤ spanFinrank (f '' U)`. -/
theorem dense_hyperplane_restriction_holomorphic {n M N : ℕ} (hn : 1 ≤ n)
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U)
    (hN : N + 1 ≤ spanFinrank (f '' U)) :
    Dense {p : {p : ℙ ℂ (Fin (n + 1) → ℂ) | ((hyperplane p.rep : Set _) ∩ U).Nonempty} |
      PaperLib.Nat.macaulayLowerDual n N + 1 ≤
        spanFinrank (f '' ((hyperplane p.val.rep : Set _) ∩ U))} := by
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  rw [isOpen_induced_iff] at hV; obtain ⟨W, hW_open, rfl⟩ := hV; obtain ⟨⟨p₀, hp₀U⟩, hp₀W⟩ := hVne
  obtain ⟨p, hpW, hpU, hrank⟩ :=
    (hyperplane_restriction_holomorphic hn hU hUc hf hN).2 W hW_open ⟨p₀, hp₀W, hp₀U⟩
  exact ⟨⟨p, hpU⟩, hpW, hrank⟩

/-- **Existence of a holomorphic hyperplane restriction in any meeting open set**: for any open set
`W ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` meeting `{p | ((hyperplane p.rep : Set _) ∩ U).Nonempty}`, there
exists `p ∈ W` meeting `U` such that `PaperLib.Nat.macaulayLowerDual n N + 1 ≤
spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U))`. -/
theorem exists_hyperplane_restriction_holomorphic {n M N : ℕ} (hn : 1 ≤ n)
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U)
    (hN : N + 1 ≤ spanFinrank (f '' U))
    {W : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hW : IsOpen W)
    (hWU : (W ∩ {p | ((hyperplane p.rep : Set _) ∩ U).Nonempty}).Nonempty) :
    ∃ p ∈ W, ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
      PaperLib.Nat.macaulayLowerDual n N + 1 ≤
        spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U)) :=
  (hyperplane_restriction_holomorphic hn hU hUc hf hN).2 W hW hWU

/-- **Homogeneous-coordinates holomorphic hyperplane restriction**: for any open set
`W_a ⊆ (Fin (n + 1) → ℂ)` containing a nonzero `a₀` whose hyperplane meets `U`, there exists
`a ∈ W_a` with `a ≠ 0` such that `((hyperplane a : Set _) ∩ U).Nonempty` and
`PaperLib.Nat.macaulayLowerDual n N + 1 ≤ spanFinrank (f '' ((hyperplane a : Set _) ∩ U))`. -/
theorem exists_hyperplane_restriction_holomorphic_homogeneous {n M N : ℕ} (hn : 1 ≤ n)
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U)
    (hN : N + 1 ≤ spanFinrank (f '' U))
    {W_a : Set (Fin (n + 1) → ℂ)} (hWa : IsOpen W_a)
    (hWaU : (W_a ∩ {a | a ≠ 0 ∧ ((hyperplane a : Set _) ∩ U).Nonempty}).Nonempty) :
    ∃ a ∈ W_a, a ≠ 0 ∧ ((hyperplane a : Set _) ∩ U).Nonempty ∧
      PaperLib.Nat.macaulayLowerDual n N + 1 ≤
        spanFinrank (f '' ((hyperplane a : Set _) ∩ U)) := by
  let W : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
    mk' ℂ '' (Subtype.val ⁻¹' W_a : Set {v : Fin (n + 1) → ℂ // v ≠ 0})
  obtain ⟨a₀, ha₀W, ha₀_ne, ha₀U⟩ := hWaU
  have hp₀_rep : hyperplane (mk ℂ a₀ ha₀_ne).rep = hyperplane a₀ := hyperplane_mk_rep a₀ ha₀_ne
  obtain ⟨p, ⟨⟨a, ha⟩, haW, hap⟩, hpU, hrank⟩ :=
    exists_hyperplane_restriction_holomorphic hn hU hUc hf hN
      (isOpenQuotientMap_mk'.isOpenMap _ (hWa.preimage continuous_subtypeVal))
      ⟨mk ℂ a₀ ha₀_ne, ⟨⟨a₀, ha₀_ne⟩, ha₀W, by simp [mk'_eq_mk]⟩,
        show ((hyperplane (mk ℂ a₀ ha₀_ne).rep : Set _) ∩ U).Nonempty by rwa [hp₀_rep]⟩
  have hprep : hyperplane p.rep = hyperplane a := by
    rw [← hap, mk'_eq_mk]; exact hyperplane_mk_rep a ha
  exact ⟨a, haW, ha, hprep ▸ hpU, hprep ▸ hrank⟩

end HolomorphicGreen

/-! ### 5. Base cases and sharpness witnesses (under standard Lean axioms) -/

section BaseCaseAndWitnesses

/-- **Base case (under standard Lean axioms) (`f = id`)**: for any field `K`, `n : ℕ`, and nonzero
`a : Fin (n + 1) → K`, the hyperplane section of the identity map has `spanFinrank = n`; for
`1 ≤ n`, this satisfies `PaperLib.Nat.macaulayLowerDual n n + 1 ≤
spanFinrank (id '' ((hyperplane a : Set _) ∩ Set.univ))`. -/
theorem spanFinrank_map_id_hyperplane {K : Type*} [Field K] {n : ℕ}
    {a : Fin (n + 1) → K} (ha : a ≠ 0) :
    spanFinrank ((id : ℙ K (Fin (n + 1) → K) → _) '' ((hyperplane a : Set _) ∩ Set.univ)) = n ∧
      (1 ≤ n → PaperLib.Nat.macaulayLowerDual n n + 1 ≤
        spanFinrank ((id : ℙ K (Fin (n + 1) → K) → _) '' ((hyperplane a : Set _) ∩ Set.univ))) := by
  have hspan : spanFinrank ((id : ℙ K (Fin (n + 1) → K) → _) ''
      ((hyperplane a : Set _) ∩ Set.univ)) = n := by
    rw [Set.inter_univ, Set.image_id, spanFinrank_def,
      le_antisymm (Subspace.span_le_subspace_iff.mpr le_rfl) (Subspace.subset_span _)]
    exact finrank_submodule_hyperplane ha
  refine ⟨hspan, fun hn ↦ ?_⟩
  have hval : Nat.macaulayBinomVal n (fun i : Fin n ↦ i.val + 1) = n := by
    simp [Nat.macaulayBinomVal_def]
  have hdual := PaperLib.Nat.macaulayLowerDual_macaulayBinomVal
    (a := fun i : Fin n ↦ i.val + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
  rw [hval] at hdual
  rw [hspan, hdual]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]; simp

/-- **Sharpness counterexample (connectedness hypothesis `IsPreconnected U`)**: on
`ℙ ℂ (Fin 3 → ℂ)` (`n = 2`), dropping connectedness allows `spanFinrank (f '' ((hyperplane p.rep :
Set _) ∩ U)) = 1 < 2 = PaperLib.Nat.macaulayLowerDual 2 1 + 1` on a whole nonempty open locus `W`
of hyperplanes meeting `U`. -/
theorem exists_not_hyperplane_restriction_of_disconnected :
    ∃ (U : Set (ℙ ℂ (Fin 3 → ℂ))) (f : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ))
      (W : Set (ℙ ℂ (Fin 3 → ℂ))),
      IsOpen U ∧ MDifferentiableOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) f U ∧
      1 + 1 ≤ spanFinrank (f '' U) ∧ IsOpen W ∧
      (W ∩ {p | ((hyperplane p.rep : Set _) ∩ U).Nonempty}).Nonempty ∧
      ∀ p ∈ W, ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
        spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U)) <
          PaperLib.Nat.macaulayLowerDual 2 1 + 1 := by
  classical
  let B₁ : Set (ℙ ℂ (Fin 3 → ℂ)) := (affineChart 0).symm '' Metric.ball (0 : Fin 2 → ℂ) (1 / 4)
  let B₂ : Set (ℙ ℂ (Fin 3 → ℂ)) := (affineChart 0).symm '' Metric.ball (![(2 : ℂ), 0]) (1 / 4)
  let U : Set (ℙ ℂ (Fin 3 → ℂ)) := B₁ ∪ B₂
  let q₁ : ℙ ℂ (Fin 3 → ℂ) := mk ℂ ![1, 0, 0] (by intro h; simpa using congrFun h 0)
  let q₂ : ℙ ℂ (Fin 3 → ℂ) := mk ℂ ![0, 1, 0] (by intro h; simpa using congrFun h 1)
  let f : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) := fun x ↦ if x ∈ B₁ then q₁ else q₂
  let W : Set (ℙ ℂ (Fin 3 → ℂ)) :=
    affineOpen 1 ∩ affineChart 1 ⁻¹' Metric.ball (0 : Fin 2 → ℂ) (1 / 8)
  have hB₁_open : IsOpen B₁ := isOpen_affineChart_symm_image_ball 0 (1 / 4)
  have hB₂_open : IsOpen B₂ := isOpen_affineChart_symm_image_ball ![(2 : ℂ), 0] (1 / 4)
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x ⟨z₁, hz₁, hx₁⟩ ⟨z₂, hz₂, hx₂⟩ ↦ by
    have hz_eq : z₁ = z₂ := by simpa using congrArg (affineChart 0) (hx₁.trans hx₂.symm)
    subst hz_eq
    have hd : dist (0 : Fin 2 → ℂ) ![2, 0] ≤ dist z₁ 0 + dist z₁ ![2, 0] := dist_triangle_left _ _ _
    have h02 : (2 : ℝ) ≤ dist (0 : Fin 2 → ℂ) ![2, 0] := by
      rw [dist_eq_norm]; exact (by simp : ‖((0 - ![(2 : ℂ), 0]) : Fin 2 → ℂ) 0‖ = 2) ▸
        norm_le_pi_norm ((0 : Fin 2 → ℂ) - ![(2 : ℂ), 0]) 0
    linarith [mem_ball.mp hz₁, mem_ball.mp hz₂]
  have hf_diff : MDifferentiableOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) f U := by
    rintro x (hx | hx)
    · refine (mdifferentiableAt_const (c := q₁)).mdifferentiableWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (Eventually.mono (hB₁_open.mem_nhds hx) fun y (hy : y ∈ B₁) ↦ by
          simp only [f, hy, ↓reduceIte])) (by simp only [f, hx, ↓reduceIte])
    · refine (mdifferentiableAt_const (c := q₂)).mdifferentiableWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (Eventually.mono (hB₂_open.mem_nhds hx) fun y (hy : y ∈ B₂) ↦ by
          simp only [f, Set.disjoint_right.mp hdisj hy, ↓reduceIte]))
        (by simp only [f, Set.disjoint_right.mp hdisj hx, ↓reduceIte])
  have hx₁_B₁ : (affineChart 0).symm 0 ∈ B₁ := ⟨0, mem_ball_self (by norm_num), rfl⟩
  have hx₂_B₂ : (affineChart 0).symm ![2, 0] ∈ B₂ := ⟨![2, 0], mem_ball_self (by norm_num), rfl⟩
  have hf_span : 1 + 1 ≤ spanFinrank (f '' U) := by
    let v : Fin 2 → Fin 3 → ℂ := ![![(1 : ℂ), 0, 0], ![0, 1, 0]]
    have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i <;> [simpa [v] using congrFun hc 0; simpa [v] using congrFun hc 1]
    have hle : Submodule.span ℂ (Set.range v) ≤ (Subspace.span (f '' U)).submodule :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩; fin_cases i
        · refine (Subspace.mem_submodule_iff _ (fun h ↦ by simpa [v] using congrFun h 0)).mpr ?_
          have h1 : f ((affineChart 0).symm 0) = q₁ := by simp only [f, hx₁_B₁, ↓reduceIte]
          have hmem : q₁ ∈ Subspace.span (f '' U) :=
            h1 ▸ Subspace.subset_span (f '' U) ⟨_, Or.inl hx₁_B₁, rfl⟩
          simpa [v, q₁] using hmem
        · refine (Subspace.mem_submodule_iff _ (fun h ↦ by simpa [v] using congrFun h 1)).mpr ?_
          have h2 : f ((affineChart 0).symm ![2, 0]) = q₂ := by
            simp only [f, Set.disjoint_right.mp hdisj hx₂_B₂, ↓reduceIte]
          have hmem : q₂ ∈ Subspace.span (f '' U) :=
            h2 ▸ Subspace.subset_span (f '' U) ⟨_, Or.inr hx₂_B₂, rfl⟩
          simpa [v, q₂] using hmem
    rw [spanFinrank_def, show (1 + 1 : ℕ) = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) by
      rw [finrank_span_eq_card hli, Fintype.card_fin]]
    exact Submodule.finrank_mono hle
  have hdual21 : PaperLib.Nat.macaulayLowerDual 2 1 = 1 := by
    rw [show (1 : ℕ) = Nat.macaulayBinomVal 2 ![0, 2] by
      rw [Nat.macaulayBinomVal_def, Fin.sum_univ_two]; decide,
      PaperLib.Nat.macaulayLowerDual_macaulayBinomVal (by decide), Fin.sum_univ_two]
    decide
  have hW_prop : ∀ p ∈ W, ((hyperplane p.rep : Set _) ∩ U).Nonempty ∧
      spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U)) <
        PaperLib.Nat.macaulayLowerDual 2 1 + 1 := by
    intro p ⟨hp1, hp_ball⟩
    have hnorm : ‖affineChart 1 p‖ < 1 / 8 := mem_ball_zero_iff.mp hp_ball
    have hp_rep1 : p.rep 1 ≠ 0 := (mem_affineOpen_iff 1 p).mp hp1
    have hc_eq : affineChart 1 p = fun j : Fin 2 ↦ p.rep ((1 : Fin 3).succAbove j) / p.rep 1 := by
      conv_lhs => rw [← p.mk_rep, affineChart_mk]
    have hr_lt (j : Fin 2) : ‖p.rep ((1 : Fin 3).succAbove j) / p.rep 1‖ < 1 / 8 := by
      simpa [hc_eq] using (norm_le_pi_norm (affineChart 1 p) j).trans_lt hnorm
    let z₁ : Fin 2 → ℂ := ![-(p.rep 0 / p.rep 1), 0]
    have hz₁_mem : z₁ ∈ Metric.ball (0 : Fin 2 → ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
      intro i; fin_cases i <;> [simpa [z₁] using (hr_lt 0).trans (by norm_num); simp [z₁]]
    have hx₁_H : (affineChart 0).symm z₁ ∈ hyperplane p.rep := by
      rw [affineChart_symm_apply, mem_hyperplane_iff, Fin.sum_univ_three]
      simp [z₁, mul_div_cancel₀ _ hp_rep1]
    have hmiss : ∀ x ∈ (hyperplane p.rep : Set _) ∩ U, x ∈ B₁ := by
      rintro x ⟨hxH, hxB₁ | ⟨z, hz, rfl⟩⟩
      · exact hxB₁
      · exfalso
        have hz_eq : p.rep 0 + p.rep 1 * z 0 + p.rep 2 * z 1 = 0 := by
          rw [affineChart_symm_apply, SetLike.mem_coe, mem_hyperplane_iff,
            Fin.sum_univ_three] at hxH
          simpa [add_assoc, show (Fin.cons (1 : ℂ) z : Fin 3 → ℂ) 2 = z 1 from rfl] using hxH
        have hz0_eq : z 0 = -(p.rep 0 / p.rep 1) - (p.rep 2 / p.rep 1) * z 1 := by
          field_simp [hp_rep1]; linear_combination hz_eq
        have hz_dist : ‖z - ![2, 0]‖ < 1 / 4 := by rw [← dist_eq_norm]; exact mem_ball.mp hz
        have hz0_2 : ‖z 0 - 2‖ < 1 / 4 := by
          simpa using (norm_le_pi_norm (z - ![2, 0]) 0).trans_lt hz_dist
        have hz1_lt : ‖z 1‖ < 1 / 4 := by
          simpa using (norm_le_pi_norm (z - ![2, 0]) 1).trans_lt hz_dist
        have hbig : 7 / 4 < ‖z 0‖ := by
          have := norm_sub_norm_le (2 : ℂ) (z 0); rw [norm_sub_rev] at this
          norm_num at this; linarith
        have hsmall : ‖z 0‖ ≤ ‖p.rep 0 / p.rep 1‖ + ‖p.rep 2 / p.rep 1‖ * ‖z 1‖ := by
          rw [hz0_eq]; exact (norm_sub_le _ _).trans (by rw [norm_neg, norm_mul])
        have hr0 : ‖p.rep 0 / p.rep 1‖ < 1 / 8 := hr_lt 0
        have hr2 : ‖p.rep 2 / p.rep 1‖ < 1 / 8 := hr_lt 1
        nlinarith [norm_nonneg (p.rep 2 / p.rep 1), norm_nonneg (z 1)]
    have himg_eq : f '' ((hyperplane p.rep : Set _) ∩ U) = {q₁} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simp only [f, hmiss x hx, ↓reduceIte],
        fun hy ↦ ⟨(affineChart 0).symm z₁, ⟨hx₁_H, Or.inl ⟨z₁, hz₁_mem, rfl⟩⟩, by
          simp only [f, show (affineChart 0).symm z₁ ∈ B₁ from ⟨z₁, hz₁_mem, rfl⟩,
            ↓reduceIte, hy]⟩⟩
    refine ⟨⟨(affineChart 0).symm z₁, hx₁_H, Or.inl ⟨z₁, hz₁_mem, rfl⟩⟩, ?_⟩
    rw [himg_eq, spanFinrank_singleton, hdual21]; omega
  have hq₂W : q₂ ∈ W := ⟨by simp [q₂], by
    rw [Set.mem_preimage, show affineChart 1 q₂ = 0 by
      dsimp only [q₂]; rw [affineChart_mk]; ext j; fin_cases j <;> simp]
    exact mem_ball_self (by norm_num)⟩
  exact ⟨U, f, W, hB₁_open.union hB₂_open, hf_diff, hf_span,
    (continuousOn_affineChart 1).isOpen_inter_preimage (isOpen_affineOpen 1) isOpen_ball,
    ⟨q₂, hq₂W, (hW_prop q₂ hq₂W).1⟩, hW_prop⟩

/-- **Sharpness counterexample (genericity of the hyperplane)**: for the globally holomorphic
quadratic Veronese-type map `f([x₀ : x₁ : x₂]) = [x₀² : x₀ x₁ : x₁² : x₂²]` from `ℙ²(ℂ)` to `ℙ³(ℂ)`
on `U = Set.univ` (`3 + 1 ≤ spanFinrank (f '' U)`), the non-general hyperplane `p = [1 : 0 : 0]`
(`X₀ = 0`) satisfies `((hyperplane p.rep : Set _) ∩ U).Nonempty` yet
`spanFinrank (f '' ((hyperplane p.rep : Set _) ∩ U)) ≤ 2 < 3 =
PaperLib.Nat.macaulayLowerDual 2 3 + 1`. -/
theorem exists_non_general_hyperplane_lt_macaulayLowerDual :
    ∃ (f : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 4 → ℂ)) (p : ℙ ℂ (Fin 3 → ℂ)),
      MDifferentiableOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) f Set.univ ∧
      3 + 1 ≤ spanFinrank (f '' Set.univ) ∧
      ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ).Nonempty ∧
      spanFinrank (f '' ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ)) <
        PaperLib.Nat.macaulayLowerDual 2 3 + 1 := by
  let F : (Fin 3 → ℂ) → (Fin 4 → ℂ) := fun v ↦ ![v 0 ^ 2, v 0 * v 1, v 1 ^ 2, v 2 ^ 2]
  have hF0 (v : Fin 3 → ℂ) (hv : v ≠ 0) : F v ≠ 0 := fun h0 ↦ hv <| by
    ext i; fin_cases i <;> [exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 0);
      exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 2);
      exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 3)]
  let f : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 4 → ℂ) := fun x ↦ mk ℂ (F x.rep) (hF0 x.rep x.rep_ne_zero)
  have hf_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) : f (mk ℂ v hv) = mk ℂ (F v) (hF0 v hv) := by
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ v hv
    refine (mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨c ^ 2, ?_⟩
    ext i; fin_cases i <;> simp [F, ← hc, Units.smul_def, smul_eq_mul] <;> ring
  have hcoord (i : Fin 3) : ContDiff ℂ ω fun v : Fin 3 → ℂ ↦ v i :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i).contDiff
  have hf_diff : MDifferentiableOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) f Set.univ :=
    ((contMDiff_of_contDiffOn ((contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact (hcoord 0).pow 2; exact (hcoord 0).mul (hcoord 1);
        exact (hcoord 1).pow 2; exact (hcoord 2).pow 2]).contDiffOn)
      hF0 hf_mk).mdifferentiable (by simp)).mdifferentiableOn
  have hf_span : 3 + 1 ≤ spanFinrank (f '' Set.univ) := by
    let v : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 0]]
    have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc3 : c 2 = 0 := by simpa [v, Fin.sum_univ_four] using congrFun hc 3
      have hc1 : c 3 = 0 := by simpa [v, Fin.sum_univ_four] using congrFun hc 1
      have hc0 : c 0 = 0 := by simpa [v, Fin.sum_univ_four, hc1] using congrFun hc 0
      have hc2 : c 1 = 0 := by simpa [v, Fin.sum_univ_four, hc1] using congrFun hc 2
      fin_cases i <;> assumption
    have hle : Submodule.span ℂ (Set.range v) ≤ (Subspace.span (f '' Set.univ)).submodule :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        have hmk {u : Fin 3 → ℂ} (hu : u ≠ 0) : F u ∈ (Subspace.span (f '' Set.univ)).submodule :=
          (Subspace.mem_submodule_iff _ (hF0 u hu)).mpr <|
            (hf_mk u hu ▸ Subspace.subset_span _ ⟨mk ℂ u hu, Set.mem_univ _, rfl⟩)
        fin_cases i <;>
          [simpa [v, F] using hmk (u := ![1, 0, 0]) (fun h ↦ by simpa using congrFun h 0);
           simpa [v, F] using hmk (u := ![0, 1, 0]) (fun h ↦ by simpa using congrFun h 1);
           simpa [v, F] using hmk (u := ![0, 0, 1]) (fun h ↦ by simpa using congrFun h 2);
           simpa [v, F] using hmk (u := ![1, 1, 0]) (fun h ↦ by simpa using congrFun h 0)]
    rw [spanFinrank_def, show (3 + 1 : ℕ) = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) by
      rw [finrank_span_eq_card hli, Fintype.card_fin]]
    exact Submodule.finrank_mono hle
  let p : ℙ ℂ (Fin 3 → ℂ) := mk ℂ ![1, 0, 0] (fun h ↦ by simpa using congrFun h 0)
  have hp_rep : hyperplane p.rep = hyperplane (![(1 : ℂ), 0, 0]) := hyperplane_mk_rep _ _
  have hne : ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ).Nonempty :=
    ⟨mk ℂ ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1), by
      rw [hp_rep, SetLike.mem_coe, mem_hyperplane_iff, Fin.sum_univ_three]; simp, Set.mem_univ _⟩
  have hdual23 : PaperLib.Nat.macaulayLowerDual 2 3 = 2 :=
    (PaperLib.Nat.macaulayLowerDual_choose (n := 2) (m := 3) le_rfl (by omega)).trans rfl
  have hlt : spanFinrank (f '' ((hyperplane p.rep : Set (ℙ ℂ (Fin 3 → ℂ))) ∩ Set.univ)) <
      PaperLib.Nat.macaulayLowerDual 2 3 + 1 := by
    let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun c ↦ ![0, 0, c 0, c 1]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp }
    have hle_L : (Subspace.span (f '' ((hyperplane p.rep : Set _) ∩ Set.univ))).submodule ≤
        LinearMap.range T := by
      rw [Subspace.submodule_span, iSup₂_le_iff]; rintro _ ⟨x, ⟨hxH, _⟩, rfl⟩
      have hx0 : x.rep 0 = 0 := by
        have h := (rep_mem_hyperplane_iff x).mp (hp_rep ▸ hxH); rw [Fin.sum_univ_three] at h
        simpa using h
      rw [submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact ⟨![x.rep 1 ^ 2, x.rep 2 ^ 2], by ext i; fin_cases i <;> simp [T, F, hx0]⟩
    rw [spanFinrank_def, hdual23]
    exact lt_of_le_of_lt ((Submodule.finrank_mono hle_L).trans
      ((LinearMap.finrank_range_le T).trans_eq (Module.finrank_fin_fun ℂ))) (by decide)
  exact ⟨f, p, hf_diff, hf_span, hne, hlt⟩

end BaseCaseAndWitnesses

end Projectivization
