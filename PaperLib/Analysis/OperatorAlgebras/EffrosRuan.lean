/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.ApproximateUnit
public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.CStarAlgebra.EnvelopingVNA
import PaperLib.Analysis.OperatorAlgebras.BidualLProjection
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Algebra.Arens.ApproximateUnit
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# The Effros--Ruan $M$-Ideal Theorem for Unital Operator Algebras

This module proves the Effros--Ruan characterization of $M$-ideals in unital operator algebras
`A : Subalgebra ℂ C` (`[CStarAlgebra C]`) as norm-closed two-sided ideals admitting a contractive
two-sided approximate unit, together with concrete $2 \times 2$ matrix witnesses separating
contractive two-sided approximate units from bounded two-sided and contractive one-sided approximate
units.

## Main declarations

* `Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit`
* `Subalgebra.isMIdeal_submodule_iff`
* `Subalgebra.exists_nontrivial_isMIdeal`
* `Subalgebra.exists_twoSidedIdeal_hasBoundedApproxUnit_not_isMIdeal`
* `Subalgebra.exists_twoSidedIdeal_hasContractiveLeftApproxUnit_not_isMIdeal`

## References

* Charalampos Magiatis, *Ideals with approximate unit in semicrossed products*, arXiv:2301.04380
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace

/-! ### The Effros--Ruan $M$-ideal characterization -/

section EffrosRuanHelpers

private abbrev EnvH (C : Type*) [CStarAlgebra C] := CStarAlgebra.EnvelopingHilbert C

private lemma weakSpace_tendsto_iff {𝕜 E α : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {u : α → E} {x : E} :
    Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x)) ↔
      ∀ f : StrongDual 𝕜 E, Tendsto (fun i ↦ f (u i)) l (𝓝 (f x)) := by
  change Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l
      (@nhds (WeakSpace 𝕜 E) (TopologicalSpace.induced _ Pi.topologicalSpace) _) ↔ _
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; rfl

private noncomputable def complexifyRealDual {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (g₀ : StrongDual ℝ E) : StrongDual ℂ E :=
  LinearMap.mkContinuous
    { toFun x := (g₀ x : ℂ) - Complex.I * (g₀ (Complex.I • x) : ℂ)
      map_add' x y := by simp only [smul_add, map_add, Complex.ofReal_add]; ring
      map_smul' c x := by
        have hc : c • x = c.re • x + c.im • (Complex.I • x) := by
          nth_rw 1 [(Complex.re_add_im c).symm]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        have hic : Complex.I • (c • x) = (-c.im) • x + c.re • (Complex.I • x) := by
          have hIc : Complex.I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [smul_smul, hIc, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        have hg1 : g₀ (c • x) = c.re * g₀ x + c.im * g₀ (Complex.I • x) := by
          rw [hc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hg2 : g₀ (Complex.I • (c • x)) = (-c.im) * g₀ x + c.re * g₀ (Complex.I • x) := by
          rw [hic, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change (g₀ (c • x) : ℂ) - Complex.I * (g₀ (Complex.I • (c • x)) : ℂ) =
          c * ((g₀ x : ℂ) - Complex.I * (g₀ (Complex.I • x) : ℂ))
        rw [hg1, hg2]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] }
    (‖g₀‖ + ‖g₀‖) fun x ↦
      (norm_sub_le _ _).trans <| by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        calc ‖g₀ x‖ + ‖g₀ (Complex.I • x)‖
          _ ≤ ‖g₀‖ * ‖x‖ + ‖g₀‖ * ‖Complex.I • x‖ := add_le_add (g₀.le_opNorm _) (g₀.le_opNorm _)
          _ = (‖g₀‖ + ‖g₀‖) * ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]; ring

private lemma hilbert_orth_of_idem_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (pOp : H →L[ℂ] H) (hp2 : pOp * pOp = pOp) (hpn : ‖pOp‖ ≤ 1) :
    ∀ ξ η : H, ⟪pOp ξ, (1 - pOp) η⟫_ℂ = 0 := by
  intro ξ η
  let u := pOp ξ
  let v := (1 - pOp) η
  have hpu : pOp u = u := DFunLike.congr_fun hp2 ξ
  have hpv : pOp v = 0 :=
    DFunLike.congr_fun (show pOp * (1 - pOp) = 0 by rw [mul_sub, mul_one, hp2, sub_self]) η
  have hquad (t : ℂ) : 0 ≤ 2 * (t * ⟪u, v⟫_ℂ).re + ‖t‖ ^ 2 * ‖v‖ ^ 2 := by
    have hp_eq : pOp (u + t • v) = u := by rw [map_add, map_smul, hpu, hpv, smul_zero, add_zero]
    have hle : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 := by
      have h1 : ‖pOp (u + t • v)‖ ≤ ‖u + t • v‖ := by
        simpa only [one_mul] using
          (pOp.le_opNorm (u + t • v)).trans (mul_le_mul_of_nonneg_right hpn (norm_nonneg _))
      rw [hp_eq] at h1; gcongr
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow] at hle
    change ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * (t * ⟪u, v⟫_ℂ).re + ‖t‖ ^ 2 * ‖v‖ ^ 2 at hle; linarith
  let s : ℝ := (‖v‖ ^ 2 + 1)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  let t : ℂ := ((-s : ℝ) : ℂ) * star ⟪u, v⟫_ℂ
  have ht := hquad t
  have hre : (t * ⟪u, v⟫_ℂ).re = -s * ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    dsimp [t]
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have htn : ‖t‖ ^ 2 = s ^ 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    dsimp [t]
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hs_pos, mul_pow]
  rw [hre, htn] at ht
  have hpos2 : 0 < 2 - s * ‖v‖ ^ 2 := by
    have hle1 : s * ‖v‖ ^ 2 ≤ 1 := by dsimp [s]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_left (by linarith : ‖⟪u, v⟫_ℂ‖ ^ 2 * (s * (2 - s * ‖v‖ ^ 2)) ≤ 0)
      (mul_pos hs_pos hpos2)) (sq_nonneg _)))

private lemma vna_norm_eq_max_of_commute_orthProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (pOp xOp : H →L[ℂ] H) (hp2 : pOp * pOp = pOp) (hpn : ‖pOp‖ ≤ 1)
    (horth : ∀ ξ η : H, ⟪pOp ξ, (1 - pOp) η⟫_ℂ = 0) (hcomm : pOp * xOp = xOp * pOp) :
    ‖xOp‖ = max ‖pOp * xOp‖ ‖(1 - pOp) * xOp‖ := by
  have hξ_sq (ξ : H) : ‖ξ‖ ^ 2 = ‖pOp ξ‖ ^ 2 + ‖(1 - pOp) ξ‖ ^ 2 := by
    nth_rw 1 [show ξ = pOp ξ + (1 - pOp) ξ by simp]
    rw [norm_add_sq (𝕜 := ℂ), horth ξ ξ, map_zero, mul_zero, add_zero]
  have h1pn : ‖1 - pOp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    have h1 := sq_le_sq.mp (by linarith [sq_nonneg (‖pOp ξ‖), hξ_sq ξ] :
      ‖(1 - pOp) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), ← one_mul ‖ξ‖] at h1
  refine le_antisymm ?_ (max_le
    ((norm_mul_le pOp xOp).trans ((mul_le_mul_of_nonneg_right hpn (norm_nonneg _)).trans_eq
      (one_mul _)))
    ((norm_mul_le (1 - pOp) xOp).trans ((mul_le_mul_of_nonneg_right h1pn (norm_nonneg _)).trans_eq
      (one_mul _))))
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun ξ ↦ ?_
  have h1comm : (1 - pOp) * xOp = xOp * (1 - pOp) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
  have h1p2 : (1 - pOp) * (1 - pOp) = 1 - pOp := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp2]; abel
  have h1 : (pOp * xOp) (pOp ξ) = (pOp * xOp) ξ := by
    change (pOp * (xOp * pOp)) ξ = _; rw [← hcomm, ← mul_assoc, hp2]
  have h2 : ((1 - pOp) * xOp) ((1 - pOp) ξ) = ((1 - pOp) * xOp) ξ := by
    change ((1 - pOp) * (xOp * (1 - pOp))) ξ = _; rw [← h1comm, ← mul_assoc, h1p2]
  have hxξ_eq : xOp ξ = (pOp * xOp) (pOp ξ) + ((1 - pOp) * xOp) ((1 - pOp) ξ) := by
    rw [h1, h2]; change xOp ξ = pOp (xOp ξ) + (xOp ξ - pOp (xOp ξ)); abel
  have hxξ_sq : ‖xOp ξ‖ ^ 2 =
      ‖(pOp * xOp) (pOp ξ)‖ ^ 2 + ‖((1 - pOp) * xOp) ((1 - pOp) ξ)‖ ^ 2 := by
    have horth' : ⟪(pOp * xOp) (pOp ξ), ((1 - pOp) * xOp) ((1 - pOp) ξ)⟫_ℂ = 0 := horth _ _
    rw [hxξ_eq, norm_add_sq (𝕜 := ℂ), horth', map_zero, mul_zero, add_zero]
  let M := max ‖pOp * xOp‖ ‖(1 - pOp) * xOp‖
  have hp_le : ‖(pOp * xOp) (pOp ξ)‖ ≤ M * ‖pOp ξ‖ :=
    ((pOp * xOp).le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h1p_le : ‖((1 - pOp) * xOp) ((1 - pOp) ξ)‖ ≤ M * ‖(1 - pOp) ξ‖ :=
    (((1 - pOp) * xOp).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hsq_le : ‖xOp ξ‖ ^ 2 ≤ (M * ‖ξ‖) ^ 2 := by
    calc ‖xOp ξ‖ ^ 2 ≤ (M * ‖pOp ξ‖) ^ 2 + (M * ‖(1 - pOp) ξ‖) ^ 2 := by rw [hxξ_sq]; gcongr
      _ = (M * ‖ξ‖) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, ← hξ_sq ξ, mul_pow]
  have h1 := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg (xOp ξ)),
    abs_of_nonneg (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _))] at h1

private lemma clm_sum_single {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : (ι → E) →L[ℝ] ℝ) (z : ι → E) :
    (∑ a : ι, M (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) a (z a))) = M z := by
  have hz : (∑ a : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) a (z a)) = z := by
    refine funext fun b ↦ ?_
    rw [Finset.sum_apply]
    simp only [ContinuousLinearMap.single_apply, Pi.single_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [← map_sum, hz]

private lemma approx_unit_from_weak_left_right {J : Type*}
    [NonUnitalNormedRing J] [NormedSpace ℂ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
    {l : Filter J} (hl_ne : l.NeBot)
    (hl_ball : ∀ᶠ u in l, ‖u‖ ≤ 1)
    (hl_left : ∀ a : J, Tendsto (fun u ↦ toWeakSpace ℂ J (u * a)) l (𝓝 (toWeakSpace ℂ J a)))
    (hl_right : ∀ a : J, Tendsto (fun u ↦ toWeakSpace ℂ J (a * u)) l (𝓝 (toWeakSpace ℂ J a))) :
    NormedRing.HasContractiveApproximateUnit J := by
  let _ : l.NeBot := hl_ne
  rw [NormedRing.hasContractiveApproximateUnit_iff_forall_finset]
  intro F ε hε
  classical
  let cut : J → J := fun u ↦ if ‖u‖ ≤ 1 then u else 0
  have hcut_norm (u : J) : ‖cut u‖ ≤ 1 := by
    dsimp only [cut]; split_ifs with h
    · exact h
    · simp
  have hcut_ev : ∀ᶠ u in l, cut u = u := by
    filter_upwards [hl_ball] with u hu; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
  let φ : J → (↥F → J) × (↥F → J) := fun u ↦ (fun a ↦ cut u * a.val, fun a ↦ a.val * cut u)
  let target : (↥F → J) × (↥F → J) := (fun a ↦ a.val, fun a ↦ a.val)
  have hweak_prod :
      Tendsto (fun u ↦ toWeakSpace ℝ ((↥F → J) × (↥F → J)) (φ u)) l
        (𝓝 (toWeakSpace ℝ ((↥F → J) × (↥F → J)) target)) := by
    rw [weakSpace_tendsto_iff]; intro Φ
    let Lx : (↥F → J) →L[ℝ] ℝ :=
      Φ.comp (ContinuousLinearMap.inl ℝ (↥F → J) (↥F → J))
    let Rx : (↥F → J) →L[ℝ] ℝ :=
      Φ.comp (ContinuousLinearMap.inr ℝ (↥F → J) (↥F → J))
    let L (a : ↥F) : StrongDual ℝ J :=
      Lx.comp (ContinuousLinearMap.single ℝ (fun _ : ↥F ↦ J) a)
    let R (a : ↥F) : StrongDual ℝ J :=
      Rx.comp (ContinuousLinearMap.single ℝ (fun _ : ↥F ↦ J) a)
    have hΦ_eq (x y : ↥F → J) :
        Φ (x, y) = (∑ a : ↥F, L a (x a)) + (∑ a : ↥F, R a (y a)) := by
      have h1 : (∑ a : ↥F, L a (x a)) = Lx x := by
        simp only [L, ContinuousLinearMap.comp_apply]
        exact clm_sum_single Lx x
      have h2 : (∑ a : ↥F, R a (y a)) = Rx y := by
        simp only [R, ContinuousLinearMap.comp_apply]
        exact clm_sum_single Rx y
      rw [h1]
      rw [h2]
      exact (ContinuousLinearMap.comp_inl_add_comp_inr Φ (x, y)).symm
    have h_real (F₀ : StrongDual ℝ J) {f_u : J → J} {a : J}
        (ht : Tendsto (fun u ↦ toWeakSpace ℂ J (f_u u)) l (𝓝 (toWeakSpace ℂ J a))) :
        Tendsto (fun u ↦ F₀ (f_u (cut u))) l (𝓝 (F₀ a)) := by
      have h1 := (weakSpace_tendsto_iff.mp ht) (complexifyRealDual F₀)
      have hre_eq (x : J) : (complexifyRealDual F₀ x).re = F₀ x := by
        change ((F₀ x : ℂ) - Complex.I * (F₀ (Complex.I • x) : ℂ)).re = F₀ x
        simp
      have h3 : Tendsto (fun u ↦ F₀ (f_u u)) l (𝓝 (F₀ a)) := by
        have h2 := (Complex.continuous_re.tendsto _).comp h1
        simpa only [Function.comp_def, hre_eq] using h2
      exact h3.congr' (by filter_upwards [hcut_ev] with u hu; rw [hu])
    have hsum_tend {g : ↥F → J → ℝ} {b : ↥F → ℝ}
        (hg : ∀ a : ↥F, Tendsto (g a) l (𝓝 (b a))) :
        Tendsto (fun u ↦ ∑ a : ↥F, g a u) l (𝓝 (∑ a : ↥F, b a)) := by
      have aux (s : Finset ↥F) : Tendsto (fun u ↦ ∑ a ∈ s, g a u) l (𝓝 (∑ a ∈ s, b a)) := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert a s has ih => simp only [Finset.sum_insert has]; exact (hg a).add ih
      exact aux Finset.univ
    have htend := Tendsto.add
      (hsum_tend fun a ↦ h_real (L a) (hl_left a.val))
      (hsum_tend fun a ↦ h_real (R a) (hl_right a.val))
    exact (htend.congr fun u ↦ (hΦ_eq _ _).symm).trans_eq (congrArg 𝓝 (hΦ_eq _ _).symm)
  let K : Set ((↥F → J) × (↥F → J)) :=
    { z | ∃ u ∈ Metric.closedBall (0 : J) 1, z = (fun a ↦ u * a.val, fun a ↦ a.val * u) }
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ s t hs ht hst
    refine ⟨s • u + t • v, (convex_closedBall (0 : J) 1) hu hv hs ht hst, ?_⟩
    refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ ?_)
    · change s • (u * a.val) + t • (v * a.val) = (s • u + t • v) * a.val
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    · change s • (a.val * u) + t • (a.val * v) = a.val * (s • u + t • v)
      rw [mul_add, mul_smul_comm, mul_smul_comm]
  have hhull_sub : convexHull ℝ (range φ) ⊆ K := convexHull_min (range_subset_iff.mpr fun u ↦
    ⟨cut u, by simpa [Metric.mem_closedBall, dist_zero_right] using hcut_norm u, rfl⟩) hK_conv
  obtain ⟨z, hz_hull, hz_dist⟩ :=
    Metric.mem_closure_iff.mp (TauCeti.mem_closure_convexHull_range_of_tendsto_weak hweak_prod) ε hε
  obtain ⟨u, hu_ball, rfl⟩ := hhull_sub hz_hull
  refine ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball, fun a ha ↦ ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hz_dist
  dsimp only [target] at hz_dist
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm]
    exact (norm_le_pi_norm (fun b : ↥F ↦ u * b.val - b.val) ⟨a, ha⟩).trans_lt hz_dist.1
  · rw [dist_eq_norm]
    exact (norm_le_pi_norm (fun b : ↥F ↦ b.val * u - b.val) ⟨a, ha⟩).trans_lt hz_dist.2

end EffrosRuanHelpers

section EffrosRuan

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

variable {C : Type*} [CStarAlgebra C]

private noncomputable def nonUnitalSubalgebraValLI {A : Subalgebra ℂ C}
    (J : NonUnitalSubalgebra ℂ ↥A) : ↥J →ₗᵢ[ℂ] ↥A where
  toLinearMap := { toFun x := x.val, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  norm_map' _ := rfl

private noncomputable def bidualInclJ {A : Subalgebra ℂ C} (J : NonUnitalSubalgebra ℂ ↥A) :
    StrongDual ℂ (StrongDual ℂ ↥J) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
  ContinuousLinearMap.precomp ℂ
    (ContinuousLinearMap.precomp ℂ (nonUnitalSubalgebraValLI J).toContinuousLinearMap)

private lemma exists_bidualLift_of_annihilator {A : Subalgebra ℂ C}
    (J : NonUnitalSubalgebra ℂ ↥A) {Φ : StrongDual ℂ (StrongDual ℂ ↥A)}
    (hΦ : ∀ f : StrongDual ℂ ↥A, (∀ x ∈ J, f x = 0) → Φ f = 0) :
    ∃ E : StrongDual ℂ (StrongDual ℂ ↥J), ‖E‖ ≤ ‖Φ‖ ∧ bidualInclJ J E = Φ := by
  let j := (nonUnitalSubalgebraValLI J).toContinuousLinearMap
  let extFn (g : StrongDual ℂ ↥J) :=
    Classical.choose ((nonUnitalSubalgebraValLI J).exists_extension_norm_eq g)
  have hext_spec (g : StrongDual ℂ ↥J) : (extFn g).comp j = g ∧ ‖extFn g‖ = ‖g‖ :=
    Classical.choose_spec ((nonUnitalSubalgebraValLI J).exists_extension_norm_eq g)
  have hindep (g : StrongDual ℂ ↥J) (f : StrongDual ℂ ↥A) (hf : f.comp j = g) :
      Φ f = Φ (extFn g) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hΦ (f - extFn g) fun x hx ↦ sub_eq_zero.mpr ?_
    exact DFunLike.congr_fun (hf.trans (hext_spec g).1.symm) ⟨x, hx⟩
  let E : StrongDual ℂ (StrongDual ℂ ↥J) := LinearMap.mkContinuous
    { toFun g := Φ (extFn g)
      map_add' g₁ g₂ := by
        rw [← hindep (g₁ + g₂) (extFn g₁ + extFn g₂)
          (by ext x; simp [(hext_spec _).1]), map_add]
      map_smul' c g := by
        rw [← hindep (c • g) (c • extFn g)
          (by ext x; simp [(hext_spec _).1]), map_smul, RingHom.id_apply] }
    ‖Φ‖ fun g ↦ (Φ.le_opNorm (extFn g)).trans_eq (by rw [(hext_spec g).2])
  refine ⟨E, LinearMap.mkContinuous_norm_le _ (norm_nonneg Φ) _, ?_⟩
  ext f; change E (f.comp j) = Φ f; exact (hindep (f.comp j) f rfl).symm

private lemma bidualInclJ_mem_closure_range {A : Subalgebra ℂ C}
    (J : NonUnitalSubalgebra ℂ ↥A) (E : StrongDual ℂ (StrongDual ℂ ↥J)) :
    StrongDual.toWeakDual (bidualInclJ J E) ∈ closure (range fun u : ↥J ↦
      StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ ↥A (u : ↥A))) := by
  have hcont := WeakDual.continuous_precomp
    (ContinuousLinearMap.precomp ℂ (nonUnitalSubalgebraValLI J).toContinuousLinearMap :
      StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥J)
  have hmem : StrongDual.toWeakDual E ∈
      closure (range (NormedSpace.inclusionInDoubleDualWeak ℂ ↥J)) :=
    (NormedSpace.denseRange_inclusionInDoubleDualWeak ℂ ↥J).closure_range ▸ Set.mem_univ _
  have him := image_closure_subset_closure_image hcont ⟨StrongDual.toWeakDual E, hmem, rfl⟩
  change StrongDual.toWeakDual (bidualInclJ J E) ∈ _ at him
  refine closure_mono ?_ him
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  obtain ⟨u, rfl⟩ := (toWeakSpace ℂ ↥J).surjective w
  exact ⟨u, (ContinuousLinearMap.toWeakDual_precomp_precomp_inclusionInDoubleDualWeak
    (nonUnitalSubalgebraValLI J).toContinuousLinearMap u).symm⟩

private lemma isMIdeal_submodule_twoSided (A : Subalgebra ℂ C) [Nontrivial C]
    {J : Submodule ℂ ↥A} (hJ : J.IsMIdeal) :
    ∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J := by
  obtain ⟨hJ_closed, hJ_lsum⟩ := Submodule.isMIdeal_iff.mp hJ
  obtain ⟨P, hP, hPr⟩ := Submodule.isLSummand_iff.mp hJ_lsum
  let Q : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A := 1 - P
  have hQ : IsLprojection (StrongDual ℂ ↥A) Q := hP.Lcomplement
  let Pi : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
    ContinuousLinearMap.precomp ℂ Q
  have hmem_range (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) :
      Pi Φ = Φ ↔ ∀ f : StrongDual ℂ ↥A, (∀ x ∈ J, f x = 0) → Φ f = 0 := by
    have hann (f : StrongDual ℂ ↥A) : (∀ x ∈ J, f x = 0) ↔ ∃ g : StrongDual ℂ ↥A, P g = f := by
      have h1 : f ∈ J.orthogonalBilin (topDualPairing ℂ ↥A).flip ↔ ∀ x ∈ J, f x = 0 :=
        Submodule.mem_orthogonalBilin
      rw [← h1, ← hPr, LinearMap.mem_range]; rfl
    constructor
    · intro hΦ f hf; obtain ⟨g, rfl⟩ := (hann f).mp hf
      have hQP : Q (P g) = 0 := DFunLike.congr_fun hP.proj.one_sub_mul_self g
      calc Φ (P g) = Pi Φ (P g) := by rw [hΦ]
        _ = Φ (Q (P g)) := rfl
        _ = 0 := by rw [hQP, map_zero]
    · intro hΦ; ext f; change Φ (Q f) = Φ f; rw [← sub_eq_zero, ← map_sub]
      refine hΦ (Q f - f) fun x hx ↦ ?_
      have hQf : Q f - f = -(P f) := by change (f - P f) - f = -(P f); rw [sub_sub_cancel_left]
      have hPx : P f ∈ J.orthogonalBilin (topDualPairing ℂ ↥A).flip := by
        rw [← hPr]; exact ⟨f, rfl⟩
      have h0 : P f x = 0 := Submodule.mem_orthogonalBilin.mp hPx x hx
      rw [hQf, neg_apply, h0, neg_zero]
  intro a ha b
  have ha_fix : Pi (NormedSpace.inclusionInDoubleDual ℂ ↥A a) =
      NormedSpace.inclusionInDoubleDual ℂ ↥A a := (hmem_range _).mpr fun f hf ↦ hf a ha
  have hmul_left : Pi (NormedSpace.inclusionInDoubleDual ℂ ↥A (a * b)) =
      NormedSpace.inclusionInDoubleDual ℂ ↥A (a * b) := by
    rw [← TauCeti.arensMul_inclusionInDoubleDual,
      (Subalgebra.precomp_lProj_eq_arensMul A hQ _).1,
      ← TauCeti.arensMul_assoc, ← (Subalgebra.precomp_lProj_eq_arensMul A hQ _).1, ha_fix]
  have hmul_right : Pi (NormedSpace.inclusionInDoubleDual ℂ ↥A (b * a)) =
      NormedSpace.inclusionInDoubleDual ℂ ↥A (b * a) := by
    rw [← TauCeti.arensMul_inclusionInDoubleDual,
      (Subalgebra.precomp_lProj_eq_arensMul A hQ _).2,
      TauCeti.arensMul_assoc, ← (Subalgebra.precomp_lProj_eq_arensMul A hQ _).2, ha_fix]
  refine ⟨?_, ?_⟩
  · by_contra hnot
    obtain ⟨f, hf, hf1⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hJ_closed hnot
    have h0 : f (a * b) = 0 := (hmem_range _).mp hmul_left f hf
    rw [h0] at hf1; exact zero_ne_one hf1
  · by_contra hnot
    obtain ⟨f, hf, hf1⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hJ_closed hnot
    have h0 : f (b * a) = 0 := (hmem_range _).mp hmul_right f hf
    rw [h0] at hf1; exact zero_ne_one hf1

private lemma isMIdeal_forward_cau (A : Subalgebra ℂ C) [Nontrivial C]
    {J : NonUnitalSubalgebra ℂ ↥A} (hJ : J.toSubmodule.IsMIdeal) :
    NormedRing.HasContractiveApproximateUnit ↥J := by
  obtain ⟨_, hJ_lsum⟩ := Submodule.isMIdeal_iff.mp hJ
  obtain ⟨P, hP, hPr⟩ := Submodule.isLSummand_iff.mp hJ_lsum
  let Q : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A := 1 - P
  have hQ : IsLprojection (StrongDual ℂ ↥A) Q := hP.Lcomplement
  let PiOp : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
    ContinuousLinearMap.precomp ℂ Q
  let ι1 : StrongDual ℂ (StrongDual ℂ ↥A) := NormedSpace.inclusionInDoubleDual ℂ ↥A 1
  let e := PiOp ι1
  have he_ann : ∀ f : StrongDual ℂ ↥A, (∀ x ∈ J, f x = 0) → e f = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, P g = f := by
      have h1 : f ∈ J.toSubmodule.orthogonalBilin (topDualPairing ℂ ↥A).flip :=
        Submodule.mem_orthogonalBilin.mpr hf
      rw [← hPr] at h1; exact LinearMap.mem_range.mp h1
    have hQP : Q (P g) = 0 := DFunLike.congr_fun hP.proj.one_sub_mul_self g
    change ι1 (Q (P g)) = 0; rw [hQP, map_zero]
  obtain ⟨E, hE_norm, hE_eq⟩ := exists_bidualLift_of_annihilator J he_ann
  have hE_le1 : ‖E‖ ≤ 1 := hE_norm.trans
    ((hQ.precomp.norm_smul_le ι1).trans_eq (Subalgebra.norm_inclusionInDoubleDual_one A))
  have hE_mem : StrongDual.toWeakDual E ∈
      closure (NormedSpace.inclusionInDoubleDualWeak ℂ ↥J ''
        (toWeakSpace ℂ ↥J '' Metric.closedBall 0 1)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one ℂ ↥J]
    simpa [Metric.mem_closedBall, dist_zero_right] using hE_le1
  let jMap : ↥J → WeakDual ℂ (StrongDual ℂ ↥J) :=
    fun u ↦ NormedSpace.inclusionInDoubleDualWeak ℂ ↥J (toWeakSpace ℂ ↥J u)
  let l : Filter ↥J :=
    Filter.comap jMap (𝓝 (StrongDual.toWeakDual E)) ⊓ 𝓟 (Metric.closedBall (0 : ↥J) 1)
  have hl_ne : l.NeBot := Filter.inf_principal_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
    obtain ⟨_, hV_mem, _, ⟨u, hu, rfl⟩, rfl⟩ := mem_closure_iff_nhds.mp hE_mem V hV
    exact ⟨u, hVU hV_mem, hu⟩
  have hl_ball : ∀ᶠ u in l, ‖u‖ ≤ 1 := by
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with u hu
    simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hl_incl : Tendsto (fun u : ↥J ↦ StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ ↥A (u : ↥A))) l (𝓝 (StrongDual.toWeakDual e)) := by
    have hcont := WeakDual.continuous_precomp
      (ContinuousLinearMap.precomp ℂ (nonUnitalSubalgebraValLI J).toContinuousLinearMap :
        StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥J)
    have hc : Tendsto jMap l (𝓝 (StrongDual.toWeakDual E)) := tendsto_inf_left tendsto_comap
    have h1 := (hcont.tendsto (StrongDual.toWeakDual E)).comp hc
    change Tendsto _ l (𝓝 (StrongDual.toWeakDual (bidualInclJ J E))) at h1
    rw [hE_eq] at h1
    refine h1.congr' (Eventually.of_forall fun u ↦ ?_)
    exact ContinuousLinearMap.toWeakDual_precomp_precomp_inclusionInDoubleDualWeak
      (nonUnitalSubalgebraValLI J).toContinuousLinearMap u
  have hPi_incl (a : ↥J) :
      PiOp (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) =
        NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A) := by
    ext f
    have hPa : P f ∈ J.toSubmodule.orthogonalBilin (topDualPairing ℂ ↥A).flip := by
      rw [← hPr]; exact ⟨f, rfl⟩
    have h0 : P f (a : ↥A) = 0 := Submodule.mem_orthogonalBilin.mp hPa (a : ↥A) a.property
    change f (a : ↥A) - P f (a : ↥A) = f (a : ↥A); rw [h0, sub_zero]
  have hl_left (a : ↥J) :
      Tendsto (fun u ↦ toWeakSpace ℂ ↥J (u * a)) l (𝓝 (toWeakSpace ℂ ↥J a)) := by
    rw [weakSpace_tendsto_iff]; intro g
    obtain ⟨f, hf, _⟩ := (nonUnitalSubalgebraValLI J).exists_extension_norm_eq g
    have hev := Subalgebra.tendsto_weakDual_arensMul_left hl_incl (a : ↥A) f
    have hlim : TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) =
        NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A) := by
      rw [← (Subalgebra.precomp_lProj_eq_arensMul A hQ _).1, hPi_incl a]
    rw [hlim] at hev
    exact (hev.congr fun u ↦ by change f ((u : ↥A) * a) = g (u * a); rw [← hf]; rfl).trans_eq
      (congrArg 𝓝 (by change f (a : ↥A) = g a; rw [← hf]; rfl))
  have hl_right (a : ↥J) :
      Tendsto (fun u ↦ toWeakSpace ℂ ↥J (a * u)) l (𝓝 (toWeakSpace ℂ ↥J a)) := by
    rw [weakSpace_tendsto_iff]; intro g
    obtain ⟨f, hf, _⟩ := (nonUnitalSubalgebraValLI J).exists_extension_norm_eq g
    have hev := Subalgebra.tendsto_weakDual_arensMul_right hl_incl (a : ↥A) f
    have hlim : TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) e =
        NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A) := by
      rw [← (Subalgebra.precomp_lProj_eq_arensMul A hQ _).2, hPi_incl a]
    rw [hlim] at hev
    exact (hev.congr fun u ↦ by change f ((a : ↥A) * u) = g (a * u); rw [← hf]; rfl).trans_eq
      (congrArg 𝓝 (by change f (a : ↥A) = g a; rw [← hf]; rfl))
  exact approx_unit_from_weak_left_right hl_ne hl_ball hl_left hl_right

private lemma cluster_idempotent_of_cau (A : Subalgebra ℂ C)
    {J : NonUnitalSubalgebra ℂ ↥A}
    (hJ_ideal : ∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J)
    (hJ_cau : NormedRing.HasContractiveApproximateUnit ↥J) :
    ∃ e : StrongDual ℂ (StrongDual ℂ ↥A), ‖e‖ ≤ 1 ∧
      (∀ f : StrongDual ℂ ↥A, (∀ x ∈ J, f x = 0) → e f = 0) ∧
      (∀ a : ↥J,
        TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) =
          NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A) ∧
        TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) e =
          NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) ∧
      (∀ Φ f, (∀ x ∈ J, f x = 0) →
        TauCeti.arensMul ℂ ↥A e Φ f = 0 ∧ TauCeti.arensMul ℂ ↥A Φ e f = 0) ∧
      (∀ Φ, TauCeti.arensMul ℂ ↥A e Φ = TauCeti.arensMul ℂ ↥A Φ e) ∧
      TauCeti.arensMul ℂ ↥A e e = e := by
  obtain ⟨l, hl⟩ := NormedRing.hasContractiveApproximateUnit_iff_exists_filter.mp hJ_cau
  have := hl.neBot
  let φ : ↥J → WeakDual ℂ (StrongDual ℂ ↥A) :=
    fun u ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ ↥A (u : ↥A))
  let K : Set (WeakDual ℂ (StrongDual ℂ ↥A)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hφK : Filter.map φ l ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [hl.eventually_norm_le_one] with u hu
    rw [Set.mem_preimage]; dsimp [φ, K]
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact ((NormedSpace.inclusionInDoubleDualLi ℂ (E := ↥A)).norm_map (u : ↥A)).le.trans hu
  obtain ⟨e_w, he_mem, he_clus⟩ := (WeakDual.isCompact_closedBall 0 1).exists_clusterPt hφK
  let e : StrongDual ℂ (StrongDual ℂ ↥A) := WeakDual.toStrongDual e_w
  have he_norm : ‖e‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using he_mem
  let l' : Filter ↥J := l ⊓ Filter.comap φ (𝓝 e_w)
  have hl'_ne : l'.NeBot := Filter.inf_neBot_iff.mpr fun {S} hS {T} hT ↦ by
    obtain ⟨V, hV, hVT⟩ := Filter.mem_comap.mp hT
    obtain ⟨_, hV_mem, u, huS, rfl⟩ := he_clus.neBot.nonempty_of_mem (Filter.inter_mem
      (Filter.mem_inf_of_left hV) (Filter.mem_inf_of_right
        (Filter.mem_map.mpr (Filter.mem_of_superset hS (Set.subset_preimage_image φ S)))))
    exact ⟨u, huS, hVT hV_mem⟩
  have hl'_tend : Tendsto φ l' (𝓝 (StrongDual.toWeakDual e)) := tendsto_inf_right tendsto_comap
  have he_ann (f : StrongDual ℂ ↥A) (hf : ∀ x ∈ J, f x = 0) : e f = 0 :=
    tendsto_nhds_unique (((WeakDual.continuous_eval continuous_id f).tendsto _).comp hl'_tend)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun u ↦ (hf (u : ↥A) u.property).symm))
  have he_mul_j (a : ↥J) :
      TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) =
        NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A) ∧
      TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A)) e =
        NormedSpace.inclusionInDoubleDual ℂ ↥A (a : ↥A) := by
    constructor <;> refine ContinuousLinearMap.ext fun f ↦ ?_
    · exact tendsto_nhds_unique (Subalgebra.tendsto_weakDual_arensMul_left hl'_tend (a : ↥A) f)
        ((f.continuous.tendsto (a : ↥A)).comp ((continuous_subtypeVal.tendsto a).comp
          ((hl.tendsto_mul_right a).mono_left inf_le_left)))
    · exact tendsto_nhds_unique (Subalgebra.tendsto_weakDual_arensMul_right hl'_tend (a : ↥A) f)
        ((f.continuous.tendsto (a : ↥A)).comp ((continuous_subtypeVal.tendsto a).comp
          ((hl.tendsto_mul_left a).mono_left inf_le_left)))
  have he_ideal (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) (f : StrongDual ℂ ↥A)
      (hf : ∀ x ∈ J, f x = 0) :
      TauCeti.arensMul ℂ ↥A e Φ f = 0 ∧ TauCeti.arensMul ℂ ↥A Φ e f = 0 := by
    have hdense := NormedSpace.denseRange_inclusionInDoubleDualWeak ℂ ↥A
    have hbase (b : ↥A) :
        TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A b) f = 0 ∧
        TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A b) e f = 0 :=
      ⟨tendsto_nhds_unique (Subalgebra.tendsto_weakDual_arensMul_left hl'_tend b f)
        (tendsto_const_nhds.congr'
          (Eventually.of_forall fun u ↦ (hf _ (hJ_ideal (u : ↥A) u.property b).1).symm)),
       tendsto_nhds_unique (Subalgebra.tendsto_weakDual_arensMul_right hl'_tend b f)
        (tendsto_const_nhds.congr'
          (Eventually.of_forall fun u ↦ (hf _ (hJ_ideal (u : ↥A) u.property b).2).symm))⟩
    exact ⟨congrFun (hdense.equalizer
        (WeakDual.continuous_eval (Subalgebra.continuous_toWeakDual_arensMul_right A e) f)
        continuous_const (funext fun w ↦ by
        obtain ⟨b, rfl⟩ := (toWeakSpace ℂ ↥A).surjective w; exact (hbase b).1))
        (StrongDual.toWeakDual Φ),
      congrFun (hdense.equalizer
        (WeakDual.continuous_eval (TauCeti.continuous_toWeakDual_arensMul_left e) f)
        continuous_const (funext fun w ↦ by
        obtain ⟨b, rfl⟩ := (toWeakSpace ℂ ↥A).surjective w; exact (hbase b).2))
        (StrongDual.toWeakDual Φ)⟩
  have he_unit_ann (Ψ : StrongDual ℂ (StrongDual ℂ ↥A))
      (hΨ : ∀ f : StrongDual ℂ ↥A, (∀ x ∈ J, f x = 0) → Ψ f = 0) :
      TauCeti.arensMul ℂ ↥A e Ψ = Ψ ∧ TauCeti.arensMul ℂ ↥A Ψ e = Ψ := by
    obtain ⟨E_Ψ, _, hE_Ψ⟩ := exists_bidualLift_of_annihilator J hΨ
    have hclos : StrongDual.toWeakDual Ψ ∈ closure (range fun u : ↥J ↦
        StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ ↥A (u : ↥A))) := by
      simpa only [hE_Ψ] using bidualInclJ_mem_closure_range J E_Ψ
    constructor <;> refine ContinuousLinearMap.ext fun f ↦ ?_
    · exact (isClosed_eq
        (WeakDual.continuous_eval (Subalgebra.continuous_toWeakDual_arensMul_right A e) f)
        (WeakDual.continuous_eval continuous_id f)).closure_subset_iff.mpr
        (by rintro _ ⟨u, rfl⟩; exact congrArg (fun X ↦ X f) (he_mul_j u).1) hclos
    · exact (isClosed_eq
        (WeakDual.continuous_eval (TauCeti.continuous_toWeakDual_arensMul_left e) f)
        (WeakDual.continuous_eval continuous_id f)).closure_subset_iff.mpr
        (by rintro _ ⟨u, rfl⟩; exact congrArg (fun X ↦ X f) (he_mul_j u).2) hclos
  have he_comm (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) :
      TauCeti.arensMul ℂ ↥A e Φ = TauCeti.arensMul ℂ ↥A Φ e := by
    have h1 := (he_unit_ann (TauCeti.arensMul ℂ ↥A e Φ) (fun f hf ↦ (he_ideal Φ f hf).1)).2
    have h2 := (he_unit_ann (TauCeti.arensMul ℂ ↥A Φ e) (fun f hf ↦ (he_ideal Φ f hf).2)).1
    rw [← h1, TauCeti.arensMul_assoc, h2]
  exact ⟨e, he_norm, he_ann, he_mul_j, he_ideal, he_comm, (he_unit_ann e he_ann).1⟩

private lemma precomp_op_of_arensMul_left (A : Subalgebra ℂ C)
    (e : StrongDual ℂ (StrongDual ℂ ↥A)) (he_norm : ‖e‖ ≤ 1) :
    ∃ Q : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A,
      ContinuousLinearMap.precomp ℂ Q = TauCeti.arensMul ℂ ↥A e := by
  let L_fun (f : StrongDual ℂ ↥A) : StrongDual ℂ (WeakDual ℂ (StrongDual ℂ ↥A)) :=
    { toFun Φ := (TauCeti.arensMul ℂ ↥A e (WeakDual.toStrongDual Φ)) f
      map_add' Φ₁ Φ₂ := by
        change (TauCeti.arensMul ℂ ↥A e (WeakDual.toStrongDual Φ₁ +
          WeakDual.toStrongDual Φ₂)) f = _
        rw [map_add]; rfl
      map_smul' c Φ := by
        change (TauCeti.arensMul ℂ ↥A e (c • WeakDual.toStrongDual Φ)) f = _
        rw [map_smul]; rfl
      cont := WeakDual.continuous_eval
        (Subalgebra.continuous_toWeakDual_arensMul_right A e) f }
  have hQ_ex (f : StrongDual ℂ ↥A) :
      ∃ q : StrongDual ℂ ↥A, ∀ Φ : StrongDual ℂ (StrongDual ℂ ↥A),
        Φ q = TauCeti.arensMul ℂ ↥A e Φ f := by
    obtain ⟨q, hq⟩ := WeakDual.exists_forall_apply_eq_apply (L_fun f)
    exact ⟨q, fun Φ ↦ (hq (StrongDual.toWeakDual Φ)).symm⟩
  let q_fn (f : StrongDual ℂ ↥A) := Classical.choose (hQ_ex f)
  have hq_spec (f : StrongDual ℂ ↥A) (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) :
      Φ (q_fn f) = TauCeti.arensMul ℂ ↥A e Φ f := Classical.choose_spec (hQ_ex f) Φ
  let Q : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A := LinearMap.mkContinuous
    { toFun := q_fn
      map_add' f₁ f₂ := by
        ext a; have h := hq_spec (f₁ + f₂) (NormedSpace.inclusionInDoubleDual ℂ ↥A a)
        have h1 := hq_spec f₁ (NormedSpace.inclusionInDoubleDual ℂ ↥A a)
        have h2 := hq_spec f₂ (NormedSpace.inclusionInDoubleDual ℂ ↥A a)
        change (NormedSpace.inclusionInDoubleDual ℂ ↥A a) (q_fn (f₁ + f₂)) =
          (NormedSpace.inclusionInDoubleDual ℂ ↥A a) (q_fn f₁) +
            (NormedSpace.inclusionInDoubleDual ℂ ↥A a) (q_fn f₂)
        rw [h, map_add, ← h1, ← h2]
      map_smul' c f := by
        ext a; have h := hq_spec (c • f) (NormedSpace.inclusionInDoubleDual ℂ ↥A a)
        have h1 := hq_spec f (NormedSpace.inclusionInDoubleDual ℂ ↥A a)
        change (NormedSpace.inclusionInDoubleDual ℂ ↥A a) (q_fn (c • f)) =
          c • (NormedSpace.inclusionInDoubleDual ℂ ↥A a) (q_fn f)
        rw [h, map_smul, ← h1] }
    1 fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ by
      change ‖(NormedSpace.inclusionInDoubleDual ℂ ↥A a) (q_fn f)‖ ≤ 1 * ‖f‖ * ‖a‖
      rw [hq_spec f (NormedSpace.inclusionInDoubleDual ℂ ↥A a)]
      have hnorm : ‖TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A a)‖ ≤ ‖a‖ :=
        (TauCeti.norm_arensMul_le e _).trans ((mul_le_mul he_norm
          ((NormedSpace.inclusionInDoubleDualLi ℂ (E := ↥A)).norm_map a).le
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      exact ((ContinuousLinearMap.le_opNorm _ f).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))).trans_eq (by ring)
  exact ⟨Q, ContinuousLinearMap.ext fun Φ ↦ ContinuousLinearMap.ext fun f ↦ hq_spec f Φ⟩

private lemma isMIdeal_reverse (A : Subalgebra ℂ C)
    {J : NonUnitalSubalgebra ℂ ↥A} (hJ_closed : IsClosed (J : Set ↥A))
    (hJ_ideal : ∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J)
    (hJ_cau : NormedRing.HasContractiveApproximateUnit ↥J) :
    J.toSubmodule.IsMIdeal := by
  obtain ⟨e, he_norm, _, he_mul_j, he_ideal, he_comm, he_idem⟩ :=
    cluster_idempotent_of_cau A hJ_ideal hJ_cau
  obtain ⟨Q, hprecomp_eq⟩ := precomp_op_of_arensMul_left A e he_norm
  let Pi : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
    ContinuousLinearMap.precomp ℂ Q
  let p : CStarAlgebra.envelopingVonNeumann C := Subalgebra.bidualToVNA A e
  let pOp : EnvH C →L[ℂ] EnvH C := p
  have hpOp2 : pOp * pOp = pOp :=
    congrArg Subtype.val (show p * p = p by dsimp [p]; rw [← Subalgebra.bidualToVNA_mul, he_idem])
  have hpn : ‖pOp‖ ≤ 1 := (Subalgebra.norm_bidualToVNA A e).le.trans he_norm
  have horth := hilbert_orth_of_idem_norm_le_one pOp hpOp2 hpn
  have hM_proj : IsMprojection (StrongDual ℂ (StrongDual ℂ ↥A)) Pi := by
    refine ⟨?_, fun Φ ↦ ?_⟩
    · ext Φ f; change (Pi (Pi Φ)) f = _
      rw [show Pi = ContinuousLinearMap.precomp ℂ Q from rfl, hprecomp_eq,
        ← TauCeti.arensMul_assoc, he_idem]
    · let x := Subalgebra.bidualToVNA A Φ
      let xOp : EnvH C →L[ℂ] EnvH C := x
      have hcomm : pOp * xOp = xOp * pOp := congrArg Subtype.val (show p * x = x * p by
        dsimp [p, x]; rw [← Subalgebra.bidualToVNA_mul, ← Subalgebra.bidualToVNA_mul, he_comm])
      have hpx_norm : ‖Pi • Φ‖ = ‖pOp * xOp‖ := by
        change ‖ContinuousLinearMap.precomp ℂ Q Φ‖ = ‖p * x‖
        rw [hprecomp_eq, ← Subalgebra.norm_bidualToVNA A, Subalgebra.bidualToVNA_mul]
      have h1px_norm : ‖(1 - Pi) • Φ‖ = ‖(1 - pOp) * xOp‖ := by
        change ‖Φ - ContinuousLinearMap.precomp ℂ Q Φ‖ = ‖x - p * x‖
        rw [← Subalgebra.norm_bidualToVNA A, map_sub, hprecomp_eq, Subalgebra.bidualToVNA_mul]
      rw [hpx_norm, h1px_norm, ← Subalgebra.norm_bidualToVNA A Φ]
      exact vna_norm_eq_max_of_commute_orthProj pOp xOp hpOp2 hpn horth hcomm
  have hQ : IsLprojection (StrongDual ℂ ↥A) Q := by
    dsimp only [Pi] at hM_proj
    exact NormedSpace.isMProjection_precomp_iff.mp hM_proj
  refine Submodule.isMIdeal_iff.mpr
    ⟨hJ_closed, Submodule.isLSummand_iff.mpr ⟨1 - Q, hQ.Lcomplement, ?_⟩⟩
  ext f
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonalBilin,
    LinearMap.flip_apply, topDualPairing_apply]
  constructor
  · rintro ⟨g, rfl⟩ x hx
    have hQ1 : Q ((1 - Q) g) = 0 := DFunLike.congr_fun hQ.proj.mul_one_sub_self g
    have h1 := congrArg (fun Φ : StrongDual ℂ (StrongDual ℂ ↥A) ↦ Φ ((1 - Q) g))
      (he_mul_j ⟨x, hx⟩).1
    change TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A x) ((1 - Q) g) =
      (NormedSpace.inclusionInDoubleDual ℂ ↥A x) ((1 - Q) g) at h1
    rw [← hprecomp_eq] at h1
    change (NormedSpace.inclusionInDoubleDual ℂ ↥A x) (Q ((1 - Q) g)) = _ at h1
    rw [hQ1, map_zero] at h1; exact h1.symm
  · intro hf
    refine ⟨f, ?_⟩
    have hQf0 : Q f = 0 := by
      ext a
      change (ContinuousLinearMap.precomp ℂ Q (NormedSpace.inclusionInDoubleDual ℂ ↥A a)) f = 0
      rw [hprecomp_eq]; exact (he_ideal (NormedSpace.inclusionInDoubleDual ℂ ↥A a) f hf).1
    simp [hQf0]

/-- **Effros--Ruan Theorem**: a non-unital subalgebra `J` of a unital subalgebra `A` of a
unital complex $C^*$-algebra `C` is an $M$-ideal in `A` if and only if `J` is a norm-closed
two-sided ideal of `A` admitting a contractive two-sided approximate unit. -/
theorem Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit
    (A : Subalgebra ℂ C) (J : NonUnitalSubalgebra ℂ ↥A) :
    J.toSubmodule.IsMIdeal ↔
      IsClosed (J : Set ↥A) ∧
        (∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J) ∧
        NormedRing.HasContractiveApproximateUnit ↥J := by
  rcases subsingleton_or_nontrivial C with _ | _
  · have : Subsingleton ↥A := inferInstance
    have : Subsingleton ↥J := inferInstance
    have hmem0 (x : ↥A) : x ∈ J := by rw [Subsingleton.elim x 0]; exact J.zero_mem
    have htop : J.toSubmodule = ⊤ := eq_top_iff.mpr fun x _ ↦ hmem0 x
    have hclosed : IsClosed (J : Set ↥A) := by
      rw [Set.eq_univ_iff_forall.mpr hmem0]; exact isClosed_univ
    refine ⟨fun _ ↦ ⟨hclosed, fun _ _ _ ↦ ⟨hmem0 _, hmem0 _⟩,
      NormedRing.hasContractiveApproximateUnit_of_subsingleton ↥J⟩, fun _ ↦ ?_⟩
    rw [htop]; exact Submodule.isMIdeal_top
  · exact ⟨fun hJ ↦ ⟨(Submodule.isMIdeal_iff.mp hJ).1,
      isMIdeal_submodule_twoSided A hJ, isMIdeal_forward_cau A hJ⟩,
      fun ⟨hclosed, hideal, hcau⟩ ↦ isMIdeal_reverse A hclosed hideal hcau⟩

/-- **Effros--Ruan Theorem (submodule form)**: a $\mathbb{C}$-linear subspace `J` of a unital
subalgebra `A` of a unital complex $C^*$-algebra `C` is an $M$-ideal in `A` if and only if `J`
is a norm-closed two-sided ideal admitting a contractive two-sided approximate unit. -/
theorem Subalgebra.isMIdeal_submodule_iff (A : Subalgebra ℂ C) (J : Submodule ℂ ↥A) :
    J.IsMIdeal ↔
      IsClosed (J : Set ↥A) ∧
        (∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J) ∧
        ∃ I : NonUnitalSubalgebra ℂ ↥A,
          (I : Set ↥A) = J ∧ NormedRing.HasContractiveApproximateUnit ↥I := by
  constructor
  · intro hJ
    have hideal : ∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J := by
      rcases subsingleton_or_nontrivial C with _ | _
      · intro x _ b; exact ⟨by rw [Subsingleton.elim (x * b) 0]; exact J.zero_mem,
          by rw [Subsingleton.elim (b * x) 0]; exact J.zero_mem⟩
      · exact isMIdeal_submodule_twoSided A hJ
    let I : NonUnitalSubalgebra ℂ ↥A :=
      { carrier := J, zero_mem' := J.zero_mem, add_mem' := J.add_mem,
        smul_mem' c _ hx := J.smul_mem c hx, mul_mem' ha _ := (hideal _ ha _).1 }
    exact ⟨(Submodule.isMIdeal_iff.mp hJ).1, hideal, I, rfl,
      ((Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit A I).mp
        hJ).2.2⟩
  · rintro ⟨hclosed, hideal, I, hIJ, hcau⟩
    have hmem (x : ↥A) : x ∈ I ↔ x ∈ J := by rw [← SetLike.mem_coe, hIJ, SetLike.mem_coe]
    rw [← (SetLike.coe_injective hIJ : I.toSubmodule = J)]
    refine (Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit
      A I).mpr ⟨by simpa [hIJ] using hclosed, fun a ha b ↦ ?_, hcau⟩
    have h := hideal a ((hmem a).mp ha) b; exact ⟨(hmem _).mpr h.1, (hmem _).mpr h.2⟩

end EffrosRuan

/-! ### Concrete $2 \times 2$ matrix witnesses and sharpness separations -/

section MatrixWitnesses

private noncomputable def cstarMatrixEntryCLM (i j : Fin 2) :
    CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun M := M i j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using CStarMatrix.norm_entry_le_norm (M := M) (i := i) (j := j)

private lemma isClosed_entry_zero {A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)}
    (i j : Fin 2) : IsClosed { M : ↥A | M.val i j = 0 } :=
  isClosed_singleton.preimage ((cstarMatrixEntryCLM i j).continuous.comp continuous_subtypeVal)

private noncomputable def entry11ZeroIdeal
    (A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) (h10 : ∀ a : ↥A, a.val 1 0 = 0) :
    NonUnitalSubalgebra ℂ ↥A where
  carrier := { M : ↥A | M.val 1 1 = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.val 1 1 + b.val 1 1 = 0
    rw [show a.val 1 1 = 0 from ha, show b.val 1 1 = 0 from hb, add_zero]
  smul_mem' c {a} ha := by change c * a.val 1 1 = 0; rw [show a.val 1 1 = 0 from ha, mul_zero]
  mul_mem' {a b} ha _ := by
    change (a.val * b.val) 1 1 = 0
    simp [CStarMatrix.mul_apply, Fin.sum_univ_two, h10 a, show a.val 1 1 = 0 from ha]

private lemma entry11ZeroIdeal_twoSided
    (A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) (h10 : ∀ a : ↥A, a.val 1 0 = 0) :
    ∀ a ∈ entry11ZeroIdeal A h10, ∀ b : ↥A,
      a * b ∈ entry11ZeroIdeal A h10 ∧ b * a ∈ entry11ZeroIdeal A h10 := fun a ha b ↦
  ⟨by change (a.val * b.val) 1 1 = 0
      simp [CStarMatrix.mul_apply, Fin.sum_univ_two, h10 a, show a.val 1 1 = 0 from ha],
   by change (b.val * a.val) 1 1 = 0
      simp [CStarMatrix.mul_apply, Fin.sum_univ_two, h10 b, show a.val 1 1 = 0 from ha]⟩

private lemma norm_diag_unit_zero :
    ‖CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))‖ = 1 := by
  let e := CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
  have hstar : star e * e = e := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [e, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]
  have hsq : ‖e‖ * ‖e‖ = ‖e‖ := by rw [← CStarRing.norm_star_mul_self, hstar]
  have hne : e ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; simp [e] at h00
  exact mul_right_cancel₀ (norm_pos_iff.mpr hne).ne' (by simpa using hsq)

/-- The $2 \times 2$ diagonal algebra has a proper nontrivial $M$-ideal. -/
theorem Subalgebra.exists_nontrivial_isMIdeal :
    ∃ (A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (J : NonUnitalSubalgebra ℂ ↥A),
      J.toSubmodule ≠ ⊥ ∧ J.toSubmodule ≠ ⊤ ∧ J.toSubmodule.IsMIdeal := by
  let A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := { M | M 0 1 = 0 ∧ M 1 0 = 0 }
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' {a b} ha hb :=
        ⟨by simp [CStarMatrix.mul_apply, show a 0 1 = 0 from ha.1, show b 0 1 = 0 from hb.1],
         by simp [CStarMatrix.mul_apply, show a 1 0 = 0 from ha.2, show b 1 0 = 0 from hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      algebraMap_mem' c := ⟨by simp [Algebra.algebraMap_eq_smul_one],
        by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  let J := entry11ZeroIdeal A (fun a ↦ a.property.2)
  let e₀₀ : ↥A := ⟨CStarMatrix.ofMatrix (Matrix.single 0 0 1), ⟨by simp, by simp⟩⟩
  have heJ : e₀₀ ∈ J := by change CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : ℂ)) 1 1 = 0; simp
  refine ⟨A, J, fun hbot ↦ ?_, fun htop ↦ ?_, ?_⟩
  · have heSub : e₀₀ ∈ J.toSubmodule := heJ
    rw [hbot] at heSub
    have h00 := congrArg (fun M : ↥A ↦ M.val 0 0) ((Submodule.mem_bot ℂ).mp heSub)
    simp [e₀₀] at h00
  · have h1 : (1 : ↥A) ∈ J.toSubmodule := htop ▸ Submodule.mem_top
    have h11 : (1 : ↥A).val 1 1 = 0 := h1
    simp at h11
  · refine (Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit
      A J).mpr ⟨isClosed_entry_zero 1 1, entry11ZeroIdeal_twoSided A (fun a ↦ a.property.2), ?_⟩
    let u : ↥J := ⟨e₀₀, heJ⟩
    have hu (x : ↥J) : u * x = x ∧ x * u = x := by
      refine ⟨Subtype.ext <| Subtype.ext ?_, Subtype.ext <| Subtype.ext ?_⟩ <;>
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [u, e₀₀, CStarMatrix.mul_apply,
              show x.val.val 0 1 = 0 from x.val.property.1,
              show x.val.val 1 0 = 0 from x.val.property.2,
              show x.val.val 1 1 = 0 from x.property]
    exact NormedRing.HasContractiveApproximateUnit.of_net (fun _ : Unit ↦ u)
      (fun _ ↦ by simpa [u, e₀₀] using norm_diag_unit_zero.le)
      (fun x ↦ by simpa only [(hu x).1] using tendsto_const_nhds)
      (fun x ↦ by simpa only [(hu x).2] using tendsto_const_nhds)

/-- A closed two-sided ideal of a unital operator algebra can admit a bounded two-sided
approximate unit without being an $M$-ideal (failing contractivity). -/
theorem Subalgebra.exists_twoSidedIdeal_hasBoundedApproxUnit_not_isMIdeal :
    ∃ (A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (J : NonUnitalSubalgebra ℂ ↥A),
      IsClosed (J : Set ↥A) ∧
        (∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J) ∧
        NormedRing.HasBoundedApproximateUnit ↥J ∧
        ¬ J.toSubmodule.IsMIdeal := by
  let A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := { M | M 1 0 = 0 ∧ M 0 1 = M 0 0 - M 1 1 }
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' {a b} ha hb :=
        ⟨by simp [CStarMatrix.mul_apply, show a 1 0 = 0 from ha.1, show b 1 0 = 0 from hb.1],
         by simp [CStarMatrix.mul_apply, show a 1 0 = 0 from ha.1, show b 1 0 = 0 from hb.1,
              show a 0 1 = a 0 0 - a 1 1 from ha.2, show b 0 1 = b 0 0 - b 1 1 from hb.2]; ring⟩
      zero_mem' := ⟨rfl, by simp⟩
      add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]; ring⟩
      algebraMap_mem' c := ⟨by simp [Algebra.algebraMap_eq_smul_one],
        by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  let J := entry11ZeroIdeal A (fun a ↦ a.property.1)
  have hnorm_idem : ‖NormedRing.finTwoIdemMat‖ = √2 := NormedRing.norm_finTwoIdemMat
  let idemJ : ↥J := ⟨⟨NormedRing.finTwoIdemMat, ⟨by simp, by simp⟩⟩, by
    change NormedRing.finTwoIdemMat 1 1 = 0; simp⟩
  have hidem_unit (a : ↥J) : idemJ * a = a ∧ a * idemJ = a := by
    refine ⟨Subtype.ext <| Subtype.ext ?_, Subtype.ext <| Subtype.ext ?_⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [idemJ, CStarMatrix.mul_apply, Fin.sum_univ_two,
            show a.val.val 1 0 = 0 from a.val.property.1,
            show a.val.val 0 1 = a.val.val 0 0 - a.val.val 1 1 from a.val.property.2,
            show a.val.val 1 1 = 0 from a.property]
  refine ⟨A, J, isClosed_entry_zero 1 1, entry11ZeroIdeal_twoSided A (fun a ↦ a.property.1),
    NormedRing.HasBoundedApproximateUnit.of_net (fun _ : Unit ↦ idemJ) (r := 2) zero_lt_two
      (fun _ ↦ by rw [show ‖idemJ‖ = √2 from hnorm_idem]
                  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
      (fun a ↦ by simpa only [(hidem_unit a).1] using tendsto_const_nhds)
      (fun a ↦ by simpa only [(hidem_unit a).2] using tendsto_const_nhds), fun hMI ↦ ?_⟩
  have hcau := ((Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit
    A J).mp hMI).2.2
  have hε : 0 < √2 - 1 := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  obtain ⟨u, hu_norm, hu_dist⟩ :=
    (NormedRing.hasContractiveApproximateUnit_iff_forall_finset.mp hcau) {idemJ} hε
  have hgap := (hu_dist idemJ (Finset.mem_singleton_self idemJ)).1
  rw [(hidem_unit u).2, dist_eq_norm, norm_sub_rev] at hgap
  have hsub := norm_sub_norm_le idemJ u
  have hnorm_u : ‖u‖ ≤ 1 := hu_norm
  have hnorm_i : ‖idemJ‖ = √2 := hnorm_idem
  linarith

/-- A closed two-sided ideal of a unital operator algebra can admit a contractive left
approximate unit without admitting a right approximate unit or being an $M$-ideal. -/
theorem Subalgebra.exists_twoSidedIdeal_hasContractiveLeftApproxUnit_not_isMIdeal :
    ∃ (A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (J : NonUnitalSubalgebra ℂ ↥A),
      IsClosed (J : Set ↥A) ∧
        (∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J) ∧
        NormedRing.HasContractiveLeftApproximateUnit ↥J ∧
        ¬ J.toSubmodule.IsMIdeal := by
  let A : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := { M | M 1 0 = 0 }
      one_mem' := by simp
      mul_mem' {a b} ha hb := by
        change (a * b) 1 0 = 0
        simp [CStarMatrix.mul_apply, Fin.sum_univ_two, show a 1 0 = 0 from ha,
          show b 1 0 = 0 from hb]
      zero_mem' := rfl
      add_mem' {a b} ha hb := by
        change a 1 0 + b 1 0 = 0
        rw [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb, add_zero]
      algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one] }
  let J := entry11ZeroIdeal A (fun a ↦ a.property)
  let e₀₀ : ↥J := ⟨⟨CStarMatrix.ofMatrix (Matrix.single 0 0 1),
    by change CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : ℂ)) 1 0 = 0; simp⟩,
    by change CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : ℂ)) 1 1 = 0; simp⟩
  let e₀₁ : ↥J := ⟨⟨CStarMatrix.ofMatrix (Matrix.single 0 1 1),
    by change CStarMatrix.ofMatrix (Matrix.single 0 1 (1 : ℂ)) 1 0 = 0; simp⟩,
    by change CStarMatrix.ofMatrix (Matrix.single 0 1 (1 : ℂ)) 1 1 = 0; simp⟩
  refine ⟨A, J, isClosed_entry_zero 1 1, entry11ZeroIdeal_twoSided A (fun a ↦ a.property), ?_,
    fun hMI ↦ ?_⟩
  · exact NormedRing.HasContractiveLeftApproximateUnit.of_net (fun _ : Unit ↦ e₀₀)
      (fun _ ↦ by simpa [e₀₀] using norm_diag_unit_zero.le) fun a ↦ by
        have hmul : e₀₀ * a = a := Subtype.ext <| Subtype.ext <| by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [e₀₀, CStarMatrix.mul_apply, Fin.sum_univ_two,
              show a.val.val 1 0 = 0 from a.val.property,
              show a.val.val 1 1 = 0 from a.property]
        simpa only [hmul] using tendsto_const_nhds
  · have hcau := ((Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit
      A J).mp hMI).2.2
    obtain ⟨u, _, hu_dist⟩ :=
      (NormedRing.hasContractiveApproximateUnit_iff_forall_finset.mp hcau) {e₀₁} zero_lt_one
    have h0 : e₀₁ * u = 0 := Subtype.ext <| Subtype.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e₀₁, CStarMatrix.mul_apply, Fin.sum_univ_two,
          show u.val.val 1 0 = 0 from u.val.property,
          show u.val.val 1 1 = 0 from u.property]
    have hdist := (hu_dist e₀₁ (Finset.mem_singleton_self e₀₁)).2
    rw [h0, dist_zero_left] at hdist
    have h01 : e₀₁.val.val 0 1 = 1 := by simp [e₀₁]
    have hge : (1 : ℝ) ≤ ‖e₀₁‖ := by
      have h := CStarMatrix.norm_entry_le_norm (M := e₀₁.val.val) (i := 0) (j := 1)
      rwa [h01, norm_one] at h
    linarith

end MatrixWitnesses
