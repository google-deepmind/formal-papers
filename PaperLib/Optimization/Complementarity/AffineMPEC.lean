module

public import PaperLib.Optimization.Complementarity.MPEC

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# CQ-Free Scholtes Relaxation Convergence for Affine MPECs

Constraint-qualification-free convergence of the Scholtes global relaxation for affine
mathematical programs with equilibrium constraints (MPECs) via finitely generated closed cones:

1. **Affine Scholtes KKT convergence (`Optimization.MPEC.isCStationary_of_scholtes_affine`)**:
   any convergent sequence of exact KKT points of `P.scholtesRelaxation (τ k)` (`τ k → 0+`)
   for an affine MPEC on a finite-dimensional real normed space converges to a feasible
   Clarke-stationary point without requiring `HasMPECMFCQ`.
2. **Concrete witness failing `HasMPECMFCQ`**: `exists_scholtes_affine_not_hasMPECMFCQ_fin2`
   exhibiting an affine MPEC on `EuclideanSpace ℝ (Fin 2)` that fails `HasMPECMFCQ` at the origin
   yet admits an exact Scholtes KKT sequence converging to Clarke stationarity.

## References

* Yaru Qian, Qingna Li, Alain Zemkoho, *Global relaxation-based LP-Newton method for multiple
  hyperparameter selection in support vector classification with feature selection*,
  arXiv:2312.10848 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Optimization

namespace MPEC

section AffineConvergence

private lemma mpec_affine_sum_split_set {α M : Type*} [Fintype α] [AddCommMonoid M] (S : Set α)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ Sᶜ)] (f : α → M) :
    ∑ x : α, f x = (∑ x : S, f x.val) + ∑ x : ↥(Sᶜ), f x.val := by
  rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S)
    (Sum.elim (fun x : S ↦ f x.val) (fun x : ↥(Sᶜ) ↦ f x.val)) f
    (fun z ↦ by rcases z with x | x <;> rfl), Fintype.sum_sum_type]
  congr 1

private lemma mpec_affine_sum_partition {ιComp M : Type*} [Fintype ιComp] [AddCommMonoid M]
    (S₁ S₂ S₃ : Set ιComp) [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    [DecidablePred (· ∈ S₃)] (hcov : ∀ i, i ∈ S₁ ∨ i ∈ S₂ ∨ i ∈ S₃)
    (h12 : ∀ i, i ∈ S₁ → i ∉ S₂) (h13 : ∀ i, i ∈ S₁ → i ∉ S₃)
    (h23 : ∀ i, i ∈ S₂ → i ∉ S₃) (f : ιComp → M) :
    ∑ i : ιComp, f i = (∑ i : S₁, f i.val) + (∑ i : S₂, f i.val) + ∑ i : S₃, f i.val := by
  have hs : ∀ (S : Set ιComp) [DecidablePred (· ∈ S)],
      ∑ x : S, f x.val = ∑ i : ιComp, if i ∈ S then f i else 0 := fun S _ ↦ by
    rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S)
      (Sum.elim (fun x : S ↦ f x.val) (fun _ : ↥(Sᶜ) ↦ (0 : M)))
      (fun i ↦ if i ∈ S then f i else 0) (fun z ↦ by
        rcases z with x | x
        · simp [x.property]
        · have hx : x.val ∉ S := x.property; simp [hx])]
    simp [Fintype.sum_sum_type]
  rw [hs S₁, hs S₂, hs S₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hcov i with hi | hi | hi
  · have hn2 : i ∉ S₂ := h12 i hi
    have hn3 : i ∉ S₃ := h13 i hi
    simp [hi, hn2, hn3]
  · have hn1 : i ∉ S₁ := fun h ↦ h12 i h hi
    have hn3 : i ∉ S₃ := h23 i hi
    simp [hi, hn1, hn3]
  · have hn1 : i ∉ S₁ := fun h ↦ h13 i h hi
    have hn2 : i ∉ S₂ := fun h ↦ h23 i h hi
    simp [hi, hn1, hn2]

private lemma mpec_affine_sum_comp_partition {E ιIneq ιComp M : Type*} [Fintype ιComp]
    [AddCommMonoid M] (P : MPEC E ιIneq ιComp) {vStar : E} (hvStar : P.IsFeasible vStar)
    [DecidablePred (· ∈ P.iGSet vStar)] [DecidablePred (· ∈ P.iHSet vStar)]
    [DecidablePred (· ∈ P.iGHSet vStar)] (f : ιComp → M) :
    ∑ i : ιComp, f i = (∑ i : P.iGSet vStar, f i.val) + (∑ i : P.iHSet vStar, f i.val) +
      ∑ i : P.iGHSet vStar, f i.val :=
  mpec_affine_sum_partition (P.iGSet vStar) (P.iHSet vStar) (P.iGHSet vStar)
    hvStar.mem_iGSet_or_iHSet_or_iGHSet (fun _ h1 h2 ↦ h1.2.ne' h2.2)
    (fun _ h1 h2 ↦ h1.2.ne' h2.2) (fun _ h1 h2 ↦ h1.1.ne' h2.1) f

private lemma mpec_affine_feasible_of_tendsto {E ιIneq ιComp : Type*}
    {P : MPEC E ιIneq ιComp} [TopologicalSpace E] {v : ℕ → E} {τ : ℕ → ℝ} {vStar : E}
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hv_lim : Tendsto v atTop (𝓝 vStar))
    (hg_cont : ∀ j, ContinuousAt (P.ineqCon j) vStar)
    (hG_cont : ∀ i, ContinuousAt (P.compG i) vStar)
    (hH_cont : ∀ i, ContinuousAt (P.compH i) vStar)
    (hg_nn : ∀ k j, 0 ≤ P.ineqCon j (v k))
    (hG_nn : ∀ k i, 0 ≤ P.compG i (v k)) (hH_nn : ∀ k i, 0 ≤ P.compH i (v k))
    (hprod_le : ∀ k i, P.compG i (v k) * P.compH i (v k) ≤ τ k) :
    P.IsFeasible vStar := by
  have hgStar : ∀ j, 0 ≤ P.ineqCon j vStar := fun j ↦
    ge_of_tendsto' ((hg_cont j).tendsto.comp hv_lim) fun k ↦ hg_nn k j
  have hGStar : ∀ i, 0 ≤ P.compG i vStar := fun i ↦
    ge_of_tendsto' ((hG_cont i).tendsto.comp hv_lim) fun k ↦ hG_nn k i
  have hHStar : ∀ i, 0 ≤ P.compH i vStar := fun i ↦
    ge_of_tendsto' ((hH_cont i).tendsto.comp hv_lim) fun k ↦ hH_nn k i
  refine ⟨hgStar, hGStar, hHStar, fun i ↦ ?_⟩
  have hprod_lim : Tendsto (fun k ↦ P.compG i (v k) * P.compH i (v k)) atTop
      (𝓝 (P.compG i vStar * P.compH i vStar)) :=
    ((hG_cont i).tendsto.comp hv_lim).mul ((hH_cont i).tendsto.comp hv_lim)
  exact le_antisymm
    (le_of_tendsto_of_tendsto' hprod_lim hτ_lim (fun k ↦ hprod_le k i))
    (mul_nonneg (hGStar i) (hHStar i))

private lemma mpec_affine_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : StrongDual ℝ E} (hf : ∀ x y, f x - f y = f' (x - y)) :
    Continuous f ∧ (∀ x, DifferentiableAt ℝ f x) ∧ (∀ x, fderiv ℝ f x = f') := by
  have hfeq : ∀ x, f x = f' x + f 0 := fun x ↦ by have := hf x 0; rw [sub_zero] at this; linarith
  have hderiv : ∀ x, HasFDerivAt f f' x := fun x ↦ by
    have h1 : HasFDerivAt (fun y ↦ f' y + f 0) f' x := (f'.hasFDerivAt (x := x)).add_const (f 0)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hfeq)
  exact ⟨(f'.continuous.add continuous_const).congr fun x ↦ (hfeq x).symm,
    fun x ↦ (hderiv x).differentiableAt, fun x ↦ (hderiv x).fderiv⟩

private lemma mpec_affine_comp_pair_le {aG aH g h hStar lGH τ : ℝ}
    (haG_cs : aG * g = 0) (hbH0 : aH = 0) (hlGH_nn : 0 ≤ lGH) (hg_nn : 0 ≤ g)
    (hcsGH : lGH * (τ - g * h) = 0) (hHle : hStar ≤ (3 / 2 : ℝ) * h) :
    (aG - lGH * h) * (g - 0) + (aH - lGH * g) * (h - hStar) ≤ -(1 / 2 : ℝ) * (lGH * τ) := by
  have hprodGH : lGH * (g * h) = lGH * τ := by linarith
  have hid : (aG - lGH * h) * (g - 0) + (aH - lGH * g) * (h - hStar) =
      -(2 * (lGH * τ)) + lGH * g * hStar := by
    calc (aG - lGH * h) * (g - 0) + (aH - lGH * g) * (h - hStar)
        = aG * g - aH * hStar + h * aH - 2 * (lGH * (g * h)) + lGH * g * hStar := by ring
      _ = -(2 * (lGH * τ)) + lGH * g * hStar := by
          rw [haG_cs, hbH0, zero_mul, mul_zero, sub_zero, add_zero, zero_sub, hprodGH]
  rw [hid]
  by_cases hz : lGH = 0
  · simp [hz]
  · have hGH_eq : g * h = τ := by have := (mul_eq_zero.1 hcsGH).resolve_left hz; linarith
    have hm : lGH * g * hStar ≤ lGH * g * ((3 / 2 : ℝ) * h) :=
      mul_le_mul_of_nonneg_left hHle (mul_nonneg hlGH_nn hg_nn)
    have hmul3 : lGH * g * ((3 / 2 : ℝ) * h) = (3 / 2 : ℝ) * (lGH * τ) := by
      rw [← hGH_eq]; ring
    linarith

private lemma mpec_affine_inactive_comp_tendsto {lH lGH g h τ : ℕ → ℝ} {hStar : ℝ}
    (hhStar_pos : 0 < hStar) (hlGH_nn : ∀ k, 0 ≤ lGH k) (hg_nn : ∀ k, 0 ≤ g k)
    (hh_lim : ∀ᶠ k in atTop, (2 / 3 : ℝ) * hStar < h k) (hcsH : ∀ k, lH k * h k = 0)
    (hcsGH : ∀ k, lGH k * (τ k - g k * h k) = 0)
    (hτ_lim : Tendsto (fun k ↦ lGH k * τ k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ lH k - lGH k * g k) atTop (𝓝 0) := by
  have hbd : ∀ᶠ k in atTop, |lH k - lGH k * g k| ≤ (lGH k * τ k) / ((2 / 3 : ℝ) * hStar) := by
    filter_upwards [hh_lim] with k hk
    have hlH0 : lH k = 0 := (mul_eq_zero.1 (hcsH k)).resolve_right (by linarith)
    rw [hlH0, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (hlGH_nn k) (hg_nn k))]
    by_cases hz : lGH k = 0
    · simp [hz]
    · have hGH_eq : g k * h k = τ k := by
        have := (mul_eq_zero.1 (hcsGH k)).resolve_left hz; linarith
      refine (le_div_iff₀ (by positivity)).2 ?_
      calc lGH k * g k * ((2 / 3 : ℝ) * hStar) ≤ lGH k * g k * h k :=
            mul_le_mul_of_nonneg_left hk.le (mul_nonneg (hlGH_nn k) (hg_nn k))
        _ = lGH k * τ k := by rw [← hGH_eq]; ring
  exact (tendsto_zero_iff_abs_tendsto_zero _).2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbd
      (by simpa using hτ_lim.div_const ((2 / 3 : ℝ) * hStar)))

/-- Any convergent sequence of Scholtes KKT iterates (`τ k → 0+`) for an **affine** MPEC
converges to a feasible Clarke-stationary point without requiring any constraint qualification. -/
theorem isCStationary_of_scholtes_affine {E ιIneq ιComp : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιIneq] [Fintype ιComp] (P : MPEC E ιIneq ιComp)
    {obj' : StrongDual ℝ E} {ineq' : ιIneq → StrongDual ℝ E} {G' H' : ιComp → StrongDual ℝ E}
    (hobj : ∀ x y, P.obj x - P.obj y = obj' (x - y))
    (hineq : ∀ j x y, P.ineqCon j x - P.ineqCon j y = ineq' j (x - y))
    (hG : ∀ i x y, P.compG i x - P.compG i y = G' i (x - y))
    (hH : ∀ i x y, P.compH i x - P.compH i y = H' i (x - y))
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → E} {vStar : E} (hv_lim : Tendsto v atTop (𝓝 vStar))
    {lam : ℕ → ιIneq ⊕ ιComp ⊕ ιComp ⊕ ιComp → ℝ}
    (hkkt : ∀ k, (P.scholtesRelaxation (τ k)).IsKKTPoint (v k) Empty.elim (lam k)) :
    P.IsFeasible vStar ∧
      ∃ (lamStar : ιIneq → ℝ) (γStar νStar : ιComp → ℝ),
        P.IsCStationary vStar lamStar γStar νStar := by
  classical
  have : FiniteDimensional ℝ (StrongDual ℝ E) :=
    Module.Finite.equiv (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ))
  obtain ⟨hc_obj, _, hd_obj⟩ := mpec_affine_props hobj
  have hc_g : ∀ j, Continuous (P.ineqCon j) := fun j ↦ (mpec_affine_props (hineq j)).1
  have hd_g : ∀ j x, fderiv ℝ (P.ineqCon j) x = ineq' j := fun j ↦ (mpec_affine_props (hineq j)).2.2
  have hc_G : ∀ i, Continuous (P.compG i) := fun i ↦ (mpec_affine_props (hG i)).1
  have hda_G : ∀ i x, DifferentiableAt ℝ (P.compG i) x := fun i ↦ (mpec_affine_props (hG i)).2.1
  have hd_G : ∀ i x, fderiv ℝ (P.compG i) x = G' i := fun i ↦ (mpec_affine_props (hG i)).2.2
  have hc_H : ∀ i, Continuous (P.compH i) := fun i ↦ (mpec_affine_props (hH i)).1
  have hda_H : ∀ i x, DifferentiableAt ℝ (P.compH i) x := fun i ↦ (mpec_affine_props (hH i)).2.1
  have hd_H : ∀ i x, fderiv ℝ (P.compH i) x = H' i := fun i ↦ (mpec_affine_props (hH i)).2.2
  have hvStar : P.IsFeasible vStar := mpec_affine_feasible_of_tendsto hτ_lim hv_lim
    (fun j ↦ (hc_g j).continuousAt) (fun i ↦ (hc_G i).continuousAt)
    (fun i ↦ (hc_H i).continuousAt) (fun k j ↦ (hkkt k).1.2 (.inl j))
    (fun k i ↦ (hkkt k).1.2 (.inr (.inl i))) (fun k i ↦ (hkkt k).1.2 (.inr (.inr (.inl i))))
    (fun k i ↦ sub_nonneg.1 ((hkkt k).1.2 (.inr (.inr (.inr i)))))
  let lG : ℕ → ιIneq → ℝ := fun k j ↦ lam k (.inl j)
  let lGc : ℕ → ιComp → ℝ := fun k i ↦ lam k (.inr (.inl i))
  let lHc : ℕ → ιComp → ℝ := fun k i ↦ lam k (.inr (.inr (.inl i)))
  let lGH : ℕ → ιComp → ℝ := fun k i ↦ lam k (.inr (.inr (.inr i)))
  let γ : ℕ → ιComp → ℝ := fun k i ↦ lGc k i - lGH k i * P.compH i (v k)
  let ν : ℕ → ιComp → ℝ := fun k i ↦ lHc k i - lGH k i * P.compG i (v k)
  have hstat : ∀ k, obj' = (∑ j, lG k j • ineq' j) + (∑ i, γ k i • G' i) + ∑ i, ν k i • H' i :=
    fun k ↦ by
    have hst := (hkkt k).stationarity
    have hinl : ∀ j, (P.scholtesRelaxation (τ k)).ineqCon (.inl j) = P.ineqCon j := fun _ ↦ rfl
    have hinrl : ∀ i, (P.scholtesRelaxation (τ k)).ineqCon (.inr (.inl i)) = P.compG i :=
      fun _ ↦ rfl
    have hinrrl : ∀ i, (P.scholtesRelaxation (τ k)).ineqCon (.inr (.inr (.inl i))) =
        P.compH i := fun _ ↦ rfl
    simp only [scholtesRelaxation_obj, scholtesRelaxation_eqCon, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, Fintype.sum_sum_type] at hst
    simp_rw [hinl, hinrl, hinrrl, fderiv_scholtesRelaxation_prod P _ _ (hda_G _ _) (hda_H _ _),
      hd_obj, hd_g, hd_G, hd_H, smul_neg, Finset.sum_neg_distrib, smul_add, smul_smul,
      Finset.sum_add_distrib] at hst
    have heq : obj' = (∑ j, lG k j • ineq' j) + (∑ i, γ k i • G' i) + ∑ i, ν k i • H' i := by
      have hst' : obj' = ∑ x, lam k (Sum.inl x) • ineq' x +
          (∑ x, lam k (Sum.inr (Sum.inl x)) • G' x +
            (∑ x, lam k (Sum.inr (Sum.inr (Sum.inl x))) • H' x +
              -(∑ x, (lam k (Sum.inr (Sum.inr (Sum.inr x))) * P.compH x (v k)) • G' x +
                  ∑ x, (lam k (Sum.inr (Sum.inr (Sum.inr x))) * P.compG x (v k)) • H' x))) :=
        sub_eq_zero.1 hst
      dsimp only [γ, ν]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [hst']
      exact by dsimp only [lG, lGc, lHc, lGH]; abel
    exact heq
  have hlg_ev : ∀ j ∉ P.igSet vStar, ∀ᶠ k in atTop, lG k j = 0 := fun j hj ↦
    (((hc_g j).continuousAt.tendsto.comp hv_lim).eventually
      (Ioi_mem_nhds (hvStar.ineqCon_pos_of_not_mem_igSet hj))).mono fun k hk ↦
      (mul_eq_zero.1 ((hkkt k).compl_slackness (.inl j))).resolve_right hk.ne'
  have hlH_ev : ∀ i : P.iGSet vStar, ∀ᶠ k in atTop,
      (2 / 3 : ℝ) * P.compH i.val vStar < P.compH i.val (v k) := fun i ↦
    ((hc_H i.val).continuousAt.tendsto.comp hv_lim).eventually (Ioi_mem_nhds
        (by linarith [i.property.2]))
  have hlG_ev : ∀ i : P.iHSet vStar, ∀ᶠ k in atTop,
      (2 / 3 : ℝ) * P.compG i.val vStar < P.compG i.val (v k) := fun i ↦
    ((hc_G i.val).continuousAt.tendsto.comp hv_lim).eventually (Ioi_mem_nhds
        (by linarith [i.property.1]))
  have hlamGH_tau : ∀ i : ιComp, Tendsto (fun k ↦ lGH k i * τ k) atTop (𝓝 0) := by
    have hsum_le : ∀ᶠ k in atTop,
        (1 / 2 : ℝ) * ∑ i : ιComp, lGH k i * τ k ≤ -obj' (v k - vStar) := by
      filter_upwards [Filter.eventually_all.2 hlH_ev, Filter.eventually_all.2 hlG_ev] with k hHk hGk
      have heval : obj' (v k - vStar) = (∑ j, lG k j * (P.ineqCon j (v k) - P.ineqCon j vStar)) +
          ∑ i, (γ k i * (P.compG i (v k) - P.compG i vStar) +
            ν k i * (P.compH i (v k) - P.compH i vStar)) := by
        have h1 := congr_arg (fun L : StrongDual ℝ E ↦ L (v k - vStar)) (hstat k)
        simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, ← hineq, ← hG, ← hH] at h1
        rw [h1, Finset.sum_add_distrib, add_assoc]
      have hs1 : ∑ j, lG k j * (P.ineqCon j (v k) - P.ineqCon j vStar) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ by
          have hcs : lG k j * P.ineqCon j (v k) = 0 := (hkkt k).compl_slackness (.inl j)
          linarith [mul_nonneg ((hkkt k).2.1 (.inl j)) (hvStar.1 j)]
      have hs2 : ∑ i, (γ k i * (P.compG i (v k) - P.compG i vStar) +
          ν k i * (P.compH i (v k) - P.compH i vStar)) ≤ -(1 / 2 : ℝ) * ∑ i, lGH k i * τ k := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcsG : lGc k i * P.compG i (v k) = 0 := (hkkt k).compl_slackness (.inr (.inl i))
        have hcsH : lHc k i * P.compH i (v k) = 0 := (hkkt k).compl_slackness (.inr (.inr (.inl i)))
        have hcsGH : lGH k i * (τ k - P.compG i (v k) * P.compH i (v k)) = 0 :=
          (hkkt k).compl_slackness (.inr (.inr (.inr i)))
        have hlGH_nn : 0 ≤ lGH k i := (hkkt k).2.1 (.inr (.inr (.inr i)))
        have hg_nn : 0 ≤ P.compG i (v k) := (hkkt k).1.2 (.inr (.inl i))
        have hh_nn : 0 ≤ P.compH i (v k) := (hkkt k).1.2 (.inr (.inr (.inl i)))
        rcases hvStar.mem_iGSet_or_iHSet_or_iGHSet i with hi | hi | hi
        · have hlH0 : lHc k i = 0 :=
            (mul_eq_zero.1 hcsH).resolve_right (by linarith [hi.2, hHk ⟨i, hi⟩])
          simpa [γ, ν, hi.1] using mpec_affine_comp_pair_le hcsG hlH0 hlGH_nn hg_nn hcsGH
            (by linarith [hHk ⟨i, hi⟩])
        · have hlG0 : lGc k i = 0 :=
            (mul_eq_zero.1 hcsG).resolve_right (by linarith [hi.1, hGk ⟨i, hi⟩])
          have hG_le : P.compG i vStar ≤ (3 / 2 : ℝ) * P.compG i (v k) := by
            linarith [hGk ⟨i, hi⟩]
          have hcsGH' : lGH k i * (τ k - P.compH i (v k) * P.compG i (v k)) = 0 := by
            simpa [mul_comm] using hcsGH
          have hle := mpec_affine_comp_pair_le hcsH hlG0 hlGH_nn hh_nn hcsGH' hG_le
          simpa [γ, ν, hi.2, add_comm] using hle
        · have hid : γ k i * (P.compG i (v k) - P.compG i vStar) +
              ν k i * (P.compH i (v k) - P.compH i vStar) =
              -2 * (lGH k i * (P.compG i (v k) * P.compH i (v k))) +
                (lGc k i * P.compG i (v k) + lHc k i * P.compH i (v k)) := by
            dsimp only [γ, ν]; rw [hi.1, hi.2]; ring
          have hprod : lGH k i * (P.compG i (v k) * P.compH i (v k)) = lGH k i * τ k := by linarith
          linarith [mul_nonneg hlGH_nn (hτ_pos k).le]
      linarith
    have hobj_lim : Tendsto (fun k ↦ -obj' (v k - vStar)) atTop (𝓝 0) := by
      have ht : Tendsto (fun k ↦ -(P.obj (v k) - P.obj vStar)) atTop
          (𝓝 (-(P.obj vStar - P.obj vStar))) :=
        ((hc_obj.continuousAt.tendsto.comp hv_lim).sub tendsto_const_nhds).neg
      simpa [hobj] using ht
    have hsum_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * ∑ i : ιComp, lGH k i * τ k) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦
          mul_nonneg ((hkkt k).2.1 (.inr (.inr (.inr i)))) (hτ_pos k).le))
        hsum_le hobj_lim
    intro i
    exact squeeze_zero (fun k ↦ mul_nonneg ((hkkt k).2.1 (.inr (.inr (.inr i)))) (hτ_pos k).le)
      (fun k ↦ by
        have h1 := Finset.single_le_sum (f := fun x ↦ lGH k x * τ k)
          (fun x _ ↦ mul_nonneg ((hkkt k).2.1 (.inr (.inr (.inr x)))) (hτ_pos k).le)
          (Finset.mem_univ i)
        linarith) (by simpa using hsum_lim.const_mul 2)
  have hν_G_lim : ∀ i : P.iGSet vStar, Tendsto (fun k ↦ ν k i.val) atTop (𝓝 0) := fun i ↦
    mpec_affine_inactive_comp_tendsto i.property.2 (fun k ↦ (hkkt k).2.1 (.inr (.inr (.inr i.val))))
      (fun k ↦ (hkkt k).1.2 (.inr (.inl i.val))) (hlH_ev i)
      (fun k ↦ (hkkt k).compl_slackness (.inr (.inr (.inl i.val))))
      (fun k ↦ (hkkt k).compl_slackness (.inr (.inr (.inr i.val)))) (hlamGH_tau i.val)
  have hγ_H_lim : ∀ i : P.iHSet vStar, Tendsto (fun k ↦ γ k i.val) atTop (𝓝 0) := fun i ↦
    mpec_affine_inactive_comp_tendsto i.property.1 (fun k ↦ (hkkt k).2.1 (.inr (.inr (.inr i.val))))
      (fun k ↦ (hkkt k).1.2 (.inr (.inr (.inl i.val)))) (hlG_ev i)
      (fun k ↦ (hkkt k).compl_slackness (.inr (.inl i.val)))
      (fun k ↦ by simpa [mul_comm] using (hkkt k).compl_slackness (.inr (.inr (.inr i.val))))
      (hlamGH_tau i.val)
  have hsgn : ∀ k (i : ιComp), (0 ≤ γ k i ∧ 0 ≤ ν k i) ∨ (γ k i ≤ 0 ∧ ν k i ≤ 0) := fun k i ↦ by
    have hγ_def : γ k i = lGc k i - lGH k i * P.compH i (v k) := rfl
    have hν_def : ν k i = lHc k i - lGH k i * P.compG i (v k) := rfl
    have hlGH_nn : 0 ≤ lGH k i := (hkkt k).2.1 (.inr (.inr (.inr i)))
    have hg_nn : 0 ≤ P.compG i (v k) := (hkkt k).1.2 (.inr (.inl i))
    have hh_nn : 0 ≤ P.compH i (v k) := (hkkt k).1.2 (.inr (.inr (.inl i)))
    by_cases h1 : 0 < γ k i
    · have hpos : 0 < lGc k i := by linarith [mul_nonneg hlGH_nn hh_nn]
      have hG0 : P.compG i (v k) = 0 :=
        (mul_eq_zero.1 ((hkkt k).compl_slackness (.inr (.inl i)))).resolve_left hpos.ne'
      have hν_nn : 0 ≤ ν k i := by
        rw [hν_def, hG0, mul_zero, sub_zero]; exact (hkkt k).2.1 (.inr (.inr (.inl i)))
      exact Or.inl ⟨h1.le, hν_nn⟩
    · by_cases h2 : ν k i ≤ 0
      · exact Or.inr ⟨not_lt.1 h1, h2⟩
      · have hpos : 0 < lHc k i := by linarith [not_le.1 h2, mul_nonneg hlGH_nn hg_nn]
        have hH0 : P.compH i (v k) = 0 :=
          (mul_eq_zero.1 ((hkkt k).compl_slackness (.inr (.inr (.inl i))))).resolve_left hpos.ne'
        have hγ_nn : 0 ≤ γ k i := by
          rw [hγ_def, hH0, mul_zero, sub_zero]; exact (hkkt k).2.1 (.inr (.inl i))
        exact Or.inl ⟨hγ_nn, (not_le.1 h2).le⟩
  let ιGen :=
    P.igSet vStar ⊕ (P.iGSet vStar × Bool) ⊕ (P.iHSet vStar × Bool) ⊕ (P.iGHSet vStar × Bool)
  let gen : (P.iGHSet vStar → Bool) → ιGen → StrongDual ℝ E := fun s ↦ Sum.elim
    (fun j ↦ ineq' j.val)
    (Sum.elim (fun p ↦ (if p.2 then (1 : ℝ) else -1) • G' p.1.val)
      (Sum.elim (fun p ↦ (if p.2 then (1 : ℝ) else -1) • H' p.1.val)
        (fun p ↦ (if s p.1 then (1 : ℝ) else -1) • (if p.2 then G' p.1.val else H' p.1.val))))
  let σ : ℕ → P.iGHSet vStar → Bool := fun k i ↦ decide (0 ≤ γ k i.val ∧ 0 ≤ ν k i.val)
  let lhs : ℕ → StrongDual ℝ E := fun k ↦
    obj' - (∑ i : P.iGSet vStar, ν k i.val • H' i.val) - ∑ i : P.iHSet vStar, γ k i.val • G' i.val
  have hlhs_lim : Tendsto lhs atTop (𝓝 obj') := by
    have h1 : Tendsto (fun k ↦ ∑ i : P.iGSet vStar, ν k i.val • H' i.val) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ (hν_G_lim i).smul_const (H' i.val)
    have h2 : Tendsto (fun k ↦ ∑ i : P.iHSet vStar, γ k i.val • G' i.val) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ (hγ_H_lim i).smul_const (G' i.val)
    simpa [lhs] using (tendsto_const_nhds.sub h1).sub h2
  have hlhs_mem : ∀ᶠ k in atTop,
      lhs k ∈ (ProperCone.fgSpan (gen (σ k)) : Set (StrongDual ℝ E)) := by
    filter_upwards [(Filter.eventually_all (p := fun j : ↥((P.igSet vStar)ᶜ) ↦ fun k ↦
        lG k j.val = 0)).2 fun j ↦ hlg_ev j.val j.property] with k hlg0
    rw [SetLike.mem_coe, ProperCone.mem_fgSpan_iff]
    let c : ιGen → ℝ := Sum.elim (fun j ↦ lG k j.val)
      (Sum.elim (fun p ↦ if p.2 then max (γ k p.1.val) 0 else max (-γ k p.1.val) 0)
        (Sum.elim (fun p ↦ if p.2 then max (ν k p.1.val) 0 else max (-ν k p.1.val) 0)
          (fun p ↦ if p.2 then |γ k p.1.val| else |ν k p.1.val|)))
    refine ⟨c, fun g ↦ ?_, ?_⟩
    · rcases g with j | (⟨i, b⟩ | ⟨i, b⟩ | ⟨i, b⟩)
      · exact (hkkt k).2.1 (.inl j.val)
      · cases b <;> exact le_max_right _ _
      · cases b <;> exact le_max_right _ _
      · cases b <;> exact abs_nonneg _
    · have hsplit_max : ∀ x : ℝ, ∀ f : StrongDual ℝ E,
          max x 0 • ((1 : ℝ) • f) + max (-x) 0 • ((-1 : ℝ) • f) = x • f := fun x f ↦ by
        rcases le_total x 0 with hx | hx
        · simp only [max_eq_right hx, max_eq_left (neg_nonneg.2 hx)]; module
        · simp only [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]; module
      have hg_eq : ∑ j : ιIneq, lG k j • ineq' j =
          ∑ j : P.igSet vStar, lG k j.val • ineq' j.val := by
        rw [mpec_affine_sum_split_set (P.igSet vStar)]
        have hz : ∑ j : ↥((P.igSet vStar)ᶜ), lG k j.val • ineq' j.val = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hlg0 j, zero_smul]
        rw [hz, add_zero]
      have hGH_eq : ∀ i : P.iGHSet vStar,
          |γ k i.val| • ((if σ k i then (1 : ℝ) else -1) • G' i.val) +
            |ν k i.val| • ((if σ k i then (1 : ℝ) else -1) • H' i.val) =
            γ k i.val • G' i.val + ν k i.val • H' i.val := fun i ↦ by
        by_cases hpos : 0 ≤ γ k i.val ∧ 0 ≤ ν k i.val
        · simp [σ, hpos, abs_of_nonneg hpos.1, abs_of_nonneg hpos.2]
        · have hneg := (hsgn k i.val).resolve_left hpos
          simp [σ, hpos, abs_of_nonpos hneg.1, abs_of_nonpos hneg.2]
      dsimp only [ιGen, c, gen]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      simp_rw [hsplit_max, hGH_eq, Finset.sum_add_distrib]
      have hst := hstat k
      rw [hg_eq, mpec_affine_sum_comp_partition P hvStar (fun i ↦ γ k i • G' i),
        mpec_affine_sum_comp_partition P hvStar (fun i ↦ ν k i • H' i)] at hst
      dsimp only [lhs]; rw [hst]; abel
  obtain ⟨sStar, hs_inf⟩ := Finite.exists_infinite_fiber σ
  have hs_freq : ∃ᶠ k in atTop, lhs k ∈ (ProperCone.fgSpan (gen sStar) : Set (StrongDual ℝ E)) :=
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.mp hs_inf)).and_eventually
      hlhs_mem |>.mono fun k ⟨hk1, hk2⟩ ↦ (show σ k = sStar from hk1) ▸ hk2
  have hobj_mem : obj' ∈ ProperCone.fgSpan (gen sStar) :=
    (ProperCone.fgSpan (gen sStar)).isClosed.mem_of_frequently_of_tendsto hs_freq hlhs_lim
  obtain ⟨c, hc_nn, hc_sum⟩ := ProperCone.mem_fgSpan_iff.1 hobj_mem
  let lamStar : ιIneq → ℝ := fun j ↦ if hj : j ∈ P.igSet vStar then c (.inl ⟨j, hj⟩) else 0
  let γStar : ιComp → ℝ := fun i ↦ if hi : i ∈ P.iGSet vStar then
      c (.inr (.inl (⟨i, hi⟩, true))) - c (.inr (.inl (⟨i, hi⟩, false)))
    else if hi' : i ∈ P.iGHSet vStar then
      (if sStar ⟨i, hi'⟩ then (1 : ℝ) else -1) * c (.inr (.inr (.inr (⟨i, hi'⟩, true))))
    else 0
  let νStar : ιComp → ℝ := fun i ↦ if hi : i ∈ P.iHSet vStar then
      c (.inr (.inr (.inl (⟨i, hi⟩, true)))) - c (.inr (.inr (.inl (⟨i, hi⟩, false))))
    else if hi' : i ∈ P.iGHSet vStar then
      (if sStar ⟨i, hi'⟩ then (1 : ℝ) else -1) * c (.inr (.inr (.inr (⟨i, hi'⟩, false))))
    else 0
  refine ⟨hvStar, lamStar, γStar, νStar, ⟨hvStar, fun j ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_,
      fun i hi ↦ ?_, ?_⟩, fun i hi ↦ ?_⟩
  · by_cases hj : j ∈ P.igSet vStar
    · simp only [lamStar, eq_true hj, ↓reduceDIte]; exact hc_nn _
    · simp only [lamStar, eq_false hj, ↓reduceDIte, le_rfl]
  · by_cases hj : j ∈ P.igSet vStar
    · rw [show P.ineqCon j vStar = 0 from hj, mul_zero]
    · simp only [lamStar, eq_false hj, ↓reduceDIte, zero_mul]
  · dsimp only [γStar]
    rw [dite_eq_right (fun h ↦ by linarith [h.2, hi.2]),
      dite_eq_right (fun h ↦ by linarith [h.1, hi.1])]
  · dsimp only [νStar]
    rw [dite_eq_right (fun h ↦ by linarith [h.1, hi.1]),
      dite_eq_right (fun h ↦ by linarith [h.2, hi.2])]
  · simp_rw [hd_obj, hd_g, hd_G, hd_H]
    have hg_sum : ∑ j, lamStar j • ineq' j = ∑ j : P.igSet vStar, c (.inl j) • ineq' j.val := by
      rw [mpec_affine_sum_split_set (P.igSet vStar)]
      have h1 : ∑ j : P.igSet vStar, lamStar j.val • ineq' j.val =
          ∑ j : P.igSet vStar, c (.inl j) • ineq' j.val := Finset.sum_congr rfl fun j _ ↦ by
        simp only [lamStar, eq_true j.property, ↓reduceDIte]
      have h2 : ∑ j : ↥((P.igSet vStar)ᶜ), lamStar j.val • ineq' j.val = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp only [lamStar, eq_false j.property, ↓reduceDIte, zero_smul]
      rw [h1, h2, add_zero]
    have hG_sum : ∑ i, γStar i • G' i =
        (∑ i : P.iGSet vStar, (c (.inr (.inl (i, true))) - c (.inr (.inl (i, false)))) • G' i.val) +
        ∑ i : P.iGHSet vStar,
          ((if sStar i then (1 : ℝ) else -1) * c (.inr (.inr (.inr (i, true))))) • G' i.val := by
      rw [mpec_affine_sum_comp_partition P hvStar (fun i ↦ γStar i • G' i)]
      have h1 : ∑ i : P.iGSet vStar, γStar i.val • G' i.val =
          ∑ i : P.iGSet vStar, (c (.inr (.inl (i, true))) -
              c (.inr (.inl (i, false)))) • G' i.val :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [γStar, eq_true i.property, ↓reduceDIte]
      have h2 : ∑ i : P.iHSet vStar, γStar i.val • G' i.val = 0 := Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [γStar]
        rw [dite_eq_right (fun h ↦ by linarith [h.2, i.property.2]),
          dite_eq_right (fun h ↦ by linarith [h.1, i.property.1]), zero_smul]
      have h3 : ∑ i : P.iGHSet vStar, γStar i.val • G' i.val = ∑ i : P.iGHSet vStar,
          ((if sStar i then (1 : ℝ) else -1) * c (.inr (.inr (.inr (i, true))))) • G' i.val :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [γStar]
          rw [dite_eq_right (fun h ↦ by linarith [h.2, i.property.2]), dite_eq_left i.property]
      rw [h1, h2, h3, add_zero]
    have hH_sum : ∑ i, νStar i • H' i =
        (∑ i : P.iHSet vStar,
          (c (.inr (.inr (.inl (i, true)))) - c (.inr (.inr (.inl (i, false))))) • H' i.val) +
        ∑ i : P.iGHSet vStar,
          ((if sStar i then (1 : ℝ) else -1) * c (.inr (.inr (.inr (i, false))))) • H' i.val := by
      rw [mpec_affine_sum_comp_partition P hvStar (fun i ↦ νStar i • H' i)]
      have h1 : ∑ i : P.iGSet vStar, νStar i.val • H' i.val = 0 := Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [νStar]
        rw [dite_eq_right (fun h ↦ by linarith [h.1, i.property.1]),
          dite_eq_right (fun h ↦ by linarith [h.2, i.property.2]), zero_smul]
      have h2 : ∑ i : P.iHSet vStar, νStar i.val • H' i.val = ∑ i : P.iHSet vStar,
          (c (.inr (.inr (.inl (i, true)))) - c (.inr (.inr (.inl (i, false))))) • H' i.val :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [νStar, eq_true i.property, ↓reduceDIte]
      have h3 : ∑ i : P.iGHSet vStar, νStar i.val • H' i.val = ∑ i : P.iGHSet vStar,
          ((if sStar i then (1 : ℝ) else -1) * c (.inr (.inr (.inr (i, false))))) • H' i.val :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [νStar]
          rw [dite_eq_right (fun h ↦ by linarith [h.1, i.property.1]), dite_eq_left i.property]
      rw [h1, h2, h3, zero_add]
    dsimp only [ιGen, gen] at hc_sum
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, smul_smul, mul_one, mul_neg] at hc_sum
    simp_rw [mul_comm (c (.inr (.inr (.inr _)))) _] at hc_sum
    rw [hg_sum, hG_sum, hH_sum, ← hc_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sub_smul, neg_smul]
    abel
  · have hγ_eq : γStar i =
        (if sStar ⟨i, hi⟩ then (1 : ℝ) else -1) * c (.inr (.inr (.inr (⟨i, hi⟩, true)))) := by
      dsimp only [γStar]
      rw [dite_eq_right (fun h ↦ by linarith [h.2, hi.2]), dite_eq_left hi]
    have hν_eq : νStar i =
        (if sStar ⟨i, hi⟩ then (1 : ℝ) else -1) * c (.inr (.inr (.inr (⟨i, hi⟩, false)))) := by
      dsimp only [νStar]
      rw [dite_eq_right (fun h ↦ by linarith [h.1, hi.1]), dite_eq_left hi]
    rw [hγ_eq, hν_eq]
    have h1c : 0 ≤ c (.inr (.inr (.inr (⟨i, hi⟩, true)))) := hc_nn _
    have h2c : 0 ≤ c (.inr (.inr (.inr (⟨i, hi⟩, false)))) := hc_nn _
    cases sStar ⟨i, hi⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
    · simp only [↓reduceIte]; nlinarith

end AffineConvergence

end MPEC

/-! ### CQ-Free Affine Witness Failing `HasMPECMFCQ` -/

section Witness

private abbrev R2Affine := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2Aff (i : Fin 2) : StrongDual ℝ R2Affine :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2Aff_apply (i : Fin 2) (x : R2Affine) : proj2Aff i x = x i := rfl

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: an affine MPEC failing `HasMPECMFCQ` at the origin
whose Scholtes relaxation KKT iterates converge to a Clarke-stationary point. -/
theorem exists_scholtes_affine_not_hasMPECMFCQ_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1)) (v : ℕ → EuclideanSpace ℝ (Fin 2))
      (vStar : EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
      (lam : ℕ → Fin 1 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 → ℝ),
      ¬ P.HasMPECMFCQ vStar ∧ (∀ k, 0 < τ k) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto v atTop (𝓝 vStar) ∧
        (∀ k, (P.scholtesRelaxation (τ k)).IsKKTPoint (v k) Empty.elim (lam k)) ∧
        P.IsFeasible vStar ∧
        ∃ (lamStar : Fin 1 → ℝ) (γStar νStar : Fin 1 → ℝ),
          P.IsCStationary vStar lamStar γStar νStar := by
  classical
  let P : MPEC R2Affine (Fin 1) (Fin 1) :=
    ⟨fun x ↦ -(x 0 + x 1), fun _ x ↦ x 0 + x 1, fun _ x ↦ x 0, fun _ x ↦ x 1⟩
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let v : ℕ → R2Affine := fun k ↦ WithLp.toLp 2 ![t k, t k]
  let τ : ℕ → ℝ := fun k ↦ (t k) ^ 2
  let lam : ℕ → Fin 1 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 → ℝ := fun k s ↦ match s with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => (k : ℝ) + 1
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdg : ∀ x, fderiv ℝ (P.ineqCon 0) x = proj2Aff 0 + proj2Aff 1 := fun x ↦
    ((proj2Aff 0).hasFDerivAt.fun_add (proj2Aff 1).hasFDerivAt).fderiv
  have hdG_has : ∀ x, HasFDerivAt (P.compG 0) (proj2Aff 0) x :=
    fun x ↦ (proj2Aff 0).hasFDerivAt
  have hdH_has : ∀ x, HasFDerivAt (P.compH 0) (proj2Aff 1) x :=
    fun x ↦ (proj2Aff 1).hasFDerivAt
  have hdG : ∀ x, fderiv ℝ (P.compG 0) x = proj2Aff 0 := fun x ↦ (hdG_has x).fderiv
  have hdH : ∀ x, fderiv ℝ (P.compH 0) x = proj2Aff 1 := fun x ↦ (hdH_has x).fderiv
  have hdobj : ∀ x, fderiv ℝ P.obj x = -(proj2Aff 0 + proj2Aff 1) := fun x ↦
    ((proj2Aff 0).hasFDerivAt.fun_add (proj2Aff 1).hasFDerivAt).neg.fderiv
  have hnotmfcq : ¬ P.HasMPECMFCQ 0 := by
    rw [MPEC.hasMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
    push Not
    have hg0 : (0 : Fin 1) ∈ P.igSet 0 := by simp [P]
    have hbi : (0 : Fin 1) ∈ P.iGHSet 0 := ⟨rfl, rfl⟩
    refine ⟨fun _ ↦ 1, Sum.elim (fun _ ↦ -1) (fun _ ↦ -1), fun _ ↦ zero_le_one, ?_, ?_⟩
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single (⟨0, hg0⟩ : ↥(P.igSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨0, Or.inr hbi⟩ : ↥(P.iGSet 0 ∪ P.iGHSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨0, Or.inr hbi⟩ : ↥(P.iHSet 0 ∪ P.iGHSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [one_smul, Sum.elim_inl, Sum.elim_inr, neg_smul, hdg, hdG, hdH]
      abel
    · intro h0 _
      have := congr_arg (fun f ↦ f ⟨0, hg0⟩) h0
      norm_num at this
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ sq_pos_of_pos (ht_pos k)
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by simpa [τ] using ht_lim.pow 2
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have h_pi : Tendsto (fun k ↦ ![t k, t k]) atTop (𝓝 (0 : Fin 2 → ℝ)) :=
      tendsto_pi_nhds.2 fun i ↦ by fin_cases i <;> exact ht_lim
    change Tendsto (WithLp.toLp 2 ∘ fun k ↦ ![t k, t k]) atTop (𝓝 (WithLp.toLp 2 (0 : Fin 2 → ℝ)))
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto (0 : Fin 2 → ℝ)).comp h_pi
  have hkkt : ∀ k, (P.scholtesRelaxation (τ k)).IsKKTPoint (v k) Empty.elim (lam k) := fun k ↦ by
    have hvk0 : v k 0 = t k := rfl
    have hvk1 : v k 1 = t k := rfl
    have hfeas_k : (P.scholtesRelaxation (τ k)).IsFeasible (v k) :=
      (P.isFeasible_scholtesRelaxation_iff (τ k) (v k)).2
        ⟨fun _ ↦ by dsimp only [P]; rw [hvk0, hvk1]; exact add_nonneg (ht_pos k).le (ht_pos k).le,
          fun _ ↦ by dsimp only [P]; rw [hvk0]; exact (ht_pos k).le,
          fun _ ↦ by dsimp only [P]; rw [hvk1]; exact (ht_pos k).le,
          fun _ ↦ by dsimp only [P, τ]; rw [hvk0, hvk1, sq]⟩
    refine ⟨hfeas_k, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
    · rcases s with _ | (_ | (_ | _))
      · exact le_refl (0 : ℝ)
      · exact le_refl (0 : ℝ)
      · exact le_refl (0 : ℝ)
      · dsimp only [lam]; positivity
    · rcases s with _ | (_ | (_ | _))
      · simp [lam]
      · simp [lam]
      · simp [lam]
      · simp only [MPEC.scholtesRelaxation_ineqCon_inr_inr_inr, lam, P, τ, hvk0, hvk1, sq,
          sub_self, mul_zero]
    · have hdprod :
          fderiv ℝ ((P.scholtesRelaxation (τ k)).ineqCon (.inr (.inr (.inr 0)))) (v k) =
            -(t k) • proj2Aff 0 - (t k) • proj2Aff 1 := by
        rw [P.fderiv_scholtesRelaxation_prod (τ k) 0 (hdG_has (v k)).differentiableAt
          (hdH_has (v k)).differentiableAt]
        have hGHv : P.compG 0 (v k) = t k ∧ P.compH 0 (v k) = t k := ⟨rfl, rfl⟩
        rw [hGHv.1, hGHv.2, hdG, hdH]
        ext x
        simp only [sub_apply, neg_apply, add_apply, smul_apply, proj2Aff_apply, smul_eq_mul]
        ring
      have hinl : (P.scholtesRelaxation (τ k)).ineqCon (.inl 0) = P.ineqCon 0 := rfl
      simp only [MPEC.scholtesRelaxation_obj, MPEC.scholtesRelaxation_eqCon, Finset.univ_eq_empty,
        Finset.sum_empty, sub_zero, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hinl, hdobj, hdg, hdprod]
      ext x
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [lam, sub_apply, neg_apply, add_apply, smul_apply, zero_apply, zero_smul,
        smul_eq_mul, proj2Aff_apply, t]
      field_simp [hne]; ring
  obtain ⟨hfeas, hC⟩ := P.isCStationary_of_scholtes_affine
    (obj' := -(proj2Aff 0 + proj2Aff 1)) (ineq' := fun _ ↦ proj2Aff 0 + proj2Aff 1)
    (G' := fun _ ↦ proj2Aff 0) (H' := fun _ ↦ proj2Aff 1)
    (fun x y ↦ by
      dsimp only [P]
      simp only [neg_apply, add_apply, map_sub, proj2Aff_apply])
    (fun _ x y ↦ by
      dsimp only [P]
      simp only [add_apply, map_sub, proj2Aff_apply])
    (fun _ x y ↦ by
      dsimp only [P]
      simp only [map_sub, proj2Aff_apply])
    (fun _ x y ↦ by
      dsimp only [P]
      simp only [map_sub, proj2Aff_apply])
    hτ_pos hτ_lim hv_lim hkkt
  exact ⟨P, v, 0, τ, lam, hnotmfcq, hτ_pos, hτ_lim, hv_lim, hkkt, hfeas, hC⟩

end Witness

end Optimization
