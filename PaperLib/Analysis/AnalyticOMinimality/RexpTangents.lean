/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticGerm
public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.Analysis.Analytic.Inverse

/-!
# Tangential Polynomial Operators, Noetherian Stabilization, and Analytic IFT Charts

Provides the differential-algebraic and real-analytic chart infrastructure used by
`PaperLib.Analysis.AnalyticOMinimality.RexpCutting`:

1. **Analytic derivative uniqueness**: vanishing of all iterated coordinate or scaled tangential
   derivatives of a real-analytic germ forces local vanishing (or local constancy).
2. **Tangential polynomial operators & uniform Noetherianity**: given `k` exponential-polynomial
   equations `h₁, …, hₖ` in `P + k + r` variables, defines the `(k + 1) × (k + 1)` tangential
   Jacobian operators `Dⱼ(F) = det(∂(h₁, …, hₖ, F) / ∂(u₁, …, uₖ, vⱼ))`, proves uniform
   Noetherian stabilization on `[-1, 1]^N` via `Real.isNoetherianRing_analyticGerms`, and builds
   real-analytic implicit charts with exact tangential vanishing and constancy propagation.

## Main declarations

* `Real.uJacDet`, `Real.tangOp`, `Real.tangWord`: fiber Jacobian determinant and iterated
  tangential polynomial differential operators.
* `Real.exists_tangWord_stabilize`: uniform Noetherian stabilization on `[-1, 1]^N`.
* `Real.exists_ift_chart_evalExpPoly`: real-analytic implicit chart along `h = 0, uJacDet h ≠ 0`
  with tangential vanishing, constancy, and stationary-point propagation.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

open FirstOrder.Language

/-! ### Section 1: Analytic Partial Derivatives and Vanishing-Derivative Uniqueness -/

private noncomputable def coordPartial {r : ℕ} (j : Fin r) (g : (Fin r → ℝ) → ℝ)
    (v : Fin r → ℝ) : ℝ :=
  fderiv ℝ g v (Pi.single j 1)

private noncomputable def coordWordDeriv {r : ℕ} :
    List (Fin r) → ((Fin r → ℝ) → ℝ) → ((Fin r → ℝ) → ℝ)
  | [], g => g
  | j :: w, g => coordPartial j (coordWordDeriv w g)

private lemma analyticAt_coordPartial {r : ℕ} (j : Fin r) {g : (Fin r → ℝ) → ℝ} {v₀ : Fin r → ℝ}
    (hg : AnalyticAt ℝ g v₀) : AnalyticAt ℝ (coordPartial j g) v₀ := by
  have hclm : AnalyticAt ℝ
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) : ((Fin r → ℝ) →L[ℝ] ℝ) → ℝ)
      (fderiv ℝ g v₀) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).analyticAt (fderiv ℝ g v₀)
  exact hclm.comp hg.fderiv

private lemma analyticAt_coordWordDeriv {r : ℕ} (w : List (Fin r)) {g : (Fin r → ℝ) → ℝ}
    {v₀ : Fin r → ℝ} (hg : AnalyticAt ℝ g v₀) : AnalyticAt ℝ (coordWordDeriv w g) v₀ := by
  induction w with
  | nil => exact hg
  | cons j w ih => exact analyticAt_coordPartial j ih

private lemma coordPartial_congr_eventuallyEq {r : ℕ} (j : Fin r) {f g : (Fin r → ℝ) → ℝ}
    {v₀ : Fin r → ℝ} (h : f =ᶠ[𝓝 v₀] g) : coordPartial j f =ᶠ[𝓝 v₀] coordPartial j g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hv ↦ congrArg (fun L ↦ L (Pi.single j 1)) hv

private lemma coordPartial_add {r : ℕ} (j : Fin r) {f g : (Fin r → ℝ) → ℝ} {v : Fin r → ℝ}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    coordPartial j (fun x ↦ f x + g x) v = coordPartial j f v + coordPartial j g v := by
  simp only [coordPartial, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply]

private lemma coordPartial_mul {r : ℕ} (j : Fin r) {f g : (Fin r → ℝ) → ℝ} {v : Fin r → ℝ}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    coordPartial j (fun x ↦ f x * g x) v =
      f v * coordPartial j g v + g v * coordPartial j f v := by
  have h := fderiv_fun_mul hf hg
  simp only [coordPartial, h, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma fderiv_iteratedFDeriv_apply_single {r n : ℕ} {g : (Fin r → ℝ) → ℝ}
    {v : Fin r → ℝ} (hg : AnalyticAt ℝ g v) (m : Fin n → (Fin r → ℝ)) (j : Fin r) :
    fderiv ℝ (fun x ↦ iteratedFDeriv ℝ n g x m) v (Pi.single j 1) =
      iteratedFDeriv ℝ (n + 1) g v (Fin.cons (Pi.single j 1) m) := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) v := by
    have hc : ContDiffAt ℝ (n + 1) g v := hg.contDiffAt.of_le (by exact_mod_cast le_top)
    exact hc.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin r → ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Fin r → ℝ) ℝ m
  have hfd : HasFDerivAt (fun x ↦ ev (iteratedFDeriv ℝ n g x))
      (ev.comp (fderiv ℝ (iteratedFDeriv ℝ n g) v)) v :=
    ev.hasFDerivAt.comp v hdiff.hasFDerivAt
  have heq : fderiv ℝ (fun x ↦ iteratedFDeriv ℝ n g x m) v =
      ev.comp (fderiv ℝ (iteratedFDeriv ℝ n g) v) := hfd.fderiv
  rw [heq, ContinuousLinearMap.comp_apply, fderiv_iteratedFDeriv]
  rfl

private lemma eventuallyEq_coordWordDeriv_iteratedFDeriv {r : ℕ} (w : List (Fin r))
    {g : (Fin r → ℝ) → ℝ} {v₀ : Fin r → ℝ} (hg : AnalyticAt ℝ g v₀) :
    coordWordDeriv w g =ᶠ[𝓝 v₀]
      fun v ↦ iteratedFDeriv ℝ w.length g v (fun i ↦ Pi.single (w.get i) 1) := by
  induction w with
  | nil =>
    exact Eventually.of_forall fun v ↦ by
      simp [coordWordDeriv, iteratedFDeriv_zero_apply]
  | cons j w ih =>
    have hstep := coordPartial_congr_eventuallyEq j ih
    filter_upwards [hstep, hg.eventually_analyticAt] with v hv hgv
    rw [coordWordDeriv, hv, coordPartial, fderiv_iteratedFDeriv_apply_single hgv]
    congr 1
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rfl
    · rfl

private lemma continuousMultilinearMap_eq_zero_of_basis {r n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin r → ℝ) ℝ)
    (hbasis : ∀ f : Fin n → Fin r, M (fun i ↦ Pi.single (f i) 1) = 0)
    (y : Fin n → (Fin r → ℝ)) : M y = 0 := by
  induction n with
  | zero =>
    have hy : y = fun i ↦ Pi.single (Fin.elim0 i) 1 := funext fun i ↦ Fin.elim0 i
    rw [hy]; exact hbasis Fin.elim0
  | succ n ih =>
    have hy0 : y 0 = ∑ j : Fin r, (y 0 j) • (Pi.single j (1 : ℝ) : Fin r → ℝ) := by
      ext a
      simp [Finset.sum_apply, Pi.single_apply]
    have hcons : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hcons, hy0]
    let L : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
      (M.toMultilinearMap.toLinearMap (Fin.cons 0 (Fin.tail y)) 0)
    have hupd : ∀ u : Fin r → ℝ,
        M (Fin.cons u (Fin.tail y)) = L u := fun u ↦ by
      change M (Fin.cons u (Fin.tail y)) =
        M (Function.update (Fin.cons 0 (Fin.tail y)) 0 u)
      congr 1; ext i; refine Fin.cases (by simp) (fun k ↦ by simp) i
    rw [hupd, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, ← hupd]
    let M' : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin r → ℝ) ℝ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Fin r → ℝ) ℝ M)
        (Pi.single j 1)
    have hM' : M (Fin.cons (Pi.single j 1) (Fin.tail y)) = M' (Fin.tail y) := rfl
    rw [hM', ih M' (fun f ↦ by
      change M (Fin.cons (Pi.single j 1) (fun i ↦ Pi.single (f i) 1)) = 0
      convert hbasis (Fin.cons j f) using 2
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i), smul_zero]

private lemma eventuallyEq_zero_of_coordWordDeriv_eq_zero {r : ℕ} {g : (Fin r → ℝ) → ℝ}
    {v₀ : Fin r → ℝ} (hg : AnalyticAt ℝ g v₀)
    (h0 : ∀ w : List (Fin r), coordWordDeriv w g v₀ = 0) :
    g =ᶠ[𝓝 v₀] 0 := by
  rcases hg with ⟨p, r₀, hp⟩
  have hiter0 : ∀ (n : ℕ) (f : Fin n → Fin r),
      iteratedFDeriv ℝ n g v₀ (fun i ↦ Pi.single (f i) 1) = 0 := by
    intro n f
    have haux : ∀ (m : ℕ) (w : List (Fin r)) (hm : w.length = m) (g₀ : Fin m → Fin r),
        (∀ i, w.get (Fin.cast hm.symm i) = g₀ i) →
        iteratedFDeriv ℝ w.length g v₀ (fun i ↦ Pi.single (w.get i) 1) =
          iteratedFDeriv ℝ m g v₀ (fun i ↦ Pi.single (g₀ i) 1) := by
      rintro m w rfl g₀ hg₀
      congr 1; ext i; rw [← hg₀ i]; rfl
    have hv₀ :=
      (eventuallyEq_coordWordDeriv_iteratedFDeriv (List.ofFn f) ⟨p, r₀, hp⟩).self_of_nhds
    dsimp only at hv₀
    rw [h0 (List.ofFn f), haux n (List.ofFn f) List.length_ofFn f (fun i ↦ by simp)] at hv₀
    exact hv₀.symm
  have hp0 : ∀ (n : ℕ) (y : Fin r → ℝ), p n (fun _ ↦ y) = 0 := by
    intro n y
    have h1 := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ ↦ y)
    have h2 : iteratedFDeriv ℝ n g v₀ (fun _ ↦ y) = 0 :=
      continuousMultilinearMap_eq_zero_of_basis (iteratedFDeriv ℝ n g v₀) (hiter0 n) (fun _ ↦ y)
    rw [h2] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact (mul_eq_zero.mp h1.symm).resolve_left hfac
  have hball : Metric.eball v₀ r₀ ∈ 𝓝 v₀ := Metric.eball_mem_nhds v₀ hp.r_pos
  filter_upwards [hball] with v hv
  have hsub : v - v₀ ∈ Metric.eball (0 : Fin r → ℝ) r₀ := by
    simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hv
  have hsum := hp.hasSum hsub
  have hzero : HasSum (fun n ↦ p n (fun _ ↦ v - v₀)) 0 := by
    simp only [hp0]; exact hasSum_zero
  simpa [add_sub_cancel] using hsum.unique hzero

private noncomputable def scaledWordDeriv {r : ℕ} (δ : (Fin r → ℝ) → ℝ) :
    List (Fin r) → ((Fin r → ℝ) → ℝ) → ((Fin r → ℝ) → ℝ)
  | [], g => g
  | j :: w, g => fun v ↦ δ v * coordPartial j (scaledWordDeriv δ w g) v

private lemma analyticAt_scaledWordDeriv {r : ℕ} {δ g : (Fin r → ℝ) → ℝ} {v₀ : Fin r → ℝ}
    (hδ : AnalyticAt ℝ δ v₀) (hg : AnalyticAt ℝ g v₀) (w : List (Fin r)) :
    AnalyticAt ℝ (scaledWordDeriv δ w g) v₀ := by
  induction w with
  | nil => exact hg
  | cons j w ih => exact hδ.mul (analyticAt_coordPartial j ih)

private lemma exists_coordWordDeriv_comb_scaledWordDeriv {r : ℕ} {δ g : (Fin r → ℝ) → ℝ}
    {v₀ : Fin r → ℝ} (hδ : AnalyticAt ℝ δ v₀) (hδ0 : δ v₀ ≠ 0) (hg : AnalyticAt ℝ g v₀)
    (w : List (Fin r)) :
    ∃ (L : List (List (Fin r))) (c : List (Fin r) → (Fin r → ℝ) → ℝ),
      (∀ u ∈ L, (w ≠ [] → u ≠ []) ∧ AnalyticAt ℝ (c u) v₀) ∧
      coordWordDeriv w g =ᶠ[𝓝 v₀] fun v ↦ ∑ u ∈ L.toFinset, c u v * scaledWordDeriv δ u g v := by
  classical
  induction w with
  | nil =>
    refine ⟨[[]], fun _ _ ↦ 1, fun u _ ↦ ⟨fun h ↦ (h rfl).elim, analyticAt_const⟩, ?_⟩
    exact Eventually.of_forall fun v ↦ by simp [coordWordDeriv, scaledWordDeriv]
  | cons j w ih =>
    rcases ih with ⟨L, c, hL, hev⟩
    by_cases hw : w = []
    · subst hw
      have hinv : AnalyticAt ℝ (fun v ↦ (δ v)⁻¹) v₀ := hδ.inv hδ0
      refine ⟨[[j]], fun _ v ↦ (δ v)⁻¹, fun u hu ↦ ?_, ?_⟩
      · rcases List.mem_singleton.mp hu with rfl
        exact ⟨fun _ h ↦ List.cons_ne_nil j [] h, hinv⟩
      · filter_upwards [hδ.continuousAt.eventually_ne hδ0] with v hv
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
          coordWordDeriv, scaledWordDeriv]
        rw [inv_mul_cancel_left₀ hv]
    · have hinv : AnalyticAt ℝ (fun v ↦ (δ v)⁻¹) v₀ := hδ.inv hδ0
      let L' : List (List (Fin r)) := L ++ L.map (List.cons j)
      let c' : List (Fin r) → (Fin r → ℝ) → ℝ := fun u v ↦
        (if u ∈ L then coordPartial j (c u) v else 0) +
          match u with
          | j' :: u' => if j' = j ∧ u' ∈ L then c u' v * (δ v)⁻¹ else 0
          | [] => 0
      have hc'_an : ∀ u ∈ L', (j :: w ≠ [] → u ≠ []) ∧ AnalyticAt ℝ (c' u) v₀ := by
        intro u hu
        have hu_ne : u ≠ [] := by
          rcases List.mem_append.mp hu with h1 | h2
          · exact (hL u h1).1 hw
          · rcases List.mem_map.mp h2 with ⟨u', _, rfl⟩; exact List.cons_ne_nil j u'
        refine ⟨fun _ ↦ hu_ne, ?_⟩
        have ha1 : AnalyticAt ℝ (fun v ↦ if u ∈ L then coordPartial j (c u) v else 0) v₀ := by
          by_cases h1 : u ∈ L
          · simp only [h1, ↓reduceIte]; exact analyticAt_coordPartial j (hL u h1).2
          · simp only [h1, ↓reduceIte]; exact analyticAt_const
        have ha2 : AnalyticAt ℝ (fun v ↦ match u with
            | j' :: u' => if j' = j ∧ u' ∈ L then c u' v * (δ v)⁻¹ else 0
            | [] => 0) v₀ := by
          cases u with
          | nil => exact analyticAt_const
          | cons j' u' =>
            by_cases h2 : j' = j ∧ u' ∈ L
            · simp only [h2, and_self, ↓reduceIte]; exact (hL u' h2.2).2.mul hinv
            · simp only [h2, ↓reduceIte]; exact analyticAt_const
        exact ha1.add ha2
      refine ⟨L', c', hc'_an, ?_⟩
      have hpart := coordPartial_congr_eventuallyEq j hev
      have hdiff_c : ∀ u ∈ L.toFinset,
          ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℝ (c u) v := fun u hu ↦
        (hL u (List.mem_toFinset.mp hu)).2.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
      have hdiff_s : ∀ u ∈ L.toFinset,
          ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℝ (scaledWordDeriv δ u g) v := fun u _ ↦
        (analyticAt_scaledWordDeriv hδ hg u).eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
      have hall_c : ∀ᶠ v in 𝓝 v₀, ∀ u ∈ L.toFinset, DifferentiableAt ℝ (c u) v :=
        (Finset.eventually_all L.toFinset).mpr hdiff_c
      have hall_s : ∀ᶠ v in 𝓝 v₀, ∀ u ∈ L.toFinset,
          DifferentiableAt ℝ (scaledWordDeriv δ u g) v :=
        (Finset.eventually_all L.toFinset).mpr hdiff_s
      filter_upwards [hpart, hall_c, hall_s, hδ.continuousAt.eventually_ne hδ0]
        with v hv hcv hsv hδv
      rw [coordWordDeriv, hv]
      have hsum_fd : HasFDerivAt
          (fun x ↦ ∑ u ∈ L.toFinset, c u x * scaledWordDeriv δ u g x)
          (∑ u ∈ L.toFinset, fderiv ℝ (fun x ↦ c u x * scaledWordDeriv δ u g x) v) v :=
        HasFDerivAt.fun_sum fun u hu ↦ ((hcv u hu).mul (hsv u hu)).hasFDerivAt
      have hcp_sum : coordPartial j
          (fun x ↦ ∑ u ∈ L.toFinset, c u x * scaledWordDeriv δ u g x) v =
          ∑ u ∈ L.toFinset, (coordPartial j (c u) v * scaledWordDeriv δ u g v +
            c u v * (δ v)⁻¹ * scaledWordDeriv δ (j :: u) g v) := by
        rw [coordPartial, hsum_fd.fderiv, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        change coordPartial j (fun x ↦ c u x * scaledWordDeriv δ u g x) v = _
        rw [coordPartial_mul j (hcv u hu) (hsv u hu), scaledWordDeriv]
        field_simp [hδv]; ring
      rw [hcp_sum, Finset.sum_add_distrib]
      have hsum1 : ∑ u ∈ L'.toFinset,
          (if u ∈ L then coordPartial j (c u) v else 0) * scaledWordDeriv δ u g v =
          ∑ u ∈ L.toFinset, coordPartial j (c u) v * scaledWordDeriv δ u g v := by
        refine (Finset.sum_subset (fun u hu ↦ List.mem_toFinset.mpr
            (List.mem_append_left _ (List.mem_toFinset.mp hu))) fun u _ hu ↦ ?_).symm.trans ?_
        · have hnot : u ∉ L := fun h ↦ hu (List.mem_toFinset.mpr h)
          simp [hnot]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp [List.mem_toFinset.mp hu]
      have hsum2 : ∑ u ∈ L'.toFinset,
          (match u with
            | j' :: u' => if j' = j ∧ u' ∈ L then c u' v * (δ v)⁻¹ else 0
            | [] => 0) * scaledWordDeriv δ u g v =
          ∑ u ∈ L.toFinset, c u v * (δ v)⁻¹ * scaledWordDeriv δ (j :: u) g v := by
        have hsub : (L.toFinset.image (List.cons j)) ⊆ L'.toFinset := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
          exact List.mem_toFinset.mpr
            (List.mem_append_right _ (List.mem_map.mpr ⟨u', List.mem_toFinset.mp hu', rfl⟩))
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp [List.mem_toFinset.mp hu]
        · intro u _ hu
          cases u with
          | nil => simp
          | cons j' u' =>
            by_cases h : j' = j ∧ u' ∈ L
            · rcases h with ⟨rfl, hu'⟩
              exact (hu (Finset.mem_image.mpr ⟨u', List.mem_toFinset.mpr hu', rfl⟩)).elim
            · simp [h]
      calc (∑ u ∈ L.toFinset, coordPartial j (c u) v * scaledWordDeriv δ u g v) +
            ∑ u ∈ L.toFinset, c u v * (δ v)⁻¹ * scaledWordDeriv δ (j :: u) g v
          = (∑ u ∈ L'.toFinset,
              (if u ∈ L then coordPartial j (c u) v else 0) * scaledWordDeriv δ u g v) +
            ∑ u ∈ L'.toFinset,
              (match u with
                | j' :: u' => if j' = j ∧ u' ∈ L then c u' v * (δ v)⁻¹ else 0
                | [] => 0) * scaledWordDeriv δ u g v := by rw [hsum1, hsum2]
        _ = ∑ u ∈ L'.toFinset, c' u v * scaledWordDeriv δ u g v := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [c']; ring

private lemma eventuallyEq_zero_of_scaledWordDeriv_eq_zero {r : ℕ} {δ g : (Fin r → ℝ) → ℝ}
    {v₀ : Fin r → ℝ} (hδ : AnalyticAt ℝ δ v₀) (hδ0 : δ v₀ ≠ 0) (hg : AnalyticAt ℝ g v₀)
    (h0 : ∀ w : List (Fin r), scaledWordDeriv δ w g v₀ = 0) :
    g =ᶠ[𝓝 v₀] 0 := by
  refine eventuallyEq_zero_of_coordWordDeriv_eq_zero hg fun w ↦ ?_
  obtain ⟨L, c, _, hev⟩ := exists_coordWordDeriv_comb_scaledWordDeriv hδ hδ0 hg w
  rw [hev.self_of_nhds]
  exact Finset.sum_eq_zero fun u _ ↦ by rw [h0 u, mul_zero]

private lemma eventuallyEq_const_of_scaledWordDeriv_eq_zero {r : ℕ} {δ g : (Fin r → ℝ) → ℝ}
    {v₀ : Fin r → ℝ} (hδ : AnalyticAt ℝ δ v₀) (hδ0 : δ v₀ ≠ 0) (hg : AnalyticAt ℝ g v₀)
    (h0 : ∀ w : List (Fin r), w ≠ [] → scaledWordDeriv δ w g v₀ = 0) :
    g =ᶠ[𝓝 v₀] fun _ ↦ g v₀ := by
  have hsub : AnalyticAt ℝ (fun v ↦ g v - g v₀) v₀ := hg.sub analyticAt_const
  have hcw : ∀ w : List (Fin r), coordWordDeriv w (fun v ↦ g v - g v₀) v₀ = 0 := by
    intro w
    cases w with
    | nil => simp [coordWordDeriv]
    | cons j w' =>
      have hcongr : ∀ w₁ : List (Fin r), w₁ ≠ [] →
          coordWordDeriv w₁ (fun v ↦ g v - g v₀) =ᶠ[𝓝 v₀] coordWordDeriv w₁ g := by
        intro w₁ hw₁
        induction w₁ with
        | nil => exact (hw₁ rfl).elim
        | cons j₁ w₂ ih =>
          cases w₂ with
          | nil =>
            refine Eventually.of_forall fun v ↦ ?_
            simp [coordWordDeriv, coordPartial, fderiv_sub_const]
          | cons j₂ w₃ =>
            exact coordPartial_congr_eventuallyEq j₁ (ih (List.cons_ne_nil j₂ w₃))
      rw [(hcongr (j :: w') (List.cons_ne_nil j w')).self_of_nhds]
      obtain ⟨L, c, hL, hev⟩ := exists_coordWordDeriv_comb_scaledWordDeriv hδ hδ0 hg (j :: w')
      rw [hev.self_of_nhds]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [h0 u ((hL u (List.mem_toFinset.mp hu)).1 (List.cons_ne_nil j w')), mul_zero]
  exact (eventuallyEq_zero_of_coordWordDeriv_eq_zero hsub hcw).mono fun v hv ↦
    sub_eq_zero.mp hv

/-! ### Section 2: Tangential Polynomial Operators, Uniform Noetherianity, and IFT Charts -/

private abbrev ExpPoly (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ℝ

/-- Dependent-variable index `P + c` inside `Fin (P + (k + r))`. -/
def uIdx (P k r : ℕ) (c : Fin k) : Fin (P + (k + r)) :=
  Fin.natAdd P (Fin.castAdd r c)

/-- Free-variable index `P + (k + j)` inside `Fin (P + (k + r))`. -/
def vIdx (P k r : ℕ) (j : Fin r) : Fin (P + (k + r)) :=
  Fin.natAdd P (Fin.natAdd k j)

lemma uIdx_def (P k r : ℕ) (c : Fin k) :
    uIdx P k r c = Fin.natAdd P (Fin.castAdd r c) := rfl

lemma vIdx_def (P k r : ℕ) (j : Fin r) :
    vIdx P k r j = Fin.natAdd P (Fin.natAdd k j) := rfl

/-- The `k × k` Jacobian determinant polynomial `det(∂h / ∂u)` of `h : Fin k → ExpPoly`. -/
noncomputable def uJacDet {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ :=
  Matrix.det fun i c : Fin k ↦ partialExpPoly (uIdx P k r c) (h i)

lemma uJacDet_def {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    uJacDet h = Matrix.det fun i c : Fin k ↦ partialExpPoly (uIdx P k r c) (h i) := rfl

/-- The `(k + 1) × (k + 1)` matrix with first `k` rows `∂h / ∂(u, v_j)` and last row `row`. -/
noncomputable def tangRowMat {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) (j : Fin r)
    (row : Fin (k + 1) → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1))
      (MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :=
  fun a b ↦
    Fin.lastCases (row b)
      (fun i ↦ partialExpPoly (
          Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) (h i)) a

lemma tangRowMat_def {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) (j : Fin r)
    (row : Fin (k + 1) → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ)
    (a b : Fin (k + 1)) :
    tangRowMat h j row a b =
      Fin.lastCases (row b)
        (fun i ↦ partialExpPoly (
            Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) (h i)) a := rfl

/-- The tangential polynomial differential operator `Dⱼ(F) = det(∂(h₁,…,hₖ,F) / ∂(u₁,…,uₖ,vⱼ))`. -/
noncomputable def tangOp {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) (j : Fin r)
    (F : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ :=
  (tangRowMat h j fun b ↦ partialExpPoly (
      Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) F).det

lemma tangOp_def {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) (j : Fin r)
    (F : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    tangOp h j F =
      (tangRowMat h j fun b ↦
        partialExpPoly (
            Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) F).det := rfl

/-- Iterated tangential polynomial operator along a word `w : List (Fin r)`. -/
noncomputable def tangWord {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    List (Fin r) → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ →
      MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ
  | [], F => F
  | j :: w, F => tangOp h j (tangWord h w F)

@[simp] lemma tangWord_nil {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ)
    (F : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    tangWord h [] F = F := rfl

lemma tangWord_cons {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ)
    (j : Fin r) (w : List (Fin r))
    (F : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) :
    tangWord h (j :: w) F = tangOp h j (tangWord h w F) := rfl

/-- Cofactor coefficients `A j c` for expanding `tangOp h j F` along the last row. -/
private noncomputable def tangCoeff {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) (c : Fin k) : ExpPoly (P + (k + r)) :=
  (tangRowMat h j (Pi.single c.castSucc 1)).det

private lemma det_tangRowMat_single_last {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) :
    (tangRowMat h j (Pi.single (Fin.last k) 1)).det = uJacDet h := by
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let M := tangRowMat h j (Pi.single (Fin.last k) 1)
  have hreindex : M.det = (Matrix.reindex e.symm e.symm M).det :=
    (Matrix.det_reindex_self e.symm M).symm
  rw [hreindex]
  let A : Matrix (Fin k) (Fin k) (ExpPoly (P + (k + r))) :=
    fun i c ↦ partialExpPoly (uIdx P k r c) (h i)
  let B : Matrix (Fin k) (Fin 1) (ExpPoly (P + (k + r))) :=
    fun i _ ↦ partialExpPoly (vIdx P k r j) (h i)
  have hblk : Matrix.reindex e.symm e.symm M = Matrix.fromBlocks A B 0 1 := by
    have hcast : ∀ a : Fin k, Fin.castAdd 1 a = a.castSucc := fun _ ↦ rfl
    have hnat : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp
    apply Matrix.ext; intro a b
    rcases a with i | i <;> rcases b with c | c
    · rw [Matrix.fromBlocks_apply₁₁]; simp [M, tangRowMat, e, A, hcast]
    · have hc0 : c = 0 := Subsingleton.elim c 0; subst hc0
      rw [Matrix.fromBlocks_apply₁₂]; simp [M, tangRowMat, e, B, hcast, hnat]
    · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      simp [M, tangRowMat, e, hcast, hnat, Matrix.fromBlocks_apply₂₁]
    · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      have hc0 : c = 0 := Subsingleton.elim c 0; subst hc0
      simp [M, tangRowMat, e, hnat, Matrix.fromBlocks_apply₂₂]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rfl

private lemma det_updateRow_finset_sum {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (M : Matrix (Fin m) (Fin m) R) (a : Fin m) (s : Finset ι) (f : ι → Fin m → R) :
    (M.updateRow a (∑ i ∈ s, f i)).det = ∑ i ∈ s, (M.updateRow a (f i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.det_eq_zero_of_row_eq_zero a]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Matrix.det_updateRow_add, ih, Finset.sum_insert hx]

private lemma tangOp_eq_sum_partialExpPoly {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) (F : ExpPoly (P + (k + r))) :
    tangOp h j F =
      (∑ c : Fin k, tangCoeff h j c * partialExpPoly (uIdx P k r c) F) +
        uJacDet h * partialExpPoly (vIdx P k r j) F := by
  let row : Fin (k + 1) → ExpPoly (P + (k + r)) :=
    fun b ↦ partialExpPoly (
        Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) F
  let M0 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ExpPoly (P + (k + r))) := tangRowMat h j 0
  have hupd : ∀ w : Fin (k + 1) → ExpPoly (P + (k + r)),
      M0.updateRow (Fin.last k) w = tangRowMat h j w := fun w ↦ by
    ext a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp [M0, tangRowMat]
    · simp [M0, tangRowMat, Fin.castSucc_ne_last]
  have hrow : row = ∑ b : Fin (k + 1), row b • (Pi.single b 1 : Fin (k + 1) → _) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  have hdet : tangOp h j F = ∑ b : Fin (k + 1), row b * (tangRowMat h j (Pi.single b 1)).det := by
    change (tangRowMat h j row).det = _
    conv_lhs => rw [← hupd row, hrow, det_updateRow_finset_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.det_updateRow_smul, hupd]
  rw [hdet, Fin.sum_univ_castSucc, det_tangRowMat_single_last]
  congr 1
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [row, Fin.snoc_castSucc, tangCoeff, mul_comm]
  · simp only [row, Fin.snoc_last, mul_comm]

private lemma evalExpPoly_partial_eq_fderiv {N : ℕ} (P : ExpPoly N) (i : Fin N)
    (z : Fin N → ℝ) :
    evalExpPoly le_rfl (partialExpPoly i P) z = coordPartial i (evalExpPoly le_rfl P) z := by
  rw [coordPartial, (hasFDerivAt_evalExpPoly le_rfl P z).fderiv, FunLike.coe_sum,
    Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Analytic differential operator matching `tangOp h j` on exponential polynomials. -/
private noncomputable def tangAnalyticDeriv {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) (f : (Fin (P + (k + r)) → ℝ) → ℝ) (z : Fin (P + (k + r)) → ℝ) : ℝ :=
  (∑ c : Fin k, evalExpPoly le_rfl (tangCoeff h j c) z * coordPartial (uIdx P k r c) f z) +
    evalExpPoly le_rfl (uJacDet h) z * coordPartial (vIdx P k r j) f z

private lemma analyticAt_tangAnalyticDeriv {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) {f : (Fin (P + (k + r)) → ℝ) → ℝ} {z₀ : Fin (P + (k + r)) → ℝ}
    (hf : AnalyticAt ℝ f z₀) : AnalyticAt ℝ (tangAnalyticDeriv h j f) z₀ := by
  have h1 : AnalyticAt ℝ
      (fun z ↦ ∑ c : Fin k,
        evalExpPoly le_rfl (tangCoeff h j c) z * coordPartial (uIdx P k r c) f z) z₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun c _ ↦
      (analyticOnNhd_evalExpPoly le_rfl (tangCoeff h j c) z₀ (Set.mem_univ _)).mul
        (analyticAt_coordPartial (uIdx P k r c) hf)
  have h2 : AnalyticAt ℝ
      (fun z ↦ evalExpPoly le_rfl (uJacDet h) z * coordPartial (vIdx P k r j) f z) z₀ :=
    (analyticOnNhd_evalExpPoly le_rfl (uJacDet h) z₀ (Set.mem_univ _)).mul
      (analyticAt_coordPartial (vIdx P k r j) hf)
  exact h1.add h2

private lemma tangAnalyticDeriv_evalExpPoly {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) (F : ExpPoly (P + (k + r))) (z : Fin (P + (k + r)) → ℝ) :
    tangAnalyticDeriv h j (evalExpPoly le_rfl F) z = evalExpPoly le_rfl (tangOp h j F) z := by
  rw [tangOp_eq_sum_partialExpPoly, evalExpPoly_add, evalExpPoly_mul, tangAnalyticDeriv,
    evalExpPoly_partial_eq_fderiv]
  congr 1
  rw [evalExpPoly_def, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← evalExpPoly_def, evalExpPoly_mul, evalExpPoly_partial_eq_fderiv]

private lemma tangAnalyticDeriv_congr_eventuallyEq {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) {f g : (Fin (P + (k + r)) → ℝ) → ℝ} {z₀ : Fin (P + (k + r)) → ℝ}
    (hfg : f =ᶠ[𝓝 z₀] g) :
    tangAnalyticDeriv h j f =ᶠ[𝓝 z₀] tangAnalyticDeriv h j g := by
  have hc : ∀ c : Fin k, coordPartial (uIdx P k r c) f =ᶠ[𝓝 z₀] coordPartial (uIdx P k r c) g :=
    fun c ↦ coordPartial_congr_eventuallyEq (uIdx P k r c) hfg
  have hv : coordPartial (vIdx P k r j) f =ᶠ[𝓝 z₀] coordPartial (vIdx P k r j) g :=
    coordPartial_congr_eventuallyEq (vIdx P k r j) hfg
  have hall : ∀ᶠ z in 𝓝 z₀,
      ∀ c : Fin k, coordPartial (uIdx P k r c) f z = coordPartial (uIdx P k r c) g z :=
    ((Finset.eventually_all Finset.univ).mpr fun c _ ↦ hc c).mono fun _ h c ↦
      h c (Finset.mem_univ c)
  filter_upwards [hall, hv] with z hcz hvz
  simp only [tangAnalyticDeriv, hvz]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hcz c]

private lemma tangAnalyticDeriv_add {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) {f g : (Fin (P + (k + r)) → ℝ) → ℝ} {z : Fin (P + (k + r)) → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    tangAnalyticDeriv h j (fun x ↦ f x + g x) z =
      tangAnalyticDeriv h j f z + tangAnalyticDeriv h j g z := by
  simp only [tangAnalyticDeriv, coordPartial_add _ hf hg, mul_add, Finset.sum_add_distrib]
  ring

private lemma tangAnalyticDeriv_mul {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) {f g : (Fin (P + (k + r)) → ℝ) → ℝ} {z : Fin (P + (k + r)) → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    tangAnalyticDeriv h j (fun x ↦ f x * g x) z =
      f z * tangAnalyticDeriv h j g z + g z * tangAnalyticDeriv h j f z := by
  simp only [tangAnalyticDeriv, coordPartial_mul _ hf hg, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have h1 : ∑ c : Fin k, evalExpPoly le_rfl (tangCoeff h j c) z *
        (f z * coordPartial (uIdx P k r c) g z) =
      ∑ c : Fin k, f z *
        (evalExpPoly le_rfl (tangCoeff h j c) z * coordPartial (uIdx P k r c) g z) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ c : Fin k, evalExpPoly le_rfl (tangCoeff h j c) z *
        (g z * coordPartial (uIdx P k r c) f z) =
      ∑ c : Fin k, g z *
        (evalExpPoly le_rfl (tangCoeff h j c) z * coordPartial (uIdx P k r c) f z) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Finite list of all words of length `≤ K` over `Fin r` with length `≥ m₀`. -/
def wordsBetween (r m₀ K : ℕ) : Finset (List (Fin r)) :=
  (Finset.Icc m₀ K).biUnion fun l ↦
    Finset.univ.image (fun f : Fin l → Fin r ↦ List.ofFn f)

lemma mem_wordsBetween_iff {r m₀ K : ℕ} {w : List (Fin r)} :
    w ∈ wordsBetween r m₀ K ↔ m₀ ≤ w.length ∧ w.length ≤ K := by
  simp only [wordsBetween, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, f, rfl⟩; simp [h1, h2]
  · rintro ⟨h1, h2⟩
    exact ⟨w.length, ⟨h1, h2⟩, fun i ↦ w.get i, List.ofFn_get w⟩

private lemma ofAnalyticAt_finset_sum {N : ℕ} {ι : Type} (z : Fin N → ℝ)
    (s : Finset ι) (f : ι → (Fin N → ℝ) → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) z) :
    TauCeti.analyticGerms.ofAnalyticAt (fun y ↦ ∑ i ∈ s, f i y)
        (Finset.analyticAt_fun_sum s fun i _ ↦ hf i) =
      ∑ i ∈ s, TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact TauCeti.analyticGerms.ofAnalyticAt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← TauCeti.analyticGerms.ofAnalyticAt_add]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      (Eventually.of_forall fun y ↦ Finset.sum_insert ha)

/-- **Uniform Noetherian Stabilization for Tangential Derivatives**: on `[-1, 1]^N`, there is a
uniform order `K ≥ m₀` (`m₀ ∈ {0, 1}`) such that vanishing of all `tangWord h w F` of length
`m₀ ≤ |w| ≤ K` forces vanishing of `tangWord h w F` for EVERY word `w` of length `≥ m₀`. -/
theorem exists_tangWord_stabilize {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ)
    (F : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) (m₀ : ℕ) (hm₀ : m₀ ≤ 1) :
    ∃ K : ℕ, m₀ ≤ K ∧ ∀ z ∈ unitCube (P + (k + r)),
      (∀ w : List (Fin r), m₀ ≤ w.length → w.length ≤ K →
        evalExpPoly le_rfl (tangWord h w F) z = 0) →
      ∀ w : List (Fin r), m₀ ≤ w.length → evalExpPoly le_rfl (tangWord h w F) z = 0 := by
  let N := P + (k + r)
  have hlocal : ∀ z₀ ∈ unitCube N, ∃ (K₀ : ℕ) (U : Set (Fin N → ℝ)),
      m₀ ≤ K₀ ∧ IsOpen U ∧ z₀ ∈ U ∧
      ∀ z ∈ U, (∀ w : List (Fin r), m₀ ≤ w.length → w.length ≤ K₀ →
          evalExpPoly le_rfl (tangWord h w F) z = 0) →
        ∀ w : List (Fin r), m₀ ≤ w.length → evalExpPoly le_rfl (tangWord h w F) z = 0 := by
    intro z₀ _
    let _ : IsNoetherianRing (TauCeti.analyticGerms ℝ z₀) := isNoetherianRing_analyticGerms z₀
    let gGerm (w : List (Fin r)) : TauCeti.analyticGerms ℝ z₀ :=
      TauCeti.analyticGerms.ofAnalyticAt (evalExpPoly le_rfl (tangWord h w F))
        (analyticOnNhd_evalExpPoly le_rfl (tangWord h w F) z₀ (Set.mem_univ _))
    let I : ℕ → Ideal (TauCeti.analyticGerms ℝ z₀) := fun n ↦
      Ideal.span ((wordsBetween r m₀ (m₀ + n) : Set (List (Fin r))).image gGerm)
    have hI_mono : Monotone I := by
      intro a b hab
      refine Ideal.span_mono (Set.image_mono fun w hw ↦ ?_)
      rw [Finset.mem_coe, mem_wordsBetween_iff] at hw ⊢
      exact ⟨hw.1, hw.2.trans (Nat.add_le_add_left hab m₀)⟩
    obtain ⟨n₀, hn₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨I, hI_mono⟩
    let K₀ := m₀ + n₀
    let W₀ : Finset (List (Fin r)) := wordsBetween r m₀ K₀
    let W₁ : Finset (List (Fin r)) := wordsBetween r (K₀ + 1) (K₀ + 1)
    have hmem_span : ∀ w ∈ W₁,
        ∃ c : List (Fin r) → (Fin N → ℝ) → ℝ,
          (∀ u ∈ W₀, AnalyticAt ℝ (c u) z₀) ∧
          (∀ᶠ z in 𝓝 z₀, evalExpPoly le_rfl (tangWord h w F) z =
            ∑ u ∈ W₀, c u z * evalExpPoly le_rfl (tangWord h u F) z) := by
      intro w hw
      have hw_len : w.length = K₀ + 1 := by
        have := mem_wordsBetween_iff.mp hw; omega
      have hgw : gGerm w ∈ I (n₀ + 1) := by
        refine Ideal.subset_span ⟨w, ?_, rfl⟩
        rw [Finset.mem_coe, mem_wordsBetween_iff]; omega
      have hIeq : I (n₀ + 1) = I n₀ := (hn₀ (n₀ + 1) (Nat.le_succ n₀)).symm
      rw [hIeq] at hgw
      have hspan : I n₀ = Submodule.span (TauCeti.analyticGerms ℝ z₀)
          (gGerm '' (W₀ : Set (List (Fin r)))) := rfl
      rw [hspan, Submodule.mem_span_image_finset_iff_exists_fun] at hgw
      rcases hgw with ⟨γ, hγ⟩
      choose cf hcf_an hcf_eq using fun u : List (Fin r) ↦
        TauCeti.analyticGerms.exists_ofAnalyticAt (if hu : u ∈ W₀ then γ ⟨u, hu⟩ else 0)
      refine ⟨cf, fun u _ ↦ hcf_an u, ?_⟩
      have hsum_germ : TauCeti.analyticGerms.ofAnalyticAt
          (fun z ↦ ∑ u ∈ W₀, cf u z * evalExpPoly le_rfl (tangWord h u F) z)
          (Finset.analyticAt_fun_sum W₀ fun u _ ↦ (hcf_an u).mul
            (analyticOnNhd_evalExpPoly le_rfl (tangWord h u F) z₀ (Set.mem_univ _))) =
          gGerm w := by
        rw [← hγ, ofAnalyticAt_finset_sum z₀ W₀
          (fun u y ↦ cf u y * evalExpPoly le_rfl (tangWord h u F) y)
          (fun u ↦ (hcf_an u).mul (analyticOnNhd_evalExpPoly le_rfl _ z₀ (Set.mem_univ _)))]
        rw [← Finset.sum_attach W₀]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmul : TauCeti.analyticGerms.ofAnalyticAt
            (fun y ↦ cf u.val y * evalExpPoly le_rfl (tangWord h u.val F) y)
            ((hcf_an u.val).mul (analyticOnNhd_evalExpPoly le_rfl _ z₀ (Set.mem_univ _))) =
            TauCeti.analyticGerms.ofAnalyticAt (cf u.val) (hcf_an u.val) * gGerm u.val :=
          TauCeti.analyticGerms.ofAnalyticAt_mul (cf u.val) _ (hcf_an u.val) _
        rw [hmul, hcf_eq u.val]
        simp [u.property, smul_eq_mul]
      have hge := congrArg (fun φ : TauCeti.analyticGerms ℝ z₀ ↦ (φ : Filter.Germ (𝓝 z₀) ℝ))
        hsum_germ.symm
      rw [TauCeti.analyticGerms.coe_ofAnalyticAt, TauCeti.analyticGerms.coe_ofAnalyticAt] at hge
      exact Filter.Germ.coe_eq.mp hge
    choose cMat hcMat_an hcMat_ev using fun w : W₁ ↦ hmem_span w.val w.property
    have hU_ev : ∀ᶠ z in 𝓝 z₀, ∀ w : W₁,
        (∀ u ∈ W₀, AnalyticAt ℝ (cMat w u) z) ∧
        evalExpPoly le_rfl (tangWord h w.val F) z =
          ∑ u ∈ W₀, cMat w u z * evalExpPoly le_rfl (tangWord h u F) z := by
      refine ((Finset.eventually_all Finset.univ).mpr fun w _ ↦
        (hcMat_ev w).and ((Finset.eventually_all W₀).mpr fun u hu ↦
          (hcMat_an w u hu).eventually_analyticAt)).mono fun z hz w ↦ ?_
      exact ⟨(hz w (Finset.mem_univ w)).2, (hz w (Finset.mem_univ w)).1⟩
    rcases eventually_nhds_iff.mp hU_ev with ⟨U, hU_prop, hU_open, hz₀U⟩
    refine ⟨K₀, U, Nat.le_add_right m₀ n₀, hU_open, hz₀U, fun z hzU hvanish ↦ ?_⟩
    -- At `z ∈ U`, let `J_z` be the ideal in `analyticGerms ℝ z` generated by `W₀`.
    let gZ (w : List (Fin r)) : TauCeti.analyticGerms ℝ z :=
      TauCeti.analyticGerms.ofAnalyticAt (evalExpPoly le_rfl (tangWord h w F))
        (analyticOnNhd_evalExpPoly le_rfl (tangWord h w F) z (Set.mem_univ _))
    let Jz : Ideal (TauCeti.analyticGerms ℝ z) :=
      Ideal.span ((W₀ : Set (List (Fin r))).image gZ)
    -- Every `tangWord h w F` with `|w| ≥ m₀` lies in `Jz` at `z`.
    have hJz_closed : ∀ (j : Fin r) (w : List (Fin r)),
        gZ w ∈ Jz → gZ (j :: w) ∈ Jz := by
      intro j w hgw
      have hspan : Jz = Submodule.span (TauCeti.analyticGerms ℝ z)
          (gZ '' (W₀ : Set (List (Fin r)))) := rfl
      rw [hspan, Submodule.mem_span_image_finset_iff_exists_fun] at hgw
      rcases hgw with ⟨γ, hγ⟩
      choose α hα_an hα_eq using fun u : W₀ ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (γ u)
      have hfg_ev : evalExpPoly le_rfl (tangWord h w F) =ᶠ[𝓝 z]
          fun y ↦ ∑ u : W₀, α u y * evalExpPoly le_rfl (tangWord h u.val F) y := by
        have hsum_g : TauCeti.analyticGerms.ofAnalyticAt
            (fun y ↦ ∑ u : W₀, α u y * evalExpPoly le_rfl (tangWord h u.val F) y)
            (Finset.analyticAt_fun_sum Finset.univ fun u _ ↦ (hα_an u).mul
              (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))) = gZ w := by
          rw [← hγ, ofAnalyticAt_finset_sum z Finset.univ
            (fun u y ↦ α u y * evalExpPoly le_rfl (tangWord h u.val F) y)
            (fun u ↦ (hα_an u).mul (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _)))]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hmul : TauCeti.analyticGerms.ofAnalyticAt
              (fun y ↦ α u y * evalExpPoly le_rfl (tangWord h u.val F) y)
              ((hα_an u).mul (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))) =
              TauCeti.analyticGerms.ofAnalyticAt (α u) (hα_an u) * gZ u.val :=
            TauCeti.analyticGerms.ofAnalyticAt_mul (α u) _ (hα_an u) _
          rw [hmul, hα_eq u, smul_eq_mul]
        have hge := congrArg (fun φ : TauCeti.analyticGerms ℝ z ↦ (φ : Filter.Germ (𝓝 z) ℝ))
          hsum_g.symm
        rw [TauCeti.analyticGerms.coe_ofAnalyticAt, TauCeti.analyticGerms.coe_ofAnalyticAt] at hge
        exact Filter.Germ.coe_eq.mp hge
      have hD_ev := tangAnalyticDeriv_congr_eventuallyEq h j hfg_ev
      have hterm_ev : ∀ᶠ y in 𝓝 z,
          evalExpPoly le_rfl (tangWord h (j :: w) F) y =
            ∑ u : W₀, (tangAnalyticDeriv h j (α u) y * evalExpPoly le_rfl (tangWord h u.val F) y +
              α u y * evalExpPoly le_rfl (tangWord h (j :: u.val) F) y) := by
        have hall_α : ∀ᶠ y in 𝓝 z, ∀ u : W₀, DifferentiableAt ℝ (α u) y :=
          ((Finset.eventually_all Finset.univ).mpr fun u _ ↦
            (hα_an u).eventually_analyticAt.mono fun _ ha ↦ ha.differentiableAt).mono
            fun _ h u ↦ h u (Finset.mem_univ u)
        filter_upwards [hD_ev, hall_α] with y hy hαy
        rw [tangWord, ← tangAnalyticDeriv_evalExpPoly, hy]
        have hlin : ∀ s : Finset W₀,
            tangAnalyticDeriv h j
              (fun x ↦ ∑ u ∈ s, α u x * evalExpPoly le_rfl (tangWord h u.val F) x) y =
            ∑ u ∈ s, (tangAnalyticDeriv h j (α u) y * evalExpPoly le_rfl (tangWord h u.val F) y +
              α u y * evalExpPoly le_rfl (tangWord h (j :: u.val) F) y) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp [tangAnalyticDeriv, coordPartial]
          | insert a s ha ih =>
            have hadd_f : (fun x ↦ ∑ u ∈ insert a s,
                α u x * evalExpPoly le_rfl (tangWord h u.val F) x) =
                fun x ↦ α a x * evalExpPoly le_rfl (tangWord h a.val F) x +
                  ∑ u ∈ s, α u x * evalExpPoly le_rfl (tangWord h u.val F) x :=
              funext fun x ↦ Finset.sum_insert ha
            have ha_d : DifferentiableAt ℝ
                (fun x ↦ α a x * evalExpPoly le_rfl (tangWord h a.val F) x) y :=
              (hαy a).mul (analyticOnNhd_evalExpPoly le_rfl _ y (Set.mem_univ _)).differentiableAt
            have hs_d : DifferentiableAt ℝ
                (fun x ↦ ∑ u ∈ s, α u x * evalExpPoly le_rfl (tangWord h u.val F) x) y :=
              DifferentiableAt.fun_sum fun u _ ↦ (hαy u).mul
                (analyticOnNhd_evalExpPoly le_rfl _ y (Set.mem_univ _)).differentiableAt
            rw [hadd_f, tangAnalyticDeriv_add h j ha_d hs_d, ih, Finset.sum_insert ha,
              tangAnalyticDeriv_mul h j (hαy a)
                (analyticOnNhd_evalExpPoly le_rfl _ y (Set.mem_univ _)).differentiableAt,
              tangAnalyticDeriv_evalExpPoly]
            simp only [tangWord]
            ring
        exact hlin Finset.univ
      have hju_in : ∀ u : W₀, gZ (j :: u.val) ∈ Jz := by
        intro u
        have hu_len := mem_wordsBetween_iff.mp u.property
        by_cases hlt : u.val.length < K₀
        · refine Ideal.subset_span ⟨j :: u.val, ?_, rfl⟩
          rw [Finset.mem_coe, mem_wordsBetween_iff]; simp; omega
        · have heqK : (j :: u.val).length = K₀ + 1 := by simp; omega
          have hmemW₁ : j :: u.val ∈ W₁ := mem_wordsBetween_iff.mpr ⟨by omega, by omega⟩
          let w₁ : W₁ := ⟨j :: u.val, hmemW₁⟩
          have hev_z : evalExpPoly le_rfl (tangWord h (j :: u.val) F) =ᶠ[𝓝 z]
              fun y ↦ ∑ v ∈ W₀, cMat w₁ v y * evalExpPoly le_rfl (tangWord h v F) y :=
            Filter.eventually_of_mem (hU_open.mem_nhds hzU) fun y hy ↦ (hU_prop y hy w₁).2
          have hc_an_z : ∀ v ∈ W₀, AnalyticAt ℝ (cMat w₁ v) z := (hU_prop z hzU w₁).1
          have hg_eq : gZ (j :: u.val) =
              ∑ v ∈ W₀.attach, TauCeti.analyticGerms.ofAnalyticAt (cMat w₁ v.val)
                (hc_an_z v.val v.property) * gZ v.val := by
            have h1 : gZ (j :: u.val) = TauCeti.analyticGerms.ofAnalyticAt
                (fun y ↦ ∑ v ∈ W₀.attach, cMat w₁ v.val y * evalExpPoly le_rfl
                    (tangWord h v.val F) y)
                (Finset.analyticAt_fun_sum W₀.attach fun v _ ↦ (hc_an_z v.val v.property).mul
                  (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))) := by
              refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
              filter_upwards [hev_z] with y hy
              rw [hy, ← Finset.sum_attach W₀]
            rw [h1, ofAnalyticAt_finset_sum z W₀.attach
              (fun v y ↦ cMat w₁ v.val y * evalExpPoly le_rfl (tangWord h v.val F) y)
              (fun v ↦ (hc_an_z v.val v.property).mul
                (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _)))]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            exact TauCeti.analyticGerms.ofAnalyticAt_mul (cMat w₁ v.val) _
                (hc_an_z v.val v.property) _
          rw [hg_eq]
          exact Jz.sum_mem fun v _ ↦ Jz.mul_mem_left _ (Ideal.subset_span ⟨v.val, v.property, rfl⟩)
      have hg_jw : gZ (j :: w) =
          ∑ u : W₀,
            (TauCeti.analyticGerms.ofAnalyticAt (tangAnalyticDeriv h j (α u))
                (analyticAt_tangAnalyticDeriv h j (hα_an u)) * gZ u.val +
              TauCeti.analyticGerms.ofAnalyticAt (α u) (hα_an u) * gZ (j :: u.val)) := by
        have h1 : gZ (j :: w) = TauCeti.analyticGerms.ofAnalyticAt
            (fun y ↦ ∑ u : W₀,
              (tangAnalyticDeriv h j (α u) y * evalExpPoly le_rfl (tangWord h u.val F) y +
                α u y * evalExpPoly le_rfl (tangWord h (j :: u.val) F) y))
            (Finset.analyticAt_fun_sum Finset.univ fun u _ ↦
              ((analyticAt_tangAnalyticDeriv h j (hα_an u)).mul
                (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))).add
              ((hα_an u).mul (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _)))) :=
          TauCeti.analyticGerms.ofAnalyticAt_congr hterm_ev
        rw [h1, ofAnalyticAt_finset_sum z Finset.univ
          (fun u y ↦ tangAnalyticDeriv h j (α u) y * evalExpPoly le_rfl (tangWord h u.val F) y +
            α u y * evalExpPoly le_rfl (tangWord h (j :: u.val) F) y)
          (fun u ↦
            ((analyticAt_tangAnalyticDeriv h j (hα_an u)).mul
              (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))).add
            ((hα_an u).mul (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))))]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hadd := TauCeti.analyticGerms.ofAnalyticAt_add
          (fun y ↦ tangAnalyticDeriv h j (α u) y * evalExpPoly le_rfl (tangWord h u.val F) y)
          (fun y ↦ α u y * evalExpPoly le_rfl (tangWord h (j :: u.val) F) y)
          ((analyticAt_tangAnalyticDeriv h j (hα_an u)).mul
            (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _)))
          ((hα_an u).mul (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _)))
        have hm1 := TauCeti.analyticGerms.ofAnalyticAt_mul (tangAnalyticDeriv h j (α u))
          (evalExpPoly le_rfl (tangWord h u.val F))
          (analyticAt_tangAnalyticDeriv h j (hα_an u))
          (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))
        have hm2 := TauCeti.analyticGerms.ofAnalyticAt_mul (α u)
          (evalExpPoly le_rfl (tangWord h (j :: u.val) F))
          (hα_an u)
          (analyticOnNhd_evalExpPoly le_rfl _ z (Set.mem_univ _))
        exact hadd.trans (congrArg₂ (· + ·) hm1 hm2)
      rw [hg_jw]
      exact Jz.sum_mem fun u _ ↦ Jz.add_mem
        (Jz.mul_mem_left _ (Ideal.subset_span ⟨u.val, u.property, rfl⟩))
        (Jz.mul_mem_left _ (hju_in u))
    have hall_in : ∀ w : List (Fin r), m₀ ≤ w.length → gZ w ∈ Jz := by
      intro w hw
      induction w with
      | nil =>
        refine Ideal.subset_span ⟨[], ?_, rfl⟩
        rw [Finset.mem_coe, mem_wordsBetween_iff]; simp only [List.length_nil] at hw ⊢; omega
      | cons j w ih =>
        by_cases hlen : m₀ ≤ w.length
        · exact hJz_closed j w (ih hlen)
        · have hw0 : w.length = 0 := by omega
          refine Ideal.subset_span ⟨j :: w, ?_, rfl⟩
          rw [Finset.mem_coe, mem_wordsBetween_iff]; simp; omega
    intro w hw
    have hmem := hall_in w hw
    have heval0 : ∀ φ ∈ Jz, analyticGermEval z φ = 0 := by
      intro φ hφ
      refine Submodule.span_induction ?_ (map_zero _)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hφ
      rintro _ ⟨u, hu, rfl⟩
      rw [analyticGermEval_ofAnalyticAt]
      have hu_len := mem_wordsBetween_iff.mp hu
      exact hvanish u hu_len.1 hu_len.2
    simpa [gZ, analyticGermEval_ofAnalyticAt] using heval0 (gZ w) hmem
  choose Kloc Uloc hKloc_ge hUloc_open hz_in hUloc_prop using
    fun z : unitCube N ↦ hlocal z.val z.property
  have hcov : unitCube N ⊆ ⋃ z : unitCube N, Uloc z :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hz_in ⟨x, hx⟩⟩
  have hcomp_cube : IsCompact (unitCube N) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨t, ht⟩ := hcomp_cube.elim_finite_subcover Uloc hUloc_open hcov
  refine ⟨max m₀ (t.sup Kloc), le_max_left _ _, fun z hz hvanish w hw ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hz) with ⟨z₀, hz₀t, hzU⟩
  refine hUloc_prop z₀ z hzU (fun u hu1 hu2 ↦ hvanish u hu1 ?_) w hw
  exact hu2.trans ((Finset.le_sup hz₀t).trans (le_max_right _ _))

/-- Evaluation of `evalExpPoly` along `(p, u, v)` split into `(v, u)` for the IFT. -/
private noncomputable def evalUV {P k r : ℕ} (p : Fin P → ℝ) (Q : ExpPoly (P + (k + r)))
    (vu : (Fin r → ℝ) × (Fin k → ℝ)) : ℝ :=
  evalExpPoly le_rfl Q (Fin.append p (Fin.append vu.2 vu.1))

private lemma analyticAt_evalUV {P k r : ℕ} (p : Fin P → ℝ) (Q : ExpPoly (P + (k + r)))
    (vu : (Fin r → ℝ) × (Fin k → ℝ)) : AnalyticAt ℝ (evalUV p Q) vu := by
  let L : (Fin r → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin (P + (k + r)) → ℝ) :=
    ContinuousLinearMap.pi fun idx ↦
      Fin.addCases (fun _ ↦ 0)
        (Fin.addCases
          (fun c ↦ (ContinuousLinearMap.proj (R := ℝ) c).comp (ContinuousLinearMap.snd ℝ _ _))
          (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) idx
  let c0 : Fin (P + (k + r)) → ℝ := Fin.append p 0
  have heq : evalUV p Q = fun vu' ↦ evalExpPoly le_rfl Q (c0 + L vu') := by
    funext vu'
    dsimp only [evalUV]; congr 1; ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
    · simp [c0, L]
    · refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) t <;> simp [c0, L]
  rw [heq]
  exact (analyticOnNhd_evalExpPoly le_rfl Q _ (Set.mem_univ _)).comp
    (analyticAt_const.add (L.analyticAt vu))

private lemma hasFDerivAt_evalUV {P k r : ℕ} (p : Fin P → ℝ) (Q : ExpPoly (P + (k + r)))
    (vu : (Fin r → ℝ) × (Fin k → ℝ)) :
    HasFDerivAt (evalUV p Q)
      ((∑ j : Fin r, evalUV p (partialExpPoly (vIdx P k r j) Q) vu •
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (∑ c : Fin k, evalUV p (partialExpPoly (uIdx P k r c) Q) vu •
          ((ContinuousLinearMap.proj (R := ℝ) c).comp (ContinuousLinearMap.snd ℝ _ _)))) vu := by
  let L : (Fin r → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin (P + (k + r)) → ℝ) :=
    ContinuousLinearMap.pi fun idx ↦
      Fin.addCases (fun _ ↦ 0)
        (Fin.addCases
          (fun c ↦ (ContinuousLinearMap.proj (R := ℝ) c).comp (ContinuousLinearMap.snd ℝ _ _))
          (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) idx
  let c0 : Fin (P + (k + r)) → ℝ := Fin.append p 0
  have heq : evalUV p Q = fun vu' ↦ evalExpPoly le_rfl Q (c0 + L vu') := by
    funext vu'
    dsimp only [evalUV]; congr 1; ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
    · simp [c0, L]
    · refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) t <;> simp [c0, L]
  rw [heq]
  have haff : HasFDerivAt (fun vu' ↦ c0 + L vu') L vu := by
    simpa using (hasFDerivAt_const c0 vu).add L.hasFDerivAt
  have hcomp := (hasFDerivAt_evalExpPoly le_rfl Q (c0 + L vu)).comp vu haff
  have hc0L : c0 + L vu = Fin.append p (Fin.append vu.2 vu.1) := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
    · simp [c0, L]
    · refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) t <;> simp [c0, L]
  have hderiv :
      (∑ j : Fin r, evalUV p (partialExpPoly (vIdx P k r j) Q) vu •
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (∑ c : Fin k, evalUV p (partialExpPoly (uIdx P k r c) Q) vu •
          ((ContinuousLinearMap.proj (R := ℝ) c).comp (ContinuousLinearMap.snd ℝ _ _))) =
      (∑ i : Fin (P + (k + r)),
          evalExpPoly le_rfl (partialExpPoly i Q) (c0 + L vu) •
            ContinuousLinearMap.proj (R := ℝ) i).comp L := by
    apply ContinuousLinearMap.ext
    rintro ⟨dv, du⟩
    simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hc0L, Fin.sum_univ_add, Fin.sum_univ_add]
    have hP0 : ∑ i : Fin P, evalExpPoly le_rfl (partialExpPoly (Fin.castAdd (k + r) i) Q)
        (Fin.append p (Fin.append vu.2 vu.1)) * (L (dv, du) (Fin.castAdd (k + r) i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [L]
    rw [hP0, zero_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun c _ ↦ ?_; simp [L, evalUV, uIdx]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [L, evalUV, vIdx]
  rw [hderiv]
  exact hcomp

/-- **Analytic IFT Chart with Exact Tangential Derivative Identity**: at any point `(p, u₀, v₀)`
where `h = 0` and `uJacDet h ≠ 0`, there is a real-analytic map `φ : (Fin r → ℝ) → Fin k → ℝ`
with `φ v₀ = u₀`, `h(p, φ v, v) = 0` near `v₀`, and `tangWord h w F` matching `scaledWordDeriv`
along `v ↦ (p, φ v, v)`. -/
private theorem exists_ift_chart_evalExpPoly_raw {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (p : Fin P → ℝ) (u₀ : Fin k → ℝ) (v₀ : Fin r → ℝ)
    (hh0 : ∀ i : Fin k, evalExpPoly le_rfl (h i) (Fin.append p (Fin.append u₀ v₀)) = 0)
    (hdet : evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append u₀ v₀)) ≠ 0) :
    ∃ φ : (Fin r → ℝ) → (Fin k → ℝ),
      AnalyticAt ℝ φ v₀ ∧ φ v₀ = u₀ ∧
      (∀ᶠ v in 𝓝 v₀, ∀ i : Fin k,
        evalExpPoly le_rfl (h i) (Fin.append p (Fin.append (φ v) v)) = 0) ∧
      (∀ (F : ExpPoly (P + (k + r))) (w : List (Fin r)),
        ∀ᶠ v in 𝓝 v₀,
          evalExpPoly le_rfl (tangWord h w F) (Fin.append p (Fin.append (φ v) v)) =
            scaledWordDeriv
              (fun v' ↦ evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append (φ v') v'))) w
              (fun v' ↦ evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v') v'))) v) := by
  let H : (Fin r → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) := fun vu i ↦ evalUV p (h i) vu
  have hH_an : AnalyticAt ℝ H (v₀, u₀) := AnalyticAt.pi fun i ↦ analyticAt_evalUV p (h i) _
  let df_i : Fin k → ((Fin r → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ := fun i ↦
    (∑ j : Fin r, evalUV p (partialExpPoly (vIdx P k r j) (h i)) (v₀, u₀) •
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
      (∑ c : Fin k, evalUV p (partialExpPoly (uIdx P k r c) (h i)) (v₀, u₀) •
        ((ContinuousLinearMap.proj (R := ℝ) c).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hH_fd : HasFDerivAt H (ContinuousLinearMap.pi df_i) (v₀, u₀) :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_evalUV p (h i) (v₀, u₀)
  have hH_sfd : HasStrictFDerivAt H (ContinuousLinearMap.pi df_i) (v₀, u₀) := by
    have hs := hH_an.hasStrictFDerivAt
    rwa [hH_fd.fderiv] at hs
  let Jmat : Matrix (Fin k) (Fin k) ℝ :=
    fun i c ↦ evalExpPoly le_rfl (partialExpPoly (uIdx P k r c) (h i))
      (Fin.append p (Fin.append u₀ v₀))
  have hJmat_det : Jmat.det ≠ 0 := by
    have heq : Jmat.det = evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append u₀ v₀)) := by
      let M : Matrix (Fin k) (Fin k) (ExpPoly (P + (k + r))) :=
        fun i c ↦ partialExpPoly (uIdx P k r c) (h i)
      change Jmat.det = MvPolynomial.eval _ M.det
      rw [RingHom.map_det]
      congr 1
    rwa [heq]
  have hJmat_unit : IsUnit Jmat.det := isUnit_iff_ne_zero.mpr hJmat_det
  let eLin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Jmat) (Matrix.toLin' Jmat⁻¹)
      (LinearMap.ext fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Jmat hJmat_unit])
      (LinearMap.ext fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Jmat hJmat_unit])
  let eCLM : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) := eLin.toContinuousLinearEquiv
  have hinr_eq : ContinuousLinearMap.pi df_i ∘L ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin k → ℝ) =
      (eCLM : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
    ext du i
    simp [df_i, eCLM, eLin, evalUV]
    simp [Matrix.mulVec, dotProduct, Jmat]
  have hinv : (ContinuousLinearMap.pi df_i ∘L
      ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin k → ℝ)).IsInvertible :=
    ⟨eCLM, hinr_eq.symm⟩
  let φ : (Fin r → ℝ) → (Fin k → ℝ) := hH_sfd.implicitFunctionOfProdDomain hinv
  have hφ_an : AnalyticAt ℝ φ v₀ := hH_sfd.analyticAt_implicitFunctionOfProdDomain hinv hH_an
  have hφ0 : φ v₀ = u₀ := eq_of_tendsto_nhds (hH_sfd.tendsto_implicitFunctionOfProdDomain hinv)
  have hφ_eq : ∀ᶠ v in 𝓝 v₀, ∀ i : Fin k,
      evalExpPoly le_rfl (h i) (Fin.append p (Fin.append (φ v) v)) = 0 := by
    filter_upwards [hH_sfd.eventually_apply_implicitFunctionOfProdDomain hinv] with v hv i
    have hv' : H (v, φ v) = H (v₀, u₀) := hv
    have := congrFun hv' i
    simpa [H, evalUV, hh0 i] using this
  have hchart_step : ∀ (F : ExpPoly (P + (k + r))) (j : Fin r),
      ∀ᶠ v in 𝓝 v₀,
        evalExpPoly le_rfl (tangOp h j F) (Fin.append p (Fin.append (φ v) v)) =
          evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append (φ v) v)) *
            coordPartial j (fun v' ↦ evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v') v')))
              v := by
    intro F j
    have hH_const : ∀ i : Fin k,
        (fun v' ↦ evalExpPoly le_rfl (h i) (Fin.append p (Fin.append (φ v') v'))) =ᶠ[𝓝 v₀]
          fun _ ↦ (0 : ℝ) := fun i ↦ hφ_eq.mono fun v hv ↦ hv i
    have hH_part0 : ∀ i : Fin k,
        ∀ᶠ v in 𝓝 v₀,
          coordPartial j
            (fun v' ↦ evalExpPoly le_rfl (h i) (Fin.append p (Fin.append (φ v') v'))) v = 0 := by
      intro i
      filter_upwards [coordPartial_congr_eventuallyEq j (hH_const i)] with v hv
      simpa [coordPartial] using hv
    have hall_part0 : ∀ᶠ v in 𝓝 v₀, ∀ i : Fin k,
        coordPartial j
          (fun v' ↦ evalExpPoly le_rfl (h i) (Fin.append p (Fin.append (φ v') v'))) v = 0 :=
      ((Finset.eventually_all Finset.univ).mpr fun i _ ↦ hH_part0 i).mono fun _ h i ↦
        h i (Finset.mem_univ i)
    filter_upwards [hall_part0, hφ_an.eventually_analyticAt] with v hv0 hφv
    have hchain : ∀ Q : ExpPoly (P + (k + r)),
        coordPartial j
          (fun v' ↦ evalExpPoly le_rfl Q (Fin.append p (Fin.append (φ v') v'))) v =
        (∑ c : Fin k, evalExpPoly le_rfl (partialExpPoly (uIdx P k r c) Q)
            (Fin.append p (Fin.append (φ v) v)) * coordPartial j (fun v' ↦ φ v' c) v) +
          evalExpPoly le_rfl (partialExpPoly (vIdx P k r j) Q)
            (Fin.append p (Fin.append (φ v) v)) := by
      intro Q
      have hpair : HasFDerivAt (fun v' ↦ (v', φ v'))
          ((ContinuousLinearMap.id ℝ (Fin r → ℝ)).prod (fderiv ℝ φ v)) v :=
        (hasFDerivAt_id v).prodMk hφv.differentiableAt.hasFDerivAt
      have hfd := (hasFDerivAt_evalUV p Q (v, φ v)).comp v hpair
      have hφc : ∀ c : Fin k, fderiv ℝ φ v (Pi.single j 1) c =
          coordPartial j (fun v' ↦ φ v' c) v := fun c ↦ by
        have hp_c := (ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp v
          hφv.differentiableAt.hasFDerivAt
        have heq_f : ((ContinuousLinearMap.proj (R := ℝ) c : (Fin k → ℝ) → ℝ) ∘ φ) =
            fun v' ↦ φ v' c := rfl
        rw [heq_f] at hp_c
        simpa [coordPartial] using congrArg (fun L ↦ L (Pi.single j 1)) hp_c.fderiv.symm
      have heq_q : (fun v' ↦ evalExpPoly le_rfl Q (Fin.append p (Fin.append (φ v') v'))) =
          evalUV p Q ∘ (fun v' ↦ (v', φ v')) := rfl
      rw [coordPartial, heq_q, hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, evalUV, hφc]
      ring
    -- Evaluate `tangOp h j F` as determinant of a `(k + 1) × (k + 1)` real matrix `M`,
    -- multiply on the right by unit-upper-triangular `U` to zero out top-right column.
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun a b ↦ evalExpPoly le_rfl
        (tangRowMat h j (fun b' ↦ partialExpPoly (
            Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b') F) a b)
        (Fin.append p (Fin.append (φ v) v))
    have hM_det : M.det =
        evalExpPoly le_rfl (tangOp h j F) (Fin.append p (Fin.append (φ v) v)) := by
      rw [tangOp, evalExpPoly_def, RingHom.map_det]; rfl
    let wcol : Fin k → ℝ := fun c ↦ coordPartial j (fun v' ↦ φ v' c) v
    let Wmat : Matrix (Fin k) (Fin 1) ℝ := fun c _ ↦ wcol c
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let Ublk : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 Wmat 0 1
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.reindex e e Ublk
    have hU_det : U.det = 1 := by
      dsimp only [U, Ublk]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
        mul_one]
    have hMU_det : (M * U).det = evalExpPoly le_rfl (uJacDet h)
        (Fin.append p (Fin.append (φ v) v)) *
        coordPartial j (fun v' ↦ evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v') v'))) v := by
      rw [← Matrix.det_reindex_self e.symm (M * U)]
      let A : Matrix (Fin k) (Fin k) ℝ :=
        fun i c ↦ evalExpPoly le_rfl (partialExpPoly (uIdx P k r c) (h i))
          (Fin.append p (Fin.append (φ v) v))
      let C : Matrix (Fin 1) (Fin k) ℝ :=
        fun _ c ↦ evalExpPoly le_rfl (partialExpPoly (uIdx P k r c) F)
          (Fin.append p (Fin.append (φ v) v))
      let D : Matrix (Fin 1) (Fin 1) ℝ :=
        fun _ _ ↦ coordPartial j
          (fun v' ↦ evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v') v'))) v
      have he_inl : ∀ i : Fin k, e (Sum.inl i) = i.castSucc := fun _ ↦ rfl
      have he_inr : e (Sum.inr 0) = Fin.last k := by ext; simp [e]
      have hsym_cs : ∀ c : Fin k, e.symm c.castSucc = Sum.inl c := fun c ↦ by
        rw [← he_inl c, Equiv.symm_apply_apply]
      have hsym_last : e.symm (Fin.last k) = Sum.inr 0 := by
        rw [← he_inr, Equiv.symm_apply_apply]
      have hblk : Matrix.reindex e.symm e.symm (M * U) = Matrix.fromBlocks A 0 C D := by
        apply Matrix.ext; intro a b
        rcases a with i | i <;> rcases b with c | c
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, U, he_inl]
          rw [Fin.sum_univ_castSucc, hsym_last, hsym_cs]
          simp only [Ublk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, add_zero]
          refine (Finset.sum_eq_single c (fun b' _ hne ↦ ?_)
            (fun hc ↦ absurd (Finset.mem_univ c) hc)).trans ?_
          · rw [hsym_cs b']; simp [Matrix.fromBlocks_apply₁₁, hne]
          · rw [hsym_cs c]; simp [Matrix.fromBlocks_apply₁₁, M, tangRowMat, A]
        · have hc0 : c = 0 := Subsingleton.elim c 0; subst hc0
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.mul_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, U, he_inl,
            Equiv.symm_apply_apply]
          rw [Fin.sum_univ_castSucc, hsym_last]
          have hsum_c : ∑ b' : Fin k, M i.castSucc b'.castSucc *
              Ublk (e.symm b'.castSucc) (Sum.inr 0) =
              ∑ b' : Fin k, evalExpPoly le_rfl (partialExpPoly (uIdx P k r b') (h i))
                (Fin.append p (Fin.append (φ v) v)) * wcol b' := by
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            rw [hsym_cs b']; dsimp only [Ublk]; rw [Matrix.fromBlocks_apply₁₂]
            simp [Wmat, M, tangRowMat]
          rw [hsum_c]
          simp only [Ublk, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one, M, tangRowMat,
            Fin.lastCases_castSucc, Fin.snoc_last]
          rw [← hchain (h i), hv0 i]
        · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.mul_apply, Matrix.fromBlocks_apply₂₁, U, he_inl, he_inr]
          rw [Fin.sum_univ_castSucc, hsym_last, hsym_cs]
          simp only [Ublk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, add_zero]
          refine (Finset.sum_eq_single c (fun b' _ hne ↦ ?_)
            (fun hc ↦ absurd (Finset.mem_univ c) hc)).trans ?_
          · rw [hsym_cs b']; simp [Matrix.fromBlocks_apply₁₁, hne]
          · rw [hsym_cs c]; simp [Matrix.fromBlocks_apply₁₁, M, tangRowMat, C]
        · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
          have hc0 : c = 0 := Subsingleton.elim c 0; subst hc0
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.mul_apply, Matrix.fromBlocks_apply₂₂, U, he_inr]
          rw [Fin.sum_univ_castSucc, hsym_last]
          have hsum_c : ∑ b' : Fin k, M (Fin.last k) b'.castSucc *
              Ublk (e.symm b'.castSucc) (Sum.inr 0) =
              ∑ b' : Fin k, evalExpPoly le_rfl (partialExpPoly (uIdx P k r b') F)
                (Fin.append p (Fin.append (φ v) v)) * wcol b' := by
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            rw [hsym_cs b']; dsimp only [Ublk]; rw [Matrix.fromBlocks_apply₁₂]
            simp [Wmat, M, tangRowMat]
          rw [hsum_c]
          simp only [Ublk, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one, M, tangRowMat,
            Fin.lastCases_last, Fin.snoc_last, D]
          rw [← hchain F]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique D]
      congr 1
      let M_poly : Matrix (Fin k) (Fin k) (ExpPoly (P + (k + r))) :=
        fun i c ↦ partialExpPoly (uIdx P k r c) (h i)
      change A.det = MvPolynomial.eval _ M_poly.det
      rw [RingHom.map_det]; rfl
    rw [← hM_det, ← mul_one M.det, ← hU_det, ← Matrix.det_mul, hMU_det]
  refine ⟨φ, hφ_an, hφ0, hφ_eq, fun F w ↦ ?_⟩
  induction w with
  | nil => exact Eventually.of_forall fun v ↦ rfl
  | cons j w ih =>
    have hstep := hchart_step (tangWord h w F) j
    have hpart := coordPartial_congr_eventuallyEq j ih
    filter_upwards [hstep, hpart] with v hv hvp
    rw [tangWord, hv, scaledWordDeriv, hvp]

/-- Analyticity of an exponential polynomial composed with a real-analytic implicit chart. -/
lemma analyticAt_evalExpPoly_chart {P k r : ℕ}
    (Q : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ)
    (p : Fin P → ℝ) {v₀ : Fin r → ℝ} {φ : (Fin r → ℝ) → (Fin k → ℝ)}
    (hφ_an : AnalyticAt ℝ φ v₀) :
    AnalyticAt ℝ (fun v' ↦ evalExpPoly le_rfl Q (Fin.append p (Fin.append (φ v') v'))) v₀ :=
  (analyticAt_evalUV p Q (v₀, φ v₀)).comp (f := fun v' ↦ (v', φ v')) (g := evalUV p Q)
    (analyticAt_id.prod hφ_an)

private lemma eventually_eval_eq_zero_of_tangWord_eq_zero {P k r : ℕ}
    {h : Fin k → ExpPoly (P + (k + r))} {p : Fin P → ℝ} {u₀ : Fin k → ℝ} {v₀ : Fin r → ℝ}
    {φ : (Fin r → ℝ) → (Fin k → ℝ)} (hφ_an : AnalyticAt ℝ φ v₀) (hφ0 : φ v₀ = u₀)
    (hdet : evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append u₀ v₀)) ≠ 0)
    (F : ExpPoly (P + (k + r)))
    (hchart : ∀ w : List (Fin r), ∀ᶠ v in 𝓝 v₀,
      evalExpPoly le_rfl (tangWord h w F) (Fin.append p (Fin.append (φ v) v)) =
        scaledWordDeriv
          (fun v' ↦ evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append (φ v') v'))) w
          (fun v' ↦ evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v') v'))) v)
    (hvanish : ∀ w : List (Fin r),
      evalExpPoly le_rfl (tangWord h w F) (Fin.append p (Fin.append u₀ v₀)) = 0) :
    ∀ᶠ v in 𝓝 v₀, evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v) v)) = 0 := by
  have hδ_an := analyticAt_evalExpPoly_chart (uJacDet h) p hφ_an
  have hg_an := analyticAt_evalExpPoly_chart F p hφ_an
  refine eventuallyEq_zero_of_scaledWordDeriv_eq_zero hδ_an (by simpa [hφ0] using hdet) hg_an ?_
  intro w
  have hv0 := (hchart w).self_of_nhds
  rw [hφ0, hvanish w] at hv0
  exact hv0.symm

private lemma eventually_eval_eq_const_of_tangWord_eq_zero {P k r : ℕ}
    {h : Fin k → ExpPoly (P + (k + r))} {p : Fin P → ℝ} {u₀ : Fin k → ℝ} {v₀ : Fin r → ℝ}
    {φ : (Fin r → ℝ) → (Fin k → ℝ)} (hφ_an : AnalyticAt ℝ φ v₀) (hφ0 : φ v₀ = u₀)
    (hdet : evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append u₀ v₀)) ≠ 0)
    (G : ExpPoly (P + (k + r)))
    (hchart : ∀ w : List (Fin r), ∀ᶠ v in 𝓝 v₀,
      evalExpPoly le_rfl (tangWord h w G) (Fin.append p (Fin.append (φ v) v)) =
        scaledWordDeriv
          (fun v' ↦ evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append (φ v') v'))) w
          (fun v' ↦ evalExpPoly le_rfl G (Fin.append p (Fin.append (φ v') v'))) v)
    (hvanish : ∀ w : List (Fin r), w ≠ [] →
      evalExpPoly le_rfl (tangWord h w G) (Fin.append p (Fin.append u₀ v₀)) = 0) :
    ∀ᶠ v in 𝓝 v₀,
      evalExpPoly le_rfl G (Fin.append p (Fin.append (φ v) v)) =
        evalExpPoly le_rfl G (Fin.append p (Fin.append u₀ v₀)) := by
  have hδ_an := analyticAt_evalExpPoly_chart (uJacDet h) p hφ_an
  have hg_an := analyticAt_evalExpPoly_chart G p hφ_an
  have hconst := eventuallyEq_const_of_scaledWordDeriv_eq_zero hδ_an (by simpa [hφ0] using hdet)
    hg_an fun w hw ↦ by
      have hv0 := (hchart w).self_of_nhds
      rw [hφ0, hvanish w hw] at hv0
      exact hv0.symm
  exact hconst.mono fun _ hv ↦ by simpa [hφ0] using hv

/-- **Analytic IFT Chart with Tangential Propagation**: at any point `(p, u₀, v₀)` where
`h = 0` and `uJacDet h ≠ 0`, there is a real-analytic implicit map `φ : (Fin r → ℝ) → Fin k → ℝ`
with `φ v₀ = u₀`, `h(p, φ v, v) = 0` near `v₀`, and exact propagation of tangential vanishing,
tangential constancy, and stationary-point derivatives. -/
theorem exists_ift_chart_evalExpPoly {P k r : ℕ}
    (h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ)
    (p : Fin P → ℝ) (u₀ : Fin k → ℝ) (v₀ : Fin r → ℝ)
    (hh0 : ∀ i : Fin k, evalExpPoly le_rfl (h i) (Fin.append p (Fin.append u₀ v₀)) = 0)
    (hdet : evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append u₀ v₀)) ≠ 0) :
    ∃ φ : (Fin r → ℝ) → (Fin k → ℝ),
      AnalyticAt ℝ φ v₀ ∧ φ v₀ = u₀ ∧
      (∀ᶠ v in 𝓝 v₀, ∀ i : Fin k,
        evalExpPoly le_rfl (h i) (Fin.append p (Fin.append (φ v) v)) = 0) ∧
      (∀ F : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ,
        (∀ w : List (Fin r),
          evalExpPoly le_rfl (tangWord h w F) (Fin.append p (Fin.append u₀ v₀)) = 0) →
        ∀ w : List (Fin r), ∀ᶠ v in 𝓝 v₀,
          evalExpPoly le_rfl (tangWord h w F) (Fin.append p (Fin.append (φ v) v)) = 0) ∧
      (∀ G : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ,
        (∀ w : List (Fin r), w ≠ [] →
          evalExpPoly le_rfl (tangWord h w G) (Fin.append p (Fin.append u₀ v₀)) = 0) →
        (∀ᶠ v in 𝓝 v₀,
          evalExpPoly le_rfl G (Fin.append p (Fin.append (φ v) v)) =
            evalExpPoly le_rfl G (Fin.append p (Fin.append u₀ v₀))) ∧
        (∀ w : List (Fin r), 1 ≤ w.length → ∀ᶠ v in 𝓝 v₀,
          evalExpPoly le_rfl (tangWord h w G) (Fin.append p (Fin.append (φ v) v)) = 0)) ∧
      (∀ (G : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ) (j : Fin r),
        fderiv ℝ (fun v' ↦ evalExpPoly le_rfl G (Fin.append p (Fin.append (φ v') v'))) v₀ = 0 →
        evalExpPoly le_rfl (tangOp h j G) (Fin.append p (Fin.append u₀ v₀)) = 0) := by
  obtain ⟨φ, hφ_an, hφ0, hφ_h, hφ_tang⟩ :=
    exists_ift_chart_evalExpPoly_raw h p u₀ v₀ hh0 hdet
  refine ⟨φ, hφ_an, hφ0, hφ_h, ?_, ?_, ?_⟩
  · intro F hvan w
    have hF0 : ∀ᶠ v in 𝓝 v₀,
        evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v) v)) = 0 :=
      eventually_eval_eq_zero_of_tangWord_eq_zero hφ_an hφ0 hdet F (hφ_tang F) hvan
    have hsc0 : ∀ w' : List (Fin r),
        scaledWordDeriv
          (fun v' ↦ evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append (φ v') v'))) w'
          (fun v' ↦ evalExpPoly le_rfl F (Fin.append p (Fin.append (φ v') v'))) =ᶠ[𝓝 v₀] 0 := by
      intro w'
      induction w' with
      | nil => exact hF0
      | cons j₁ w'' ih =>
        filter_upwards [coordPartial_congr_eventuallyEq j₁ ih] with v hv
        rw [scaledWordDeriv]; dsimp only; rw [hv]; simp [coordPartial]
    filter_upwards [hφ_tang F w, hsc0 w] with v hv1 hv2
    rw [hv1, hv2]; rfl
  · intro G hvan
    have hG_const : ∀ᶠ v in 𝓝 v₀,
        evalExpPoly le_rfl G (Fin.append p (Fin.append (φ v) v)) =
          evalExpPoly le_rfl G (Fin.append p (Fin.append u₀ v₀)) :=
      eventually_eval_eq_const_of_tangWord_eq_zero hφ_an hφ0 hdet G (hφ_tang G) hvan
    refine ⟨hG_const, fun w hw ↦ ?_⟩
    have hsc0 : ∀ u' : List (Fin r), 1 ≤ u'.length →
        scaledWordDeriv
          (fun v' ↦ evalExpPoly le_rfl (uJacDet h) (Fin.append p (Fin.append (φ v') v'))) u'
          (fun v' ↦ evalExpPoly le_rfl G (Fin.append p (Fin.append (φ v') v'))) =ᶠ[𝓝 v₀] 0 := by
      intro u' hu'
      induction u' with
      | nil => simp at hu'
      | cons j₁ u'' ih =>
        cases u'' with
        | nil =>
          filter_upwards [coordPartial_congr_eventuallyEq j₁ hG_const] with v hv
          rw [scaledWordDeriv, scaledWordDeriv]; dsimp only; rw [hv]; simp [coordPartial]
        | cons j₂ u''' =>
          filter_upwards [coordPartial_congr_eventuallyEq j₁ (ih (by simp))] with v hv
          rw [scaledWordDeriv]; dsimp only; rw [hv]; simp [coordPartial]
    filter_upwards [hφ_tang G w, hsc0 w hw] with v hv1 hv2
    rw [hv1, hv2]; rfl
  · intro G j hfd0
    have hchart_j := (hφ_tang G [j]).self_of_nhds
    simp only [tangWord, scaledWordDeriv, hφ0, coordPartial, hfd0] at hchart_j
    simpa using hchart_j

end Real
