module

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.AnalyticOrder
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Order-Three and Order-Four Analytic Butcher Order Theory and Classical RK4

Classical order-4 algebraic Butcher conditions (`ButcherTableau.IsClassicalOrderFour`, aliased to
`ButcherTableau.IsOrderFour`), higher iterated derivatives of autonomized ODE flows,
stage-increment asymptotic expansions up to order 4, sufficiency of classical order-3 and order-4
Butcher conditions for `HasOrder 3` and `HasOrder 4`, and the classical 4-stage explicit RK4 Butcher
tableau (`ButcherTableau.rk4Tableau`, aliased to `classicRK4Tableau`).

## Main declarations

- `ButcherTableau.IsClassicalOrderFour` (`isClassicalOrderFour_def`, `isClassicalOrderFour_iff`,
  `isOrderThree`, `isOrderTwo`, `isOrderOne`).
- `ButcherTableau.IsOrderThree.hasLocalOrderAt_three`,
  `ButcherTableau.IsClassicalOrderFour.hasLocalOrderAt_four`,
  `ButcherTableau.IsOrderThree.hasOrder_three`,
  `ButcherTableau.IsClassicalOrderFour.hasOrder_four`.
- `ButcherTableau.rk4Tableau`, `ButcherTableau.rk4Tableau_def`,
  `ButcherTableau.rk4Tableau_isNodeConsistent`, `ButcherTableau.rk4Tableau_isExplicit`,
  `ButcherTableau.rk4Tableau_isClassicalOrderFour`,
  `ButcherTableau.not_shuOsherRK3Tableau_isClassicalOrderFour`,
  `ButcherTableau.shuOsherRK3Tableau_hasOrder_three`, `ButcherTableau.rk4Tableau_hasOrder_three`,
  `ButcherTableau.rk4Tableau_hasOrder_four`.

## References

* Abhijit Biswas, David I. Ketcheson, *Multiple-Relaxation Runge Kutta Methods for Conservative
  Dynamical Systems*, arXiv:2302.05235 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Asymptotics Topology

/-! ### Classical Order-Four Butcher Conditions and Order 3–4 Analytic Theory -/

namespace ButcherTableau

section OrderFour
variable {s : ℕ}

/-- Classical order-4 Butcher tree conditions for an `s`-stage tableau, reusing canonical
`ButcherTableau.IsOrderFour`: `IsOrderThree` together with the four order-4 tree equations
`∑ b_i c_i^3 = 1/4`, `∑ b_i c_i a_{ij} c_j = 1/8`, `∑ b_i a_{ij} c_j^2 = 1/12`, and
`∑ b_i a_{ij} a_{jk} c_k = 1/24`. -/
abbrev IsClassicalOrderFour (T : ButcherTableau s) : Prop := T.IsOrderFour

/-- Definitional unfolding of `ButcherTableau.IsClassicalOrderFour`. -/
lemma isClassicalOrderFour_def (T : ButcherTableau s) :
    T.IsClassicalOrderFour = (T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24) := rfl

/-- Characterization of `ButcherTableau.IsClassicalOrderFour`. -/
lemma isClassicalOrderFour_iff {T : ButcherTableau s} :
    T.IsClassicalOrderFour ↔ T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := Iff.rfl

/-- Every classically order-4 Butcher tableau satisfies the order-3 Butcher conditions. -/
theorem IsClassicalOrderFour.isOrderThree {T : ButcherTableau s} (h : T.IsClassicalOrderFour) :
    T.IsOrderThree := IsOrderFour.isOrderThree h

/-- Every classically order-4 Butcher tableau satisfies the order-2 Butcher conditions. -/
theorem IsClassicalOrderFour.isOrderTwo {T : ButcherTableau s} (h : T.IsClassicalOrderFour) :
    T.IsOrderTwo := IsOrderFour.isOrderTwo h

/-- Every classically order-4 Butcher tableau satisfies the order-1 Butcher condition. -/
theorem IsClassicalOrderFour.isOrderOne {T : ButcherTableau s} (h : T.IsClassicalOrderFour) :
    T.IsOrderOne := IsOrderFour.isOrderOne h

end OrderFour

section AnalyticOrderFour

private lemma isBigO_const_smul_pow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : G) (c : ℝ) (k : ℕ) :
    (fun h : ℝ ↦ (c * h ^ k) • v) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k := by
  refine Asymptotics.IsBigO.of_bound (|c| * ‖v‖) (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]; exact le_of_eq (by rw [Real.norm_eq_abs]; ring)

private lemma isBigO_clm_sub {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : G →L[ℝ] H)
    {f₁ f₂ : ℝ → G} {k : ℕ} (h : (fun h : ℝ ↦ f₁ h - f₂ h) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k) :
    (fun h : ℝ ↦ L (f₁ h) - L (f₂ h)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k := by
  simpa only [← map_sub] using (L.isBigO_comp (fun h ↦ f₁ h - f₂ h) (𝓝[≥] 0)).trans h

private lemma sum_weights_smul_scalar {s : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    (T : ButcherTableau s) (sPow : ℝ) (α : Fin s → ℝ) (v : G) :
    ∑ i : Fin s, T.weights i • (sPow • (α i • v)) =
      (sPow * ∑ i : Fin s, T.weights i * α i) • v := by
  simp only [smul_smul, Finset.mul_sum, ← Finset.sum_smul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma iteratedFDeriv_three_const {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F : G → H} {x₀ : G}
    (hF : ContDiffAt ℝ 3 F x₀) (v : G) :
    iteratedFDeriv ℝ 3 F x₀ (fun _ ↦ v) = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀ v v v := by
  rw [iteratedFDeriv_succ_apply_left]
  have hdiff_ifd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) x₀ :=
    hF.differentiableAt_iteratedFDeriv (by norm_num)
  have hdiff_d2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ F) y) x₀ :=
    ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have heq : (fun y ↦ iteratedFDeriv ℝ 2 F y (Fin.tail (fun _ : Fin 3 ↦ v))) =
      fun y ↦ fderiv ℝ (fderiv ℝ F) y v v := by ext y; rw [iteratedFDeriv_two_apply]; rfl
  have hf1 := fderiv_continuousMultilinear_apply_const hdiff_ifd2 (Fin.tail (fun _ : Fin 3 ↦ v))
  have hf2 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ F) y v v) x₀ =
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀).flip v).flip v := by
    have ha : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ F) y v)
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀).flip v) x₀ :=
      (hdiff_d2.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv (by simp)
    exact (ha.clm_apply (hasFDerivAt_const _ _)).congr_fderiv (by simp) |>.fderiv
  have hf12 : (fderiv ℝ (iteratedFDeriv ℝ 2 F) x₀).flipMultilinear (Fin.tail (fun _ : Fin 3 ↦ v)) =
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀).flip v).flip v := hf1.symm.trans (heq ▸ hf2)
  simpa using congrArg (fun L ↦ L v) hf12

private lemma odeSolution_iteratedDeriv_three {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : G → G} {γ : ℝ → G} {t₀ : ℝ} (hF : ContDiffAt ℝ 2 F (γ t₀))
    (hγ : ContinuousAt γ t₀) (hode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (F (γ t)) t) :
    iteratedDeriv 3 γ t₀ =
      fderiv ℝ (fderiv ℝ F) (γ t₀) (F (γ t₀)) (F (γ t₀)) +
        fderiv ℝ F (γ t₀) (fderiv ℝ F (γ t₀) (F (γ t₀))) := by
  have hF_γ : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 2 F (γ t) := hγ.eventually (hF.eventually (by norm_num))
  have h1_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 1 γ t = F (γ t) :=
    hode.mono fun t ht ↦ by rw [iteratedDeriv_one]; exact ht.deriv
  have h2_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 2 γ t = fderiv ℝ F (γ t) (F (γ t)) := by
    filter_upwards [hode, hF_γ, h1_ev.eventually_nhds] with t ht hFt h1t
    have hcomp := (hFt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht
    rw [iteratedDeriv_succ, (hcomp.congr_of_eventuallyEq h1t).deriv]
  have hFγ : HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ t₀) (F (γ t₀))) t₀ :=
    (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t₀ hode.self_of_nhds
  have hD1γ : HasDerivAt (fun s ↦ fderiv ℝ F (γ s))
      (fderiv ℝ (fderiv ℝ F) (γ t₀) (F (γ t₀))) t₀ :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t₀ hode.self_of_nhds
  rw [iteratedDeriv_succ, ((hD1γ.clm_apply hFγ).congr_of_eventuallyEq h2_ev).deriv]

private lemma odeSolution_iteratedDeriv_four {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : G → G} {γ : ℝ → G} {t₀ : ℝ} (hF : ContDiffAt ℝ 4 F (γ t₀))
    (hγ : ContinuousAt γ t₀) (hode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (F (γ t)) t) :
    let x₀ := γ t₀
    let v₀ := F x₀
    let v₁ := fderiv ℝ F x₀ v₀
    let v₂ := fderiv ℝ (fderiv ℝ F) x₀ v₀ v₀
    iteratedDeriv 4 γ t₀ =
      iteratedFDeriv ℝ 3 F x₀ (fun _ ↦ v₀) +
        (3 : ℝ) • fderiv ℝ (fderiv ℝ F) x₀ v₀ v₁ +
        fderiv ℝ F x₀ v₂ + fderiv ℝ F x₀ (fderiv ℝ F x₀ v₁) := by
  intro x₀ v₀ v₁ v₂
  let D₁ := fderiv ℝ F
  let D₂ := fderiv ℝ D₁
  have hF_γ : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 4 F (γ t) := hγ.eventually (hF.eventually (by norm_num))
  have hd3 : DifferentiableAt ℝ D₂ x₀ :=
    ((hF.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have h1_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 1 γ t = F (γ t) :=
    hode.mono fun t ht ↦ by rw [iteratedDeriv_one]; exact ht.deriv
  have hFγ_ev : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s ↦ F (γ s)) (D₁ (γ t) (F (γ t))) t := by
    filter_upwards [hode, hF_γ] with t ht hFt
    exact (hFt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht
  have hD1γ_ev : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s ↦ D₁ (γ s)) (D₂ (γ t) (F (γ t))) t := by
    filter_upwards [hode, hF_γ] with t ht hFt
    exact ((hFt.fderiv_right (m := 3) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht
  have h2_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 2 γ t = D₁ (γ t) (F (γ t)) := by
    filter_upwards [hFγ_ev, h1_ev.eventually_nhds] with t ht h1t
    rw [iteratedDeriv_succ, (ht.congr_of_eventuallyEq h1t).deriv]
  have h3_ev : ∀ᶠ t in 𝓝 t₀,
      iteratedDeriv 3 γ t = D₂ (γ t) (F (γ t)) (F (γ t)) + D₁ (γ t) (D₁ (γ t) (F (γ t))) := by
    filter_upwards [hD1γ_ev, hFγ_ev, h2_ev.eventually_nhds] with t hc hu h2t
    rw [iteratedDeriv_succ, ((hc.clm_apply hu).congr_of_eventuallyEq h2t).deriv]
  have hD2γ : HasDerivAt (fun s ↦ D₂ (γ s)) (fderiv ℝ D₂ x₀ v₀) t₀ :=
    hd3.hasFDerivAt.comp_hasDerivAt t₀ hode.self_of_nhds
  have hterm1 := (hD2γ.clm_apply hFγ_ev.self_of_nhds).clm_apply hFγ_ev.self_of_nhds
  have hterm2 := hD1γ_ev.self_of_nhds.clm_apply (hD1γ_ev.self_of_nhds.clm_apply hFγ_ev.self_of_nhds)
  have h3_der := (hterm1.add hterm2).congr_of_eventuallyEq h3_ev
  have hsymm : D₂ x₀ v₁ v₀ = D₂ x₀ v₀ v₁ := (hF.isSymmSndFDerivAt (by norm_num)).eq v₁ v₀
  have h3_ifd := iteratedFDeriv_three_const (hF.of_le (by norm_num)) v₀
  rw [iteratedDeriv_succ, h3_der.deriv]
  dsimp only [v₀, v₁, v₂, D₁, D₂, x₀] at hsymm h3_ifd ⊢
  simp only [add_apply, map_add, hsymm, ← h3_ifd]; module

private lemma stageApprox_order_three {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} (hc : T.IsNodeConsistent) {f : ℝ → E → E}
    {t₀ : ℝ} {u₀ : E} {Y : ℝ → Fin s → E} (hf : ContDiffAt ℝ 3 (Function.uncurry f) (t₀, u₀))
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h u₀ (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u₀))) (i : Fin s) :
    let x₀ : ℝ × E := (t₀, u₀)
    let F := autonomizedField f
    let D₁ := fderiv ℝ F
    let D₂ := fderiv ℝ D₁
    let v₀ := F x₀
    let v₁ := D₁ x₀ v₀
    let v₂ := D₂ x₀ v₀ v₀
    let v₃ := D₁ x₀ v₁
    ((fun h ↦ stageShift T u₀ Y i h -
        ((T.nodes i * h) • v₀ + ((∑ j : Fin s, T.matrix i j * T.nodes j) * h ^ 2) • v₁))
        =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 3) ∧
      ((fun h ↦ F (x₀ + stageShift T u₀ Y i h) -
        (v₀ + h • (T.nodes i • v₁) +
          h ^ 2 • ((T.nodes i ^ 2 / 2) • v₂ + (∑ j : Fin s, T.matrix i j * T.nodes j) • v₃)))
        =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 3) := by
  intro x₀ F D₁ D₂ v₀ v₁ v₂ v₃
  have hF : ContDiffAt ℝ 3 F x₀ := contDiffAt_autonomizedField hf
  have hst2 := fun j ↦ stageApprox_order_two hc (hf.of_le (by norm_num)) hY hYt j
  have hz_err : ∀ j : Fin s,
      (fun h ↦ stageShift T u₀ Y j h -
        ((T.nodes j * h) • v₀ + ((∑ k : Fin s, T.matrix j k * T.nodes k) * h ^ 2) • v₁))
        =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 3 := by
    intro j
    refine (stageShift_bootstrap hc hY (fun k ↦ (hst2 k).2) j).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h; simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have hs0 : (∑ k : Fin s, (h * T.matrix j k) • v₀) = (T.nodes j * h) • v₀ := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, ← isNodeConsistent_iff.mp hc j, mul_comm]
    have hs1 : (∑ k : Fin s, (h * (T.matrix j k * (h * T.nodes k))) • v₁) =
        ((∑ k : Fin s, T.matrix j k * T.nodes k) * h ^ 2) • v₁ := by
      rw [← Finset.sum_smul]; congr 1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs0, hs1]
  refine ⟨hz_err i, ?_⟩
  have hz := stageShift_isBigO_one T hf.continuousAt hY hYt i
  have htay : (fun h ↦ F (x₀ + stageShift T u₀ Y i h) -
      (v₀ + D₁ x₀ (stageShift T u₀ Y i h) +
        (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ stageShift T u₀ Y i h))) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ 3 := by
    have htm := isBigO_taylorMap 2 hF hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htm
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, one_smul, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply] at htm
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] at htm
    exact htm
  have hlin : (fun h ↦ D₁ x₀ (stageShift T u₀ Y i h) -
      (h • (T.nodes i • v₁) + h ^ 2 • ((∑ j : Fin s, T.matrix i j * T.nodes j) • v₃)))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 3 := by
    refine (isBigO_clm_sub (D₁ x₀) (hz_err i)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h; simp only [v₁, v₃, map_add, map_smul, smul_smul]; module
  have hx1 : (fun h : ℝ ↦ (T.nodes i * h) • v₀) =O[𝓝[≥] 0] fun h : ℝ ↦ h := by
    simpa [pow_one] using isBigO_const_smul_pow v₀ (T.nodes i) 1
  have hbil : (fun h ↦ (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ stageShift T u₀ Y i h) -
      h ^ 2 • ((T.nodes i ^ 2 / 2) • v₂)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 3 := by
    have hsub :=
      isBigO_multilinearDiagSub (n := 1) (k := 2) (iteratedFDeriv ℝ 2 F x₀) hx1 hz (hst2 i).1
    refine (hsub.const_smul_left (1 / 2 : ℝ)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    have heq2 : iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ (T.nodes i * h) • v₀) =
        (T.nodes i ^ 2 * h ^ 2) • v₂ := by
      have hsm : (fun _ : Fin 2 ↦ (T.nodes i * h) • v₀) =
          fun _ : Fin 2 ↦ (T.nodes i * h) • v₀ := rfl
      rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
      have hiv : iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ v₀) = v₂ := by rw [iteratedFDeriv_two_apply]
      rw [hiv]; congr 1; ring
    rw [Pi.smul_apply, smul_sub, heq2, smul_smul, smul_smul]; congr 2; ring
  refine ((htay.add hlin).add hbil).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with h; simp only [smul_add]; abel

private lemma stageApprox_order_four {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} (hc : T.IsNodeConsistent) {f : ℝ → E → E}
    {t₀ : ℝ} {u₀ : E} {Y : ℝ → Fin s → E} (hf : ContDiffAt ℝ 4 (Function.uncurry f) (t₀, u₀))
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h u₀ (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u₀))) (i : Fin s) :
    let x₀ : ℝ × E := (t₀, u₀)
    let F := autonomizedField f
    let D₁ := fderiv ℝ F
    let D₂ := fderiv ℝ D₁
    let v₀ := F x₀
    let v₁ := D₁ x₀ v₀
    let v₂ := D₂ x₀ v₀ v₀
    let v₃ := D₁ x₀ v₁
    let w₁ := iteratedFDeriv ℝ 3 F x₀ (fun _ ↦ v₀)
    let w₂ := D₂ x₀ v₀ v₁
    let w₃ := D₁ x₀ v₂
    let w₄ := D₁ x₀ v₃
    (fun h ↦ F (x₀ + stageShift T u₀ Y i h) -
      (v₀ + h • (T.nodes i • v₁) +
        h ^ 2 • ((T.nodes i ^ 2 / 2) • v₂ + (∑ j : Fin s, T.matrix i j * T.nodes j) • v₃) +
        h ^ 3 • ((T.nodes i ^ 3 / 6) • w₁ +
          (T.nodes i * ∑ j : Fin s, T.matrix i j * T.nodes j) • w₂ +
          ((∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) / 2) • w₃ +
          (∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) • w₄)))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 4 := by
  intro x₀ F D₁ D₂ v₀ v₁ v₂ v₃ w₁ w₂ w₃ w₄
  have hF : ContDiffAt ℝ 4 F x₀ := contDiffAt_autonomizedField hf
  have hst2 := stageApprox_order_two hc (hf.of_le (by norm_num)) hY hYt i
  have hst3 := fun j ↦ stageApprox_order_three hc (hf.of_le (by norm_num)) hY hYt j
  have hz_err :
      (fun h ↦ stageShift T u₀ Y i h -
        ((T.nodes i * h) • v₀ + ((∑ j : Fin s, T.matrix i j * T.nodes j) * h ^ 2) • v₁ +
          ((∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) / 2 * h ^ 3) • v₂ +
          ((∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) * h ^ 3) • v₃))
        =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 4 := by
    refine (stageShift_bootstrap hc hY (fun j ↦ (hst3 j).2) i).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h; simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have hs0 : (∑ j : Fin s, (h * T.matrix i j) • v₀) = (T.nodes i * h) • v₀ := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, ← isNodeConsistent_iff.mp hc i, mul_comm]
    have hs1 : (∑ j : Fin s, (h * (T.matrix i j * (h * T.nodes j))) • v₁) =
        ((∑ j : Fin s, T.matrix i j * T.nodes j) * h ^ 2) • v₁ := by
      rw [← Finset.sum_smul]; congr 1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : (∑ j : Fin s, (h * (T.matrix i j * (h ^ 2 * (T.nodes j ^ 2 / 2)))) • v₂) =
        ((∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) / 2 * h ^ 3) • v₂ := by
      rw [← Finset.sum_smul]; congr 1; rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs3 : (∑ j : Fin s,
        (h * (T.matrix i j * (h ^ 2 * ∑ k : Fin s, T.matrix j k * T.nodes k))) • v₃) =
        ((∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) * h ^ 3) • v₃ := by
      rw [← Finset.sum_smul]; congr 1; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs0, hs1, hs2, hs3]; abel
  have hz := stageShift_isBigO_one T hf.continuousAt hY hYt i
  have htay : (fun h ↦ F (x₀ + stageShift T u₀ Y i h) -
      (v₀ + D₁ x₀ (stageShift T u₀ Y i h) +
        (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ stageShift T u₀ Y i h) +
        (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 F x₀ (fun _ ↦ stageShift T u₀ Y i h)))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 4 := by
    have htm := isBigO_taylorMap 3 hF hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htm
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at htm
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, one_smul, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply] at htm
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
      show (6 : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at htm
    exact htm
  have hlin : (fun h ↦ D₁ x₀ (stageShift T u₀ Y i h) -
      (h • (T.nodes i • v₁) + h ^ 2 • ((∑ j : Fin s, T.matrix i j * T.nodes j) • v₃) +
        h ^ 3 • (((∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) / 2) • w₃ +
          (∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) • w₄)))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 4 := by
    refine (isBigO_clm_sub (D₁ x₀) hz_err).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    simp only [v₁, v₃, w₃, w₄, map_add, map_smul, smul_add, smul_smul]; module
  let a₁ : ℝ := T.nodes i
  let a₂ : ℝ := ∑ j : Fin s, T.matrix i j * T.nodes j
  have ha1 : (fun h : ℝ ↦ (a₁ * h) • v₀) =O[𝓝[≥] 0] fun h : ℝ ↦ h := by
    simpa [pow_one] using isBigO_const_smul_pow v₀ a₁ 1
  have ha2 : (fun h : ℝ ↦ (a₂ * h ^ 2) • v₁) =O[𝓝[≥] 0] fun h : ℝ ↦ h := by
    refine (isBigO_const_smul_pow v₁ a₂ 2).trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))]
      with h hh0 hh1
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ h from hh0)] using
      pow_le_pow_of_le_one hh0 (le_of_lt hh1) (by omega : 1 ≤ 2)
  have hbil : (fun h ↦ (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ stageShift T u₀ Y i h) -
      (h ^ 2 • ((a₁ ^ 2 / 2) • v₂) + h ^ 3 • ((a₁ * a₂) • w₂))) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ 4 := by
    have hsub := isBigO_multilinearDiagSub (n := 1) (k := 3) (iteratedFDeriv ℝ 2 F x₀)
      (ha1.add ha2) hz (hst3 i).1
    have hrem := isBigO_const_smul_pow (D₂ x₀ v₁ v₁) ((1 / 2 : ℝ) * a₂ ^ 2) 4
    have hsymm : D₂ x₀ v₁ v₀ = w₂ := (hF.isSymmSndFDerivAt (by norm_num)).eq v₁ v₀
    refine ((hsub.const_smul_left (1 / 2 : ℝ)).add hrem).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    have hexp : iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ (a₁ * h) • v₀ + (a₂ * h ^ 2) • v₁) =
        D₂ x₀ ((a₁ * h) • v₀ + (a₂ * h ^ 2) • v₁) ((a₁ * h) • v₀ + (a₂ * h ^ 2) • v₁) := by
      rw [iteratedFDeriv_two_apply]
    rw [Pi.smul_apply, hexp]
    simp only [map_add, map_smul, add_apply, smul_apply, hsymm]
    change (1 / 2 : ℝ) • (iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ stageShift T u₀ Y i h) -
        ((a₁ * h) • ((a₁ * h) • v₂ + (a₂ * h ^ 2) • w₂) +
          (a₂ * h ^ 2) • ((a₁ * h) • w₂ + (a₂ * h ^ 2) • D₂ x₀ v₁ v₁))) +
        ((1 / 2 : ℝ) * a₂ ^ 2 * h ^ 4) • D₂ x₀ v₁ v₁ =
      (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 F x₀ (fun _ ↦ stageShift T u₀ Y i h) -
        (h ^ 2 • ((a₁ ^ 2 / 2) • v₂) + h ^ 3 • ((a₁ * a₂) • w₂))
    module
  have htril : (fun h ↦ (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 F x₀ (fun _ ↦ stageShift T u₀ Y i h) -
      h ^ 3 • ((a₁ ^ 3 / 6) • w₁)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 4 := by
    have hsub :=
      isBigO_multilinearDiagSub (n := 2) (k := 2) (iteratedFDeriv ℝ 3 F x₀) ha1 hz hst2.1
    refine (hsub.const_smul_left (1 / 6 : ℝ)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    have heq3 : iteratedFDeriv ℝ 3 F x₀ (fun _ ↦ (a₁ * h) • v₀) = (a₁ ^ 3 * h ^ 3) • w₁ := by
      have hsm : (fun _ : Fin 3 ↦ (a₁ * h) • v₀) = fun _ : Fin 3 ↦ (a₁ * h) • v₀ := rfl
      rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
      congr 1; ring
    rw [Pi.smul_apply, smul_sub, heq3, smul_smul, smul_smul]; congr 2; ring
  refine (((htay.add hlin).add hbil).add htril).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with h; simp only [smul_add]; abel

private lemma orderThree_weights_sums {s : ℕ} {T : ButcherTableau s} (h3 : T.IsOrderThree) :
    (∑ i : Fin s, T.weights i) = 1 ∧ (∑ i : Fin s, T.weights i * T.nodes i) = 1 / 2 ∧
      (∑ i : Fin s, T.weights i * (T.nodes i ^ 2 / 2)) = 1 / 6 ∧
      (∑ i : Fin s, T.weights i * ∑ j : Fin s, T.matrix i j * T.nodes j) = 1 / 6 := by
  obtain ⟨h2, hb2, hb3⟩ := isOrderThree_iff.mp h3
  refine ⟨isOrderOne_iff.mp h2.isOrderOne, (isOrderTwo_iff.mp h2).2, ?_, ?_⟩
  · simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hb2]; norm_num
  · simpa only [Finset.mul_sum, mul_assoc] using hb3

private lemma orderFour_weights_sums {s : ℕ} {T : ButcherTableau s}
    (h4 : T.IsClassicalOrderFour) :
    (∑ i : Fin s, T.weights i * (T.nodes i ^ 3 / 6)) = 1 / 24 ∧
      (∑ i : Fin s, T.weights i * (T.nodes i * ∑ j : Fin s, T.matrix i j * T.nodes j)) = 1 / 8 ∧
      (∑ i : Fin s, T.weights i * ((∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) / 2)) = 1 / 24 ∧
      (∑ i : Fin s, T.weights i *
        ∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := by
  obtain ⟨_, hc3, hcac, hac2, haac⟩ := isClassicalOrderFour_iff.mp h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hc3]; norm_num
  · simpa only [Finset.mul_sum, mul_assoc] using hcac
  · have hsum : (∑ i : Fin s, T.weights i * ((∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) / 2)) =
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) / 2 := by
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, hac2]; norm_num
  · simpa only [Finset.mul_sum, mul_assoc] using haac

/-- Classical order-3 Butcher conditions (`IsOrderThree`) together with node consistency imply
analytic local order 3. -/
theorem IsOrderThree.hasLocalOrderAt_three {s : ℕ} {T : ButcherTableau s}
    (h3 : T.IsOrderThree) (hc : T.IsNodeConsistent)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) :
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ 3 := by
  have hu_cd := contDiffAt_solution_of_hasDerivAt 3 hf hu
  have hγ_cd : ContDiffAt ℝ (3 + 1 : ℕ) (fun t ↦ (t, u t)) t₀ := contDiffAt_id.prodMk hu_cd
  have hF : ContDiffAt ℝ 2 (autonomizedField f) (t₀, u t₀) :=
    contDiffAt_autonomizedField (hf.of_le (by norm_num))
  have hder12 := odeSolution_iteratedDeriv_one_two (hF.of_le (by norm_num))
    (autonomizedCurve_hasDerivAt hu)
  have hder3 := odeSolution_iteratedDeriv_three hF hγ_cd.continuousAt
    (autonomizedCurve_hasDerivAt hu)
  refine stageOutNonauto_hasLocalOrderAt_of_stageApprox h3.isOrderOne 3 hγ_cd
    (fun i ↦ (stageApprox_order_three hc hf hY hYt i).2) fun h ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iteratedDeriv_zero, hder12.1, hder12.2, hder3]
  obtain ⟨hb1, hbc, hb2', hb3'⟩ := orderThree_weights_sums h3
  simp only [smul_add, Finset.sum_add_distrib, sum_weights_smul_scalar]
  rw [← Finset.sum_smul, hb1, hbc, hb2', hb3']
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, one_mul, one_smul]
  rw [show (2 : ℝ)⁻¹ * h ^ 2 = (1 / 2 : ℝ) * h ^ 2 by norm_num,
    show (6 : ℝ)⁻¹ * h ^ 3 = (1 / 6 : ℝ) * h ^ 3 by norm_num]
  module

/-- Classical order-4 Butcher conditions (`IsClassicalOrderFour`) together with node consistency
imply analytic local order 4. -/
theorem IsClassicalOrderFour.hasLocalOrderAt_four {s : ℕ} {T : ButcherTableau s}
    (h4 : T.IsClassicalOrderFour) (hc : T.IsNodeConsistent)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) :
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ 4 := by
  have hu_cd := contDiffAt_solution_of_hasDerivAt 4 hf hu
  have hγ_cd : ContDiffAt ℝ (4 + 1 : ℕ) (fun t ↦ (t, u t)) t₀ := contDiffAt_id.prodMk hu_cd
  have hF : ContDiffAt ℝ 4 (autonomizedField f) (t₀, u t₀) := contDiffAt_autonomizedField hf
  have hder12 := odeSolution_iteratedDeriv_one_two (hF.of_le (by norm_num))
    (autonomizedCurve_hasDerivAt hu)
  have hder3 := odeSolution_iteratedDeriv_three (hF.of_le (by norm_num)) hγ_cd.continuousAt
    (autonomizedCurve_hasDerivAt hu)
  have hder4 :=
    odeSolution_iteratedDeriv_four hF hγ_cd.continuousAt (autonomizedCurve_hasDerivAt hu)
  refine stageOutNonauto_hasLocalOrderAt_of_stageApprox h4.isOrderOne 4 hγ_cd
    (stageApprox_order_four hc hf hY hYt) fun h ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, iteratedDeriv_zero, hder12.1, hder12.2, hder3, hder4]
  obtain ⟨hb1, hbc, hb2', hb3'⟩ := orderThree_weights_sums h4.isOrderThree
  obtain ⟨hc3', hcac', hac2', haac'⟩ := orderFour_weights_sums h4
  simp only [smul_add, Finset.sum_add_distrib, sum_weights_smul_scalar]
  rw [← Finset.sum_smul, hb1, hbc, hb2', hb3', hc3', hcac', hac2', haac']
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num,
    show (Nat.factorial 4 : ℝ) = 24 by norm_num]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, one_mul, one_smul]
  rw [show (2 : ℝ)⁻¹ * h ^ 2 = (1 / 2 : ℝ) * h ^ 2 by norm_num,
    show (6 : ℝ)⁻¹ * h ^ 3 = (1 / 6 : ℝ) * h ^ 3 by norm_num,
    show (24 : ℝ)⁻¹ * h ^ 4 = (1 / 24 : ℝ) * h ^ 4 by norm_num]
  module

/-- Classical order-3 Butcher conditions (`IsOrderThree`) together with node consistency imply
analytic order 3 (`HasOrder 3`). -/
theorem IsOrderThree.hasOrder_three.{u} {s : ℕ} {T : ButcherTableau s} (h3 : T.IsOrderThree)
    (hc : T.IsNodeConsistent) : T.HasOrder.{u} 3 :=
  fun hf hu hY hYt ↦ h3.hasLocalOrderAt_three hc hf hu hY hYt

/-- Classical order-4 Butcher conditions (`IsClassicalOrderFour`) together with node consistency
imply analytic order 4 (`HasOrder 4`). -/
theorem IsClassicalOrderFour.hasOrder_four.{u} {s : ℕ} {T : ButcherTableau s}
    (h4 : T.IsClassicalOrderFour) (hc : T.IsNodeConsistent) : T.HasOrder.{u} 4 :=
  fun hf hu hY hYt ↦ h4.hasLocalOrderAt_four hc hf hu hY hYt

end AnalyticOrderFour

/-! ### Classical RK4 Tableau and Analytic Order 3–4 Witnesses -/

section CanonicalOrderFourWitnesses

/-- The classical 4-stage explicit fourth-order Runge–Kutta (RK4) Butcher tableau with
`A = [[0, 0, 0, 0], [1/2, 0, 0, 0], [0, 1/2, 0, 0], [0, 0, 1, 0]]`, `b = (1/6, 1/3, 1/3, 1/6)`,
and `c = (0, 1/2, 1/2, 1)`, reusing canonical `classicRK4Tableau`. -/
noncomputable abbrev rk4Tableau : ButcherTableau 4 := classicRK4Tableau

/-- Definitional unfolding of `ButcherTableau.rk4Tableau`. -/
lemma rk4Tableau_def :
    rk4Tableau =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
        fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

/-- Strictly upper/diagonal entries `(i ≤ j)` of `rk4Tableau.matrix` vanish. -/
lemma rk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    rk4Tableau.matrix i j = 0 := classicRK4Tableau_isExplicit i j hij

/-- Entry `(1, 0)` of `rk4Tableau.matrix` equals `1 / 2`. -/
lemma rk4Tableau_matrix_one_zero : rk4Tableau.matrix 1 0 = 1 / 2 := rfl

/-- Entry `(2, 0)` of `rk4Tableau.matrix` equals `0`. -/
lemma rk4Tableau_matrix_two_zero : rk4Tableau.matrix 2 0 = 0 := rfl

/-- Entry `(2, 1)` of `rk4Tableau.matrix` equals `1 / 2`. -/
lemma rk4Tableau_matrix_two_one : rk4Tableau.matrix 2 1 = 1 / 2 := rfl

/-- Entry `(3, 0)` of `rk4Tableau.matrix` equals `0`. -/
lemma rk4Tableau_matrix_three_zero : rk4Tableau.matrix 3 0 = 0 := rfl

/-- Entry `(3, 1)` of `rk4Tableau.matrix` equals `0`. -/
lemma rk4Tableau_matrix_three_one : rk4Tableau.matrix 3 1 = 0 := rfl

/-- Entry `(3, 2)` of `rk4Tableau.matrix` equals `1`. -/
lemma rk4Tableau_matrix_three_two : rk4Tableau.matrix 3 2 = 1 := rfl

/-- Weight `0` of `rk4Tableau` equals `1 / 6`. -/
lemma rk4Tableau_weights_zero : rk4Tableau.weights 0 = 1 / 6 := rfl

/-- Weight `1` of `rk4Tableau` equals `1 / 3`. -/
lemma rk4Tableau_weights_one : rk4Tableau.weights 1 = 1 / 3 := rfl

/-- Weight `2` of `rk4Tableau` equals `1 / 3`. -/
lemma rk4Tableau_weights_two : rk4Tableau.weights 2 = 1 / 3 := rfl

/-- Weight `3` of `rk4Tableau` equals `1 / 6`. -/
lemma rk4Tableau_weights_three : rk4Tableau.weights 3 = 1 / 6 := rfl

/-- Node `0` of `rk4Tableau` equals `0`. -/
lemma rk4Tableau_nodes_zero : rk4Tableau.nodes 0 = 0 := rfl

/-- Node `1` of `rk4Tableau` equals `1 / 2`. -/
lemma rk4Tableau_nodes_one : rk4Tableau.nodes 1 = 1 / 2 := rfl

/-- Node `2` of `rk4Tableau` equals `1 / 2`. -/
lemma rk4Tableau_nodes_two : rk4Tableau.nodes 2 = 1 / 2 := rfl

/-- Node `3` of `rk4Tableau` equals `1`. -/
lemma rk4Tableau_nodes_three : rk4Tableau.nodes 3 = 1 := rfl

/-- The classical RK4 tableau is node-consistent. -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent :=
  classicRK4Tableau_isNodeConsistent

/-- The classical RK4 tableau is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := classicRK4Tableau_isExplicit

/-- The classical RK4 tableau satisfies all classical order-4 Butcher conditions. -/
theorem rk4Tableau_isClassicalOrderFour : rk4Tableau.IsClassicalOrderFour := by
  rw [isClassicalOrderFour_iff, isOrderThree_iff, isOrderTwo_iff, isOrderOne_iff]
  simp [Fin.sum_univ_four, rk4Tableau]; norm_num

/-- The 3-stage Shu–Osher tableau violates the classical order-4 Butcher conditions. -/
theorem not_shuOsherRK3Tableau_isClassicalOrderFour :
    ¬ shuOsherRK3Tableau.IsClassicalOrderFour := by
  rw [isClassicalOrderFour_iff]; intro h; have h4 := h.2.2.1
  simp only [Fin.sum_univ_three, Fin.isValue] at h4; norm_num at h4

/-- The 3-stage Shu–Osher tableau has analytic order 3 (`HasOrder 3`). -/
theorem shuOsherRK3Tableau_hasOrder_three.{u} : shuOsherRK3Tableau.HasOrder.{u} 3 :=
  shuOsherRK3Tableau_isOrderThree.hasOrder_three shuOsherRK3Tableau_isNodeConsistent

/-- The classical RK4 tableau has analytic order 3 (`HasOrder 3`). -/
theorem rk4Tableau_hasOrder_three.{u} : rk4Tableau.HasOrder.{u} 3 :=
  rk4Tableau_isClassicalOrderFour.isOrderThree.hasOrder_three rk4Tableau_isNodeConsistent

/-- The classical RK4 tableau has analytic order 4 (`HasOrder 4`). -/
theorem rk4Tableau_hasOrder_four.{u} : rk4Tableau.HasOrder.{u} 4 :=
  rk4Tableau_isClassicalOrderFour.hasOrder_four rk4Tableau_isNodeConsistent

end CanonicalOrderFourWitnesses

end ButcherTableau
