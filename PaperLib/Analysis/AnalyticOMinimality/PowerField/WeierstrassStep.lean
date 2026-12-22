/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticDiv
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.CubeReduce
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PuiseuxWitness

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Real Weierstrass Coordinate Elimination and Box Helpers

Provides compact coordinate boxes `Real.ClosedBox`, quantifier-free and Puiseux selection helpers
for `Real.restrictedAnalyticDivFamily`, linear regularization (`exists_weierstrass_coords`), and
the one-variable real Weierstrass elimination step (`Real.weierstrass_step_qe_and_puiseux`) used
in the inductive proof of Denef–van den Dries analytic quantifier elimination.

## Main declarations

* `Real.ClosedBox`, `Real.mem_closedBox_iff`, `Real.closedBox_subset_closedBall`.
* `Real.isQFDefinableIn_unitCube`, `Real.isQFDefinableIn_signCondition`,
  `Real.eventually_mem_exists_of_iUnion_isQF`, `Real.exists_isTermFun_eqOn_closedBox`.
* `Real.weierstrass_step_qe_and_puiseux`: eliminates one cube coordinate after linear
  regularization and real Weierstrass preparation, preserving both QF definability in
  `Real.restrictedAnalyticDivFamily` and Puiseux witness selection.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

/-! ### 1. Basic QF, Box, Analyticity, and Puiseux Helpers -/

/-- Closed coordinate box `{z | ∀ i, |z i - z₀ i| ≤ ρ i}`. -/
def ClosedBox {m : ℕ} (z₀ ρ : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {z : Fin m → ℝ | ∀ i : Fin m, |z i - z₀ i| ≤ ρ i}

@[simp] lemma mem_closedBox_iff {m : ℕ} {z₀ ρ z : Fin m → ℝ} :
    z ∈ ClosedBox z₀ ρ ↔ ∀ i : Fin m, |z i - z₀ i| ≤ ρ i := Iff.rfl

lemma closedBox_subset_closedBall {m : ℕ} {z₀ ρ : Fin m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hρ : ∀ i, ρ i ≤ r) :
    ClosedBox z₀ ρ ⊆ Metric.closedBall z₀ r := by
  intro z hz
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  intro i
  rw [Real.dist_eq]
  exact le_trans (hz i) (hρ i)

lemma isQFDefinableIn_unitCube (F : Real.FunctionFamily) (n : ℕ) :
    IsQFDefinableIn F (unitCube n) := by
  have heq : unitCube n =
      ⋂ i : Fin n, {x : Fin n → ℝ | -1 ≤ x i} ∩ {x : Fin n → ℝ | x i ≤ 1} := by
    ext x
    simp [mem_unitCube_iff]
  rw [heq]
  exact isQFDefinableIn_iInter fun i ↦
    (IsQFDefinableIn.sublevel (IsTermFun.const (-1)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.sublevel (IsTermFun.proj i) (IsTermFun.const 1))

lemma isQFDefinableIn_signCondition {F : Real.FunctionFamily} {n : ℕ}
    {ι : Type*} [Finite ι] {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ j, IsTermFun F (f j))
    (Φ : (ι → SignType) → Prop) :
    IsQFDefinableIn F {x : Fin n → ℝ | Φ fun j ↦ SignType.sign (f j x)} := by
  classical
  cases nonempty_fintype ι
  let S : Finset (ι → SignType) := Finset.univ.filter Φ
  have heq : {x : Fin n → ℝ | Φ fun j ↦ SignType.sign (f j x)} =
      ⋃ s ∈ S, ⋂ j : ι, {x : Fin n → ℝ | SignType.sign (f j x) = s j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, S]
    constructor
    · intro hx
      exact ⟨fun j ↦ SignType.sign (f j x), hx, fun _ ↦ rfl⟩
    · rintro ⟨s, hs, hxs⟩
      have hfun : (fun j ↦ SignType.sign (f j x)) = s := funext hxs
      rwa [hfun]
  rw [heq]
  refine isQFDefinableIn_biUnion S fun s _ ↦ isQFDefinableIn_iInter fun j ↦ ?_
  rcases h : s j with _ | _ | _
  · refine ((IsQFDefinableIn.sublevel (hf j) (IsTermFun.const 0)).inter
      (IsQFDefinableIn.sublevel (IsTermFun.const 0) (hf j))).of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq, SignType.zero_eq_zero, sign_eq_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun hx ↦ ⟨hx.le, hx.ge⟩⟩
  · refine (IsQFDefinableIn.ltLocus (hf j) (IsTermFun.const 0)).of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
  · refine (IsQFDefinableIn.ltLocus (IsTermFun.const 0) (hf j)).of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, SignType.pos_eq_one, sign_eq_one_iff]

lemma eventually_mem_exists_of_iUnion_isQF {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i, IsQFDefinableIn restrictedAnalyticDivFamily (A i))
    {g : Fin n → ℝ → ℝ} (hg : ∀ j, IsPuiseuxAtZero (g j))
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun j ↦ g j t) ∈ ⋃ i, A i) :
    ∃ i : ι, ∀ᶠ t : ℝ in 𝓝[>] 0, (fun j ↦ g j t) ∈ A i := by
  by_contra hnone
  have hnot : ∀ i : ι, ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, (fun j ↦ g j t) ∈ A i :=
    fun i hi ↦ hnone ⟨i, hi⟩
  have hout : ∀ i : ι, ∀ᶠ t : ℝ in 𝓝[>] 0, (fun j ↦ g j t) ∉ A i := fun i ↦
    (eventually_mem_or_notMem_of_isQFDefinableIn_anDiv (hA i) hg).resolve_left (hnot i)
  obtain ⟨t, ht_in, ht_out⟩ := (hev.and (eventually_all.mpr hout)).exists
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht_in
  exact ht_out i hi

lemma exists_isTermFun_eqOn_closedBox {n : ℕ} {z₀ ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f (ClosedBox z₀ ρ)) :
    ∃ f_term : (Fin n → ℝ) → ℝ, IsTermFun restrictedAnalyticDivFamily f_term ∧
      ∀ x ∈ ClosedBox z₀ ρ, f_term x = f x := by
  let fromCube : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ z₀ i + ρ i * u i
  let toCube : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ (ρ i)⁻¹ * (x i - z₀ i)
  have hfrom_an : ∀ u : Fin n → ℝ, AnalyticAt ℝ fromCube u := fun u ↦
    analyticAt_pi_iff.2 fun i ↦ analyticAt_const.add
      (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt u))
  have hcomp_an : AnalyticOnNhd ℝ (fun u ↦ f (fromCube u)) (unitCube n) := by
    intro u hu
    have hmem : fromCube u ∈ ClosedBox z₀ ρ := by
      intro i
      dsimp only [fromCube]
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (hρ i)]
      have hu1 : |u i| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp hu i)
      nlinarith [hρ i]
    exact (hf _ hmem).comp (hfrom_an u)
  have hto_term : ∀ i, IsTermFun restrictedAnalyticDivFamily (toCube i) := fun i ↦
    (IsTermFun.const (ρ i)⁻¹).mul (isTermFun_sub (IsTermFun.proj i) (IsTermFun.const (z₀ i)))
  refine ⟨fun x ↦ (unitCube n).indicator (fun u ↦ f (fromCube u)) (fun i ↦ toCube i x),
    isTermFun_restrictedAnalytic hcomp_an hto_term, fun x hx ↦ ?_⟩
  have hmem : (fun i ↦ toCube i x) ∈ unitCube n := by
    rw [mem_unitCube_iff]
    intro i
    rw [← abs_le]
    dsimp only [toCube]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hρ i))]
    have h1 := hx i
    rw [← div_eq_inv_mul, div_le_one (hρ i)]
    exact h1
  dsimp only
  rw [Set.indicator_of_mem hmem]
  congr 1
  ext i
  dsimp only [fromCube, toCube]
  field_simp [(hρ i).ne']
  ring

private lemma analyticAt_mvPolynomial_eval' {N : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (z : Fin N → ℝ) : AnalyticAt ℝ (fun v : Fin N → ℝ ↦ MvPolynomial.eval v P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p q hp hq =>
    have heq : (fun v ↦ MvPolynomial.eval v (p + q)) =
        fun v ↦ MvPolynomial.eval v p + MvPolynomial.eval v q := by
      ext v; exact map_add (MvPolynomial.eval v) p q
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun v ↦ MvPolynomial.eval v (p * MvPolynomial.X i)) =
        fun v ↦ MvPolynomial.eval v p * v i := by
      ext v; simp [map_mul]
    rw [heq]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).analyticAt z)

private lemma analyticAt_finAppend' {m k : ℕ} (p : (Fin m → ℝ) × (Fin k → ℝ)) :
    AnalyticAt ℝ (fun q : (Fin m → ℝ) × (Fin k → ℝ) ↦ Fin.append q.1 q.2) p := by
  refine analyticAt_pi_iff.2 fun r ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · have heq : (fun q : (Fin m → ℝ) × (Fin k → ℝ) ↦ Fin.append q.1 q.2 (Fin.castAdd k i)) =
        fun q ↦ q.1 i := funext fun q ↦ Fin.append_left q.1 q.2 i
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).analyticAt p.1).comp
      analyticAt_fst
  · have heq : (fun q : (Fin m → ℝ) × (Fin k → ℝ) ↦ Fin.append q.1 q.2 (Fin.natAdd m j)) =
        fun q ↦ q.2 j := funext fun q ↦ Fin.append_right q.1 q.2 j
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).analyticAt p.2).comp
      analyticAt_snd

private lemma not_eventuallyEq_zero_mul_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {c : E}
    (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c)
    (hf0 : ¬ f =ᶠ[𝓝 c] 0) (hg0 : ¬ g =ᶠ[𝓝 c] 0) :
    ¬ (fun x ↦ f x * g x) =ᶠ[𝓝 c] 0 := by
  intro hmul
  obtain ⟨r₁, hr₁, hf_an⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨r₂, hr₂, hg_an⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  obtain ⟨r₃, hr₃, hmul_eq⟩ := Metric.eventually_nhds_iff.mp hmul
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hex : ∃ y ∈ Metric.ball c r, f y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (Filter.mem_of_superset (Metric.ball_mem_nhds c hr) fun y hy ↦ hall y hy)
  obtain ⟨y, hy_ball, hfy⟩ := hex
  have hg_zero_y : g =ᶠ[𝓝 y] 0 := by
    have hfy_ev : ∀ᶠ z in 𝓝 y, f z ≠ 0 :=
      (hf_an (lt_of_lt_of_le (Metric.mem_ball.mp hy_ball)
        (min_le_left _ _))).continuousAt.eventually_ne hfy
    have hball_nhds : Metric.ball c r ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy_ball
    filter_upwards [hfy_ev, hball_nhds] with z hfz hz_ball
    have hprod : f z * g z = 0 :=
      hmul_eq (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
    exact (mul_eq_zero.mp hprod).resolve_left hfz
  have hg_an_ball : AnalyticOnNhd ℝ g (Metric.ball c r) := fun z hz ↦
    hg_an (lt_of_lt_of_le (Metric.mem_ball.mp hz)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hg_eq_zero : Set.EqOn g 0 (Metric.ball c r) :=
    hg_an_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball c r).isPreconnected hy_ball hg_zero_y
  exact hg0 (Filter.mem_of_superset (Metric.ball_mem_nhds c hr) hg_eq_zero)

private lemma not_eventuallyEq_zero_finset_prod_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {c : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) c) (hf0 : ∀ i ∈ s, ¬ f i =ᶠ[𝓝 c] 0) :
    ¬ (fun x ↦ ∏ i ∈ s, f i x) =ᶠ[𝓝 c] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h0
    have := h0.self_of_nhds
    simp at this
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    have hprod_eq : (fun x ↦ ∏ i ∈ s, f i x) = ∏ i ∈ s, f i :=
      funext fun x ↦ (Finset.prod_apply x s f).symm
    have hprod_an : AnalyticAt ℝ (fun x ↦ ∏ i ∈ s, f i x) c := by
      rw [hprod_eq]
      exact Finset.analyticAt_prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact not_eventuallyEq_zero_mul_of_analyticAt
      (hf a (Finset.mem_insert_self a s)) hprod_an
      (hf0 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)))

/-! ### 2. Linear Coordinate Change and Real Weierstrass Preparation -/

private noncomputable def snocCLE (k' : ℕ) :
    ((Fin k' → ℝ) × ℝ) ≃L[ℝ] (Fin (k' + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  invFun y := (Fin.init y, y (Fin.last k'))
  left_inv p := by
    ext i
    · simp [Fin.init]
    · simp
  right_inv y := Fin.snoc_init_self y
  continuous_toFun := by
    refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_apply j.castSucc).prodMk
      (continuous_apply (Fin.last k'))

private lemma exists_weierstrass_coords {m k' : ℕ} {Active : Type*} [Finite Active]
    {F : Active → (Fin m → ℝ) × (Fin (k' + 1) → ℝ) → ℝ}
    {z₀ : Fin m → ℝ} {y₀ : Fin (k' + 1) → ℝ}
    (hF_an : ∀ α, AnalyticAt ℝ (F α) (z₀, y₀))
    (hF_nz : ∀ α, ¬ (fun y ↦ F α (z₀, y)) =ᶠ[𝓝 y₀] 0) :
    ∃ (A : ((Fin k' → ℝ) × ℝ) ≃L[ℝ] (Fin (k' + 1) → ℝ))
      (d : Active → ℕ)
      (c : ∀ α : Active, Fin (d α) → (Fin (m + k') → ℝ) → ℝ)
      (s_u : Active → SignType)
      (δ_z δ_y' δ_t r_y : ℝ),
      0 < δ_z ∧ 0 < δ_y' ∧ 0 < δ_t ∧ 0 < r_y ∧
      (∀ α i, AnalyticOnNhd ℝ (c α i)
        (ClosedBox (Fin.append z₀ (0 : Fin k' → ℝ))
          (Fin.append (fun _ : Fin m ↦ δ_z) (fun _ : Fin k' ↦ δ_y')))) ∧
      (∀ y ∈ Metric.closedBall y₀ r_y,
        (A.symm (y - y₀)).1 ∈ Metric.closedBall (0 : Fin k' → ℝ) δ_y' ∧
        |(A.symm (y - y₀)).2| ≤ δ_t) ∧
      (∀ (z : Fin m → ℝ) (z' : Fin k' → ℝ) (t : ℝ),
        z ∈ Metric.closedBall z₀ δ_z →
        z' ∈ Metric.closedBall (0 : Fin k' → ℝ) δ_y' →
        |t| ≤ δ_t →
        ∀ α : Active,
          SignType.sign (F α (z, y₀ + A (z', t))) =
            SignType.sign
              ((TauCeti.Polynomial.monicOfCoeff
                (fun i ↦ c α i (Fin.append z z'))).eval t) * s_u α) := by
  classical
  cases nonempty_fintype Active
  let G : (Fin (k' + 1) → ℝ) → ℝ := fun y ↦ ∏ α : Active, F α (z₀, y)
  have hF_slice_an : ∀ α, AnalyticAt ℝ (fun y ↦ F α (z₀, y)) y₀ := fun α ↦
    (hF_an α).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hG_an : AnalyticAt ℝ G y₀ := by
    have hG_eq : G = ∏ α : Active, fun y ↦ F α (z₀, y) :=
      funext fun y ↦ (Finset.prod_apply y Finset.univ fun α y ↦ F α (z₀, y)).symm
    rw [hG_eq]
    exact Finset.analyticAt_prod Finset.univ fun α _ ↦ hF_slice_an α
  have hG_nz : ¬ G =ᶠ[𝓝 y₀] 0 :=
    not_eventuallyEq_zero_finset_prod_of_analyticAt Finset.univ
      (fun α _ ↦ hF_slice_an α) (fun α _ ↦ hF_nz α)
  let φ : ((Fin k' → ℝ) × ℝ) → (Fin (k' + 1) → ℝ) := fun p ↦ y₀ + snocCLE k' p
  have hφ_an : AnalyticAt ℝ φ (0, 0) :=
    analyticAt_const.add ((snocCLE k').toContinuousLinearMap.analyticAt (0, 0))
  have hφ0 : φ (0, 0) = y₀ := by simp [φ]
  have hG0_an : AnalyticAt ℝ (G ∘ φ) (0, 0) := hG_an.comp_of_eq hφ_an hφ0
  have hG0_nz : ¬ (G ∘ φ) =ᶠ[𝓝 (0, 0)] 0 := by
    intro h0
    have hinv_cont : ContinuousAt (fun y : Fin (k' + 1) → ℝ ↦ (snocCLE k').symm (y - y₀)) y₀ :=
      ((snocCLE k').symm.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    have hinv0 : (snocCLE k').symm (y₀ - y₀) = ((0 : Fin k' → ℝ), (0 : ℝ)) := by
      rw [sub_self, map_zero]; rfl
    have hpull : ∀ᶠ y in 𝓝 y₀, G (φ ((snocCLE k').symm (y - y₀))) = 0 :=
      (hinv_cont.tendsto.mono_right (le_of_eq (congrArg 𝓝 hinv0))).eventually h0
    refine hG_nz (hpull.mono fun y hy ↦ ?_)
    simpa [φ, add_sub_cancel] using hy
  obtain ⟨L_cle, q, hLq, hord_top⟩ :=
    hG0_an.exists_continuousLinearEquiv_analyticOrderAt_ne_top hG0_nz
  have hq0 : q = (0, 0) := L_cle.injective (hLq.trans (map_zero L_cle).symm)
  subst hq0
  let A : ((Fin k' → ℝ) × ℝ) ≃L[ℝ] (Fin (k' + 1) → ℝ) := L_cle.trans (snocCLE k')
  have hprod_nz : ¬ (fun t : ℝ ↦ G (y₀ + A (0, t))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    intro h0
    exact hord_top (analyticOrderAt_eq_top.mpr h0)
  let zPart : (Fin (m + k') → ℝ) → (Fin m → ℝ) := fun zz' i ↦ zz' (Fin.castAdd k' i)
  let z'Part : (Fin (m + k') → ℝ) → (Fin k' → ℝ) := fun zz' j ↦ zz' (Fin.natAdd m j)
  let H : Active → (Fin (m + k') → ℝ) × ℝ → ℝ :=
    fun α p ↦ F α (zPart p.1, y₀ + A (z'Part p.1, p.2))
  let zz'₀ : Fin (m + k') → ℝ := Fin.append z₀ (0 : Fin k' → ℝ)
  have hzz'₀_left : zPart zz'₀ = z₀ := funext fun i ↦ Fin.append_left z₀ 0 i
  have hzz'₀_right : z'Part zz'₀ = 0 := funext fun j ↦ Fin.append_right z₀ 0 j
  have hH_an : ∀ α, AnalyticAt ℝ (H α) (zz'₀, 0) := fun α ↦ by
    have hzP₀ : AnalyticAt ℝ zPart zz'₀ :=
      analyticAt_pi_iff.2 fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + k') ↦ ℝ)
          (Fin.castAdd k' i)).analyticAt zz'₀
    have hzP : AnalyticAt ℝ (fun p : (Fin (m + k') → ℝ) × ℝ ↦ zPart p.1) (zz'₀, 0) :=
      hzP₀.comp_of_eq analyticAt_fst rfl
    have hz'P₀ : AnalyticAt ℝ z'Part zz'₀ :=
      analyticAt_pi_iff.2 fun j ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + k') ↦ ℝ)
          (Fin.natAdd m j)).analyticAt zz'₀
    have hz'P : AnalyticAt ℝ (fun p : (Fin (m + k') → ℝ) × ℝ ↦ z'Part p.1) (zz'₀, 0) :=
      hz'P₀.comp_of_eq analyticAt_fst rfl
    have hA_an : AnalyticAt ℝ
        (fun p : (Fin (m + k') → ℝ) × ℝ ↦ y₀ + A (z'Part p.1, p.2)) (zz'₀, 0) :=
      analyticAt_const.add ((A.toContinuousLinearMap.analyticAt _).comp (hz'P.prod analyticAt_snd))
    exact (hF_an α).comp_of_eq (hzP.prod hA_an) (by simp [hzz'₀_left, hzz'₀_right])
  have hH_ord_ne_top : ∀ α, analyticOrderAt (fun t : ℝ ↦ H α (zz'₀, t)) 0 ≠ ⊤ := by
    intro α htop
    have hα0 : (fun t : ℝ ↦ H α (zz'₀, t)) =ᶠ[𝓝 (0 : ℝ)] 0 := analyticOrderAt_eq_top.mp htop
    refine hprod_nz (hα0.mono fun t ht ↦ ?_)
    dsimp only [G]
    refine Finset.prod_eq_zero (Finset.mem_univ α) ?_
    simpa only [H, hzz'₀_left, hzz'₀_right, Pi.zero_apply] using ht
  have hord_nat : ∀ α, ∃ d : ℕ, analyticOrderAt (fun t : ℝ ↦ H α (zz'₀, t)) 0 = (d : ℕ∞) := by
    intro α
    cases h : analyticOrderAt (fun t : ℝ ↦ H α (zz'₀, t)) 0 with
    | top => exact absurd h (hH_ord_ne_top α)
    | coe d => exact ⟨d, rfl⟩
  choose d hd using hord_nat
  choose c u_w hc_an _ hu_an hu_ne hfac using fun α ↦
    (hH_an α).exists_weierstrassPreparation_real (hd α)
  have hrad_each : ∀ α : Active, ∃ ρ > 0,
      (∀ i : Fin (d α), AnalyticOnNhd ℝ (c α i) (Metric.closedBall zz'₀ ρ)) ∧
      (∀ p ∈ Metric.closedBall (zz'₀, (0 : ℝ)) ρ,
        H α p = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c α i p.1)).eval p.2 * u_w α p ∧
        SignType.sign (u_w α p) = SignType.sign (u_w α (zz'₀, 0))) := by
    intro α
    have hc_ev : ∀ᶠ zz' in 𝓝 zz'₀, ∀ i : Fin (d α), AnalyticAt ℝ (c α i) zz' :=
      eventually_all.mpr fun i ↦ (hc_an α i).eventually_analyticAt
    have hu_sign : ∀ᶠ p in 𝓝 (zz'₀, (0 : ℝ)),
        SignType.sign (u_w α p) = SignType.sign (u_w α (zz'₀, 0)) := by
      rcases lt_or_gt_of_ne (hu_ne α) with hneg | hpos
      · exact ((hu_an α).continuousAt.tendsto.eventually (Iio_mem_nhds hneg)).mono fun p hp ↦ by
          rw [sign_neg hp, sign_neg hneg]
      · exact ((hu_an α).continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)).mono fun p hp ↦ by
          rw [sign_pos hp, sign_pos hpos]
    obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff.mp hc_ev
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff.mp (hfac α)
    obtain ⟨r₃, hr₃, h3⟩ := Metric.eventually_nhds_iff.mp hu_sign
    let ρ : ℝ := min r₁ (min r₂ r₃) / 2
    have hρ : 0 < ρ := half_pos (lt_min hr₁ (lt_min hr₂ hr₃))
    refine ⟨ρ, hρ, fun i zz' hzz' ↦ ?_, fun p hp ↦ ?_⟩
    · have hd1 : dist zz' zz'₀ < r₁ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hzz')
          (lt_of_lt_of_le (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃))) (min_le_left _ _))
      exact h1 hd1 i
    · have hd2 : dist p (zz'₀, (0 : ℝ)) < r₂ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hp)
          (lt_of_lt_of_le (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃)))
            (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hd3 : dist p (zz'₀, (0 : ℝ)) < r₃ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hp)
          (lt_of_lt_of_le (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃)))
            (le_trans (min_le_right _ _) (min_le_right _ _)))
      refine ⟨by simpa only [sub_zero] using h2 hd2, h3 hd3⟩
  choose ρ hρ_pos hρ_an hρ_eq using hrad_each
  let δ : ℝ := if hne : (Finset.univ : Finset Active).Nonempty then
      (Finset.univ : Finset Active).inf' hne ρ
    else 1
  have hδ_pos : 0 < δ := by
    by_cases hne : (Finset.univ : Finset Active).Nonempty
    · simp only [δ, hne, ↓reduceDIte]
      obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_inf' hne ρ
      rw [hα]
      exact hρ_pos α
    · simp [δ, hne]
  have hδ_le : ∀ α : Active, δ ≤ ρ α := by
    intro α
    have hne : (Finset.univ : Finset Active).Nonempty := ⟨α, Finset.mem_univ α⟩
    simp only [δ, hne, ↓reduceDIte]
    exact Finset.inf'_le ρ (Finset.mem_univ α)
  let r_y : ℝ := δ / (‖(A.symm : (Fin (k' + 1) → ℝ) →L[ℝ] ((Fin k' → ℝ) × ℝ))‖ + 1)
  have hr_y_pos : 0 < r_y := div_pos hδ_pos (by positivity)
  refine ⟨A, d, c, fun α ↦ SignType.sign (u_w α (zz'₀, 0)), δ, δ, δ, r_y,
    hδ_pos, hδ_pos, hδ_pos, hr_y_pos, ?_, ?_, ?_⟩
  · intro α i
    refine (hρ_an α i).mono ?_
    refine (closedBox_subset_closedBall hδ_pos.le fun j ↦ ?_).trans
      (Metric.closedBall_subset_closedBall (hδ_le α))
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  · intro y hy
    have hy_norm : ‖y - y₀‖ ≤ r_y := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hAnorm : ‖A.symm (y - y₀)‖ ≤ δ := by
      have h1 := ContinuousLinearMap.le_opNorm
        (A.symm : (Fin (k' + 1) → ℝ) →L[ℝ] ((Fin k' → ℝ) × ℝ)) (y - y₀)
      have hdenom : 0 < ‖(A.symm : (Fin (k' + 1) → ℝ) →L[ℝ] ((Fin k' → ℝ) × ℝ))‖ + 1 := by
        positivity
      calc ‖A.symm (y - y₀)‖
          ≤ ‖(A.symm : (Fin (k' + 1) → ℝ) →L[ℝ] ((Fin k' → ℝ) × ℝ))‖ * ‖y - y₀‖ := h1
        _ ≤ ‖(A.symm : (Fin (k' + 1) → ℝ) →L[ℝ] ((Fin k' → ℝ) × ℝ))‖ * r_y :=
            mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
        _ ≤ (‖(A.symm : (Fin (k' + 1) → ℝ) →L[ℝ] ((Fin k' → ℝ) × ℝ))‖ + 1) * r_y := by
            nlinarith [hr_y_pos]
        _ = δ := mul_div_cancel₀ δ hdenom.ne'
    have hfst : ‖(A.symm (y - y₀)).1‖ ≤ δ := le_trans (norm_fst_le _) hAnorm
    have hsnd : |(A.symm (y - y₀)).2| ≤ δ := by
      simpa only [Real.norm_eq_abs] using le_trans (norm_snd_le _) hAnorm
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hfst, hsnd⟩
  · intro z z' t hz hz' ht α
    have hzz'_mem : Fin.append z z' ∈ Metric.closedBall zz'₀ (ρ α) := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (hρ_pos α).le]
      intro r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp only [zz'₀, Fin.append_left]
        exact le_trans ((dist_pi_le_iff hδ_pos.le).mp (Metric.mem_closedBall.mp hz) i) (hδ_le α)
      · simp only [zz'₀, Fin.append_right]
        exact le_trans ((dist_pi_le_iff hδ_pos.le).mp (Metric.mem_closedBall.mp hz') j) (hδ_le α)
    have hp_mem : (Fin.append z z', t) ∈ Metric.closedBall (zz'₀, (0 : ℝ)) (ρ α) := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      refine ⟨Metric.mem_closedBall.mp hzz'_mem, ?_⟩
      simpa only [Real.dist_eq, sub_zero] using le_trans ht (hδ_le α)
    obtain ⟨heq_H, hsign_u⟩ := hρ_eq α (Fin.append z z', t) hp_mem
    have hleft : zPart (Fin.append z z') = z := funext fun i ↦ Fin.append_left z z' i
    have hright : z'Part (Fin.append z z') = z' := funext fun j ↦ Fin.append_right z z' j
    have hF_eq : F α (z, y₀ + A (z', t)) = H α (Fin.append z z', t) := by
      simp only [H, hleft, hright]
    rw [hF_eq, heq_H, sign_mul, hsign_u]

/-! ### 3. One-Variable Weierstrass Elimination Step -/

/-- One-variable Weierstrass coordinate elimination: given the inductive QE + Puiseux selection
property for `k'` cube variables and a finite family `F` analytic at `(z₀, y₀)` with no vertical
slice identically zero at `y₀`, yields positive radii `δ_z, r_y` such that for any box `ClosedBox
z₀ ρ` inside `closedBall z₀ δ_z` and any `0 < r_y' ≤ r_y`, the local projection is QF-definable
in `Real.restrictedAnalyticDivFamily` and admits Puiseux witness selection. -/
theorem weierstrass_step_qe_and_puiseux {m k' : ℕ}
    (ih : ∀ {n M : ℕ} (F : Fin M → (Fin n → ℝ) × (Fin k' → ℝ) → ℝ)
      (Φ : (Fin M → SignType) → Prop),
      (∀ j, AnalyticOnNhd ℝ (F j) (unitCube n ×ˢ unitCube k')) →
      IsQFDefinableIn restrictedAnalyticDivFamily (CubeAnalyticProj F Φ) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n → ℝ → ℝ),
        (∀ i, IsPuiseuxWith p (g i)) →
        (∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ g i t) ∈ CubeAnalyticProj F Φ) →
        ∃ y : Fin k' → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
          ∀ᶠ t : ℝ in 𝓝[>] 0, (fun l ↦ y l t) ∈ unitCube k' ∧
            Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i t, fun l ↦ y l t))))
    {Active : Type*} [Finite Active]
    {F : Active → (Fin m → ℝ) × (Fin (k' + 1) → ℝ) → ℝ}
    (Φ : (Active → SignType) → Prop)
    {z₀ : Fin m → ℝ} {y₀ : Fin (k' + 1) → ℝ}
    (hF_an : ∀ α, AnalyticAt ℝ (F α) (z₀, y₀))
    (hF_nz : ∀ α, ¬ (fun y ↦ F α (z₀, y)) =ᶠ[𝓝 y₀] 0) :
    ∃ (δ_z r_y : ℝ), 0 < δ_z ∧ 0 < r_y ∧
      ∀ (ρ : Fin m → ℝ) (r_y' : ℝ),
        (∀ i, 0 < ρ i ∧ ρ i ≤ δ_z) → 0 < r_y' → r_y' ≤ r_y →
        let S : Set (Fin m → ℝ) :=
          {z : Fin m → ℝ | z ∈ ClosedBox z₀ ρ ∧
            ∃ y : Fin (k' + 1) → ℝ,
              y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
              Φ (fun α ↦ SignType.sign (F α (z, y)))}
        IsQFDefinableIn restrictedAnalyticDivFamily S ∧
        ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin m → ℝ → ℝ),
          (∀ i, IsPuiseuxWith p (g i)) →
          (∀ᶠ s : ℝ in 𝓝[>] 0, (fun i ↦ g i s) ∈ S) →
          ∃ y : Fin (k' + 1) → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
            ∀ᶠ s : ℝ in 𝓝[>] 0,
              (fun l ↦ y l s) ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
              Φ (fun α ↦ SignType.sign (F α (fun i ↦ g i s, fun l ↦ y l s))) := by
  classical
  cases nonempty_fintype Active
  obtain ⟨A, d, c, s_u, δ_z, δ_y', δ_t, r_y, hδ_z, hδ_y', hδ_t, hr_y,
    hc_an, hA_mem, hF_sign⟩ := exists_weierstrass_coords hF_an hF_nz
  refine ⟨δ_z, r_y, hδ_z, hr_y, fun ρ r_y' hρ hr_y' hr_y'_le ↦ ?_⟩
  let ParamIdx := (Σ α : Active, Fin (d α)) ⊕ Fin k'
  let P : ℕ := Fintype.card ParamIdx
  let eP : Fin P ≃ ParamIdx := (Fintype.equivFin ParamIdx).symm
  let polyLin : Fin (k' + 1) → MvPolynomial (Fin P ⊕ Unit) ℝ := fun l ↦
    (∑ i : Fin k',
      MvPolynomial.X (Sum.inl (eP.symm (Sum.inr i))) *
        MvPolynomial.C (A (Pi.single i 1, 0) l)) +
    MvPolynomial.X (Sum.inr ()) * MvPolynomial.C (A (0, 1) l)
  have heval_lin : ∀ (ξ : Fin P → ℝ) (t : ℝ) (l : Fin (k' + 1)),
      MvPolynomial.eval (Sum.elim ξ (fun _ ↦ t)) (polyLin l) =
        A (fun i ↦ ξ (eP.symm (Sum.inr i)), t) l := by
    intro ξ t l
    let z' : Fin k' → ℝ := fun i ↦ ξ (eP.symm (Sum.inr i))
    have hz'_eq : (z', t) = (∑ i : Fin k', z' i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
        t • ((0 : Fin k' → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · ext j
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp [Prod.snd_sum]
    have hA_expand :
        A ((∑ i : Fin k', z' i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
          t • ((0 : Fin k' → ℝ), (1 : ℝ))) l =
        (∑ i : Fin k', z' i * A (Pi.single i 1, 0) l) + t * A (0, 1) l := by
      rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
      simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    calc MvPolynomial.eval (Sum.elim ξ (fun _ ↦ t)) (polyLin l)
        = (∑ i : Fin k', z' i * A (Pi.single i 1, 0) l) + t * A (0, 1) l := by
            simp [polyLin, z', map_add, map_sum, map_mul]
      _ = A ((∑ i : Fin k', z' i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
            t • ((0 : Fin k' → ℝ), (1 : ℝ))) l := hA_expand.symm
      _ = A (z', t) l := by rw [← hz'_eq]
  let polyWeier : Active → MvPolynomial (Fin P ⊕ Unit) ℝ := fun α ↦
    MvPolynomial.X (Sum.inr ()) ^ d α +
      ∑ i : Fin (d α),
        MvPolynomial.X (Sum.inl (eP.symm (Sum.inl ⟨α, i⟩))) *
          MvPolynomial.X (Sum.inr ()) ^ (i : ℕ)
  have heval_weier : ∀ (ξ : Fin P → ℝ) (t : ℝ) (α : Active),
      MvPolynomial.eval (Sum.elim ξ (fun _ ↦ t)) (polyWeier α) =
        (TauCeti.Polynomial.monicOfCoeff
          (fun i ↦ ξ (eP.symm (Sum.inl ⟨α, i⟩)))).eval t := by
    intro ξ t α
    simp [polyWeier, TauCeti.Polynomial.eval_monicOfCoeff, map_add, map_sum, map_mul, map_pow]
  let S_semi : Set (Fin P ⊕ Unit → ℝ) :=
    {v | MvPolynomial.eval v (MvPolynomial.C (-δ_t)) ≤
            MvPolynomial.eval v (MvPolynomial.X (Sum.inr ())) ∧
          MvPolynomial.eval v (MvPolynomial.X (Sum.inr ())) ≤
            MvPolynomial.eval v (MvPolynomial.C δ_t)} ∩
    (⋂ l : Fin (k' + 1),
      {v | MvPolynomial.eval v (MvPolynomial.C (-1 - y₀ l)) ≤ MvPolynomial.eval v (polyLin l)} ∩
      {v | MvPolynomial.eval v (polyLin l) ≤ MvPolynomial.eval v (MvPolynomial.C (1 - y₀ l))} ∩
      {v | MvPolynomial.eval v (MvPolynomial.C (-r_y')) ≤ MvPolynomial.eval v (polyLin l)} ∩
      {v | MvPolynomial.eval v (polyLin l) ≤ MvPolynomial.eval v (MvPolynomial.C r_y')}) ∩
    {v | Φ fun α ↦ SignType.sign (MvPolynomial.eval v (polyWeier α)) * s_u α}
  have hS_semi : TauCeti.IsSemialgebraic S_semi := by
    refine ((TauCeti.isSemialgebraic_eval_le _ _).inter
      (TauCeti.isSemialgebraic_eval_le _ _)).inter ?_ |>.inter ?_
    · exact TauCeti.IsSemialgebraic.iInter fun l ↦
        (((TauCeti.isSemialgebraic_eval_le _ _).inter
          (TauCeti.isSemialgebraic_eval_le _ _)).inter
          (TauCeti.isSemialgebraic_eval_le _ _)).inter
          (TauCeti.isSemialgebraic_eval_le _ _)
    · exact TauCeti.isSemialgebraic_setOf_sign_eval polyWeier
        (fun sv ↦ Φ fun α ↦ sv α * s_u α)
  let S_proj : Set (Fin P → ℝ) := {ξ | ∃ t : Unit → ℝ, Sum.elim ξ t ∈ S_semi}
  have hS_proj : TauCeti.IsSemialgebraic S_proj := hS_semi.setOf_exists_sumElim
  obtain ⟨M', Q, Ψ, hS_proj_eq⟩ := hS_proj.exists_eq_setOf_sign_eval
  let Ξ : (Fin m → ℝ) × (Fin k' → ℝ) → (Fin P → ℝ) := fun p idx ↦
    match eP idx with
    | Sum.inl ⟨α, i⟩ => c α i (Fin.append p.1 p.2)
    | Sum.inr j => p.2 j
  have hS_semi_iff : ∀ (z : Fin m → ℝ) (z' : Fin k' → ℝ) (t : ℝ),
      z ∈ Metric.closedBall z₀ δ_z → z' ∈ Metric.closedBall (0 : Fin k' → ℝ) δ_y' →
      (Sum.elim (Ξ (z, z')) (fun _ ↦ t) ∈ S_semi ↔
        |t| ≤ δ_t ∧
        y₀ + A (z', t) ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
        Φ (fun α ↦ SignType.sign (F α (z, y₀ + A (z', t))))) := by
    intro z z' t hz hz'
    have hξ_lin : ∀ l : Fin (k' + 1),
        MvPolynomial.eval (Sum.elim (Ξ (z, z')) (fun _ ↦ t)) (polyLin l) = A (z', t) l := by
      intro l
      rw [heval_lin]
      have hz'eq : (fun i ↦ Ξ (z, z') (eP.symm (Sum.inr i))) = z' := funext fun i ↦ by simp [Ξ]
      rw [hz'eq]
    have hξ_weier : ∀ α : Active,
        MvPolynomial.eval (Sum.elim (Ξ (z, z')) (fun _ ↦ t)) (polyWeier α) =
          (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c α i (Fin.append z z'))).eval t := by
      intro α
      rw [heval_weier]
      congr 1
      ext i
      simp [Ξ]
    simp only [S_semi, mem_inter_iff, mem_ofPred_eq, mem_iInter, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Sum.elim_inr, hξ_lin, hξ_weier]
    constructor
    · rintro ⟨⟨⟨ht1, ht2⟩, hbox⟩, hΦ⟩
      have ht : |t| ≤ δ_t := abs_le.mpr ⟨ht1, ht2⟩
      refine ⟨ht, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_unitCube_iff]
        intro l
        obtain ⟨⟨⟨h1, h2⟩, _⟩, _⟩ := hbox l
        simp only [Pi.add_apply]
        exact ⟨by linarith, by linarith⟩
      · rw [Metric.mem_closedBall, dist_pi_le_iff hr_y'.le]
        intro l
        obtain ⟨⟨_, h3⟩, h4⟩ := hbox l
        simp only [Pi.add_apply, Real.dist_eq, add_sub_cancel_left]
        exact abs_le.mpr ⟨h3, h4⟩
      · convert hΦ using 1
        ext α
        exact hF_sign z z' t hz hz' ht α
    · rintro ⟨ht, ⟨hcube, hball⟩, hΦ⟩
      have ht' := abs_le.mp ht
      refine ⟨⟨ht', fun l ↦ ?_⟩, ?_⟩
      · have hc := mem_unitCube_iff.mp hcube l
        have hb := (dist_pi_le_iff hr_y'.le).mp (Metric.mem_closedBall.mp hball) l
        simp only [Pi.add_apply, Real.dist_eq, add_sub_cancel_left, abs_le] at hc hb
        exact ⟨⟨⟨by linarith, by linarith⟩, hb.1⟩, hb.2⟩
      · convert hΦ using 1
        ext α
        exact (hF_sign z z' t hz hz' ht α).symm
  have hS_iff_proj : ∀ z ∈ ClosedBox z₀ ρ,
      (∃ y : Fin (k' + 1) → ℝ,
        y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
        Φ (fun α ↦ SignType.sign (F α (z, y)))) ↔
      ∃ z' : Fin k' → ℝ, z' ∈ Metric.closedBall (0 : Fin k' → ℝ) δ_y' ∧
        Ξ (z, z') ∈ S_proj := by
    intro z hz
    have hz_ball : z ∈ Metric.closedBall z₀ δ_z :=
      closedBox_subset_closedBall hδ_z.le (fun i ↦ (hρ i).2) hz
    constructor
    · rintro ⟨y, hy, hΦ⟩
      obtain ⟨hz', ht⟩ := hA_mem y (Metric.closedBall_subset_closedBall hr_y'_le hy.2)
      refine ⟨(A.symm (y - y₀)).1, hz', fun _ ↦ (A.symm (y - y₀)).2, ?_⟩
      rw [hS_semi_iff z _ _ hz_ball hz']
      have hy_eq : y₀ + A ((A.symm (y - y₀)).1, (A.symm (y - y₀)).2) = y := by
        rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      rw [hy_eq]
      exact ⟨ht, hy, hΦ⟩
    · rintro ⟨z', hz', tfn, hmem⟩
      have hiff := (hS_semi_iff z z' (tfn ()) hz_ball hz').mp (by convert hmem using 1)
      exact ⟨y₀ + A (z', tfn ()), hiff.2.1, hiff.2.2⟩
  let fromZ : (Fin m → ℝ) → (Fin m → ℝ) := fun u i ↦ z₀ i + ρ i * u i
  let toZ : Fin m → (Fin m → ℝ) → ℝ := fun i z ↦ (ρ i)⁻¹ * (z i - z₀ i)
  let fromZ' : (Fin k' → ℝ) → (Fin k' → ℝ) := fun v j ↦ δ_y' * v j
  let Fnew : Fin M' → (Fin m → ℝ) × (Fin k' → ℝ) → ℝ :=
    fun q p ↦ MvPolynomial.eval (Ξ (fromZ p.1, fromZ' p.2)) (Q q)
  have hFnew_an : ∀ q, AnalyticOnNhd ℝ (Fnew q) (unitCube m ×ˢ unitCube k') := by
    intro q p hp
    have hfromZ₀ : AnalyticAt ℝ fromZ p.1 :=
      analyticAt_pi_iff.2 fun i ↦ analyticAt_const.add
        (analyticAt_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).analyticAt p.1))
    have hfromZ_an : AnalyticAt ℝ (fun uv : (Fin m → ℝ) × (Fin k' → ℝ) ↦ fromZ uv.1) p :=
      hfromZ₀.comp analyticAt_fst
    have hfromZ'₀ : AnalyticAt ℝ fromZ' p.2 :=
      analyticAt_pi_iff.2 fun j ↦ analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k' ↦ ℝ) j).analyticAt p.2)
    have hfromZ'_an : AnalyticAt ℝ (fun uv : (Fin m → ℝ) × (Fin k' → ℝ) ↦ fromZ' uv.2) p :=
      hfromZ'₀.comp analyticAt_snd
    have hbox_mem : Fin.append (fromZ p.1) (fromZ' p.2) ∈
        ClosedBox (Fin.append z₀ (0 : Fin k' → ℝ))
          (Fin.append (fun _ : Fin m ↦ δ_z) (fun _ : Fin k' ↦ δ_y')) := by
      intro r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp only [Fin.append_left, fromZ, add_sub_cancel_left, abs_mul, abs_of_pos (hρ i).1]
        have hu1 : |p.1 i| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp hp.1 i)
        exact le_trans (by nlinarith [(hρ i).1]) (hρ i).2
      · simp only [Fin.append_right, fromZ', Pi.zero_apply, sub_zero, abs_mul, abs_of_pos hδ_y']
        have hv1 : |p.2 j| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp hp.2 j)
        nlinarith [hδ_y']
    have hΞ_an : AnalyticAt ℝ
        (fun uv : (Fin m → ℝ) × (Fin k' → ℝ) ↦ Ξ (fromZ uv.1, fromZ' uv.2)) p := by
      refine analyticAt_pi_iff.2 fun idx ↦ ?_
      dsimp only [Ξ]
      cases hidx : eP idx with
      | inl αi =>
        rcases αi with ⟨α, i⟩
        exact (hc_an α i _ hbox_mem).comp_of_eq
          ((analyticAt_finAppend' (fromZ p.1, fromZ' p.2)).comp_of_eq
            (hfromZ_an.prod hfromZ'_an) rfl) rfl
      | inr j =>
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k' ↦ ℝ) j).analyticAt
          (fromZ' p.2)).comp_of_eq hfromZ'_an rfl
    exact (analyticAt_mvPolynomial_eval' (Q q) _).comp hΞ_an
  obtain ⟨hCube_qf, K₁, hK₁_pos, hCube_puis⟩ := ih Fnew Ψ hFnew_an
  obtain ⟨K₂, hK₂_pos, hSemi_puis⟩ := exists_uniform_puiseux_witness_of_semialgebraic hS_semi
  have htoZ_mem : ∀ z : Fin m → ℝ, z ∈ ClosedBox z₀ ρ ↔ (fun i ↦ toZ i z) ∈ unitCube m := by
    intro z
    rw [mem_closedBox_iff, mem_unitCube_iff]
    refine forall_congr' fun i ↦ ?_
    rw [← abs_le]
    dsimp only [toZ]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hρ i).1), ← div_eq_inv_mul, div_le_one (hρ i).1]
  have hfromZ_toZ : ∀ z : Fin m → ℝ, fromZ (fun i ↦ toZ i z) = z := by
    intro z; ext i; dsimp only [fromZ, toZ]; field_simp [(hρ i).1.ne']; ring
  have hfromZ'_iff : ∀ z' : Fin k' → ℝ,
      z' ∈ Metric.closedBall (0 : Fin k' → ℝ) δ_y' ↔
        ∃ v : Fin k' → ℝ, v ∈ unitCube k' ∧ fromZ' v = z' := by
    intro z'
    constructor
    · intro hz'
      refine ⟨fun j ↦ δ_y'⁻¹ * z' j, ?_, ?_⟩
      · rw [mem_unitCube_iff]
        intro j
        rw [← abs_le, abs_mul, abs_of_pos (inv_pos.mpr hδ_y'), ← div_eq_inv_mul, div_le_one hδ_y']
        have h := (dist_pi_le_iff hδ_y'.le).mp (Metric.mem_closedBall.mp hz') j
        simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using h
      · ext j; dsimp only [fromZ']; field_simp [hδ_y'.ne']
    · rintro ⟨v, hv, rfl⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff hδ_y'.le]
      intro j
      simp only [fromZ', Pi.zero_apply, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ_y']
      have hv1 : |v j| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp hv j)
      nlinarith [hδ_y']
  have hS_eq :
      {z : Fin m → ℝ | z ∈ ClosedBox z₀ ρ ∧
        ∃ y : Fin (k' + 1) → ℝ,
          y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
          Φ (fun α ↦ SignType.sign (F α (z, y)))} =
      {z : Fin m → ℝ | (fun i ↦ toZ i z) ∈ CubeAnalyticProj Fnew Ψ} := by
    ext z
    simp only [mem_ofPred_eq, mem_cubeAnalyticProj_iff, ← htoZ_mem z]
    refine and_congr_right fun hz ↦ ?_
    rw [hS_iff_proj z hz, hS_proj_eq]
    constructor
    · rintro ⟨z', hz', hΨ⟩
      obtain ⟨v, hv, rfl⟩ := (hfromZ'_iff z').mp hz'
      refine ⟨v, hv, ?_⟩
      simpa only [Fnew, hfromZ_toZ z, mem_ofPred_eq] using hΨ
    · rintro ⟨v, hv, hΨ⟩
      refine ⟨fromZ' v, (hfromZ'_iff _).mpr ⟨v, hv, rfl⟩, ?_⟩
      simpa only [Fnew, hfromZ_toZ z, mem_ofPred_eq] using hΨ
  constructor
  · rw [hS_eq]
    refine isQFDefinableIn_preimage_isTermFun hCube_qf fun i ↦ ?_
    exact (IsTermFun.const (ρ i)⁻¹).mul (isTermFun_sub (IsTermFun.proj i) (IsTermFun.const (z₀ i)))
  · refine ⟨K₁ * K₂, Nat.mul_pos hK₁_pos hK₂_pos, fun p hp g hg hev ↦ ?_⟩
    rw [hS_eq] at hev
    have hpK₁ : 0 < p * K₁ := Nat.mul_pos hp hK₁_pos
    have hpK₁K₂ : 0 < p * (K₁ * K₂) := Nat.mul_pos hp (Nat.mul_pos hK₁_pos hK₂_pos)
    have htoZ_puis : ∀ i : Fin m, IsPuiseuxWith p (fun s ↦ toZ i (fun r ↦ g r s)) := fun i ↦
      (isPuiseuxWith_const hp _).mul ((hg i).sub (isPuiseuxWith_const hp _))
    obtain ⟨v, hv_puis, hv_ev⟩ := hCube_puis p hp (fun i s ↦ toZ i (fun r ↦ g r s)) htoZ_puis hev
    let z'c : Fin k' → ℝ → ℝ := fun j s ↦ δ_y' * v j s
    have hz'c_puis : ∀ j, IsPuiseuxWith (p * K₁) (z'c j) := fun j ↦
      (isPuiseuxWith_const hpK₁ _).mul (hv_puis j)
    have hg_bdd : ∀ i, ∀ᶠ s : ℝ in 𝓝[>] 0, |g i s - z₀ i| ≤ ρ i := fun i ↦
      hev.mono fun s hs ↦ ((htoZ_mem (fun r ↦ g r s)).mpr hs.1) i
    have hv_bdd : ∀ j, ∀ᶠ s : ℝ in 𝓝[>] 0, |v j s| ≤ 1 := fun j ↦
      hv_ev.mono fun s hs ↦ abs_le.mpr (mem_unitCube_iff.mp hs.1 j)
    have hg_lim : ∀ i, ∃ a : ℝ, |a - z₀ i| ≤ ρ i ∧ Tendsto (g i) (𝓝[>] 0) (𝓝 a) := by
      intro i
      have hsub_puis : IsPuiseuxAtZero (fun s ↦ g i s - z₀ i) :=
        ((hg i).sub (isPuiseuxWith_const hp _)).toIsPuiseuxAtZero
      obtain ⟨d0, hd0, htend⟩ := hsub_puis.exists_tendsto_of_eventually_bdd (hg_bdd i)
      refine ⟨d0 + z₀ i, by simpa only [add_sub_cancel_right] using hd0, ?_⟩
      simpa only [sub_add_cancel] using htend.add (tendsto_const_nhds (x := z₀ i))
    choose a ha_bd ha_tend using hg_lim
    have hv_lim : ∀ j, ∃ b : ℝ, |b| ≤ 1 ∧ Tendsto (v j) (𝓝[>] 0) (𝓝 b) := fun j ↦
      (hv_puis j).toIsPuiseuxAtZero.exists_tendsto_of_eventually_bdd (hv_bdd j)
    choose b hb_bd hb_tend using hv_lim
    let limPt : Fin (m + k') → ℝ := Fin.append a (fun j ↦ δ_y' * b j)
    have hlimPt_mem : limPt ∈
        ClosedBox (Fin.append z₀ (0 : Fin k' → ℝ))
          (Fin.append (fun _ : Fin m ↦ δ_z) (fun _ : Fin k' ↦ δ_y')) := by
      intro r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp only [limPt, Fin.append_left]
        exact le_trans (ha_bd i) (hρ i).2
      · simp only [limPt, Fin.append_right, Pi.zero_apply, sub_zero, abs_mul, abs_of_pos hδ_y']
        nlinarith [hb_bd j, hδ_y']
    let gz' : Fin (m + k') → ℝ → ℝ := fun r s ↦ Fin.append (fun i ↦ g i s) (fun j ↦ z'c j s) r
    have hgz'_puis : ∀ r, IsPuiseuxWith (p * K₁) (gz' r) := fun r ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simpa only [gz', Fin.append_left] using (hg i).of_dvd (dvd_mul_right p K₁) hpK₁
      · simpa only [gz', Fin.append_right] using hz'c_puis j
    have hgz'_tend : ∀ r, Tendsto (gz' r) (𝓝[>] 0) (𝓝 (limPt r)) := fun r ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simpa only [gz', limPt, Fin.append_left] using ha_tend i
      · simpa only [gz', limPt, Fin.append_right, z'c] using
          tendsto_const_nhds.mul (hb_tend j)
    let ξc : Fin P → ℝ → ℝ := fun idx s ↦ Ξ (fun i ↦ g i s, fun j ↦ z'c j s) idx
    have hξc_puis : ∀ idx, IsPuiseuxWith (p * K₁) (ξc idx) := fun idx ↦ by
      dsimp only [ξc, Ξ]
      cases hidx : eP idx with
      | inl αi =>
        rcases αi with ⟨α, i⟩
        exact IsPuiseuxWith.comp_analyticAt hpK₁ (hc_an α i limPt hlimPt_mem) hgz'_puis hgz'_tend
      | inr j => exact hz'c_puis j
    have hex_semi : ∀ᶠ s : ℝ in 𝓝[>] 0,
        ∃ t : ℝ, Sum.elim (fun idx ↦ ξc idx s) (fun _ ↦ t) ∈ S_semi := by
      filter_upwards [hev, hv_ev] with s hs_mem ⟨hv_cube, hΨ⟩
      have hmem_proj : (fun idx ↦ ξc idx s) ∈ S_proj := by
        rw [hS_proj_eq]
        simpa only [Fnew, hfromZ_toZ, fromZ', ξc, z'c, mem_ofPred_eq] using hΨ
      obtain ⟨tfn, htfn⟩ := hmem_proj
      refine ⟨tfn (), ?_⟩
      convert htfn using 1
    obtain ⟨tc, htc_puis', htc_ev⟩ := hSemi_puis (p * K₁) hpK₁ hξc_puis hex_semi
    have htc_puis : IsPuiseuxWith (p * (K₁ * K₂)) tc := by
      simpa only [mul_assoc] using htc_puis'
    have hz'c_puis' : ∀ j, IsPuiseuxWith (p * (K₁ * K₂)) (z'c j) := fun j ↦
      (hz'c_puis j).of_dvd ⟨K₂, by ring⟩ hpK₁K₂
    let yc : Fin (k' + 1) → ℝ → ℝ := fun l s ↦ y₀ l + A (fun j ↦ z'c j s, tc s) l
    have hyc_puis : ∀ l, IsPuiseuxWith (p * (K₁ * K₂)) (yc l) := fun l ↦ by
      have hrew : yc l = fun s ↦ y₀ l +
          ((∑ j : Fin k', z'c j s * A (Pi.single j 1, 0) l) + tc s * A (0, 1) l) := by
        ext s
        dsimp only [yc]
        congr 1
        have heq := heval_lin (fun idx ↦ Ξ (fun i ↦ g i s, fun j ↦ z'c j s) idx) (tc s) l
        have hz'eq : (fun j ↦ Ξ (fun i ↦ g i s, fun j ↦ z'c j s) (eP.symm (Sum.inr j))) =
            fun j ↦ z'c j s := funext fun j ↦ by simp [Ξ]
        rw [hz'eq] at heq
        rw [← heq]
        simp [polyLin, Ξ, map_add, map_sum, map_mul]
      rw [hrew]
      refine (isPuiseuxWith_const hpK₁K₂ _).add ?_
      refine IsPuiseuxWith.add ?_ (htc_puis.mul (isPuiseuxWith_const hpK₁K₂ _))
      exact IsPuiseuxWith.sum hpK₁K₂ Finset.univ fun j _ ↦
        (hz'c_puis' j).mul (isPuiseuxWith_const hpK₁K₂ _)
    refine ⟨yc, hyc_puis, ?_⟩
    filter_upwards [hev, hv_ev, htc_ev] with s hs_mem ⟨hv_cube, _⟩ ht_semi
    have hz_box : (fun i ↦ g i s) ∈ ClosedBox z₀ ρ := (htoZ_mem _).mpr hs_mem.1
    have hz_ball : (fun i ↦ g i s) ∈ Metric.closedBall z₀ δ_z :=
      closedBox_subset_closedBall hδ_z.le (fun i ↦ (hρ i).2) hz_box
    have hz'_ball : (fun j ↦ z'c j s) ∈ Metric.closedBall (0 : Fin k' → ℝ) δ_y' :=
      (hfromZ'_iff _).mpr ⟨fun j ↦ v j s, hv_cube, rfl⟩
    have hres := (hS_semi_iff (fun i ↦ g i s) (fun j ↦ z'c j s) (tc s) hz_ball hz'_ball).mp ht_semi
    exact hres.2

end Real
