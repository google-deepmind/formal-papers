/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Sign.Defs

import PaperLib.Analysis.AnalyticOMinimality.NoetherianFactor
import PaperLib.Analysis.AnalyticOMinimality.PolynomialRootTerms
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Basic.Sign.Basic
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Analytic Cube Skolemization in $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Proves the analytic cube Skolemization theorem (`Real.exists_termFun_cube_skolem`): for any finite
family of real analytic functions $f_1, \dots, f_s$ on a neighborhood of
$[-1, 1]^n \times [-1, 1]^k$, there exist finitely many `anPowerFamily ⊥`-term functions
$w_1, \dots, w_M : \mathbb{R}^n \to \mathbb{R}^k$ such that every
$(x, y) \in [-1, 1]^n \times [-1, 1]^k$ admits a witness $w_m(x) \in [-1, 1]^k$ matching the signs
of all $f_i(x, y)$ simultaneously.

The proof proceeds by induction on $k$, combining:
1. Local Noetherian factorization (`Real.exists_noetherian_factorization`) to reduce to finite
   families whose fibers at the basepoint are not identically zero.
2. Simultaneous linear coordinate change
   (`AnalyticAt.exists_continuousLinearEquiv_analyticOrderAt_ne_top`) and real Weierstrass
   preparation (`AnalyticAt.exists_weierstrassPreparation_real`) to replace each function by a
   monic polynomial in one variable $t$ times a sign-constant unit.
3. Semialgebraic quantifier elimination over $t \in [-\eta, \eta]$ (`TauCeti.IsSemialgebraic`)
   to reduce the existential condition in $t$ to signs of finitely many analytic functions of
   $k$ variables, solved by the induction hypothesis.
4. Polynomial root term Skolemization (`Real.exists_termFun_witness_poly_interval`) to recover
   the $t$-coordinate witness as an `anPowerFamily ⊥`-term function.

## Main declarations

* `Real.exists_termFun_cube_skolem`: finite term-function Skolemization for real analytic families
  on $[-1, 1]^n \times [-1, 1]^k$.
-/

open scoped Topology
open Filter Metric Set FirstOrder.Language

public section

namespace Real

/-! ### Auxiliary Helpers -/

section Helpers

private lemma nonneg_of_sign_eq {a b : ℝ} (ha : 0 ≤ a)
    (h : SignType.sign b = SignType.sign a) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  rw [_root_.sign_neg hb] at h
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp at h
  · rw [_root_.sign_pos hpos] at h
    exact absurd h (by decide)

private lemma not_eventuallyEq_zero_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hf0 : ¬ f =ᶠ[𝓝 p] 0) (hg0 : ¬ g =ᶠ[𝓝 p] 0) :
    ¬ (fun y ↦ f y * g y) =ᶠ[𝓝 p] 0 := by
  intro hfg
  have hev : ∀ᶠ y in 𝓝 p, AnalyticAt ℝ f y ∧ AnalyticAt ℝ g y ∧ f y * g y = 0 := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt, hfg] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hf_on : AnalyticOnNhd ℝ f (ball p r) := fun y hy ↦ (hball hy).1
  have hg_on : AnalyticOnNhd ℝ g (ball p r) := fun y hy ↦ (hball hy).2.1
  have hq : ∃ q ∈ ball p r, f q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (Filter.eventually_of_mem (ball_mem_nhds p hr) hall)
  obtain ⟨q, hq_mem, hfq⟩ := hq
  have hg_q : g =ᶠ[𝓝 q] 0 := by
    have hfq_ev : ∀ᶠ y in 𝓝 q, f y ≠ 0 :=
      (hf_on q hq_mem).continuousAt.eventually_ne hfq
    filter_upwards [hfq_ev, isOpen_ball.mem_nhds hq_mem] with y hfy hyb
    exact (mul_eq_zero.1 (hball hyb).2.2).resolve_left hfy
  have hg_all : ∀ y ∈ ball p r, g y = 0 := fun y hy ↦
    hg_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball p r).isPreconnected hq_mem hg_q hy
  exact hg0 (Filter.eventually_of_mem (ball_mem_nhds p hr) hg_all)

private lemma not_eventuallyEq_zero_finset_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {g : ι → E → ℝ} {p : E}
    (hg : ∀ i ∈ s, AnalyticAt ℝ (g i) p) (h0 : ∀ i ∈ s, ¬ g i =ᶠ[𝓝 p] 0) :
    ¬ (fun y ↦ ∏ i ∈ s, g i y) =ᶠ[𝓝 p] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have h1 : (1 : ℝ) = 0 := by simpa using h.eq_of_nhds
    exact one_ne_zero h1
  | @insert a t ha ih =>
    have hEq : (fun y ↦ ∏ i ∈ insert a t, g i y) = fun y ↦ g a y * ∏ i ∈ t, g i y := by
      funext y; exact Finset.prod_insert ha
    rw [hEq]
    refine not_eventuallyEq_zero_mul (hg a (Finset.mem_insert_self a t))
      (Finset.analyticAt_fun_prod t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (h0 a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)))

/-- Continuous linear equivalence `((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ)` given
by `Fin.snoc`. -/
private def finSnocCLE (k : ℕ) : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last k))
  left_inv p := by ext i <;> simp
  right_inv y := Fin.snoc_init_self y
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using continuous_snd
    · simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_apply (Fin.castSucc j)).prodMk
      (continuous_apply (Fin.last k))

private lemma cle_coord_decomp {k : ℕ}
    (A : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (u : Fin k → ℝ) (t : ℝ) (j : Fin (k + 1)) :
    A (u, t) j = (∑ i : Fin k, u i * A (Pi.single i 1, 0) j) + t * A (0, 1) j := by
  have hp : (u, t) = (∑ i : Fin k, u i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
      t • ((0 : Fin k → ℝ), (1 : ℝ)) := by
    ext l
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
      rw [Finset.sum_eq_single l]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Prod.snd_sum]
  conv_lhs => rw [hp]
  rw [map_add, map_sum, map_smul]
  simp_rw [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma cle_coord_affine_t {k : ℕ}
    (A : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (u : Fin k → ℝ) (t : ℝ) (j : Fin (k + 1)) :
    A (u, t) j = A (u, 0) j + A (0, 1) j * t := by
  have hp : (u, t) = (u, 0) + t • ((0 : Fin k → ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma isTermFun_cle_apply {n k : ℕ}
    (A : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    {u : Fin k → (Fin n → ℝ) → ℝ} {t : (Fin n → ℝ) → ℝ}
    (hu : ∀ i, IsTermFun (anPowerFamily ⊥) (u i)) (ht : IsTermFun (anPowerFamily ⊥) t)
    (j : Fin (k + 1)) :
    IsTermFun (anPowerFamily ⊥) (fun x ↦ A (fun i ↦ u i x, t x) j) := by
  have hEq : (fun x ↦ A (fun i ↦ u i x, t x) j) =
      fun x ↦ (∑ i : Fin k, u i x * A (Pi.single i 1, 0) j) + t x * A (0, 1) j := by
    funext x; exact cle_coord_decomp A (fun i ↦ u i x) (t x) j
  rw [hEq]
  exact (isTermFun_sum Finset.univ (fun i x ↦ u i x * A (Pi.single i 1, 0) j)
    fun i _ ↦ (hu i).mul (IsTermFun.const _)).add (ht.mul (IsTermFun.const _))

private lemma mem_closedBall_sum_iff {p k : ℕ} {a a₀ : Fin p → ℝ} {u u₀ : Fin k → ℝ}
    {r : ℝ} (hr : 0 ≤ r) :
    Sum.elim a u ∈ closedBall (Sum.elim a₀ u₀) r ↔
      a ∈ closedBall a₀ r ∧ u ∈ closedBall u₀ r := by
  simp only [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩
  · rintro ⟨ha, hu⟩ (i | j)
    · exact ha i
    · exact hu j

private lemma mem_closedBall_append_iff {p k : ℕ} {a a₀ : Fin p → ℝ}
    {u u₀ : Fin k → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    Fin.append a u ∈ closedBall (Fin.append a₀ u₀) r ↔
      a ∈ closedBall a₀ r ∧ u ∈ closedBall u₀ r := by
  simp only [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Fin.append_left] using h (Fin.castAdd k i)
    · simpa [Fin.append_right] using h (Fin.natAdd p j)
  · rintro ⟨ha, hu⟩ m
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
    · simpa [Fin.append_left] using ha i
    · simpa [Fin.append_right] using hu j

private lemma comp_finSumFinEquiv_append {p k : ℕ} (a : Fin p → ℝ) (u : Fin k → ℝ) :
    (Fin.append a u) ∘ finSumFinEquiv = Sum.elim a u := by
  ext (i | j)
  · simp [finSumFinEquiv_apply_left, Fin.append_left]
  · simp [finSumFinEquiv_apply_right, Fin.append_right]

private lemma exists_isTermFun_eqOn_closedBall_sum {p k : ℕ}
    {g : (Fin p ⊕ Fin k → ℝ) → ℝ} {a₀ : Fin p → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg : AnalyticOnNhd ℝ g (closedBall (Sum.elim a₀ 0) r₀)) :
    ∃ h : (Fin (p + k) → ℝ) → ℝ,
      IsTermFun (anPowerFamily ⊥) h ∧
      ∀ a ∈ closedBall a₀ r₀, ∀ u ∈ closedBall (0 : Fin k → ℝ) r₀,
        h (Fin.append a u) = g (Sum.elim a u) := by
  let L : (Fin (p + k) → ℝ) →L[ℝ] (Fin p ⊕ Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v ∘ finSumFinEquiv
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hL_ball : ∀ v ∈ closedBall (Fin.append a₀ 0) r₀,
      L v ∈ closedBall (Sum.elim a₀ 0) r₀ := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr₀.le] at hv ⊢
    rintro (i | j)
    · simpa [L, finSumFinEquiv_apply_left, Fin.append_left] using hv (Fin.castAdd k i)
    · simpa [L, finSumFinEquiv_apply_right, Fin.append_right] using hv (Fin.natAdd p j)
  have hcomp_an : AnalyticOnNhd ℝ (fun v ↦ g (L v)) (closedBall (Fin.append a₀ 0) r₀) :=
    fun v hv ↦ (hg (L v) (hL_ball v hv)).comp (L.analyticAt v)
  obtain ⟨h, hh_term, hh_eq⟩ := exists_isTermFun_eqOn_closedBall_of_analyticOnNhd hr₀ hcomp_an
  refine ⟨h, hh_term, fun a ha u hu ↦ ?_⟩
  have hmem : Fin.append a u ∈ closedBall (Fin.append a₀ 0) r₀ :=
    (mem_closedBall_append_iff hr₀.le).2 ⟨ha, hu⟩
  simpa [L, comp_finSumFinEquiv_append] using hh_eq hmem

private lemma add_smul_mem_closedBall_of_unitCube {n : ℕ} {c x : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ unitCube n) : c + r • x ∈ closedBall c r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  have hi : |x i| ≤ 1 := abs_le.2 (hx i (Set.mem_univ i))
  nlinarith

private lemma inv_smul_sub_mem_unitCube {n : ℕ} {c x : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ closedBall c r) :
    (fun i ↦ r⁻¹ * (x i - c i)) ∈ unitCube n := by
  intro i _
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le] at hx
  have hi : |x i - c i| ≤ r := by simpa [Real.norm_eq_abs] using hx i
  have habs : |r⁻¹ * (x i - c i)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
    exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hr.le)).trans (by simp [hr.ne'])
  exact abs_le.1 habs

private lemma analyticAt_sumElim_rescale {p k : ℕ} (a₀ : Fin p → ℝ) (r₀ : ℝ)
    (q : (Fin p → ℝ) × (Fin k → ℝ)) :
    AnalyticAt ℝ
      (fun w : (Fin p → ℝ) × (Fin k → ℝ) ↦
        Sum.elim (a₀ + r₀ • w.1) (r₀ • w.2)) q := by
  let L : ((Fin p → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin p ⊕ Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ Sum.elim (r₀ • w.1) (r₀ • w.2)
        map_add' := fun w₁ w₂ ↦ by ext (i | j) <;> simp [smul_add]
        map_smul' := fun s w ↦ by
          ext (i | j) <;> (simp [RingHom.id_apply]; ring) }
  have hEq :
      (fun w : (Fin p → ℝ) × (Fin k → ℝ) ↦
        Sum.elim (a₀ + r₀ • w.1) (r₀ • w.2)) =
      fun w ↦ Sum.elim a₀ 0 + L w := by
    funext w; ext (i | j) <;> simp [L]
  rw [hEq]
  exact analyticAt_const.add (L.analyticAt q)

end Helpers

/-! ### Local Non-Degenerate Skolemization Step -/

section LocalNondeg

/-- Local Skolemization step under non-degeneracy: given analytic functions $G_i(a, y)$ at
$(a_0, 0)$ whose fibers $y \mapsto G_i(a_0, y)$ do not vanish identically near $0$, and assuming
analytic cube Skolemization in dimension $k$, there exist finitely many `anPowerFamily ⊥`-term
witnesses in dimension $k + 1$ valid on a product of closed balls around $(a_0, 0)$. -/
private theorem exists_termFun_local_nondeg_skolem {k p m : ℕ}
    (ih : ∀ {n' s' : ℕ} (F : Fin s' → (Fin n' → ℝ) × (Fin k → ℝ) → ℝ),
      (∀ i, AnalyticOnNhd ℝ (F i) (unitCube n' ×ˢ unitCube k)) →
      ∃ (M : ℕ) (w : Fin M → Fin k → (Fin n' → ℝ) → ℝ),
        (∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j)) ∧
        (∀ x ∈ unitCube n', ∀ y ∈ unitCube k,
          ∃ idx : Fin M, (fun j ↦ w idx j x) ∈ unitCube k ∧
            ∀ i : Fin s',
              SignType.sign (F i (x, fun j ↦ w idx j x)) = SignType.sign (F i (x, y))))
    {a₀ : Fin p → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (G : Fin m → (Fin p → ℝ) × (Fin (k + 1) → ℝ) → ℝ)
    (hG : ∀ i, AnalyticAt ℝ (G i) (a₀, 0))
    (hG_nd : ∀ i, ¬ (fun y ↦ G i (a₀, y)) =ᶠ[𝓝 (0 : Fin (k + 1) → ℝ)] 0) :
    ∃ (r_a δ_loc : ℝ), 0 < r_a ∧ 0 < δ_loc ∧ δ_loc ≤ δ₁ ∧
      ∃ (M : ℕ) (w : Fin M → Fin (k + 1) → (Fin p → ℝ) → ℝ),
        (∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j)) ∧
        (∀ a ∈ closedBall a₀ r_a, ∀ y ∈ closedBall (0 : Fin (k + 1) → ℝ) δ_loc,
          ∃ idx : Fin M, (fun j ↦ w idx j a) ∈ closedBall (0 : Fin (k + 1) → ℝ) δ₁ ∧
            ∀ i : Fin m,
              SignType.sign (G i (a, fun j ↦ w idx j a)) = SignType.sign (G i (a, y))) := by
  classical
  let e : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) := finSnocCLE k
  have hGe_an : ∀ i : Fin m, AnalyticAt ℝ (fun q ↦ G i (a₀, e q)) 0 := fun i ↦
    (hG i).comp_of_eq (analyticAt_const.prod (e.analyticAt 0)) (by simp)
  have hGe_nd : ∀ i : Fin m,
      ¬ (fun q ↦ G i (a₀, e q)) =ᶠ[𝓝 (0 : (Fin k → ℝ) × ℝ)] 0 := by
    intro i h0
    apply hG_nd i
    have htend :
        Tendsto e.symm (𝓝 (0 : Fin (k + 1) → ℝ)) (𝓝 (0 : (Fin k → ℝ) × ℝ)) := by
      rw [← map_zero e.symm]
      exact e.symm.continuous.continuousAt
    have hcomp : ∀ᶠ y in 𝓝 (0 : Fin (k + 1) → ℝ), G i (a₀, e (e.symm y)) = 0 :=
      h0.comp_tendsto htend
    filter_upwards [hcomp] with y hy
    simpa using hy
  have hprod_an : AnalyticAt ℝ (fun q ↦ ∏ i : Fin m, G i (a₀, e q)) 0 :=
    Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hGe_an i
  have hprod_nd :
      ¬ (fun q ↦ ∏ i : Fin m, G i (a₀, e q)) =ᶠ[𝓝 (0 : (Fin k → ℝ) × ℝ)] 0 :=
    not_eventuallyEq_zero_finset_prod Finset.univ (fun i _ ↦ hGe_an i) (fun i _ ↦ hGe_nd i)
  obtain ⟨L, q₀, hLq₀, hord_prod⟩ :=
    hprod_an.exists_continuousLinearEquiv_analyticOrderAt_ne_top hprod_nd
  have hq₀ : q₀ = 0 := L.injective (hLq₀.trans (map_zero L).symm)
  subst hq₀
  let A : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) := L.trans e
  have hord_i : ∀ i : Fin m,
      analyticOrderAt (fun t : ℝ ↦ G i (a₀, A (0, t))) 0 ≠ ⊤ := by
    intro i htop
    apply hord_prod
    rw [analyticOrderAt_eq_top] at htop ⊢
    filter_upwards [htop] with t ht
    exact Finset.prod_eq_zero (Finset.mem_univ i) ht
  choose d hd using fun i : Fin m ↦ WithTop.ne_top_iff_exists.1 (hord_i i)
  have hd_eq : ∀ i : Fin m, analyticOrderAt (fun t : ℝ ↦ G i (a₀, A (0, t))) 0 = d i :=
    fun i ↦ (hd i).symm
  -- Apply real Weierstrass preparation to each `G i` in coordinates `(a, u, t)`.
  let f_prep : Fin m → ((Fin p ⊕ Fin k → ℝ) × ℝ) → ℝ :=
    fun i q ↦ G i (q.1 ∘ Sum.inl, A (q.1 ∘ Sum.inr, q.2))
  have hf_prep_an : ∀ i : Fin m, AnalyticAt ℝ (f_prep i) (Sum.elim a₀ 0, 0) := by
    intro i
    let mapCLM :
        ((Fin p ⊕ Fin k → ℝ) × ℝ) →L[ℝ] ((Fin p → ℝ) × (Fin (k + 1) → ℝ)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q ↦ (q.1 ∘ Sum.inl, A (q.1 ∘ Sum.inr, q.2))
          map_add' := fun q₁ q₂ ↦ by
            have h : ((q₁.1 + q₂.1) ∘ Sum.inr, q₁.2 + q₂.2) =
                (q₁.1 ∘ Sum.inr, q₁.2) + (q₂.1 ∘ Sum.inr, q₂.2) := by ext <;> simp
            ext j
            · rfl
            · change A ((q₁.1 + q₂.1) ∘ Sum.inr, q₁.2 + q₂.2) j = _
              rw [h, map_add, Pi.add_apply]; rfl
          map_smul' := fun s q ↦ by
            have h : ((s • q.1) ∘ Sum.inr, s • q.2) = s • (q.1 ∘ Sum.inr, q.2) := by
              ext <;> simp
            ext j
            · rfl
            · change A ((s • q.1) ∘ Sum.inr, s • q.2) j = _
              rw [h, map_smul, Pi.smul_apply, RingHom.id_apply]; rfl }
    have hval : mapCLM (Sum.elim a₀ 0, 0) = (a₀, 0) := by
      have h0 : Sum.elim a₀ (0 : Fin k → ℝ) ∘ Sum.inr = 0 := by ext l; rfl
      ext j
      · rfl
      · change A (Sum.elim a₀ 0 ∘ Sum.inr, 0) j = 0
        rw [h0]
        exact congrFun (map_zero A) j
    exact (hG i).comp_of_eq (mapCLM.analyticAt (Sum.elim a₀ 0, 0)) hval
  have hf_prep_ord : ∀ i : Fin m,
      analyticOrderAt (fun t : ℝ ↦ f_prep i (Sum.elim a₀ 0, t)) 0 = d i := by
    intro i
    convert hd_eq i using 2
    ext t
    have h1 : Sum.elim a₀ (0 : Fin k → ℝ) ∘ Sum.inl = a₀ := by ext l; rfl
    have h2 : Sum.elim a₀ (0 : Fin k → ℝ) ∘ Sum.inr = 0 := by ext l; rfl
    simp [f_prep, h1, h2]
  choose c u_unit hc_an _ hu_an hu_ne hf_eq using fun i : Fin m ↦
    (hf_prep_an i).exists_weierstrassPreparation_real (hf_prep_ord i)
  -- Pick common radii `r₀ > 0` and `η > 0` for Weierstrass preparation and constant unit signs.
  have hu_sign_ev : ∀ i : Fin m, ∀ᶠ q in 𝓝 (Sum.elim a₀ (0 : Fin k → ℝ), (0 : ℝ)),
      SignType.sign (u_unit i q) = SignType.sign (u_unit i (Sum.elim a₀ 0, 0)) := by
    intro i
    rcases lt_or_gt_of_ne (hu_ne i) with hneg | hpos
    · filter_upwards [(hu_an i).continuousAt.eventually (isOpen_Iio.mem_nhds hneg)] with q hq
      rw [_root_.sign_neg hq, _root_.sign_neg hneg]
    · filter_upwards [(hu_an i).continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)] with q hq
      rw [_root_.sign_pos hq, _root_.sign_pos hpos]
  have hc_ev : ∀ᶠ z in 𝓝 (Sum.elim a₀ (0 : Fin k → ℝ)),
      ∀ (i : Fin m) (r : Fin (d i)), AnalyticAt ℝ (c i r) z :=
    Filter.eventually_all.2 fun i ↦
      Filter.eventually_all.2 fun r ↦ (hc_an i r).eventually_analyticAt
  have hprep_ev : ∀ᶠ q in 𝓝 (Sum.elim a₀ (0 : Fin k → ℝ), (0 : ℝ)),
      ∀ i : Fin m,
        f_prep i q =
          (TauCeti.Polynomial.monicOfCoeff (fun r ↦ c i r q.1)).eval q.2 * u_unit i q ∧
        SignType.sign (u_unit i q) = SignType.sign (u_unit i (Sum.elim a₀ 0, 0)) :=
    Filter.eventually_all.2 fun i ↦ by
      filter_upwards [hf_eq i, hu_sign_ev i] with q h1 h2
      simpa using And.intro h1 h2
  obtain ⟨r₁, hr₁, hc_ball⟩ := Metric.eventually_nhds_iff.1 hc_ev
  obtain ⟨r₂, hr₂, hprep_ball⟩ := Metric.eventually_nhds_iff.1 hprep_ev
  let r₀ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr₁) (half_pos hr₂)
  let η : ℝ := r₀
  have hη : 0 < η := hr₀
  have hc_an_cb : ∀ (i : Fin m) (r : Fin (d i)),
      AnalyticOnNhd ℝ (c i r) (closedBall (Sum.elim a₀ 0) r₀) := fun i r z hz ↦
    hc_ball (lt_of_le_of_lt (mem_closedBall.1 hz)
      ((min_le_left _ _).trans_lt (half_lt_self hr₁))) i r
  have hprep_cb :
      ∀ z ∈ closedBall (Sum.elim a₀ (0 : Fin k → ℝ)) r₀, ∀ t ∈ Icc (-η) η,
      ∀ i : Fin m,
        f_prep i (z, t) =
          (TauCeti.Polynomial.monicOfCoeff (fun r ↦ c i r z)).eval t * u_unit i (z, t) ∧
        SignType.sign (u_unit i (z, t)) = SignType.sign (u_unit i (Sum.elim a₀ 0, 0)) := by
    intro z hz t ht i
    have hdist : dist (z, t) (Sum.elim a₀ (0 : Fin k → ℝ), (0 : ℝ)) < r₂ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · exact (mem_closedBall.1 hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
      · have htabs : |t| ≤ r₀ := abs_le.2 ht
        simpa [Real.dist_eq] using htabs.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
    exact hprep_ball hdist i
  -- Choose `δ_loc ∈ (0, δ₁]` so `A.symm` maps `closedBall 0 δ_loc` into the prep box.
  have hA_pre : ∀ᶠ y in 𝓝 (0 : Fin (k + 1) → ℝ),
      (A.symm y).1 ∈ ball (0 : Fin k → ℝ) r₀ ∧ (A.symm y).2 ∈ Ioo (-η) η := by
    have hcont := A.symm.continuous.continuousAt (x := (0 : Fin (k + 1) → ℝ))
    have hopen : IsOpen (ball (0 : Fin k → ℝ) r₀ ×ˢ Ioo (-η) η) :=
      isOpen_ball.prod isOpen_Ioo
    have hmem : A.symm 0 ∈ ball (0 : Fin k → ℝ) r₀ ×ˢ Ioo (-η) η := by
      simp [map_zero, hr₀, hη]
    exact hcont.eventually (hopen.mem_nhds hmem)
  obtain ⟨r₃, hr₃, hA_ball⟩ := Metric.eventually_nhds_iff.1 hA_pre
  let δ_loc : ℝ := min δ₁ (r₃ / 2)
  have hδ_loc_pos : 0 < δ_loc := lt_min hδ₁ (half_pos hr₃)
  have hδ_loc_le : δ_loc ≤ δ₁ := min_le_left _ _
  have hA_symm_mem : ∀ y ∈ closedBall (0 : Fin (k + 1) → ℝ) δ_loc,
      (A.symm y).1 ∈ closedBall (0 : Fin k → ℝ) r₀ ∧ (A.symm y).2 ∈ Icc (-η) η := by
    intro y hy
    have hy' : dist y 0 < r₃ :=
      (mem_closedBall.1 hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₃))
    have h := hA_ball hy'
    exact ⟨ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩
  -- Build the unified polynomial coefficient family for Weierstrass polynomials + box inequalities.
  let D : ℕ := max 1 (Finset.univ.sup d)
  have hd_le_D : ∀ i : Fin m, d i ≤ D := fun i ↦
    (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (le_max_right 1 _)
  have h1_le_D : 1 ≤ D := le_max_left 1 _
  let SIdx := Fin m ⊕ (Fin (k + 1) × Bool)
  let coeffFn : SIdx → Fin (D + 1) → (Fin p ⊕ Fin k → ℝ) → ℝ
    | Sum.inl i, r, z =>
        if hlt : r.val < d i then c i ⟨r.val, hlt⟩ z
        else if r.val = d i then 1 else 0
    | Sum.inr (j, false), r, z =>
        if r.val = 0 then δ_loc - A (z ∘ Sum.inr, 0) j
        else if r.val = 1 then -A (0, 1) j else 0
    | Sum.inr (j, true), r, z =>
        if r.val = 0 then δ_loc + A (z ∘ Sum.inr, 0) j
        else if r.val = 1 then A (0, 1) j else 0
  have hcoeff_an : ∀ l r,
      AnalyticOnNhd ℝ (coeffFn l r) (closedBall (Sum.elim a₀ 0) r₀) := by
    rintro (i | ⟨j, b⟩) r
    · dsimp only [coeffFn]
      split_ifs with h1 h2
      · exact hc_an_cb i ⟨r.val, h1⟩
      · exact analyticOnNhd_const
      · exact analyticOnNhd_const
    · let linJ : (Fin p ⊕ Fin k → ℝ) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun z ↦ A (z ∘ Sum.inr, 0) j
            map_add' := fun z₁ z₂ ↦ by
              have h : ((z₁ + z₂) ∘ Sum.inr, (0 : ℝ)) =
                  (z₁ ∘ Sum.inr, (0 : ℝ)) + (z₂ ∘ Sum.inr, (0 : ℝ)) := by ext <;> simp
              rw [h, map_add, Pi.add_apply]
            map_smul' := fun s z ↦ by
              have h : ((s • z) ∘ Sum.inr, (0 : ℝ)) = s • (z ∘ Sum.inr, (0 : ℝ)) := by
                ext <;> simp
              rw [h, map_smul, Pi.smul_apply, RingHom.id_apply] }
      have hlin_an : AnalyticOnNhd ℝ (fun z ↦ A (z ∘ Sum.inr, 0) j)
          (closedBall (Sum.elim a₀ 0) r₀) := fun z _ ↦ linJ.analyticAt z
      cases b <;> dsimp only [coeffFn]
      · split_ifs
        · exact analyticOnNhd_const.sub hlin_an
        · exact analyticOnNhd_const
        · exact analyticOnNhd_const
      · split_ifs
        · exact analyticOnNhd_const.add hlin_an
        · exact analyticOnNhd_const
        · exact analyticOnNhd_const
  have heval_inl : ∀ (i : Fin m) (z : Fin p ⊕ Fin k → ℝ) (t : ℝ),
      (∑ r : Fin (D + 1), coeffFn (Sum.inl i) r z * t ^ r.val) =
        (TauCeti.Polynomial.monicOfCoeff (fun l ↦ c i l z)).eval t := by
    intro i z t
    rw [TauCeti.Polynomial.eval_monicOfCoeff]
    have hdi : d i < D + 1 := Nat.lt_succ_of_le (hd_le_D i)
    let r_top : Fin (D + 1) := ⟨d i, hdi⟩
    have hsplit : ∑ r : Fin (D + 1), coeffFn (Sum.inl i) r z * t ^ r.val =
        coeffFn (Sum.inl i) r_top z * t ^ r_top.val +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (D + 1) ↦ r.val < d i),
            coeffFn (Sum.inl i) r z * t ^ r.val := by
      have hnotin : r_top ∉ Finset.univ.filter (fun r : Fin (D + 1) ↦ r.val < d i) := by
        simp [r_top]
      have hins := Finset.sum_insert
        (f := fun r : Fin (D + 1) ↦ coeffFn (Sum.inl i) r z * t ^ r.val) hnotin
      rw [← hins]
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hr
      have hne : r.val ≠ d i := fun h ↦ hr.1 (Fin.ext h)
      have hnotlt : ¬ r.val < d i := not_lt.2 hr.2
      simp only [coeffFn, hnotlt, ↓reduceDIte, hne, ↓reduceIte, zero_mul]
    rw [hsplit]
    have htop : coeffFn (Sum.inl i) r_top z * t ^ r_top.val = t ^ d i := by
      simp [coeffFn, r_top]
    rw [htop]
    congr 1
    refine Finset.sum_bij (fun r hr ↦ (⟨r.val, (Finset.mem_filter.1 hr).2⟩ : Fin (d i)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun l _ ↦ ⟨⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_succ_of_le (hd_le_D i))⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
      (fun r hr ↦ by
        have hlt : r.val < d i := (Finset.mem_filter.1 hr).2
        simp [coeffFn, hlt])
  have heval_inr_false : ∀ (j : Fin (k + 1)) (z : Fin p ⊕ Fin k → ℝ) (t : ℝ),
      (∑ r : Fin (D + 1), coeffFn (Sum.inr (j, false)) r z * t ^ r.val) =
        δ_loc - A (z ∘ Sum.inr, t) j := by
    intro j z t
    let r0 : Fin (D + 1) := ⟨0, Nat.succ_pos D⟩
    let r1 : Fin (D + 1) := ⟨1, Nat.lt_succ_of_le h1_le_D⟩
    have h01 : r0 ≠ r1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have hsum : ∑ r : Fin (D + 1), coeffFn (Sum.inr (j, false)) r z * t ^ r.val =
        coeffFn (Sum.inr (j, false)) r0 z * t ^ 0 +
          coeffFn (Sum.inr (j, false)) r1 z * t ^ 1 := by
      have hsub : ∑ r ∈ ({r0, r1} : Finset (Fin (D + 1))),
            coeffFn (Sum.inr (j, false)) r z * t ^ r.val =
          ∑ r : Fin (D + 1), coeffFn (Sum.inr (j, false)) r z * t ^ r.val :=
        Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hne0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
          have hne1 : r.val ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
          simp only [coeffFn, hne0, ↓reduceIte, hne1, zero_mul]
      rw [← hsub, Finset.sum_pair h01]
    rw [hsum, cle_coord_affine_t A (z ∘ Sum.inr) t j]
    simp [coeffFn, r0, r1]
    ring
  have heval_inr_true : ∀ (j : Fin (k + 1)) (z : Fin p ⊕ Fin k → ℝ) (t : ℝ),
      (∑ r : Fin (D + 1), coeffFn (Sum.inr (j, true)) r z * t ^ r.val) =
        δ_loc + A (z ∘ Sum.inr, t) j := by
    intro j z t
    let r0 : Fin (D + 1) := ⟨0, Nat.succ_pos D⟩
    let r1 : Fin (D + 1) := ⟨1, Nat.lt_succ_of_le h1_le_D⟩
    have h01 : r0 ≠ r1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have hsum : ∑ r : Fin (D + 1), coeffFn (Sum.inr (j, true)) r z * t ^ r.val =
        coeffFn (Sum.inr (j, true)) r0 z * t ^ 0 +
          coeffFn (Sum.inr (j, true)) r1 z * t ^ 1 := by
      have hsub : ∑ r ∈ ({r0, r1} : Finset (Fin (D + 1))),
            coeffFn (Sum.inr (j, true)) r z * t ^ r.val =
          ∑ r : Fin (D + 1), coeffFn (Sum.inr (j, true)) r z * t ^ r.val :=
        Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hne0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
          have hne1 : r.val ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
          simp only [coeffFn, hne0, ↓reduceIte, hne1, zero_mul]
      rw [← hsub, Finset.sum_pair h01]
    rw [hsum, cle_coord_affine_t A (z ∘ Sum.inr) t j]
    simp [coeffFn, r0, r1]
    ring
  -- Semialgebraic quantifier elimination over `t ∈ [-η, η]`.
  let CoeffIdx := SIdx × Fin (D + 1)
  let E : (SIdx → SignType) → Set (CoeffIdx → ℝ) := fun σ ↦
    {α | ∃ t : ℝ, t ∈ Icc (-η) η ∧
      ∀ l : SIdx, SignType.sign (∑ r : Fin (D + 1), α (l, r) * t ^ r.val) = σ l}
  have hE_semi : ∀ σ : SIdx → SignType, TauCeti.IsSemialgebraic (E σ) := by
    intro σ
    let p_t : MvPolynomial (CoeffIdx ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
    let P_poly : SIdx → MvPolynomial (CoeffIdx ⊕ Unit) ℝ := fun l ↦
      ∑ r : Fin (D + 1), MvPolynomial.X (Sum.inl (l, r)) * p_t ^ r.val
    let s_σ : Set (CoeffIdx ⊕ Unit → ℝ) :=
      ({v | MvPolynomial.eval v (MvPolynomial.C (-η)) ≤ MvPolynomial.eval v p_t} ∩
        {v | MvPolynomial.eval v p_t ≤ MvPolynomial.eval v (MvPolynomial.C η)}) ∩
      ⋂ l : SIdx, {v | SignType.sign (MvPolynomial.eval v (P_poly l)) = σ l}
    have hs_semi : TauCeti.IsSemialgebraic s_σ :=
      ((TauCeti.isSemialgebraic_eval_le (MvPolynomial.C (-η)) p_t).inter
        (TauCeti.isSemialgebraic_eval_le p_t (MvPolynomial.C η))).inter
        (.iInter fun l ↦ TauCeti.isSemialgebraic_sign_eval_eq (P_poly l) (σ l))
    convert hs_semi.setOf_exists_sumElim using 1
    ext α
    simp only [E, s_σ, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Icc, p_t, P_poly,
      MvPolynomial.eval_C, MvPolynomial.eval_X, map_sum, map_mul, map_pow, Sum.elim_inl,
      Sum.elim_inr]
    constructor
    · rintro ⟨t, ht, hsign⟩
      exact ⟨fun _ ↦ t, ⟨ht, hsign⟩⟩
    · rintro ⟨y, hy, hsign⟩
      exact ⟨y (), hy, hsign⟩
  choose m_Q Q Φ hE_eq using fun σ : SIdx → SignType ↦ (hE_semi σ).exists_eq_setOf_sign_eval
  let QIdx := Σ σ : SIdx → SignType, Fin (m_Q σ)
  let eQ : QIdx ≃ Fin (Fintype.card QIdx) := Fintype.equivFin QIdx
  -- Apply the induction hypothesis `ih` in dimension `k` to the composed polynomials `Q σ ν`.
  let ψ : Fin (Fintype.card QIdx) → (Fin p → ℝ) × (Fin k → ℝ) → ℝ := fun idx q ↦
    let ⟨σ, ν⟩ := eQ.symm idx
    MvPolynomial.eval
      (fun cr : CoeffIdx ↦ coeffFn cr.1 cr.2 (Sum.elim (a₀ + r₀ • q.1) (r₀ • q.2)))
      (Q σ ν)
  have hψ_an : ∀ idx, AnalyticOnNhd ℝ (ψ idx) (unitCube p ×ˢ unitCube k) := by
    intro idx
    rcases hidx : eQ.symm idx with ⟨σ, ν⟩
    have hψ_eq : ψ idx = fun q ↦
        MvPolynomial.aeval
          (fun cr : CoeffIdx ↦ coeffFn cr.1 cr.2 (Sum.elim (a₀ + r₀ • q.1) (r₀ • q.2)))
          (Q σ ν) := by
      funext q
      simp only [ψ, hidx]
      rfl
    rw [hψ_eq]
    refine AnalyticOnNhd.aeval_mvPolynomial (fun cr q hq ↦ ?_) (Q σ ν)
    have hmem :
        Sum.elim (a₀ + r₀ • q.1) (r₀ • q.2) ∈ closedBall (Sum.elim a₀ 0) r₀ :=
      (mem_closedBall_sum_iff hr₀.le).2
        ⟨add_smul_mem_closedBall_of_unitCube hr₀ hq.1, by
          simpa using add_smul_mem_closedBall_of_unitCube (c := (0 : Fin k → ℝ)) hr₀ hq.2⟩
    exact (hcoeff_an cr.1 cr.2 _ hmem).comp_of_eq (analyticAt_sumElim_rescale a₀ r₀ q) rfl
  obtain ⟨M_u, u_hat_wit, hu_hat_term, hu_hat_spec⟩ := ih ψ hψ_an
  let u_wit : Fin M_u → Fin k → (Fin p → ℝ) → ℝ := fun idx_u j a ↦
    r₀ * u_hat_wit idx_u j (fun i ↦ r₀⁻¹ * (a i - a₀ i))
  have hu_wit_term : ∀ idx_u j, IsTermFun (anPowerFamily ⊥) (u_wit idx_u j) := fun idx_u j ↦
    (IsTermFun.const r₀).mul (isTFun_comp (hu_hat_term idx_u j) fun i ↦
      (IsTermFun.const r₀⁻¹).mul (isTFun_sub (IsTermFun.proj i) (IsTermFun.const (a₀ i))))
  -- Approximate `coeffFn l r` on `closedBall (Sum.elim a₀ 0) r₀` by term functions.
  choose coeffTerm hcoeffTerm_term hcoeffTerm_eq using
    fun l r ↦ exists_isTermFun_eqOn_closedBall_sum hr₀ (hcoeff_an l r)
  let eS : SIdx ≃ Fin (Fintype.card SIdx) := Fintype.equivFin SIdx
  -- Apply 1D polynomial interval Skolemization for each `idx_u : Fin M_u`.
  let a_poly : Fin M_u → Fin (Fintype.card SIdx) → Fin (D + 1) → (Fin p → ℝ) → ℝ :=
    fun idx_u l r a ↦ coeffTerm (eS.symm l) r (Fin.append a (fun j ↦ u_wit idx_u j a))
  have ha_poly_term : ∀ idx_u l r, IsTermFun (anPowerFamily ⊥) (a_poly idx_u l r) := by
    intro idx_u l r
    refine isTFun_comp (hcoeffTerm_term (eS.symm l) r) fun m_idx ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m_idx
    · simpa [Fin.append_left] using IsTermFun.proj i
    · simpa [Fin.append_right] using hu_wit_term idx_u j
  choose M_t t_wit ht_wit_term ht_wit_spec using fun idx_u : Fin M_u ↦
    exists_termFun_witness_poly_interval (a_poly idx_u) (ha_poly_term idx_u) hη
  -- Package all `(idx_u, idx_t)` pairs into `Fin M`.
  let WIdx := Σ idx_u : Fin M_u, Fin (M_t idx_u)
  let eW : WIdx ≃ Fin (Fintype.card WIdx) := Fintype.equivFin WIdx
  let w : Fin (Fintype.card WIdx) → Fin (k + 1) → (Fin p → ℝ) → ℝ := fun idx j a ↦
    let ⟨idx_u, idx_t⟩ := eW.symm idx
    A (fun i ↦ u_wit idx_u i a, t_wit idx_u idx_t a) j
  have hw_term : ∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j) := by
    intro idx j
    rcases hidx : eW.symm idx with ⟨idx_u, idx_t⟩
    have hw_eq : w idx j = fun a ↦ A (fun i ↦ u_wit idx_u i a, t_wit idx_u idx_t a) j := by
      funext a; simp [w, hidx]
    rw [hw_eq]
    exact isTermFun_cle_apply A (hu_wit_term idx_u) (ht_wit_term idx_u idx_t) j
  refine ⟨r₀, δ_loc, hr₀, hδ_loc_pos, hδ_loc_le, Fintype.card WIdx, w, hw_term, ?_⟩
  intro a ha y hy
  obtain ⟨hu_cb, ht_Icc⟩ := hA_symm_mem y hy
  set u := (A.symm y).1
  set t := (A.symm y).2
  have hAut : A (u, t) = y := A.apply_symm_apply y
  let σ : SIdx → SignType := fun l ↦
    SignType.sign (∑ r : Fin (D + 1), coeffFn l r (Sum.elim a u) * t ^ r.val)
  have hα_in_E : (fun cr : CoeffIdx ↦ coeffFn cr.1 cr.2 (Sum.elim a u)) ∈ E σ :=
    ⟨t, ht_Icc, fun _ ↦ rfl⟩
  let a_hat : Fin p → ℝ := fun i ↦ r₀⁻¹ * (a i - a₀ i)
  let u_hat : Fin k → ℝ := fun j ↦ r₀⁻¹ * u j
  have ha_hat : a_hat ∈ unitCube p := inv_smul_sub_mem_unitCube hr₀ ha
  have hu_hat : u_hat ∈ unitCube k := by
    simpa [u_hat] using inv_smul_sub_mem_unitCube (c := (0 : Fin k → ℝ)) hr₀ hu_cb
  have ha_rec : a₀ + r₀ • a_hat = a := by
    ext i; simp [a_hat]; field_simp [hr₀.ne']; ring
  have hu_rec : r₀ • u_hat = u := by
    ext j; simp [u_hat]; field_simp [hr₀.ne']
  obtain ⟨idx_u, hu_hat'_cube, hψ_match⟩ := hu_hat_spec a_hat ha_hat u_hat hu_hat
  let u' : Fin k → ℝ := fun j ↦ u_wit idx_u j a
  have hu'_eq : u' = r₀ • (fun j ↦ u_hat_wit idx_u j a_hat) := by
    ext j; rfl
  have hu'_cb : u' ∈ closedBall (0 : Fin k → ℝ) r₀ := by
    rw [hu'_eq]
    simpa using add_smul_mem_closedBall_of_unitCube (c := (0 : Fin k → ℝ)) hr₀ hu_hat'_cube
  have hα'_in_E : (fun cr : CoeffIdx ↦ coeffFn cr.1 cr.2 (Sum.elim a u')) ∈ E σ := by
    rw [hE_eq σ] at hα_in_E ⊢
    have hfun : (fun ν ↦ SignType.sign (MvPolynomial.eval
          (fun cr : CoeffIdx ↦ coeffFn cr.1 cr.2 (Sum.elim a u')) (Q σ ν))) =
        (fun ν ↦ SignType.sign (MvPolynomial.eval
          (fun cr : CoeffIdx ↦ coeffFn cr.1 cr.2 (Sum.elim a u)) (Q σ ν))) := by
      ext ν
      have hmatch := hψ_match (eQ ⟨σ, ν⟩)
      simpa [ψ, ha_rec, hu_rec, ← hu'_eq] using hmatch
    simpa [hfun] using hα_in_E
  obtain ⟨t₁, ht₁_Icc, ht₁_sign⟩ := hα'_in_E
  obtain ⟨idx_t, ht'_Icc, ht'_sign⟩ := ht_wit_spec idx_u a t₁ ht₁_Icc
  let t' : ℝ := t_wit idx_u idx_t a
  let y' : Fin (k + 1) → ℝ := A (u', t')
  have hcoeff_match :
      ∀ l r, a_poly idx_u (eS l) r a = coeffFn l r (Sum.elim a u') := fun l r ↦ by
    simpa [a_poly] using hcoeffTerm_eq l r a ha u' hu'_cb
  have hsign_all : ∀ l : SIdx,
      SignType.sign (∑ r : Fin (D + 1), coeffFn l r (Sum.elim a u') * t' ^ r.val) = σ l := by
    intro l
    have h1 := ht'_sign (eS l)
    simp_rw [hcoeff_match l] at h1
    exact h1.trans (ht₁_sign l)
  refine ⟨eW ⟨idx_u, idx_t⟩, ?_, ?_⟩
  · have hy'_eq : (fun j ↦ w (eW ⟨idx_u, idx_t⟩) j a) = y' := by
      ext j; simp [w, y', u', t']
    rw [hy'_eq]
    refine closedBall_subset_closedBall hδ_loc_le ?_
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hδ_loc_pos.le]
    intro j
    have hyj : |y j| ≤ δ_loc := by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hδ_loc_pos.le] at hy
      simpa [Real.norm_eq_abs] using hy j
    have hle_j : y' j ≤ δ_loc := by
      have h1 : SignType.sign (δ_loc - y' j) = SignType.sign (δ_loc - y j) := by
        have h := hsign_all (Sum.inr (j, false))
        simpa [σ, heval_inr_false, hAut, y', Function.comp_def] using h
      linarith [nonneg_of_sign_eq (by linarith [(abs_le.1 hyj).2]) h1]
    have hge_j : -δ_loc ≤ y' j := by
      have h1 : SignType.sign (δ_loc + y' j) = SignType.sign (δ_loc + y j) := by
        have h := hsign_all (Sum.inr (j, true))
        simpa [σ, heval_inr_true, hAut, y', Function.comp_def] using h
      linarith [nonneg_of_sign_eq (by linarith [(abs_le.1 hyj).1]) h1]
    simpa [Real.norm_eq_abs] using abs_le.2 ⟨hge_j, hle_j⟩
  · intro i
    have hy'_eq : (fun j ↦ w (eW ⟨idx_u, idx_t⟩) j a) = y' := by
      ext j; simp [w, y', u', t']
    rw [hy'_eq]
    have hpoly_sign :
        SignType.sign
            ((TauCeti.Polynomial.monicOfCoeff (fun r ↦ c i r (Sum.elim a u'))).eval t') =
          SignType.sign
            ((TauCeti.Polynomial.monicOfCoeff (fun r ↦ c i r (Sum.elim a u))).eval t) := by
      simpa [σ, heval_inl] using hsign_all (Sum.inl i)
    have hp1 := hprep_cb (Sum.elim a u')
      ((mem_closedBall_sum_iff hr₀.le).2 ⟨ha, hu'_cb⟩) t' ht'_Icc i
    have hp2 := hprep_cb (Sum.elim a u)
      ((mem_closedBall_sum_iff hr₀.le).2 ⟨ha, hu_cb⟩) t ht_Icc i
    have hf1 : G i (a, y') = f_prep i (Sum.elim a u', t') := by
      have h1 : Sum.elim a u' ∘ Sum.inl = a := by ext l; rfl
      have h2 : Sum.elim a u' ∘ Sum.inr = u' := by ext l; rfl
      simp [f_prep, h1, h2, y']
    have hf2 : G i (a, y) = f_prep i (Sum.elim a u, t) := by
      have h1 : Sum.elim a u ∘ Sum.inl = a := by ext l; rfl
      have h2 : Sum.elim a u ∘ Sum.inr = u := by ext l; rfl
      simp [f_prep, h1, h2, hAut]
    rw [hf1, hf2, hp1.1, hp2.1, _root_.sign_mul, _root_.sign_mul, hpoly_sign, hp1.2, hp2.2]

end LocalNondeg

/-! ### Local General Skolemization via Noetherian Factorization -/

section LocalGeneral

/-- Local Skolemization at `(0, 0)` for an arbitrary finite real analytic family `g_1, ..., g_s`,
assuming analytic cube Skolemization in dimension `k`. -/
private theorem exists_termFun_local_skolem {k n s : ℕ}
    (ih : ∀ {n' s' : ℕ} (F : Fin s' → (Fin n' → ℝ) × (Fin k → ℝ) → ℝ),
      (∀ i, AnalyticOnNhd ℝ (F i) (unitCube n' ×ˢ unitCube k)) →
      ∃ (M : ℕ) (w : Fin M → Fin k → (Fin n' → ℝ) → ℝ),
        (∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j)) ∧
        (∀ x ∈ unitCube n', ∀ y ∈ unitCube k,
          ∃ idx : Fin M, (fun j ↦ w idx j x) ∈ unitCube k ∧
            ∀ i : Fin s',
              SignType.sign (F i (x, fun j ↦ w idx j x)) = SignType.sign (F i (x, y))))
    (g : Fin s → (Fin n → ℝ) × (Fin (k + 1) → ℝ) → ℝ)
    (hg : ∀ i, AnalyticAt ℝ (g i) (0, 0)) :
    ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∃ (M : ℕ) (w : Fin M → Fin (k + 1) → (Fin n → ℝ) → ℝ),
        (∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j)) ∧
        (∀ x ∈ ball (0 : Fin n → ℝ) ε, ∀ y ∈ ball (0 : Fin (k + 1) → ℝ) δ,
          ∃ idx : Fin M,
            ∀ i : Fin s,
              SignType.sign (g i (x, fun j ↦ w idx j x)) = SignType.sign (g i (x, y))) := by
  classical
  -- Apply local Noetherian factorization to each `g i`.
  choose L ε_i δ_i hε_i hδ_i c h hc_an hh_an hfac hlin_ind using
    fun i : Fin s ↦ exists_noetherian_factorization (hg i)
  let ε_f : ℝ := (Finset.univ.image ε_i ∪ {1}).min' (by simp)
  let δ_f : ℝ := (Finset.univ.image δ_i ∪ {1}).min' (by simp)
  have hε_f_pos : 0 < ε_f := by
    have hmem := Finset.min'_mem (Finset.univ.image ε_i ∪ {1}) (by simp)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨i, hi⟩ | h1
    · dsimp only [ε_f]; rw [← hi]; exact hε_i i
    · dsimp only [ε_f]; rw [h1]; exact zero_lt_one
  have hδ_f_pos : 0 < δ_f := by
    have hmem := Finset.min'_mem (Finset.univ.image δ_i ∪ {1}) (by simp)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨i, hi⟩ | h1
    · dsimp only [δ_f]; rw [← hi]; exact hδ_i i
    · dsimp only [δ_f]; rw [h1]; exact zero_lt_one
  have hε_f_le : ∀ i : Fin s, ε_f ≤ ε_i i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hδ_f_le : ∀ i : Fin s, δ_f ≤ δ_i i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  -- Approximate every `c i l` on `closedBall 0 ε_f` by a term function.
  choose cTerm hcTerm_term hcTerm_eq using fun (i : Fin s) (l : Fin (L i)) ↦
    exists_isTermFun_eqOn_closedBall_of_analyticOnNhd (K := ⊥) hε_f_pos
      ((hc_an i l).mono (closedBall_subset_closedBall (hε_f_le i)))
  -- Branch over all `(I : Finset (Fin s), l₀ : (i : I) → Fin (L i))`.
  let Branch := Σ I : Finset (Fin s), (i : I) → Fin (L i)
  have hbranch : ∀ B : Branch,
      ∃ (ε_B δ_B : ℝ), 0 < ε_B ∧ ε_B ≤ ε_f ∧ 0 < δ_B ∧ δ_B ≤ δ_f ∧
        ∃ (M_B : ℕ) (w_B : Fin M_B → Fin (k + 1) → (Fin n → ℝ) → ℝ),
          (∀ idx j, IsTermFun (anPowerFamily ⊥) (w_B idx j)) ∧
          (∀ x ∈ ball (0 : Fin n → ℝ) ε_B, ∀ y ∈ ball (0 : Fin (k + 1) → ℝ) δ_B,
            (∀ i : Fin s, i ∉ B.1 → ∀ l : Fin (L i), c i l x = 0) →
            (∀ i : B.1, c i.val (B.2 i) x ≠ 0 ∧
              ∀ l : Fin (L i.val), |c i.val l x / c i.val (B.2 i) x| ≤ 1) →
            ∃ idx : Fin M_B,
              ∀ i : Fin s,
                SignType.sign (g i (x, fun j ↦ w_B idx j x)) = SignType.sign (g i (x, y))) := by
    rintro ⟨I, l₀⟩
    let ParamIdx := Fin n ⊕ (Σ i : I, Fin (L i.val))
    let eP : ParamIdx ≃ Fin (Fintype.card ParamIdx) := Fintype.equivFin ParamIdx
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let G_I :
        Fin (Fintype.card I) →
          (Fin (Fintype.card ParamIdx) → ℝ) × (Fin (k + 1) → ℝ) → ℝ :=
      fun idx_i q ↦
        let i := eI.symm idx_i
        ∑ l : Fin (L i.val),
          q.1 (eP (Sum.inr ⟨i, l⟩)) * h i.val l (fun j ↦ q.1 (eP (Sum.inl j)), q.2)
    let W_I : Set (Fin (Fintype.card ParamIdx) → ℝ) :=
      {a | (∀ j : Fin n, a (eP (Sum.inl j)) = 0) ∧
        (∀ (i : I) (l : Fin (L i.val)), |a (eP (Sum.inr ⟨i, l⟩))| ≤ 1) ∧
        (∀ i : I, a (eP (Sum.inr ⟨i, l₀ i⟩)) = 1)}
    have hW_sub : W_I ⊆ unitCube (Fintype.card ParamIdx) := by
      intro a ha m _
      rcases hm : eP.symm m with j | ⟨i, l⟩
      · have heq : m = eP (Sum.inl j) := by rw [← hm, Equiv.apply_symm_apply]
        rw [heq, ha.1 j]
        exact ⟨by norm_num, by norm_num⟩
      · have heq : m = eP (Sum.inr ⟨i, l⟩) := by rw [← hm, Equiv.apply_symm_apply]
        rw [heq]
        exact abs_le.1 (ha.2.1 i l)
    have hW_closed : IsClosed W_I := by
      have hEq : W_I =
          (⋂ j : Fin n, {a | a (eP (Sum.inl j)) = 0}) ∩
          (⋂ p : (Σ i : I, Fin (L i.val)), {a | |a (eP (Sum.inr p))| ≤ 1}) ∩
          (⋂ i : I, {a | a (eP (Sum.inr ⟨i, l₀ i⟩)) = 1}) := by
        ext a
        simp only [W_I, mem_ofPred_eq, mem_inter_iff, mem_iInter, Sigma.forall, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun j ↦ isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_iInter fun p ↦ isClosed_le (continuous_abs.comp (continuous_apply _))
          continuous_const)).inter
        (isClosed_iInter fun i ↦ isClosed_eq (continuous_apply _) continuous_const)
    have hW_compact : IsCompact W_I :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hW_closed hW_sub
    have hG_at : ∀ a₀ ∈ W_I, ∀ idx_i, AnalyticAt ℝ (G_I idx_i) (a₀, 0) := by
      intro a₀ ha₀ idx_i
      let i := eI.symm idx_i
      have hx0 : (fun j : Fin n ↦ a₀ (eP (Sum.inl j))) = 0 := funext ha₀.1
      let projMap : ((Fin (Fintype.card ParamIdx) → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ]
          ((Fin n → ℝ) × (Fin (k + 1) → ℝ)) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun q ↦ (fun j ↦ q.1 (eP (Sum.inl j)), q.2)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      refine Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ ?_
      let coordCLM :
          ((Fin (Fintype.card ParamIdx) → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (eP (Sum.inr ⟨i, l⟩))).comp
          (ContinuousLinearMap.fst ℝ (Fin (Fintype.card ParamIdx) → ℝ) (Fin (k + 1) → ℝ))
      have hcoord : AnalyticAt ℝ
          (fun q : (Fin (Fintype.card ParamIdx) → ℝ) × (Fin (k + 1) → ℝ) ↦
            q.1 (eP (Sum.inr ⟨i, l⟩))) (a₀, 0) := coordCLM.analyticAt (a₀, 0)
      have hh0 : AnalyticAt ℝ (h i.val l) (0, 0) :=
        hh_an i.val l (0, 0)
          ⟨mem_closedBall_self (hε_i i.val).le, mem_closedBall_self (hδ_i i.val).le⟩
      exact hcoord.fun_mul (hh0.comp_of_eq (projMap.analyticAt (a₀, 0)) (by simp [hx0]))
    have hG_nd : ∀ a₀ ∈ W_I, ∀ idx_i,
        ¬ (fun y ↦ G_I idx_i (a₀, y)) =ᶠ[𝓝 (0 : Fin (k + 1) → ℝ)] 0 := by
      intro a₀ ha₀ idx_i
      let i := eI.symm idx_i
      have hx0 : (fun j : Fin n ↦ a₀ (eP (Sum.inl j))) = 0 := funext ha₀.1
      have hEq : (fun y ↦ G_I idx_i (a₀, y)) =
          fun y ↦ ∑ l : Fin (L i.val), a₀ (eP (Sum.inr ⟨i, l⟩)) * h i.val l (0, y) := by
        funext y; simp [G_I, i, hx0]
      rw [hEq]
      exact hlin_ind i.val (fun l ↦ a₀ (eP (Sum.inr ⟨i, l⟩)))
        ⟨l₀ i, by rw [ha₀.2.2 i]; exact one_ne_zero⟩
    -- Cover compact `W_I` by finitely many non-degenerate local balls.
    choose r_a δ_loc hr_a hδ_loc hδ_loc_le M_loc w_loc hw_loc_term hw_loc_spec using
      fun a₀ : W_I ↦ exists_termFun_local_nondeg_skolem ih hδ_f_pos G_I
        (hG_at a₀.val a₀.property) (hG_nd a₀.val a₀.property)
    obtain ⟨F_I, hF_cover⟩ := hW_compact.elim_finite_subcover
      (fun a₀ : W_I ↦ ball a₀.val (r_a a₀)) (fun _ ↦ isOpen_ball)
      (fun a ha ↦ mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hr_a ⟨a, ha⟩)⟩)
    let ε_B : ℝ := (F_I.image r_a ∪ {ε_f}).min' (by simp)
    let δ_B : ℝ := (F_I.image δ_loc ∪ {δ_f}).min' (by simp)
    have hε_B_pos : 0 < ε_B := by
      have hmem := Finset.min'_mem (F_I.image r_a ∪ {ε_f}) (by simp)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hmem
      rcases hmem with ⟨a₀, _, ha₀⟩ | h1
      · dsimp only [ε_B]; rw [← ha₀]; exact hr_a a₀
      · dsimp only [ε_B]; rw [h1]; exact hε_f_pos
    have hδ_B_pos : 0 < δ_B := by
      have hmem := Finset.min'_mem (F_I.image δ_loc ∪ {δ_f}) (by simp)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hmem
      rcases hmem with ⟨a₀, _, ha₀⟩ | h1
      · dsimp only [δ_B]; rw [← ha₀]; exact hδ_loc a₀
      · dsimp only [δ_B]; rw [h1]; exact hδ_f_pos
    have hε_B_le_f : ε_B ≤ ε_f := Finset.min'_le _ _ (Finset.mem_union_right _ (by simp))
    have hδ_B_le_f : δ_B ≤ δ_f := Finset.min'_le _ _ (Finset.mem_union_right _ (by simp))
    have hε_B_le_r : ∀ a₀ ∈ F_I, ε_B ≤ r_a a₀ := fun a₀ ha₀ ↦
      Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₀))
    have hδ_B_le_loc : ∀ a₀ ∈ F_I, δ_B ≤ δ_loc a₀ := fun a₀ ha₀ ↦
      Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₀))
    -- Substitute the rational-coefficient parameter term functions into `w_loc`.
    let aTerm : Fin (Fintype.card ParamIdx) → (Fin n → ℝ) → ℝ := fun m x ↦
      match eP.symm m with
      | Sum.inl j => x j
      | Sum.inr ⟨i, l⟩ => cTerm i.val l x / cTerm i.val (l₀ i) x
    have haTerm_term : ∀ m, IsTermFun (anPowerFamily ⊥) (aTerm m) := fun m ↦ by
      dsimp only [aTerm]
      cases hm : eP.symm m with
      | inl j => exact IsTermFun.proj j
      | inr p => exact isTermFun_div (hcTerm_term p.1.val p.2) (hcTerm_term p.1.val (l₀ p.1))
    let LocIdx := Σ a₀ : F_I, Fin (M_loc a₀.val)
    let eLoc : LocIdx ≃ Fin (Fintype.card LocIdx) := Fintype.equivFin LocIdx
    let w_B : Fin (Fintype.card LocIdx) → Fin (k + 1) → (Fin n → ℝ) → ℝ :=
      fun idx j x ↦
        let ⟨a₀, idx_l⟩ := eLoc.symm idx
        w_loc a₀.val idx_l j (fun m ↦ aTerm m x)
    have hw_B_term : ∀ idx j, IsTermFun (anPowerFamily ⊥) (w_B idx j) := by
      intro idx j
      rcases hidx : eLoc.symm idx with ⟨a₀, idx_l⟩
      have hEq : w_B idx j = fun x ↦ w_loc a₀.val idx_l j (fun m ↦ aTerm m x) := by
        funext x; simp [w_B, hidx]
      rw [hEq]
      exact isTFun_comp (hw_loc_term a₀.val idx_l j) haTerm_term
    refine ⟨ε_B, δ_B, hε_B_pos, hε_B_le_f, hδ_B_pos, hδ_B_le_f,
      Fintype.card LocIdx, w_B, hw_B_term, ?_⟩
    intro x hx y hy hzero_out hnorm_in
    have hx_cb : x ∈ closedBall (0 : Fin n → ℝ) ε_f :=
      ball_subset_closedBall (ball_subset_ball hε_B_le_f hx)
    have hy_cb : y ∈ closedBall (0 : Fin (k + 1) → ℝ) δ_f :=
      ball_subset_closedBall (ball_subset_ball hδ_B_le_f hy)
    let a_x : Fin (Fintype.card ParamIdx) → ℝ := fun m ↦ aTerm m x
    let a_0 : Fin (Fintype.card ParamIdx) → ℝ := fun m ↦
      match eP.symm m with
      | Sum.inl _ => 0
      | Sum.inr ⟨i, l⟩ => c i.val l x / c i.val (l₀ i) x
    have ha_0_mem : a_0 ∈ W_I := by
      refine ⟨fun j ↦ ?_, fun i l ↦ ?_, fun i ↦ ?_⟩
      · simp [a_0]
      · simpa [a_0] using (hnorm_in i).2 l
      · simp [a_0, div_self (hnorm_in i).1]
    have hcov := hF_cover ha_0_mem
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨c₀, hc₀_mem, ha_0_ball⟩ := hcov
    have ha_x_cb : a_x ∈ closedBall c₀.val (r_a c₀) := by
      rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (hr_a c₀).le]
      intro m
      rw [Pi.sub_apply]
      rcases hm : eP.symm m with j | ⟨i, l⟩
      · have heq : m = eP (Sum.inl j) := by rw [← hm, Equiv.apply_symm_apply]
        have hc0j : c₀.val m = 0 := by rw [heq]; exact c₀.property.1 j
        have haxj : a_x m = x j := by simp [a_x, aTerm, hm]
        rw [haxj, hc0j, sub_zero]
        have hxj : ‖x j‖ < ε_B :=
          (norm_le_pi_norm x j).trans_lt (mem_ball_zero_iff.1 hx)
        exact hxj.le.trans (hε_B_le_r c₀ hc₀_mem)
      · have ha0m : a_0 m = a_x m := by
          simp [a_0, a_x, aTerm, hm, hcTerm_eq i.val l hx_cb, hcTerm_eq i.val (l₀ i) hx_cb]
        rw [← ha0m]
        have hlt : ‖a_0 m - c₀.val m‖ < r_a c₀ :=
          (norm_le_pi_norm (a_0 - c₀.val) m).trans_lt (by simpa [dist_eq_norm] using ha_0_ball)
        exact hlt.le
    have hy_loc : y ∈ closedBall (0 : Fin (k + 1) → ℝ) (δ_loc c₀) :=
      ball_subset_closedBall (ball_subset_ball (hδ_B_le_loc c₀ hc₀_mem) hy)
    obtain ⟨idx_l, hy'_cb, hG_match⟩ := hw_loc_spec c₀ a_x ha_x_cb y hy_loc
    refine ⟨eLoc ⟨⟨c₀, hc₀_mem⟩, idx_l⟩, fun i ↦ ?_⟩
    let y' : Fin (k + 1) → ℝ := fun j ↦ w_B (eLoc ⟨⟨c₀, hc₀_mem⟩, idx_l⟩) j x
    have hy'_eq : y' = fun j ↦ w_loc c₀ idx_l j a_x := by
      ext j; simp [y', w_B, a_x]
    have hy'_cb' : y' ∈ closedBall (0 : Fin (k + 1) → ℝ) δ_f := hy'_eq ▸ hy'_cb
    have hx_i : x ∈ closedBall (0 : Fin n → ℝ) (ε_i i) :=
      closedBall_subset_closedBall (hε_f_le i) hx_cb
    have hy_i : y ∈ closedBall (0 : Fin (k + 1) → ℝ) (δ_i i) :=
      closedBall_subset_closedBall (hδ_f_le i) hy_cb
    have hy'_i : y' ∈ closedBall (0 : Fin (k + 1) → ℝ) (δ_i i) :=
      closedBall_subset_closedBall (hδ_f_le i) hy'_cb'
    by_cases hi : i ∈ I
    · let ii : I := ⟨i, hi⟩
      have hne : c i (l₀ ii) x ≠ 0 := (hnorm_in ii).1
      have hG_eval : ∀ z ∈ closedBall (0 : Fin (k + 1) → ℝ) (δ_i i),
          g i (x, z) = c i (l₀ ii) x * G_I (eI ii) (a_x, z) := by
        intro z hz
        rw [hfac i x hx_i z hz]
        have hax_x : (fun j : Fin n ↦ a_x (eP (Sum.inl j))) = x := by
          ext j; simp [a_x, aTerm]
        have hax_w : ∀ l : Fin (L i),
            a_x (eP (Sum.inr ⟨ii, l⟩)) = c i l x / c i (l₀ ii) x := by
          intro l
          simp only [a_x, aTerm, Equiv.symm_apply_apply]
          rw [hcTerm_eq i l hx_cb, hcTerm_eq i (l₀ ii) hx_cb]
        have hGI_eq : G_I (eI ii) (a_x, z) =
            ∑ l : Fin (L i), a_x (eP (Sum.inr ⟨ii, l⟩)) * h i l (x, z) := by
          dsimp only [G_I]
          rw [Equiv.symm_apply_apply, hax_x]
        rw [hGI_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hax_w l]
        field_simp [hne]
      rw [show (fun j ↦ w_B (eLoc ⟨⟨c₀, hc₀_mem⟩, idx_l⟩) j x) = y' from rfl,
        hG_eval y' hy'_i, hG_eval y hy_i, _root_.sign_mul, _root_.sign_mul, hy'_eq,
        hG_match (eI ii)]
    · have h0' : g i (x, y') = 0 := by
        rw [hfac i x hx_i y' hy'_i]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [hzero_out i hi l]
      have h0 : g i (x, y) = 0 := by
        rw [hfac i x hx_i y hy_i]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [hzero_out i hi l]
      change SignType.sign (g i (x, y')) = SignType.sign (g i (x, y))
      rw [h0', h0]
  -- Combine all branches into one uniform `(ε, δ)` and finite witness family.
  choose ε_B δ_B hε_B hε_B_le hδ_B hδ_B_le M_B w_B hw_B_term hw_B_spec using hbranch
  let ε : ℝ := (Finset.univ.image ε_B ∪ {ε_f}).min' (by simp)
  let δ : ℝ := (Finset.univ.image δ_B ∪ {δ_f}).min' (by simp)
  have hε_pos : 0 < ε := by
    have hmem := Finset.min'_mem (Finset.univ.image ε_B ∪ {ε_f}) (by simp)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨B, hB⟩ | h1
    · dsimp only [ε]; rw [← hB]; exact hε_B B
    · dsimp only [ε]; rw [h1]; exact hε_f_pos
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem (Finset.univ.image δ_B ∪ {δ_f}) (by simp)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨B, hB⟩ | h1
    · dsimp only [δ]; rw [← hB]; exact hδ_B B
    · dsimp only [δ]; rw [h1]; exact hδ_f_pos
  have hε_le : ∀ B : Branch, ε ≤ ε_B B := fun B ↦
    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ B)))
  have hδ_le : ∀ B : Branch, δ ≤ δ_B B := fun B ↦
    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ B)))
  let AllIdx := Σ B : Branch, Fin (M_B B)
  let eAll : AllIdx ≃ Fin (Fintype.card AllIdx) := Fintype.equivFin AllIdx
  let w : Fin (Fintype.card AllIdx) → Fin (k + 1) → (Fin n → ℝ) → ℝ := fun idx j x ↦
    let ⟨B, idx_B⟩ := eAll.symm idx
    w_B B idx_B j x
  have hw_term : ∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j) := by
    intro idx j
    rcases hidx : eAll.symm idx with ⟨B, idx_B⟩
    have hEq : w idx j = w_B B idx_B j := by funext x; simp [w, hidx]
    rw [hEq]
    exact hw_B_term B idx_B j
  refine ⟨ε, δ, hε_pos, hδ_pos, Fintype.card AllIdx, w, hw_term, ?_⟩
  intro x hx y hy
  -- Pick `(I_x, l₀_x)` maximizing `|c i l x|` for each `i` with some nonzero `c i l x`.
  let I_x : Finset (Fin s) := Finset.univ.filter fun i ↦ ∃ l : Fin (L i), c i l x ≠ 0
  have hmax : ∀ i : I_x, ∃ l₀ : Fin (L i.val), c i.val l₀ x ≠ 0 ∧
      ∀ l : Fin (L i.val), |c i.val l x| ≤ |c i.val l₀ x| := by
    intro i
    obtain ⟨l₁, hl₁⟩ := (Finset.mem_filter.1 i.property).2
    have hne : (Finset.univ : Finset (Fin (L i.val))).Nonempty := ⟨l₁, Finset.mem_univ l₁⟩
    obtain ⟨l₀, _, hl₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun l ↦ |c i.val l x|) hne
    have hl₀_ne : c i.val l₀ x ≠ 0 := by
      intro h0
      have hle : |c i.val l₁ x| ≤ 0 := by simpa [h0] using hl₀_max l₁ (Finset.mem_univ l₁)
      exact hl₁ (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))
    exact ⟨l₀, hl₀_ne, fun l ↦ hl₀_max l (Finset.mem_univ l)⟩
  choose l₀_x hl₀_ne hl₀_max using hmax
  let B : Branch := ⟨I_x, l₀_x⟩
  have hzero_out : ∀ i : Fin s, i ∉ I_x → ∀ l : Fin (L i), c i l x = 0 := by
    intro i hi l
    simp only [I_x, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    exact hi l
  have hnorm_in : ∀ i : I_x, c i.val (l₀_x i) x ≠ 0 ∧
      ∀ l : Fin (L i.val), |c i.val l x / c i.val (l₀_x i) x| ≤ 1 := fun i ↦
    ⟨hl₀_ne i, fun l ↦ by
      rw [abs_div]
      exact (div_le_one (abs_pos.2 (hl₀_ne i))).2 (hl₀_max i l)⟩
  obtain ⟨idx_B, hspec⟩ := hw_B_spec B x (ball_subset_ball (hε_le B) hx)
    y (ball_subset_ball (hδ_le B) hy) hzero_out hnorm_in
  refine ⟨eAll ⟨B, idx_B⟩, fun i ↦ ?_⟩
  simpa [w] using hspec i

end LocalGeneral

/-! ### Main Theorem: Analytic Cube Skolemization -/

section MainTheorem

/-- **Analytic Cube Skolemization Theorem.** For any finite family of real analytic functions
$f_1, \dots, f_s$ on a neighborhood of $[-1, 1]^n \times [-1, 1]^k$, there exist finitely many
`anPowerFamily ⊥`-term functions $w_1, \dots, w_M : \mathbb{R}^n \to \mathbb{R}^k$ such that for
every $(x, y) \in [-1, 1]^n \times [-1, 1]^k$, some witness $w_m(x) \in [-1, 1]^k$ matches the
signs of all $f_i(x, y)$ simultaneously. -/
theorem exists_termFun_cube_skolem {n k s : ℕ}
    (f : Fin s → (Fin n → ℝ) × (Fin k → ℝ) → ℝ)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (unitCube n ×ˢ unitCube k)) :
    ∃ (M : ℕ) (w : Fin M → Fin k → (Fin n → ℝ) → ℝ),
      (∀ m j, IsTermFun (anPowerFamily ⊥) (w m j)) ∧
      (∀ x ∈ unitCube n, ∀ y ∈ unitCube k,
        ∃ m : Fin M, (fun j ↦ w m j x) ∈ unitCube k ∧
          ∀ i : Fin s,
            SignType.sign (f i (x, fun j ↦ w m j x)) = SignType.sign (f i (x, y))) := by
  classical
  induction k generalizing n s with
  | zero =>
    refine ⟨1, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j,
      fun x _ y _ ↦ ⟨0, ?_, fun i ↦ ?_⟩⟩
    · intro j _; exact Fin.elim0 j
    · exact congrArg (fun z ↦ SignType.sign (f i (x, z))) (funext fun j ↦ Fin.elim0 j)
  | succ k ih =>
    -- Augment `f` with the `2(k + 1)` affine boundary functions `1 - y j` and `1 + y j`.
    let AugIdx := Fin s ⊕ (Fin (k + 1) × Bool)
    let eAug : AugIdx ≃ Fin (Fintype.card AugIdx) := Fintype.equivFin AugIdx
    let f_aug :
        Fin (Fintype.card AugIdx) → (Fin n → ℝ) × (Fin (k + 1) → ℝ) → ℝ :=
      fun idx q ↦
        match eAug.symm idx with
        | Sum.inl i => f i q
        | Sum.inr (j, false) => 1 - q.2 j
        | Sum.inr (j, true) => 1 + q.2 j
    have hf_aug_an : ∀ idx, AnalyticOnNhd ℝ (f_aug idx) (unitCube n ×ˢ unitCube (k + 1)) := by
      intro idx
      dsimp only [f_aug]
      cases h : eAug.symm idx with
      | inl i => exact hf i
      | inr p =>
        rcases p with ⟨j, b⟩
        let projP : ((Fin n → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj j).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (k + 1) → ℝ))
        have hproj :
            AnalyticOnNhd ℝ (fun q : (Fin n → ℝ) × (Fin (k + 1) → ℝ) ↦ q.2 j)
              (unitCube n ×ˢ unitCube (k + 1)) := fun q _ ↦ projP.analyticAt q
        cases b
        · exact analyticOnNhd_const.sub hproj
        · exact analyticOnNhd_const.add hproj
    -- Apply local Skolemization at each `(x₀, y₀) ∈ unitCube n ×ˢ unitCube (k + 1)`.
    let Cube :=
      {p : (Fin n → ℝ) × (Fin (k + 1) → ℝ) // p ∈ unitCube n ×ˢ unitCube (k + 1)}
    have hlocal : ∀ p : Cube,
        ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
          ∃ (M_p : ℕ) (w_p : Fin M_p → Fin (k + 1) → (Fin n → ℝ) → ℝ),
            (∀ idx j, IsTermFun (anPowerFamily ⊥) (w_p idx j)) ∧
            (∀ x ∈ ball p.val.1 ε, ∀ y ∈ ball p.val.2 δ,
              ∃ idx : Fin M_p,
                ∀ l : Fin (Fintype.card AugIdx),
                  SignType.sign (f_aug l (x, fun j ↦ w_p idx j x)) =
                    SignType.sign (f_aug l (x, y))) := by
      intro p
      let g_p : Fin (Fintype.card AugIdx) → (Fin n → ℝ) × (Fin (k + 1) → ℝ) → ℝ :=
        fun l q ↦ f_aug l (p.val.1 + q.1, p.val.2 + q.2)
      have hg_p_an : ∀ l, AnalyticAt ℝ (g_p l) (0, 0) := fun l ↦
        (hf_aug_an l p.val p.property).comp_of_eq
          ((analyticAt_const.add analyticAt_fst).prod (analyticAt_const.add analyticAt_snd))
          (by simp)
      obtain ⟨ε, δ, hε, hδ, M_p, w₀, hw₀_term, hw₀_spec⟩ :=
        exists_termFun_local_skolem ih g_p hg_p_an
      let w_p : Fin M_p → Fin (k + 1) → (Fin n → ℝ) → ℝ := fun idx j x ↦
        p.val.2 j + w₀ idx j (x - p.val.1)
      have hw_p_term : ∀ idx j, IsTermFun (anPowerFamily ⊥) (w_p idx j) := fun idx j ↦
        (IsTermFun.const (p.val.2 j)).add
          (isTFun_comp (hw₀_term idx j) fun i ↦
            isTFun_sub (IsTermFun.proj i) (IsTermFun.const (p.val.1 i)))
      refine ⟨ε, δ, hε, hδ, M_p, w_p, hw_p_term, fun x hx y hy ↦ ?_⟩
      have hdx : x - p.val.1 ∈ ball (0 : Fin n → ℝ) ε := by
        simpa [mem_ball, dist_eq_norm] using hx
      have hdy : y - p.val.2 ∈ ball (0 : Fin (k + 1) → ℝ) δ := by
        simpa [mem_ball, dist_eq_norm] using hy
      obtain ⟨idx, hspec⟩ := hw₀_spec (x - p.val.1) hdx (y - p.val.2) hdy
      refine ⟨idx, fun l ↦ ?_⟩
      have h := hspec l
      have hx' : p.val.1 + (x - p.val.1) = x := add_sub_cancel p.val.1 x
      have hy' : p.val.2 + (y - p.val.2) = y := add_sub_cancel p.val.2 y
      have hw' : p.val.2 + (fun j ↦ w₀ idx j (x - p.val.1)) = fun j ↦ w_p idx j x := by
        ext j; rfl
      simpa [g_p, hx', hy', hw'] using h
    choose ε δ hε hδ M_p w_p hw_p_term hw_p_spec using hlocal
    have hcomp : IsCompact (unitCube n ×ˢ unitCube (k + 1)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    obtain ⟨F, hF_cov⟩ := hcomp.elim_finite_subcover
      (fun p : Cube ↦ ball p.val.1 (ε p) ×ˢ ball p.val.2 (δ p))
      (fun p ↦ isOpen_ball.prod isOpen_ball)
      (fun q hq ↦ mem_iUnion.2
        ⟨⟨q, hq⟩, mem_ball_self (hε ⟨q, hq⟩), mem_ball_self (hδ ⟨q, hq⟩)⟩)
    let AllIdx := Σ p : F, Fin (M_p p.val)
    let eAll : AllIdx ≃ Fin (Fintype.card AllIdx) := Fintype.equivFin AllIdx
    let w : Fin (Fintype.card AllIdx) → Fin (k + 1) → (Fin n → ℝ) → ℝ := fun idx j x ↦
      let ⟨p, idx_p⟩ := eAll.symm idx
      w_p p.val idx_p j x
    have hw_term : ∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j) := by
      intro idx j
      rcases hidx : eAll.symm idx with ⟨p, idx_p⟩
      have hEq : w idx j = w_p p.val idx_p j := by funext x; simp [w, hidx]
      rw [hEq]
      exact hw_p_term p.val idx_p j
    refine ⟨Fintype.card AllIdx, w, hw_term, fun x hx y hy ↦ ?_⟩
    have hcov := hF_cov (show (x, y) ∈ unitCube n ×ˢ unitCube (k + 1) from ⟨hx, hy⟩)
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨p, hp_mem, hx_p, hy_p⟩ := hcov
    obtain ⟨idx_p, hspec⟩ := hw_p_spec p x hx_p y hy_p
    refine ⟨eAll ⟨⟨p, hp_mem⟩, idx_p⟩, ?_, ?_⟩
    · intro j _
      have hyj : y j ∈ Icc (-1 : ℝ) 1 := hy j (Set.mem_univ j)
      have hle : w (eAll ⟨⟨p, hp_mem⟩, idx_p⟩) j x ≤ 1 := by
        have h := hspec (eAug (Sum.inr (j, false)))
        simp only [f_aug, Equiv.symm_apply_apply] at h
        have hnn := nonneg_of_sign_eq (by linarith [hyj.2]) h
        have hwj : w (eAll ⟨⟨p, hp_mem⟩, idx_p⟩) j x = w_p p idx_p j x := by simp [w]
        linarith
      have hge : -1 ≤ w (eAll ⟨⟨p, hp_mem⟩, idx_p⟩) j x := by
        have h := hspec (eAug (Sum.inr (j, true)))
        simp only [f_aug, Equiv.symm_apply_apply] at h
        have hnn := nonneg_of_sign_eq (by linarith [hyj.1]) h
        have hwj : w (eAll ⟨⟨p, hp_mem⟩, idx_p⟩) j x = w_p p idx_p j x := by simp [w]
        linarith
      exact ⟨hge, hle⟩
    · intro i
      have h := hspec (eAug (Sum.inl i))
      simpa [f_aug, w] using h

end MainTheorem

end Real

end
