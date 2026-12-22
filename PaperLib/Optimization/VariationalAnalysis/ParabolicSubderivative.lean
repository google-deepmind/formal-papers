/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EpiConvergence
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Parabolic Subderivatives, Parabolic Derivability, and Parabolic Regularity

Second-order parabolic variational analysis of sets and extended-real functions on real normed
and inner product spaces, following Rockafellar–Wets (Ch. 13) and Mohammadi–Sarabi (2020):

1. Parabolic derivability (`IsParabolicallyDerivableAtFor`), inner second-order tangent
   characterization, and polyhedra.
2. Parabolic subderivatives (`parabolicSubderiv`), parabolic epi-differentiability
   (`IsParabolicallyEpiDiffAtFor`), and parabolic regularity (`IsParabolicallyRegularAtFor`,
   `IsParabolicallyRegularSetAtFor`), with local congruence, lsc, and `limsup`/`liminf` criteria.
3. Fundamental inequality (Rockafellar–Wets Prop. 13.64), attainment and infimal formulas
   (Mohammadi–Sarabi Prop. 3.6), and twice epi-differentiability (Thm. 3.8).
4. Domain-Lipschitz functions and indicators (Props. 2.2, 4.1): effective domains of `subderiv`
   and `parabolicSubderiv`, parabolic derivability of `{x | f x ≠ ⊤}`, and indicator calculus.
5. Epi-convergence and convexity of `parabolicSubderiv` (Rockafellar–Wets Ex. 13.59, 13.62).
6. Polyhedral and concrete witnesses (nonpositive orthant in `EuclideanSpace ℝ (Fin m)`,
   `parabolaDyadicSet`, and `x ↦ -|x|` at `0`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Ch. 13.
- A. Mohammadi and M. E. Sarabi, *Twice epi-differentiability of extended-real-valued functions
  with applications in composite optimization*, SIAM J. Optim. 30 (2020), 2379–2409.

## References

* Nguyen Huy Chieu, Nguyen Thi Quynh Trang, Ha Anh Tuan, *Quadratic Growth and Strong Metric
  Subregularity of the Subdifferential for a Class of Non-prox-regular Functions*,
  arXiv:2109.03399 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma ereal_liminf_mono {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : u ≤ᶠ[l] v) : Filter.liminf u l ≤ Filter.liminf v l := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (ha.and h).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_liminf_le_liminf_comp {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [liminf_eq, liminf_eq]; exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma ereal_add_neg_coe_cancel (r : ℝ) (x : EReal) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  cases x with
  | bot => simp | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma ereal_sub_add_coe_cancel (r : ℝ) (x : EReal) :
    x + ((-r : ℝ) : EReal) + (r : EReal) = x := by
  simpa [neg_neg] using ereal_add_neg_coe_cancel (-r) x

private lemma ereal_pos_mul_add_coe {c : ℝ} (hc : 0 < c) (x : EReal) (r : ℝ) :
    (c : EReal) * (x + (r : EReal)) = (c : EReal) * x + ((c * r : ℝ) : EReal) := by
  have hp : (0 : EReal) < (c : EReal) := EReal.coe_pos.2 hc
  cases x with
  | bot => rw [EReal.bot_add _, EReal.mul_bot_of_pos hp, EReal.bot_add _]
  | top => rw [EReal.top_add_coe, EReal.mul_top_of_pos hp, EReal.top_add_coe]
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private noncomputable def ereal_orderIsoAddCoe (r : ℝ) : EReal ≃o EReal where
  toFun x := x + (r : EReal); invFun x := x + ((-r : ℝ) : EReal)
  left_inv := ereal_add_neg_coe_cancel r; right_inv := ereal_sub_add_coe_cancel r
  map_rel_iff' {x y} := ⟨fun h ↦ by
    have h' := add_le_add_left (show x + (r : EReal) ≤ y + (r : EReal) from h) ((-r : ℝ) : EReal)
    rwa [ereal_add_neg_coe_cancel r, ereal_add_neg_coe_cancel r] at h',
    fun h ↦ add_le_add_left h (r : EReal)⟩

private lemma ereal_liminf_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.liminf (fun x ↦ g x + (r : EReal)) l = Filter.liminf g l + (r : EReal) := by
  let e := ereal_orderIsoAddCoe r
  change Filter.liminf (fun x ↦ e (g x)) l = e (Filter.liminf g l); refine le_antisymm ?_ ?_
  · rw [liminf_eq, sSup_le_iff]; intro c hc; rw [← e.apply_symm_apply c]
    exact e.monotone (by rw [liminf_eq]; exact le_sSup (hc.mono fun _ hx ↦ e.symm_apply_le.2 hx))
  · rw [← e.le_symm_apply, liminf_eq, sSup_le_iff]; intro b hb
    rw [e.le_symm_apply, liminf_eq]; exact le_sSup (hb.mono fun _ hx ↦ e.monotone hx)

private lemma ereal_limsup_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.limsup (fun x ↦ g x + (r : EReal)) l = Filter.limsup g l + (r : EReal) := by
  let e := ereal_orderIsoAddCoe r
  change Filter.limsup (fun x ↦ e (g x)) l = e (Filter.limsup g l); refine le_antisymm ?_ ?_
  · rw [← e.symm_apply_le]; nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro b hb
    rw [e.symm_apply_le, limsup_eq]; exact sInf_le (hb.mono fun _ hx ↦ e.monotone hx)
  · nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro c hc; rw [← e.apply_symm_apply c]
    exact e.monotone (by rw [limsup_eq]; exact sInf_le (hc.mono fun _ hx ↦ e.le_symm_apply.2 hx))

private lemma ereal_le_of_forall_pos_sub {L R : EReal} {c : ℝ}
    (hε : ∀ ε > (0 : ℝ), L + ((c - ε : ℝ) : EReal) ≤ R) : L + (c : EReal) ≤ R := by
  cases L with
  | bot => simp
  | top => have h1 := hε 1 zero_lt_one; rw [EReal.top_add_coe] at h1; simpa using h1
  | coe a =>
    rw [← EReal.coe_add]; cases R with
    | bot => have h1 := hε 1 zero_lt_one; rw [← EReal.coe_add] at h1
             exact ((EReal.bot_lt_coe _).not_ge h1).elim
    | top => exact le_top
    | coe b =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hεp ↦ ?_
      have h1 := hε ε hεp; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma ereal_le_of_forall_pos_add {L R : EReal} {c : ℝ}
    (hε : ∀ ε > (0 : ℝ), L ≤ R + ((c + ε : ℝ) : EReal)) : L ≤ R + (c : EReal) := by
  cases R with
  | top => simp
  | bot => have h1 := hε 1 zero_lt_one; rw [EReal.bot_add _] at h1; simpa using h1
  | coe a =>
    rw [← EReal.coe_add]; cases L with
    | bot => exact bot_le
    | top => have h1 := hε 1 zero_lt_one; rw [← EReal.coe_add] at h1
             exact ((EReal.coe_lt_top _).not_ge h1).elim
    | coe b =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hεp ↦ ?_
      have h1 := hε ε hεp; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma ereal_liminf_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf u l + (c : EReal) ≤ Filter.liminf (fun x ↦ u x + (v x : EReal)) l :=
  ereal_le_of_forall_pos_sub fun ε hε ↦ by
    rw [← ereal_liminf_add_const]; refine ereal_liminf_mono ?_
    filter_upwards [hv.eventually (Ioi_mem_nhds (show c - ε < c by linarith))] with x hx
    exact add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)

private lemma ereal_liminf_add_tendsto_coe {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf (fun x ↦ u x + (v x : EReal)) l = Filter.liminf u l + (c : EReal) := by
  refine le_antisymm ?_ (ereal_liminf_add_tendsto_coe_le hv)
  have h1 := ereal_liminf_add_tendsto_coe_le (u := fun x ↦ u x + (v x : EReal)) hv.neg
  rw [show (fun x ↦ u x + (v x : EReal) + ((-v x : ℝ) : EReal)) = u from
    funext fun x ↦ ereal_add_neg_coe_cancel (v x) (u x)] at h1
  have h2 := add_le_add_left h1 (c : EReal); rwa [ereal_sub_add_coe_cancel] at h2

private lemma ereal_limsup_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun x ↦ u x + (v x : EReal)) l ≤ Filter.limsup u l + (c : EReal) :=
  ereal_le_of_forall_pos_add fun ε hε ↦ by
    rw [← ereal_limsup_add_const, limsup_eq, limsup_eq]; refine sInf_le_sInf fun b hb ↦ ?_
    filter_upwards [hb, hv.eventually (Iio_mem_nhds (show c < c + ε by linarith))] with x hxb hx
    exact (add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)).trans hxb

private lemma ereal_limsup_add_tendsto_coe {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun x ↦ u x + (v x : EReal)) l = Filter.limsup u l + (c : EReal) := by
  refine le_antisymm (ereal_limsup_add_tendsto_coe_le hv) ?_
  have h1 := ereal_limsup_add_tendsto_coe_le (u := fun x ↦ u x + (v x : EReal)) hv.neg
  rw [show (fun x ↦ u x + (v x : EReal) + ((-v x : ℝ) : EReal)) = u from
    funext fun x ↦ ereal_add_neg_coe_cancel (v x) (u x)] at h1
  have h2 := add_le_add_left h1 (c : EReal); rwa [ereal_sub_add_coe_cancel] at h2

private lemma ereal_liminf_coe_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {g : α → ℝ}
    {c : ℝ} (hg : Tendsto g l (𝓝 c)) : Filter.liminf (fun x ↦ (g x : EReal)) l = (c : EReal) :=
  ((continuous_coe_real_ereal.tendsto c).comp hg).liminf_eq

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma tendsto_nhdsGT_zero {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_zero : Tendsto t atTop (𝓝 0)) : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _ ht_zero
    (Eventually.of_forall ht_pos)

private lemma tendsto_nhdsGT_prod_nhds {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {g : ℝ × E → F} {z : E} {y : F} (hg : Continuous g) (hy : g (0, z) = y) :
    Tendsto g (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 y) :=
  (hy ▸ hg.tendsto (0, z)).mono_left
    (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)

private lemma ereal_tendsto_of_le_liminf_of_limsup_le {u : ℕ → EReal} {L : EReal}
    (hinf : L ≤ Filter.liminf u atTop) (hsup : Filter.limsup u atTop ≤ L) :
    Tendsto u atTop (𝓝 L) :=
  tendsto_of_le_liminf_of_limsup_le hinf hsup (by isBoundedDefault) (by isBoundedDefault)

private lemma ereal_tendsto_of_add_coe {u : ℕ → EReal} {v : ℕ → ℝ} {L : EReal} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hv : Tendsto v atTop (𝓝 c)) :
    Tendsto (fun k ↦ u k + (v k : EReal)) atTop (𝓝 (L + (c : EReal))) :=
  ereal_tendsto_of_le_liminf_of_limsup_le
    (by rw [ereal_liminf_add_tendsto_coe hv, hu.liminf_eq])
    (by rw [ereal_limsup_add_tendsto_coe hv, hu.limsup_eq])

private lemma exists_seq_of_liminf_lt {E : Type*} [SeminormedAddCommGroup E]
    {g : ℝ × E → EReal} {z : E} {b : ℕ → EReal}
    (hlt : ∀ k, Filter.liminf g (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) < b k) :
    ∃ (t : ℕ → ℝ) (u : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 z) ∧ (∀ k, dist (u k) z < 1 / ((k : ℝ) + 1)) ∧
      (∀ k, g (t k, u k) < b k) := by
  choose p hp using fun k : ℕ ↦
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) (hlt k)).and_eventually
      (prod_mem_prod (Ioo_mem_nhdsGT (inv_nat_pos k))
        (Metric.ball_mem_nhds z (inv_nat_pos k)))).exists
  exact ⟨fun k ↦ (p k).1, fun k ↦ (p k).2, fun k ↦ (hp k).2.1.1,
    squeeze_zero (fun k ↦ (hp k).2.1.1.le) (fun k ↦ (hp k).2.1.2.le) tendsto_inv_nat,
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hp k).2.2).le) tendsto_inv_nat),
    fun k ↦ Metric.mem_ball.1 (hp k).2.2, fun k ↦ (hp k).1⟩

private lemma exists_antitone_tendsto_gt {L : EReal} (hL : L ≠ ⊤) :
    ∃ a : ℕ → EReal, Antitone a ∧ (∀ m, L < a m) ∧ Tendsto a atTop (𝓝 L) := by
  cases L with
  | top => exact absurd rfl hL
  | bot =>
    refine ⟨fun m ↦ ((-(m : ℝ) : ℝ) : EReal),
      fun _ _ hmn ↦ EReal.coe_le_coe_iff.2 (neg_le_neg (Nat.cast_le.2 hmn)),
      fun _ ↦ EReal.bot_lt_coe _, tendsto_order.2 ⟨fun _ h ↦ (not_lt_bot h).elim, fun b hb ↦ ?_⟩⟩
    obtain ⟨r, _, hrb⟩ := EReal.exists_between_coe_real hb
    filter_upwards [eventually_gt_atTop (Nat.ceil (-r))] with m hm
    exact (EReal.coe_lt_coe_iff.2
      (by linarith [(Nat.le_ceil (-r)).trans_lt (Nat.cast_lt.2 hm)])).trans hrb
  | coe c =>
    refine ⟨fun m ↦ ((c + 1 / ((m : ℝ) + 1) : ℝ) : EReal),
      fun _ _ hmn ↦ EReal.coe_le_coe_iff.2 (add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) c),
      fun m ↦ EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right c (inv_nat_pos m)),
      (continuous_coe_real_ereal.tendsto c).comp
        (by simpa using (tendsto_const_nhds (x := c)).add tendsto_inv_nat)⟩

private def diagN (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => K 0
  | m + 1 => max (diagN K m + 1) (K (m + 1))

private lemma exists_diag_index (K : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (idx : ℕ → ℕ), StrictMono N ∧ (∀ m, K m ≤ N m) ∧
      (∀ k, N 0 ≤ k → N (idx k) ≤ k) ∧ (∀ m k, N m ≤ k → m ≤ idx k) := by
  let N := diagN K
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun m ↦ (Nat.lt_succ_self (N m)).trans_le (le_max_left _ _)
  let f : ℕ → ℕ → ℕ := fun k m ↦ if N m ≤ k then m else 0
  refine ⟨N, fun k ↦ (Finset.range (k + 1)).sup (f k), hN_strict,
    fun m ↦ by cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _,
    fun k hk ↦ ?_, fun m k hmk ↦ by
      simpa [f, hmk] using Finset.le_sup (f := f k)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ((hN_strict.id_le m).trans hmk)))⟩
  have hle : ∀ s : Finset ℕ, N (s.sup (f k)) ≤ k := fun s ↦ Finset.induction_on s (by simpa)
    fun a s _ ih ↦ by
      rw [Finset.sup_insert]; rcases le_total (f k a) (s.sup (f k)) with h | h
      · rwa [sup_eq_right.2 h]
      · rw [sup_eq_left.2 h]; dsimp only [f]; split_ifs with ha
        · exact ha
        · exact hk
  exact hle (Finset.range (k + 1))

private lemma ne_top_of_parabolic_lt_top {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {xBar w z : E} {t : ℝ} (ht : 0 < t)
    (h : (((2 / t ^ 2 : ℝ) : EReal) * (f (xBar + t • w + ((1 / 2) * t ^ 2) • z) +
      (-(f xBar).toReal - t * (subderiv f xBar w).toReal : ℝ))) < ⊤) :
    f (xBar + t • w + ((1 / 2) * t ^ 2) • z) ≠ ⊤ := fun htop ↦ by
  rw [htop, EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.2 (by positivity))] at h
  exact lt_irrefl _ h

/-! ### 1. Parabolic Derivability (`IsParabolicallyDerivableAtFor`) -/

section ParabolicDerivability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `S : Set E` is *parabolically derivable at `xBar` for `w`* if
`secondOrderTangentSet S xBar w` is nonempty and every `u ∈ secondOrderTangentSet S xBar w` is
realized by a curve `ξ : ℝ → E` in `S` on `[0, ε]` with `ξ 0 = xBar`, velocity `w`, and
second-order acceleration `u`. -/
def IsParabolicallyDerivableAtFor (S : Set E) (xBar w : E) : Prop :=
  (secondOrderTangentSet S xBar w).Nonempty ∧
  ∀ u ∈ secondOrderTangentSet S xBar w,
    ∃ (ε : ℝ) (ξ : ℝ → E), 0 < ε ∧ (∀ t ∈ Set.Icc (0 : ℝ) ε, ξ t ∈ S) ∧ ξ 0 = xBar ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ • (ξ t - xBar)) (𝓝[>] 0) (𝓝 w) ∧
      Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (ξ t - xBar - t • w)) (𝓝[>] 0) (𝓝 u)

/-- Definitional unfolding of `VariationalAnalysis.IsParabolicallyDerivableAtFor`. -/
theorem isParabolicallyDerivableAtFor_def (S : Set E) (xBar w : E) :
    IsParabolicallyDerivableAtFor S xBar w = ((secondOrderTangentSet S xBar w).Nonempty ∧
      ∀ u ∈ secondOrderTangentSet S xBar w,
        ∃ (ε : ℝ) (ξ : ℝ → E), 0 < ε ∧ (∀ t ∈ Set.Icc (0 : ℝ) ε, ξ t ∈ S) ∧ ξ 0 = xBar ∧
          Tendsto (fun t : ℝ ↦ t⁻¹ • (ξ t - xBar)) (𝓝[>] 0) (𝓝 w) ∧
          Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (ξ t - xBar - t • w)) (𝓝[>] 0) (𝓝 u)) := by rfl

/-- Logical characterization of `VariationalAnalysis.IsParabolicallyDerivableAtFor`. -/
@[simp, grind =] theorem isParabolicallyDerivableAtFor_iff {S : Set E} {xBar w : E} :
    IsParabolicallyDerivableAtFor S xBar w ↔ (secondOrderTangentSet S xBar w).Nonempty ∧
      ∀ u ∈ secondOrderTangentSet S xBar w,
        ∃ (ε : ℝ) (ξ : ℝ → E), 0 < ε ∧ (∀ t ∈ Set.Icc (0 : ℝ) ε, ξ t ∈ S) ∧ ξ 0 = xBar ∧
          Tendsto (fun t : ℝ ↦ t⁻¹ • (ξ t - xBar)) (𝓝[>] 0) (𝓝 w) ∧
          Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (ξ t - xBar - t • w)) (𝓝[>] 0) (𝓝 u) := by rfl

/-- Parabolic derivability implies nonemptiness of `secondOrderTangentSet S xBar w`. -/
theorem IsParabolicallyDerivableAtFor.nonempty_secondOrderTangentSet {S : Set E} {xBar w : E}
    (h : IsParabolicallyDerivableAtFor S xBar w) :
    (secondOrderTangentSet S xBar w).Nonempty := h.1

/-- Parabolic derivability of `S` at `xBar` for `w` forces `xBar ∈ S`. -/
theorem IsParabolicallyDerivableAtFor.mem_set {S : Set E} {xBar w : E}
    (h : IsParabolicallyDerivableAtFor S xBar w) : xBar ∈ S := by
  obtain ⟨u, hu⟩ := h.1; obtain ⟨ε, ξ, hε, hS, hξ0, _, _⟩ := h.2 u hu
  rw [← hξ0]; exact hS 0 ⟨le_rfl, hε.le⟩

private lemma parabolic_curve_vec_eq {xBar w u y : E} {t : ℝ} (ht : t ≠ 0) :
    (2 / t ^ 2) • (y - xBar - t • w) - u =
      (2 / t ^ 2) • (y - (xBar + t • w + (t ^ 2 / 2) • u)) := by
  rw [show (2 / t ^ 2) • (y - (xBar + t • w + (t ^ 2 / 2) • u)) =
    (2 / t ^ 2) • (y - xBar - t • w) - (2 / t ^ 2) • ((t ^ 2 / 2) • u) by
      rw [← smul_sub]; congr 1; abel,
    smul_smul, show (2 / t ^ 2) * (t ^ 2 / 2) = 1 by field_simp [ht], one_smul]

/-- When `xBar ∈ S`, parabolic derivability at `xBar` for `w` is equivalent to nonemptiness of
`secondOrderTangentSet S xBar w` and its equality with `innerSecondOrderTangentSet S xBar w`. -/
theorem isParabolicallyDerivableAtFor_iff_innerSecondOrderTangentSet {S : Set E} {xBar w : E}
    (hx : xBar ∈ S) :
    IsParabolicallyDerivableAtFor S xBar w ↔
      (secondOrderTangentSet S xBar w).Nonempty ∧
      secondOrderTangentSet S xBar w = innerSecondOrderTangentSet S xBar w := by
  constructor
  · intro h
    refine ⟨h.1, Subset.antisymm (fun u hu ↦ ?_)
      (innerSecondOrderTangentSet_subset_secondOrderTangentSet S xBar w)⟩
    obtain ⟨ε, ξ, hε, hS, _, _, hcurve⟩ := h.2 u hu
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), ξ t ∈ S :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hε) fun t ht ↦ hS t ⟨ht.1.le, ht.2.le⟩
    have hlim : Tendsto (fun t : ℝ ↦ ‖ξ t - (xBar + t • w + (t ^ 2 / 2) • u)‖ / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine (show Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖(2 / t ^ 2) • (ξ t - xBar - t • w) - u‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) by
        simpa [dist_eq_norm] using
          (tendsto_iff_dist_tendsto_zero.1 hcurve).const_mul (1 / 2 : ℝ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [parabolic_curve_vec_eq ht0.ne', norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t ^ 2)]; field_simp [ht0.ne']
    exact (mem_innerSecondOrderTangentSet_of_curve hmem hlim).2
  · rintro ⟨hne, heq⟩; refine ⟨hne, fun u hu ↦ ?_⟩
    rcases mem_innerSecondOrderTangentSet_iff.1 (heq ▸ hu) with ⟨_, hinf⟩
    have hex : ∀ t : ℝ, 0 < t → ∃ y ∈ S, dist (xBar + t • w + (t ^ 2 / 2) • u) y <
        Metric.infDist (xBar + t • w + (t ^ 2 / 2) • u) S + t ^ 3 := fun t ht ↦
      (Metric.infDist_lt_iff ⟨xBar, hx⟩).1 (lt_add_of_pos_right _ (pow_pos ht 3))
    classical
    let ξ : ℝ → E := fun t ↦ if ht : 0 < t then (hex t ht).choose else xBar
    have hacc : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (ξ t - xBar - t • w)) (𝓝[>] 0) (𝓝 u) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (g := fun t : ℝ ↦
        2 * (Metric.infDist (xBar + t • w + (t ^ 2 / 2) • u) S / t ^ 2 + t))
        (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (by simpa using (hinf.add ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
          nhdsWithin_le_nhds)).const_mul (2 : ℝ))
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hdist : dist (xBar + t • w + (t ^ 2 / 2) • u) (ξ t) <
          Metric.infDist (xBar + t • w + (t ^ 2 / 2) • u) S + t ^ 3 := by
        dsimp only [ξ]; split_ifs; exact (hex t ht0).choose_spec.2
      rw [dist_eq_norm, parabolic_curve_vec_eq ht0.ne', norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t ^ 2), norm_sub_rev, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans_eq
        (by field_simp [ht0.ne'])
    have hvel : Tendsto (fun t : ℝ ↦ t⁻¹ • (ξ t - xBar)) (𝓝[>] 0) (𝓝 w) := by
      have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const (2 : ℝ)
      refine (show Tendsto (fun t : ℝ ↦ w + (t / 2) • ((2 / t ^ 2) • (ξ t - xBar - t • w)))
        (𝓝[>] 0) (𝓝 w) by simpa using tendsto_const_nhds.add (hhalf.smul hacc)).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have ht0 : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
      rw [smul_smul, show (t / 2) * (2 / t ^ 2) = t⁻¹ by field_simp [ht0],
        smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul]; abel
    exact ⟨1, ξ, zero_lt_one, (fun t _ ↦ by
      dsimp only [ξ]; split_ifs with ht
      · exact (hex t ht).choose_spec.1
      · exact hx), by simp [ξ], hvel, hacc⟩

/-- Every convex polyhedron `{y | ∀ i, L i y ≤ b i}` is parabolically derivable at every
`xBar ∈ P` for every tangent direction `w ∈ posTangentConeAt P xBar`. -/
theorem isParabolicallyDerivableAtFor_polyhedron {ι : Type*} [Finite ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {xBar w : E}
    (hx : xBar ∈ {y : E | ∀ i, L i y ≤ b i})
    (hw : w ∈ posTangentConeAt {y : E | ∀ i, L i y ≤ b i} xBar) :
    IsParabolicallyDerivableAtFor {y : E | ∀ i, L i y ≤ b i} xBar w := by
  rw [isParabolicallyDerivableAtFor_iff_innerSecondOrderTangentSet hx]
  refine ⟨⟨0, ?_⟩, (innerSecondOrderTangentSet_polyhedron_eq_secondOrderTangentSet L b hx w).symm⟩
  rw [mem_secondOrderTangentSet_polyhedron_iff L b hx hw]; intro i _ _; simp

end ParabolicDerivability

/-! ### 2. Parabolic Subderivatives, Epi-Differentiability, and Regularity -/

section ParabolicSubderivDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parabolic difference quotient of `f : E → EReal` at `xBar` for direction `w`, with step
`t` and second-order direction `z`. -/
noncomputable def parabolicDiffQuotient (f : E → EReal) (xBar w : E) (t : ℝ) (z : E) : EReal :=
  (((2 / t ^ 2 : ℝ) : EReal) * (f (xBar + t • w + ((1 / 2) * t ^ 2) • z) +
    (-(f xBar).toReal - t * (subderiv f xBar w).toReal : ℝ)))

/-- Definitional unfolding of `VariationalAnalysis.parabolicDiffQuotient`. -/
theorem parabolicDiffQuotient_def (f : E → EReal) (xBar w : E) (t : ℝ) (z : E) :
    parabolicDiffQuotient f xBar w t z = (((2 / t ^ 2 : ℝ) : EReal) *
      (f (xBar + t • w + ((1 / 2) * t ^ 2) • z) +
        (-(f xBar).toReal - t * (subderiv f xBar w).toReal : ℝ))) := by rfl

/-- Evaluation formula for `VariationalAnalysis.parabolicDiffQuotient`. -/
@[simp] theorem parabolicDiffQuotient_apply (f : E → EReal) (xBar w : E) (t : ℝ) (z : E) :
    parabolicDiffQuotient f xBar w t z = (((2 / t ^ 2 : ℝ) : EReal) *
      (f (xBar + t • w + ((1 / 2) * t ^ 2) • z) +
        (-(f xBar).toReal - t * (subderiv f xBar w).toReal : ℝ))) := by rfl

/-- The parabolic subderivative `d²f(xBar; w | z)` of `f : E → EReal` at `xBar` for `w` in
direction `z`. -/
noncomputable def parabolicSubderiv (f : E → EReal) (xBar w z : E) : EReal :=
  Filter.liminf (fun p : ℝ × E ↦ parabolicDiffQuotient f xBar w p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z)

/-- Definitional unfolding of `VariationalAnalysis.parabolicSubderiv`. -/
theorem parabolicSubderiv_def (f : E → EReal) (xBar w z : E) :
    parabolicSubderiv f xBar w z = Filter.liminf
      (fun p : ℝ × E ↦ parabolicDiffQuotient f xBar w p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) := by rfl

/-- Evaluation formula for `VariationalAnalysis.parabolicSubderiv`. -/
theorem parabolicSubderiv_apply (f : E → EReal) (xBar w z : E) :
    parabolicSubderiv f xBar w z = Filter.liminf
      (fun p : ℝ × E ↦ parabolicDiffQuotient f xBar w p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) := by rfl

/-- Parabolic epi-differentiability of `f : E → EReal` at `xBar` for `w`. -/
def IsParabolicallyEpiDiffAtFor (f : E → EReal) (xBar w : E) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ subderiv f xBar w ≠ ⊥ ∧ subderiv f xBar w ≠ ⊤ ∧
  (∃ z : E, parabolicSubderiv f xBar w z ≠ ⊤) ∧
  ∀ (z : E) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
    ∃ zSeq : ℕ → E, Tendsto zSeq atTop (𝓝 z) ∧
      Tendsto (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k))
        atTop (𝓝 (parabolicSubderiv f xBar w z))

/-- Definitional unfolding of `VariationalAnalysis.IsParabolicallyEpiDiffAtFor`. -/
theorem isParabolicallyEpiDiffAtFor_def (f : E → EReal) (xBar w : E) :
    IsParabolicallyEpiDiffAtFor f xBar w = (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ subderiv f xBar w ≠ ⊥ ∧
      subderiv f xBar w ≠ ⊤ ∧ (∃ z : E, parabolicSubderiv f xBar w z ≠ ⊤) ∧
      ∀ (z : E) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ zSeq : ℕ → E, Tendsto zSeq atTop (𝓝 z) ∧
          Tendsto (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k))
            atTop (𝓝 (parabolicSubderiv f xBar w z))) := by rfl

/-- Logical characterization of `VariationalAnalysis.IsParabolicallyEpiDiffAtFor`. -/
@[simp, grind =] theorem isParabolicallyEpiDiffAtFor_iff {f : E → EReal} {xBar w : E} :
    IsParabolicallyEpiDiffAtFor f xBar w ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ subderiv f xBar w ≠ ⊥ ∧
      subderiv f xBar w ≠ ⊤ ∧ (∃ z : E, parabolicSubderiv f xBar w z ≠ ⊤) ∧
      ∀ (z : E) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ zSeq : ℕ → E, Tendsto zSeq atTop (𝓝 z) ∧
          Tendsto (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k))
            atTop (𝓝 (parabolicSubderiv f xBar w z)) := by rfl

/-- Local congruence of `parabolicSubderiv`: if `f₁ =ᶠ[𝓝 xBar] f₂`, then
`parabolicSubderiv f₁ xBar w z = parabolicSubderiv f₂ xBar w z`. -/
theorem parabolicSubderiv_congr_nhds {f₁ f₂ : E → EReal} {xBar : E} (h : f₁ =ᶠ[𝓝 xBar] f₂)
    (w z : E) : parabolicSubderiv f₁ xBar w z = parabolicSubderiv f₂ xBar w z := by
  have harg : Tendsto (fun p : ℝ × E ↦ xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 xBar) := tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
  rw [parabolicSubderiv_def, parabolicSubderiv_def]
  refine Filter.liminf_congr ((harg.eventually h).mono fun p hp ↦ ?_)
  simp only [parabolicDiffQuotient_apply, hp, h.eq_of_nhds, subderiv_congr_nhds h w]

/-- Sequential lower bound for `parabolicSubderiv`. -/
theorem parabolicSubderiv_le_liminf_seq {f : E → EReal} {xBar w z : E}
    {t : ℕ → ℝ} {zSeq : ℕ → E} (ht_pos : ∀ k, 0 < t k)
    (ht_zero : Tendsto t atTop (𝓝 0)) (hz : Tendsto zSeq atTop (𝓝 z)) :
    parabolicSubderiv f xBar w z ≤
      Filter.liminf (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k)) atTop := by
  rw [parabolicSubderiv_def]
  exact ereal_liminf_le_liminf_comp ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk hz) _

/-- The parabolic subderivative `z ↦ parabolicSubderiv f xBar w z` is lower semicontinuous. -/
theorem lowerSemicontinuous_parabolicSubderiv (f : E → EReal) (xBar w : E) :
    LowerSemicontinuous (parabolicSubderiv f xBar w) := by
  intro z y hy; obtain ⟨r, hyr, hr_lt⟩ := EReal.exists_between_coe_real hy
  rw [parabolicSubderiv_def] at hr_lt
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (eventually_lt_of_lt_liminf hr_lt)
  filter_upwards [interior_mem_nhds.2 hQ] with z' hz'
  refine hyr.trans_le ?_
  rw [parabolicSubderiv_def]; refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [prod_mem_prod hP (mem_interior_iff_mem_nhds.1 hz')] with p ⟨hpP, hpQ⟩
  exact (hPQ hpP hpQ).le

/-- Equivalent `limsup` characterization of parabolic epi-differentiability. -/
theorem isParabolicallyEpiDiffAtFor_iff_limsup {f : E → EReal} {xBar w : E} :
    IsParabolicallyEpiDiffAtFor f xBar w ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ subderiv f xBar w ≠ ⊥ ∧
      subderiv f xBar w ≠ ⊤ ∧ (∃ z : E, parabolicSubderiv f xBar w z ≠ ⊤) ∧
      ∀ (z : E) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ zSeq : ℕ → E, Tendsto zSeq atTop (𝓝 z) ∧
          Filter.limsup (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k)) atTop ≤
            parabolicSubderiv f xBar w z := by
  rw [isParabolicallyEpiDiffAtFor_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun z t ↦ imp_congr_right fun ht_pos ↦ imp_congr_right fun ht_zero ↦
        ⟨fun ⟨zSeq, hz, hlim⟩ ↦ ⟨zSeq, hz, hlim.limsup_eq.le⟩,
         fun ⟨zSeq, hz, hsup⟩ ↦ ⟨zSeq, hz, ereal_tendsto_of_le_liminf_of_limsup_le
           (parabolicSubderiv_le_liminf_seq ht_pos ht_zero hz) hsup⟩⟩

/-- Equivalent `liminf` characterization of parabolic epi-differentiability: because recovery is
quantified over all positive `t_k → 0`, `liminf ≤ parabolicSubderiv` implies full convergence. -/
theorem isParabolicallyEpiDiffAtFor_iff_liminf {f : E → EReal} {xBar w : E} :
    IsParabolicallyEpiDiffAtFor f xBar w ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ subderiv f xBar w ≠ ⊥ ∧
      subderiv f xBar w ≠ ⊤ ∧ (∃ z : E, parabolicSubderiv f xBar w z ≠ ⊤) ∧
      ∀ (z : E) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ zSeq : ℕ → E, Tendsto zSeq atTop (𝓝 z) ∧
          Filter.liminf (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k)) atTop ≤
            parabolicSubderiv f xBar w z := by
  rw [isParabolicallyEpiDiffAtFor_iff_limsup]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z t ht_pos ht_zero ↦ ?_,
      fun h z t ht_pos ht_zero ↦ ?_⟩
  · obtain ⟨zSeq, hz, hsup⟩ := h z t ht_pos ht_zero
    exact ⟨zSeq, hz, (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hsup⟩
  · by_cases htop : parabolicSubderiv f xBar w z = ⊤
    · exact ⟨fun _ ↦ z, tendsto_const_nhds, by rw [htop]; exact le_top⟩
    have hev : ∀ r > (0 : ℝ), ∀ b : EReal, parabolicSubderiv f xBar w z < b →
        ∀ᶠ k in atTop, ∃ u ∈ Metric.ball z r, parabolicDiffQuotient f xBar w (t k) u < b := by
      intro r hr b hb; by_contra hno
      obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop (show ∃ᶠ k in atTop,
        ∀ u ∈ Metric.ball z r, b ≤ parabolicDiffQuotient f xBar w (t k) u by
        simpa [Filter.Frequently, not_exists, not_and, not_lt] using hno)
      obtain ⟨zSeq, hz, hinf⟩ := h z (t ∘ φ) (fun k ↦ ht_pos (φ k))
        (ht_zero.comp hφ_mono.tendsto_atTop)
      exact hb.not_ge ((le_liminf_of_le (by isBoundedDefault)
        ((hz.eventually (Metric.ball_mem_nhds z hr)).mono fun k hk ↦ hφ_ge k (zSeq k) hk)).trans
        hinf)
    obtain ⟨a, ha_anti, ha_gt, ha_tend⟩ := exists_antitone_tendsto_gt htop
    choose K hK using fun m : ℕ ↦
      eventually_atTop.1 (hev (1 / ((m : ℝ) + 1)) (inv_nat_pos m) (a m) (ha_gt m))
    obtain ⟨N, idx, hN_strict, hKN, hidx_le, hidx_ge⟩ := exists_diag_index K
    let zSeq : ℕ → E := fun k ↦
      if hk : N 0 ≤ k then (hK (idx k) k ((hKN (idx k)).trans (hidx_le k hk))).choose else z
    refine ⟨zSeq, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, ge_of_tendsto ha_tend
      (Eventually.of_forall fun M ↦ limsup_le_of_le (by isBoundedDefault) ?_)⟩
    · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop (N M)] with k hk
      have hk0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
      dsimp only [zSeq]; split_ifs
      exact (Metric.mem_ball.1
        (hK (idx k) k ((hKN (idx k)).trans (hidx_le k hk0))).choose_spec.1).trans_le
        ((one_div_le_one_div_of_le (by positivity) (by gcongr; exact hidx_ge M k hk)).trans hM.le)
    · filter_upwards [eventually_ge_atTop (N M)] with k hk
      have hk0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
      dsimp only [zSeq]; split_ifs
      exact (hK (idx k) k ((hKN (idx k)).trans (hidx_le k hk0))).choose_spec.2.le.trans
        (ha_anti (hidx_ge M k hk))

end ParabolicSubderivDefs

section ParabolicRegularityDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parabolic regularity of `f : H → EReal` at `xBar` for `vBar`. -/
def IsParabolicallyRegularAtFor (f : H → EReal) (xBar vBar : H) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∀ w : H, secondSubderiv f xBar vBar w ≠ ⊤ →
    ∃ (t : ℕ → ℝ) (wSeq : ℕ → H), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto wSeq atTop (𝓝 w) ∧
      Tendsto (fun k ↦ secondDiffQuotient f xBar vBar (t k) (wSeq k))
        atTop (𝓝 (secondSubderiv f xBar vBar w)) ∧ ∃ M : ℝ, ∀ k, ‖wSeq k - w‖ / t k ≤ M

/-- Definitional unfolding of `VariationalAnalysis.IsParabolicallyRegularAtFor`. -/
theorem isParabolicallyRegularAtFor_def (f : H → EReal) (xBar vBar : H) :
    IsParabolicallyRegularAtFor f xBar vBar = (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
      ∀ w : H, secondSubderiv f xBar vBar w ≠ ⊤ →
        ∃ (t : ℕ → ℝ) (wSeq : ℕ → H), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
          Tendsto wSeq atTop (𝓝 w) ∧ Tendsto (fun k ↦ secondDiffQuotient f xBar vBar (t k)
            (wSeq k)) atTop (𝓝 (secondSubderiv f xBar vBar w)) ∧
          ∃ M : ℝ, ∀ k, ‖wSeq k - w‖ / t k ≤ M) := by rfl

/-- Logical characterization of `VariationalAnalysis.IsParabolicallyRegularAtFor`. -/
@[simp, grind =] theorem isParabolicallyRegularAtFor_iff {f : H → EReal} {xBar vBar : H} :
    IsParabolicallyRegularAtFor f xBar vBar ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
      ∀ w : H, secondSubderiv f xBar vBar w ≠ ⊤ →
        ∃ (t : ℕ → ℝ) (wSeq : ℕ → H), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
          Tendsto wSeq atTop (𝓝 w) ∧ Tendsto (fun k ↦ secondDiffQuotient f xBar vBar (t k)
            (wSeq k)) atTop (𝓝 (secondSubderiv f xBar vBar w)) ∧
          ∃ M : ℝ, ∀ k, ‖wSeq k - w‖ / t k ≤ M := by rfl

/-- Parabolic regularity of a set `S : Set H` at `xBar` for `vBar`. -/
def IsParabolicallyRegularSetAtFor (S : Set H) (xBar vBar : H) : Prop :=
  IsParabolicallyRegularAtFor (charIndicator S) xBar vBar

/-- Definitional unfolding of `VariationalAnalysis.IsParabolicallyRegularSetAtFor`. -/
theorem isParabolicallyRegularSetAtFor_def (S : Set H) (xBar vBar : H) :
    IsParabolicallyRegularSetAtFor S xBar vBar =
      IsParabolicallyRegularAtFor (charIndicator S) xBar vBar := by rfl

/-- Logical characterization of `VariationalAnalysis.IsParabolicallyRegularSetAtFor`. -/
@[simp, grind =] theorem isParabolicallyRegularSetAtFor_iff {S : Set H} {xBar vBar : H} :
    IsParabolicallyRegularSetAtFor S xBar vBar ↔
      IsParabolicallyRegularAtFor (charIndicator S) xBar vBar := by rfl

end ParabolicRegularityDefs

/-! ### 3. Fundamental Inequality, Parabolic Regularity, and Twice Epi-Differentiability -/

section FundamentalAndTwiceEpiDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact algebraic relation between second-order and parabolic difference quotients along a
critical direction `w ∈ criticalCone f xBar vBar` for `t > 0`. -/
theorem secondDiffQuotient_eq_parabolicDiffQuotient_sub_inner {f : H → EReal}
    {xBar vBar w : H} (hw : w ∈ criticalCone f xBar vBar) {t : ℝ} (ht : 0 < t) (z : H) :
    secondDiffQuotient f xBar vBar t (w + (t / 2) • z) =
      parabolicDiffQuotient f xBar w t z + (-(⟪z, vBar⟫_ℝ) : ℝ) := by
  have hsub : (subderiv f xBar w).toReal = ⟪vBar, w⟫_ℝ := by
    rw [mem_criticalCone_iff.1 hw, EReal.toReal_coe]
  simp only [secondDiffQuotient_apply, parabolicDiffQuotient_apply, hsub]
  have harg : xBar + t • (w + (t / 2) • z) = xBar + t • w + ((1 / 2) * t ^ 2) • z := by
    rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
  have hlin : -(f xBar).toReal - t * ⟪vBar, w + (t / 2) • z⟫_ℝ =
      (-(f xBar).toReal - t * ⟪vBar, w⟫_ℝ) + (-((t ^ 2 / 2) * ⟪z, vBar⟫_ℝ)) := by
    rw [inner_add_right, inner_smul_right, real_inner_comm vBar z]; ring
  rw [harg, hlin, EReal.coe_add, ← add_assoc,
    ereal_pos_mul_add_coe (by positivity : (0 : ℝ) < 2 / t ^ 2)]
  congr 2; field_simp [ht.ne']

/-- **Fundamental parabolic inequality** (Rockafellar–Wets, Proposition 13.64): for every
`w ∈ criticalCone f xBar vBar` and every `z : H`,
`secondSubderiv f xBar vBar w ≤ parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ)`. -/
theorem secondSubderiv_le_parabolicSubderiv_sub_inner {f : H → EReal} {xBar vBar w : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hw : w ∈ criticalCone f xBar vBar) (z : H) :
    secondSubderiv f xBar vBar w ≤ parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ) := by
  have hΦ₂ : Tendsto (fun p : ℝ × H ↦ w + (p.1 / 2) • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 w) :=
    tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
  have hcomp := ereal_liminf_le_liminf_comp (tendsto_fst.prodMk hΦ₂)
    (fun p : ℝ × H ↦ secondDiffQuotient f xBar vBar p.1 p.2)
  rw [← secondSubderiv_eq_liminf_secondDiffQuotient hbot htop] at hcomp
  have hcongr : Filter.liminf (fun p : ℝ × H ↦
      secondDiffQuotient f xBar vBar p.1 (w + (p.1 / 2) • p.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) =
      Filter.liminf (fun p : ℝ × H ↦
        parabolicDiffQuotient f xBar w p.1 p.2 + (-(⟪p.2, vBar⟫_ℝ) : ℝ))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) :=
    Filter.liminf_congr <| Filter.mem_of_superset
      (prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem) fun p ⟨ht, _⟩ ↦
        secondDiffQuotient_eq_parabolicDiffQuotient_sub_inner hw ht p.2
  have hinner : Tendsto (fun p : ℝ × H ↦ -⟪p.2, vBar⟫_ℝ) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z)
      (𝓝 (-⟪z, vBar⟫_ℝ)) :=
    (((continuous_id.inner continuous_const).neg).tendsto z).comp tendsto_snd
  rwa [hcongr, ereal_liminf_add_tendsto_coe hinner, ← parabolicSubderiv_def] at hcomp

/-- **Attainment of the parabolic infimum under parabolic regularity** (Mohammadi–Sarabi,
Proposition 3.6). -/
theorem exists_parabolicSubderiv_eq_secondSubderiv_of_isParabolicallyRegularAtFor
    [FiniteDimensional ℝ H] {f : H → EReal} {xBar vBar w : H}
    (hv : vBar ∈ proximalSubdiff f xBar)
    (hreg : IsParabolicallyRegularAtFor f xBar vBar)
    (hw_top : secondSubderiv f xBar vBar w ≠ ⊤) :
    ∃ zBar : H, parabolicSubderiv f xBar w zBar ≠ ⊤ ∧
      secondSubderiv f xBar vBar w =
        parabolicSubderiv f xBar w zBar + (-(⟪zBar, vBar⟫_ℝ) : ℝ) := by
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, _⟩
  have hw_crit : w ∈ criticalCone f xBar vBar :=
    by_contra fun hnot ↦ hw_top (secondSubderiv_eq_top_of_notMem_criticalCone hv hnot)
  obtain ⟨t, wSeq, ht_pos, ht_zero, _, hlim, M, hM⟩ := hreg.2.2 w hw_top
  let zSeq : ℕ → H := fun k ↦ (2 / t k) • (wSeq k - w)
  have hz_mem : ∀ k, zSeq k ∈ Metric.closedBall (0 : H) (max (2 * M) 0) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [zSeq]
    rw [norm_smul, Real.norm_of_nonneg (by have := ht_pos k; positivity), div_mul_eq_mul_div,
      mul_div_assoc]
    linarith [hM k, le_max_left (2 * M) 0]
  obtain ⟨zBar, _, φ, hφ_mono, hz_tend⟩ :=
    (isCompact_closedBall (0 : H) (max (2 * M) 0)).tendsto_subseq hz_mem
  have hz_tend' : Tendsto (fun k ↦ zSeq (φ k)) atTop (𝓝 zBar) := hz_tend
  have hrel : ∀ k, parabolicDiffQuotient f xBar w (t (φ k)) (zSeq (φ k)) +
      (-(⟪zSeq (φ k), vBar⟫_ℝ) : ℝ) = secondDiffQuotient f xBar vBar (t (φ k)) (wSeq (φ k)) := by
    intro k; have ht0 : t (φ k) ≠ 0 := (ht_pos (φ k)).ne'
    have hw_eq : wSeq (φ k) = w + (t (φ k) / 2) • zSeq (φ k) := by
      dsimp only [zSeq]
      rw [smul_smul, show (t (φ k) / 2) * (2 / t (φ k)) = 1 by field_simp [ht0], one_smul]; abel
    conv_rhs => rw [hw_eq]
    exact (secondDiffQuotient_eq_parabolicDiffQuotient_sub_inner hw_crit (ht_pos (φ k)) _).symm
  have hinner : Tendsto (fun k ↦ -⟪zSeq (φ k), vBar⟫_ℝ) atTop (𝓝 (-⟪zBar, vBar⟫_ℝ)) :=
    (((continuous_id.inner continuous_const).neg).tendsto zBar).comp hz_tend'
  have hlim_sub : Tendsto (fun k ↦ secondDiffQuotient f xBar vBar (t (φ k)) (wSeq (φ k)))
      atTop (𝓝 (secondSubderiv f xBar vBar w)) := hlim.comp hφ_mono.tendsto_atTop
  have hadd := add_le_add_left (parabolicSubderiv_le_liminf_seq (f := f) (xBar := xBar) (w := w)
    (z := zBar) (fun k ↦ ht_pos (φ k)) (ht_zero.comp hφ_mono.tendsto_atTop) hz_tend')
    ((-(⟪zBar, vBar⟫_ℝ) : ℝ) : EReal)
  rw [← ereal_liminf_add_tendsto_coe hinner,
    show (fun k ↦ parabolicDiffQuotient f xBar w (t (φ k)) (zSeq (φ k)) +
      (-(⟪zSeq (φ k), vBar⟫_ℝ) : ℝ)) =
      (fun k ↦ secondDiffQuotient f xBar vBar (t (φ k)) (wSeq (φ k))) from funext hrel,
    hlim_sub.liminf_eq] at hadd
  have heq : secondSubderiv f xBar vBar w =
      parabolicSubderiv f xBar w zBar + (-(⟪zBar, vBar⟫_ℝ) : ℝ) :=
    le_antisymm (secondSubderiv_le_parabolicSubderiv_sub_inner hbot htop hw_crit zBar) hadd
  exact ⟨zBar, fun hz_top ↦ hw_top (by rwa [hz_top, EReal.top_add_coe] at heq), heq⟩

/-- **Characterization of parabolic regularity by attainment** (Mohammadi–Sarabi, Prop. 3.6):
on a finite-dimensional real inner product space, for `vBar ∈ proximalSubdiff f xBar`, `f` is
parabolically regular at `xBar` for `vBar` if and only if every `w ∈ criticalCone f xBar vBar`
with `secondSubderiv f xBar vBar w ≠ ⊤` admits `zBar : H` attaining
`secondSubderiv f xBar vBar w = parabolicSubderiv f xBar w zBar + (-(⟪zBar, vBar⟫_ℝ) : ℝ)`. -/
theorem isParabolicallyRegularAtFor_iff_exists_parabolicSubderiv
    [FiniteDimensional ℝ H] {f : H → EReal} {xBar vBar : H}
    (hv : vBar ∈ proximalSubdiff f xBar) :
    IsParabolicallyRegularAtFor f xBar vBar ↔
      ∀ w ∈ criticalCone f xBar vBar, secondSubderiv f xBar vBar w ≠ ⊤ →
        ∃ zBar : H, parabolicSubderiv f xBar w zBar ≠ ⊤ ∧
          secondSubderiv f xBar vBar w =
            parabolicSubderiv f xBar w zBar + (-(⟪zBar, vBar⟫_ℝ) : ℝ) := by
  refine ⟨fun hreg _ _ hw_top ↦
    exists_parabolicSubderiv_eq_secondSubderiv_of_isParabolicallyRegularAtFor hv hreg hw_top,
    fun hatt ↦ ?_⟩
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, _⟩; refine ⟨hbot, htop, fun w hw_top ↦ ?_⟩
  have hw_crit : w ∈ criticalCone f xBar vBar :=
    by_contra fun hnot ↦ hw_top (secondSubderiv_eq_top_of_notMem_criticalCone hv hnot)
  obtain ⟨zBar, hz_top, heq⟩ := hatt w hw_crit hw_top
  have hz_bot : parabolicSubderiv f xBar w zBar ≠ ⊥ := fun hb ↦
    secondSubderiv_ne_bot_of_mem_proximalSubdiff hv w (by rwa [hb, EReal.bot_add _] at heq)
  let p : ℝ := (parabolicSubderiv f xBar w zBar).toReal
  have hp_eq : parabolicSubderiv f xBar w zBar = (p : EReal) :=
    (EReal.coe_toReal hz_top hz_bot).symm
  obtain ⟨t, zSeq, ht_pos, ht_zero, hz_tend, hz_dist, hq_lt⟩ :=
    exists_seq_of_liminf_lt (g := fun q : ℝ × H ↦ parabolicDiffQuotient f xBar w q.1 q.2)
      (z := zBar) (b := fun k ↦ ((p + 1 / ((k : ℝ) + 1) : ℝ) : EReal)) fun k ↦ by
        rw [← parabolicSubderiv_def, hp_eq, EReal.coe_lt_coe_iff]; linarith [inv_nat_pos k]
  let wSeq : ℕ → H := fun k ↦ w + (t k / 2) • zSeq k
  have hw_tend : Tendsto wSeq atTop (𝓝 w) := by
    simpa [wSeq] using tendsto_const_nhds.add ((ht_zero.div_const (2 : ℝ)).smul hz_tend)
  have hM : ∀ k, ‖wSeq k - w‖ / t k ≤ (‖zBar‖ + 1) / 2 := fun k ↦ by
    have ht0 : 0 < t k := ht_pos k
    have h1 : ‖zSeq k - zBar‖ ≤ 1 := (dist_eq_norm (zSeq k) zBar ▸ hz_dist k).le.trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    dsimp only [wSeq]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ t k / 2),
      show (t k / 2) * ‖zSeq k‖ / t k = ‖zSeq k‖ / 2 by field_simp [ht0.ne']]
    linarith [norm_sub_norm_le (zSeq k) zBar]
  refine ⟨t, wSeq, ht_pos, ht_zero, hw_tend, ereal_tendsto_of_le_liminf_of_limsup_le
    (secondSubderiv_le_liminf_seq hbot htop ht_pos ht_zero hw_tend) ?_, (‖zBar‖ + 1) / 2, hM⟩
  rw [show (fun k ↦ secondDiffQuotient f xBar vBar (t k) (wSeq k)) =
    (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k) + (-(⟪zSeq k, vBar⟫_ℝ) : ℝ)) from
    funext fun k ↦ secondDiffQuotient_eq_parabolicDiffQuotient_sub_inner hw_crit (ht_pos k) _]
  have hinner : Tendsto (fun k ↦ -⟪zSeq k, vBar⟫_ℝ) atTop (𝓝 (-⟪zBar, vBar⟫_ℝ)) :=
    (((continuous_id.inner continuous_const).neg).tendsto zBar).comp hz_tend
  rw [ereal_limsup_add_tendsto_coe hinner, heq, hp_eq]; refine add_le_add_left ?_ _
  have h1 : Tendsto (fun k : ℕ ↦ p + 1 / ((k : ℝ) + 1)) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add tendsto_inv_nat
  rw [← ((continuous_coe_real_ereal.tendsto p).comp h1).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun k ↦ (hq_lt k).le)
    (by isBoundedDefault) (by isBoundedDefault)

/-- **Infimal formula under parabolic regularity** (Mohammadi–Sarabi, Proposition 3.6). -/
theorem secondSubderiv_eq_iInf_parabolicSubderiv_of_isParabolicallyRegularAtFor
    [FiniteDimensional ℝ H] {f : H → EReal} {xBar vBar : H}
    (hv : vBar ∈ proximalSubdiff f xBar)
    (hreg : IsParabolicallyRegularAtFor f xBar vBar)
    {w : H} (hw : w ∈ criticalCone f xBar vBar) :
    secondSubderiv f xBar vBar w =
      ⨅ z : H, (parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ)) := by
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, _⟩
  refine le_antisymm
    (le_iInf fun z ↦ secondSubderiv_le_parabolicSubderiv_sub_inner hbot htop hw z) ?_
  by_cases hw_top : secondSubderiv f xBar vBar w = ⊤
  · rw [hw_top]; exact le_top
  obtain ⟨zBar, _, heq⟩ :=
    exists_parabolicSubderiv_eq_secondSubderiv_of_isParabolicallyRegularAtFor hv hreg hw_top
  rw [heq]; exact iInf_le _ zBar

/-- **Twice epi-differentiability from parabolic regularity and parabolic epi-differentiability**
(Mohammadi–Sarabi, Theorem 3.8). -/
theorem isTwiceEpiDiffAtFor_of_isParabolicallyRegularAtFor
    [FiniteDimensional ℝ H] {f : H → EReal} {xBar vBar : H}
    (hv : vBar ∈ proximalSubdiff f xBar)
    (hreg : IsParabolicallyRegularAtFor f xBar vBar)
    (hepi : ∀ w ∈ criticalCone f xBar vBar, IsParabolicallyEpiDiffAtFor f xBar w) :
    IsTwiceEpiDiffAtFor f xBar vBar := by
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, _⟩
  rw [isTwiceEpiDiffAtFor_iff]; refine ⟨hbot, htop, fun w t ht_pos ht_zero ↦ ?_⟩
  by_cases hw_top : secondSubderiv f xBar vBar w = ⊤
  · exact ⟨fun _ ↦ w, tendsto_const_nhds, ereal_tendsto_of_le_liminf_of_limsup_le
      (secondSubderiv_le_liminf_seq hbot htop ht_pos ht_zero tendsto_const_nhds)
      (by rw [hw_top]; exact le_top)⟩
  have hw_crit : w ∈ criticalCone f xBar vBar :=
    by_contra fun hnot ↦ hw_top (secondSubderiv_eq_top_of_notMem_criticalCone hv hnot)
  obtain ⟨zBar, _, heq⟩ :=
    exists_parabolicSubderiv_eq_secondSubderiv_of_isParabolicallyRegularAtFor hv hreg hw_top
  obtain ⟨zSeq, hz_tend, hz_q⟩ := (hepi w hw_crit).2.2.2.2.2 zBar t ht_pos ht_zero
  refine ⟨fun k ↦ w + (t k / 2) • zSeq k,
    by simpa using tendsto_const_nhds.add ((ht_zero.div_const (2 : ℝ)).smul hz_tend), ?_⟩
  rw [show (fun k ↦ secondDiffQuotient f xBar vBar (t k) (w + (t k / 2) • zSeq k)) =
    (fun k ↦ parabolicDiffQuotient f xBar w (t k) (zSeq k) + (-(⟪zSeq k, vBar⟫_ℝ) : ℝ)) from
      funext fun k ↦ secondDiffQuotient_eq_parabolicDiffQuotient_sub_inner hw_crit (ht_pos k) _,
    heq]
  exact ereal_tendsto_of_add_coe hz_q
    ((((continuous_id.inner continuous_const).neg).tendsto zBar).comp hz_tend)

end FundamentalAndTwiceEpiDiff

/-! ### 4. Domain-Lipschitz Functions, Effective Domain Tangents, and Indicators -/

section DomainLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under local Lipschitzness on `{x | f x ≠ ⊤}`, `subderiv f xBar w ≠ ⊥` for every `w : E`. -/
theorem subderiv_ne_bot_of_lipschitzOn_dom {f : E → EReal} {xBar : E} (htop : f xBar ≠ ⊤)
    (hlip : ∃ V ∈ 𝓝 xBar, (∀ y ∈ V, f y ≠ ⊥) ∧ ∃ ℓ ≥ (0 : ℝ),
      ∀ y₁ ∈ {x | f x ≠ ⊤} ∩ V, ∀ y₂ ∈ {x | f x ≠ ⊤} ∩ V,
        |(f y₁).toReal - (f y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖) (w : E) : subderiv f xBar w ≠ ⊥ := by
  rcases hlip with ⟨V, hV, hV_bot, ℓ, _, hlip⟩
  have harg : Tendsto (fun p : ℝ × E ↦ xBar + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 xBar) :=
    tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
  have hle : ((-(ℓ * ‖w‖) : ℝ) : EReal) ≤ subderiv f xBar w := by
    rw [subderiv_def]
    have hlim : Filter.liminf (fun p : ℝ × E ↦ ((-(ℓ * ‖p.2‖) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) = ((-(ℓ * ‖w‖) : ℝ) : EReal) := ereal_liminf_coe_of_tendsto
      ((((continuous_const.mul continuous_norm).neg).tendsto w).comp tendsto_snd)
    rw [← hlim]; refine ereal_liminf_mono ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem,
      harg.eventually hV] with p ⟨ht, _⟩ hyV
    have ht0 : (0 : ℝ) < p.1 := ht
    by_cases hy_top : f (xBar + p.1 • p.2) = ⊤
    · rw [hy_top, EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 ht0))]
      exact le_top
    · have hb := hlip (xBar + p.1 • p.2) ⟨hy_top, hyV⟩ xBar ⟨htop, mem_of_mem_nhds hV⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hb
      rw [← EReal.coe_toReal hy_top (hV_bot _ hyV), ← EReal.coe_add, ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      have hm := mul_le_mul_of_nonneg_left (show -(ℓ * (p.1 * ‖p.2‖)) ≤
        (f (xBar + p.1 • p.2)).toReal - (f xBar).toReal by linarith [(abs_le.1 hb).1])
        (inv_pos.2 ht0).le
      rw [show p.1⁻¹ * -(ℓ * (p.1 * ‖p.2‖)) = -(ℓ * ‖p.2‖) by field_simp [ht0.ne']] at hm
      linarith
  exact fun hbot ↦ (EReal.bot_lt_coe (-(ℓ * ‖w‖))).not_ge (hbot ▸ hle)

/-- **Effective domain of the first subderivative** (Mohammadi–Sarabi, Proposition 2.2): under
local Lipschitzness on `{x | f x ≠ ⊤}`,
`{w | subderiv f xBar w ≠ ⊤} = posTangentConeAt {x | f x ≠ ⊤} xBar`. -/
theorem dom_subderiv_eq_posTangentConeAt_dom {f : E → EReal} {xBar : E} (htop : f xBar ≠ ⊤)
    (hlip : ∃ V ∈ 𝓝 xBar, (∀ y ∈ V, f y ≠ ⊥) ∧ ∃ ℓ ≥ (0 : ℝ),
      ∀ y₁ ∈ {x | f x ≠ ⊤} ∩ V, ∀ y₂ ∈ {x | f x ≠ ⊤} ∩ V,
        |(f y₁).toReal - (f y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖) :
    {w : E | subderiv f xBar w ≠ ⊤} = posTangentConeAt {x : E | f x ≠ ⊤} xBar := by
  rcases hlip with ⟨V, hV, hV_bot, ℓ, _, hlip⟩
  ext w; simp only [mem_ofPred_eq, mem_posTangentConeAt_iff_exists_seq_pos]; constructor
  · intro hw_top
    obtain ⟨t, u, ht_pos, ht_zero, hu_tend, _, hlt⟩ := exists_seq_of_liminf_lt
      (g := fun p : ℝ × E ↦
        ((p.1⁻¹ : ℝ) : EReal) * (f (xBar + p.1 • p.2) + (-(f xBar).toReal : ℝ)))
      (z := w) (b := fun _ ↦ (⊤ : EReal)) fun _ ↦ by
        rw [← subderiv_def]; exact lt_top_iff_ne_top.2 hw_top
    refine ⟨t, u, ht_pos, ht_zero, hu_tend, fun k hf_top ↦ ?_⟩
    have h := hlt k
    rw [hf_top, EReal.top_add_coe,
      EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 (ht_pos k)))] at h; exact lt_irrefl _ h
  · rintro ⟨t, u, ht_pos, ht_zero, hu_tend, hmem⟩
    have harg : Tendsto (fun k ↦ xBar + t k • u k) atTop (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add (ht_zero.smul hu_tend)
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (ℓ * ‖w‖)) ?_; rw [subderiv_def]
    refine (ereal_liminf_le_liminf_comp ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk hu_tend)
      _).trans ?_
    have hlim : Filter.liminf (fun k ↦ ((ℓ * ‖u k‖ : ℝ) : EReal)) atTop =
        ((ℓ * ‖w‖ : ℝ) : EReal) := ereal_liminf_coe_of_tendsto
      (((continuous_const.mul continuous_norm).tendsto w).comp hu_tend)
    rw [← hlim]; refine ereal_liminf_mono ?_
    filter_upwards [harg.eventually hV] with k hkV
    have ht0 : 0 < t k := ht_pos k
    have hb := hlip (xBar + t k • u k) ⟨hmem k, hkV⟩ xBar ⟨htop, mem_of_mem_nhds hV⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hb
    rw [← EReal.coe_toReal (hmem k) (hV_bot _ hkV), ← EReal.coe_add, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    exact (mul_le_mul_of_nonneg_left (abs_le.1 hb).2 (inv_pos.2 ht0).le).trans_eq
      (by field_simp [ht0.ne'])

/-- The effective domain of `parabolicSubderiv f xBar w` is contained in
`secondOrderTangentSet {x | f x ≠ ⊤} xBar w`. -/
theorem dom_parabolicSubderiv_subset_secondOrderTangentSet_dom (f : E → EReal) (xBar w : E) :
    {z : E | parabolicSubderiv f xBar w z ≠ ⊤} ⊆
      secondOrderTangentSet {x : E | f x ≠ ⊤} xBar w := by
  intro z hz_top; rw [mem_secondOrderTangentSet_iff]
  obtain ⟨t, u, ht_pos, ht_zero, hu_tend, _, hlt⟩ := exists_seq_of_liminf_lt
    (g := fun p : ℝ × E ↦ parabolicDiffQuotient f xBar w p.1 p.2)
    (z := z) (b := fun _ ↦ (⊤ : EReal)) fun _ ↦ by
      rw [← parabolicSubderiv_def]; exact lt_top_iff_ne_top.2 hz_top
  exact ⟨t, u, ht_pos, ht_zero, hu_tend, fun k ↦ ne_top_of_parabolic_lt_top (ht_pos k) (hlt k)⟩

/-- **Effective domain of the parabolic subderivative** (Mohammadi–Sarabi, Proposition 4.1). -/
theorem dom_parabolicSubderiv_eq_secondOrderTangentSet_dom {f : E → EReal} {xBar w : E}
    (hlip : ∃ V ∈ 𝓝 xBar, (∀ y ∈ V, f y ≠ ⊥) ∧ ∃ ℓ ≥ (0 : ℝ),
      ∀ y₁ ∈ {x | f x ≠ ⊤} ∩ V, ∀ y₂ ∈ {x | f x ≠ ⊤} ∩ V,
        |(f y₁).toReal - (f y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖)
    (hepi : IsParabolicallyEpiDiffAtFor f xBar w) :
    {z : E | parabolicSubderiv f xBar w z ≠ ⊤} =
      secondOrderTangentSet {x : E | f x ≠ ⊤} xBar w := by
  refine Subset.antisymm (dom_parabolicSubderiv_subset_secondOrderTangentSet_dom f xBar w) ?_
  rcases hlip with ⟨V, hV, hV_bot, ℓ, _, hlip⟩
  obtain ⟨z₀, hz₀_top⟩ := hepi.2.2.2.2.1; intro u hu
  rcases mem_secondOrderTangentSet_iff.1 hu with ⟨t, uSeq, ht_pos, ht_zero, hu_tend, hu_mem⟩
  obtain ⟨zSeq, hz_tend, hz_q⟩ := hepi.2.2.2.2.2 z₀ t ht_pos ht_zero
  have harg : ∀ {s : ℕ → E} {v : E}, Tendsto s atTop (𝓝 v) →
      Tendsto (fun k ↦ xBar + t k • w + ((1 / 2) * (t k) ^ 2) • s k) atTop (𝓝 xBar) := fun hs ↦ by
    simpa using (tendsto_const_nhds.add (ht_zero.smul_const w)).add
      (((ht_zero.pow 2).const_mul (1 / 2 : ℝ)).smul hs)
  have hdiff : Tendsto (fun k ↦ ℓ * ‖uSeq k - zSeq k‖) atTop (𝓝 (ℓ * ‖u - z₀‖)) :=
    ((continuous_const.mul continuous_norm).tendsto (u - z₀)).comp (hu_tend.sub hz_tend)
  have hle : parabolicSubderiv f xBar w u ≤
      parabolicSubderiv f xBar w z₀ + ((ℓ * ‖u - z₀‖ : ℝ) : EReal) := by
    refine (parabolicSubderiv_le_liminf_seq ht_pos ht_zero hu_tend).trans ?_
    rw [← hz_q.liminf_eq, ← ereal_liminf_add_tendsto_coe hdiff]; refine ereal_liminf_mono ?_
    filter_upwards [(harg hu_tend).eventually hV, (harg hz_tend).eventually hV,
      hz_q.eventually (Iio_mem_nhds (lt_top_iff_ne_top.2 hz₀_top))] with k hyV hxV hq_lt
    have ht0 : 0 < t k := ht_pos k
    let yk : E := xBar + t k • w + ((1 / 2) * (t k) ^ 2) • uSeq k
    let xk : E := xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k
    have hx_top : f xk ≠ ⊤ := ne_top_of_parabolic_lt_top ht0 hq_lt
    have hb := hlip yk ⟨hu_mem k, hyV⟩ xk ⟨hx_top, hxV⟩
    rw [show yk - xk = ((1 / 2) * (t k) ^ 2) • (uSeq k - zSeq k) by
        dsimp only [yk, xk]; rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * (t k) ^ 2)] at hb
    simp only [parabolicDiffQuotient_apply]
    change (((2 / (t k) ^ 2 : ℝ) : EReal) * (f yk + _)) ≤
      (((2 / (t k) ^ 2 : ℝ) : EReal) * (f xk + _)) + ((ℓ * ‖uSeq k - zSeq k‖ : ℝ) : EReal)
    rw [← EReal.coe_toReal (hu_mem k) (hV_bot _ hyV), ← EReal.coe_toReal hx_top (hV_bot _ hxV),
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hm := mul_le_mul_of_nonneg_left (abs_le.1 hb).2 (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)
    rw [show (2 / (t k) ^ 2) * (ℓ * ((1 / 2) * (t k) ^ 2 * ‖uSeq k - zSeq k‖)) =
      ℓ * ‖uSeq k - zSeq k‖ by field_simp [ht0.ne']] at hm; linarith
  exact ne_top_of_le_ne_top (by
    cases h : parabolicSubderiv f xBar w z₀ with
    | top => exact absurd h hz₀_top | bot => simp
    | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _) hle

/-- **Parabolic derivability of the effective domain** (Mohammadi–Sarabi, Proposition 4.1). -/
theorem isParabolicallyDerivableAtFor_dom_of_isParabolicallyEpiDiffAtFor {f : E → EReal}
    {xBar w : E}
    (hlip : ∃ V ∈ 𝓝 xBar, (∀ y ∈ V, f y ≠ ⊥) ∧ ∃ ℓ ≥ (0 : ℝ),
      ∀ y₁ ∈ {x | f x ≠ ⊤} ∩ V, ∀ y₂ ∈ {x | f x ≠ ⊤} ∩ V,
        |(f y₁).toReal - (f y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖)
    (hepi : IsParabolicallyEpiDiffAtFor f xBar w) :
    IsParabolicallyDerivableAtFor {x : E | f x ≠ ⊤} xBar w := by
  have hx_dom : xBar ∈ {x : E | f x ≠ ⊤} := hepi.2.1
  have hdom_eq := dom_parabolicSubderiv_eq_secondOrderTangentSet_dom hlip hepi
  rw [isParabolicallyDerivableAtFor_iff_innerSecondOrderTangentSet hx_dom]
  obtain ⟨z₀, hz₀_top⟩ := hepi.2.2.2.2.1
  refine ⟨⟨z₀, hdom_eq ▸ hz₀_top⟩, Subset.antisymm (fun u hu ↦ ?_)
    (innerSecondOrderTangentSet_subset_secondOrderTangentSet _ xBar w)⟩
  have hu_top : parabolicSubderiv f xBar w u ≠ ⊤ := by
    change u ∈ {z : E | parabolicSubderiv f xBar w z ≠ ⊤}; rwa [hdom_eq]
  rw [mem_innerSecondOrderTangentSet_iff]; refine ⟨subset_closure hx_dom, ?_⟩
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
      ε ≤ Metric.infDist (xBar + t • w + (t ^ 2 / 2) • u) {x : E | f x ≠ ⊤} / t ^ 2 := fun k ↦ by
    obtain ⟨t, ht_ge, ht0, ht_lt⟩ :=
      (hfreq.and_eventually (Ioo_mem_nhdsGT (inv_nat_pos k))).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg (sq_nonneg _))]
      at ht_ge
    exact ⟨t, ht0, ht_lt, ht_ge⟩
  choose t ht using hex
  obtain ⟨uSeq, hu_tend, hu_q⟩ := hepi.2.2.2.2.2 u t (fun k ↦ (ht k).1)
    (squeeze_zero (fun k ↦ (ht k).1.le) (fun k ↦ (ht k).2.1.le) tendsto_inv_nat)
  obtain ⟨k, hmem_k, hlt_k⟩ :=
    (((hu_q.eventually (Iio_mem_nhds (lt_top_iff_ne_top.2 hu_top))).mono fun k hk ↦
      ne_top_of_parabolic_lt_top (ht k).1 hk).and
      ((show Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖u - uSeq k‖) atTop (𝓝 0) by
        simpa [dist_eq_norm, norm_sub_rev] using
          (tendsto_iff_dist_tendsto_zero.1 hu_tend).const_mul (1 / 2 : ℝ)).eventually
        (Iio_mem_nhds hε))).exists
  have h1 := Metric.infDist_le_dist_of_mem (s := {x : E | f x ≠ ⊤}) hmem_k
    (x := xBar + t k • w + ((t k) ^ 2 / 2) • u)
  rw [dist_eq_norm, show (xBar + t k • w + ((t k) ^ 2 / 2) • u) -
      (xBar + t k • w + ((1 / 2) * (t k) ^ 2) • uSeq k) =
      ((1 / 2) * (t k) ^ 2) • (u - uSeq k) by
        rw [smul_sub, show (t k) ^ 2 / 2 = (1 / 2) * (t k) ^ 2 by ring]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * (t k) ^ 2)] at h1
  have hle : Metric.infDist (xBar + t k • w + ((t k) ^ 2 / 2) • u) {x : E | f x ≠ ⊤} /
      (t k) ^ 2 ≤ (1 / 2) * ‖u - uSeq k‖ :=
    (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by field_simp [(ht k).1.ne'])
  linarith [(ht k).2.2]

omit [NormedSpace ℝ E] in
private lemma charIndicator_lipschitz (S : Set E) (xBar : E) :
    ∃ V ∈ 𝓝 xBar, (∀ y ∈ V, charIndicator S y ≠ ⊥) ∧ ∃ ℓ ≥ (0 : ℝ),
      ∀ y₁ ∈ {x | charIndicator S x ≠ ⊤} ∩ V, ∀ y₂ ∈ {x | charIndicator S x ≠ ⊤} ∩ V,
        |(charIndicator S y₁).toReal - (charIndicator S y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖ :=
  ⟨univ, univ_mem, fun y _ ↦ charIndicator_ne_bot S y, 0, le_rfl, fun _ hy₁ _ hy₂ ↦ by
    rw [setOf_charIndicator_ne_top] at hy₁ hy₂
    simp [charIndicator_of_mem hy₁.1, charIndicator_of_mem hy₂.1]⟩

/-- First subderivative of `charIndicator S` at `xBar ∈ S`. -/
theorem subderiv_charIndicator {S : Set E} {xBar : E} (hx : xBar ∈ S) (w : E) :
    subderiv (charIndicator S) xBar w = charIndicator (posTangentConeAt S xBar) w := by
  have hdom := dom_subderiv_eq_posTangentConeAt_dom (f := charIndicator S) (xBar := xBar)
    (by simp [charIndicator_of_mem hx]) (charIndicator_lipschitz S xBar)
  rw [setOf_charIndicator_ne_top] at hdom
  by_cases hw : w ∈ posTangentConeAt S xBar
  · rw [charIndicator_of_mem hw]; refine le_antisymm ?_ ?_
    · rcases mem_posTangentConeAt_iff_exists_seq_pos.1 hw with
        ⟨t, u, ht_pos, ht_zero, hu_tend, hmem⟩
      rw [subderiv_def]
      refine (ereal_liminf_le_liminf_comp ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk hu_tend)
        _).trans ?_
      rw [show (fun k ↦ ((t k)⁻¹ : ℝ) *
          (charIndicator S (xBar + t k • u k) + (-(charIndicator S xBar).toReal : ℝ))) =
          fun _ ↦ (0 : EReal) from funext fun k ↦ by
            rw [charIndicator_of_mem (hmem k), charIndicator_of_mem hx]; simp, liminf_const]
    · rw [subderiv_def]; refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with
        p ⟨ht, _⟩
      rw [charIndicator_of_mem hx]
      simp only [EReal.toReal_zero, neg_zero, EReal.coe_zero, add_zero]
      exact mul_nonneg (EReal.coe_nonneg.2 (inv_pos.2 (show (0 : ℝ) < p.1 from ht)).le)
        (charIndicator_nonneg S _)
  · rw [charIndicator_of_notMem hw]
    exact by_contra fun hne ↦
      hw (hdom ▸ (show w ∈ {u : E | subderiv (charIndicator S) xBar u ≠ ⊤} from hne))

/-- Parabolic subderivative of `charIndicator S` at `xBar ∈ S` for
`w ∈ posTangentConeAt S xBar`. -/
theorem parabolicSubderiv_charIndicator {S : Set E} {xBar w : E} (hx : xBar ∈ S)
    (hw : w ∈ posTangentConeAt S xBar) (z : E) :
    parabolicSubderiv (charIndicator S) xBar w z =
      charIndicator (secondOrderTangentSet S xBar w) z := by
  have hsub : subderiv (charIndicator S) xBar w = 0 := by
    rw [subderiv_charIndicator hx w, charIndicator_of_mem hw]
  by_cases hz : z ∈ secondOrderTangentSet S xBar w
  · rw [charIndicator_of_mem hz]; refine le_antisymm ?_ ?_
    · rcases mem_secondOrderTangentSet_iff.1 hz with ⟨t, zSeq, ht_pos, ht_zero, hz_tend, hmem⟩
      refine (parabolicSubderiv_le_liminf_seq ht_pos ht_zero hz_tend).trans ?_
      rw [show (fun k ↦ parabolicDiffQuotient (charIndicator S) xBar w (t k) (zSeq k)) =
        fun _ ↦ 0 from funext fun k ↦ by
          rw [parabolicDiffQuotient_apply, charIndicator_of_mem (hmem k), charIndicator_of_mem hx,
            hsub]; simp, liminf_const]
    · rw [parabolicSubderiv_def]; refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p _
      rw [parabolicDiffQuotient_apply, charIndicator_of_mem hx, hsub]
      simp only [EReal.toReal_zero, neg_zero, mul_zero, sub_zero, EReal.coe_zero, add_zero]
      exact mul_nonneg (EReal.coe_nonneg.2 (div_nonneg zero_le_two (sq_nonneg p.1)))
        (charIndicator_nonneg S _)
  · rw [charIndicator_of_notMem hz]; exact by_contra fun hne ↦ hz (setOf_charIndicator_ne_top S ▸
      dom_parabolicSubderiv_subset_secondOrderTangentSet_dom (charIndicator S) xBar w hne)

/-- Parabolic epi-differentiability of `charIndicator S` at `xBar ∈ S` for
`w ∈ posTangentConeAt S xBar` is equivalent to parabolic derivability of `S` at `xBar` for `w`. -/
theorem isParabolicallyEpiDiffAtFor_charIndicator_iff {S : Set E} {xBar w : E}
    (hx : xBar ∈ S) (hw : w ∈ posTangentConeAt S xBar) :
    IsParabolicallyEpiDiffAtFor (charIndicator S) xBar w ↔
      IsParabolicallyDerivableAtFor S xBar w := by
  have hsub : subderiv (charIndicator S) xBar w = 0 := by
    rw [subderiv_charIndicator hx w, charIndicator_of_mem hw]
  refine ⟨fun hepi ↦ setOf_charIndicator_ne_top S ▸
    isParabolicallyDerivableAtFor_dom_of_isParabolicallyEpiDiffAtFor
      (charIndicator_lipschitz S xBar) hepi, fun hder ↦ ?_⟩
  refine ⟨charIndicator_ne_bot S xBar, by simp [charIndicator_of_mem hx], by simp [hsub],
    by simp [hsub], ?_, fun z t ht_pos ht_zero ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hder.1
    exact ⟨z₀, by rw [parabolicSubderiv_charIndicator hx hw z₀, charIndicator_of_mem hz₀]; simp⟩
  · rw [parabolicSubderiv_charIndicator hx hw z]
    by_cases hz : z ∈ secondOrderTangentSet S xBar w
    · rw [charIndicator_of_mem hz]; obtain ⟨ε, ξ, hε, hS, _, _, hacc⟩ := hder.2 z hz
      let zSeq : ℕ → E := fun k ↦ (2 / (t k) ^ 2) • (ξ (t k) - xBar - t k • w)
      have ht_nhds := tendsto_nhdsGT_zero ht_pos ht_zero
      refine ⟨zSeq, hacc.comp ht_nhds, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [ht_nhds.eventually (Ioo_mem_nhdsGT hε)] with k ⟨hk0, hkε⟩
      have harg : xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k = ξ (t k) := by
        dsimp only [zSeq]
        rw [smul_smul, show (1 / 2) * (t k) ^ 2 * (2 / (t k) ^ 2) = 1 by field_simp [hk0.ne'],
          one_smul]; abel
      rw [parabolicDiffQuotient_apply, harg, charIndicator_of_mem (hS (t k) ⟨hk0.le, hkε.le⟩),
        charIndicator_of_mem hx, hsub]; simp
    · rw [charIndicator_of_notMem hz]
      refine ⟨fun _ ↦ z, tendsto_const_nhds, ereal_tendsto_of_le_liminf_of_limsup_le ?_ le_top⟩
      have hle := parabolicSubderiv_le_liminf_seq (f := charIndicator S) (xBar := xBar) (w := w)
        (z := z) ht_pos ht_zero tendsto_const_nhds
      rwa [parabolicSubderiv_charIndicator hx hw z, charIndicator_of_notMem hz] at hle

end DomainLipschitz

/-! ### 5. Epi-Convergence and Convexity of the Parabolic Subderivative -/

section ConvexityAndEpiConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Epi-convergence of parabolic difference quotients** (Rockafellar–Wets, Exercise 13.59). -/
theorem epiTendsto_parabolicDiffQuotient {f : E → EReal} {xBar w : E}
    (hepi : IsParabolicallyEpiDiffAtFor f xBar w) {t : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0)) :
    Convex.EpiTendsto (fun k ↦ parabolicDiffQuotient f xBar w (t k))
      (parabolicSubderiv f xBar w) :=
  Convex.epiTendsto_iff.2
    ⟨fun _ _ hz ↦ parabolicSubderiv_le_liminf_seq ht_pos ht_zero hz,
     fun z ↦ hepi.2.2.2.2.2 z t ht_pos ht_zero⟩

/-- **Convexity of the parabolic subderivative** (Rockafellar–Wets, Exercise 13.62): if `f` has
convex epigraph and is parabolically epi-differentiable at `xBar` for `w`, then
`parabolicSubderiv f xBar w` has convex epigraph. -/
theorem convex_epigraph_parabolicSubderiv_of_convex {f : E → EReal} {xBar w : E}
    (hconv : Convex ℝ (epigraph f)) (hepi : IsParabolicallyEpiDiffAtFor f xBar w) :
    Convex ℝ (epigraph (parabolicSubderiv f xBar w)) := by
  rintro ⟨z₁, α₁⟩ h₁ ⟨z₂, α₂⟩ h₂ a b ha hb hab; rw [mem_epigraph_iff] at h₁ h₂ ⊢
  have hgoal : parabolicSubderiv f xBar w (a • z₁ + b • z₂) ≤
      (0 : EReal) + ((a * α₁ + b * α₂ : ℝ) : EReal) :=
    ereal_le_of_forall_pos_add fun ε hε ↦ by
      rw [zero_add]; let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      obtain ⟨z₁Seq, hz₁_tend, hz₁_q⟩ := hepi.2.2.2.2.2 z₁ t inv_nat_pos tendsto_inv_nat
      obtain ⟨z₂Seq, hz₂_tend, hz₂_q⟩ := hepi.2.2.2.2.2 z₂ t inv_nat_pos tendsto_inv_nat
      refine (parabolicSubderiv_le_liminf_seq inv_nat_pos tendsto_inv_nat
        ((hz₁_tend.const_smul a).add (hz₂_tend.const_smul b))).trans ?_
      have hlim_c : Filter.liminf (fun _ : ℕ ↦ ((a * α₁ + b * α₂ + ε : ℝ) : EReal)) atTop =
          ((a * α₁ + b * α₂ + ε : ℝ) : EReal) := liminf_const _
      rw [← hlim_c]; refine ereal_liminf_mono ?_
      filter_upwards [hz₁_q.eventually (Iio_mem_nhds (h₁.trans_lt (EReal.coe_lt_coe_iff.2
        (show α₁ < α₁ + ε by linarith)))), hz₂_q.eventually (Iio_mem_nhds (h₂.trans_lt
        (EReal.coe_lt_coe_iff.2 (show α₂ < α₂ + ε by linarith))))] with k hk₁ hk₂
      have ht0 : 0 < t k := inv_nat_pos k; let s : ℝ := (1 / 2) * (t k) ^ 2
      let c : ℝ := (f xBar).toReal + t k * (subderiv f xBar w).toReal
      have hs_pos : 0 < s := by dsimp only [s]; positivity
      have hmul_le : ∀ {x : E} {β : ℝ}, parabolicDiffQuotient f xBar w (t k) x < (β : EReal) →
          (xBar + t k • w + s • x, c + s * β) ∈ epigraph f := fun {x β} hq ↦ by
        rw [mem_epigraph_iff]; rw [parabolicDiffQuotient_apply] at hq
        cases hfx : f (xBar + t k • w + s • x) with
        | bot => exact bot_le
        | top =>
          rw [hfx, EReal.top_add_coe,
            EReal.mul_top_of_pos (EReal.coe_pos.2 (by positivity))] at hq
          exact False.elim ((EReal.coe_lt_top β).not_gt hq)
        | coe y =>
          rw [hfx, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hq
          rw [EReal.coe_le_coe_iff]
          have h1 := mul_le_mul_of_nonneg_left hq.le hs_pos.le
          rw [show s * ((2 / (t k) ^ 2) * (y + (-(f xBar).toReal -
            t k * (subderiv f xBar w).toReal))) = y - c by
            dsimp only [s, c]; field_simp [ht0.ne']; ring] at h1; linarith
      have hcomb := hconv (hmul_le hk₁) (hmul_le hk₂) ha hb hab; rw [mem_epigraph_iff] at hcomb
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
      have hx_eq : a • (xBar + t k • w + s • z₁Seq k) + b • (xBar + t k • w + s • z₂Seq k) =
          xBar + t k • w + s • (a • z₁Seq k + b • z₂Seq k) := by
        have h1 : a • xBar + b • xBar = xBar := by rw [← add_smul, hab, one_smul]
        have h2 : a • (t k • w) + b • (t k • w) = t k • w := by rw [← add_smul, hab, one_smul]
        rw [smul_add, smul_add, smul_add, smul_add, smul_comm a s, smul_comm b s, smul_add]
        conv_rhs => rw [← h1, ← h2]
        abel
      have hr_eq : a * (c + s * (α₁ + ε)) + b * (c + s * (α₂ + ε)) =
          c + s * (a * α₁ + b * α₂ + ε) := by linear_combination (c + s * ε) * hab
      rw [hx_eq, hr_eq] at hcomb
      have hadd := add_le_add_left hcomb ((-c : ℝ) : EReal)
      rw [← EReal.coe_add, show c + s * (a * α₁ + b * α₂ + ε) + -c =
        s * (a * α₁ + b * α₂ + ε) by ring] at hadd
      have hmul := mul_le_mul_of_nonneg_left hadd
        (EReal.coe_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2))
      rwa [← EReal.coe_mul, show (2 / (t k) ^ 2) * (s * (a * α₁ + b * α₂ + ε)) =
        a * α₁ + b * α₂ + ε by dsimp only [s]; field_simp [ht0.ne'],
        show (-c : ℝ) = -(f xBar).toReal - t k * (subderiv f xBar w).toReal by
          dsimp only [c]; ring] at hmul
  simpa using hgoal

end ConvexityAndEpiConvergence

/-! ### 6. Polyhedral and Concrete Witnesses -/

section PolyhedralAndWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The indicator of a convex polyhedron is parabolically epi-differentiable at every `xBar ∈ P`
for every tangent direction `w ∈ posTangentConeAt P xBar`. -/
theorem isParabolicallyEpiDiffAtFor_charIndicator_polyhedron {ι : Type*} [Finite ι]
    (L : ι → H →L[ℝ] ℝ) (b : ι → ℝ) {xBar w : H}
    (hx : xBar ∈ {y : H | ∀ i, L i y ≤ b i})
    (hw : w ∈ posTangentConeAt {y : H | ∀ i, L i y ≤ b i} xBar) :
    IsParabolicallyEpiDiffAtFor (charIndicator {y : H | ∀ i, L i y ≤ b i}) xBar w :=
  (isParabolicallyEpiDiffAtFor_charIndicator_iff hx hw).2
    (isParabolicallyDerivableAtFor_polyhedron L b hx hw)

/-- Every convex polyhedron `P = {y | ∀ i, L i y ≤ b i}` is parabolically regular at `xBar ∈ P`
for every normal vector `vBar` satisfying `∀ y ∈ P, ⟪vBar, y - xBar⟫_ℝ ≤ 0`. -/
theorem isParabolicallyRegularSetAtFor_polyhedron {ι : Type*} [Finite ι]
    (L : ι → H →L[ℝ] ℝ) (b : ι → ℝ) {xBar vBar : H}
    (hx : xBar ∈ {y : H | ∀ i, L i y ≤ b i})
    (hv : ∀ y ∈ {y : H | ∀ i, L i y ≤ b i}, ⟪vBar, y - xBar⟫_ℝ ≤ 0) :
    IsParabolicallyRegularSetAtFor {y : H | ∀ i, L i y ≤ b i} xBar vBar := by
  let P : Set H := {y : H | ∀ i, L i y ≤ b i}
  have hv_prox : vBar ∈ proximalSubdiff (charIndicator P) xBar :=
    convex_subdiff_subset_proximalSubdiff (charIndicator P) xBar
      ((mem_subdifferential_charIndicator_iff (innerₗ H)).2 ⟨hx, fun y hy ↦ by
        rw [innerₗ_apply_apply, real_inner_comm]; exact hv y hy⟩)
  rw [isParabolicallyRegularSetAtFor_iff, isParabolicallyRegularAtFor_iff]
  refine ⟨charIndicator_ne_bot P xBar, by simp [charIndicator_of_mem hx], fun w hw_top ↦ ?_⟩
  have hw_crit : w ∈ criticalCone (charIndicator P) xBar vBar :=
    by_contra fun hnot ↦ hw_top (secondSubderiv_eq_top_of_notMem_criticalCone hv_prox hnot)
  have hw_sub : charIndicator (posTangentConeAt P xBar) w = (⟪vBar, w⟫_ℝ : EReal) := by
    rw [← subderiv_charIndicator hx w]; exact mem_criticalCone_iff.1 hw_crit
  have hw_tan : w ∈ posTangentConeAt P xBar := by_contra fun hnot ↦ by
    rw [charIndicator_of_notMem hnot] at hw_sub; exact EReal.coe_ne_top _ hw_sub.symm
  have hinner_zero : ⟪vBar, w⟫_ℝ = 0 := by
    rw [charIndicator_of_mem hw_tan] at hw_sub; exact EReal.coe_eq_zero.1 hw_sub.symm
  have hw_ineq : ∀ i, L i xBar = b i → L i w ≤ 0 := by
    rwa [posTangentConeAt_polyhedron_eq L b hx] at hw_tan
  have hray : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, xBar + t • w ∈ P := by
    have hfin : ∀ i : ι, ∃ δi > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δi, L i (xBar + t • w) ≤ b i := by
      intro i; by_cases hact : L i xBar = b i
      · exact ⟨1, zero_lt_one, fun t ht ↦ by
          rw [map_add, map_smul, smul_eq_mul, hact]; nlinarith [hw_ineq i hact, ht.1]⟩
      · have hlt : L i xBar < b i := lt_of_le_of_ne (hx i) hact
        refine ⟨(b i - L i xBar) / (|L i w| + 1), by positivity, fun t ht ↦ ?_⟩
        rw [map_add, map_smul, smul_eq_mul]
        have hm : t * L i w ≤ t * (|L i w| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (L i w)]) ht.1
        have hs : t * (|L i w| + 1) ≤ b i - L i xBar :=
          (mul_le_mul_of_nonneg_right ht.2 (by positivity : (0 : ℝ) ≤ |L i w| + 1)).trans_eq
            (div_mul_cancel₀ _ (by positivity)); linarith
    choose δi hδi_pos hδi_le using hfin; cases isEmpty_or_nonempty ι with
    | inl hE => exact ⟨1, zero_lt_one, fun _ _ i ↦ hE.elim i⟩
    | inr _ =>
      let _ : Fintype ι := Fintype.ofFinite ι
      exact ⟨Finset.univ.inf' Finset.univ_nonempty δi,
        (Finset.lt_inf'_iff _).2 fun i _ ↦ hδi_pos i,
        fun t ht i ↦ hδi_le i t ⟨ht.1, ht.2.trans (Finset.inf'_le _ (Finset.mem_univ i))⟩⟩
  obtain ⟨δ, hδ, hray_mem⟩ := hray
  have hev_zero : (fun k : ℕ ↦ secondDiffQuotient (charIndicator P) xBar vBar
      (1 / ((k : ℝ) + 1)) w) =ᶠ[atTop] fun _ ↦ (0 : EReal) := by
    filter_upwards [tendsto_inv_nat.eventually (Iio_mem_nhds hδ)] with k hk
    rw [secondDiffQuotient_apply, charIndicator_of_mem (hray_mem _ ⟨(inv_nat_pos k).le, hk.le⟩),
      charIndicator_of_mem hx, hinner_zero]; simp
  have hsd_zero : secondSubderiv (charIndicator P) xBar vBar w = 0 := by
    have hx_bot : charIndicator P xBar ≠ ⊥ := charIndicator_ne_bot P xBar
    have hx_top : charIndicator P xBar ≠ ⊤ := by
      rw [charIndicator_of_mem hx]; exact EReal.zero_ne_top
    refine le_antisymm ((secondSubderiv_le_liminf_seq hx_bot hx_top inv_nat_pos tendsto_inv_nat
      tendsto_const_nhds).trans (by rw [Filter.liminf_congr hev_zero, liminf_const])) ?_
    rw [secondSubderiv_eq_liminf_secondDiffQuotient hx_bot hx_top]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with
      p ⟨ht, _⟩
    have ht0 : (0 : ℝ) < p.1 := ht
    rw [secondDiffQuotient_apply, charIndicator_of_mem hx]
    simp only [EReal.toReal_zero, neg_zero, zero_sub]
    by_cases hmem : xBar + p.1 • p.2 ∈ P
    · rw [charIndicator_of_mem hmem, zero_add, ← EReal.coe_mul, EReal.coe_nonneg]
      have hd : ⟪vBar, p.1 • p.2⟫_ℝ ≤ 0 := by
        simpa only [add_sub_cancel_left] using hv (xBar + p.1 • p.2) hmem
      rw [inner_smul_right] at hd; exact mul_nonneg (by positivity) (by linarith)
    · rw [charIndicator_of_notMem hmem, EReal.top_add_coe,
        EReal.mul_top_of_pos (EReal.coe_pos.2 (by positivity : (0 : ℝ) < 2 / p.1 ^ 2))]
      exact le_top
  exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ w, inv_nat_pos, tendsto_inv_nat, tendsto_const_nhds,
    by rw [hsd_zero]; exact tendsto_const_nhds.congr' hev_zero.symm, 0, fun _ ↦ by simp⟩

private lemma nonposOrthant_mem_proximalSubdiff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i, 0 ≤ v i) :
    v ∈ proximalSubdiff (charIndicator {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ 0}) 0 :=
  convex_subdiff_subset_proximalSubdiff _ _
    ((mem_subdifferential_charIndicator_iff (innerₗ (EuclideanSpace ℝ (Fin m)))).2
      ⟨fun _ ↦ le_rfl, fun y hy ↦ by
        rw [sub_zero, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hv i) (hy i)⟩)

/-- Characterization of the limiting subdifferential of the nonpositive orthant indicator
at `0`. -/
theorem mem_innerLimitingSubdiff_charIndicator_nonposOrthant_iff {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ innerLimitingSubdiff (charIndicator {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ 0}) 0 ↔
      ∀ i, 0 ≤ v i := by
  let C : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i, y i ≤ 0}; refine ⟨fun hv i ↦ ?_, fun hv ↦
    proximalSubdiff_subset_innerLimitingSubdiff _ _ (nonposOrthant_mem_proximalSubdiff hv)⟩
  rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hv with
    ⟨_, _, xSeq, vSeq, hfrech, _, _, hv_tend⟩
  refine ge_of_tendsto ((EuclideanSpace.proj i).continuous.tendsto v |>.comp hv_tend)
    (Eventually.of_forall fun k ↦ ?_)
  change 0 ≤ vSeq k i
  rcases mem_innerFrechetSubdiff_iff_exists_pos.1 (hfrech k) with ⟨_, htop_k, hbound_k⟩
  have hx_mem : xSeq k ∈ C := by_contra fun hnot ↦ htop_k (charIndicator_of_notMem hnot)
  by_contra hneg; obtain ⟨δ, hδ, hbound⟩ := hbound_k (-(vSeq k i) / 2) (by linarith)
  let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ
  let y : EuclideanSpace ℝ (Fin m) := xSeq k - t • EuclideanSpace.single i (1 : ℝ)
  have hy_mem : y ∈ C := fun j ↦ by
    dsimp only [y]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]; split_ifs <;> linarith [hx_mem j]
  have hsub : y - xSeq k = (-t) • EuclideanSpace.single i (1 : ℝ) := by
    dsimp only [y]; rw [neg_smul]; abel
  have hnorm : ‖y - xSeq k‖ = t := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one]
  have hq := hbound y (hnorm.trans_lt (half_lt_self hδ))
  rw [charIndicator_of_mem hx_mem, charIndicator_of_mem hy_mem, hnorm, hsub, inner_smul_right,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, EReal.toReal_zero, zero_add,
    show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hq; nlinarith

/-- Parabolic epi-differentiability of the nonpositive orthant indicator at `0`. -/
theorem isParabolicallyEpiDiffAtFor_charIndicator_nonposOrthant {m : ℕ}
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ i, w i ≤ 0) : IsParabolicallyEpiDiffAtFor
      (charIndicator {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ 0}) 0 w := by
  let L : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hx : (0 : EuclideanSpace ℝ (Fin m)) ∈ {y | ∀ i, L i y ≤ 0} := fun _ ↦ le_rfl
  exact isParabolicallyEpiDiffAtFor_charIndicator_polyhedron L (fun _ ↦ 0) hx
    (by rw [posTangentConeAt_polyhedron_eq L (fun _ ↦ 0) hx]; intro i _; exact hw i)

/-- Parabolic regularity of the nonpositive orthant indicator at `0`. -/
theorem isParabolicallyRegularAtFor_charIndicator_nonposOrthant {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i, 0 ≤ v i) : IsParabolicallyRegularAtFor
      (charIndicator {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ 0}) 0 v := by
  let L : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  refine isParabolicallyRegularSetAtFor_polyhedron L (fun _ ↦ 0) (fun _ ↦ le_rfl) fun y hy ↦ ?_
  rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hy i) (hv i)

/-- Twice epi-differentiability of the nonpositive orthant indicator at `0`. -/
theorem isTwiceEpiDiffAtFor_charIndicator_nonposOrthant {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i, 0 ≤ v i) :
    IsTwiceEpiDiffAtFor (charIndicator {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ 0}) 0 v := by
  let C : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i, y i ≤ 0}
  have hx : (0 : EuclideanSpace ℝ (Fin m)) ∈ C := fun _ ↦ le_rfl
  refine isTwiceEpiDiffAtFor_of_isParabolicallyRegularAtFor (nonposOrthant_mem_proximalSubdiff hv)
    (isParabolicallyRegularAtFor_charIndicator_nonposOrthant hv) fun w hw ↦ ?_
  have hw_sub : charIndicator (posTangentConeAt C 0) w = (⟪v, w⟫_ℝ : EReal) := by
    rw [← subderiv_charIndicator hx w]; exact mem_criticalCone_iff.1 hw
  have hw_tan : w ∈ posTangentConeAt C 0 := by_contra fun hnot ↦ by
    rw [charIndicator_of_notMem hnot] at hw_sub; exact EReal.coe_ne_top _ hw_sub.symm
  let L : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  exact isParabolicallyEpiDiffAtFor_charIndicator_nonposOrthant fun i ↦
    ((posTangentConeAt_polyhedron_eq L (fun _ ↦ 0) hx) ▸ hw_tan) i rfl

private lemma zero_mem_parabolaDyadicSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaDyadicSet := by
  rw [mem_parabolaDyadicSet_iff]; left; rw [mem_parabolaSet_iff]; simp

/-- Negative witness: `parabolaDyadicSet` is not parabolically derivable at `0` for `e₀`. -/
theorem not_isParabolicallyDerivableAtFor_parabolaDyadicSet :
    ¬ IsParabolicallyDerivableAtFor parabolaDyadicSet 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [isParabolicallyDerivableAtFor_iff_innerSecondOrderTangentSet zero_mem_parabolaDyadicSet]
  rintro ⟨_, heq⟩
  exact zero_notMem_innerSecondOrderTangentSet_parabolaDyadicSet
    (heq ▸ zero_mem_secondOrderTangentSet_parabolaDyadicSet)

/-- Negative witness: `charIndicator parabolaDyadicSet` is not parabolically epi-differentiable
at `0` for `e₀`. -/
theorem not_isParabolicallyEpiDiffAtFor_charIndicator_parabolaDyadicSet :
    ¬ IsParabolicallyEpiDiffAtFor (charIndicator parabolaDyadicSet) 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [isParabolicallyEpiDiffAtFor_charIndicator_iff zero_mem_parabolaDyadicSet
    (innerTangentCone_subset_posTangentConeAt _ _
      euclideanSingle_zero_mem_innerTangentCone_parabolaDyadicSet)]
  exact not_isParabolicallyDerivableAtFor_parabolaDyadicSet

/-- Negative witness: `x ↦ -|x|` on `ℝ` is not parabolically regular at `0` for `0`. -/
theorem not_isParabolicallyRegularAtFor_neg_abs_zero :
    ¬ IsParabolicallyRegularAtFor (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) 0 0 := by
  let f : ℝ → EReal := fun x ↦ ((-|x| : ℝ) : EReal)
  have hf0 : (f 0).toReal = 0 := by simp [f]
  let t₀ : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) ^ 2)
  have ht₀_pos : ∀ k, 0 < t₀ k := fun k ↦ by dsimp only [t₀]; positivity
  have ht₀_tend : Tendsto t₀ atTop (𝓝 0) := by
    have h1 : t₀ = fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 := by
      ext k; dsimp only [t₀]; rw [one_div_pow]
    rw [h1, show (0 : ℝ) = 0 ^ 2 by norm_num]
    exact tendsto_inv_nat.pow 2
  have hsd_bot : secondSubderiv f 0 0 0 = ⊥ := by
    refine le_antisymm ?_ bot_le
    have hle := secondSubderiv_le_liminf_seq (f := f) (xBar := 0) (v := 0) (w := 0)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ht₀_pos ht₀_tend tendsto_inv_nat
    have hseq : (fun k : ℕ ↦ secondDiffQuotient f 0 0 (t₀ k) (1 / ((k : ℝ) + 1))) =
        fun k : ℕ ↦ ((-(2 * ((k : ℝ) + 1)) : ℝ) : EReal) := by
      ext k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [secondDiffQuotient_apply, hf0]
      simp only [zero_add, inner_zero_left, mul_zero, sub_zero, neg_zero, EReal.coe_zero,
        add_zero, smul_eq_mul, f, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      rw [abs_of_pos (mul_pos (ht₀_pos k) (inv_nat_pos k))]; dsimp only [t₀]; field_simp [hk.ne']
    rw [hseq] at hle
    refine hle.trans ?_
    exact (tendsto_order.2 ⟨fun _ h ↦ (not_lt_bot h).elim, fun b hb ↦ by
      obtain ⟨r, _, hrb⟩ := EReal.exists_between_coe_real hb
      filter_upwards [eventually_gt_atTop (Nat.ceil (-r))] with k hk
      exact (EReal.coe_lt_coe_iff.2 (by
        linarith [(Nat.le_ceil (-r)).trans_lt (Nat.cast_lt.2 hk)])).trans hrb⟩).liminf_eq.le
  intro hreg
  have hne : secondSubderiv f 0 0 0 ≠ ⊤ := by
    rw [hsd_bot]; exact ((EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)).ne
  obtain ⟨t, wSeq, ht_pos, _, _, hlim, M, hM⟩ := hreg.2.2 0 hne
  rw [hsd_bot] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe (-(2 * M))))).exists
  refine hk.not_ge ?_; have ht0 : 0 < t k := ht_pos k; rw [secondDiffQuotient_apply, hf0]
  simp only [zero_add, inner_zero_left, mul_zero, sub_zero, neg_zero, EReal.coe_zero, add_zero,
    smul_eq_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  rw [abs_mul, abs_of_pos ht0,
    show (2 / (t k) ^ 2) * -(t k * |wSeq k|) = -(2 * (|wSeq k| / t k)) by field_simp [ht0.ne']]
  linarith [show |wSeq k| / t k ≤ M by simpa [Real.norm_eq_abs] using hM k]

end PolyhedralAndWitnesses

end VariationalAnalysis
