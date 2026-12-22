module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Lagrange

/-!
# Weighted Best Uniform Polynomial Error, Attainment, and Lower Bounds

This module defines the degree-`n` weighted best uniform polynomial approximation error on compact
real intervals `Set.Icc a b` for continuous weight functions `w : C(Set.Icc a b, ℝ)`,
establishes basic monotonicity and attainment of best approximants via finite-dimensional
compactness, proves the weighted de la Vallée Poussin lower bound, and defines
`Polynomial.IsWeightedUniformEquioscillatingOn`.

## Main declarations

* `Polynomial.weightedBestUniformError`: degree-`n` weighted best uniform polynomial
  approximation error `inf_{p ∈ P_n} ‖w * (f - p|_{[a,b]})‖` on `C(Set.Icc a b, ℝ)`, with
  `_def`, `_nonneg`, `_le_of_mem_degreeLE`, `_zero`, `_le_norm`, and `_anti` API.
* `Polynomial.exists_weightedBestUniformApproximant`: existence of a degree-`n` polynomial
  attaining `Polynomial.weightedBestUniformError`.
* `Polynomial.le_weightedBestUniformError_of_alternating` and
  `Polynomial.le_weightedBestUniformError_of_forall_le_alternating`: weighted de la Vallée
  Poussin lower bounds from alternating weighted residuals along `n + 2` strictly increasing nodes.
* `Polynomial.IsWeightedUniformEquioscillatingOn`,
  `Polynomial.isWeightedUniformEquioscillatingOn_def`, and
  `Polynomial.isWeightedUniformEquioscillatingOn_iff`: weighted alternating equioscillation at
  `n + 2` strictly increasing nodes in `Set.Icc a b`.

## References

* Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*, arXiv:2307.15600 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Weighted Best Uniform Error and Attainment -/

/-- The degree-`n` weighted best uniform polynomial approximation error of `f : C(Set.Icc a b, ℝ)`
with respect to weight `w : C(Set.Icc a b, ℝ)`, defined as the infimum of
`‖w * (f - p|_{[a,b]})‖` over `p ∈ Polynomial.degreeLE ℝ n`. -/
noncomputable def weightedBestUniformError (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ)) : ℝ :=
  sInf (Set.range fun p : Polynomial.degreeLE ℝ n ↦
    ‖w * (f - p.val.toContinuousMapOn (Set.Icc a b))‖)

/-- Definitional unfolding of `Polynomial.weightedBestUniformError` as an infimum over
`Polynomial.degreeLE ℝ n`. -/
theorem weightedBestUniformError_def (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ)) :
    weightedBestUniformError a b n w f =
      sInf (Set.range fun p : Polynomial.degreeLE ℝ n ↦
        ‖w * (f - p.val.toContinuousMapOn (Set.Icc a b))‖) := by
  rfl

/-- The weighted best uniform polynomial approximation error is nonnegative. -/
theorem weightedBestUniformError_nonneg (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ)) :
    0 ≤ weightedBestUniformError a b n w f :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

/-- Every polynomial `p` of degree at most `n` bounds
`Polynomial.weightedBestUniformError a b n w f` above by
`‖w * (f - p.toContinuousMapOn (Set.Icc a b))‖`. -/
theorem weightedBestUniformError_le_of_mem_degreeLE {a b : ℝ} {n : ℕ}
    (w f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) :
    weightedBestUniformError a b n w f ≤ ‖w * (f - p.toContinuousMapOn (Set.Icc a b))‖ :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩ ⟨⟨p, hp⟩, rfl⟩

/-- The weighted best uniform polynomial approximation error of the zero function is zero. -/
@[simp, grind =]
theorem weightedBestUniformError_zero (a b : ℝ) (n : ℕ) (w : C(Set.Icc a b, ℝ)) :
    weightedBestUniformError a b n w 0 = 0 := by
  refine le_antisymm ?_ (weightedBestUniformError_nonneg a b n w 0)
  have h0 := weightedBestUniformError_le_of_mem_degreeLE (a := a) (b := b) (n := n) w 0 (zero_mem _)
  have hzero : (0 : ℝ[X]).toContinuousMapOn (Set.Icc a b) = 0 :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).map_zero
  simpa [hzero] using h0

/-- Testing against the zero polynomial bounds `Polynomial.weightedBestUniformError a b n w f` by
`‖w * f‖`. -/
theorem weightedBestUniformError_le_norm (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ)) :
    weightedBestUniformError a b n w f ≤ ‖w * f‖ := by
  have h0 := weightedBestUniformError_le_of_mem_degreeLE (a := a) (b := b) (n := n) w f (zero_mem _)
  have hzero : (0 : ℝ[X]).toContinuousMapOn (Set.Icc a b) = 0 :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).map_zero
  simpa [hzero] using h0

/-- Increasing the polynomial degree bound `m ≤ n` does not increase the weighted best uniform
approximation error. -/
theorem weightedBestUniformError_anti (a b : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (w f : C(Set.Icc a b, ℝ)) :
    weightedBestUniformError a b n w f ≤ weightedBestUniformError a b m w f := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact weightedBestUniformError_le_of_mem_degreeLE w f
    (Polynomial.degreeLE_mono (Nat.cast_le.mpr hmn) p.property)

/-- **Existence of a weighted best uniform polynomial approximant**: for every `a b : ℝ`, `n : ℕ`,
and `w f : C(Set.Icc a b, ℝ)`, there exists `p ∈ Polynomial.degreeLE ℝ n` attaining
`Polynomial.weightedBestUniformError a b n w f`. -/
theorem exists_weightedBestUniformApproximant (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ)) :
    ∃ p ∈ Polynomial.degreeLE ℝ n,
      ‖w * (f - p.toContinuousMapOn (Set.Icc a b))‖ = weightedBestUniformError a b n w f := by
  let ψ : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) :=
    (LinearMap.mulLeft ℝ w).comp (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap
  let V : Submodule ℝ C(Set.Icc a b, ℝ) := (Polynomial.degreeLE ℝ n).map ψ
  have hfg : (Polynomial.degreeLE ℝ n).FG := ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩
  have : Module.Finite ℝ (Polynomial.degreeLE ℝ n) := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite ℝ V := Module.Finite.map (Polynomial.degreeLE ℝ n) ψ
  let wf : C(Set.Icc a b, ℝ) := w * f
  let K : Set V := Metric.closedBall 0 (2 * ‖wf‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (2 * ‖wf‖)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hcont : ContinuousOn (fun v : V ↦ ‖wf - v.val‖) K := by fun_prop
  obtain ⟨v₀, -, hv₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  have hv₀_le_norm : ‖wf - v₀.val‖ ≤ ‖wf‖ := by
    have h0K : (0 : V) ∈ K := Metric.mem_closedBall_self (by positivity)
    simpa using hv₀_min h0K
  have hv₀_all : ∀ v : V, ‖wf - v₀.val‖ ≤ ‖wf - v.val‖ := by
    intro v
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖wf‖ < ‖v.val‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have htri : ‖v.val‖ - ‖wf‖ ≤ ‖wf - v.val‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le v.val wf
      linarith
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp v₀.property
  have hmul_sub : ∀ q : ℝ[X], w * (f - q.toContinuousMapOn (Set.Icc a b)) = wf - ψ q := fun q ↦ by
    change w * (f - q.toContinuousMapOn (Set.Icc a b)) =
        w * f - w * q.toContinuousMapOn (Set.Icc a b)
    exact mul_sub w f (q.toContinuousMapOn (Set.Icc a b))
  refine ⟨p, hp, le_antisymm ?_ (weightedBestUniformError_le_of_mem_degreeLE w f hp)⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  have hqV : ψ q.val ∈ V := Submodule.mem_map_of_mem q.property
  have hle := hv₀_all ⟨ψ q.val, hqV⟩
  dsimp only
  rw [hmul_sub p, hmul_sub q.val, hpv]
  exact hle

/-! ### Weighted de la Vallée Poussin Lower Bound -/

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by
  rw [← sq_abs, abs_sign_mul_negOnePow hσ k, one_pow]

private lemma sign_negOnePow_mul_eq_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) :
    σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]

private lemma signed_weighted_res_le_norm {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (w f : C(Set.Icc a b, ℝ)) (q : ℝ[X]) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    σ * (-1) ^ k * (w ⟨x, hx⟩ * (f ⟨x, hx⟩ - q.eval x)) ≤
      ‖w * (f - q.toContinuousMapOn (Set.Icc a b))‖ :=
  (le_abs_self _).trans (by
    rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (w * (f - q.toContinuousMapOn (Set.Icc a b))) ⟨x, hx⟩)

private lemma degree_lt_card_fin_of_mem_degreeLE {n m : ℕ} (hnm : n < m) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    p.degree < (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.mem_degreeLE.mp hp).trans_lt (by norm_cast)

/-- **Weighted de la Vallée Poussin lower bound**: for a strictly positive continuous weight `w`
on `Set.Icc a b`, if `w * (f - p)` alternates strictly in sign along `n + 2` strictly increasing
nodes in `Set.Icc a b` for `p ∈ Polynomial.degreeLE ℝ n`, then the minimum weighted residual
magnitude at those nodes bounds `Polynomial.weightedBestUniformError a b n w f` from below. -/
theorem le_weightedBestUniformError_of_alternating {a b : ℝ} {w : C(Set.Icc a b, ℝ)}
    (hw : ∀ t, 0 < w t) (f : C(Set.Icc a b, ℝ)) {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ k, x k ∈ Set.Icc a b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + 2),
      0 < σ * (-1) ^ (k : ℕ) * (w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k)))) :
    (Finset.univ.image fun k : Fin (n + 2) ↦
        |w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k))|).min'
        (Finset.univ_nonempty.image _) ≤
      weightedBestUniformError a b n w f := by
  set S := Finset.univ.image fun k : Fin (n + 2) ↦
    |w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k))|
  set μ := S.min' (Finset.univ_nonempty.image _)
  obtain ⟨q, hq, hq_err⟩ := exists_weightedBestUniformApproximant a b n w f
  by_contra! hlt
  rw [← hq_err] at hlt
  set d : ℝ[X] := q - p
  have hd_deg : d ∈ Polynomial.degreeLE ℝ n := sub_mem hq hp
  have hd_sign : ∀ k : Fin (n + 2), 0 < σ * (-1) ^ (k : ℕ) * d.eval (x k) := by
    intro k
    have hμ_le : μ ≤ |w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k))| :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hfp := sign_negOnePow_mul_eq_abs hσ k (halt k)
    have hfq := signed_weighted_res_le_norm hσ k w f q (x k) (hx k)
    have hw_pos : 0 < w ⟨x k, hx k⟩ := hw ⟨x k, hx k⟩
    have hdecomp : w ⟨x k, hx k⟩ * (σ * (-1) ^ (k : ℕ) * d.eval (x k)) =
        σ * (-1) ^ (k : ℕ) * (w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k))) -
          σ * (-1) ^ (k : ℕ) * (w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - q.eval (x k))) := by
      simp only [d, Polynomial.eval_sub]; ring
    have hprod_pos : 0 < w ⟨x k, hx k⟩ * (σ * (-1) ^ (k : ℕ) * d.eval (x k)) := by linarith
    exact pos_of_mul_pos_right hprod_pos hw_pos.le
  have hroots : ∀ j : Fin (n + 1), ∃ z ∈ Set.Ioo (x j.castSucc) (x j.succ), d.eval z = 0 := by
    intro j
    have h0 := hd_sign j.castSucc
    have h1 := hd_sign j.succ
    rw [Fin.val_castSucc] at h0
    rw [Fin.val_succ, pow_succ] at h1
    have hmul : d.eval (x j.castSucc) * d.eval (x j.succ) < 0 := by
      have hprod := mul_pos h0 h1
      have hrew : (σ * (-1) ^ (j : ℕ) * d.eval (x j.castSucc)) *
          (σ * ((-1) ^ (j : ℕ) * -1) * d.eval (x j.succ)) =
          -((σ * (-1) ^ (j : ℕ)) ^ 2 * (d.eval (x j.castSucc) * d.eval (x j.succ))) := by ring
      rw [hrew, sign_mul_negOnePow_sq hσ j, one_mul] at hprod
      linarith
    have hle : x j.castSucc ≤ x j.succ := (hx_mono j.castSucc_lt_succ).le
    have hcont : ContinuousOn (fun t ↦ d.eval t) (Set.Icc (x j.castSucc) (x j.succ)) :=
      d.continuous.continuousOn
    have hne0 : d.eval (x j.castSucc) ≠ 0 := fun hz ↦
      lt_irrefl (0 : ℝ) (by rw [hz, zero_mul] at hmul; exact hmul)
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact intermediate_value_Ioo hle hcont ⟨hneg, pos_of_mul_neg_right hmul hneg.le⟩
    · exact intermediate_value_Ioo' hle hcont ⟨neg_of_mul_neg_right hmul hpos.le, hpos⟩
  choose z hz_mem hz_eval using hroots
  have hz_mono : StrictMono z := fun i j hij ↦
    ((hz_mem i).2.trans_le (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
      (hz_mem j).1
  have hd_deg_lt := degree_lt_card_fin_of_mem_degreeLE (Nat.lt_succ_self n) hd_deg
  have hd_zero : d = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hz_mono.injective.injOn
      hd_deg_lt (fun j _ ↦ hz_eval j)
  have h0 := hd_sign 0
  simp [hd_zero] at h0

/-- Threshold version of the weighted de la Vallée Poussin lower bound: for a strictly positive
continuous weight `w`, if `w * (f - p)` alternates with signed weighted residual at least `μ` along
`n + 2` strictly increasing nodes in `Set.Icc a b`, then
`μ ≤ Polynomial.weightedBestUniformError a b n w f`. -/
theorem le_weightedBestUniformError_of_forall_le_alternating {a b : ℝ} {w : C(Set.Icc a b, ℝ)}
    (hw : ∀ t, 0 < w t) (f : C(Set.Icc a b, ℝ)) {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ k, x k ∈ Set.Icc a b) {σ μ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + 2),
      μ ≤ σ * (-1) ^ (k : ℕ) * (w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k)))) :
    μ ≤ weightedBestUniformError a b n w f := by
  by_cases hμ : μ ≤ 0
  · exact hμ.trans (weightedBestUniformError_nonneg a b n w f)
  · push Not at hμ
    have halt_pos := fun k ↦ hμ.trans_le (halt k)
    refine le_trans ?_ (le_weightedBestUniformError_of_alternating hw f hp hx_mono hx hσ halt_pos)
    rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [← sign_negOnePow_mul_eq_abs hσ k (halt_pos k)]
    exact halt k

/-! ### Weighted Equioscillation Predicate -/

/-- A polynomial `p` of degree at most `n` equioscillates for `f : C(Set.Icc a b, ℝ)` with respect
to weight `w : C(Set.Icc a b, ℝ)` on `Set.Icc a b` if there exist `n + 2` strictly increasing
points in `Set.Icc a b` and a sign `σ ∈ {1, -1}` at which the weighted residual `w * (f - p)`
alternates between `±‖w * (f - p|_{[a,b]})‖`. -/
def IsWeightedUniformEquioscillatingOn (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ))
    (p : ℝ[X]) : Prop :=
  p ∈ Polynomial.degreeLE ℝ n ∧
    ∃ (x : Fin (n + 2) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
      StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin (n + 2),
          w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k)) =
            σ * (-1) ^ (k : ℕ) * ‖w * (f - p.toContinuousMapOn (Set.Icc a b))‖

/-- Definitional unfolding of `Polynomial.IsWeightedUniformEquioscillatingOn`. -/
theorem isWeightedUniformEquioscillatingOn_def (a b : ℝ) (n : ℕ) (w f : C(Set.Icc a b, ℝ))
    (p : ℝ[X]) :
    IsWeightedUniformEquioscillatingOn a b n w f p ↔
      p ∈ Polynomial.degreeLE ℝ n ∧
        ∃ (x : Fin (n + 2) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
          StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
            ∀ k : Fin (n + 2),
              w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k)) =
                σ * (-1) ^ (k : ℕ) * ‖w * (f - p.toContinuousMapOn (Set.Icc a b))‖ := by
  rfl

/-- Characterization of `Polynomial.IsWeightedUniformEquioscillatingOn` in terms of degree bound
and `n + 2` strictly increasing alternating extreme nodes. -/
@[simp, grind =]
theorem isWeightedUniformEquioscillatingOn_iff {a b : ℝ} {n : ℕ} {w f : C(Set.Icc a b, ℝ)}
    {p : ℝ[X]} :
    IsWeightedUniformEquioscillatingOn a b n w f p ↔
      p ∈ Polynomial.degreeLE ℝ n ∧
        ∃ (x : Fin (n + 2) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
          StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
            ∀ k : Fin (n + 2),
              w ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - p.eval (x k)) =
                σ * (-1) ^ (k : ℕ) * ‖w * (f - p.toContinuousMapOn (Set.Icc a b))‖ := by
  rfl

end Polynomial

end
