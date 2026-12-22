module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange

/-!
# de la Vallée Poussin Lower Bounds and Alternating Equioscillation

This module establishes the de la Vallée Poussin lower bounds on
`Polynomial.bestUniformError` from alternating residuals along `n + 2` strictly increasing nodes
in a compact real interval `Set.Icc a b`, defines `Polynomial.IsEquioscillatingOn`, and provides
non-degenerate positive and negative equioscillation witnesses on `Set.Icc (-1 : ℝ) 1`.

## Main declarations

* `Polynomial.le_bestUniformError_of_alternating` and
  `Polynomial.le_bestUniformError_of_forall_le_alternating`: de la Vallée Poussin lower bounds on
  `Polynomial.bestUniformError` from alternating residuals along `n + 2` strictly increasing nodes.
* `Polynomial.IsEquioscillatingOn`: alternating equioscillation of `f - p` at `n + 2` strictly
  increasing nodes in `Set.Icc a b` with amplitude `‖f - p|_{[a,b]}‖`.
* `Polynomial.isEquioscillatingOn_iff`: `@[simp, grind =]` characterization of
  `Polynomial.IsEquioscillatingOn`.
* `Polynomial.isEquioscillatingOn_zero_X_Icc` and `Polynomial.not_isEquioscillatingOn_one_X_Icc`:
  non-degenerate positive and negative witnesses for `Polynomial.IsEquioscillatingOn` on
  `Set.Icc (-1 : ℝ) 1`.

## References

* Lloyd N. Trefethen, *Spectacularly large expansion coefficients in M\"untz's theorem*,
  arXiv:2208.04176 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### de la Vallée Poussin Lower Bound -/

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

private lemma signed_res_le_norm {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (f : C(Set.Icc a b, ℝ)) (q : ℝ[X]) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    σ * (-1) ^ k * (f ⟨x, hx⟩ - q.eval x) ≤ ‖f - q.toContinuousMapOn (Set.Icc a b)‖ :=
  (le_abs_self _).trans (by
    rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (f - q.toContinuousMapOn (Set.Icc a b)) ⟨x, hx⟩)

private lemma degree_lt_card_fin_of_mem_degreeLE {n m : ℕ} (hnm : n < m) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    p.degree < (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.mem_degreeLE.mp hp).trans_lt (by norm_cast)

/-- **de la Vallée Poussin lower bound**: if `f - p` alternates strictly in sign along `n + 2`
strictly increasing nodes in `Set.Icc a b` for `p ∈ Polynomial.degreeLE ℝ n`, then the minimum
residual magnitude at those nodes bounds `Polynomial.bestUniformError a b n f` from below. -/
theorem le_bestUniformError_of_alternating {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {n : ℕ}
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ k, x k ∈ Set.Icc a b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + 2), 0 < σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p.eval (x k))) :
    (Finset.univ.image fun k : Fin (n + 2) ↦ |f ⟨x k, hx k⟩ - p.eval (x k)|).min'
        (Finset.univ_nonempty.image _) ≤
      bestUniformError a b n f := by
  set S := Finset.univ.image fun k : Fin (n + 2) ↦ |f ⟨x k, hx k⟩ - p.eval (x k)|
  set μ := S.min' (Finset.univ_nonempty.image _)
  obtain ⟨q, hq, hq_err⟩ := exists_bestUniformApproximant a b n f
  by_contra! hlt
  rw [← hq_err] at hlt
  set d : ℝ[X] := q - p
  have hd_deg : d ∈ Polynomial.degreeLE ℝ n := sub_mem hq hp
  have hd_sign : ∀ k : Fin (n + 2), 0 < σ * (-1) ^ (k : ℕ) * d.eval (x k) := by
    intro k
    have hμ_le : μ ≤ |f ⟨x k, hx k⟩ - p.eval (x k)| :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hfp := sign_negOnePow_mul_eq_abs hσ k (halt k)
    have hfq := signed_res_le_norm hσ k f q (x k) (hx k)
    have hdecomp : σ * (-1) ^ (k : ℕ) * d.eval (x k) =
        σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p.eval (x k)) -
          σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - q.eval (x k)) := by
      simp only [d, Polynomial.eval_sub]; ring
    linarith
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

/-- Threshold version of de la Vallée Poussin's lower bound: if `f - p` alternates with signed
residual at least `μ` along `n + 2` strictly increasing nodes in `Set.Icc a b`, then
`μ ≤ Polynomial.bestUniformError a b n f`. -/
theorem le_bestUniformError_of_forall_le_alternating {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {n : ℕ}
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ k, x k ∈ Set.Icc a b) {σ μ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + 2), μ ≤ σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p.eval (x k))) :
    μ ≤ bestUniformError a b n f := by
  by_cases hμ : μ ≤ 0
  · exact hμ.trans (bestUniformError_nonneg a b n f)
  · push Not at hμ
    have halt_pos := fun k ↦ hμ.trans_le (halt k)
    refine le_trans ?_ (le_bestUniformError_of_alternating f hp hx_mono hx hσ halt_pos)
    rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [← sign_negOnePow_mul_eq_abs hσ k (halt_pos k)]
    exact halt k

/-! ### Alternating Equioscillation -/

/-- A polynomial `p` of degree at most `n` equioscillates for `f : C(Set.Icc a b, ℝ)` on
`Set.Icc a b` if there exist `n + 2` strictly increasing points in `Set.Icc a b` and a sign
`σ ∈ {1, -1}` at which the residual `f - p` alternates between `±‖f - p|_{[a,b]}‖`. -/
def IsEquioscillatingOn (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) (p : ℝ[X]) : Prop :=
  p ∈ Polynomial.degreeLE ℝ n ∧
    ∃ (x : Fin (n + 2) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
      StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin (n + 2),
          f ⟨x k, hx k⟩ - p.eval (x k) =
            σ * (-1) ^ (k : ℕ) * ‖f - p.toContinuousMapOn (Set.Icc a b)‖

/-- Characterization of `Polynomial.IsEquioscillatingOn` in terms of degree bound and `n + 2`
strictly increasing alternating extreme nodes. -/
@[simp, grind =]
theorem isEquioscillatingOn_iff {a b : ℝ} {n : ℕ} {f : C(Set.Icc a b, ℝ)} {p : ℝ[X]} :
    IsEquioscillatingOn a b n f p ↔
      p ∈ Polynomial.degreeLE ℝ n ∧
        ∃ (x : Fin (n + 2) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
          StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
            ∀ k : Fin (n + 2),
              f ⟨x k, hx k⟩ - p.eval (x k) =
                σ * (-1) ^ (k : ℕ) * ‖f - p.toContinuousMapOn (Set.Icc a b)‖ := by rfl

/-- Non-degenerate positive witness for `Polynomial.IsEquioscillatingOn` on `Set.Icc (-1 : ℝ) 1`:
the constant zero polynomial equioscillates at degree `0` for `x ↦ x` at `-1 < 1`. -/
theorem isEquioscillatingOn_zero_X_Icc :
    IsEquioscillatingOn (-1) 1 0 (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) 0 := by
  have hnorm :
      ‖Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          (0 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = 1 := by
    have hzero : (0 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) = 0 :=
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1)).map_zero
    rw [hzero, sub_zero]
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
    · have heval : (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t = t.val := by simp
      rw [heval, Real.norm_eq_abs, abs_le]; exact t.property
    · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
        (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩
  refine ⟨zero_mem _, ![(-1 : ℝ), 1], fun k ↦ by fin_cases k <;> simp, -1,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢, Or.inr rfl, fun k ↦ ?_⟩
  rw [hnorm]; fin_cases k <;> norm_num

/-- Non-degenerate negative witness for `Polynomial.IsEquioscillatingOn` on `Set.Icc (-1 : ℝ) 1`:
the constant polynomial `1` does not equioscillate at degree `0` for `x ↦ x`. -/
theorem not_isEquioscillatingOn_one_X_Icc :
    ¬ IsEquioscillatingOn (-1) 1 0 (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) 1 := by
  rintro ⟨_, x, hx, σ, _, hσ, halt⟩
  set E := ‖Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
      (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
  have hE_pos : 0 < E := by
    have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hle := ContinuousMap.norm_coe_le_norm
      (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨-1, hm1⟩
    have hval : ‖(Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨-1, hm1⟩‖ = 2 := by
      simp [Real.norm_eq_abs]; norm_num
    linarith
  have h0 : x 0 - 1 = σ * E := by simpa using halt 0
  have h1 : x 1 - 1 = -σ * E := by simpa using halt 1
  rcases hσ with rfl | rfl <;> linarith [(hx 0).2, (hx 1).2]

end Polynomial
end
