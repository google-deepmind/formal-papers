module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.KyFan
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Finite-Rank Schatten Analytic Families and Three-Lines Pairing Bounds

This module develops finite-rank singular-value decompositions, exact Schatten gauges for
orthonormal finite rank-one sums, holomorphic singular-value interpolation families on `ℂ`,
the `ℂ`-submodule of finite-rank integrable simple functions, weighted Ky Fan duality upper
bounds, and the Hadamard three-lines pairing bound underlying Bochner–Schatten Riesz–Thorin
complex interpolation.

## Main declarations

- `TauCeti.hasFiniteRange_rankOne`: every rank-one continuous linear operator has finite range.
- `TauCeti.exists_fin_svd_of_hasFiniteRange`: every finite-rank operator `A : H →L[ℂ] H` on a
  complex Hilbert space admits a finite singular-value decomposition with positive singular values.
- `TauCeti.gauge_schatten_sum_rankOne_orthonormal`: exact Schatten `a`-gauge formula
  `(∑ k, ‖c k‖ₑ ^ a) ^ (1 / a)` for an orthonormal finite rank-one sum.
- `TauCeti.norm_sum_rankOne_orthonormal_le`: operator-norm bound by the supremum of coefficients
  for an orthonormal finite rank-one sum.
- `TauCeti.svdAnalyticFamily`, `TauCeti.svdAnalyticFamily_def`,
  `TauCeti.svdAnalyticFamily_at_theta`, `TauCeti.differentiable_svdAnalyticFamily`,
  `TauCeti.gauge_schatten_svdAnalyticFamily_re_zero`,
  `TauCeti.gauge_schatten_svdAnalyticFamily_re_one`: holomorphic finite-rank singular-value
  interpolation family on `ℂ`.
- `TauCeti.finiteRankSimpleFuncs`, `TauCeti.mem_finiteRankSimpleFuncs_iff`,
  `TauCeti.indicator_const_mem_finiteRankSimpleFuncs`,
  `TauCeti.exists_nontrivial_finiteRankSimpleFunc_and_not`: the `ℂ`-submodule of finite-rank
  integrable simple functions `(M →ₛ (H →L[ℂ] H))` with domain-authentic witnesses.
- `TauCeti.enorm_sum_mul_inner_le_schatten_mul_lp`: weighted Ky Fan–Hölder pairing bound by the
  Schatten `b`-gauge times the dual `ℓ^{b'}` norm of coefficients.
- `TauCeti.setLIntegral_le_rpow_mul_measure`: measurability-free `L¹`–`L^q` Hölder bound on a
  finite-measure set via Young's inequality.
- `TauCeti.schatten_bochner_pairing_bound`: Hadamard three-lines pairing bound for finite-rank
  integrable simple functions paired against disjoint finite-measure dual tests.

## References

* Longfa Sun, Zhendong Xu, Hao Zhang, *Hypercontractivity for a family of quantum
  Ornstein-Uhlenbeck semigroups*, arXiv:2602.16329 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace TauCeti

/-! ### 1. Finite-Rank SVD, Orthonormal Rank-One Schatten Norms, and Analytic Families -/

section FiniteRankSVD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Every continuous rank-one operator `rankOne ℂ u b` has finite-dimensional range. -/
theorem hasFiniteRange_rankOne (u b : H) :
    ((rankOne ℂ u b : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
  have hle : LinearMap.range ((rankOne ℂ u b : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have : Module.Finite ℂ (Submodule.span ℂ ({u} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton u)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma decreasingRearrangement_comp_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) (r : κ → ℝ) (n : ℕ) :
    decreasingRearrangement (r ∘ e) n = decreasingRearrangement r n := by
  classical
  have h1 : BddAbove (Set.range (r ∘ e)) := (Set.finite_range _).bddAbove
  have h2 : BddAbove (Set.range r) := (Set.finite_range _).bddAbove
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (decreasingRearrangement_nonneg n)
    · obtain ⟨s, hs, hsa⟩ := (lt_decreasingRearrangement_iff h1 ha0 n).1 ha
      exact le_decreasingRearrangement h2 (s := s.map e.toEmbedding) (by simp [hs]) fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk; exact (hsa i hi).le
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (decreasingRearrangement_nonneg n)
    · obtain ⟨s, hs, hsa⟩ := (lt_decreasingRearrangement_iff h2 ha0 n).1 ha
      exact le_decreasingRearrangement h1 (s := s.map e.symm.toEmbedding) (by simp [hs])
        fun i hi ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi; simpa using (hsa k hk).le

private lemma sum_ofReal_decreasingRearrangement_rpow_fin {r : ℕ} {s : Fin r → ℝ}
    (hs : ∀ k, 0 ≤ s k) {a : ℝ} (ha : 0 < a) :
    ∑' n : ℕ, ENNReal.ofReal (decreasingRearrangement s n) ^ a =
      ∑ k : Fin r, ENNReal.ofReal (s k) ^ a := by
  classical
  let e : Fin r ≃ Fin r := Tuple.sortDesc s
  have he_anti : Antitone (fun m : Fin r ↦ s (e m)) := Tuple.antitone_sortDesc s
  let g : ℕ → ℝ := fun n ↦ if hn : n < r then s (e ⟨n, hn⟩) else 0
  have hbdd : BddAbove (Set.range s) := (Set.finite_range s).bddAbove
  have hrearr (n : ℕ) : decreasingRearrangement s n = g n := by
    by_cases hn : n < r
    · simp only [g, dite_eq_left hn]
      refine le_antisymm ?_ ?_
      · refine decreasingRearrangement_le_of_card_le (hs (e ⟨n, hn⟩))
          (s := (Finset.univ.filter fun m : Fin r ↦ m.val < n).map e.toEmbedding)
          (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hn.le]) fun j hj ↦ ?_
        obtain ⟨m, rfl⟩ := e.surjective j
        exact he_anti (not_lt.1 fun hlt ↦
          hj (Finset.mem_map.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
      · refine le_decreasingRearrangement hbdd
          (s := (Finset.univ.filter fun m : Fin r ↦ m.val < n + 1).map e.toEmbedding)
          (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hn]) fun j hj ↦ ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
        exact he_anti (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hm).2)
    · simp only [g, dite_eq_right hn]
      exact le_antisymm (decreasingRearrangement_le_of_card_le le_rfl (s := Finset.univ)
        (by simpa using Nat.le_of_not_lt hn) fun j hj ↦ (hj (Finset.mem_univ j)).elim)
        (decreasingRearrangement_nonneg n)
  simp_rw [hrearr]
  rw [tsum_eq_sum (s := Finset.range r) (fun n hn ↦ by
      have hnr : ¬ n < r := by simpa using hn
      simp [g, hnr, ENNReal.zero_rpow_of_pos ha]),
    ← Fin.sum_univ_eq_sum_range (fun n ↦ ENNReal.ofReal (g n) ^ a),
    ← e.sum_comp (fun k : Fin r ↦ ENNReal.ofReal (s k) ^ a)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]

private lemma singularValue_sum_rankOne_orthonormal {r : ℕ} {b u : Fin r → H}
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u) (c : Fin r → ℂ) (n : ℕ) :
    ((∑ k : Fin r, c k • rankOne ℂ (u k) (b k)).singularValue n : ℝ) =
      decreasingRearrangement (fun k ↦ ‖c k‖) n := by
  classical
  have hrange : Orthonormal ℂ ((↑) : Set.range b → H) :=
    ⟨by rintro ⟨_, k, rfl⟩; exact hb.1 k,
      by rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
         exact hb.2 fun hij ↦ hne (Subtype.ext (congrArg b hij))⟩
  obtain ⟨B, B_basis, hB_sub, hB_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : Fin r → B := fun k ↦ ⟨b k, hB_sub ⟨k, rfl⟩⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ hb.linearIndependent.injective (congrArg Subtype.val h)
  have hB_emb (k : Fin r) : B_basis (emb k) = b k := by rw [hB_coe]
  let A : H →L[ℂ] H := ∑ k : Fin r, c k • rankOne ℂ (u k) (b k)
  have hA_emb (k : Fin r) : A (B_basis (emb k)) = c k • u k := by
    rw [hB_emb, sum_apply, Finset.sum_eq_single k]
    · simp [rankOne_apply, inner_self_eq_norm_sq_to_K, hb.1 k]
    · intro j _ hjk; simp [rankOne_apply, hb.2 hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hA_notMem (β : B) (hβ : β ∉ Set.range emb) : A (B_basis β) = 0 := by
    rw [sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner : ⟪b k, B_basis β⟫_ℂ = 0 := by
      rw [← hB_emb k]; exact B_basis.orthonormal.2 fun h ↦ hβ ⟨k, h⟩
    simp [rankOne_apply, hinner]
  have hpair : Pairwise fun β₁ β₂ : B ↦ ⟪A (B_basis β₁), A (B_basis β₂)⟫_ℂ = 0 := by
    intro β₁ β₂ hne
    by_cases h1 : β₁ ∈ Set.range emb
    · by_cases h2 : β₂ ∈ Set.range emb
      · obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, rfl⟩ := h2
        rw [hA_emb, hA_emb, inner_smul_left, inner_smul_right,
          hu.2 fun h ↦ hne (congrArg emb h), mul_zero, mul_zero]
      · rw [hA_notMem β₂ h2, inner_zero_right]
    · rw [hA_notMem β₁ h1, inner_zero_left]
  rw [B_basis.singularValue_eq_decreasingRearrangement hpair n]
  rw [← decreasingRearrangement_comp_subtypeVal (fun β hβ ↦ by
    by_contra hnot; rw [hA_notMem β hnot, norm_zero] at hβ; exact lt_irrefl 0 hβ) n]
  let e_range : Fin r ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have hnorm_eq : (fun j : Set.range emb ↦ ‖A (B_basis j.val)‖) =
      (fun k : Fin r ↦ ‖c k‖) ∘ e_range.symm := by
    ext ⟨β, k, rfl⟩
    have hsymm : e_range.symm ⟨emb k, ⟨k, rfl⟩⟩ = k := e_range.symm_apply_apply k
    simp [Function.comp_apply, hA_emb, norm_smul, hu.1 k, hsymm]
  rw [hnorm_eq, decreasingRearrangement_comp_equiv]

/-- **Exact Schatten gauge of an orthonormal finite rank-one sum.** For orthonormal families
`b, u : Fin r → H` and complex scalars `c : Fin r → ℂ`, the Schatten `a`-gauge of
`∑ k, c k • rankOne ℂ (u k) (b k)` equals `(∑ k, ‖c k‖ₑ ^ a) ^ (1 / a)`. -/
theorem gauge_schatten_sum_rankOne_orthonormal {r : ℕ} {b u : Fin r → H}
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u) (c : Fin r → ℂ) {a : ℝ} (ha : 1 ≤ a) :
    (OperatorIdealFamily.schatten ℂ a ha).gauge
        (∑ k : Fin r, c k • rankOne ℂ (u k) (b k)) =
      (∑ k : Fin r, ‖c k‖ₑ ^ a) ^ (1 / a) := by
  rw [OperatorIdealFamily.gauge_schatten]; congr 1
  simp_rw [← ENNReal.ofReal_coe_nnreal, singularValue_sum_rankOne_orthonormal hb hu c]
  rw [sum_ofReal_decreasingRearrangement_rpow_fin (fun _ ↦ norm_nonneg _) (zero_lt_one.trans_le ha)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ofReal_norm]

/-- **Operator-norm bound for an orthonormal finite rank-one sum.** If `b, u : Fin r → H` are
orthonormal and `‖c k‖ ≤ M` for all `k`, then `‖∑ k, c k • rankOne ℂ (u k) (b k)‖ ≤ M`. -/
theorem norm_sum_rankOne_orthonormal_le {r : ℕ} {b u : Fin r → H}
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u) {c : Fin r → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k, ‖c k‖ ≤ M) :
    ‖∑ k : Fin r, c k • rankOne ℂ (u k) (b k)‖ ≤ M := by
  have h0 := singularValue_sum_rankOne_orthonormal hb hu c 0
  rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm] at h0; rw [h0]
  exact decreasingRearrangement_le_of_card_le hM (s := ∅) (by simp) fun k _ ↦ hc k

/-- **Finite singular-value decomposition of a finite-rank operator.** Every continuous linear
operator `A : H →L[ℂ] H` with finite-dimensional range admits a finite decomposition
`A = ∑ k : Fin r, (s k : ℂ) • rankOne ℂ (u k) (b k)` with strictly positive singular values `s k`
and orthonormal families `b, u : Fin r → H`. -/
theorem exists_fin_svd_of_hasFiniteRange {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).HasFiniteRange) :
    ∃ (r : ℕ) (b u : Fin r → H) (s : Fin r → ℝ),
      Orthonormal ℂ b ∧ Orthonormal ℂ u ∧ (∀ k, 0 < s k) ∧
      A = ∑ k : Fin r, (s k : ℂ) • rankOne ℂ (u k) (b k) := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, _, hsum, _⟩ :=
    hA.isCompactOperator.exists_orthonormal_hasSum_rankOne
  have hfin : Finite ι := by
    have : FiniteDimensional ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) := .of_fg hA
    have hmem (i : ι) : f i ∈ LinearMap.range (A : H →ₗ[ℂ] H) := by
      have hAe : A (e i) = (σ i : ℂ) • f i :=
        (hsum.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique <| by
          convert hasSum_ite_eq i ((σ i : ℂ) • f i) with j
          by_cases hji : j = i
          · subst hji; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
          · simp [rankOne_apply, he.2 hji, hji]
      refine ⟨((σ i)⁻¹ : ℂ) • e i, ?_⟩; change A (((σ i)⁻¹ : ℂ) • e i) = f i
      rw [map_smul, hAe, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hσ_pos i).ne'),
        one_smul]
    have hli : LinearIndependent ℂ
        (fun i : ι ↦ (⟨f i, hmem i⟩ : LinearMap.range (A : H →ₗ[ℂ] H))) :=
      LinearIndependent.of_comp (LinearMap.range (A : H →ₗ[ℂ] H)).subtype hf.linearIndependent
    exact hli.finite
  cases nonempty_fintype ι
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, e ∘ eqv, f ∘ eqv, σ ∘ eqv, he.comp eqv eqv.injective,
    hf.comp eqv eqv.injective, fun k ↦ hσ_pos (eqv k), ?_⟩
  rw [← hsum.tsum_eq, tsum_fintype, ← eqv.sum_comp]; rfl

omit [CompleteSpace H] in
/-- **Holomorphic singular-value interpolation family** attached to orthonormal vectors `b, u` and
positive singular values `s` with exponents `a₀, a₁, a`. -/
def svdAnalyticFamily {r : ℕ} (b u : Fin r → H) (s : Fin r → ℝ) (a₀ a₁ a : ℝ) (z : ℂ) :
    H →L[ℂ] H :=
  ∑ k : Fin r,
    Complex.exp ((Real.log (s k) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ))) •
      rankOne ℂ (u k) (b k)

omit [CompleteSpace H] in
/-- Definitional unfolding lemma for `TauCeti.svdAnalyticFamily`. -/
theorem svdAnalyticFamily_def {r : ℕ} (b u : Fin r → H) (s : Fin r → ℝ) (a₀ a₁ a : ℝ) (z : ℂ) :
    svdAnalyticFamily b u s a₀ a₁ a z =
      ∑ k : Fin r,
        Complex.exp ((Real.log (s k) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ))) •
          rankOne ℂ (u k) (b k) := by
  rw [svdAnalyticFamily]

omit [CompleteSpace H] in
/-- The singular-value analytic family is entire on `ℂ`. -/
theorem differentiable_svdAnalyticFamily {r : ℕ} (b u : Fin r → H) (s : Fin r → ℝ) (a₀ a₁ a : ℝ) :
    Differentiable ℂ (svdAnalyticFamily b u s a₀ a₁ a) := by
  rw [show svdAnalyticFamily b u s a₀ a₁ a = fun z ↦ ∑ k : Fin r,
    Complex.exp ((Real.log (s k) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ))) •
      rankOne ℂ (u k) (b k) from funext fun _ ↦ svdAnalyticFamily_def _ _ _ _ _ _ _]
  refine Differentiable.fun_sum fun k _ ↦ Differentiable.smul (c := fun z : ℂ ↦
    Complex.exp ((Real.log (s k) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ)))) ?_
    (differentiable_const _)
  fun_prop

omit [CompleteSpace H] in
/-- At `z = θ` where `1 / a = (1 - θ) / a₀ + θ / a₁`, `svdAnalyticFamily` recovers the original
finite-rank operator `∑ k, (s k : ℂ) • rankOne ℂ (u k) (b k)`. -/
theorem svdAnalyticFamily_at_theta {r : ℕ} (b u : Fin r → H) {s : Fin r → ℝ}
    (hs : ∀ k, 0 < s k) {a₀ a₁ a θ : ℝ} (ha : 0 < a) (hθ : 1 / a = (1 - θ) / a₀ + θ / a₁) :
    svdAnalyticFamily b u s a₀ a₁ a θ = ∑ k : Fin r, (s k : ℂ) • rankOne ℂ (u k) (b k) := by
  rw [svdAnalyticFamily_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have h1 : (a : ℂ) * ((1 - (θ : ℂ)) / (a₀ : ℂ) + (θ : ℂ) / (a₁ : ℂ)) = 1 := by
    exact_mod_cast (show a * ((1 - θ) / a₀ + θ / a₁) = 1 by rw [← hθ, mul_one_div_cancel ha.ne'])
  rw [mul_assoc, h1, mul_one, ← Complex.ofReal_exp, Real.exp_log (hs k)]

private lemma re_log_mul_affine_div {x a a₀ a₁ : ℝ} {z : ℂ} :
    ((Real.log x : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ))).re =
      Real.log x * (a * ((1 - z.re) / a₀ + z.re / a₁)) := by
  rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.sub_re,
    Complex.one_re]; ring

private lemma gauge_schatten_svdAnalyticFamily_edge {r : ℕ} {b u : Fin r → H}
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u) {s : Fin r → ℝ} (hs : ∀ k, 0 < s k)
    {a₀ a₁ a a_e : ℝ} (ha_e : 1 ≤ a_e) (ha : 1 ≤ a) {z : ℂ}
    (hre : ∀ k, ((Real.log (s k) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ))).re =
      Real.log (s k) * (a / a_e)) :
    (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge (svdAnalyticFamily b u s a₀ a₁ a z) =
      ((OperatorIdealFamily.schatten ℂ a ha).gauge
        (∑ k : Fin r, (s k : ℂ) • rankOne ℂ (u k) (b k))) ^ (a / a_e) := by
  have ha_e_pos : 0 < a_e := zero_lt_one.trans_le ha_e
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  rw [svdAnalyticFamily_def, gauge_schatten_sum_rankOne_orthonormal hb hu _ ha_e,
    gauge_schatten_sum_rankOne_orthonormal hb hu _ ha, ← ENNReal.rpow_mul,
    one_div_mul_eq_div, div_div_cancel_left₀ ha_pos.ne', one_div]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ofReal_norm, Complex.norm_exp, hre k, ← Real.rpow_def_of_pos (hs k),
    ← ENNReal.ofReal_rpow_of_nonneg (hs k).le (div_nonneg ha_pos.le ha_e_pos.le),
    ← ENNReal.rpow_mul, div_mul_cancel₀ _ ha_e_pos.ne', ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg (hs k).le]

/-- On the left boundary `z.re = 0`, the Schatten `a₀`-gauge of `svdAnalyticFamily` equals the
`(a / a₀)`-th power of the Schatten `a`-gauge of the original operator. -/
theorem gauge_schatten_svdAnalyticFamily_re_zero {r : ℕ} {b u : Fin r → H}
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u) {s : Fin r → ℝ} (hs : ∀ k, 0 < s k)
    {a₀ a₁ a : ℝ} (ha₀ : 1 ≤ a₀) (ha : 1 ≤ a) {z : ℂ} (hz : z.re = 0) :
    (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge (svdAnalyticFamily b u s a₀ a₁ a z) =
      ((OperatorIdealFamily.schatten ℂ a ha).gauge
        (∑ k : Fin r, (s k : ℂ) • rankOne ℂ (u k) (b k))) ^ (a / a₀) :=
  gauge_schatten_svdAnalyticFamily_edge hb hu hs ha₀ ha fun _ ↦ by
    rw [re_log_mul_affine_div, hz]; ring

/-- On the right boundary `z.re = 1`, the Schatten `a₁`-gauge of `svdAnalyticFamily` equals the
`(a / a₁)`-th power of the Schatten `a`-gauge of the original operator. -/
theorem gauge_schatten_svdAnalyticFamily_re_one {r : ℕ} {b u : Fin r → H}
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u) {s : Fin r → ℝ} (hs : ∀ k, 0 < s k)
    {a₀ a₁ a : ℝ} (ha₁ : 1 ≤ a₁) (ha : 1 ≤ a) {z : ℂ} (hz : z.re = 1) :
    (OperatorIdealFamily.schatten ℂ a₁ ha₁).gauge (svdAnalyticFamily b u s a₀ a₁ a z) =
      ((OperatorIdealFamily.schatten ℂ a ha).gauge
        (∑ k : Fin r, (s k : ℂ) • rankOne ℂ (u k) (b k))) ^ (a / a₁) :=
  gauge_schatten_svdAnalyticFamily_edge hb hu hs ha₁ ha fun _ ↦ by
    rw [re_log_mul_affine_div, hz]; ring

end FiniteRankSVD

/-! ### 2. Finite-Rank Integrable Simple Functions -/

section FiniteRankSimpleFuncs

variable {M : Type*} [MeasurableSpace M]

/-- The `ℂ`-submodule of finite-rank integrable simple functions `M →ₛ (H →L[ℂ] H)`: simple
functions with finite-measure support (`SimpleFunc.FinMeasSupp`) whose every value has
finite-dimensional range (`LinearMap.HasFiniteRange`). -/
def finiteRankSimpleFuncs (μ : Measure M) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (SimpleFunc M (H →L[ℂ] H)) where
  carrier := {f | f.FinMeasSupp μ ∧ ∀ x, (f x : H →ₗ[ℂ] H).HasFiniteRange}
  zero_mem' := ⟨SimpleFunc.finMeasSupp_iff_support.2 (by simp), fun _ ↦ by simp⟩
  add_mem' {f g} hf hg :=
    ⟨hf.1.add hg.1, fun x ↦ by simpa [add_apply] using (hf.2 x).add (hg.2 x)⟩
  smul_mem' c f hf :=
    ⟨SimpleFunc.finMeasSupp_iff_support.2 (lt_of_le_of_lt
        (measure_mono fun x hx ↦ by
          simp only [Function.mem_support, FunLike.coe_smul, Pi.smul_apply, ne_eq] at hx ⊢
          exact fun h0 ↦ hx (by simp [h0]))
        (SimpleFunc.finMeasSupp_iff_support.1 hf.1)),
      fun x ↦ by simpa [smul_apply] using (hf.2 x).smul c⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definitional membership criterion for `TauCeti.finiteRankSimpleFuncs`. -/
@[simp, grind =]
theorem mem_finiteRankSimpleFuncs_iff (μ : Measure M) {f : SimpleFunc M (H →L[ℂ] H)} :
    f ∈ finiteRankSimpleFuncs μ H ↔
      f.FinMeasSupp μ ∧ ∀ x, (f x : H →ₗ[ℂ] H).HasFiniteRange := Iff.rfl

/-- An indicator of a finite-measure measurable set with a finite-rank operator value belongs to
`TauCeti.finiteRankSimpleFuncs`. -/
theorem indicator_const_mem_finiteRankSimpleFuncs {μ : Measure M} {E : Set M}
    (hE : MeasurableSet E) (hEfin : μ E < ∞) {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).HasFiniteRange) :
    (SimpleFunc.const M A).restrict E ∈ finiteRankSimpleFuncs μ H := by
  refine ⟨SimpleFunc.finMeasSupp_iff_support.2 (lt_of_le_of_lt (measure_mono fun x hx ↦ ?_) hEfin),
    fun x ↦ ?_⟩
  · simp only [Function.mem_support, SimpleFunc.coe_restrict _ hE, SimpleFunc.coe_const] at hx
    by_contra hxE; exact hx (Set.indicator_of_notMem hxE _)
  · rw [SimpleFunc.restrict_apply _ hE]
    by_cases hx : x ∈ E
    · simpa [Set.indicator_of_mem hx] using hA
    · simp [Set.indicator_of_notMem hx]

/-- Non-vacuity and non-tautology witnesses for `TauCeti.finiteRankSimpleFuncs` on a nontrivial
measure space `(Bool, Measure.count)` and `H = lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem exists_nontrivial_finiteRankSimpleFunc_and_not :
    (∃ f : SimpleFunc Bool (_root_.lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _root_.lp (fun _ : ℕ ↦ ℂ) 2),
        f ≠ 0 ∧ f ∈ finiteRankSimpleFuncs Measure.count (_root_.lp (fun _ : ℕ ↦ ℂ) 2)) ∧
    (∃ g : SimpleFunc Bool (_root_.lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _root_.lp (fun _ : ℕ ↦ ℂ) 2),
        g ∉ finiteRankSimpleFuncs Measure.count (_root_.lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let H := _root_.lp (fun _ : ℕ ↦ ℂ) 2
  let e₀ : H := _root_.lp.single 2 0 (1 : ℂ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by have := congrArg (fun x : H ↦ x 0) h; simp [H, e₀] at this
  let P : H →L[ℂ] H := rankOne ℂ e₀ e₀
  have hP_ne : P ≠ 0 := by simp [P, he₀]
  refine ⟨⟨SimpleFunc.const Bool P, fun h ↦ hP_ne (congrFun (congrArg DFunLike.coe h) true),
    SimpleFunc.finMeasSupp_iff_support.2 (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (by simp)), fun _ ↦ hasFiniteRange_rankOne e₀ e₀⟩,
    ⟨SimpleFunc.const Bool (ContinuousLinearMap.id ℂ H), fun h ↦ ?_⟩⟩
  have hfg : (LinearMap.range ((ContinuousLinearMap.id ℂ H) : H →ₗ[ℂ] H)).FG := by
    simpa using (h.2 true).fg_range
  have : FiniteDimensional ℂ H := by
    rw [show LinearMap.range ((ContinuousLinearMap.id ℂ H) : H →ₗ[ℂ] H) = ⊤ from
      LinearMap.range_id] at hfg
    exact ⟨hfg⟩
  have : Finite ℕ := (_root_.lp.linearIndependent_single_one (p := 2) (𝕜 := ℂ)).finite
  exact _root_.not_finite ℕ

end FiniteRankSimpleFuncs

/-! ### 3. Weighted Ky Fan Duality Bounds and Hadamard Three-Lines Pairing Bound -/

section SchattenPairingBound

private lemma holderConjugate_div {q : ℝ} (hq : 1 < q) : (q / (q - 1)).HolderConjugate q := by
  rw [Real.holderConjugate_iff]
  exact ⟨(one_lt_div (sub_pos.2 hq)).2 (by linarith),
    by field_simp [(zero_lt_one.trans hq).ne', (sub_pos.2 hq).ne']; ring⟩

/-- Measure-free `L¹`–`L^q` Hölder bound on a finite-measure set via Young's inequality. -/
theorem setLIntegral_le_rpow_mul_measure {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {F : Set M} (hFpos : 0 < μ F) (hFfin : μ F < ∞) {q : ℝ} (hq : 1 < q) (g : M → ℝ≥0∞) :
    ∫⁻ y in F, g y ∂μ ≤ (∫⁻ y in F, g y ^ q ∂μ) ^ (1 / q) * μ F ^ (1 / (q / (q - 1))) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  set q' : ℝ := q / (q - 1); have hq'_pos : 0 < q' := div_pos hq_pos (sub_pos.2 hq)
  have hconj : q'.HolderConjugate q := holderConjugate_div hq
  have hinv_sum : q'⁻¹ + q⁻¹ = 1 := by
    dsimp only [q']; field_simp [hq_pos.ne', (sub_pos.2 hq).ne']; ring
  set B := (∫⁻ y in F, g y ^ q ∂μ) ^ (1 / q); set K := μ F ^ (1 / q')
  have hK_pos : 0 < K := ENNReal.rpow_pos hFpos hFfin.ne
  have hK_lt : K < ∞ := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq'_pos.le) hFfin.ne
  rcases eq_or_ne B ∞ with hBtop | hBfin
  · rw [hBtop, ENNReal.top_mul hK_pos.ne']; exact le_top
  rcases eq_or_ne B 0 with hB0 | hBpos
  · have hBq : ∫⁻ y in F, g y ^ q ∂μ = 0 := by
      rw [ENNReal.rpow_eq_zero_iff] at hB0
      rcases hB0 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h (not_lt_of_ge (one_div_nonneg.2 hq_pos.le))
    rw [hB0, zero_mul, nonpos_iff_eq_zero]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le; rw [zero_add]
    let c₁ : ℝ≥0∞ := μ F / ENNReal.ofReal q'
    have hc₁_lt : c₁ < ∞ := ENNReal.div_lt_top hFfin.ne (ENNReal.ofReal_pos.2 hq'_pos).ne'
    let t : ℝ≥0∞ := (c₁ + 1) / (ε : ℝ≥0∞)
    have ht_pos : 0 < t := ENNReal.div_pos (by simp) ENNReal.coe_ne_top
    have ht_lt : t < ∞ := ENNReal.div_lt_top (ENNReal.add_ne_top.2 ⟨hc₁_lt.ne, ENNReal.one_ne_top⟩)
      (ENNReal.coe_pos.2 hε).ne'
    have hpw (y : M) : g y ≤
        t⁻¹ / ENNReal.ofReal q' + (t ^ (q - 1) / ENNReal.ofReal q) * g y ^ q := by
      have hy := ENNReal.young_inequality (1 : ℝ≥0∞) (t * g y) hconj
      rw [one_mul, ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le] at hy
      have hmul := mul_le_mul_right hy t⁻¹
      rw [← mul_assoc, ENNReal.inv_mul_cancel ht_pos.ne' ht_lt.ne, one_mul, mul_add] at hmul
      refine hmul.trans_eq ?_; congr 1
      · rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      · rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_right_comm (t⁻¹ * t ^ q)]
        congr 2; rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ ht_pos.ne' ht_lt.ne,
          show (-1 : ℝ) + q = q - 1 by ring]
    calc ∫⁻ y in F, g y ∂μ
        ≤ ∫⁻ y in F, (t⁻¹ / ENNReal.ofReal q' + (t ^ (q - 1) / ENNReal.ofReal q) * g y ^ q) ∂μ :=
          lintegral_mono hpw
      _ = ∫⁻ _ in F, (t⁻¹ / ENNReal.ofReal q') ∂μ +
            ∫⁻ y in F, (t ^ (q - 1) / ENNReal.ofReal q) * g y ^ q ∂μ :=
          lintegral_add_left measurable_const _
      _ = t⁻¹ * c₁ := by
          rw [lintegral_const, Measure.restrict_apply_univ,
            lintegral_const_mul' _ _ (ENNReal.div_lt_top
              (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hq.le) ht_lt.ne).ne
              (ENNReal.ofReal_pos.2 hq_pos).ne').ne, hBq, mul_zero, add_zero]
          simp only [c₁, div_eq_mul_inv]; ring
      _ ≤ (ε : ℝ≥0∞) := by
          rw [show t⁻¹ = (ε : ℝ≥0∞) / (c₁ + 1) by simp [t, ENNReal.inv_div], div_eq_mul_inv,
            mul_assoc]
          refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
          rw [mul_comm, ← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by simp)
  · have hpw (y : M) : g y ≤ (B * K) *
        (K⁻¹ ^ q' / ENNReal.ofReal q' + (B⁻¹ ^ q / ENNReal.ofReal q) * g y ^ q) := by
      have hy := ENNReal.young_inequality K⁻¹ (B⁻¹ * g y) hconj
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le] at hy
      have hmul := mul_le_mul_right hy (B * K)
      have hcancel : B * K * (K⁻¹ * (B⁻¹ * g y)) = g y := by
        calc B * K * (K⁻¹ * (B⁻¹ * g y)) = (B * B⁻¹) * ((K * K⁻¹) * g y) := by ring
          _ = g y := by rw [ENNReal.mul_inv_cancel hBpos hBfin,
              ENNReal.mul_inv_cancel hK_pos.ne' hK_lt.ne, one_mul, one_mul]
      rw [hcancel] at hmul; refine hmul.trans_eq ?_; congr 1; congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    calc ∫⁻ y in F, g y ∂μ
        ≤ ∫⁻ y in F, (B * K) *
            (K⁻¹ ^ q' / ENNReal.ofReal q' + (B⁻¹ ^ q / ENNReal.ofReal q) * g y ^ q) ∂μ :=
          lintegral_mono hpw
      _ = (B * K) * (∫⁻ _ in F, K⁻¹ ^ q' / ENNReal.ofReal q' ∂μ +
            ∫⁻ y in F, (B⁻¹ ^ q / ENNReal.ofReal q) * g y ^ q ∂μ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hBfin hK_lt.ne),
            lintegral_add_left measurable_const]
      _ = (B * K) * ((ENNReal.ofReal q')⁻¹ + (ENNReal.ofReal q)⁻¹) := by
          congr 1; rw [lintegral_const, Measure.restrict_apply_univ,
            lintegral_const_mul' _ _ (ENNReal.div_lt_top
              (ENNReal.rpow_lt_top_of_nonneg hq_pos.le (ENNReal.inv_ne_top.2 hBpos)).ne
              (ENNReal.ofReal_pos.2 hq_pos).ne').ne]
          have hK_inv : K⁻¹ ^ q' * μ F = 1 := by
            rw [ENNReal.inv_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne',
              ENNReal.rpow_one]; exact ENNReal.inv_mul_cancel hFpos.ne' hFfin.ne
          have hB_inv : B⁻¹ ^ q * ∫⁻ y in F, g y ^ q ∂μ = 1 := by
            have hBq_pos : ∫⁻ y in F, g y ^ q ∂μ ≠ 0 := fun h0 ↦ hBpos (by
              simp only [B, h0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq_pos)])
            have hBq_fin : ∫⁻ y in F, g y ^ q ∂μ ≠ ∞ := fun ht ↦ hBfin (by
              simp only [B, ht, ENNReal.top_rpow_of_pos (one_div_pos.2 hq_pos)])
            rw [ENNReal.inv_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
              ENNReal.rpow_one]; exact ENNReal.inv_mul_cancel hBq_pos hBq_fin
          congr 1
          · rw [div_eq_mul_inv, mul_right_comm, hK_inv, one_mul]
          · rw [div_eq_mul_inv, mul_right_comm, hB_inv, one_mul]
      _ = B * K := by
          rw [← ENNReal.ofReal_inv_of_pos hq'_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
            ← ENNReal.ofReal_add (inv_nonneg.2 hq'_pos.le) (inv_nonneg.2 hq_pos.le),
            hinv_sum, ENNReal.ofReal_one, mul_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma finiteRankSimpleFuncs_sum_apply {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {ι : Type*} (s : Finset ι) (g : ι → finiteRankSimpleFuncs μ H) (x : M) :
    (∑ i ∈ s, g i).val x = ∑ i ∈ s, (g i).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).val x + (∑ i ∈ s, g i).val x = _
    rw [ih]

omit [CompleteSpace H] in
private lemma weighted_sum_norm_inner_le_sum_singularValue {r : ℕ} (A : H →L[ℂ] H)
    {u v : Fin r → H} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    {w : Fin r → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∑ k : Fin r, w k * ‖⟪u k, A (v k)⟫_ℂ‖ ≤
      ∑ k : Fin r, w (Tuple.sortDesc w k) * (A.singularValue k : ℝ) := by
  classical
  let σ : Fin r ≃ Fin r := Tuple.sortDesc w
  have hanti : Antitone (fun k : Fin r ↦ w (σ k)) := Tuple.antitone_sortDesc w
  rw [← σ.sum_comp]
  let phase : Fin r → ℂ := fun k ↦
    if ⟪u (σ k), A (v (σ k))⟫_ℂ = 0 then 1
    else ⟪u (σ k), A (v (σ k))⟫_ℂ / (‖⟪u (σ k), A (v (σ k))⟫_ℂ‖ : ℂ)
  have hphase_norm (k : Fin r) : ‖phase k‖ = 1 := by
    by_cases h : ⟪u (σ k), A (v (σ k))⟫_ℂ = 0
    · simp [phase, h]
    · simp only [phase, ite_eq_right h, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.2 h)
  let u' : Fin r → H := fun k ↦ phase k • u (σ k)
  let v' : Fin r → H := fun k ↦ v (σ k)
  have hu' : Orthonormal ℂ u' := ⟨fun k ↦ by simp [u', norm_smul, hphase_norm, hu.1],
    fun i j hij ↦ by simp [u', inner_smul_left, inner_smul_right, hu.2 (σ.injective.ne hij)]⟩
  have hv' : Orthonormal ℂ v' := hv.comp σ σ.injective
  have hinner_eq (k : Fin r) : ⟪u' k, A (v' k)⟫_ℂ = (‖⟪u (σ k), A (v (σ k))⟫_ℂ‖ : ℂ) := by
    by_cases h : ⟪u (σ k), A (v (σ k))⟫_ℂ = 0
    · simp [u', v', phase, h]
    · simp only [u', v', phase, ite_eq_right h, inner_smul_left, map_div₀, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ ⟪u (σ k), A (v (σ k))⟫_ℂ * ⟪u (σ k), A (v (σ k))⟫_ℂ =
          (‖⟪u (σ k), A (v (σ k))⟫_ℂ‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  have hpref (m : ℕ) (hm : m ≤ r) :
      ∑ k : Fin m, ‖⟪u (σ (Fin.castLE hm k)), A (v (σ (Fin.castLE hm k)))⟫_ℂ‖ ≤
        ∑ k : Fin m, (A.singularValue k : ℝ) := by
    have hkf := A.norm_sum_inner_le_kyFanGauge (hu'.comp (Fin.castLE hm) (Fin.castLE_injective hm))
      (hv'.comp (Fin.castLE hm) (Fin.castLE_injective hm))
    simp only [Function.comp_apply, hinner_eq, Fintype.card_fin] at hkf
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ContinuousLinearMap.kyFanGauge_def,
      NNReal.coe_sum, ← Fin.sum_univ_eq_sum_range] at hkf
    exact hkf
  let x : Fin r → ℝ := fun k ↦ ‖⟪u (σ k), A (v (σ k))⟫_ℂ‖
  let y : Fin r → ℝ := fun k ↦ (A.singularValue k : ℝ)
  let c : Fin r → ℝ := fun k ↦ w (σ k)
  change ∑ k : Fin r, c k * x k ≤ ∑ k : Fin r, c k * y k
  rcases Nat.eq_zero_or_pos r with rfl | hr; · simp
  let S : ℕ → ℝ := fun m ↦ ∑ k : Fin r with k.val < m, (x k - y k)
  have hS_le (m : ℕ) (hm : m ≤ r) : S m ≤ 0 := by
    have hsum_eq (f : Fin r → ℝ) :
        (∑ k : Fin r with k.val < m, f k) = ∑ j : Fin m, f (Fin.castLE hm j) := by
      have hmap := Finset.sum_map Finset.univ (Fin.castLEEmb hm) f
      simp only [Fin.castLEEmb_apply] at hmap; rw [← hmap]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    simp only [S, Finset.sum_sub_distrib, hsum_eq]; exact sub_nonpos.2 (hpref m hm)
  have habp (m : ℕ) (hm : m ≤ r) :
      ∑ k : Fin r with k.val < m, c k * (x k - y k) ≤
        if hm0 : 0 < m then c ⟨m - 1, by omega⟩ * S m else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.univ.filter (fun k : Fin r ↦ k.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun k : Fin r ↦ k.val < m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotMem : (⟨m, hm⟩ : Fin r) ∉ Finset.univ.filter (fun k : Fin r ↦ k.val < m) := by simp
      rw [hsplit, Finset.sum_insert hnotMem]
      have hSsucc : S (m + 1) = S m + (x ⟨m, hm⟩ - y ⟨m, hm⟩) := by
        simp only [S, hsplit, Finset.sum_insert hnotMem]; ring
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hS0 : S 0 = 0 := by simp [S]
        have hS1 : S 1 = x ⟨0, hm⟩ - y ⟨0, hm⟩ := by rw [hSsucc, hS0, zero_add]
        simp [hS1]
      · have ih' := ih (Nat.le_of_succ_le hm)
        simp only [hm_pos, ↓reduceDIte, Nat.succ_pos', Nat.add_sub_cancel] at ih' ⊢
        have hc_le : c ⟨m, hm⟩ ≤ c ⟨m - 1, by omega⟩ := hanti (Fin.mk_le_mk.2 (by omega))
        have hmul : (c ⟨m - 1, by omega⟩ - c ⟨m, hm⟩) * S m ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc_le) (hS_le m (Nat.le_of_succ_le hm))
        have hcm : (⟨m, by omega⟩ : Fin r) = ⟨m, hm⟩ := rfl
        rw [hcm, hSsucc]; linarith
  have hfinal := habp r le_rfl
  rw [Finset.filter_true_of_mem fun k _ ↦ k.isLt] at hfinal; simp only [hr, ↓reduceDIte] at hfinal
  have hdiff : ∑ k : Fin r, (c k * x k - c k * y k) ≤ 0 := by
    calc ∑ k : Fin r, (c k * x k - c k * y k)
        = ∑ k : Fin r, c k * (x k - y k) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ c ⟨r - 1, by omega⟩ * S r := hfinal
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw _) (hS_le r le_rfl)
  rw [Finset.sum_sub_distrib] at hdiff; linarith

/-- **Weighted Ky Fan–Hölder pairing bound.** For orthonormal families `u, v : Fin r → H` and
coefficients `c : Fin r → ℂ`, the extended norm of `∑ k, c k * ⟪u k, A (v k)⟫_ℂ` is bounded by
the Schatten `b`-gauge of `A` times the dual `ℓ^{b'}` norm of `c` (or `sup ‖c k‖ₑ` when `b = 1`). -/
theorem enorm_sum_mul_inner_le_schatten_mul_lp {r : ℕ} (A : H →L[ℂ] H)
    {u v : Fin r → H} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (c : Fin r → ℂ) {b : ℝ} (hb : 1 ≤ b) :
    ‖∑ k : Fin r, c k * ⟪u k, A (v k)⟫_ℂ‖ₑ ≤
      (OperatorIdealFamily.schatten ℂ b hb).gauge A *
        (if 1 < b then (∑ k : Fin r, ‖c k‖ₑ ^ (b / (b - 1))) ^ (1 / (b / (b - 1)))
        else Finset.univ.sup fun k : Fin r ↦ ‖c k‖ₑ) := by
  let σ : Fin r ≃ Fin r := Tuple.sortDesc (fun k ↦ ‖c k‖)
  have h0 : ‖∑ k : Fin r, c k * ⟪u k, A (v k)⟫_ℂ‖ ≤
      ∑ k : Fin r, ‖c (σ k)‖ * (A.singularValue k : ℝ) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])).trans
      (weighted_sum_norm_inner_le_sum_singularValue A hu hv (w := fun k ↦ ‖c k‖)
        (fun _ ↦ norm_nonneg _))
  have h1 : ‖∑ k : Fin r, c k * ⟪u k, A (v k)⟫_ℂ‖ₑ ≤
      ∑ k : Fin r, ‖c (σ k)‖ₑ * (A.singularValue k : ℝ≥0∞) := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h0).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (NNReal.coe_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.ofReal_coe_nnreal]
  refine h1.trans ?_
  by_cases hb1 : 1 < b
  · rw [ite_eq_left hb1]; set b' : ℝ := b / (b - 1)
    refine (ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun k : Fin r ↦ ‖c (σ k)‖ₑ)
      (fun k : Fin r ↦ (A.singularValue k : ℝ≥0∞)) (holderConjugate_div hb1)).trans ?_
    rw [σ.sum_comp (fun k : Fin r ↦ ‖c k‖ₑ ^ b'), mul_comm, OperatorIdealFamily.gauge_schatten]
    gcongr; rw [Fin.sum_univ_eq_sum_range (fun n ↦ (A.singularValue n : ℝ≥0∞) ^ b)]
    exact _root_.sum_le_tsum (Finset.range r)
  · rw [ite_eq_right hb1]
    have hbeq : b = 1 := le_antisymm (not_lt.1 hb1) hb; subst hbeq
    set M : ℝ≥0∞ := Finset.univ.sup fun k : Fin r ↦ ‖c k‖ₑ
    calc ∑ k : Fin r, ‖c (σ k)‖ₑ * (A.singularValue k : ℝ≥0∞)
        ≤ ∑ k : Fin r, M * (A.singularValue k : ℝ≥0∞) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_left (Finset.le_sup (f := fun j ↦ ‖c j‖ₑ)
            (Finset.mem_univ (σ k))) _
      _ = (∑ k : Fin r, (A.singularValue k : ℝ≥0∞)) * M := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ (OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge A * M := by
          gcongr; rw [OperatorIdealFamily.gauge_schatten, one_div_one, ENNReal.rpow_one,
            Fin.sum_univ_eq_sum_range (fun n ↦ (A.singularValue n : ℝ≥0∞))]
          simp_rw [ENNReal.rpow_one]; exact _root_.sum_le_tsum (Finset.range r)

private lemma re_log_mul_affine_mul {x q' c₀ c₁ : ℝ} {z : ℂ} :
    ((Real.log x : ℂ) * (q' : ℂ) * ((1 - z) * (c₀ : ℂ) + z * (c₁ : ℂ))).re =
      Real.log x * (q' * ((1 - z.re) * c₀ + z.re * c₁)) := by
  rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re]; ring

/-- **Core Hadamard three-lines pairing bound** for finite-rank integrable simple functions paired
against disjoint finite-measure dual tests with unit dual Bochner–Schatten norm. -/
theorem schatten_bochner_pairing_bound {M₁ M₂ : Type*}
    [MeasurableSpace M₁] [MeasurableSpace M₂]
    {μ₁ : Measure M₁} {μ₂ : Measure M₂}
    {p₀ p₁ q₀ q₁ a₀ a₁ b₀ b₁ p q a b θ C₀ C₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁)
    (hp : 1 ≤ p) (hq : 1 < q) (ha : 1 ≤ a) (hb : 1 < b)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hpeq : 1 / p = (1 - θ) / p₀ + θ / p₁) (hqeq : 1 / q = (1 - θ) / q₀ + θ / q₁)
    (haeq : 1 / a = (1 - θ) / a₀ + θ / a₁) (hbeq : 1 / b = (1 - θ) / b₀ + θ / b₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (T : finiteRankSimpleFuncs μ₁ H →ₗ[ℂ] (M₂ → (H →L[ℂ] H)))
    (hT_meas : ∀ g : finiteRankSimpleFuncs μ₁ H, ∀ u v : H,
      AEStronglyMeasurable (fun y ↦ ⟪u, T g y v⟫_ℂ) μ₂)
    (hT₀ : ∀ g : finiteRankSimpleFuncs μ₁ H,
      (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T g y) ^ q₀ ∂μ₂) ^ (1 / q₀) ≤
        ENNReal.ofReal C₀ *
          (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge (g.val x) ^ p₀ ∂μ₁) ^ (1 / p₀))
    (hT₁ : ∀ g : finiteRankSimpleFuncs μ₁ H,
      (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T g y) ^ q₁ ∂μ₂) ^ (1 / q₁) ≤
        ENNReal.ofReal C₁ *
          (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₁ ha₁).gauge (g.val x) ^ p₁ ∂μ₁) ^ (1 / p₁))
    (f : finiteRankSimpleFuncs μ₁ H)
    {N : ℕ} {F : Fin N → Set M₂} (hFm : ∀ n, MeasurableSet (F n))
    (hFfin : ∀ n, μ₂ (F n) < ∞) (hFdisj : Pairwise fun i j ↦ Disjoint (F i) (F j))
    {r : Fin N → ℕ} (u v : ∀ n, Fin (r n) → H)
    (hu : ∀ n, Orthonormal ℂ (u n)) (hv : ∀ n, Orthonormal ℂ (v n))
    (c : ∀ n, Fin (r n) → ℝ) (hc : ∀ n l, 0 < c n l)
    (hW_norm : (∑ n : Fin N,
        ((∑ l : Fin (r n), ENNReal.ofReal (c n l) ^ (b / (b - 1))) ^ (1 / (b / (b - 1)))) ^
          (q / (q - 1)) * μ₂ (F n)) ^ (1 / (q / (q - 1))) ≤ 1) :
    ‖∑ n : Fin N, ∑ l : Fin (r n),
        (c n l : ℂ) * ∫ y in F n, ⟪u n l, T f y (v n l)⟫_ℂ ∂μ₂‖ₑ ≤
      ENNReal.ofReal (C₀ ^ (1 - θ) * C₁ ^ θ) *
        (∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.val x) ^ p ∂μ₁) ^ (1 / p) := by
  classical
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans_le hq₀
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hq_pos : 0 < q := zero_lt_one.trans hq
  have ha_pos : 0 < a := zero_lt_one.trans_le ha; have hb_pos : 0 < b := zero_lt_one.trans hb
  set b' : ℝ := b / (b - 1); set q' : ℝ := q / (q - 1)
  have hb'_pos : 0 < b' := div_pos hb_pos (sub_pos.2 hb)
  have hq'_pos : 0 < q' := div_pos hq_pos (sub_pos.2 hq)
  let S_act : Finset (H →L[ℂ] H) := f.val.range.filter fun A ↦ A ≠ 0 ∧ 0 < μ₁ (f.val ⁻¹' {A})
  have hS_fin (A : H →L[ℂ] H) (hA : A ∈ S_act) :
      MeasurableSet (f.val ⁻¹' {A}) ∧ μ₁ (f.val ⁻¹' {A}) < ∞ ∧ 0 < μ₁ (f.val ⁻¹' {A}) ∧
        (A : H →ₗ[ℂ] H).HasFiniteRange := by
    have hA' := Finset.mem_filter.1 hA; obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 hA'.1
    exact ⟨f.val.measurableSet_fiber A, f.property.1.meas_preimage_singleton_ne_zero hA'.2.1,
      hA'.2.2,
      hx ▸ f.property.2 x⟩
  let f_atom (A : H →L[ℂ] H) (hA : A ∈ S_act) : finiteRankSimpleFuncs μ₁ H :=
    ⟨(SimpleFunc.const M₁ A).restrict (f.val ⁻¹' {A}),
      indicator_const_mem_finiteRankSimpleFuncs (hS_fin A hA).1 (hS_fin A hA).2.1
        (hS_fin A hA).2.2.2⟩
  let f_act : finiteRankSimpleFuncs μ₁ H := ∑ A ∈ S_act.attach, f_atom A.val A.property
  have hf_act_eval (x : M₁) : f_act.val x = if f.val x ∈ S_act then f.val x else 0 := by
    rw [finiteRankSimpleFuncs_sum_apply]
    by_cases hmem : f.val x ∈ S_act
    · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨f.val x, hmem⟩]
      · rw [SimpleFunc.restrict_apply _ (hS_fin _ hmem).1,
          Set.indicator_of_mem (show x ∈ f.val ⁻¹' {f.val x} from rfl), SimpleFunc.const_apply]
      · intro A _ hAne; rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
        simp [Set.indicator_of_notMem
          (show x ∉ f.val ⁻¹' {A.val} from fun h ↦ hAne (Subtype.ext h.symm))]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    · rw [ite_eq_right hmem]; refine Finset.sum_eq_zero fun A _ ↦ ?_
      rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
      simp [Set.indicator_of_notMem (show x ∉ f.val ⁻¹' {A.val} from fun h ↦ hmem (by
        have heq : f.val x = A.val := h; rw [heq]; exact A.property))]
  have hf_ae_eq : ∀ᵐ x ∂μ₁, f.val x = f_act.val x := by
    have hnull : μ₁ (⋃ A ∈ f.val.range.filter (fun A ↦ A ≠ 0 ∧ μ₁ (f.val ⁻¹' {A}) = 0),
        f.val ⁻¹' {A}) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun A hA ↦
        (Finset.mem_filter.1 hA).2.2
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [Set.mem_ofPred_eq, hf_act_eval x] at hx
    by_cases hfx0 : f.val x = 0
    · exfalso; apply hx; simp [hfx0, S_act]
    · by_cases hpos : 0 < μ₁ (f.val ⁻¹' {f.val x})
      · exfalso; apply hx
        have hmem : f.val x ∈ S_act := Finset.mem_filter.2 ⟨f.val.mem_range_self x, hfx0, hpos⟩
        simp [hmem]
      · exact Set.mem_biUnion (Finset.mem_filter.2
          ⟨f.val.mem_range_self x, hfx0,
            nonpos_iff_eq_zero.1 (not_lt.1 hpos)⟩) (Set.mem_singleton _)
  have hinner_le_gauge (b_e : ℝ) (hb_e : 1 ≤ b_e) (X : H →L[ℂ] H) (u₀ v₀ : H)
      (hu₀ : ‖u₀‖ = 1) (hv₀ : ‖v₀‖ = 1) :
      ‖⟪u₀, X v₀⟫_ℂ‖ₑ ≤ (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge X :=
    calc ‖⟪u₀, X v₀⟫_ℂ‖ₑ ≤ ‖u₀‖ₑ * ‖X v₀‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ ≤ ‖u₀‖ₑ * (‖X‖ₑ * ‖v₀‖ₑ) := by
          gcongr; rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (X.le_opNorm _)
      _ = ‖X‖ₑ := by simp [← ofReal_norm, hu₀, hv₀]
      _ ≤ _ := (OperatorIdealFamily.schatten ℂ b_e hb_e).enorm_le_gauge _
  have hT_inner_eq (n : Fin N) (l : Fin (r n)) :
      ∫ y in F n, ⟪u n l, T f y (v n l)⟫_ℂ ∂μ₂ =
        ∫ y in F n, ⟪u n l, T f_act y (v n l)⟫_ℂ ∂μ₂ := by
    have hzero_in :
        ∫⁻ x, (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge ((f - f_act).val x) ^ p₀ ∂μ₁ = 0 := by
      have hae0 :
          (fun x ↦ (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge ((f - f_act).val x) ^ p₀) =ᵐ[μ₁]
          fun _ ↦ 0 := by
        filter_upwards [hf_ae_eq] with x hx
        have hsub : (f - f_act).val x = 0 := by change f.val x - f_act.val x = 0; rw [hx, sub_self]
        rw [hsub, (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge_zero,
          ENNReal.zero_rpow_of_pos hp₀_pos]
      rw [lintegral_congr_ae hae0, lintegral_zero]
    have hTsub := hT₀ (f - f_act)
    rw [hzero_in, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp₀_pos), mul_zero, nonpos_iff_eq_zero,
      ENNReal.rpow_eq_zero_iff] at hTsub
    have hlin0 :
        ∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T (f - f_act) y) ^ q₀ ∂μ₂ = 0 := by
      rcases hTsub with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h (not_lt_of_ge (one_div_nonneg.2 hq₀_pos.le))
    have hnorm0 : ∫⁻ y, ‖⟪u n l, T (f - f_act) y (v n l)⟫_ℂ‖ₑ ^ q₀ ∂μ₂ = 0 :=
      le_antisymm (hlin0 ▸ lintegral_mono fun y ↦ ENNReal.rpow_le_rpow
        (hinner_le_gauge b₀ hb₀ _ _ _ ((hu n).1 l) ((hv n).1 l)) hq₀_pos.le) bot_le
    refine setIntegral_congr_ae (hFm n) ?_
    filter_upwards [(lintegral_eq_zero_iff'
      ((hT_meas (f - f_act) (u n l) (v n l)).eNorm.pow_const q₀)).1 hnorm0] with y hy _
    simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff] at hy
    have h0 : ⟪u n l, T (f - f_act) y (v n l)⟫_ℂ = 0 := by
      rcases hy with ⟨h, _⟩ | ⟨_, h⟩
      · exact eNorm_eq_zero.1 h
      · exact absurd h (not_lt_of_ge hq₀_pos.le)
    rw [map_sub, Pi.sub_apply, sub_apply, inner_sub_right, sub_eq_zero] at h0; exact h0
  rcases S_act.eq_empty_or_nonempty with hSe | hSne
  · have hfact0 : f_act = 0 := by
      have : S_act.attach = ∅ := by simp [hSe]
      simp only [f_act, this, Finset.sum_empty]
    have hsum0 : ∑ n : Fin N, ∑ l : Fin (r n),
        (c n l : ℂ) * ∫ y in F n, ⟪u n l, T f y (v n l)⟫_ℂ ∂μ₂ = 0 :=
      Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [hT_inner_eq n l, hfact0, map_zero]; simp
    rw [hsum0, eNorm_zero]; exact bot_le
  have hLf_eq : ∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.val x) ^ p ∂μ₁ =
      ∑ A ∈ S_act, (OperatorIdealFamily.schatten ℂ a ha).gauge A ^ p * μ₁ (f.val ⁻¹' {A}) := by
    rw [lintegral_congr_ae (hf_ae_eq.mono fun x hx ↦ by rw [hx])]
    have hpw (x : M₁) :
        (OperatorIdealFamily.schatten ℂ a ha).gauge (f_act.val x) ^ p =
          ∑ A ∈ S_act, (f.val ⁻¹' {A}).indicator
            (fun _ ↦ (OperatorIdealFamily.schatten ℂ a ha).gauge A ^ p) x := by
      rw [hf_act_eval x]
      by_cases hmem : f.val x ∈ S_act
      · rw [ite_eq_left hmem, Finset.sum_eq_single (f.val x)]
        · rw [Set.indicator_of_mem (show x ∈ f.val ⁻¹' {f.val x} from rfl)]
        · intro A _ hAne
          exact Set.indicator_of_notMem (show x ∉ f.val ⁻¹' {A} from fun h ↦ hAne h.symm) _
        · intro hnot; exact (hnot hmem).elim
      · rw [ite_eq_right hmem, (OperatorIdealFamily.schatten ℂ a ha).gauge_zero,
          ENNReal.zero_rpow_of_pos hp_pos]
        symm; exact Finset.sum_eq_zero fun A hA ↦
          Set.indicator_of_notMem (show x ∉ f.val ⁻¹' {A} from fun h ↦ hmem (by
            have heq : f.val x = A := h; rw [heq]; exact hA)) _
    simp_rw [hpw]
    rw [lintegral_finsetSum _ fun A hA ↦ measurable_const.indicator (hS_fin A hA).1]
    exact Finset.sum_congr rfl fun A hA ↦ lintegral_indicator_const (hS_fin A hA).1 _
  have hgauge_pos_fin (A : H →L[ℂ] H) (hA : A ∈ S_act) :
      0 < (OperatorIdealFamily.schatten ℂ a ha).gauge A ∧
        (OperatorIdealFamily.schatten ℂ a ha).gauge A < ∞ := by
    obtain ⟨rA, bA, uA, sA, hbA, huA, _, hAeq⟩ :=
      exists_fin_svd_of_hasFiniteRange (hS_fin A hA).2.2.2
    refine ⟨pos_iff_ne_zero.2 fun h0 ↦ (Finset.mem_filter.1 hA).2.1
      ((eNorm_eq_zero (a := A)).1 (le_antisymm
        (((OperatorIdealFamily.schatten ℂ a ha).enorm_le_gauge A).trans_eq h0) bot_le)), ?_⟩
    rw [hAeq, gauge_schatten_sum_rankOne_orthonormal hbA huA _ ha]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ha_pos.le)
      (ENNReal.sum_lt_top.2 fun k _ ↦ ENNReal.rpow_lt_top_of_nonneg ha_pos.le eNorm_ne_top).ne
  set Lf : ℝ≥0∞ := (∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.val x) ^ p ∂μ₁) ^ (1 / p)
  have hLf_sum_lt :
      ∑ A ∈ S_act, (OperatorIdealFamily.schatten ℂ a ha).gauge A ^ p * μ₁ (f.val ⁻¹' {A}) < ∞ :=
    ENNReal.sum_lt_top.2 fun A hA ↦ ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (hgauge_pos_fin A hA).2.ne) (hS_fin A hA).2.1
  have hLf_pos : 0 < Lf := by
    obtain ⟨A₀, hA₀⟩ := hSne; refine ENNReal.rpow_pos ?_ (hLf_eq ▸ hLf_sum_lt).ne; rw [hLf_eq]
    have hterm_pos : 0 < (OperatorIdealFamily.schatten ℂ a ha).gauge A₀ ^ p * μ₁ (f.val ⁻¹' {A₀}) :=
      ENNReal.mul_pos (ENNReal.rpow_pos (hgauge_pos_fin A₀ hA₀).1 (hgauge_pos_fin A₀ hA₀).2.ne).ne'
        (hS_fin A₀ hA₀).2.2.1.ne'
    exact hterm_pos.trans_le (Finset.single_le_sum (f := fun A ↦
      (OperatorIdealFamily.schatten ℂ a ha).gauge A ^ p * μ₁ (f.val ⁻¹' {A}))
        (fun _ _ ↦ bot_le) hA₀)
  have hLf_lt_top : Lf < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le) (hLf_eq ▸ hLf_sum_lt).ne
  set Lr : ℝ := Lf.toReal; have hLr_pos : 0 < Lr := ENNReal.toReal_pos hLf_pos.ne' hLf_lt_top.ne
  choose rA bA uA sA hbA huA hsA hA_svd using
    fun (A : {A // A ∈ S_act}) ↦ exists_fin_svd_of_hasFiniteRange (hS_fin A.val A.property).2.2.2
  let nA (A : {A // A ∈ S_act}) : ℝ := ((OperatorIdealFamily.schatten ℂ a ha).gauge A.val).toReal
  have hnA_pos (A : {A // A ∈ S_act}) : 0 < nA A :=
    ENNReal.toReal_pos (hgauge_pos_fin A.val A.property).1.ne'
      (hgauge_pos_fin A.val A.property).2.ne
  let atomRankOne (A : {A // A ∈ S_act}) (k : Fin (rA A)) : finiteRankSimpleFuncs μ₁ H :=
    ⟨(SimpleFunc.const M₁ (rankOne ℂ (uA A k) (bA A k))).restrict (f.val ⁻¹' {A.val}),
      indicator_const_mem_finiteRankSimpleFuncs (hS_fin A.val A.property).1
        (hS_fin A.val A.property).2.1
        (hasFiniteRange_rankOne (uA A k) (bA A k))⟩
  let αF (A : {A // A ∈ S_act}) (k : Fin (rA A)) (z : ℂ) : ℂ :=
    Complex.exp ((Real.log (nA A / Lr) : ℂ) * (p : ℂ) * ((1 - z) / (p₀ : ℂ) + z / (p₁ : ℂ)) +
      (Real.log (sA A k / nA A) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ)))
  let fz (z : ℂ) : finiteRankSimpleFuncs μ₁ H :=
    ∑ A ∈ S_act.attach, ∑ k : Fin (rA A), αF A k z • atomRankOne A k
  have hfz_eval (z : ℂ) (x : M₁) :
      (fz z).val x = ∑ A ∈ S_act.attach, ∑ k : Fin (rA A), αF A k z • (atomRankOne A k).val x := by
    rw [finiteRankSimpleFuncs_sum_apply]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [finiteRankSimpleFuncs_sum_apply]; rfl
  have hfz_theta : fz θ = ((Lr⁻¹ : ℝ) : ℂ) • f_act := by
    apply Subtype.ext; apply SimpleFunc.ext; intro x
    rw [hfz_eval θ x]
    change _ = ((Lr⁻¹ : ℝ) : ℂ) • f_act.val x
    rw [finiteRankSimpleFuncs_sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
    by_cases hx : x ∈ f.val ⁻¹' {A.val}
    · simp only [Set.indicator_of_mem hx, SimpleFunc.const_apply]
      have hterm (k : Fin (rA A)) :
          αF A k θ • (atomRankOne A k).val x =
            ((Lr⁻¹ : ℝ) : ℂ) • ((sA A k : ℂ) • rankOne ℂ (uA A k) (bA A k)) := by
        rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1, Set.indicator_of_mem hx,
          SimpleFunc.const_apply, smul_smul]; congr 1
        have hp_id : (p : ℂ) * ((1 - (θ : ℂ)) / (p₀ : ℂ) + (θ : ℂ) / (p₁ : ℂ)) = 1 := by
          exact_mod_cast (show p * ((1 - θ) / p₀ + θ / p₁) = 1 by
            rw [← hpeq, mul_one_div_cancel hp_pos.ne'])
        have ha_id : (a : ℂ) * ((1 - (θ : ℂ)) / (a₀ : ℂ) + (θ : ℂ) / (a₁ : ℂ)) = 1 := by
          exact_mod_cast (show a * ((1 - θ) / a₀ + θ / a₁) = 1 by
            rw [← haeq, mul_one_div_cancel ha_pos.ne'])
        dsimp only [αF]
        rw [mul_assoc (Real.log _ : ℂ), hp_id, mul_one, mul_assoc (Real.log _ : ℂ), ha_id, mul_one,
          Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
          Real.exp_log (div_pos (hnA_pos A) hLr_pos), Real.exp_log (div_pos (hsA A k) (hnA_pos A))]
        norm_cast; field_simp [(hnA_pos A).ne', hLr_pos.ne']
      simp_rw [hterm, ← Finset.smul_sum, ← hA_svd A]
    · simp only [Set.indicator_of_notMem hx, smul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1, Set.indicator_of_notMem hx,
          smul_zero]
  have hfz_bound {z : ℂ} {p_e a_e : ℝ} (hp_e : 1 ≤ p_e) (ha_e : 1 ≤ a_e)
      (hre : ∀ A : {A // A ∈ S_act}, ∀ k : Fin (rA A),
        ‖αF A k z‖ = (nA A / Lr) ^ (p / p_e) * (sA A k / nA A) ^ (a / a_e)) :
      (∫⁻ x, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge ((fz z).val x) ^ p_e ∂μ₁) ^
        (1 / p_e) = 1 := by
    have hp_e_pos : 0 < p_e := zero_lt_one.trans_le hp_e
    have ha_e_pos : 0 < a_e := zero_lt_one.trans_le ha_e
    have hpw (x : M₁) :
        (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge ((fz z).val x) ^ p_e =
          ∑ A ∈ S_act.attach, (f.val ⁻¹' {A.val}).indicator
            (fun _ ↦ ENNReal.ofReal ((nA A / Lr) ^ p)) x := by
      by_cases hmem : f.val x ∈ S_act
      · let A₀ : {A // A ∈ S_act} := ⟨f.val x, hmem⟩
        have hfx : (fz z).val x = ∑ k : Fin (rA A₀), αF A₀ k z • rankOne ℂ (uA A₀ k) (bA A₀ k) := by
          rw [hfz_eval z x, Finset.sum_eq_single A₀]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [SimpleFunc.restrict_apply _ (hS_fin A₀.val A₀.property).1,
              Set.indicator_of_mem (show x ∈ f.val ⁻¹' {A₀.val} from rfl), SimpleFunc.const_apply]
          · intro A _ hAne; refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
            simp [Set.indicator_of_notMem
              (show x ∉ f.val ⁻¹' {A.val} from fun h ↦ hAne (Subtype.ext h.symm))]
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        rw [hfx, gauge_schatten_sum_rankOne_orthonormal (hbA A₀) (huA A₀) _ ha_e]
        have hsum_k : ∑ k : Fin (rA A₀), ‖αF A₀ k z‖ₑ ^ a_e =
            ENNReal.ofReal (nA A₀ / Lr) ^ (p / p_e * a_e) := by
          have h1 : ∑ k : Fin (rA A₀), ‖αF A₀ k z‖ₑ ^ a_e =
              ENNReal.ofReal (nA A₀ / Lr) ^ (p / p_e * a_e) *
                ∑ k : Fin (rA A₀), ENNReal.ofReal (sA A₀ k / nA A₀) ^ a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← ofReal_norm, hre A₀ k,
              ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hnA_pos A₀).le hLr_pos.le) _),
              ENNReal.mul_rpow_of_nonneg _ _ ha_e_pos.le,
              ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hnA_pos A₀).le hLr_pos.le)
                (div_nonneg hp_pos.le hp_e_pos.le),
              ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hsA A₀ k).le (hnA_pos A₀).le)
                (div_nonneg ha_pos.le ha_e_pos.le),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ _ ha_e_pos.ne']
          have hsum_one : ∑ k : Fin (rA A₀), ENNReal.ofReal (sA A₀ k / nA A₀) ^ a = 1 := by
            have hpow := congrArg (· ^ a) (hA_svd A₀ ▸
              gauge_schatten_sum_rankOne_orthonormal (hbA A₀) (huA A₀) (fun k ↦ (sA A₀ k : ℂ)) ha)
            rw [← ENNReal.rpow_mul, one_div_mul_cancel ha_pos.ne', ENNReal.rpow_one] at hpow
            have hsum_s :
                ∑ k : Fin (rA A₀), ENNReal.ofReal (sA A₀ k) ^ a = ENNReal.ofReal (nA A₀) ^ a := by
              rw [ENNReal.ofReal_toReal (hgauge_pos_fin A₀.val A₀.property).2.ne, hpow]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hsA A₀ k).le]
            have hterm (k : Fin (rA A₀)) :
                ENNReal.ofReal (sA A₀ k / nA A₀) ^ a =
                  ENNReal.ofReal (sA A₀ k) ^ a * (ENNReal.ofReal (nA A₀) ^ a)⁻¹ := by
              rw [div_eq_mul_inv, ENNReal.ofReal_mul (hsA A₀ k).le,
                ENNReal.mul_rpow_of_nonneg _ _ ha_pos.le, ENNReal.ofReal_inv_of_pos (hnA_pos A₀),
                ENNReal.inv_rpow]
            simp_rw [hterm, ← Finset.sum_mul, hsum_s]
            exact ENNReal.mul_inv_cancel
              (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (hnA_pos A₀)) ENNReal.ofReal_ne_top).ne'
              (ENNReal.rpow_lt_top_of_nonneg ha_pos.le ENNReal.ofReal_ne_top).ne
          rw [h1, hsum_one, mul_one]
        rw [hsum_k, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show p / p_e * a_e * (1 / a_e * p_e) = p by field_simp [hp_e_pos.ne', ha_e_pos.ne'],
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hnA_pos A₀).le hLr_pos.le) hp_pos.le,
          Finset.sum_eq_single A₀]
        · rw [Set.indicator_of_mem (show x ∈ f.val ⁻¹' {A₀.val} from rfl)]
        · intro A _ hAne
          exact Set.indicator_of_notMem
            (show x ∉ f.val ⁻¹' {A.val} from fun h ↦ hAne (Subtype.ext h.symm)) _
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
      · have hfx : (fz z).val x = 0 := by
          rw [hfz_eval z x]; refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
          simp [Set.indicator_of_notMem (show x ∉ f.val ⁻¹' {A.val} from fun h ↦ hmem (by
            have heq : f.val x = A.val := h; rw [heq]; exact A.property))]
        rw [hfx, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge_zero,
          ENNReal.zero_rpow_of_pos hp_e_pos]
        symm; exact Finset.sum_eq_zero fun A _ ↦
          Set.indicator_of_notMem (show x ∉ f.val ⁻¹' {A.val} from fun h ↦ hmem (by
            have heq : f.val x = A.val := h; rw [heq]; exact A.property)) _
    simp_rw [hpw]
    rw [lintegral_finsetSum _ fun A _ ↦ measurable_const.indicator (hS_fin A.val A.property).1]
    have hsum_eq1 : ∑ A ∈ S_act.attach,
        ∫⁻ x, (f.val ⁻¹' {A.val}).indicator (fun _ ↦ ENNReal.ofReal ((nA A / Lr) ^ p)) x ∂μ₁ =
          1 := by
      have hterm (A : {A // A ∈ S_act}) :
          ∫⁻ x, (f.val ⁻¹' {A.val}).indicator (fun _ ↦ ENNReal.ofReal ((nA A / Lr) ^ p)) x ∂μ₁ =
            (ENNReal.ofReal Lr ^ p)⁻¹ *
              ((OperatorIdealFamily.schatten ℂ a ha).gauge A.val ^ p * μ₁ (f.val ⁻¹' {A.val})) := by
        rw [lintegral_indicator_const (hS_fin A.val A.property).1,
          Real.div_rpow (hnA_pos A).le hLr_pos.le,
          div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg (hnA_pos A).le _),
          ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hLr_pos _),
          ← ENNReal.ofReal_rpow_of_nonneg (hnA_pos A).le hp_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg hLr_pos.le hp_pos.le,
          ENNReal.ofReal_toReal (hgauge_pos_fin A.val A.property).2.ne]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_attach S_act
        (fun A ↦ (OperatorIdealFamily.schatten ℂ a ha).gauge A ^ p * μ₁ (f.val ⁻¹' {A})), ← hLf_eq]
      have hLf_p : ENNReal.ofReal Lr ^ p =
          ∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.val x) ^ p ∂μ₁ := by
        rw [ENNReal.ofReal_toReal hLf_lt_top.ne, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      rw [hLf_p]
      exact ENNReal.inv_mul_cancel
        (by rw [← hLf_p]
            exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hLr_pos) ENNReal.ofReal_ne_top).ne')
        (by rw [← hLf_p]; exact (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top).ne)
    rw [hsum_eq1, ENNReal.one_rpow]
  let N_act : Finset (Fin N) := Finset.univ.filter fun n ↦ 0 < μ₂ (F n) ∧ 0 < r n
  let wn (n : Fin N) : ℝ := ((∑ l : Fin (r n), ENNReal.ofReal (c n l) ^ b') ^ (1 / b')).toReal
  have hwn_pos_fin (n : Fin N) (hn : n ∈ N_act) :
      0 < wn n ∧ (∑ l : Fin (r n), ENNReal.ofReal (c n l) ^ b') ^ (1 / b') < ∞ := by
    have hrn : 0 < r n := (Finset.mem_filter.1 hn).2.2
    have hsum_lt : ∑ l : Fin (r n), ENNReal.ofReal (c n l) ^ b' < ∞ :=
      ENNReal.sum_lt_top.2 fun l _ ↦ ENNReal.rpow_lt_top_of_nonneg hb'_pos.le ENNReal.ofReal_ne_top
    have hlt := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hb'_pos.le) hsum_lt.ne
    have hpos : 0 < (∑ l : Fin (r n), ENNReal.ofReal (c n l) ^ b') ^ (1 / b') :=
      ENNReal.rpow_pos ((ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (hc n ⟨0, hrn⟩))
        ENNReal.ofReal_ne_top).trans_le (Finset.single_le_sum (f := fun l : Fin (r n) ↦
          ENNReal.ofReal (c n l) ^ b') (fun _ _ ↦ bot_le) (Finset.mem_univ (⟨0, hrn⟩ : Fin (r n)))))
        hsum_lt.ne
    exact ⟨ENNReal.toReal_pos hpos.ne' hlt.ne, hlt⟩
  let βW (n : Fin N) (l : Fin (r n)) (z : ℂ) : ℂ :=
    Complex.exp ((Real.log (wn n) : ℂ) * (q' : ℂ) *
        ((1 - z) * ((1 - 1 / q₀ : ℝ) : ℂ) + z * ((1 - 1 / q₁ : ℝ) : ℂ)) +
      (Real.log (c n l / wn n) : ℂ) * (b' : ℂ) *
        ((1 - z) * ((1 - 1 / b₀ : ℝ) : ℂ) + z * ((1 - 1 / b₁ : ℝ) : ℂ)))
  let Φ (z : ℂ) : ℂ :=
    ∑ n ∈ N_act, ∑ l : Fin (r n), ∑ A ∈ S_act.attach, ∑ k : Fin (rA A),
      βW n l z * αF A k z * ∫ y in F n, ⟪u n l, T (atomRankOne A k) y (v n l)⟫_ℂ ∂μ₂
  have hInt_atom (A : {A // A ∈ S_act}) (k : Fin (rA A)) (n : Fin N) (l : Fin (r n)) :
      IntegrableOn (fun y ↦ ⟪u n l, T (atomRankOne A k) y (v n l)⟫_ℂ) (F n) μ₂ := by
    refine ⟨(hT_meas (atomRankOne A k) (u n l) (v n l)).restrict, ?_⟩
    have hfin_in :
        (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge ((atomRankOne A k).val x) ^ p₀ ∂μ₁) ^
        (1 / p₀) < ∞ := by
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp₀_pos.le) ?_
      have hpw_le (x : M₁) :
          (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge ((atomRankOne A k).val x) ^ p₀ ≤
            (f.val ⁻¹' {A.val}).indicator (fun _ ↦ 1) x := by
        rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
        by_cases hx : x ∈ f.val ⁻¹' {A.val}
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, SimpleFunc.const_apply]
          have h1 :
              (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge (rankOne ℂ (uA A k) (bA A k)) ≤ 1 := by
            simpa using (gauge_schatten_sum_rankOne_orthonormal
              (r := 1) (b := fun _ ↦ bA A k) (u := fun _ ↦ uA A k)
              ⟨fun _ ↦ (hbA A).1 k, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
              ⟨fun _ ↦ (huA A).1 k, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
              (fun _ ↦ (1 : ℂ)) ha₀).le
          exact (ENNReal.rpow_le_rpow h1 hp₀_pos.le).trans_eq (ENNReal.one_rpow _)
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge_zero, ENNReal.zero_rpow_of_pos hp₀_pos]
      exact ((lintegral_mono hpw_le).trans_lt (by
        rw [lintegral_indicator_const (hS_fin A.val A.property).1,
          one_mul]; exact (hS_fin A.val A.property).2.1)).ne
    have hT0_fin :=
      (hT₀ (atomRankOne A k)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_in)
    rw [HasFiniteIntegral]
    rcases eq_or_lt_of_le hq₀ with hq0eq | hq0gt
    · rw [← hq0eq] at hT0_fin; simp only [one_div_one, ENNReal.rpow_one] at hT0_fin
      exact ((lintegral_mono fun y ↦ hinner_le_gauge b₀ hb₀ _ _ _ ((hu n).1 l) ((hv n).1 l)).trans
        (setLIntegral_le_lintegral (F n) _)).trans_lt hT0_fin
    · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ μ₂ (F n)) with hμ0 | hμpos
      · rw [Measure.restrict_eq_zero.2 hμ0.symm, lintegral_zero_measure]; exact ENNReal.zero_lt_top
      · refine (setLIntegral_le_rpow_mul_measure hμpos (hFfin n) hq0gt _).trans_lt
          (ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg
            (one_div_nonneg.2 (div_pos hq₀_pos (sub_pos.2 hq0gt)).le) (hFfin n).ne))
        exact (ENNReal.rpow_le_rpow ((lintegral_mono fun y ↦ ENNReal.rpow_le_rpow
          (hinner_le_gauge b₀ hb₀ _ _ _ ((hu n).1 l) ((hv n).1 l)) hq₀_pos.le).trans
          (setLIntegral_le_lintegral (F n) _)) (one_div_nonneg.2 hq₀_pos.le)).trans_lt hT0_fin
  have hΦ_eq (z : ℂ) :
      Φ z = ∑ n ∈ N_act, ∫ y in F n,
        (∑ l : Fin (r n), βW n l z * ⟪u n l, T (fz z) y (v n l)⟫_ℂ) ∂μ₂ := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrew (l : Fin (r n)) : (fun y ↦ βW n l z * ⟪u n l, T (fz z) y (v n l)⟫_ℂ) =
        fun y ↦ ∑ A ∈ S_act.attach, ∑ k : Fin (rA A),
          (βW n l z * αF A k z) * ⟪u n l, T (atomRankOne A k) y (v n l)⟫_ℂ := by
      ext y; simp only [fz, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, sum_apply,
        smul_apply, inner_sum, inner_smul_right, Finset.mul_sum, mul_assoc]
    rw [integral_finsetSum _ fun l _ ↦ hrew l ▸ integrable_finsetSum _ fun A _ ↦
      integrable_finsetSum _ fun k _ ↦ (hInt_atom A k n l).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hrew l, integral_finsetSum _ fun A _ ↦
      integrable_finsetSum _ fun k _ ↦ (hInt_atom A k n l).const_mul _]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hInt_atom A k n l).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  have hΦ_theta :
      Φ θ = ((Lr⁻¹ : ℝ) : ℂ) *
        ∑ n : Fin N, ∑ l : Fin (r n), (c n l : ℂ) * ∫ y in F n, ⟪u n l, T f y (v n l)⟫_ℂ ∂μ₂ := by
    rw [hΦ_eq θ, hfz_theta]
    have hN_act :
        ∑ n : Fin N, ∑ l : Fin (r n), (c n l : ℂ) * ∫ y in F n, ⟪u n l, T f y (v n l)⟫_ℂ ∂μ₂ =
          ∑ n ∈ N_act, ∑ l : Fin (r n),
            (c n l : ℂ) * ∫ y in F n, ⟪u n l, T f y (v n l)⟫_ℂ ∂μ₂ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hnot ↦ ?_
      simp only [N_act, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt,
        nonpos_iff_eq_zero] at hnot
      rcases hnot with hμ0 | hr0
      · exact Finset.sum_eq_zero fun l _ ↦ by rw [setIntegral_measure_zero _ hμ0, mul_zero]
      · exact Finset.sum_eq_zero fun l _ ↦ absurd l.isLt (by omega)
    rw [hN_act, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hβ_theta (l : Fin (r n)) : βW n l θ = (c n l : ℂ) := by
      have hq_idC : (q' : ℂ) * ((1 - (θ : ℂ)) * ((1 - 1 / q₀ : ℝ) : ℂ) +
          (θ : ℂ) * ((1 - 1 / q₁ : ℝ) : ℂ)) = 1 := by
        exact_mod_cast (show q' * ((1 - θ) * (1 - 1 / q₀) + θ * (1 - 1 / q₁)) = 1 by
          have h1 : (1 - θ) * (1 - 1 / q₀) + θ * (1 - 1 / q₁) = 1 - 1 / q := by rw [hqeq]; ring
          rw [h1]; dsimp only [q']; field_simp [hq_pos.ne', (sub_pos.2 hq).ne'])
      have hb_idC : (b' : ℂ) * ((1 - (θ : ℂ)) * ((1 - 1 / b₀ : ℝ) : ℂ) +
          (θ : ℂ) * ((1 - 1 / b₁ : ℝ) : ℂ)) = 1 := by
        exact_mod_cast (show b' * ((1 - θ) * (1 - 1 / b₀) + θ * (1 - 1 / b₁)) = 1 by
          have h1 : (1 - θ) * (1 - 1 / b₀) + θ * (1 - 1 / b₁) = 1 - 1 / b := by rw [hbeq]; ring
          rw [h1]; dsimp only [b']; field_simp [hb_pos.ne', (sub_pos.2 hb).ne'])
      dsimp only [βW]
      rw [mul_assoc (Real.log _ : ℂ), hq_idC, mul_one, mul_assoc (Real.log _ : ℂ), hb_idC, mul_one,
        Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Real.exp_log (hwn_pos_fin n hn).1, Real.exp_log (div_pos (hc n l) (hwn_pos_fin n hn).1)]
      norm_cast; exact mul_div_cancel₀ _ (hwn_pos_fin n hn).1.ne'
    have hf_eq_sum :
        f_act = ∑ A ∈ S_act.attach, ∑ k : Fin (rA A), (sA A k : ℂ) • atomRankOne A k := by
      apply Subtype.ext; apply SimpleFunc.ext; intro x
      rw [finiteRankSimpleFuncs_sum_apply, finiteRankSimpleFuncs_sum_apply]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [finiteRankSimpleFuncs_sum_apply, SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1]
      by_cases hx : x ∈ f.val ⁻¹' {A.val}
      · rw [Set.indicator_of_mem hx, SimpleFunc.const_apply, hA_svd A]
        exact Finset.sum_congr rfl fun k _ ↦ by
          change _ = (sA A k : ℂ) • (atomRankOne A k).val x
          rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1, Set.indicator_of_mem hx,
            SimpleFunc.const_apply]
      · rw [Set.indicator_of_notMem hx]; symm; exact Finset.sum_eq_zero fun k _ ↦ by
          change (sA A k : ℂ) • (atomRankOne A k).val x = 0
          rw [SimpleFunc.restrict_apply _ (hS_fin A.val A.property).1, Set.indicator_of_notMem hx,
            smul_zero]
    have hint_l (l : Fin (r n)) :
        IntegrableOn (fun y ↦ (c n l : ℂ) * ⟪u n l, T (((Lr⁻¹ : ℝ) : ℂ) • f_act) y (v n l)⟫_ℂ)
          (F n) μ₂ := by
      have hrew : (fun y ↦ (c n l : ℂ) * ⟪u n l, T (((Lr⁻¹ : ℝ) : ℂ) • f_act) y (v n l)⟫_ℂ) =
          fun y ↦ ∑ A ∈ S_act.attach, ∑ k : Fin (rA A),
            ((c n l : ℂ) * ((Lr⁻¹ : ℝ) : ℂ) * (sA A k : ℂ)) *
              ⟪u n l, T (atomRankOne A k) y (v n l)⟫_ℂ := by
        ext y; rw [hf_eq_sum]
        simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_apply, sum_apply,
          inner_smul_right, inner_sum, Finset.mul_sum, mul_assoc]
      rw [hrew]
      exact integrable_finsetSum _ fun A _ ↦ integrable_finsetSum _ fun k _ ↦
        (hInt_atom A k n l).const_mul _
    simp_rw [hβ_theta]; rw [integral_finsetSum _ fun l _ ↦ hint_l l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [map_smul, Pi.smul_apply, smul_apply, inner_smul_right, ← mul_assoc,
      mul_comm (c n l : ℂ), mul_assoc, integral_const_mul, hT_inner_eq n l]
  have hΦ_diff : Differentiable ℂ Φ :=
    Differentiable.fun_sum fun _ _ ↦ Differentiable.fun_sum fun _ _ ↦
      Differentiable.fun_sum fun _ _ ↦ Differentiable.fun_sum fun _ _ ↦ by
        dsimp only [βW, αF]; fun_prop
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hterm_bdd (n : Fin N) (l : Fin (r n)) (A : {A // A ∈ S_act}) (k : Fin (rA A)) :
        ∃ M ≥ 0, ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1,
          ‖βW n l z * αF A k z * ∫ y in F n, ⟪u n l, T (atomRankOne A k) y (v n l)⟫_ℂ ∂μ₂‖ ≤ M := by
      let u₀ : ℝ := Real.log (wn n) * q' * (1 - 1 / q₀) +
        Real.log (c n l / wn n) * b' * (1 - 1 / b₀) +
        Real.log (nA A / Lr) * (p / p₀) + Real.log (sA A k / nA A) * (a / a₀)
      let v₀ : ℝ := Real.log (wn n) * q' * (1 - 1 / q₁) +
        Real.log (c n l / wn n) * b' * (1 - 1 / b₁) +
        Real.log (nA A / Lr) * (p / p₁) + Real.log (sA A k / nA A) * (a / a₁)
      refine ⟨Real.exp (max u₀ v₀) * ‖∫ y in F n, ⟪u n l, T (atomRankOne A k) y (v n l)⟫_ℂ ∂μ₂‖,
        by positivity, fun z hz ↦ ?_⟩
      rw [norm_mul]; gcongr; rw [← Complex.exp_add, Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
      have hre_eq : ((Real.log (wn n) : ℂ) * (q' : ℂ) *
          ((1 - z) * ((1 - 1 / q₀ : ℝ) : ℂ) + z * ((1 - 1 / q₁ : ℝ) : ℂ)) +
        (Real.log (c n l / wn n) : ℂ) * (b' : ℂ) *
          ((1 - z) * ((1 - 1 / b₀ : ℝ) : ℂ) + z * ((1 - 1 / b₁ : ℝ) : ℂ)) +
        ((Real.log (nA A / Lr) : ℂ) * (p : ℂ) * ((1 - z) / (p₀ : ℂ) + z / (p₁ : ℂ)) +
        (Real.log (sA A k / nA A) : ℂ) * (a : ℂ) * ((1 - z) / (a₀ : ℂ) + z / (a₁ : ℂ)))).re =
        u₀ * (1 - z.re) + v₀ * z.re := by
        simp only [Complex.add_re, re_log_mul_affine_mul, re_log_mul_affine_div, u₀, v₀]; ring
      rw [hre_eq]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left u₀ v₀) (sub_nonneg.2 hz.2),
        mul_le_mul_of_nonneg_right (le_max_right u₀ v₀) hz.1]
    choose M _ hMb using hterm_bdd
    refine ⟨∑ n ∈ N_act, ∑ l : Fin (r n), ∑ A ∈ S_act.attach, ∑ k : Fin (rA A), M n l A k, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ ↦
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun A _ ↦
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ hMb n l A k z hz
  have hΦ_edge {z : ℂ} {p_e q_e a_e b_e C_e : ℝ}
      (hp_e : 1 ≤ p_e) (hq_e : 1 ≤ q_e) (ha_e : 1 ≤ a_e) (hb_e : 1 ≤ b_e) (hC_e : 0 ≤ C_e)
      (hTe : ∀ g : finiteRankSimpleFuncs μ₁ H,
        (∫⁻ y, (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T g y) ^ q_e ∂μ₂) ^ (1 / q_e) ≤
          ENNReal.ofReal C_e *
            (∫⁻ x, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge (g.val x) ^ p_e ∂μ₁) ^ (1 / p_e))
      (hreF : ∀ A : {A // A ∈ S_act}, ∀ k : Fin (rA A),
        ‖αF A k z‖ = (nA A / Lr) ^ (p / p_e) * (sA A k / nA A) ^ (a / a_e))
      (hreW : ∀ n ∈ N_act, ∀ l : Fin (r n),
        ‖βW n l z‖ = wn n ^ (q' * (1 - 1 / q_e)) * (c n l / wn n) ^ (b' * (1 - 1 / b_e))) :
      ‖Φ z‖ ≤ C_e := by
    have hq_e_pos : 0 < q_e := zero_lt_one.trans_le hq_e
    have hb_e_pos : 0 < b_e := zero_lt_one.trans_le hb_e
    have h1qe : 0 ≤ 1 - 1 / q_e := sub_nonneg.2 (div_le_one_of_le₀ hq_e hq_e_pos.le)
    have h1be : 0 ≤ 1 - 1 / b_e := sub_nonneg.2 (div_le_one_of_le₀ hb_e hb_e_pos.le)
    rw [← ENNReal.ofReal_le_ofReal_iff hC_e, ofReal_norm, hΦ_eq z]
    have hβ_lp (n : Fin N) (hn : n ∈ N_act) :
        (if 1 < b_e then
          (∑ l : Fin (r n), ‖βW n l z‖ₑ ^ (b_e / (b_e - 1))) ^ (1 / (b_e / (b_e - 1)))
        else Finset.univ.sup fun l : Fin (r n) ↦ ‖βW n l z‖ₑ) ≤
          ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e)) := by
      have hwn_pos : 0 < wn n := (hwn_pos_fin n hn).1
      have hwn_enn : ENNReal.ofReal (wn n) =
          (∑ l : Fin (r n), ENNReal.ofReal (c n l) ^ b') ^ (1 / b') :=
        ENNReal.ofReal_toReal (hwn_pos_fin n hn).2.ne
      by_cases hb1 : 1 < b_e
      · rw [ite_eq_left hb1]; set be' : ℝ := b_e / (b_e - 1)
        have hbe'_pos : 0 < be' := div_pos hb_e_pos (sub_pos.2 hb1)
        have hsum_eq : ∑ l : Fin (r n), ‖βW n l z‖ₑ ^ be' =
            (ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e))) ^ be' *
              ∑ l : Fin (r n), ENNReal.ofReal (c n l / wn n) ^ b' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← ofReal_norm, hreW n hn l, ENNReal.ofReal_mul (Real.rpow_nonneg hwn_pos.le _),
            ENNReal.mul_rpow_of_nonneg _ _ hbe'_pos.le,
            ← ENNReal.ofReal_rpow_of_nonneg hwn_pos.le (mul_nonneg hq'_pos.le h1qe),
            ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hc n l).le hwn_pos.le)
              (mul_nonneg hb'_pos.le h1be),
            ← ENNReal.rpow_mul (ENNReal.ofReal (c n l / wn n)),
            show b' * (1 - 1 / b_e) * be' = b' by
              dsimp only [be']; field_simp [hb_e_pos.ne', (sub_pos.2 hb1).ne']]
        have hsum_one : ∑ l : Fin (r n), ENNReal.ofReal (c n l / wn n) ^ b' = 1 := by
          have hpow := congrArg (· ^ b') hwn_enn
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hb'_pos.ne', ENNReal.rpow_one] at hpow
          have hterm (l : Fin (r n)) :
              ENNReal.ofReal (c n l / wn n) ^ b' =
                ENNReal.ofReal (c n l) ^ b' * (ENNReal.ofReal (wn n) ^ b')⁻¹ := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (hc n l).le,
              ENNReal.mul_rpow_of_nonneg _ _ hb'_pos.le, ENNReal.ofReal_inv_of_pos hwn_pos,
              ENNReal.inv_rpow]
          simp_rw [hterm, ← Finset.sum_mul, ← hpow]
          exact ENNReal.mul_inv_cancel
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hwn_pos) ENNReal.ofReal_ne_top).ne'
            (ENNReal.rpow_lt_top_of_nonneg hb'_pos.le ENNReal.ofReal_ne_top).ne
        rw [hsum_eq, hsum_one, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hbe'_pos.ne',
          ENNReal.rpow_one]
      · rw [ite_eq_right hb1]; have hbeq1 : b_e = 1 := le_antisymm (not_lt.1 hb1) hb_e
        refine Finset.sup_le fun l _ ↦ ?_
        rw [← ofReal_norm, hreW n hn l, hbeq1, div_one, sub_self, mul_zero, Real.rpow_zero,
          mul_one, ENNReal.ofReal_rpow_of_nonneg hwn_pos.le (mul_nonneg hq'_pos.le h1qe)]
    have hstep1 : ‖∑ n ∈ N_act, ∫ y in F n,
        (∑ l : Fin (r n), βW n l z * ⟪u n l, T (fz z) y (v n l)⟫_ℂ) ∂μ₂‖ₑ ≤
        ∑ n ∈ N_act, ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e)) *
          ∫⁻ y in F n, (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ∂μ₂ := by
      refine (eNorm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ ?_
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg
        (mul_nonneg hq'_pos.le h1qe) ENNReal.ofReal_ne_top).ne]
      exact lintegral_mono fun y ↦ (enorm_sum_mul_inner_le_schatten_mul_lp (T (fz z) y)
        (hu n) (hv n) (fun l ↦ βW n l z) hb_e).trans
        ((mul_le_mul_right (hβ_lp n hn) _).trans_eq (mul_comm _ _))
    have hstep2 : ∑ n ∈ N_act, ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e)) *
        ∫⁻ y in F n, (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ∂μ₂ ≤
        (∫⁻ y, (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ^ q_e ∂μ₂) ^
          (1 / q_e) := by
      have hwn_sum_le : ∑ n ∈ N_act, ENNReal.ofReal (wn n) ^ q' * μ₂ (F n) ≤ 1 := by
        have hpow := ENNReal.rpow_le_rpow hW_norm hq'_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one,
          ENNReal.one_rpow] at hpow
        exact (Finset.sum_congr rfl fun n hn ↦ by
          rw [ENNReal.ofReal_toReal (hwn_pos_fin n hn).2.ne]).trans_le
          ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hpow)
      have hdisj (g : M₂ → ℝ≥0∞) : ∑ n ∈ N_act, ∫⁻ y in F n, g y ∂μ₂ ≤ ∫⁻ y, g y ∂μ₂ := by
        rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ hFdisj hij) (fun n _ ↦ hFm n)]
        exact setLIntegral_le_lintegral _ _
      by_cases hq1 : 1 < q_e
      · set qe' : ℝ := q_e / (q_e - 1)
        have hqe'_pos : 0 < qe' := div_pos hq_e_pos (sub_pos.2 hq1)
        calc ∑ n ∈ N_act, ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e)) *
              ∫⁻ y in F n, (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ∂μ₂
            ≤ ∑ n ∈ N_act,
                (ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e)) * μ₂ (F n) ^ (1 / qe')) *
                (∫⁻ y in F n,
                  (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ^ q_e ∂μ₂) ^
                  (1 / q_e) := Finset.sum_le_sum fun n hn ↦
              (mul_le_mul_right (setLIntegral_le_rpow_mul_measure (Finset.mem_filter.1 hn).2.1
                (hFfin n) hq1 _) _).trans_eq (by ring)
          _ ≤ (∑ n ∈ N_act,
                (ENNReal.ofReal (wn n) ^ (q' * (1 - 1 / q_e)) * μ₂ (F n) ^ (1 / qe')) ^ qe') ^
                (1 / qe') *
              (∑ n ∈ N_act, ((∫⁻ y in F n,
                (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ^
                q_e ∂μ₂) ^ (1 / q_e)) ^ q_e) ^ (1 / q_e) :=
              ENNReal.inner_le_Lp_mul_Lq N_act _ _ (holderConjugate_div hq1)
          _ ≤ 1 * (∫⁻ y,
                (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T (fz z) y) ^ q_e ∂μ₂) ^
                (1 / q_e) := by
              gcongr
              · refine (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hqe'_pos.le)).trans_eq
                  (ENNReal.one_rpow _)
                refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le hwn_sum_le
                rw [ENNReal.mul_rpow_of_nonneg _ _ hqe'_pos.le, ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul, one_div_mul_cancel hqe'_pos.ne', ENNReal.rpow_one,
                  show q' * (1 - 1 / q_e) * qe' = q' by
                    dsimp only [qe']; field_simp [hq_e_pos.ne', (sub_pos.2 hq1).ne']]
              · simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_e_pos.ne', ENNReal.rpow_one]
                exact hdisj _
          _ = _ := one_mul _
      · have hqeq1 : q_e = 1 := le_antisymm (not_lt.1 hq1) hq_e; subst hqeq1
        simp only [div_one, sub_self, mul_zero, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
        exact hdisj _
    exact (hstep1.trans hstep2).trans
      ((hTe (fz z)).trans_eq (by rw [hfz_bound hp_e ha_e hreF, mul_one]))
  have hΦ_0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ C₀ := fun z hz ↦ by
    have hz0 : z.re = 0 := hz
    refine hΦ_edge hp₀ hq₀ ha₀ hb₀ hC₀ hT₀ (fun A k ↦ ?_) (fun n hn l ↦ ?_)
    · dsimp only [αF]; rw [Complex.norm_exp, Complex.add_re, re_log_mul_affine_div,
        re_log_mul_affine_div, hz0]
      simp only [sub_zero, zero_div, add_zero, Real.exp_add]
      rw [show p * (1 / p₀) = p / p₀ by ring, show a * (1 / a₀) = a / a₀ by ring,
        ← Real.rpow_def_of_pos (div_pos (hnA_pos A) hLr_pos),
        ← Real.rpow_def_of_pos (div_pos (hsA A k) (hnA_pos A))]
    · dsimp only [βW]; rw [Complex.norm_exp, Complex.add_re, re_log_mul_affine_mul,
        re_log_mul_affine_mul, hz0]
      simp only [sub_zero, one_mul, zero_mul, add_zero, Real.exp_add]
      rw [← Real.rpow_def_of_pos (hwn_pos_fin n hn).1,
        ← Real.rpow_def_of_pos (div_pos (hc n l) (hwn_pos_fin n hn).1)]
  have hΦ_1 : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ C₁ := fun z hz ↦ by
    have hz1 : z.re = 1 := hz
    refine hΦ_edge hp₁ hq₁ ha₁ hb₁ hC₁ hT₁ (fun A k ↦ ?_) (fun n hn l ↦ ?_)
    · dsimp only [αF]; rw [Complex.norm_exp, Complex.add_re, re_log_mul_affine_div,
        re_log_mul_affine_div, hz1]
      simp only [sub_self, zero_div, zero_add, Real.exp_add]
      rw [show p * (1 / p₁) = p / p₁ by ring, show a * (1 / a₁) = a / a₁ by ring,
        ← Real.rpow_def_of_pos (div_pos (hnA_pos A) hLr_pos),
        ← Real.rpow_def_of_pos (div_pos (hsA A k) (hnA_pos A))]
    · dsimp only [βW]; rw [Complex.norm_exp, Complex.add_re, re_log_mul_affine_mul,
        re_log_mul_affine_mul, hz1]
      simp only [sub_self, zero_mul, one_mul, zero_add, Real.exp_add]
      rw [← Real.rpow_def_of_pos (hwn_pos_fin n hn).1,
        ← Real.rpow_def_of_pos (div_pos (hc n l) (hwn_pos_fin n hn).1)]
  have hhad := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ (z := (θ : ℂ))
    (by simpa [HadamardThreeLines.verticalClosedStrip] using hθ) hΦ_diff.diffContOnCl hΦ_bdd
    hΦ_0 hΦ_1
  simp only [Complex.ofReal_re] at hhad
  rw [hΦ_theta, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hLr_pos.le),
    inv_mul_le_iff₀ hLr_pos, mul_comm Lr] at hhad
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hLf_lt_top.ne]
  exact (ENNReal.ofReal_le_ofReal hhad).trans_eq
    (ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC₀ _) (Real.rpow_nonneg hC₁ _)))

end SchattenPairingBound

end TauCeti
