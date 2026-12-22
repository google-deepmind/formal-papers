/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.NonnegativeScaling
public import TauCeti.Data.Matrix.Sinkhorn.Basic

/-!
# Entropic `I`-Projections, Marginal Normalizations, and Alternating Sinkhorn Steps

This module develops Csiszár's support maximality, Pythagorean identity, and diagonal-scaling
limit characterization for the `I`-projection onto `rowMarginSlice K a ∩ colMarginSlice K b`, row
and column marginal normalization operators (`Matrix.rowMargScale`, `Matrix.colMargScale`), the
Sinkhorn pair sequence (`Matrix.sinkhornColIter`, `Matrix.sinkhornPair`) and its bridge to
`Matrix.sinkhornPlan`, and variational characterizations of alternating KL minimization steps (with
the sharp zero-row-sum boundary) under standard Lean axioms.

## Main declarations

* `Matrix.eq_zero_of_isMinOn_relEntropy_inter`,
  `Matrix.relEntropy_eq_add_of_isMinOn_relEntropy_inter`,
  `Matrix.exists_unique_relEntropy_minOn_inter_and_pythagorean`,
  `Matrix.isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling`: `I`-projection support
  maximality, Pythagorean identity, and diagonal-scaling limit characterization.
* `Matrix.rowMargScale`, `Matrix.colMargScale`, `Matrix.sinkhornColIter`, `Matrix.sinkhornPair`,
  `Matrix.sinkhornPair_fst_eq_sinkhornPlan`: marginal normalizations and `Matrix.sinkhornPlan`
  bridge.
* `Matrix.isLeast_extRelEntropy_image_colMarginSlice`,
  `Matrix.isLeast_extRelEntropy_image_rowMarginSlice`,
  `Matrix.isLeast_extRelEntropy_image_rowMarginSlice_rowMargScale_iff`,
  `Matrix.extRelEntropy_rowMargScale_firstRow_fin_two`: alternating-step variational
  characterizations and `Fin 2` zero-row-sum boundary witness.

## References

* Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe, *Finding Hall Blockers by Matrix Scaling*,
  arXiv:2204.07425 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Topology

namespace Matrix

/-! ### Support maximality, Pythagorean identity, and limit characterization of `I`-projections -/

section IProjection
private lemma tendsto_sum_finset {α β : Type*} {s : Finset α} {f : α → β → ℝ} {l : Filter β}
    {g : α → ℝ} (h : ∀ a ∈ s, Filter.Tendsto (f a) l (𝓝 (g a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma tendsto_relEntropy_right_of_support {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : Matrix ι κ ℝ} {N_seq : ℕ → Matrix ι κ ℝ} (hsupp : ∀ i j, Q i j = 0 → P i j = 0)
    (htend : Filter.Tendsto N_seq Filter.atTop (𝓝 Q)) :
    Filter.Tendsto (fun n ↦ relEntropy P (N_seq n)) Filter.atTop (𝓝 (relEntropy P Q)) := by
  simp only [relEntropy_def]
  refine tendsto_sum_finset fun i _ ↦ tendsto_sum_finset fun j _ ↦ ?_
  by_cases hPij : P i j = 0
  · simp [hPij]
  · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((Real.continuousAt_log fun h0 ↦ hPij (hsupp i j h0)).tendsto.comp
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 htend i) j)))

private lemma support_and_relEntropy_le_of_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : Matrix ι κ ℝ} {M_seq N_seq : ℕ → Matrix ι κ ℝ} {L : ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hM0 : ∀ n i j, 0 ≤ M_seq n i j) (hN0 : ∀ n i j, 0 ≤ N_seq n i j)
    (hsupp : ∀ n i j, N_seq n i j = 0 → M_seq n i j = 0)
    (htendM : Filter.Tendsto M_seq Filter.atTop (𝓝 P))
    (htendN : Filter.Tendsto N_seq Filter.atTop (𝓝 Q))
    (htendL : Filter.Tendsto (fun n ↦ relEntropy (M_seq n) (N_seq n)) Filter.atTop (𝓝 L)) :
    (∀ i j, Q i j = 0 → P i j = 0) ∧ relEntropy P Q ≤ L := by
  have hle_of_lt : ∀ r : ℝ, (r : WithTop ℝ) < extRelEntropy P Q → r ≤ L := fun r hr ↦ by
    let S : Set (Matrix ι κ ℝ × Matrix ι κ ℝ) :=
      {PQ | (∀ i j, 0 ≤ PQ.1 i j) ∧ ∀ i j, 0 ≤ PQ.2 i j}
    have htendS : Filter.Tendsto (fun n ↦ (M_seq n, N_seq n)) Filter.atTop (𝓝[S] (P, Q)) :=
      tendsto_nhdsWithin_iff.2
        ⟨htendM.prodMk_nhds htendN, Filter.Eventually.of_forall fun n ↦ ⟨hM0 n, hN0 n⟩⟩
    have hev := htendS.eventually
      (lowerSemicontinuousOn_extRelEntropy (P, Q) ⟨hP0, hQ0⟩ (r : WithTop ℝ) hr)
    refine ge_of_tendsto htendL (hev.mono fun n hn ↦ ?_)
    change (r : WithTop ℝ) < extRelEntropy (M_seq n) (N_seq n) at hn
    rw [extRelEntropy_eq_relEntropy (hsupp n), WithTop.coe_lt_coe] at hn; exact hn.le
  have hne_top : extRelEntropy P Q ≠ ⊤ := fun htop ↦ by
    linarith [hle_of_lt (L + 1) (htop ▸ WithTop.coe_lt_top (L + 1))]
  have hQP : ∀ i j, Q i j = 0 → P i j = 0 := (extRelEntropy_ne_top_iff P Q).1 hne_top
  refine ⟨hQP, le_of_not_gt fun hgt ↦ ?_⟩
  rw [extRelEntropy_eq_relEntropy hQP] at hle_of_lt
  linarith [hle_of_lt ((L + relEntropy P Q) / 2) (WithTop.coe_lt_coe.2 (by linarith))]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K P Q : Matrix ι κ ℝ} {a u : ι → ℝ} {b v : κ → ℝ}

/-- Support maximality of the `I`-projection onto `rowMarginSlice K a ∩ colMarginSlice K b`. -/
theorem eq_zero_of_isMinOn_relEntropy_inter (hP : P ∈ rowMarginSlice K a ∩ colMarginSlice K b)
    (hmin : IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) P)
    (hQ : Q ∈ rowMarginSlice K a ∩ colMarginSlice K b) {i : ι} {j : κ} (hPij : P i j = 0) :
    Q i j = 0 := by
  obtain ⟨⟨hP0, _⟩, _⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hP
  obtain ⟨⟨hQ0, _⟩, _⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ
  by_contra hne
  exact (pos_of_isMinOn_relEntropy ((convex_rowMarginSlice K a).inter (convex_colMarginSlice K b))
    hP0 hQ0 hP hmin hQ ((hQ0 i j).lt_of_ne' hne)).ne' hPij

/-- Csiszár's Pythagorean identity `relEntropy Q K = relEntropy Q P + relEntropy P K`. -/
theorem relEntropy_eq_add_of_isMinOn_relEntropy_inter
    (hP : P ∈ rowMarginSlice K a ∩ colMarginSlice K b)
    (hmin : IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) P)
    (hQ : Q ∈ rowMarginSlice K a ∩ colMarginSlice K b) :
    relEntropy Q K = relEntropy Q P + relEntropy P K := by
  have hQP : ∀ i j, P i j = 0 → Q i j = 0 :=
    fun _ _ ↦ eq_zero_of_isMinOn_relEntropy_inter hP hmin hQ
  obtain ⟨⟨hP0, hPK⟩, hPm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hP
  obtain ⟨_, hQm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ
  rw [hasMarginals_def] at hPm hQm
  let D : Matrix ι κ ℝ := of fun i j ↦ Q i j - P i j
  have hD : HasMarginals D 0 0 := (hasMarginals_def _ _ _).2
    ⟨fun i ↦ by simp [D, Finset.sum_sub_distrib, hQm.1 i, hPm.1 i],
      fun j ↦ by simp [D, Finset.sum_sub_distrib, hQm.2 j, hPm.2 j]⟩
  have horth := sum_sum_mul_log_sub_log_eq_zero_of_relEntropy_minOn_support K hP0
    ((hasMarginals_def _ _ _).2 hPm)
    (fun M hM0 hMm hMP ↦ isMinOn_iff.1 hmin M (mem_rowMarginSlice_inter_colMarginSlice_iff.2
      ⟨⟨hM0, fun i j hk ↦ hMP i j (hPK i j hk)⟩, hMm⟩)) hD
    (fun i j h0 ↦ by simp [D, hQP i j h0, h0])
  have hident : relEntropy Q K - (relEntropy Q P + relEntropy P K) =
      ∑ i, ∑ j, D i j * (Real.log (P i j) - Real.log (K i j)) := by
    simp only [D, of_apply, relEntropy_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Existence, uniqueness, support maximality, and Pythagorean identity of the `I`-projection. -/
theorem exists_unique_relEntropy_minOn_inter_and_pythagorean
    (hne : (rowMarginSlice K a ∩ colMarginSlice K b).Nonempty) :
    ∃! P : Matrix ι κ ℝ, P ∈ rowMarginSlice K a ∩ colMarginSlice K b ∧
      (∀ Q ∈ rowMarginSlice K a ∩ colMarginSlice K b, relEntropy P K ≤ relEntropy Q K) ∧
      ∀ Q ∈ rowMarginSlice K a ∩ colMarginSlice K b,
        (∀ i j, P i j = 0 → Q i j = 0) ∧ relEntropy Q K = relEntropy Q P + relEntropy P K := by
  obtain ⟨P, ⟨hP, hmin⟩, huniq⟩ := exists_unique_relEntropy_minOn_inter hne
  exact ⟨P, ⟨hP, hmin, fun Q hQ ↦ ⟨fun _ _ ↦ eq_zero_of_isMinOn_relEntropy_inter hP
    (isMinOn_iff.2 hmin) hQ, relEntropy_eq_add_of_isMinOn_relEntropy_inter hP (isMinOn_iff.2 hmin)
    hQ⟩⟩, fun P' ⟨hP', hminP', _⟩ ↦ huniq P' ⟨hP', hminP'⟩⟩

/-- **Limit characterization of the `I`-projection.** Any entrywise limit `Q` in
`rowMarginSlice K a ∩ colMarginSlice K b` of positive diagonal scalings of `K` minimizes
`relEntropy · K` on that intersection and satisfies the Pythagorean identity. -/
theorem isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling {P_seq : ℕ → Matrix ι κ ℝ}
    (hscale : ∀ n, ∃ (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling (P_seq n) K u v)
    (htend : Filter.Tendsto P_seq Filter.atTop (𝓝 Q))
    (hQ : Q ∈ rowMarginSlice K a ∩ colMarginSlice K b) :
    IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) Q ∧
      ∀ P ∈ rowMarginSlice K a ∩ colMarginSlice K b,
        (∀ i j, Q i j = 0 → P i j = 0) ∧ relEntropy P K = relEntropy P Q + relEntropy Q K := by
  have hmin : IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) Q := by
    rw [isMinOn_iff]; intro P hP
    obtain ⟨hQcone, hQm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ
    obtain ⟨hPcone, hPm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hP
    let R_seq : ℕ → Matrix ι κ ℝ := fun n ↦ of fun i j ↦ |P_seq n i j|
    have hdiff : ∀ n,
        relEntropy P (R_seq n) = relEntropy Q (P_seq n) + (relEntropy P K - relEntropy Q K) := by
      intro n; obtain ⟨u, v, hu, hv, hPn⟩ := hscale n
      have hR_eq : relEntropy P (R_seq n) = relEntropy P (P_seq n) := by
        simp only [R_seq, relEntropy_def, of_apply, Real.log_abs]
      linarith [hPn.relEntropy_sub_relEntropy_of_hasMarginals hu hv hPcone hQcone hPm hQm]
    have htendQ : Filter.Tendsto (fun n ↦ relEntropy Q (P_seq n)) Filter.atTop (𝓝 0) := by
      simpa [relEntropy_self] using tendsto_relEntropy_right_of_support (fun _ _ h ↦ h) htend
    have htendPR : Filter.Tendsto (fun n ↦ relEntropy P (R_seq n)) Filter.atTop
        (𝓝 (relEntropy P K - relEntropy Q K)) := by
      simpa [zero_add] using (htendQ.add_const (relEntropy P K - relEntropy Q K)).congr
        fun n ↦ (hdiff n).symm
    have htendR : Filter.Tendsto R_seq Filter.atTop (𝓝 Q) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
        have hij := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 htend i) j).abs
        rwa [abs_of_nonneg (hQcone.1 i j)] at hij
    have hRsupp : ∀ n i j, R_seq n i j = 0 → P i j = 0 := fun n i j h0 ↦ by
      obtain ⟨u, v, hu, hv, hPn⟩ := hscale n
      simp only [R_seq, of_apply, abs_eq_zero, (isDiagonalScaling_def _ _ _ _).1 hPn i j,
        mul_eq_zero, (hu i).ne', (hv j).ne', false_or, or_false] at h0
      exact hPcone.2 i j h0
    obtain ⟨hQP, hPQ_le⟩ := support_and_relEntropy_le_of_tendsto hPcone.1 hQcone.1
      (fun _ ↦ hPcone.1) (fun _ _ _ ↦ abs_nonneg _) hRsupp tendsto_const_nhds htendR htendPR
    have hmass : ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j := by rw [hPm.sum_sum_eq, hQm.sum_sum_eq]
    linarith [relEntropy_nonneg_of_nonneg hPcone.1 hQcone.1 hQP hmass]
  exact ⟨hmin, fun P hP ↦ ⟨fun _ _ ↦ eq_zero_of_isMinOn_relEntropy_inter hQ hmin hP,
    relEntropy_eq_add_of_isMinOn_relEntropy_inter hQ hmin hP⟩⟩

/-- Any limit `Q ∈ rowMarginSlice K a ∩ colMarginSlice K b` of positive diagonal scalings of `K`
coincides with any `I`-projection `P` minimizing `relEntropy · K` on that slice intersection. -/
theorem eq_of_isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling {P_seq : ℕ → Matrix ι κ ℝ}
    (hscale : ∀ n, ∃ (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling (P_seq n) K u v)
    (htend : Filter.Tendsto P_seq Filter.atTop (𝓝 Q))
    (hQ : Q ∈ rowMarginSlice K a ∩ colMarginSlice K b)
    (hP : P ∈ rowMarginSlice K a ∩ colMarginSlice K b)
    (hmin : IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) P) :
    Q = P := by
  obtain ⟨_, _, huniq⟩ := exists_unique_relEntropy_minOn_inter ⟨Q, hQ⟩
  have hQmin := (isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling hscale htend hQ).1
  exact (huniq Q ⟨hQ, isMinOn_iff.1 hQmin⟩).trans (huniq P ⟨hP, isMinOn_iff.1 hmin⟩).symm

/-- Every exact `(a, b)`-scaling `P` of a nonnegative matrix `K` lies in
`rowMarginSlice K a ∩ colMarginSlice K b` and minimizes `relEntropy · K` on that intersection. -/
theorem IsDiagonalScaling.isMinOn_relEntropy_inter_of_nonneg (hP : IsDiagonalScaling P K u v)
    (hK : ∀ i j, 0 ≤ K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hPm : HasMarginals P a b) :
    P ∈ rowMarginSlice K a ∩ colMarginSlice K b ∧
      IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) P := by
  have hP_mem : P ∈ rowMarginSlice K a ∩ colMarginSlice K b :=
    mem_rowMarginSlice_inter_colMarginSlice_iff.2 ⟨⟨fun i j ↦ by
      rw [(isDiagonalScaling_def _ _ _ _).1 hP i j]
      exact mul_nonneg (mul_nonneg (hu i).le (hK i j)) (hv j).le,
      fun i j hk ↦ by rw [(isDiagonalScaling_def _ _ _ _).1 hP i j, hk, mul_zero, zero_mul]⟩, hPm⟩
  exact ⟨hP_mem, (isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling
    (fun _ ↦ ⟨u, v, hu, hv, hP⟩) tendsto_const_nhds hP_mem).1⟩

/-- If `K ≥ 0` admits an exact `(a, b)`-scaling `P` and a sequence of positive diagonal scalings of
`K` converges to `Q ∈ rowMarginSlice K a ∩ colMarginSlice K b`, then `Q = P`. -/
theorem IsDiagonalScaling.eq_of_tendsto_isDiagonalScaling {P_seq : ℕ → Matrix ι κ ℝ}
    (hP : IsDiagonalScaling P K u v) (hK : ∀ i j, 0 ≤ K i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hPm : HasMarginals P a b)
    (hscale : ∀ n, ∃ (u' : ι → ℝ) (v' : κ → ℝ),
      (∀ i, 0 < u' i) ∧ (∀ j, 0 < v' j) ∧ IsDiagonalScaling (P_seq n) K u' v')
    (htend : Filter.Tendsto P_seq Filter.atTop (𝓝 Q))
    (hQ : Q ∈ rowMarginSlice K a ∩ colMarginSlice K b) : Q = P :=
  have ⟨hP_mem, hP_min⟩ := hP.isMinOn_relEntropy_inter_of_nonneg hK hu hv hPm
  eq_of_isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling hscale htend hQ hP_mem hP_min
end IProjection

/-! ### Row normalization, column normalization, and the Sinkhorn pair sequence -/

section RowScale

variable {ι κ : Type*} [Fintype κ]

/-- Row normalization operator scaling row `i` of `N` to sum `a i` when `∑ j', N i j' ≠ 0`, and
setting row `i` to `0` when `∑ j', N i j' = 0`. -/
noncomputable def rowMargScale (a : ι → ℝ) (N : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  of fun i j ↦ if ∑ j', N i j' = 0 then 0 else (a i / ∑ j', N i j') * N i j

/-- Definitional unfolding of `Matrix.rowMargScale`. -/
theorem rowMargScale_def (a : ι → ℝ) (N : Matrix ι κ ℝ) :
    rowMargScale a N =
      of fun i j ↦ if ∑ j', N i j' = 0 then 0 else (a i / ∑ j', N i j') * N i j := rfl

@[simp, grind =] theorem rowMargScale_apply (a : ι → ℝ) (N : Matrix ι κ ℝ) (i : ι) (j : κ) :
    rowMargScale a N i j = if ∑ j', N i j' = 0 then 0 else (a i / ∑ j', N i j') * N i j := rfl

/-- Evaluation of `rowMargScale a N` on a row with nonzero sum. -/
theorem rowMargScale_apply_of_sum_ne_zero {a : ι → ℝ} {N : Matrix ι κ ℝ} {i : ι}
    (h : ∑ j', N i j' ≠ 0) (j : κ) : rowMargScale a N i j = (a i / ∑ j', N i j') * N i j := by
  rw [rowMargScale_apply, ite_eq_right_iff.2 fun h' ↦ absurd h' h]

/-- Evaluation of `rowMargScale a N` on a row with zero sum. -/
theorem rowMargScale_apply_of_sum_eq_zero {a : ι → ℝ} {N : Matrix ι κ ℝ} {i : ι}
    (h : ∑ j', N i j' = 0) (j : κ) : rowMargScale a N i j = 0 := by
  rw [rowMargScale_apply, ite_eq_left_iff.2 fun h' ↦ absurd h h']

/-- Whenever row `i` of `N` has nonzero sum, row `i` of `rowMargScale a N` sums to `a i`. -/
theorem sum_rowMargScale_eq {a : ι → ℝ} {N : Matrix ι κ ℝ} {i : ι} (h : ∑ j', N i j' ≠ 0) :
    ∑ j, rowMargScale a N i j = a i := by
  simp_rw [rowMargScale_apply_of_sum_ne_zero h, ← Finset.mul_sum]; exact div_mul_cancel₀ (a i) h

/-- `rowMargScale a N` preserves membership in `supportCone K` whenever `a ≥ 0`. -/
theorem rowMargScale_mem_supportCone {K N : Matrix ι κ ℝ} {a : ι → ℝ}
    (hN : N ∈ supportCone K) (ha : ∀ i, 0 ≤ a i) : rowMargScale a N ∈ supportCone K := by
  obtain ⟨hN0, hNK⟩ := mem_supportCone_iff.1 hN
  refine mem_supportCone_iff.2 ⟨fun i j ↦ ?_, fun i j hK ↦ ?_⟩
  · rw [rowMargScale_apply]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (ha i) (Finset.sum_nonneg fun j' _ ↦ hN0 i j')) (hN0 i j)
  · rw [rowMargScale_apply, hNK i j hK, mul_zero, ite_self]

/-- When `N ∈ supportCone K`, `a ≥ 0`, and all row sums are positive, `rowMargScale a N` lies in
`rowMarginSlice K a`. -/
theorem rowMargScale_mem_rowMarginSlice {K N : Matrix ι κ ℝ} {a : ι → ℝ}
    (hN : N ∈ supportCone K) (ha : ∀ i, 0 ≤ a i) (hpos : ∀ i, 0 < ∑ j, N i j) :
    rowMargScale a N ∈ rowMarginSlice K a :=
  mem_rowMarginSlice_iff.2
    ⟨rowMargScale_mem_supportCone hN ha, fun i ↦ sum_rowMargScale_eq (hpos i).ne'⟩
end RowScale

section ColScale

variable {ι κ : Type*} [Fintype ι]

/-- Column normalization operator scaling column `j` of `M` to sum `b j` when `∑ i', M i' j ≠ 0`,
and setting column `j` to `0` when `∑ i', M i' j = 0`. -/
noncomputable def colMargScale (b : κ → ℝ) (M : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  of fun i j ↦ if ∑ i', M i' j = 0 then 0 else (b j / ∑ i', M i' j) * M i j

/-- Definitional unfolding of `Matrix.colMargScale`. -/
theorem colMargScale_def (b : κ → ℝ) (M : Matrix ι κ ℝ) :
    colMargScale b M =
      of fun i j ↦ if ∑ i', M i' j = 0 then 0 else (b j / ∑ i', M i' j) * M i j := rfl

@[simp, grind =] theorem colMargScale_apply (b : κ → ℝ) (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    colMargScale b M i j = if ∑ i', M i' j = 0 then 0 else (b j / ∑ i', M i' j) * M i j := rfl

/-- Evaluation of `colMargScale b M` on a column with nonzero sum. -/
theorem colMargScale_apply_of_sum_ne_zero {b : κ → ℝ} {M : Matrix ι κ ℝ} {j : κ}
    (h : ∑ i', M i' j ≠ 0) (i : ι) : colMargScale b M i j = (b j / ∑ i', M i' j) * M i j := by
  rw [colMargScale_apply, ite_eq_right_iff.2 fun h' ↦ absurd h' h]

/-- Evaluation of `colMargScale b M` on a column with zero sum. -/
theorem colMargScale_apply_of_sum_eq_zero {b : κ → ℝ} {M : Matrix ι κ ℝ} {j : κ}
    (h : ∑ i', M i' j = 0) (i : ι) : colMargScale b M i j = 0 := by
  rw [colMargScale_apply, ite_eq_left_iff.2 fun h' ↦ absurd h h']

/-- Whenever column `j` of `M` has nonzero sum, column `j` of `colMargScale b M` sums to `b j`. -/
theorem sum_colMargScale_eq {b : κ → ℝ} {M : Matrix ι κ ℝ} {j : κ} (h : ∑ i', M i' j ≠ 0) :
    ∑ i, colMargScale b M i j = b j := by
  simp_rw [colMargScale_apply_of_sum_ne_zero h, ← Finset.mul_sum]; exact div_mul_cancel₀ (b j) h

/-- `colMargScale b M` preserves membership in `supportCone K` whenever `b ≥ 0`. -/
theorem colMargScale_mem_supportCone {K M : Matrix ι κ ℝ} {b : κ → ℝ}
    (hM : M ∈ supportCone K) (hb : ∀ j, 0 ≤ b j) : colMargScale b M ∈ supportCone K := by
  have h := rowMargScale_mem_supportCone (K := Kᵀ) (N := Mᵀ) (mem_supportCone_iff.2
    ⟨fun j i ↦ (mem_supportCone_iff.1 hM).1 i j, fun j i hk ↦ (mem_supportCone_iff.1 hM).2 i j hk⟩)
    hb
  exact mem_supportCone_iff.2 ⟨fun i j ↦ (mem_supportCone_iff.1 h).1 j i,
    fun i j hk ↦ (mem_supportCone_iff.1 h).2 j i hk⟩

/-- When `M ∈ supportCone K`, `b ≥ 0`, and all column sums are positive, `colMargScale b M` lies in
`colMarginSlice K b`. -/
theorem colMargScale_mem_colMarginSlice {K M : Matrix ι κ ℝ} {b : κ → ℝ}
    (hM : M ∈ supportCone K) (hb : ∀ j, 0 ≤ b j) (hpos : ∀ j, 0 < ∑ i, M i j) :
    colMargScale b M ∈ colMarginSlice K b :=
  mem_colMarginSlice_iff.2
    ⟨colMargScale_mem_supportCone hM hb, fun j ↦ sum_colMargScale_eq (hpos j).ne'⟩
end ColScale

section SinkhornPair
private lemma sum_mul_pos_of_sum_pos {α : Type*} [Fintype α] {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf_pos : 0 < ∑ x, f x) (hg : ∀ x, 0 < g x) : 0 < ∑ x, f x * g x := by
  have ⟨x₀, hx₀⟩ : ∃ x, 0 < f x := by
    by_contra! h; exact hf_pos.not_ge (Finset.sum_nonpos fun x _ ↦ h x)
  exact lt_of_lt_of_le (mul_pos hx₀ (hg x₀))
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hf x) (hg x).le) (Finset.mem_univ x₀))

private lemma rowMargScale_eq_of_isDiagonalScaling {ι κ : Type*} [Fintype κ]
    {K N : Matrix ι κ ℝ} {a u : ι → ℝ} {v : κ → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hN : IsDiagonalScaling N K u v) (i : ι) (j : κ) :
    rowMargScale a N i j = K.sinkhornUpdate a v i * K i j * v j := by
  have hS : 0 < ∑ j', K i j' * v j' := sum_mul_pos_of_sum_pos (hK i) (hK_row i) hv
  have hrow : ∑ j', N i j' = u i * ∑ j', K i j' * v j' := by
    simp_rw [(isDiagonalScaling_def _ _ _ _).1 hN i, mul_assoc, ← Finset.mul_sum]
  rw [rowMargScale_apply_of_sum_ne_zero (hrow ▸ mul_ne_zero (hu i).ne' hS.ne'), hrow,
    (isDiagonalScaling_def _ _ _ _).1 hN i j, sinkhornUpdate_apply, mulVec_apply_eq_sum]
  calc (a i / (u i * ∑ j', K i j' * v j')) * (u i * K i j * v j)
      = ((a i * u i) / ((∑ j', K i j' * v j') * u i)) * K i j * v j := by ring
    _ = (a i / ∑ j', K i j' * v j') * K i j * v j := by rw [mul_div_mul_right _ _ (hu i).ne']

private lemma colMargScale_eq_of_isDiagonalScaling {ι κ : Type*} [Fintype ι]
    {K M : Matrix ι κ ℝ} {b v : κ → ℝ} {u : ι → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hK_col : ∀ j, 0 < ∑ i, K i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hM : IsDiagonalScaling M K u v) (i : ι) (j : κ) :
    colMargScale b M i j = u i * K i j * Kᵀ.sinkhornUpdate b u j := by
  have h := rowMargScale_eq_of_isDiagonalScaling (K := Kᵀ) (N := Mᵀ) (a := b)
    (fun j' i' ↦ hK i' j') hK_col hv hu hM.transpose j i
  change colMargScale b M i j = Kᵀ.sinkhornUpdate b u j * K i j * u i at h; linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K M : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}

/-- Column-normalized Sinkhorn iterate sequence `N_k` defined recursively by
`N_0 = colMargScale b K`
and `N_{k+1} = colMargScale b (rowMargScale a N_k)`. -/
noncomputable def sinkhornColIter (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ℕ → Matrix ι κ ℝ
  | 0 => colMargScale b K
  | k + 1 => colMargScale b (rowMargScale a (sinkhornColIter K a b k))

/-- Definitional recursion characterization of `Matrix.sinkhornColIter`. -/
theorem sinkhornColIter_def (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    sinkhornColIter K a b =
      Nat.rec (colMargScale b K) (fun _ N ↦ colMargScale b (rowMargScale a N)) := by
  funext k; induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun N ↦ colMargScale b (rowMargScale a N)) ih

@[simp, grind =] theorem sinkhornColIter_zero (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    sinkhornColIter K a b 0 = colMargScale b K := rfl

@[simp, grind =] theorem sinkhornColIter_succ (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    sinkhornColIter K a b (k + 1) = colMargScale b (rowMargScale a (sinkhornColIter K a b k)) := rfl

/-- Sinkhorn pair sequence `(M_k, N_k) = (rowMargScale a N_k, N_k)` generated by alternating row and
column normalizations of `K` toward `(a, b)`. -/
noncomputable def sinkhornPair (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    Matrix ι κ ℝ × Matrix ι κ ℝ :=
  (rowMargScale a (sinkhornColIter K a b k), sinkhornColIter K a b k)

/-- Definitional unfolding of `Matrix.sinkhornPair`. -/
theorem sinkhornPair_def (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    sinkhornPair K a b k =
      (rowMargScale a (sinkhornColIter K a b k), sinkhornColIter K a b k) := rfl

/-- Second component of `sinkhornPair K a b k` as `sinkhornColIter K a b k`. -/
theorem sinkhornPair_snd (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    (sinkhornPair K a b k).2 = sinkhornColIter K a b k := rfl

@[simp] theorem sinkhornPair_zero_snd (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (sinkhornPair K a b 0).2 = colMargScale b K := rfl

@[simp] theorem sinkhornPair_fst (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    (sinkhornPair K a b k).1 = rowMargScale a (sinkhornPair K a b k).2 := rfl

@[simp] theorem sinkhornPair_succ_snd (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    (sinkhornPair K a b (k + 1)).2 = colMargScale b (sinkhornPair K a b k).1 := rfl

/-! ### Sinkhorn invariants and bridge to `Matrix.sinkhornPlan` -/
private lemma sinkhornStep_iterate_one_pos_and_update_pos (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    (∀ i, 0 < (K.sinkhornStep a b)^[k] 1 i) ∧
      ∀ j, 0 < Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[k] 1) j := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ zero_lt_one, fun j ↦ ?_⟩
    rw [Function.iterate_zero_apply, sinkhornUpdate_apply, mulVec_apply_eq_sum]
    simpa using div_pos (hb j) (hK_col j)
  | succ k ih =>
    have hu_succ : ∀ i, 0 < (K.sinkhornStep a b)^[k + 1] 1 i := fun i ↦ by
      rw [Function.iterate_succ_apply', sinkhornStep_def, sinkhornUpdate_apply, mulVec_apply_eq_sum]
      exact div_pos (ha i) (sum_mul_pos_of_sum_pos (hK i) (hK_row i) ih.2)
    refine ⟨hu_succ, fun j ↦ ?_⟩
    rw [sinkhornUpdate_apply, mulVec_apply_eq_sum]
    exact div_pos (hb j) (sum_mul_pos_of_sum_pos (fun i ↦ hK i j) (hK_col j) hu_succ)

private lemma isDiagonalScaling_sinkhornPair_snd_iterate (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    IsDiagonalScaling (sinkhornPair K a b k).2 K ((K.sinkhornStep a b)^[k] 1)
      (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[k] 1)) := by
  induction k with
  | zero =>
    refine (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ?_
    rw [sinkhornPair_zero_snd, colMargScale_apply_of_sum_ne_zero (hK_col j).ne',
      Function.iterate_zero_apply, Pi.one_apply, one_mul, sinkhornUpdate_apply, mulVec_apply_eq_sum]
    simp only [transpose_apply, Pi.one_apply, mul_one]; ring
  | succ k ih =>
    obtain ⟨huk, hvk⟩ := sinkhornStep_iterate_one_pos_and_update_pos hK hK_row hK_col ha hb k
    obtain ⟨huk1, _⟩ := sinkhornStep_iterate_one_pos_and_update_pos hK hK_row hK_col ha hb (k + 1)
    have hMk : IsDiagonalScaling (sinkhornPair K a b k).1 K ((K.sinkhornStep a b)^[k + 1] 1)
        (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[k] 1)) :=
      (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
        rw [sinkhornPair_fst, rowMargScale_eq_of_isDiagonalScaling hK hK_row huk hvk ih,
          Function.iterate_succ_apply', sinkhornStep_def]
    exact (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
      rw [sinkhornPair_succ_snd, colMargScale_eq_of_isDiagonalScaling hK hK_col huk1 hvk hMk]

/-- **Bridge to `Matrix.sinkhornPlan`.** -/
theorem sinkhornPair_fst_eq_sinkhornPlan (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) :
    (sinkhornPair K a b k).1 = K.sinkhornPlan a b ((K.sinkhornStep a b)^[k] 1) := by
  obtain ⟨huk, hvk⟩ := sinkhornStep_iterate_one_pos_and_update_pos hK hK_row hK_col ha hb k
  ext i j; rw [sinkhornPair_fst, rowMargScale_eq_of_isDiagonalScaling hK hK_row huk hvk
    (isDiagonalScaling_sinkhornPair_snd_iterate hK hK_row hK_col ha hb k),
    sinkhornPlan_apply, sinkhornStep_def]

/-- Every row-normalized iterate `(sinkhornPair K a b k).1` is a positive diagonal scaling. -/
theorem exists_isDiagonalScaling_sinkhornPair_fst (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling (sinkhornPair K a b k).1 K u v := by
  obtain ⟨_, hvk⟩ := sinkhornStep_iterate_one_pos_and_update_pos hK hK_row hK_col ha hb k
  obtain ⟨huk1, _⟩ := sinkhornStep_iterate_one_pos_and_update_pos hK hK_row hK_col ha hb (k + 1)
  refine ⟨(K.sinkhornStep a b)^[k + 1] 1, Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[k] 1),
    huk1, hvk, ?_⟩
  rw [sinkhornPair_fst_eq_sinkhornPlan hK hK_row hK_col ha hb k, Function.iterate_succ_apply']
  exact isDiagonalScaling_sinkhornPlan K a b _

/-- Every column-normalized iterate `(sinkhornPair K a b k).2` is a positive diagonal scaling. -/
theorem exists_isDiagonalScaling_sinkhornPair_snd (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling (sinkhornPair K a b k).2 K u v := by
  obtain ⟨huk, hvk⟩ := sinkhornStep_iterate_one_pos_and_update_pos hK hK_row hK_col ha hb k
  exact ⟨(K.sinkhornStep a b)^[k] 1, Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[k] 1), huk, hvk,
    isDiagonalScaling_sinkhornPair_snd_iterate hK hK_row hK_col ha hb k⟩

/-- Support invariance of `(sinkhornPair K a b k).1`. -/
theorem sinkhornPair_fst_eq_zero_iff (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (k : ℕ) (i : ι) (j : κ) : (sinkhornPair K a b k).1 i j = 0 ↔ K i j = 0 := by
  obtain ⟨u, v, hu, hv, hMk⟩ := exists_isDiagonalScaling_sinkhornPair_fst hK hK_row hK_col ha hb k
  rw [(isDiagonalScaling_def _ _ _ _).1 hMk i j]; simp [(hu i).ne', (hv j).ne']

/-- Support invariance of `(sinkhornPair K a b k).2`. -/
theorem sinkhornPair_snd_eq_zero_iff (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (k : ℕ) (i : ι) (j : κ) : (sinkhornPair K a b k).2 i j = 0 ↔ K i j = 0 := by
  obtain ⟨u, v, hu, hv, hNk⟩ := exists_isDiagonalScaling_sinkhornPair_snd hK hK_row hK_col ha hb k
  rw [(isDiagonalScaling_def _ _ _ _).1 hNk i j]; simp [(hu i).ne', (hv j).ne']

/-- Row sums of `(sinkhornPair K a b k).2` are strictly positive. -/
theorem sum_sinkhornPair_snd_row_pos (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) (i : ι) :
    0 < ∑ j, (sinkhornPair K a b k).2 i j := by
  obtain ⟨u, v, hu, hv, hNk⟩ := exists_isDiagonalScaling_sinkhornPair_snd hK hK_row hK_col ha hb k
  simp_rw [(isDiagonalScaling_def _ _ _ _).1 hNk i, mul_assoc, ← Finset.mul_sum]
  exact mul_pos (hu i) (sum_mul_pos_of_sum_pos (hK i) (hK_row i) hv)

/-- Column sums of `(sinkhornPair K a b k).1` are strictly positive. -/
theorem sum_sinkhornPair_fst_col_pos (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) (j : κ) :
    0 < ∑ i, (sinkhornPair K a b k).1 i j := by
  obtain ⟨u, v, hu, hv, hMk⟩ := exists_isDiagonalScaling_sinkhornPair_fst hK hK_row hK_col ha hb k
  have hcol : ∑ i, (sinkhornPair K a b k).1 i j = (∑ i, K i j * u i) * v j := by
    simp_rw [(isDiagonalScaling_def _ _ _ _).1 hMk _ j, ← Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcol]; exact mul_pos (sum_mul_pos_of_sum_pos (fun i ↦ hK i j) (hK_col j) hu) (hv j)

/-- `(sinkhornPair K a b k).2` belongs to `colMarginSlice K b`. -/
theorem sinkhornPair_snd_mem_colMarginSlice (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) :
    (sinkhornPair K a b k).2 ∈ colMarginSlice K b := by
  cases k with
  | zero =>
    exact colMargScale_mem_colMarginSlice (mem_supportCone_iff.2 ⟨hK, fun _ _ h ↦ h⟩)
      (fun j ↦ (hb j).le) hK_col
  | succ k =>
    rw [sinkhornPair_succ_snd]
    obtain ⟨u, v, hu, hv, hMk⟩ := exists_isDiagonalScaling_sinkhornPair_fst hK hK_row hK_col ha hb k
    refine colMargScale_mem_colMarginSlice (mem_supportCone_iff.2 ⟨fun i j ↦ ?_,
      fun i j hk ↦ (sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k i j).2 hk⟩)
      (fun j ↦ (hb j).le) (sum_sinkhornPair_fst_col_pos hK hK_row hK_col ha hb k)
    rw [(isDiagonalScaling_def _ _ _ _).1 hMk i j]
    exact mul_nonneg (mul_nonneg (hu i).le (hK i j)) (hv j).le

/-- `(sinkhornPair K a b k).1` belongs to `rowMarginSlice K a`. -/
theorem sinkhornPair_fst_mem_rowMarginSlice (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) :
    (sinkhornPair K a b k).1 ∈ rowMarginSlice K a :=
  rowMargScale_mem_rowMarginSlice
    (mem_colMarginSlice_iff.1 (sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb k)).1
    (fun i ↦ (ha i).le) (sum_sinkhornPair_snd_row_pos hK hK_row hK_col ha hb k)

/-- Row sums of `(sinkhornPair K a b k).1` equal `a`. -/
theorem sum_sinkhornPair_fst_row (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) (i : ι) :
    ∑ j, (sinkhornPair K a b k).1 i j = a i :=
  (mem_rowMarginSlice_iff.1 (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k)).2 i

/-- Column sums of `(sinkhornPair K a b k).2` equal `b`. -/
theorem sum_sinkhornPair_snd_col (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) (j : κ) :
    ∑ i, (sinkhornPair K a b k).2 i j = b j :=
  (mem_colMarginSlice_iff.1 (sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb k)).2 j

private lemma extRelEntropy_sinkhornPair_fst_snd_eq (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k m : ℕ) :
    extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b m).2 =
      ↑(relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b m).2) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k
    i j).2 ((sinkhornPair_snd_eq_zero_iff hK hK_row hK_col ha hb m i j).1 h0)

private lemma extRelEntropy_of_rowMarginSlice_fst_eq (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    extRelEntropy M (sinkhornPair K a b k).1 = ↑(relEntropy M (sinkhornPair K a b k).1) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hM).1).2
    i j ((sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k i j).1 h0)

private lemma extRelEntropy_of_rowMarginSlice_snd_eq (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    extRelEntropy M (sinkhornPair K a b k).2 = ↑(relEntropy M (sinkhornPair K a b k).2) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hM).1).2
    i j ((sinkhornPair_snd_eq_zero_iff hK hK_row hK_col ha hb k i j).1 h0)
end SinkhornPair

/-! ### Variational characterization of alternating steps and zero-row-sum boundary -/

section AlternatingProjection
private lemma eq_zero_of_colMargScale_eq_zero {ι κ : Type*} [Fintype ι] {M : Matrix ι κ ℝ}
    {b : κ → ℝ} (hM0 : ∀ i j, 0 ≤ M i j) (hb : ∀ j, 0 < b j) {i : ι} {j : κ}
    (hz : colMargScale b M i j = 0) : M i j = 0 := by
  by_cases hsum : ∑ i', M i' j = 0
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hM0 i' j).1 hsum i (Finset.mem_univ i)
  · rw [colMargScale_apply_of_sum_ne_zero hsum] at hz
    exact (mul_eq_zero.1 hz).resolve_left
      (div_pos (hb j) ((Finset.sum_nonneg fun i' _ ↦ hM0 i' j).lt_of_ne' hsum)).ne'

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K M N : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}

/-- Unconditional column-scaling divergence identity: for every `M ∈ supportCone K` and `b > 0`,
`extRelEntropy M (colMargScale b M) = klDivWithTop (fun j ↦ ∑ i, M i j) b`. -/
theorem extRelEntropy_colMargScale_eq_klDivWithTop (hM : M ∈ supportCone K) (hb : ∀ j, 0 < b j) :
    extRelEntropy M (colMargScale b M) = InformationTheory.klDivWithTop (fun j ↦ ∑ i, M i j) b := by
  obtain ⟨hM0, _⟩ := mem_supportCone_iff.1 hM
  have hsupp : ∀ i j, colMargScale b M i j = 0 → M i j = 0 :=
    fun _ _ ↦ eq_zero_of_colMargScale_eq_zero hM0 hb
  rw [extRelEntropy_eq_relEntropy hsupp,
    InformationTheory.klDivWithTop_eq_coe_sum_sub (fun j hj ↦ absurd hj (hb j).ne'),
    WithTop.coe_inj, relEntropy_def,
    Finset.sum_comm (f := fun i j ↦
      M i j * Real.log (M i j) - M i j * Real.log (colMargScale b M i j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hsum : ∑ i, M i j = 0
  · simp [(Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hM0 i' j).1 hsum _ (Finset.mem_univ _)]
  · have hpos : 0 < ∑ i, M i j := (Finset.sum_nonneg fun i' _ ↦ hM0 i' j).lt_of_ne' hsum
    have hcell : ∀ i, M i j * Real.log (M i j) - M i j * Real.log (colMargScale b M i j) =
        M i j * (Real.log (∑ i', M i' j) - Real.log (b j)) := fun i ↦ by
      by_cases hMij : M i j = 0
      · simp [hMij]
      · rw [colMargScale_apply_of_sum_ne_zero hsum,
          Real.log_mul (div_pos (hb j) hpos).ne' hMij, Real.log_div (hb j).ne' hsum]; ring
    simp_rw [hcell, ← Finset.sum_mul]; ring

/-- Unconditional variational characterization of column normalization over `colMarginSlice K b`. -/
theorem isLeast_extRelEntropy_image_colMarginSlice (hK : ∀ i j, 0 ≤ K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (hb : ∀ j, 0 < b j) (hM : M ∈ supportCone K) :
    IsLeast ((fun N ↦ extRelEntropy M N) '' colMarginSlice K b)
      (extRelEntropy M (colMargScale b M)) := by
  obtain ⟨hM0, _⟩ := mem_supportCone_iff.1 hM
  let N_star : Matrix ι κ ℝ :=
    of fun i j ↦ if ∑ i', M i' j = 0 then colMargScale b K i j else colMargScale b M i j
  have hK_colS := colMargScale_mem_colMarginSlice (mem_supportCone_iff.2 ⟨hK, fun _ _ h ↦ h⟩)
    (fun j ↦ (hb j).le) hK_col
  have hM_cone := colMargScale_mem_supportCone hM (fun j ↦ (hb j).le)
  have hN_star_mem : N_star ∈ colMarginSlice K b := by
    refine mem_colMarginSlice_iff.2 ⟨mem_supportCone_iff.2 ⟨fun i j ↦ ?_, fun i j hk ↦ ?_⟩,
      fun j ↦ ?_⟩
    · simp only [N_star, of_apply]; split_ifs <;> [exact hK_colS.1.1 i j; exact hM_cone.1 i j]
    · simp only [N_star, of_apply]; split_ifs <;> [exact hK_colS.1.2 i j hk; exact hM_cone.2 i j hk]
    · by_cases hsum : ∑ i', M i' j = 0
      · simp_rw [show ∀ i, N_star i j = colMargScale b K i j from
          fun i ↦ ite_eq_left_iff.2 fun h' ↦ absurd hsum h']; exact hK_colS.2 j
      · simp_rw [show ∀ i, N_star i j = colMargScale b M i j from
          fun i ↦ ite_eq_right_iff.2 fun h' ↦ absurd h' hsum]; exact sum_colMargScale_eq hsum
  have hsupp_star : ∀ i j, N_star i j = 0 → M i j = 0 := fun i j hz ↦ by
    by_cases hsum : ∑ i', M i' j = 0
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hM0 i' j).1 hsum i (Finset.mem_univ i)
    · have h : N_star i j = colMargScale b M i j := ite_eq_right_iff.2 fun h' ↦ absurd h' hsum
      exact eq_zero_of_colMargScale_eq_zero hM0 hb (h ▸ hz)
  have hsupp_col : ∀ i j, colMargScale b M i j = 0 → M i j = 0 :=
    fun _ _ ↦ eq_zero_of_colMargScale_eq_zero hM0 hb
  have heq_star : extRelEntropy M N_star = extRelEntropy M (colMargScale b M) := by
    rw [extRelEntropy_eq_relEntropy hsupp_star, extRelEntropy_eq_relEntropy hsupp_col,
      WithTop.coe_inj, relEntropy_def, relEntropy_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hsum : ∑ i', M i' j = 0
    · simp [(Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hM0 i' j).1 hsum i (Finset.mem_univ i)]
    · rw [show N_star i j = colMargScale b M i j from ite_eq_right_iff.2 fun h' ↦ absurd h' hsum]
  refine ⟨⟨N_star, hN_star_mem, heq_star⟩, ?_⟩
  rintro _ ⟨N, hN, rfl⟩; obtain ⟨⟨hN0, _⟩, hNb⟩ := mem_colMarginSlice_iff.1 hN
  rw [extRelEntropy_colMargScale_eq_klDivWithTop hM hb,
    show b = fun j ↦ ∑ i, N i j from funext fun j ↦ (hNb j).symm]
  exact klDivWithTop_colSum_le_extRelEntropy hM0 hN0

/-- For every `M ∈ supportCone K` and `b > 0`, `colMargScale b M` minimizes `extRelEntropy M ·`
relative to `colMarginSlice K b`. -/
theorem isMinOn_extRelEntropy_colMarginSlice_colMargScale (hM : M ∈ supportCone K)
    (hb : ∀ j, 0 < b j) :
    IsMinOn (fun N ↦ extRelEntropy M N) (colMarginSlice K b) (colMargScale b M) := by
  rw [isMinOn_iff]; intro N hN; obtain ⟨⟨hN0, _⟩, hNb⟩ := mem_colMarginSlice_iff.1 hN
  rw [extRelEntropy_colMargScale_eq_klDivWithTop hM hb,
    show b = fun j ↦ ∑ i, N i j from funext fun j ↦ (hNb j).symm]
  exact klDivWithTop_colSum_le_extRelEntropy (mem_supportCone_iff.1 hM).1 hN0

private lemma extRelEntropy_rowMargScale_eq_of_row_pos (ha : ∀ i, 0 < a i)
    (hpos : ∀ i, 0 < ∑ j, N i j) :
    extRelEntropy (rowMargScale a N) N = InformationTheory.klDivWithTop a (fun i ↦ ∑ j, N i j) := by
  have hsupp : ∀ i j, N i j = 0 → rowMargScale a N i j = 0 := fun i j hz ↦ by
    rw [rowMargScale_apply, hz, mul_zero, ite_self]
  rw [extRelEntropy_eq_relEntropy hsupp,
    InformationTheory.klDivWithTop_eq_coe_sum_sub (fun i hi ↦ absurd hi (hpos i).ne'),
    WithTop.coe_inj, relEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell : ∀ j, rowMargScale a N i j * Real.log (rowMargScale a N i j) -
      rowMargScale a N i j * Real.log (N i j) =
      ((a i / ∑ j', N i j') * (Real.log (a i) - Real.log (∑ j', N i j'))) * N i j := fun j ↦ by
    by_cases hNij : N i j = 0
    · simp [hNij]
    · rw [rowMargScale_apply_of_sum_ne_zero (hpos i).ne', Real.log_mul (div_pos (ha i) (hpos i)).ne'
        hNij, Real.log_div (ha i).ne' (hpos i).ne']; ring
  simp_rw [hcell, ← Finset.mul_sum]
  calc (a i / ∑ j', N i j') * (Real.log (a i) - Real.log (∑ j', N i j')) * ∑ j, N i j
      = ((a i / ∑ j', N i j') * ∑ j', N i j') * (Real.log (a i) - Real.log (∑ j', N i j')) := by
          ring
    _ = a i * Real.log (a i) - a i * Real.log (∑ j, N i j) := by
          rw [div_mul_cancel₀ (a i) (hpos i).ne']; ring

/-- Unconditional variational characterization of the row-marginal infimum over
`rowMarginSlice K a`. -/
theorem isLeast_extRelEntropy_image_rowMarginSlice (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (ha : ∀ i, 0 < a i) (hN : N ∈ supportCone K) :
    IsLeast ((fun M ↦ extRelEntropy M N) '' rowMarginSlice K a)
      (InformationTheory.klDivWithTop a (fun i ↦ ∑ j, N i j)) := by
  obtain ⟨hN0, _⟩ := mem_supportCone_iff.1 hN
  have hlb : ∀ M ∈ rowMarginSlice K a,
      InformationTheory.klDivWithTop a (fun i ↦ ∑ j, N i j) ≤ extRelEntropy M N := fun M hM ↦ by
    obtain ⟨⟨hM0, _⟩, hMa⟩ := mem_rowMarginSlice_iff.1 hM
    rw [show a = fun i ↦ ∑ j, M i j from funext fun i ↦ (hMa i).symm]
    exact klDivWithTop_rowSum_le_extRelEntropy hM0 hN0
  by_cases hpos : ∀ i, 0 < ∑ j, N i j
  · refine ⟨⟨rowMargScale a N, rowMargScale_mem_rowMarginSlice hN (fun i ↦ (ha i).le) hpos,
      extRelEntropy_rowMargScale_eq_of_row_pos ha hpos⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩; exact hlb M hM
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    have htop := (InformationTheory.klDivWithTop_eq_top_iff a (fun i ↦ ∑ j, N i j)).2
      ⟨i₀, (ha i₀).ne', le_antisymm hi₀ (Finset.sum_nonneg fun j _ ↦ hN0 i₀ j)⟩
    have hK_mem := rowMargScale_mem_rowMarginSlice (mem_supportCone_iff.2 ⟨hK, fun _ _ h ↦ h⟩)
      (fun i ↦ (ha i).le) hK_row
    refine ⟨⟨rowMargScale a K, hK_mem, (top_unique (htop ▸ hlb _ hK_mem)).trans htop.symm⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩; exact hlb M hM

/-- Sharp zero-row-sum boundary for `extRelEntropy (rowMargScale a N) N`. -/
theorem extRelEntropy_rowMargScale_eq_klDivWithTop_iff (ha : ∀ i, 0 < a i)
    (hN : N ∈ supportCone K) :
    extRelEntropy (rowMargScale a N) N = InformationTheory.klDivWithTop a (fun i ↦ ∑ j, N i j) ↔
      ∀ i, 0 < ∑ j, N i j := by
  refine ⟨fun heq i ↦ ?_, extRelEntropy_rowMargScale_eq_of_row_pos ha⟩
  refine (Finset.sum_nonneg fun j _ ↦ (mem_supportCone_iff.1 hN).1 i j).lt_of_ne' fun hsum0 ↦ ?_
  have hne := (extRelEntropy_ne_top_iff (rowMargScale a N) N).2 fun i' j' hz ↦ by
    rw [rowMargScale_apply, hz, mul_zero, ite_self]
  exact hne (heq.trans ((InformationTheory.klDivWithTop_eq_top_iff _ _).2 ⟨i, (ha i).ne', hsum0⟩))

/-- Sharp variational characterization of `rowMargScale` over `rowMarginSlice K a`. -/
theorem isLeast_extRelEntropy_image_rowMarginSlice_rowMargScale_iff (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (ha : ∀ i, 0 < a i) (hN : N ∈ supportCone K) :
    IsLeast ((fun M ↦ extRelEntropy M N) '' rowMarginSlice K a)
      (extRelEntropy (rowMargScale a N) N) ↔ ∀ i, 0 < ∑ j, N i j := by
  have hleast := isLeast_extRelEntropy_image_rowMarginSlice hK hK_row ha hN
  rw [← extRelEntropy_rowMargScale_eq_klDivWithTop_iff ha hN]
  exact ⟨fun h ↦ h.unique hleast, fun h ↦ h ▸ hleast⟩

/-- When all row sums of `N ∈ supportCone K` are positive, `rowMargScale a N` minimizes
`extRelEntropy · N` on `rowMarginSlice K a`. -/
theorem isMinOn_extRelEntropy_rowMarginSlice_rowMargScale (hN : N ∈ supportCone K)
    (ha : ∀ i, 0 < a i) (hpos : ∀ i, 0 < ∑ j, N i j) :
    IsMinOn (fun M ↦ extRelEntropy M N) (rowMarginSlice K a) (rowMargScale a N) := by
  rw [isMinOn_iff]; intro M hM; obtain ⟨⟨hM0, _⟩, hMa⟩ := mem_rowMarginSlice_iff.1 hM
  rw [extRelEntropy_rowMargScale_eq_of_row_pos ha hpos,
    show a = fun i ↦ ∑ j, M i j from funext fun i ↦ (hMa i).symm]
  exact klDivWithTop_rowSum_le_extRelEntropy hM0 (mem_supportCone_iff.1 hN).1

/-- Nontrivial `Fin 2` zero-row-sum boundary witness showing `rowMargScale a N` can have strictly
finite `extRelEntropy (rowMargScale a N) N = ↑(-Real.log 2)` while `klDivWithTop a (∑ · N) = ⊤`. -/
theorem extRelEntropy_rowMargScale_firstRow_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := of fun _ _ ↦ 1
    let a : Fin 2 → ℝ := fun _ ↦ 1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := of fun i _ ↦ if i = 0 then 1 else 0
    N ∈ colMarginSlice K b ∧ rowMargScale a N ∉ rowMarginSlice K a ∧
      extRelEntropy (rowMargScale a N) N = ↑(-Real.log 2) ∧
      InformationTheory.klDivWithTop a (fun i ↦ ∑ j, N i j) = ⊤ ∧
      ¬ IsLeast ((fun M ↦ extRelEntropy M N) '' rowMarginSlice K a)
          (extRelEntropy (rowMargScale a N) N) := by
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := of fun _ _ ↦ 1
  let N₀ : Matrix (Fin 2) (Fin 2) ℝ := of fun i _ ↦ if i = 0 then 1 else 0
  have hN : N₀ ∈ colMarginSlice K₀ (fun _ ↦ 1) := by
    refine mem_colMarginSlice_iff.2 ⟨mem_supportCone_iff.2 ⟨fun _ _ ↦ ?_, fun _ _ h ↦ ?_⟩,
      fun _ ↦ by simp [N₀]⟩
    · simp only [N₀, of_apply]; split_ifs <;> norm_num
    · simp only [K₀, of_apply] at h; norm_num at h
  have hnot_mem : rowMargScale (fun _ ↦ 1) N₀ ∉ rowMarginSlice K₀ (fun _ ↦ 1) := fun hmem ↦ by
    have hrow1 := (mem_rowMarginSlice_iff.1 hmem).2 1; simp [N₀] at hrow1
  have hext : extRelEntropy (rowMargScale (fun _ ↦ 1) N₀) N₀ = ↑(-Real.log 2) := by
    have hsupp : ∀ i j : Fin 2, N₀ i j = 0 → rowMargScale (fun _ ↦ 1) N₀ i j = 0 := fun i j hz ↦ by
      rw [rowMargScale_apply, hz, mul_zero, ite_self]
    rw [extRelEntropy_eq_relEntropy hsupp, WithTop.coe_inj, relEntropy_def]
    simp only [N₀, Fin.sum_univ_two, Fin.isValue, rowMargScale_apply, of_apply, ↓reduceIte,
      Fin.one_eq_zero_iff]
    norm_num; rw [one_div, Real.log_inv]; ring
  have htop : InformationTheory.klDivWithTop (fun _ : Fin 2 ↦ (1 : ℝ)) (fun i ↦ ∑ j, N₀ i j) = ⊤ :=
    (InformationTheory.klDivWithTop_eq_top_iff _ _).2 ⟨1, one_ne_zero, by simp [N₀]⟩
  refine ⟨hN, hnot_mem, hext, htop, fun hleast ↦ ?_⟩
  have htrue := isLeast_extRelEntropy_image_rowMarginSlice (K := K₀) (fun _ _ ↦ zero_le_one)
    (fun _ ↦ by simp [K₀]) (fun _ ↦ zero_lt_one) (mem_colMarginSlice_iff.1 hN).1
  exact WithTop.coe_ne_top (hext.symm.trans ((hleast.unique htrue).trans htop))
end AlternatingProjection
end Matrix
