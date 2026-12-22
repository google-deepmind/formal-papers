module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Kronecker Indices, Hermite Indices, Feedback Invariance, and Brunovsky Canonical Form

This module develops greedy basis extraction and applies it to linear control pairs `(A, B)` over
an arbitrary field `K`:

1. **General greedy basis extraction (`Submodule`)**: `Submodule.IsGreedyPivot`,
   `Submodule.greedyPivotSet`, initial-segment span preservation, basis extraction of size
   `finrank K (span K (Set.range v))`, and unique coordinate vanishing above `p`.
2. **Kronecker and Hermite indices (`Matrix`)**: greedy extraction on `A ^ k *ᵥ B.col j` in
   `Lex (Fin n × Fin m)` (`Matrix.kroneckerIndices`) and `Lex (Fin m × Fin n)`
   (`Matrix.hermiteIndices`), downward closure (via Cayley–Hamilton `pow_mem_span_range_card`),
   controllability rank/reachability bridges, and the `Fin 1` bridge.
3. **Basis matrices, Kronecker dependency, and Hermite companion block form**:
   `Matrix.blockFinEquiv`, `Matrix.kroneckerBasisMatrix` (invertibility, dependency relation, and
   coordinate vanishing), and `Matrix.hermiteBasisMatrix` (block upper-triangular companion form).
4. **Feedback and similarity invariance**: restricted feedback invariance of
   `Matrix.kroneckerIndices` under `(T * (A - B * S⁻¹ * F) * T⁻¹, T * B * S⁻¹)` (and `+ B * F`)
   for invertible `T` and invertible upper-triangular `S`, and similarity invariance of
   `Matrix.hermiteIndices`.
5. **Brunovsky restricted canonical form and separation witness**:
   `Matrix.brunovskyBlocksA`, `Matrix.brunovskyBlocksB` (handling `κ j = 0`), recovery of both
   index lists, and a `Fin 3`, `m = 2` rational witness with `kroneckerIndices = ![2, 1]` and
   `hermiteIndices = ![3, 0]`.

## Main declarations

- `Submodule.IsGreedyPivot`, `Submodule.greedyPivotSet`,
  `Submodule.linearIndependent_greedyPivotSet`, `Submodule.span_greedyPivotSet_Iio`,
  `Submodule.span_greedyPivotSet_Iic`, `Submodule.span_greedyPivotSet`,
  `Submodule.card_greedyPivotSet`, `Submodule.eq_zero_of_sum_smul_greedyPivotSet_mem_span_Iio`,
  `Submodule.eq_zero_of_sum_smul_greedyPivotSet_mem_span_Iic`.
- `Matrix.IsKroneckerPivot`, `Matrix.kroneckerIndices`, `Matrix.isKroneckerPivot_iff_val_lt`,
  `Matrix.kroneckerIndices_le`, `Matrix.linearIndependent_kroneckerBasis`,
  `Matrix.span_kroneckerBasis`, `Matrix.sum_kroneckerIndices_eq_controllabilityRank`,
  `Matrix.sum_kroneckerIndices_eq_iff_isControllable`, `Matrix.kroneckerIndices_fin_one`.
- `Matrix.IsHermitePivot`, `Matrix.hermiteIndices`, `Matrix.isHermitePivot_iff_val_lt`,
  `Matrix.hermiteIndices_le`, `Matrix.linearIndependent_hermiteBasis`, `Matrix.span_hermiteBasis`,
  `Matrix.sum_hermiteIndices_eq_controllabilityRank`,
  `Matrix.sum_hermiteIndices_eq_iff_isControllable`, `Matrix.hermiteIndices_fin_one`,
  `Matrix.kroneckerIndices_eq_hermiteIndices_fin_one`.
- `Matrix.blockFinEquiv`, `Matrix.kroneckerBasisMatrix`,
  `Matrix.isUnit_det_kroneckerBasisMatrix`, `Matrix.pow_mulVec_col_mem_span_kronecker`,
  `Matrix.inv_kroneckerBasisMatrix_mulVec_apply_eq_zero`, `Matrix.hermiteBasisMatrix`,
  `Matrix.isUnit_det_hermiteBasisMatrix`, `Matrix.inv_mul_hermiteBasisMatrix_apply_eq_zero_of_lt`,
  `Matrix.inv_mul_hermiteBasisMatrix_mulVec_single`,
  `Matrix.inv_mul_hermiteBasisMatrix_apply_of_add_one_lt`,
  `Matrix.inv_hermiteBasisMatrix_mul_col_of_pos`,
  `Matrix.inv_hermiteBasisMatrix_mul_apply_of_eq_zero`.
- `Matrix.kroneckerIndices_conj_sub_mul_inv_mul`, `Matrix.kroneckerIndices_conj_add_mul`,
  `Matrix.hermiteIndices_conj`.
- `Matrix.brunovskyBlocksA`, `Matrix.brunovskyBlocksB`, `Matrix.kroneckerIndices_brunovskyBlocks`,
  `Matrix.hermiteIndices_brunovskyBlocks`, `Matrix.isControllable_brunovskyBlocks`,
  `Matrix.exists_kroneckerIndices_ne_hermiteIndices_fin_three_rat`.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. General greedy basis extraction -/

namespace Submodule

/-- An index `p : ι` is a greedy pivot of `v : ι → V` over `K` if `v p` is not in the `K`-span
of `{v q | q < p}`. -/
def IsGreedyPivot (K : Type*) [Field K] {V ι : Type*} [AddCommGroup V] [Module K V] [LT ι]
    (v : ι → V) (p : ι) : Prop := v p ∉ Submodule.span K (v '' {q : ι | q < p})

/-- Definitional unfolding of `Submodule.IsGreedyPivot`. -/
theorem isGreedyPivot_def (K : Type*) [Field K] {V ι : Type*} [AddCommGroup V] [Module K V]
    [LT ι] (v : ι → V) (p : ι) :
    IsGreedyPivot K v p = (v p ∉ Submodule.span K (v '' {q : ι | q < p})) := rfl

/-- The finite set of greedy pivots of an indexed family `v : ι → V` over `K`. -/
noncomputable def greedyPivotSet (K : Type*) [Field K] {V ι : Type*} [AddCommGroup V]
    [Module K V] [LT ι] [Fintype ι] (v : ι → V) : Finset ι :=
  (Set.toFinite {p : ι | IsGreedyPivot K v p}).toFinset

/-- Definitional characterization of `Submodule.greedyPivotSet`. -/
theorem greedyPivotSet_def (K : Type*) [Field K] {V ι : Type*} [AddCommGroup V] [Module K V]
    [LT ι] [Fintype ι] (v : ι → V) :
    greedyPivotSet K v = (Set.toFinite {p : ι | IsGreedyPivot K v p}).toFinset := rfl

/-- Membership characterization for `Submodule.greedyPivotSet`. -/
@[simp, grind =]
theorem mem_greedyPivotSet {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [LT ι]
    [Fintype ι] {v : ι → V} {p : ι} : p ∈ greedyPivotSet K v ↔ IsGreedyPivot K v p := by
  simp [greedyPivotSet_def]

section GreedyExtraction
variable {K V V' ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']

/-- A greedy pivot condition is invariant under post-composition by an injective linear map. -/
theorem isGreedyPivot_comp_of_injective [LT ι] (f : V →ₗ[K] V') (hf : Function.Injective f)
    (v : ι → V) (p : ι) : IsGreedyPivot K (f ∘ v) p ↔ IsGreedyPivot K v p := by
  simp only [IsGreedyPivot, Set.image_comp, ← Submodule.map_span, Submodule.mem_map]
  exact ⟨fun h hm ↦ h ⟨v p, hm, rfl⟩, fun h ⟨y, hy, hyf⟩ ↦ h (hf hyf ▸ hy)⟩

/-- In a partial order, `p` is a greedy pivot iff the initial-segment span strictly grows at `p`. -/
theorem isGreedyPivot_iff_span_lt [PartialOrder ι] (v : ι → V) (p : ι) :
    IsGreedyPivot K v p ↔
      Submodule.span K (v '' {q : ι | q < p}) < Submodule.span K (v '' {q : ι | q ≤ p}) := by
  have himg : v '' {q : ι | q ≤ p} = insert (v p) (v '' {q : ι | q < p}) := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun ⟨q, hqp, hq⟩ ↦ hqp.lt_or_eq.elim (fun h ↦ Or.inr ⟨q, h, hq⟩)
        (fun h ↦ Or.inl (h ▸ hq.symm)),
      fun h ↦ h.elim (fun hx ↦ ⟨p, le_rfl, hx.symm⟩) fun ⟨q, hlt, hq⟩ ↦ ⟨q, hlt.le, hq⟩⟩
  rw [IsGreedyPivot, himg, Submodule.span_insert]
  refine ⟨fun hp ↦ lt_of_le_of_ne le_sup_right fun h ↦ hp ?_, fun hlt hp ↦ ?_⟩
  · exact h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self (v p))
  · exact hlt.ne (sup_of_le_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))).symm

/-- Greedy pivots depend only on the strict and non-strict initial-segment spans. -/
theorem isGreedyPivot_congr_span [PartialOrder ι] {v₁ v₂ : ι → V}
    (hIio : ∀ p : ι,
      Submodule.span K (v₁ '' {q : ι | q < p}) = Submodule.span K (v₂ '' {q : ι | q < p}))
    (hIic : ∀ p : ι,
      Submodule.span K (v₁ '' {q : ι | q ≤ p}) = Submodule.span K (v₂ '' {q : ι | q ≤ p}))
    (p : ι) : IsGreedyPivot K v₁ p ↔ IsGreedyPivot K v₂ p := by
  rw [isGreedyPivot_iff_span_lt, isGreedyPivot_iff_span_lt, hIio p, hIic p]

variable [LinearOrder ι] [Fintype ι]

private lemma mem_span_greedyPivotSet_Iic (v : ι → V) (r : ι) :
    v r ∈ Submodule.span K (v '' {q ∈ (greedyPivotSet K v : Set ι) | q ≤ r}) := by
  have : WellFoundedLT ι := Finite.to_wellFoundedLT
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    by_cases hr : IsGreedyPivot K v r
    · exact Submodule.subset_span ⟨r, ⟨mem_greedyPivotSet.mpr hr, le_rfl⟩, rfl⟩
    · rw [IsGreedyPivot, not_not] at hr
      refine Submodule.span_le.mpr ?_ hr
      rintro _ ⟨q, hqr, rfl⟩
      refine Submodule.span_mono (Set.image_mono fun s hs ↦ ?_) (ih q hqr)
      exact ⟨hs.1, hs.2.trans hqr.le⟩

/-- Greedy pivots strictly before `p` span the same subspace as all vectors strictly before `p`. -/
theorem span_greedyPivotSet_Iio (v : ι → V) (p : ι) :
    Submodule.span K (v '' {q ∈ (greedyPivotSet K v : Set ι) | q < p}) =
      Submodule.span K (v '' {q : ι | q < p}) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono fun _ h ↦ h.2)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨q, hqp, rfl⟩
  refine Submodule.span_mono (Set.image_mono fun _ hs ↦ ?_) (mem_span_greedyPivotSet_Iic v q)
  exact ⟨hs.1, hs.2.trans_lt hqp⟩

/-- Greedy pivots up to `p` span the same subspace as all vectors up to `p`. -/
theorem span_greedyPivotSet_Iic (v : ι → V) (p : ι) :
    Submodule.span K (v '' {q ∈ (greedyPivotSet K v : Set ι) | q ≤ p}) =
      Submodule.span K (v '' {q : ι | q ≤ p}) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono fun _ h ↦ h.2)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨q, hqp, rfl⟩
  refine Submodule.span_mono (Set.image_mono fun _ hs ↦ ?_) (mem_span_greedyPivotSet_Iic v q)
  exact ⟨hs.1, hs.2.trans hqp⟩

/-- The greedy pivots span the full range of `v`. -/
theorem span_greedyPivotSet (v : ι → V) :
    Submodule.span K (v '' (greedyPivotSet K v : Set ι)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨r, rfl⟩
  refine Submodule.span_mono (Set.image_mono fun _ hs ↦ ?_) (mem_span_greedyPivotSet_Iic v r)
  exact hs.1

/-- The greedy pivots of `v` form a `K`-linearly independent family. -/
theorem linearIndependent_greedyPivotSet (v : ι → V) :
    LinearIndependent K (fun p : greedyPivotSet K v ↦ v p) := by
  classical
  rw [linearIndependent_iff']; intro s g hg; by_contra hne; push Not at hne
  obtain ⟨p₀, hp₀s, hp₀g⟩ := hne
  let t : Finset (greedyPivotSet K v) := s.filter fun q ↦ g q ≠ 0
  have ht : t.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀s, hp₀g⟩⟩
  let m : greedyPivotSet K v := t.max' ht
  have hm_mem : m ∈ t := t.max'_mem ht
  have hm_ne : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hsum_t : ∑ q ∈ t, g q • v q = 0 := by
    rw [← hg]; exact Finset.sum_filter_of_ne fun q _ hq ↦ mt (fun h0 ↦ by rw [h0, zero_smul]) hq
  have h1 : g m • v m = -∑ q ∈ t.erase m, g q • v q :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase t (fun q ↦ g q • v q) hm_mem).trans hsum_t)
  have h2 : v m = -(g m)⁻¹ • ∑ q ∈ t.erase m, g q • v q := by
    calc v m = (g m)⁻¹ • (g m • v m) := by rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
      _ = -(g m)⁻¹ • ∑ q ∈ t.erase m, g q • v q := by rw [h1, smul_neg, neg_smul]
  refine (mem_greedyPivotSet.mp m.property) (h2 ▸ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun q hq ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, Subtype.coe_lt_coe.mpr
      (lt_of_le_of_ne (t.le_max' q (Finset.mem_of_mem_erase hq))
        (Finset.mem_erase.mp hq).1), rfl⟩)))

/-- The number of greedy pivots equals the `K`-dimension of `Submodule.span K (Set.range v)`. -/
theorem card_greedyPivotSet (v : ι → V) :
    (greedyPivotSet K v).card = Module.finrank K (Submodule.span K (Set.range v)) := by
  have hrange : Set.range (fun p : greedyPivotSet K v ↦ v p) =
      v '' (greedyPivotSet K v : Set ι) := by ext x; simp
  rw [← span_greedyPivotSet (K := K) v, ← hrange,
    finrank_span_eq_card (linearIndependent_greedyPivotSet (K := K) v), Fintype.card_coe]

private lemma eq_zero_of_sum_smul_greedyPivotSet_mem_span_pred {v : ι → V} {c : ι → K}
    {P : ι → Prop} (hx : (∑ q ∈ greedyPivotSet K v, c q • v q) ∈
      Submodule.span K (v '' {q ∈ (greedyPivotSet K v : Set ι) | P q}))
    {q : ι} (hq : q ∈ greedyPivotSet K v) (hqP : ¬ P q) : c q = 0 := by
  classical
  obtain ⟨t, ht, d, hd⟩ := (Submodule.mem_span_image_iff_exists_fun K).mp hx
  let dExt : greedyPivotSet K v → K := fun r ↦ if hr : (r : ι) ∈ t then d ⟨r, hr⟩ else 0
  have hsum_d : ∑ r ∈ (greedyPivotSet K v).attach, dExt r • v r = ∑ r : t, d r • v r := by
    rw [Finset.sum_attach (greedyPivotSet K v)
        (fun r ↦ (if hr : r ∈ t then d ⟨r, hr⟩ else 0) • v r),
      ← Finset.sum_subset (Finset.coe_subset.mp fun r hr ↦ (ht hr).1)
        (fun r _ hr ↦ by simp [hr]),
      ← Finset.sum_attach t (fun r ↦ (if hr : r ∈ t then d ⟨r, hr⟩ else 0) • v r)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.property]
  have hdiff : ∑ r ∈ (greedyPivotSet K v).attach, (c r - dExt r) • v r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib,
      Finset.sum_attach (greedyPivotSet K v) (fun r ↦ c r • v r), hsum_d, hd, sub_self]
  have hzero := (linearIndependent_iff'.mp (linearIndependent_greedyPivotSet (K := K) v))
    Finset.univ (fun r ↦ c r - dExt r) hdiff ⟨q, hq⟩ (Finset.mem_univ _)
  have hqt : q ∉ t := fun hmem ↦ hqP (ht hmem).2
  simpa [dExt, hqt] using sub_eq_zero.mp hzero

/-- Unique coordinate vanishing above `p`: if a linear combination over `greedyPivotSet K v`
belongs to `span K (v '' {r | r < p})`, all coefficients at `q ≥ p` vanish. -/
theorem eq_zero_of_sum_smul_greedyPivotSet_mem_span_Iio {v : ι → V} {c : ι → K} {p : ι}
    (hx : (∑ q ∈ greedyPivotSet K v, c q • v q) ∈ Submodule.span K (v '' {r : ι | r < p}))
    {q : ι} (hq : q ∈ greedyPivotSet K v) (hpq : p ≤ q) : c q = 0 := by
  rw [← span_greedyPivotSet_Iio] at hx
  exact eq_zero_of_sum_smul_greedyPivotSet_mem_span_pred hx hq (not_lt_of_ge hpq)

/-- Unique coordinate vanishing strictly above `p`: if a linear combination over
`greedyPivotSet K v` belongs to `span K (v '' {r | r ≤ p})`, coefficients at `q > p` vanish. -/
theorem eq_zero_of_sum_smul_greedyPivotSet_mem_span_Iic {v : ι → V} {c : ι → K} {p : ι}
    (hx : (∑ q ∈ greedyPivotSet K v, c q • v q) ∈ Submodule.span K (v '' {r : ι | r ≤ p}))
    {q : ι} (hq : q ∈ greedyPivotSet K v) (hpq : p < q) : c q = 0 := by
  rw [← span_greedyPivotSet_Iic] at hx
  exact eq_zero_of_sum_smul_greedyPivotSet_mem_span_pred hx hq (not_le_of_gt hpq)

end GreedyExtraction

end Submodule

/-! ### 2. Kronecker and Hermite indices -/

namespace Matrix

section DownwardHelpers

private lemma fin_downward_of_succ {n : ℕ} {P : Fin n → Prop}
    (hsucc : ∀ k (hk : k + 1 < n), P ⟨k + 1, hk⟩ → P ⟨k, Nat.lt_of_succ_lt hk⟩)
    {a b : Fin n} (hab : a < b) (hb : P b) : P a := by
  have hstep : ∀ d : ℕ, ∀ (ha : (a : ℕ) + d < n), P ⟨(a : ℕ) + d, ha⟩ → P a := by
    intro d; induction d with
    | zero => intro ha h; simpa using h
    | succ d ih => intro ha h; exact ih (Nat.lt_of_succ_lt ha) (hsucc _ ha h)
  have hdiff : (a : ℕ) + ((b : ℕ) - (a : ℕ)) < n := by
    rw [Nat.add_sub_cancel' (Fin.lt_def.mp hab).le]; exact b.isLt
  refine hstep ((b : ℕ) - (a : ℕ)) hdiff ?_
  rwa [show (⟨(a : ℕ) + ((b : ℕ) - (a : ℕ)), hdiff⟩ : Fin n) = b from
    Fin.ext (Nat.add_sub_cancel' (Fin.lt_def.mp hab).le)]

private lemma fin_pred_iff_val_lt_card {n : ℕ} {P : Fin n → Prop}
    (hdown : ∀ {a b : Fin n}, a < b → P b → P a) (k : Fin n) :
    P k ↔ (k : ℕ) < (Set.toFinite {i : Fin n | P i}).toFinset.card := by
  classical
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hsub : Finset.Iic k ⊆ (Set.toFinite {i : Fin n | P i}).toFinset := fun i hi ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (Finset.mem_Iic.mp hi).lt_or_eq.elim (fun h ↦ hdown h hk) (fun h ↦ h ▸ hk)
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iic] at hle; omega
  · by_contra hnk
    have hsub : (Set.toFinite {i : Fin n | P i}).toFinset ⊆ Finset.Iio k := fun i hi ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi; rw [Finset.mem_Iio]
      by_contra hle
      exact (not_lt.mp hle).lt_or_eq.elim (fun h ↦ hnk (hdown h hi)) (fun h ↦ hnk (h ▸ hi))
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; omega

private lemma span_kroneckerVec_eq_controllabilitySubspace {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Submodule.span K (Set.range fun p : Lex (Fin n × Fin m) ↦
        A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) = controllabilitySubspace A B := by
  rw [controllabilitySubspace_eq_reachableSubmodule, ← reachableSubmoduleUpTo_card]
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup₂_le fun k hk ↦ ?_)
  · rintro _ ⟨p, rfl⟩; dsimp only
    have hp1 : ((ofLex p).1 : ℕ) < Fintype.card (Fin n) := by simp
    have hcol : A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2 =
        (A ^ ((ofLex p).1 : ℕ) * B) *ᵥ Pi.single (ofLex p).2 1 := by
      rw [← mulVec_mulVec, mulVec_single_one]
    rw [hcol]; exact pow_mul_mulVec_mem_reachableSubmoduleUpTo hp1 _
  · have hkn : k < n := by simpa using Finset.mem_range.mp hk
    rintro _ ⟨v, rfl⟩
    have hsum : (A ^ k * B).mulVecLin v = ∑ j : Fin m, v j • (A ^ k *ᵥ B.col j) := by
      ext i
      simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, col_apply]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (⟨k, hkn⟩, j), rfl⟩)

private lemma sum_eq_controllabilityRank_of_basis {K : Type*} [Field K] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K} (κ : Fin m → ℕ)
    (hli : LinearIndependent K (fun p : Σ j : Fin m, Fin (κ j) ↦ A ^ (p.2 : ℕ) *ᵥ B.col p.1))
    (hsp : Submodule.span K (Set.range fun p : Σ j : Fin m, Fin (κ j) ↦
        A ^ (p.2 : ℕ) *ᵥ B.col p.1) = controllabilitySubspace A B) :
    ∑ j : Fin m, κ j = controllabilityRank A B := by
  have hcard : Fintype.card (Σ j : Fin m, Fin (κ j)) = ∑ j : Fin m, κ j := by
    simp [Fintype.card_sigma, Fintype.card_fin]
  rw [← hcard, ← finrank_span_eq_card hli, hsp, controllabilityRank_def]

end DownwardHelpers

section KroneckerIndices
variable {K : Type*} [Field K] {n m : ℕ}

/-- `(k, j)` is a Kronecker pivot of `(A, B)` if `A ^ k *ᵥ B.col j` is not in the `K`-span of
earlier Krylov vectors in degree-first order `Lex (Fin n × Fin m)`. -/
def IsKroneckerPivot (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (k : Fin n) (j : Fin m) : Prop :=
  Submodule.IsGreedyPivot K
    (fun p : Lex (Fin n × Fin m) ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) (toLex (k, j))

/-- Definitional unfolding of `Matrix.IsKroneckerPivot`. -/
theorem isKroneckerPivot_def (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (k : Fin n) (j : Fin m) :
    IsKroneckerPivot A B k j = Submodule.IsGreedyPivot K
      (fun p : Lex (Fin n × Fin m) ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2)
      (toLex (k, j)) := rfl

/-- The Kronecker index `kroneckerIndices A B j` counts the Kronecker pivots in column `j`. -/
noncomputable def kroneckerIndices (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (j : Fin m) : ℕ :=
  (Set.toFinite {k : Fin n | IsKroneckerPivot A B k j}).toFinset.card

/-- Definitional characterization of `Matrix.kroneckerIndices`. -/
theorem kroneckerIndices_def (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) :
    kroneckerIndices A B j =
      (Set.toFinite {k : Fin n | IsKroneckerPivot A B k j}).toFinset.card := rfl

private lemma isKroneckerPivot_downward_succ {A : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin n) (Fin m) K} {j : Fin m} {k : ℕ} (hk : k + 1 < n)
    (hp : IsKroneckerPivot A B ⟨k + 1, hk⟩ j) :
    IsKroneckerPivot A B ⟨k, Nat.lt_of_succ_lt hk⟩ j := by
  by_contra hnot
  rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def, not_not] at hnot
  dsimp only [ofLex_toLex, Fin.val_mk] at hnot
  apply hp; dsimp only [ofLex_toLex, Fin.val_mk]; rw [pow_succ', ← mulVec_mulVec]
  have hmap := Submodule.mem_map_of_mem (f := A.mulVecLin) hnot
  rw [Submodule.map_span] at hmap
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
  have hql : ((ofLex q).1 : ℕ) < k ∨ (((ofLex q).1 : ℕ) = k ∧ (ofLex q).2 < j) :=
    hq.imp (fun h1 ↦ h1) fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩
  have hlt1 : ((ofLex q).1 : ℕ) + 1 < n := by rcases hql with h1 | ⟨h1, _⟩ <;> omega
  refine Submodule.subset_span ⟨toLex (⟨((ofLex q).1 : ℕ) + 1, hlt1⟩, (ofLex q).2), ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff]
    exact hql.elim (fun h1 ↦ Or.inl (Fin.lt_def.mpr (by dsimp; omega)))
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext (by dsimp; omega), h2⟩
  · dsimp only [ofLex_toLex, Fin.val_mk]; rw [mulVecLin_apply, pow_succ', ← mulVec_mulVec]

/-- Downward closure of Kronecker pivots: `(k, j)` is a Kronecker pivot iff
`(k : ℕ) < kroneckerIndices A B j`. -/
@[simp, grind =]
theorem isKroneckerPivot_iff_val_lt (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (k : Fin n) (j : Fin m) : IsKroneckerPivot A B k j ↔ (k : ℕ) < kroneckerIndices A B j := by
  rw [kroneckerIndices_def]
  exact fin_pred_iff_val_lt_card
    (fun hab hb ↦ fin_downward_of_succ (P := fun k ↦ IsKroneckerPivot A B k j)
      (fun _ hk ↦ isKroneckerPivot_downward_succ hk) hab hb) k

/-- Every Kronecker index is at most the state dimension `n`. -/
theorem kroneckerIndices_le (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) : kroneckerIndices A B j ≤ n := by
  rw [kroneckerIndices_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private def kroneckerPivotEquiv (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    (Σ j : Fin m, Fin (kroneckerIndices A B j)) ≃
      Submodule.greedyPivotSet K
        (fun p : Lex (Fin n × Fin m) ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) where
  toFun p :=
    ⟨toLex (⟨(p.2 : ℕ), Nat.lt_of_lt_of_le p.2.isLt (kroneckerIndices_le A B p.1)⟩, p.1),
      Submodule.mem_greedyPivotSet.mpr ((isKroneckerPivot_iff_val_lt A B _ p.1).mpr p.2.isLt)⟩
  invFun q := ⟨(ofLex q.val).2, ⟨((ofLex q.val).1 : ℕ),
    (isKroneckerPivot_iff_val_lt A B (ofLex q.val).1 (ofLex q.val).2).mp
      (Submodule.mem_greedyPivotSet.mp q.property)⟩⟩
  left_inv p := by rcases p with ⟨j, l⟩; rfl
  right_inv q := by rcases q with ⟨p, hp⟩; rfl

/-- The Kronecker basis vectors `{ A ^ l *ᵥ B.col j | j : Fin m, l < κ j }` are linearly
independent over `K`. -/
theorem linearIndependent_kroneckerBasis (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) :
    LinearIndependent K (fun p : Σ j : Fin m, Fin (kroneckerIndices A B j) ↦
      A ^ (p.2 : ℕ) *ᵥ B.col p.1) :=
  (Submodule.linearIndependent_greedyPivotSet (K := K) _).comp
    (kroneckerPivotEquiv A B) (kroneckerPivotEquiv A B).injective

/-- The Kronecker basis vectors span `Matrix.controllabilitySubspace A B`. -/
theorem span_kroneckerBasis (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Submodule.span K (Set.range fun p : Σ j : Fin m, Fin (kroneckerIndices A B j) ↦
        A ^ (p.2 : ℕ) *ᵥ B.col p.1) = controllabilitySubspace A B := by
  let v : Lex (Fin n × Fin m) → (Fin n → K) := fun p ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2
  have hrange : Set.range (fun p : Σ j : Fin m, Fin (kroneckerIndices A B j) ↦
      A ^ (p.2 : ℕ) *ᵥ B.col p.1) =
      v '' (Submodule.greedyPivotSet K v : Set (Lex (Fin n × Fin m))) := by
    ext x; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Submodule.mem_greedyPivotSet, v]
    refine ⟨fun ⟨⟨j, l⟩, hx⟩ ↦ ?_, fun ⟨q, hq, hqx⟩ ↦ ?_⟩
    · have hl : (l : ℕ) < n := Nat.lt_of_lt_of_le l.isLt (kroneckerIndices_le A B j)
      exact ⟨toLex (⟨(l : ℕ), hl⟩, j), (isKroneckerPivot_iff_val_lt A B ⟨l, hl⟩ j).mpr l.isLt, hx⟩
    · exact ⟨⟨(ofLex q).2, ⟨((ofLex q).1 : ℕ),
        (isKroneckerPivot_iff_val_lt A B (ofLex q).1 (ofLex q).2).mp hq⟩⟩, hqx⟩
  rw [hrange, Submodule.span_greedyPivotSet, span_kroneckerVec_eq_controllabilitySubspace]

/-- The sum of the Kronecker indices equals `Matrix.controllabilityRank A B`. -/
theorem sum_kroneckerIndices_eq_controllabilityRank (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) :
    ∑ j : Fin m, kroneckerIndices A B j = controllabilityRank A B :=
  sum_eq_controllabilityRank_of_basis (kroneckerIndices A B)
    (linearIndependent_kroneckerBasis A B) (span_kroneckerBasis A B)

/-- `(A, B)` is controllable if and only if the Kronecker indices sum to `n`. -/
theorem sum_kroneckerIndices_eq_iff_isControllable (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) :
    ∑ j : Fin m, kroneckerIndices A B j = n ↔ IsControllable A B := by
  rw [sum_kroneckerIndices_eq_controllabilityRank]
  simpa [Fintype.card_fin] using controllabilityRank_eq_card_iff_isControllable A B

/-- For a single-input system (`Fin 1`), the sole Kronecker index equals `controllabilityRank`. -/
theorem kroneckerIndices_fin_one (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin 1) K) :
    kroneckerIndices A B = fun _ ↦ controllabilityRank A B := by
  ext j; fin_cases j; simpa [Fin.sum_univ_one] using sum_kroneckerIndices_eq_controllabilityRank A B

end KroneckerIndices

section HermiteIndices
variable {K : Type*} [Field K] {n m : ℕ}

/-- `(j, k)` is a Hermite pivot of `(A, B)` if `A ^ k *ᵥ B.col j` is not in the `K`-span of
earlier Krylov vectors in column-first order `Lex (Fin m × Fin n)`. -/
def IsHermitePivot (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) (k : Fin n) : Prop :=
  Submodule.IsGreedyPivot K
    (fun p : Lex (Fin m × Fin n) ↦ A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) (toLex (j, k))

/-- Definitional unfolding of `Matrix.IsHermitePivot`. -/
theorem isHermitePivot_def (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) (k : Fin n) :
    IsHermitePivot A B j k = Submodule.IsGreedyPivot K
      (fun p : Lex (Fin m × Fin n) ↦ A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1)
      (toLex (j, k)) := rfl

/-- The Hermite index `hermiteIndices A B j` counts the Hermite pivots in column `j`. -/
noncomputable def hermiteIndices (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) : ℕ :=
  (Set.toFinite {k : Fin n | IsHermitePivot A B j k}).toFinset.card

/-- Definitional characterization of `Matrix.hermiteIndices`. -/
theorem hermiteIndices_def (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) :
    hermiteIndices A B j = (Set.toFinite {k : Fin n | IsHermitePivot A B j k}).toFinset.card := rfl

private lemma pow_card_mulVec_col_mem_span_hermite {A : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin n) (Fin m) K} {j' j : Fin m} (hj' : j' < j) (k : Fin n) :
    A ^ n *ᵥ B.col j' ∈ Submodule.span K ((fun p : Lex (Fin m × Fin n) ↦
        A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) '' {q | q < toLex (j, k)}) := by
  have hpow := pow_mem_span_range_card A n; rw [Fintype.card_fin] at hpow
  refine Submodule.span_induction
    (p := fun M _ ↦ M *ᵥ B.col j' ∈ Submodule.span K ((fun p : Lex (Fin m × Fin n) ↦
      A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) '' {q | q < toLex (j, k)}))
    (fun M hM ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mulVec]; exact add_mem h₁ h₂)
    (fun c _ _ hM ↦ by rw [smul_mulVec]; exact Submodule.smul_mem _ c hM) hpow
  rcases hM with ⟨s, hs, rfl⟩
  exact Submodule.subset_span ⟨toLex (j', ⟨s, Finset.mem_range.mp hs⟩),
    Prod.Lex.lt_iff.mpr (Or.inl hj'), rfl⟩

private lemma isHermitePivot_downward_succ {A : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin n) (Fin m) K} {j : Fin m} {k : ℕ} (hk : k + 1 < n)
    (hp : IsHermitePivot A B j ⟨k + 1, hk⟩) :
    IsHermitePivot A B j ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  by_contra hnot
  rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not] at hnot
  dsimp only [ofLex_toLex, Fin.val_mk] at hnot
  apply hp; dsimp only [ofLex_toLex, Fin.val_mk]; rw [pow_succ', ← mulVec_mulVec]
  have hmap := Submodule.mem_map_of_mem (f := A.mulVecLin) hnot
  rw [Submodule.map_span] at hmap
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq ⊢
  rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ']
  rcases hq with hj' | ⟨hj_eq, hk'⟩
  · by_cases hrn : ((ofLex q).2 : ℕ) + 1 < n
    · refine Submodule.subset_span ⟨toLex ((ofLex q).1, ⟨((ofLex q).2 : ℕ) + 1, hrn⟩), ?_, rfl⟩
      rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff]; exact Or.inl hj'
    · rw [show ((ofLex q).2 : ℕ) + 1 = n by omega]
      exact pow_card_mulVec_col_mem_span_hermite hj' ⟨k + 1, hk⟩
  · have hk'' : ((ofLex q).2 : ℕ) < k := hk'
    refine Submodule.subset_span ⟨toLex (j, ⟨((ofLex q).2 : ℕ) + 1, by omega⟩), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff]; exact Or.inr ⟨rfl, Fin.lt_def.mpr (by dsimp; omega)⟩
    · dsimp only [ofLex_toLex, Fin.val_mk]; rw [hj_eq]

/-- Downward closure of Hermite pivots: `(j, k)` is a Hermite pivot iff
`(k : ℕ) < hermiteIndices A B j`. -/
@[simp, grind =]
theorem isHermitePivot_iff_val_lt (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) (k : Fin n) : IsHermitePivot A B j k ↔ (k : ℕ) < hermiteIndices A B j := by
  rw [hermiteIndices_def]
  exact fin_pred_iff_val_lt_card
    (fun hab hb ↦ fin_downward_of_succ (P := fun k ↦ IsHermitePivot A B j k)
      (fun _ hk ↦ isHermitePivot_downward_succ hk) hab hb) k

/-- Every Hermite index is at most the state dimension `n`. -/
theorem hermiteIndices_le (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (j : Fin m) : hermiteIndices A B j ≤ n := by
  rw [hermiteIndices_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private def hermitePivotEquiv (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    (Σ j : Fin m, Fin (hermiteIndices A B j)) ≃
      Submodule.greedyPivotSet K
        (fun p : Lex (Fin m × Fin n) ↦ A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) where
  toFun p :=
    ⟨toLex (p.1, ⟨(p.2 : ℕ), Nat.lt_of_lt_of_le p.2.isLt (hermiteIndices_le A B p.1)⟩),
      Submodule.mem_greedyPivotSet.mpr ((isHermitePivot_iff_val_lt A B p.1 _).mpr p.2.isLt)⟩
  invFun q := ⟨(ofLex q.val).1, ⟨((ofLex q.val).2 : ℕ),
    (isHermitePivot_iff_val_lt A B (ofLex q.val).1 (ofLex q.val).2).mp
      (Submodule.mem_greedyPivotSet.mp q.property)⟩⟩
  left_inv p := by rcases p with ⟨j, l⟩; rfl
  right_inv q := by rcases q with ⟨p, hp⟩; rfl

/-- The Hermite basis vectors `{ A ^ l *ᵥ B.col j | j : Fin m, l < h j }` are linearly
independent over `K`. -/
theorem linearIndependent_hermiteBasis (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) :
    LinearIndependent K (fun p : Σ j : Fin m, Fin (hermiteIndices A B j) ↦
      A ^ (p.2 : ℕ) *ᵥ B.col p.1) :=
  (Submodule.linearIndependent_greedyPivotSet (K := K) _).comp
    (hermitePivotEquiv A B) (hermitePivotEquiv A B).injective

/-- The Hermite basis vectors span `Matrix.controllabilitySubspace A B`. -/
theorem span_hermiteBasis (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Submodule.span K (Set.range fun p : Σ j : Fin m, Fin (hermiteIndices A B j) ↦
        A ^ (p.2 : ℕ) *ᵥ B.col p.1) = controllabilitySubspace A B := by
  let v : Lex (Fin m × Fin n) → (Fin n → K) := fun p ↦ A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1
  have hrange : Set.range (fun p : Σ j : Fin m, Fin (hermiteIndices A B j) ↦
      A ^ (p.2 : ℕ) *ᵥ B.col p.1) =
      v '' (Submodule.greedyPivotSet K v : Set (Lex (Fin m × Fin n))) := by
    ext x; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Submodule.mem_greedyPivotSet, v]
    refine ⟨fun ⟨⟨j, l⟩, hx⟩ ↦ ?_, fun ⟨q, hq, hqx⟩ ↦ ?_⟩
    · have hl : (l : ℕ) < n := Nat.lt_of_lt_of_le l.isLt (hermiteIndices_le A B j)
      exact ⟨toLex (j, ⟨(l : ℕ), hl⟩), (isHermitePivot_iff_val_lt A B j ⟨l, hl⟩).mpr l.isLt, hx⟩
    · exact ⟨⟨(ofLex q).1, ⟨((ofLex q).2 : ℕ),
        (isHermitePivot_iff_val_lt A B (ofLex q).1 (ofLex q).2).mp hq⟩⟩, hqx⟩
  have hswap : Set.range v = Set.range (fun p : Lex (Fin n × Fin m) ↦
      A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) := by
    ext x; simp only [Set.mem_range, v]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨toLex ((ofLex p).2, (ofLex p).1), hp⟩,
      fun ⟨p, hp⟩ ↦ ⟨toLex ((ofLex p).2, (ofLex p).1), hp⟩⟩
  rw [hrange, Submodule.span_greedyPivotSet, hswap, span_kroneckerVec_eq_controllabilitySubspace]

/-- The sum of the Hermite indices equals `Matrix.controllabilityRank A B`. -/
theorem sum_hermiteIndices_eq_controllabilityRank (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) : ∑ j : Fin m, hermiteIndices A B j = controllabilityRank A B :=
  sum_eq_controllabilityRank_of_basis (hermiteIndices A B)
    (linearIndependent_hermiteBasis A B) (span_hermiteBasis A B)

/-- `(A, B)` is controllable if and only if the Hermite indices sum to `n`. -/
theorem sum_hermiteIndices_eq_iff_isControllable (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) :
    ∑ j : Fin m, hermiteIndices A B j = n ↔ IsControllable A B := by
  rw [sum_hermiteIndices_eq_controllabilityRank]
  simpa [Fintype.card_fin] using controllabilityRank_eq_card_iff_isControllable A B

/-- For a single-input system (`Fin 1`), the sole Hermite index equals `controllabilityRank`. -/
theorem hermiteIndices_fin_one (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin 1) K) :
    hermiteIndices A B = fun _ ↦ controllabilityRank A B := by
  ext j; fin_cases j; simpa [Fin.sum_univ_one] using sum_hermiteIndices_eq_controllabilityRank A B

/-- For a single-input system (`Fin 1`), the Kronecker and Hermite indices coincide. -/
theorem kroneckerIndices_eq_hermiteIndices_fin_one (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin 1) K) : kroneckerIndices A B = hermiteIndices A B := by
  rw [kroneckerIndices_fin_one, hermiteIndices_fin_one]

end HermiteIndices

/-! ### 3. Basis matrices, Kronecker dependency, and Hermite companion block form -/

section BasisMatrices

/-- Canonical sigma-block equivalence `(Σ j : Fin m, Fin (κ j)) ≃ Fin n` whenever
`∑ j, κ j = n`. -/
def blockFinEquiv {m n : ℕ} (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    (Σ j : Fin m, Fin (κ j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)

/-- Definitional unfolding of `Matrix.blockFinEquiv`. -/
theorem blockFinEquiv_def {m n : ℕ} (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    blockFinEquiv κ hsum = finSigmaFinEquiv.trans (finCongr hsum) := rfl

/-- Evaluation of `Matrix.blockFinEquiv`. -/
@[simp, grind =]
theorem blockFinEquiv_apply {m n : ℕ} (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (p : Σ j : Fin m, Fin (κ j)) :
    blockFinEquiv κ hsum p = Fin.cast hsum (finSigmaFinEquiv p) := rfl

variable {K : Type*} [Field K] {n m : ℕ}

private lemma basisMatrix_isUnit_det {κ : Fin m → ℕ} (hsum : ∑ j, κ j = n)
    {f : (Σ j : Fin m, Fin (κ j)) → (Fin n → K)} (hli : LinearIndependent K f) :
    IsUnit (Matrix.of fun r c ↦ f ((blockFinEquiv κ hsum).symm c) r).det := by
  let e := blockFinEquiv κ hsum
  let V : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦ f (e.symm c) r
  have hcomp : V.col ∘ e = f := by
    ext p r; change f (e.symm (e p)) r = f p r; rw [e.symm_apply_apply]
  exact (Matrix.isUnit_iff_isUnit_det V).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp ((linearIndependent_equiv e).mp (hcomp ▸ hli)))

private lemma basisMatrix_inv_mulVec_eq_zero_of_mem_span {ι : Type*} [LinearOrder ι] [Fintype ι]
    {v : ι → Fin n → K} {κ : Fin m → ℕ} (hsum : ∑ j, κ j = n)
    (epiv : (Σ j : Fin m, Fin (κ j)) ≃ Submodule.greedyPivotSet K v)
    {V : Matrix (Fin n) (Fin n) K} (hVdet : IsUnit V.det)
    (hcol : ∀ p, V.col (blockFinEquiv κ hsum p) = v (epiv p).val)
    {w : Fin n → K} {p₀ : ι} (hw : w ∈ Submodule.span K (v '' {q : ι | q < p₀}))
    {p : Σ j : Fin m, Fin (κ j)} (hp : p₀ ≤ (epiv p).val) :
    (V⁻¹ *ᵥ w) (blockFinEquiv κ hsum p) = 0 := by
  let e := blockFinEquiv κ hsum
  let c : ι → K := fun q ↦
    if hq : q ∈ Submodule.greedyPivotSet K v then (V⁻¹ *ᵥ w) (e (epiv.symm ⟨q, hq⟩)) else 0
  have hsum_c : ∑ q ∈ Submodule.greedyPivotSet K v, c q • v q = w := by
    have h1 : ∑ q ∈ Submodule.greedyPivotSet K v, c q • v q =
        ∑ q : Submodule.greedyPivotSet K v, (V⁻¹ *ᵥ w) (e (epiv.symm q)) • v q.val := by
      rw [← Finset.sum_coe_sort (Submodule.greedyPivotSet K v)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [c]; split_ifs with hq
      · rfl
      · exact absurd q.property hq
    rw [h1, ← Equiv.sum_comp epiv]
    have h2 : ∑ a : Σ j, Fin (κ j), (V⁻¹ *ᵥ w) (e (epiv.symm (epiv a))) • v (epiv a).val =
        ∑ a : Σ j, Fin (κ j), (V⁻¹ *ᵥ w) (e a) • V.col (e a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [epiv.symm_apply_apply, hcol a]
    rw [h2, Equiv.sum_comp e (fun col ↦ (V⁻¹ *ᵥ w) col • V.col col)]
    have hmul : (∑ col : Fin n, (V⁻¹ *ᵥ w) col • V.col col) = V *ᵥ (V⁻¹ *ᵥ w) := by
      ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hmul, mulVec_mulVec, mul_nonsing_inv V hVdet, one_mulVec]
  have hzero := Submodule.eq_zero_of_sum_smul_greedyPivotSet_mem_span_Iio
    (hsum_c.symm ▸ hw) (epiv p).property hp
  dsimp only [c] at hzero; split_ifs at hzero with hq
  · simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using hzero
  · exact absurd (epiv p).property hq

/-- The `n × n` Kronecker basis matrix whose `e ⟨j, l⟩`-th column is `A ^ l *ᵥ B.col j`,
where `e := blockFinEquiv (kroneckerIndices A B) hsum`. -/
noncomputable def kroneckerBasisMatrix (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, kroneckerIndices A B j = n) :
    Matrix (Fin n) (Fin n) K :=
  let e := blockFinEquiv (kroneckerIndices A B) hsum
  Matrix.of fun r c ↦ (A ^ ((e.symm c).2 : ℕ) *ᵥ B.col (e.symm c).1) r

/-- Definitional unfolding of `Matrix.kroneckerBasisMatrix`. -/
theorem kroneckerBasisMatrix_def (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hsum : ∑ j, kroneckerIndices A B j = n) :
    kroneckerBasisMatrix A B hsum = let e := blockFinEquiv (kroneckerIndices A B) hsum
      Matrix.of fun r c ↦ (A ^ ((e.symm c).2 : ℕ) *ᵥ B.col (e.symm c).1) r := rfl

/-- Column evaluation of `Matrix.kroneckerBasisMatrix`. -/
theorem kroneckerBasisMatrix_col (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hsum : ∑ j, kroneckerIndices A B j = n)
    (p : Σ j : Fin m, Fin (kroneckerIndices A B j)) :
    (kroneckerBasisMatrix A B hsum).col (blockFinEquiv (kroneckerIndices A B) hsum p) =
      A ^ (p.2 : ℕ) *ᵥ B.col p.1 := by
  let e := blockFinEquiv (kroneckerIndices A B) hsum
  ext r; change (A ^ ((e.symm (e p)).2 : ℕ) *ᵥ B.col (e.symm (e p)).1) r = _
  rw [e.symm_apply_apply]

/-- Multiplying `Matrix.kroneckerBasisMatrix` by `Pi.single (e p) 1` yields
`A ^ p.2 *ᵥ B.col p.1`. -/
theorem kroneckerBasisMatrix_mulVec_single (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, kroneckerIndices A B j = n)
    (p : Σ j : Fin m, Fin (kroneckerIndices A B j)) :
    kroneckerBasisMatrix A B hsum *ᵥ Pi.single (blockFinEquiv (kroneckerIndices A B) hsum p) 1 =
      A ^ (p.2 : ℕ) *ᵥ B.col p.1 := by rw [mulVec_single_one, kroneckerBasisMatrix_col]

/-- The Kronecker basis matrix of a controllable pair has unit determinant. -/
theorem isUnit_det_kroneckerBasisMatrix (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, kroneckerIndices A B j = n) :
    IsUnit (kroneckerBasisMatrix A B hsum).det :=
  basisMatrix_isUnit_det hsum (linearIndependent_kroneckerBasis A B)

/-- **Kronecker dependency relation**: `A ^ (κ i) *ᵥ B.col i` lies in the `K`-span of
Kronecker basis vectors `A ^ l *ᵥ B.col j` with `l < κ i` or `(l = κ i ∧ j < i)`. -/
theorem pow_mulVec_col_mem_span_kronecker (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (i : Fin m) :
    A ^ (kroneckerIndices A B i) *ᵥ B.col i ∈ Submodule.span K
      ((fun p : Σ j : Fin m, Fin (kroneckerIndices A B j) ↦ A ^ (p.2 : ℕ) *ᵥ B.col p.1) ''
        {p | (p.2 : ℕ) < kroneckerIndices A B i ∨
          ((p.2 : ℕ) = kroneckerIndices A B i ∧ p.1 < i)}) := by
  by_cases hlt : kroneckerIndices A B i < n
  · have hnot : ¬ IsKroneckerPivot A B ⟨kroneckerIndices A B i, hlt⟩ i := by
      rw [isKroneckerPivot_iff_val_lt]; exact lt_irrefl _
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def, not_not,
      ← Submodule.span_greedyPivotSet_Iio] at hnot
    dsimp only [ofLex_toLex, Fin.val_mk] at hnot
    refine Submodule.span_le.mpr ?_ hnot
    rintro _ ⟨q, ⟨hq_piv, hq_lt⟩, rfl⟩
    have hq_val : ((ofLex q).1 : ℕ) < kroneckerIndices A B (ofLex q).2 :=
      (isKroneckerPivot_iff_val_lt A B _ _).mp (Submodule.mem_greedyPivotSet.mp hq_piv)
    have hq_lex : ((ofLex q).1 : ℕ) < kroneckerIndices A B i ∨
        (((ofLex q).1 : ℕ) = kroneckerIndices A B i ∧ (ofLex q).2 < i) := by
      rw [Prod.Lex.lt_iff, Fin.lt_def] at hq_lt
      exact hq_lt.imp id fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩
    exact Submodule.subset_span ⟨⟨(ofLex q).2, ⟨((ofLex q).1 : ℕ), hq_val⟩⟩, hq_lex, rfl⟩
  · have heqn : kroneckerIndices A B i = n :=
      le_antisymm (kroneckerIndices_le A B i) (not_lt.mp hlt)
    have hcol : (A ^ n * B) *ᵥ Pi.single i (1 : K) = A ^ n *ᵥ B.col i := by
      rw [← mulVec_mulVec, mulVec_single_one]
    have hmem : A ^ n *ᵥ B.col i ∈ controllabilitySubspace A B := by
      rw [← hcol, controllabilitySubspace_eq_reachableSubmodule]
      exact pow_mul_mulVec_mem_reachableSubmodule A B n _
    rw [← span_kroneckerBasis A B] at hmem; rw [heqn]
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨p, rfl⟩
    exact ⟨p, Or.inl (Nat.lt_of_lt_of_le p.2.isLt (kroneckerIndices_le A B p.1)), rfl⟩

/-- **Kronecker coordinate vanishing**: in the Kronecker basis, all coordinates `(j, l)` of
`A ^ (κ i) *ᵥ B.col i` with `κ i < l` or `(l = κ i ∧ i ≤ j)` vanish. -/
theorem inv_kroneckerBasisMatrix_mulVec_apply_eq_zero (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, kroneckerIndices A B j = n)
    (i j : Fin m) (l : Fin (kroneckerIndices A B j))
    (hge : kroneckerIndices A B i < (l : ℕ) ∨ ((l : ℕ) = kroneckerIndices A B i ∧ i ≤ j)) :
    ((kroneckerBasisMatrix A B hsum)⁻¹ *ᵥ (A ^ (kroneckerIndices A B i) *ᵥ B.col i))
      (blockFinEquiv (kroneckerIndices A B) hsum ⟨j, l⟩) = 0 := by
  by_cases hlt : kroneckerIndices A B i < n
  · have hnot : ¬ IsKroneckerPivot A B ⟨kroneckerIndices A B i, hlt⟩ i := by
      rw [isKroneckerPivot_iff_val_lt]; exact lt_irrefl _
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def, not_not] at hnot
    dsimp only [ofLex_toLex, Fin.val_mk] at hnot
    refine basisMatrix_inv_mulVec_eq_zero_of_mem_span hsum (kroneckerPivotEquiv A B)
      (isUnit_det_kroneckerBasisMatrix A B hsum)
      (fun p ↦ kroneckerBasisMatrix_col A B hsum p) hnot ?_
    rw [Prod.Lex.le_iff]
    exact hge.elim (fun h1 ↦ Or.inl (Fin.lt_def.mpr h1)) fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext h1.symm, h2⟩
  · have heqn : kroneckerIndices A B i = n :=
      le_antisymm (kroneckerIndices_le A B i) (not_lt.mp hlt)
    have hln : (l : ℕ) < n := Nat.lt_of_lt_of_le l.isLt (kroneckerIndices_le A B j)
    exfalso; rcases hge with h1 | ⟨h1, _⟩ <;> omega

/-- The `n × n` Hermite basis matrix whose `e ⟨j, l⟩`-th column is `A ^ l *ᵥ B.col j`,
where `e := blockFinEquiv (hermiteIndices A B) hsum`. -/
noncomputable def hermiteBasisMatrix (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n) :
    Matrix (Fin n) (Fin n) K :=
  let e := blockFinEquiv (hermiteIndices A B) hsum
  Matrix.of fun r c ↦ (A ^ ((e.symm c).2 : ℕ) *ᵥ B.col (e.symm c).1) r

/-- Definitional unfolding of `Matrix.hermiteBasisMatrix`. -/
theorem hermiteBasisMatrix_def (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hsum : ∑ j, hermiteIndices A B j = n) :
    hermiteBasisMatrix A B hsum = let e := blockFinEquiv (hermiteIndices A B) hsum
      Matrix.of fun r c ↦ (A ^ ((e.symm c).2 : ℕ) *ᵥ B.col (e.symm c).1) r := rfl

/-- Column evaluation of `Matrix.hermiteBasisMatrix`. -/
theorem hermiteBasisMatrix_col (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hsum : ∑ j, hermiteIndices A B j = n) (p : Σ j : Fin m, Fin (hermiteIndices A B j)) :
    (hermiteBasisMatrix A B hsum).col (blockFinEquiv (hermiteIndices A B) hsum p) =
      A ^ (p.2 : ℕ) *ᵥ B.col p.1 := by
  let e := blockFinEquiv (hermiteIndices A B) hsum
  ext r; change (A ^ ((e.symm (e p)).2 : ℕ) *ᵥ B.col (e.symm (e p)).1) r = _
  rw [e.symm_apply_apply]

/-- Multiplying `Matrix.hermiteBasisMatrix` by `Pi.single (e p) 1` yields
`A ^ p.2 *ᵥ B.col p.1`. -/
theorem hermiteBasisMatrix_mulVec_single (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n)
    (p : Σ j : Fin m, Fin (hermiteIndices A B j)) :
    hermiteBasisMatrix A B hsum *ᵥ Pi.single (blockFinEquiv (hermiteIndices A B) hsum p) 1 =
      A ^ (p.2 : ℕ) *ᵥ B.col p.1 := by rw [mulVec_single_one, hermiteBasisMatrix_col]

/-- The Hermite basis matrix of a controllable pair has unit determinant. -/
theorem isUnit_det_hermiteBasisMatrix (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n) :
    IsUnit (hermiteBasisMatrix A B hsum).det :=
  basisMatrix_isUnit_det hsum (linearIndependent_hermiteBasis A B)

/-- **Hermite companion block subdiagonal shift (vector form)**: inside block `j`, if
`l + 1 < h j`, `V⁻¹ * A * V` maps the `(j, l)` standard basis vector to `(j, l + 1)`. -/
theorem inv_mul_hermiteBasisMatrix_mulVec_single (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n)
    {j : Fin m} {l : Fin (hermiteIndices A B j)} (hl : (l : ℕ) + 1 < hermiteIndices A B j) :
    ((hermiteBasisMatrix A B hsum)⁻¹ * A * hermiteBasisMatrix A B hsum) *ᵥ
        Pi.single (blockFinEquiv (hermiteIndices A B) hsum ⟨j, l⟩) 1 =
      Pi.single (blockFinEquiv (hermiteIndices A B) hsum ⟨j, ⟨(l : ℕ) + 1, hl⟩⟩) 1 := by
  let V := hermiteBasisMatrix A B hsum
  let e := blockFinEquiv (hermiteIndices A B) hsum
  calc (V⁻¹ * A * V) *ᵥ Pi.single (e ⟨j, l⟩) 1
      = V⁻¹ *ᵥ (A *ᵥ (V *ᵥ Pi.single (e ⟨j, l⟩) 1)) := by
          simp only [Matrix.mul_assoc, ← mulVec_mulVec]
    _ = V⁻¹ *ᵥ (A ^ ((l : ℕ) + 1) *ᵥ B.col j) := by
          rw [hermiteBasisMatrix_mulVec_single, pow_succ', ← mulVec_mulVec]
    _ = V⁻¹ *ᵥ (V *ᵥ Pi.single (e ⟨j, ⟨(l : ℕ) + 1, hl⟩⟩) 1) := by
          rw [hermiteBasisMatrix_mulVec_single]
    _ = Pi.single (e ⟨j, ⟨(l : ℕ) + 1, hl⟩⟩) 1 := by
          rw [mulVec_mulVec, nonsing_inv_mul V (isUnit_det_hermiteBasisMatrix A B hsum), one_mulVec]

/-- **Hermite companion block subdiagonal shift (entrywise form)**: inside block `j`, if
`l + 1 < h j`, column `e ⟨j, l⟩` of `V⁻¹ * A * V` is `Pi.single (e ⟨j, l + 1⟩) 1`. -/
theorem inv_mul_hermiteBasisMatrix_apply_of_add_one_lt (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n)
    (p : Σ j : Fin m, Fin (hermiteIndices A B j))
    {j : Fin m} {l : Fin (hermiteIndices A B j)} (hl : (l : ℕ) + 1 < hermiteIndices A B j) :
    ((hermiteBasisMatrix A B hsum)⁻¹ * A * hermiteBasisMatrix A B hsum)
        (blockFinEquiv (hermiteIndices A B) hsum p)
        (blockFinEquiv (hermiteIndices A B) hsum ⟨j, l⟩) =
      if p = ⟨j, ⟨(l : ℕ) + 1, hl⟩⟩ then 1 else 0 := by
  have hcol := congrFun (inv_mul_hermiteBasisMatrix_mulVec_single A B hsum hl)
    (blockFinEquiv (hermiteIndices A B) hsum p)
  rw [mulVec_single_one] at hcol
  simpa [Pi.single_apply, Equiv.apply_eq_iff_eq] using hcol

/-- **Hermite companion block upper-triangularity**: `V⁻¹ * A * V` vanishes below the block
diagonal, i.e., at rows `(j', l')` and columns `(j, l)` whenever `j < j'`. -/
theorem inv_mul_hermiteBasisMatrix_apply_eq_zero_of_lt (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n)
    {j j' : Fin m} (hjj' : j < j') (l : Fin (hermiteIndices A B j))
    (l' : Fin (hermiteIndices A B j')) :
    ((hermiteBasisMatrix A B hsum)⁻¹ * A * hermiteBasisMatrix A B hsum)
        (blockFinEquiv (hermiteIndices A B) hsum ⟨j', l'⟩)
        (blockFinEquiv (hermiteIndices A B) hsum ⟨j, l⟩) = 0 := by
  let V := hermiteBasisMatrix A B hsum; let e := blockFinEquiv (hermiteIndices A B) hsum
  by_cases hl : (l : ℕ) + 1 < hermiteIndices A B j
  · rw [inv_mul_hermiteBasisMatrix_apply_of_add_one_lt A B hsum ⟨j', l'⟩ hl]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (congrArg Sigma.fst heq) hjj'.ne'
  · have hlj : (l : ℕ) < hermiteIndices A B j := l.isLt
    have hl_eq : (l : ℕ) + 1 = hermiteIndices A B j := by omega
    have hentry : (V⁻¹ * A * V) (e ⟨j', l'⟩) (e ⟨j, l⟩) =
        (V⁻¹ *ᵥ (A ^ hermiteIndices A B j *ᵥ B.col j)) (e ⟨j', l'⟩) := by
      calc (V⁻¹ * A * V) (e ⟨j', l'⟩) (e ⟨j, l⟩)
          = ((V⁻¹ * A * V) *ᵥ Pi.single (e ⟨j, l⟩) 1) (e ⟨j', l'⟩) := by rw [mulVec_single_one]; rfl
        _ = (V⁻¹ *ᵥ (A *ᵥ (V *ᵥ Pi.single (e ⟨j, l⟩) 1))) (e ⟨j', l'⟩) := by
              rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = (V⁻¹ *ᵥ (A ^ hermiteIndices A B j *ᵥ B.col j)) (e ⟨j', l'⟩) := by
              rw [hermiteBasisMatrix_mulVec_single]; dsimp only
              rw [show A *ᵥ (A ^ (l : ℕ) *ᵥ B.col j) = A ^ hermiteIndices A B j *ᵥ B.col j by
                rw [mulVec_mulVec, ← pow_succ', hl_eq]]
    rw [hentry]
    by_cases hjn : hermiteIndices A B j < n
    · have hnot : ¬ IsHermitePivot A B j ⟨hermiteIndices A B j, hjn⟩ := by
        rw [isHermitePivot_iff_val_lt]; exact lt_irrefl _
      rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not] at hnot
      dsimp only [ofLex_toLex, Fin.val_mk] at hnot
      exact basisMatrix_inv_mulVec_eq_zero_of_mem_span hsum (hermitePivotEquiv A B)
        (isUnit_det_hermiteBasisMatrix A B hsum)
        (fun p ↦ hermiteBasisMatrix_col A B hsum p) hnot (Prod.Lex.le_iff.mpr (Or.inl hjj'))
    · have heqn : hermiteIndices A B j = n :=
        le_antisymm (hermiteIndices_le A B j) (not_lt.mp hjn)
      have hln : (l' : ℕ) < n := Nat.lt_of_lt_of_le l'.isLt (hermiteIndices_le A B j')
      rw [heqn]
      exact basisMatrix_inv_mulVec_eq_zero_of_mem_span hsum (hermitePivotEquiv A B)
        (isUnit_det_hermiteBasisMatrix A B hsum)
        (fun p ↦ hermiteBasisMatrix_col A B hsum p)
        (pow_card_mulVec_col_mem_span_hermite hjj' ⟨(l' : ℕ), hln⟩) le_rfl

/-- **Hermite companion input columns (positive index)**: if `0 < h j`, then the `j`-th column of
`V⁻¹ * B` is the first standard basis vector of block `j`. -/
theorem inv_hermiteBasisMatrix_mul_col_of_pos (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n)
    {j : Fin m} (hh : 0 < hermiteIndices A B j) :
    ((hermiteBasisMatrix A B hsum)⁻¹ * B).col j =
      Pi.single (blockFinEquiv (hermiteIndices A B) hsum ⟨j, ⟨0, hh⟩⟩) 1 := by
  let V := hermiteBasisMatrix A B hsum
  have hBcol : ((hermiteBasisMatrix A B hsum)⁻¹ * B).col j = V⁻¹ *ᵥ B.col j := by
    ext r; simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  calc ((hermiteBasisMatrix A B hsum)⁻¹ * B).col j
      = V⁻¹ *ᵥ (A ^ 0 *ᵥ B.col j) := by rw [hBcol, pow_zero, one_mulVec]
    _ = V⁻¹ *ᵥ (V *ᵥ Pi.single (blockFinEquiv (hermiteIndices A B) hsum ⟨j, ⟨0, hh⟩⟩) 1) := by
          rw [hermiteBasisMatrix_mulVec_single]
    _ = Pi.single (blockFinEquiv (hermiteIndices A B) hsum ⟨j, ⟨0, hh⟩⟩) 1 := by
          rw [mulVec_mulVec, nonsing_inv_mul V (isUnit_det_hermiteBasisMatrix A B hsum), one_mulVec]

/-- **Hermite companion input columns (zero index)**: if `h j = 0`, then the `j`-th column of
`V⁻¹ * B` vanishes in block `j'` for all `j ≤ j'`. -/
theorem inv_hermiteBasisMatrix_mul_apply_of_eq_zero (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hsum : ∑ j, hermiteIndices A B j = n)
    {j j' : Fin m} (hh : hermiteIndices A B j = 0) (hjj' : j ≤ j')
    (l' : Fin (hermiteIndices A B j')) :
    ((hermiteBasisMatrix A B hsum)⁻¹ * B)
        (blockFinEquiv (hermiteIndices A B) hsum ⟨j', l'⟩) j = 0 := by
  let V := hermiteBasisMatrix A B hsum; let e := blockFinEquiv (hermiteIndices A B) hsum
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) l'.isLt)
    (hermiteIndices_le A B j')
  have hnot : ¬ IsHermitePivot A B j ⟨0, hn⟩ := by rw [isHermitePivot_iff_val_lt, hh]; simp
  rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not] at hnot
  dsimp only [ofLex_toLex, Fin.val_mk] at hnot
  have hBcol : (V⁻¹ * B) (e ⟨j', l'⟩) j = (V⁻¹ *ᵥ (A ^ 0 *ᵥ B.col j)) (e ⟨j', l'⟩) := by
    rw [pow_zero, one_mulVec]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [show ((hermiteBasisMatrix A B hsum)⁻¹ * B) (e ⟨j', l'⟩) j =
      (V⁻¹ *ᵥ (A ^ 0 *ᵥ B.col j)) (e ⟨j', l'⟩) from hBcol]
  refine basisMatrix_inv_mulVec_eq_zero_of_mem_span hsum (hermitePivotEquiv A B)
    (isUnit_det_hermiteBasisMatrix A B hsum) (fun p ↦ hermiteBasisMatrix_col A B hsum p) hnot ?_
  rw [Prod.Lex.le_iff]
  exact hjj'.lt_or_eq.elim Or.inl fun h ↦ Or.inr ⟨h, Fin.le_def.mpr (Nat.zero_le _)⟩

end BasisMatrices

/-! ### 4. Feedback and similarity invariance -/

section FeedbackInvariance
variable {K : Type*} [Field K] {n m : ℕ}

private lemma pow_add_mul_mulVec_sub_mem_span {A : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin n) (Fin m) K} (F : Matrix (Fin m) (Fin n) K) (k : ℕ) (j : Fin m) :
    (A + B * F) ^ k *ᵥ B.col j - A ^ k *ᵥ B.col j ∈
      Submodule.span K (Set.range fun q : {r : ℕ // r < k} × Fin m ↦ A ^ q.1.val *ᵥ B.col q.2) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h1 : (A + B * F) ^ (k + 1) *ᵥ B.col j =
        A *ᵥ ((A + B * F) ^ k *ᵥ B.col j) + B *ᵥ (F *ᵥ ((A + B * F) ^ k *ᵥ B.col j)) := by
      rw [pow_succ', ← mulVec_mulVec, add_mulVec, ← mulVec_mulVec]
    have h2 : A ^ (k + 1) *ᵥ B.col j = A *ᵥ (A ^ k *ᵥ B.col j) := by
      rw [pow_succ', ← mulVec_mulVec]
    rw [h1, h2, show A *ᵥ ((A + B * F) ^ k *ᵥ B.col j) +
        B *ᵥ (F *ᵥ ((A + B * F) ^ k *ᵥ B.col j)) - A *ᵥ (A ^ k *ᵥ B.col j) =
        A *ᵥ ((A + B * F) ^ k *ᵥ B.col j - A ^ k *ᵥ B.col j) +
        B *ᵥ (F *ᵥ ((A + B * F) ^ k *ᵥ B.col j)) by rw [mulVec_sub]; abel]
    refine add_mem ?_ ?_
    · have hmap := Submodule.mem_map_of_mem (f := A.mulVecLin) (ih j)
      rw [Submodule.map_span] at hmap; refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨_, ⟨⟨⟨r, hr⟩, s⟩, rfl⟩, rfl⟩
      dsimp only; rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ']
      exact Submodule.subset_span ⟨⟨⟨r + 1, Nat.succ_lt_succ hr⟩, s⟩, rfl⟩
    · have hsum : B *ᵥ (F *ᵥ ((A + B * F) ^ k *ᵥ B.col j)) =
          ∑ s : Fin m, (F *ᵥ ((A + B * F) ^ k *ᵥ B.col j)) s • (A ^ 0 *ᵥ B.col s) := by
        ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨0, Nat.succ_pos k⟩, s⟩, rfl⟩)

private lemma isKroneckerPivot_add_mul_iff (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (F : Matrix (Fin m) (Fin n) K) (k : Fin n) (j : Fin m) :
    IsKroneckerPivot (A + B * F) B k j ↔ IsKroneckerPivot A B k j := by
  let v : Matrix (Fin n) (Fin n) K → Lex (Fin n × Fin m) → (Fin n → K) :=
    fun M p ↦ M ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2
  have hle : ∀ (M : Matrix (Fin n) (Fin n) K) (G : Matrix (Fin m) (Fin n) K)
      (S : Set (Lex (Fin n × Fin m))),
      (∀ q ∈ S, ∀ r : ℕ, ∀ s : Fin m, r < ((ofLex q).1 : ℕ) →
        ∃ hrn : r < n, toLex (⟨r, hrn⟩, s) ∈ S) →
      Submodule.span K (v (M + B * G) '' S) ≤ Submodule.span K (v M '' S) := by
    intro M G S hS; refine Submodule.span_le.mpr ?_; rintro _ ⟨q, hqS, rfl⟩
    have hdiff := pow_add_mul_mulVec_sub_mem_span (A := M) (B := B) G
      ((ofLex q).1 : ℕ) (ofLex q).2
    have hsub : Submodule.span K (Set.range fun t : {r : ℕ // r < ((ofLex q).1 : ℕ)} × Fin m ↦
          M ^ t.1.val *ᵥ B.col t.2) ≤ Submodule.span K (v M '' S) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨⟨r, hr⟩, s⟩, rfl⟩
      obtain ⟨hrn, hrS⟩ := hS q hqS r s hr
      exact Submodule.subset_span ⟨toLex (⟨r, hrn⟩, s), hrS, rfl⟩
    simpa [v, sub_add_cancel] using add_mem (hsub hdiff) (Submodule.subset_span ⟨q, hqS, rfl⟩)
  have heq : ∀ (S : Set (Lex (Fin n × Fin m))),
      (∀ q ∈ S, ∀ r : ℕ, ∀ s : Fin m, r < ((ofLex q).1 : ℕ) →
        ∃ hrn : r < n, toLex (⟨r, hrn⟩, s) ∈ S) →
      Submodule.span K (v (A + B * F) '' S) = Submodule.span K (v A '' S) := by
    intro S hS; refine le_antisymm (hle A F S hS) ?_
    have hneg := hle (A + B * F) (-F) S hS; rwa [Matrix.mul_neg, add_neg_cancel_right] at hneg
  refine Submodule.isGreedyPivot_congr_span
    (fun p ↦ heq {q | q < p} fun q hq r s hr ↦ by
      refine ⟨Nat.lt_trans hr (ofLex q).1.isLt, ?_⟩
      rw [Set.mem_ofPred_eq] at hq ⊢; refine lt_trans ?_ hq
      rw [Prod.Lex.lt_iff]; exact Or.inl (Fin.lt_def.mpr hr))
    (fun p ↦ heq {q | q ≤ p} fun q hq r s hr ↦ by
      refine ⟨Nat.lt_trans hr (ofLex q).1.isLt, ?_⟩
      rw [Set.mem_ofPred_eq] at hq ⊢; refine le_of_lt (lt_of_lt_of_le ?_ hq)
      rw [Prod.Lex.lt_iff]; exact Or.inl (Fin.lt_def.mpr hr))
    (toLex (k, j))

private lemma isKroneckerPivot_mul_right_of_isUpperTriangular
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {U : Matrix (Fin m) (Fin m) K} (hUdet : IsUnit U.det) (hU : U.IsUpperTriangular)
    (k : Fin n) (j : Fin m) : IsKroneckerPivot A (B * U) k j ↔ IsKroneckerPivot A B k j := by
  let v : Matrix (Fin n) (Fin m) K → Lex (Fin n × Fin m) → (Fin n → K) :=
    fun M p ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ M.col (ofLex p).2
  have hle : ∀ (M : Matrix (Fin n) (Fin m) K) (W : Matrix (Fin m) (Fin m) K),
      W.IsUpperTriangular → ∀ (S : Set (Lex (Fin n × Fin m))),
      (∀ q ∈ S, ∀ s ≤ (ofLex q).2, toLex ((ofLex q).1, s) ∈ S) →
      Submodule.span K (v (M * W) '' S) ≤ Submodule.span K (v M '' S) := by
    intro M W hW S hS; refine Submodule.span_le.mpr ?_; rintro _ ⟨q, hqS, rfl⟩
    have hcol : (M * W).col (ofLex q).2 = ∑ s : Fin m, W s (ofLex q).2 • M.col s := by
      ext r; simp [Matrix.mul_apply, mul_comm]
    have hmul : A ^ ((ofLex q).1 : ℕ) *ᵥ (M * W).col (ofLex q).2 =
        ∑ s : Fin m, W s (ofLex q).2 • (A ^ ((ofLex q).1 : ℕ) *ᵥ M.col s) := by
      rw [hcol, mulVec_sum]; exact Finset.sum_congr rfl fun s _ ↦ mulVec_smul _ _ _
    dsimp only [v]; rw [hmul]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hs : s ≤ (ofLex q).2
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨toLex ((ofLex q).1, s), hS q hqS s hs, rfl⟩)
    · rw [hW (not_le.mp hs), zero_smul]; exact Submodule.zero_mem _
  have hUinv_tri : U⁻¹.IsUpperTriangular := by
    let _ : Invertible U := Matrix.invertibleOfIsUnitDet U hUdet
    exact Matrix.blockTriangular_inv_of_blockTriangular hU
  have heq : ∀ (S : Set (Lex (Fin n × Fin m))),
      (∀ q ∈ S, ∀ s ≤ (ofLex q).2, toLex ((ofLex q).1, s) ∈ S) →
      Submodule.span K (v (B * U) '' S) = Submodule.span K (v B '' S) := by
    intro S hS; refine le_antisymm (hle B U hU S hS) ?_
    have h2 := hle (B * U) U⁻¹ hUinv_tri S hS
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv U hUdet, Matrix.mul_one] at h2
  refine Submodule.isGreedyPivot_congr_span
    (fun p ↦ heq {q | q < p} fun q hq s hs ↦ by
      rw [Set.mem_ofPred_eq] at hq ⊢; refine lt_of_le_of_lt ?_ hq
      rw [Prod.Lex.le_iff]; exact Or.inr ⟨rfl, hs⟩)
    (fun p ↦ heq {q | q ≤ p} fun q hq s hs ↦ by
      rw [Set.mem_ofPred_eq] at hq ⊢; refine le_trans ?_ hq
      rw [Prod.Lex.le_iff]; exact Or.inr ⟨rfl, hs⟩)
    (toLex (k, j))

private lemma conj_pow_mulVec_col {T A : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det)
    (B : Matrix (Fin n) (Fin m) K) (r : ℕ) (j : Fin m) :
    (T * A * T⁻¹) ^ r *ᵥ (T * B).col j = T *ᵥ (A ^ r *ᵥ B.col j) := by
  have hTinv : T⁻¹ * T = 1 := nonsing_inv_mul T hT
  have hconj : (T * A * T⁻¹) ^ r = T * A ^ r * T⁻¹ := by
    induction r with
    | zero => simp [mul_nonsing_inv T hT]
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      calc T * A ^ r * T⁻¹ * (T * A * T⁻¹) = T * A ^ r * (T⁻¹ * T) * A * T⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = T * (A ^ r * A) * T⁻¹ := by rw [hTinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hcol : (T * B).col j = T *ᵥ B.col j := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hconj, hcol, mulVec_mulVec, Matrix.mul_assoc (T * _), hTinv, Matrix.mul_one, ← mulVec_mulVec]

private lemma isKroneckerPivot_conj (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det) (k : Fin n) (j : Fin m) :
    IsKroneckerPivot (T * A * T⁻¹) (T * B) k j ↔ IsKroneckerPivot A B k j := by
  have hvec : (fun p : Lex (Fin n × Fin m) ↦
      (T * A * T⁻¹) ^ ((ofLex p).1 : ℕ) *ᵥ (T * B).col (ofLex p).2) =
      T.mulVecLin ∘
        (fun p : Lex (Fin n × Fin m) ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) := by
    ext p r; exact congrFun (conj_pow_mulVec_col hT B ((ofLex p).1 : ℕ) (ofLex p).2) r
  rw [isKroneckerPivot_def, isKroneckerPivot_def, hvec]
  exact Submodule.isGreedyPivot_comp_of_injective T.mulVecLin
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr hT)) _ _

/-- **Restricted feedback invariance of Kronecker indices**: for invertible `T`, invertible
upper-triangular `S`, and arbitrary state feedback `F`, the Kronecker indices of
`(T * (A - B * S⁻¹ * F) * T⁻¹, T * B * S⁻¹)` agree with those of `(A, B)`. -/
theorem kroneckerIndices_conj_sub_mul_inv_mul (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) {T : Matrix (Fin n) (Fin n) K}
    {S : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det) (hS : IsUnit S.det)
    (hStri : S.IsUpperTriangular) (F : Matrix (Fin m) (Fin n) K) :
    kroneckerIndices (T * (A - B * S⁻¹ * F) * T⁻¹) (T * B * S⁻¹) = kroneckerIndices A B := by
  have hSinv_det : IsUnit S⁻¹.det := Matrix.isUnit_nonsing_inv_det S hS
  have hSinv_tri : S⁻¹.IsUpperTriangular := by
    let _ : Invertible S := Matrix.invertibleOfIsUnitDet S hS
    exact Matrix.blockTriangular_inv_of_blockTriangular hStri
  ext j; simp only [kroneckerIndices_def]; congr 1; ext k
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [Matrix.mul_assoc T B S⁻¹, show A - B * S⁻¹ * F = A + (B * S⁻¹) * (-F) by
      rw [Matrix.mul_neg, sub_eq_add_neg],
    isKroneckerPivot_conj _ _ hT, isKroneckerPivot_add_mul_iff,
    isKroneckerPivot_mul_right_of_isUpperTriangular A B hSinv_det hSinv_tri]

/-- **Restricted feedback invariance (`+ B * F` variant)**: for invertible `T`, invertible
upper-triangular `S`, and arbitrary state feedback `F`, the Kronecker indices of
`(T * (A + B * F) * T⁻¹, T * B * S⁻¹)` agree with those of `(A, B)`. -/
theorem kroneckerIndices_conj_add_mul (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) {T : Matrix (Fin n) (Fin n) K}
    {S : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det) (hS : IsUnit S.det)
    (hStri : S.IsUpperTriangular) (F : Matrix (Fin m) (Fin n) K) :
    kroneckerIndices (T * (A + B * F) * T⁻¹) (T * B * S⁻¹) = kroneckerIndices A B := by
  have hSinv_det : IsUnit S⁻¹.det := Matrix.isUnit_nonsing_inv_det S hS
  have hSinv_tri : S⁻¹.IsUpperTriangular := by
    let _ : Invertible S := Matrix.invertibleOfIsUnitDet S hS
    exact Matrix.blockTriangular_inv_of_blockTriangular hStri
  have hBF : B * F = (B * S⁻¹) * (S * F) := by
    rw [Matrix.mul_assoc B S⁻¹ (S * F), ← Matrix.mul_assoc S⁻¹ S F, nonsing_inv_mul S hS,
      Matrix.one_mul]
  ext j; simp only [kroneckerIndices_def]; congr 1; ext k
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [Matrix.mul_assoc T B S⁻¹, hBF, isKroneckerPivot_conj _ _ hT, isKroneckerPivot_add_mul_iff,
    isKroneckerPivot_mul_right_of_isUpperTriangular A B hSinv_det hSinv_tri]

/-- **State-space similarity invariance of Hermite indices**: for any invertible `T`,
`hermiteIndices (T * A * T⁻¹) (T * B) = hermiteIndices A B`. -/
theorem hermiteIndices_conj (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det) :
    hermiteIndices (T * A * T⁻¹) (T * B) = hermiteIndices A B := by
  have hvec : (fun p : Lex (Fin m × Fin n) ↦
      (T * A * T⁻¹) ^ ((ofLex p).2 : ℕ) *ᵥ (T * B).col (ofLex p).1) =
      T.mulVecLin ∘
        (fun p : Lex (Fin m × Fin n) ↦ A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) := by
    ext p r; exact congrFun (conj_pow_mulVec_col hT B ((ofLex p).2 : ℕ) (ofLex p).1) r
  ext j; simp only [hermiteIndices_def]; congr 1; ext k
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isHermitePivot_def, hvec]
  exact Submodule.isGreedyPivot_comp_of_injective T.mulVecLin
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr hT)) _ _

end FeedbackInvariance

/-! ### 5. Brunovsky restricted canonical form and separation witness -/

section BrunovskyForm

/-- The Brunovsky canonical state transition matrix `A_κ` of block sizes `κ : Fin m → ℕ`,
acting on `Fin (∑ j, κ j)` by shifting each `j`-th block downward and omitting blocks with
`κ j = 0`. -/
def brunovskyBlocksA {R : Type*} [Zero R] [One R] {m : ℕ} (κ : Fin m → ℕ) :
    Matrix (Fin (∑ j, κ j)) (Fin (∑ j, κ j)) R :=
  let e := finSigmaFinEquiv (n := κ)
  Matrix.of fun i k ↦
    if (e.symm i).1 = (e.symm k).1 ∧ ((e.symm i).2 : ℕ) = ((e.symm k).2 : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `Matrix.brunovskyBlocksA`. -/
theorem brunovskyBlocksA_def {R : Type*} [Zero R] [One R] {m : ℕ} (κ : Fin m → ℕ) :
    brunovskyBlocksA (R := R) κ = let e := finSigmaFinEquiv (n := κ); Matrix.of fun i k ↦
      if (e.symm i).1 = (e.symm k).1 ∧ ((e.symm i).2 : ℕ) = ((e.symm k).2 : ℕ) + 1 then
        1 else 0 := rfl

/-- Block-coordinate evaluation of `Matrix.brunovskyBlocksA`. -/
@[simp, grind =]
theorem brunovskyBlocksA_apply {R : Type*} [Zero R] [One R] {m : ℕ} (κ : Fin m → ℕ)
    (p q : Σ j : Fin m, Fin (κ j)) :
    (brunovskyBlocksA (R := R) κ) (finSigmaFinEquiv p) (finSigmaFinEquiv q) =
      if p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) + 1 then 1 else 0 := by
  dsimp only [brunovskyBlocksA, Matrix.of_apply]
  rw [finSigmaFinEquiv.symm_apply_apply, finSigmaFinEquiv.symm_apply_apply]

/-- The Brunovsky canonical input matrix `B_κ` of block sizes `κ : Fin m → ℕ`, placing `1` at the
first entry of each positive block (`κ j > 0`) and `0` in columns with `κ j = 0`. -/
def brunovskyBlocksB {R : Type*} [Zero R] [One R] {m : ℕ} (κ : Fin m → ℕ) :
    Matrix (Fin (∑ j, κ j)) (Fin m) R :=
  let e := finSigmaFinEquiv (n := κ)
  Matrix.of fun i j ↦ if (e.symm i).1 = j ∧ ((e.symm i).2 : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.brunovskyBlocksB`. -/
theorem brunovskyBlocksB_def {R : Type*} [Zero R] [One R] {m : ℕ} (κ : Fin m → ℕ) :
    brunovskyBlocksB (R := R) κ = let e := finSigmaFinEquiv (n := κ); Matrix.of fun i j ↦
      if (e.symm i).1 = j ∧ ((e.symm i).2 : ℕ) = 0 then 1 else 0 := rfl

/-- Block-coordinate evaluation of `Matrix.brunovskyBlocksB`. -/
@[simp, grind =]
theorem brunovskyBlocksB_apply {R : Type*} [Zero R] [One R] {m : ℕ} (κ : Fin m → ℕ)
    (p : Σ j : Fin m, Fin (κ j)) (j : Fin m) :
    (brunovskyBlocksB (R := R) κ) (finSigmaFinEquiv p) j =
      if p.1 = j ∧ (p.2 : ℕ) = 0 then 1 else 0 := by
  dsimp only [brunovskyBlocksB, Matrix.of_apply]; rw [finSigmaFinEquiv.symm_apply_apply]

private lemma brunovskyBlocksA_mulVec_single {R : Type*} [Semiring R] {m : ℕ} (κ : Fin m → ℕ)
    (j : Fin m) (l : Fin (κ j)) :
    brunovskyBlocksA (R := R) κ *ᵥ Pi.single (finSigmaFinEquiv ⟨j, l⟩) 1 =
      if hl : (l : ℕ) + 1 < κ j then
        Pi.single (finSigmaFinEquiv ⟨j, ⟨(l : ℕ) + 1, hl⟩⟩) 1
      else 0 := by
  ext i; obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective i
  rw [mulVec_single_one, col_apply, brunovskyBlocksA_apply]
  by_cases hl : (l : ℕ) + 1 < κ j
  · simp only [hl, ↓reduceDIte, Pi.single_apply, finSigmaFinEquiv.apply_eq_iff_eq]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; rcases h1 with ⟨rfl, hv⟩; exact h2 (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
    · exfalso; subst h3; exact h1 ⟨rfl, rfl⟩
    · rfl
  · simp only [hl, ↓reduceDIte, Pi.zero_apply]; split_ifs with h
    · exfalso; rcases h with ⟨hpj, hv⟩; cases p with | mk pj pl =>
        dsimp only at hpj hv; subst hpj; have := pl.isLt; omega
    · rfl

/-- For `(brunovskyBlocksA κ, brunovskyBlocksB κ)` and `k < κ j`, the Krylov vector
`(brunovskyBlocksA κ) ^ k *ᵥ (brunovskyBlocksB κ).col j` is the `(j, k)`-th basis vector. -/
theorem pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_lt {R : Type*} [Semiring R] {m : ℕ}
    (κ : Fin m → ℕ) {j : Fin m} {k : ℕ} (hk : k < κ j) :
    (brunovskyBlocksA (R := R) κ) ^ k *ᵥ (brunovskyBlocksB (R := R) κ).col j =
      Pi.single (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) 1 := by
  induction k with
  | zero =>
    ext i; obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective i
    simp only [pow_zero, one_mulVec, col_apply, brunovskyBlocksB_apply, Pi.single_apply,
      finSigmaFinEquiv.apply_eq_iff_eq]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; rcases h1 with ⟨rfl, hv⟩; exact h2 (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
    · exfalso; subst h3; exact h1 ⟨rfl, rfl⟩
    · rfl
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hk),
      brunovskyBlocksA_mulVec_single, dite_eq_left_of_eq_true (eq_true hk)]

/-- For `(brunovskyBlocksA κ, brunovskyBlocksB κ)` and `κ j ≤ k`, the Krylov vector
`(brunovskyBlocksA κ) ^ k *ᵥ (brunovskyBlocksB κ).col j` vanishes. -/
theorem pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_le {R : Type*} [Semiring R] {m : ℕ}
    (κ : Fin m → ℕ) {j : Fin m} {k : ℕ} (hk : κ j ≤ k) :
    (brunovskyBlocksA (R := R) κ) ^ k *ᵥ (brunovskyBlocksB (R := R) κ).col j = 0 := by
  cases hκ : κ j with
  | zero =>
    have hB0 : (brunovskyBlocksB (R := R) κ).col j = 0 := by
      ext i; obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective i
      simp only [col_apply, brunovskyBlocksB_apply, Pi.zero_apply]; split_ifs with h
      · exfalso; rcases h with ⟨hpj, _⟩; cases p with | mk pj pl =>
          dsimp only at hpj; subst hpj; have := pl.isLt; omega
      · rfl
    rw [hB0, mulVec_zero]
  | succ d =>
    have hpow : k = (k - (d + 1)) + (d + 1) := by omega
    have hbase :
        (brunovskyBlocksA (R := R) κ) ^ (d + 1) *ᵥ (brunovskyBlocksB (R := R) κ).col j = 0 := by
      rw [pow_succ', ← mulVec_mulVec,
        pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_lt κ (by omega : d < κ j),
        brunovskyBlocksA_mulVec_single, dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
    rw [hpow, pow_add, ← mulVec_mulVec, hbase, mulVec_zero]

private lemma single_not_mem_span_ne {K ι : Type*} [Field K] [DecidableEq ι]
    (i₀ : ι) (S : Set (ι → K)) (hS : ∀ w ∈ S, w i₀ = 0) :
    (Pi.single i₀ (1 : K) : ι → K) ∉ Submodule.span K S := by
  intro hmem
  have hzero : ∀ w ∈ Submodule.span K S, (w : ι → K) i₀ = 0 := fun w hw ↦
    Submodule.span_induction (fun y hy ↦ hS y hy) rfl
      (fun _ _ _ _ hy hz ↦ by simp [hy, hz]) (fun _ _ _ hy ↦ by simp [hy]) hw
  simpa using hzero (Pi.single i₀ 1) hmem

private lemma card_toFinset_lt_eq {m : ℕ} (κ : Fin m → ℕ) (j : Fin m) {P : Fin (∑ i, κ i) → Prop}
    (hP : ∀ k, P k ↔ (k : ℕ) < κ j) :
    (Set.toFinite {k : Fin (∑ i, κ i) | P k}).toFinset.card = κ j := by
  classical
  have hle : κ j ≤ ∑ i : Fin m, κ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have heq : (Set.toFinite {k : Fin (∑ i, κ i) | P k}).toFinset =
      (Finset.univ : Finset (Fin (κ j))).map ⟨Fin.castLE hle, Fin.castLE_injective hle⟩ := by
    ext k; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hP, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨l, hl⟩ ↦ hl ▸ l.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- The Kronecker indices of `(brunovskyBlocksA κ, brunovskyBlocksB κ)` equal `κ` over any
field `K`. -/
theorem kroneckerIndices_brunovskyBlocks {K : Type*} [Field K] {m : ℕ} (κ : Fin m → ℕ) :
    kroneckerIndices (brunovskyBlocksA (R := K) κ) (brunovskyBlocksB (R := K) κ) = κ := by
  ext j; rw [kroneckerIndices_def]
  refine card_toFinset_lt_eq κ j fun k ↦ ⟨fun hp ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hle; rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def] at hp
    dsimp only [ofLex_toLex] at hp
    rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_le (R := K) κ (not_lt.mp hle)] at hp
    exact hp (Submodule.zero_mem _)
  · rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]
    rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_lt κ hk]
    refine single_not_mem_span_ne (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) _ ?_
    rintro _ ⟨q, hq, rfl⟩; dsimp only
    by_cases hq_lt : ((ofLex q).1 : ℕ) < κ (ofLex q).2
    · rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_lt κ hq_lt,
        Pi.single_apply, ite_eq_right_iff]
      intro heq; have heq_p := finSigmaFinEquiv.injective heq
      have h1 : (ofLex q).1 = k := Fin.ext (by
        simpa using (congrArg (fun p : Σ i, Fin (κ i) ↦ (p.2 : ℕ)) heq_p).symm)
      have hq' : q < toLex (k, j) := hq
      exact False.elim (hq'.ne (ofLex.injective (Prod.ext h1 (congrArg Sigma.fst heq_p).symm)))
    · rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_le κ (not_lt.mp hq_lt),
        Pi.zero_apply]

/-- The Hermite indices of `(brunovskyBlocksA κ, brunovskyBlocksB κ)` equal `κ` over any
field `K`. -/
theorem hermiteIndices_brunovskyBlocks {K : Type*} [Field K] {m : ℕ} (κ : Fin m → ℕ) :
    hermiteIndices (brunovskyBlocksA (R := K) κ) (brunovskyBlocksB (R := K) κ) = κ := by
  ext j; rw [hermiteIndices_def]
  refine card_toFinset_lt_eq κ j fun k ↦ ⟨fun hp ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hle; rw [isHermitePivot_def, Submodule.isGreedyPivot_def] at hp
    dsimp only [ofLex_toLex] at hp
    rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_le (R := K) κ (not_lt.mp hle)] at hp
    exact hp (Submodule.zero_mem _)
  · rw [isHermitePivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]
    rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_lt κ hk]
    refine single_not_mem_span_ne (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) _ ?_
    rintro _ ⟨q, hq, rfl⟩; dsimp only
    by_cases hq_lt : ((ofLex q).2 : ℕ) < κ (ofLex q).1
    · rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_lt κ hq_lt,
        Pi.single_apply, ite_eq_right_iff]
      intro heq; have heq_p := finSigmaFinEquiv.injective heq
      have h2 : (ofLex q).2 = k := Fin.ext (by
        simpa using (congrArg (fun p : Σ i, Fin (κ i) ↦ (p.2 : ℕ)) heq_p).symm)
      have hq' : q < toLex (j, k) := hq
      exact False.elim (hq'.ne (ofLex.injective (Prod.ext (congrArg Sigma.fst heq_p).symm h2)))
    · rw [pow_brunovskyBlocksA_mulVec_brunovskyBlocksB_col_of_le κ (not_lt.mp hq_lt),
        Pi.zero_apply]

/-- Every Brunovsky canonical pair `(brunovskyBlocksA κ, brunovskyBlocksB κ)` is controllable
over any field `K`. -/
theorem isControllable_brunovskyBlocks {K : Type*} [Field K] {m : ℕ} (κ : Fin m → ℕ) :
    IsControllable (brunovskyBlocksA (R := K) κ) (brunovskyBlocksB (R := K) κ) := by
  rw [← sum_kroneckerIndices_eq_iff_isControllable, kroneckerIndices_brunovskyBlocks]

/-- Concrete `Fin 3`, `m = 2` controllable witness over `ℚ` whose Kronecker indices `![2, 1]`
strictly differ from its Hermite indices `![3, 0]`. -/
theorem exists_kroneckerIndices_ne_hermiteIndices_fin_three_rat :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 2) ℚ),
      kroneckerIndices A B = ![2, 1] ∧ hermiteIndices A B = ![3, 0] ∧
      kroneckerIndices A B ≠ hermiteIndices A B ∧ IsControllable A B := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  let B : Matrix (Fin 3) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 1) then 1 else 0
  have hB0 : B.col 0 = Pi.single 0 (1 : ℚ) := by ext i; fin_cases i <;> simp [B]
  have hB1 : B.col 1 = Pi.single 2 (1 : ℚ) := by ext i; fin_cases i <;> simp [B]
  have hAe0 : A *ᵥ Pi.single 0 (1 : ℚ) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hAe1 : A *ᵥ Pi.single 1 (1 : ℚ) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hAe2 : A *ᵥ Pi.single 2 (1 : ℚ) = 0 := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hv00 : A ^ 0 *ᵥ B.col 0 = Pi.single 0 (1 : ℚ) := by rw [pow_zero, one_mulVec, hB0]
  have hv10 : A ^ 1 *ᵥ B.col 0 = Pi.single 1 (1 : ℚ) := by rw [pow_one, hB0, hAe0]
  have hv20 : A ^ 2 *ᵥ B.col 0 = Pi.single 2 (1 : ℚ) := by
    rw [pow_succ', ← mulVec_mulVec, hv10, hAe1]
  have hv01 : A ^ 0 *ᵥ B.col 1 = Pi.single 2 (1 : ℚ) := by rw [pow_zero, one_mulVec, hB1]
  have hv11 : A ^ 1 *ᵥ B.col 1 = 0 := by rw [pow_one, hB1, hAe2]
  have hk01 : IsKroneckerPivot A B 0 1 := by
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]
    dsimp only [ofLex_toLex, Fin.val_zero]; rw [hv01]
    refine single_not_mem_span_ne 2 _ fun _ ⟨q, hq, hqx⟩ ↦ ?_
    rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
    have hq0 : q = toLex (0, 0) := ofLex.injective <| Prod.ext
      (Fin.ext <| by
        rcases hq with h1 | ⟨h1, _⟩
        · exact absurd h1 (Fin.not_lt_zero _)
        · simp [h1])
      (Fin.ext <| by
        rcases hq with h1 | ⟨_, h2⟩
        · exact absurd h1 (Fin.not_lt_zero _)
        · exact Nat.lt_one_iff.mp (Fin.lt_def.mp h2))
    rw [← hqx, hq0]; dsimp only [ofLex_toLex, Fin.val_zero]; rw [hv00]; simp
  have hk10 : IsKroneckerPivot A B 1 0 := by
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]
    dsimp only [ofLex_toLex, Fin.val_one]; rw [hv10]
    refine single_not_mem_span_ne 1 _ fun _ ⟨q, hq, hqx⟩ ↦ ?_
    rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
    have hq1 : (ofLex q).1 = 0 := Fin.ext <| by
      rcases hq with h1 | ⟨_, h2⟩
      · exact Nat.lt_one_iff.mp (Fin.lt_def.mp h1)
      · exact absurd h2 (Fin.not_lt_zero _)
    rw [← hqx]; dsimp only
    rcases (Nat.lt_succ_iff_lt_or_eq.mp (ofLex q).2.isLt) with hq2 | hq2
    · rw [show q = toLex (0, 0) from
          ofLex.injective (Prod.ext hq1 (Fin.ext (Nat.lt_one_iff.mp hq2)))]
      dsimp only [ofLex_toLex, Fin.val_zero]; rw [hv00]; simp
    · rw [show q = toLex (0, 1) from ofLex.injective (Prod.ext hq1 (Fin.ext hq2))]
      dsimp only [ofLex_toLex, Fin.val_zero]; rw [hv01]; simp
  have hnk11 : ¬ IsKroneckerPivot A B 1 1 := by
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def, not_not]
    dsimp only [ofLex_toLex, Fin.val_one]; rw [hv11]; exact Submodule.zero_mem _
  have hk0_ge : 2 ≤ kroneckerIndices A B 0 := (isKroneckerPivot_iff_val_lt A B 1 0).mp hk10
  have hk1_ge : 1 ≤ kroneckerIndices A B 1 := (isKroneckerPivot_iff_val_lt A B 0 1).mp hk01
  have hk1_lt : ¬ (1 : ℕ) < kroneckerIndices A B 1 := by
    simpa [isKroneckerPivot_iff_val_lt] using hnk11
  have hsum_kron : kroneckerIndices A B 0 + kroneckerIndices A B 1 ≤ 3 := by
    have h := sum_kroneckerIndices_eq_controllabilityRank A B; rw [Fin.sum_univ_two] at h
    have hle := controllabilityRank_le A B; rw [Fintype.card_fin] at hle; omega
  have hkron : kroneckerIndices A B = ![2, 1] := by ext j; fin_cases j <;> simp <;> omega
  have hctrl : IsControllable A B := by
    rw [← sum_kroneckerIndices_eq_iff_isControllable, hkron, Fin.sum_univ_two]; norm_num
  have hh02 : IsHermitePivot A B 0 2 := by
    rw [isHermitePivot_def, Submodule.isGreedyPivot_def]
    dsimp only [ofLex_toLex, Fin.val_two]; rw [hv20]
    refine single_not_mem_span_ne 2 _ fun _ ⟨q, hq, hqx⟩ ↦ ?_
    rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
    rcases hq with h1 | ⟨h1, h2⟩
    · exact absurd h1 (Fin.not_lt_zero _)
    · rw [← hqx]; dsimp only
      rcases (Nat.lt_succ_iff_lt_or_eq.mp (Fin.lt_def.mp h2)) with hq2 | hq2
      · rw [show q = toLex (0, 0) from
            ofLex.injective (Prod.ext h1 (Fin.ext (Nat.lt_one_iff.mp hq2)))]
        dsimp only [ofLex_toLex, Fin.val_zero]; rw [hv00]; simp
      · rw [show q = toLex (0, 1) from ofLex.injective (Prod.ext h1 (Fin.ext hq2))]
        dsimp only [ofLex_toLex, Fin.val_one]; rw [hv10]; simp
  have hh0_val : 2 < hermiteIndices A B 0 := (isHermitePivot_iff_val_lt A B 0 2).mp hh02
  have hh_sum : hermiteIndices A B 0 + hermiteIndices A B 1 = 3 := by
    simpa [Fin.sum_univ_two] using (sum_hermiteIndices_eq_iff_isControllable A B).mpr hctrl
  have hh0_le := hermiteIndices_le A B 0
  have hherm : hermiteIndices A B = ![3, 0] := by ext j; fin_cases j <;> simp <;> omega
  have hne : kroneckerIndices A B ≠ hermiteIndices A B := fun h ↦ by
    have h0 := congrFun h 0; rw [hkron, hherm] at h0; norm_num at h0
  exact ⟨A, B, hkron, hherm, hne, hctrl⟩

end BrunovskyForm

end Matrix
