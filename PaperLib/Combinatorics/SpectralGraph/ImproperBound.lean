/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Lower Bounds for Improper Graph Colorings

This module develops spectral lower bounds for the $d$-improper chromatic number
`SimpleGraph.improperChromaticNumber` ($\chi_d(G)$) of finite simple graphs, together with
normalized Laplacian spectral infrastructure and complete-graph eigenvalues:

1. **Optimal `d`-improper coloring extraction**: finiteness (`improperChromaticNumber_le_card`,
   `improperChromaticNumber_ne_top_of_fintype`), positivity on nonempty graphs
   (`improperChromaticNumber_pos_of_nonempty`), and extraction of a surjective optimal coloring
   `exists_isImproperColoring_fin_improperChromaticNumber`.
2. **Bilu's (2006) adjacency spectral bound**: proved under standard Lean axioms via Poincaré
   separation (`Matrix.Interlaces.conjTranspose_mul_mul`) on orthonormalized color-class
   restrictions of a principal adjacency eigenvector (`improperChromaticNumber_ge_adj_mul`,
   `improperChromaticNumber_ge_adj`).
3. **Ascending normalized Laplacian spectrum, Rayleigh bridge & complete-graph eigenvalues**:
   `SimpleGraph.normLapEigenvaluesInc` with `[0, 2]` enclosure, monotonicity,
   `normLapEigenvaluesInc_zero_eq_zero`, `one_lt_normLapEigenvaluesInc_last` for `G ≠ ⊥`,
   Rayleigh upper-bound equality (`normLapMatrix_mulVec_eq_smul_of_dotProduct`), the
   degree-square-root eigenvector bridge (`normLapMatrix_mulVec_sqrtDeg_eq_smul_iff`), and the
   sorted normalized Laplacian spectrum of complete graphs (`normLapEigenvaluesInc_top_zero`,
   `normLapEigenvaluesInc_top_of_pos`).

## Main declarations

- `SimpleGraph.improperChromaticNumber_le_card`,
  `SimpleGraph.improperChromaticNumber_ne_top_of_fintype`,
  `SimpleGraph.improperChromaticNumber_pos_of_nonempty`,
  `SimpleGraph.exists_isImproperColoring_fin_improperChromaticNumber`.
- `SimpleGraph.improperChromaticNumber_ge_adj_mul`, `SimpleGraph.improperChromaticNumber_ge_adj`.
- `SimpleGraph.normLapEigenvaluesInc`, `SimpleGraph.normLapEigenvaluesInc_def`,
  `SimpleGraph.normLapEigenvaluesInc_apply`,
  `SimpleGraph.normLapEigenvaluesInc_nonneg`, `SimpleGraph.normLapEigenvaluesInc_le_two`,
  `SimpleGraph.normLapEigenvaluesInc_mono`, `SimpleGraph.normLapEigenvaluesInc_zero_eq_zero`,
  `SimpleGraph.one_lt_normLapEigenvaluesInc_last`,
  `SimpleGraph.normLapMatrix_mulVec_eq_smul_of_dotProduct`,
  `SimpleGraph.normLapMatrix_mulVec_sqrtDeg_eq_smul_iff`,
  `SimpleGraph.normLapEigenvaluesInc_top_zero`, `SimpleGraph.normLapEigenvaluesInc_top_of_pos`.

## References

* Lies Beers, Raffaella Mulas, *Coloring outside the lines: Spectral bounds for generalized
  hypergraph colorings*, arXiv:2506.17659 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

/-! ### 1. Optimal `d`-Improper Coloring Extraction -/

section OptimalColoring

variable {V : Type*}

/-- On a finite vertex set, the `d`-improper chromatic number is at most `Fintype.card V`. -/
theorem improperChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    G.improperChromaticNumber d ≤ Fintype.card V :=
  (G.improperChromaticNumber_le_chromaticNumber d).trans G.chromaticNumber_le_card

/-- On a finite vertex set, the `d`-improper chromatic number is finite (`≠ ⊤`). -/
theorem improperChromaticNumber_ne_top_of_fintype [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.improperChromaticNumber d ≠ ⊤ := by
  cases nonempty_fintype V
  exact (lt_of_le_of_lt (G.improperChromaticNumber_le_card d) (ENat.natCast_lt_top _)).ne

/-- On a nonempty vertex set, the `d`-improper chromatic number is strictly positive. -/
theorem improperChromaticNumber_pos_of_nonempty [Nonempty V] (G : SimpleGraph V) (d : ℕ) :
    0 < G.improperChromaticNumber d := by
  by_contra! hle
  have h0 : G.improperChromaticNumber d ≤ ((0 : ℕ) : ℕ∞) := by simpa using hle
  obtain ⟨c, _⟩ := improperChromaticNumber_le_iff_improperColorable.mp h0
  exact Fin.elim0 (c (Classical.arbitrary V))

/-- Every finite simple graph admits a surjective `d`-improper coloring with
`(G.improperChromaticNumber d).toNat` colors. -/
theorem exists_isImproperColoring_fin_improperChromaticNumber [Finite V] (G : SimpleGraph V)
    (d : ℕ) :
    ∃ c : V → Fin (G.improperChromaticNumber d).toNat,
      G.IsImproperColoring d c ∧ ∀ i, ∃ v, c v = i := by
  cases nonempty_fintype V
  set k := (G.improperChromaticNumber d).toNat
  have hcast : (k : ℕ∞) = G.improperChromaticNumber d :=
    ENat.natCast_toNat (G.improperChromaticNumber_ne_top_of_fintype d)
  obtain ⟨c, hc⟩ := improperChromaticNumber_le_iff_improperColorable.mp hcast.ge
  refine ⟨c, hc, fun i₀ ↦ ?_⟩
  by_contra! hmiss
  let f : {j : Fin k // j ≠ i₀} → Fin (k - 1) := fun j ↦
    if hj : j.val.val < i₀.val then ⟨j.val.val, by omega⟩
    else ⟨j.val.val - 1, by have := j.val.isLt; have := Fin.val_ne_of_ne j.property; omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hval := congrArg Fin.val hab
    have ha_ne : a.val.val ≠ i₀.val := Fin.val_ne_of_ne a.property
    have hb_ne : b.val.val ≠ i₀.val := Fin.val_ne_of_ne b.property
    refine Subtype.ext (Fin.ext ?_)
    by_cases ha : a.val.val < i₀.val <;> by_cases hb : b.val.val < i₀.val <;>
      simp only [f, ha, hb, ↓reduceDIte] at hval <;> omega
  let c' : V → Fin (k - 1) := fun v ↦ f ⟨c v, hmiss v⟩
  have hc' : G.IsImproperColoring d c' := (isImproperColoring_iff_ncard_le).mpr fun v ↦ by
    have hsub : G.monoNeighborSet c' v = G.monoNeighborSet c v := by
      ext w; simp only [mem_monoNeighborSet_iff, c']
      exact and_congr_right fun _ ↦ by rw [hf_inj.eq_iff, Subtype.mk.injEq]
    exact hsub ▸ (isImproperColoring_iff_ncard_le.mp hc) v
  have hle : G.improperChromaticNumber d ≤ (k - 1 : ℕ) :=
    improperChromaticNumber_le_iff_improperColorable.mpr ⟨c', hc'⟩
  rw [← hcast, Nat.cast_le] at hle
  have hk_pos : 0 < k := i₀.pos
  omega

end OptimalColoring

/-! ### 2. Bilu (2006) Adjacency Spectral Bound -/

section BiluBound

variable {V : Type*}

private lemma adjEigenvalues_last_nonpos [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 0 := by
  let μ_min := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hcard : (Fintype.card V : ℝ) = ((Finset.univ : Finset (Fin (Fintype.card V))).card : ℝ) :=
    by simp
  have hsum : (Fintype.card V : ℝ) * μ_min ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i := by
    rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
  rw [G.sum_adjEigenvalues_eq_zero] at hsum
  exact nonpos_of_mul_nonpos_right hsum (Nat.cast_pos.mpr Fintype.card_pos)

private lemma adjEigenvalues_last_le_neg_one_of_ne_bot [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ -1 := by
  obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hG
  have huv : u ≠ v := G.ne_of_adj hadj
  let z : V → ℝ := fun w ↦ if w = u then 1 else if w = v then -1 else 0
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrFun h0 u; simp [z] at this
  have hzz : z ⬝ᵥ z = 2 := by
    have hsq : ∀ w : V, z w * z w = (if w = u then (1 : ℝ) else 0) +
        if w = v then 1 else 0 := fun w ↦ by
      by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all [z, huv.symm]
    simp only [dotProduct, hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num
  have hzAz : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = -2 := by
    have hmul : ∀ x : V, (G.adjMatrix ℝ *ᵥ z) x =
        (if G.Adj x u then (1 : ℝ) else 0) - if G.Adj x v then 1 else 0 := fun x ↦ by
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, z]
      have ht : ∀ w : V,
          (if G.Adj x w then (1 : ℝ) else 0) * (if w = u then 1 else if w = v then -1 else 0) =
            (if w = u then (if G.Adj x u then 1 else 0) else 0) -
              if w = v then (if G.Adj x v then 1 else 0) else 0 := fun w ↦ by
        by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all [huv.symm]
      simp only [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht : ∀ x : V,
        z x * ((if G.Adj x u then (1 : ℝ) else 0) - if G.Adj x v then 1 else 0) =
          (if x = u then -1 else 0) + if x = v then -1 else 0 := fun x ↦ by
      by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp_all [z, huv.symm, hadj.symm]
    simp only [dotProduct, hmul, ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num
  have hle := G.isHermitian_adjMatrix_real.eigenvaluesInc_zero_le_rayleighQuotient hz_ne
  rw [Matrix.rayleighQuotient_def, hzAz, hzz, Matrix.IsHermitian.eigenvaluesInc_def] at hle
  have hrev : (0 : Fin (Fintype.card V)).rev =
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := Fin.ext (by simp)
  rw [adjEigenvalues_def, ← hrev]
  norm_num at hle
  exact hle

private noncomputable def colorClassSqNorm [Fintype V] {k : ℕ}
    (c : V → Fin k) (x : V → ℝ) (i : Fin k) : ℝ :=
  ∑ v : V, if c v = i then x v ^ 2 else 0

private lemma colorClassSqNorm_pos [Fintype V] {k : ℕ} {c : V → Fin k} {x : V → ℝ} {i : Fin k}
    (h : ∃ v : V, c v = i ∧ x v ≠ 0) : 0 < colorClassSqNorm c x i := by
  obtain ⟨v, hcv, hxv⟩ := h
  exact Finset.sum_pos' (fun w _ ↦ by split_ifs <;> positivity)
    ⟨v, Finset.mem_univ v, by simp [hcv, sq_pos_of_ne_zero hxv]⟩

private noncomputable def colorRestrictionMatrix [Fintype V] {k : ℕ}
    (c : V → Fin k) (x : V → ℝ) :
    Matrix V {i : Fin k // ∃ v : V, c v = i ∧ x v ≠ 0} ℝ :=
  Matrix.of fun v i ↦ if c v = i.val then x v / Real.sqrt (colorClassSqNorm c x i.val) else 0

private lemma colorRestrictionMatrix_orthonormal_and_mulVec [Fintype V] {k : ℕ}
    (c : V → Fin k) (x : V → ℝ) :
    let U := colorRestrictionMatrix c x
    Uᴴ * U = 1 ∧ U *ᵥ (fun i ↦ Real.sqrt (colorClassSqNorm c x i.val)) = x := by
  classical
  intro U
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      have hpos := colorClassSqNorm_pos i.property
      simp only [Matrix.transpose_apply, U, colorRestrictionMatrix, Matrix.of_apply,
        Matrix.one_apply_eq]
      have hterm : ∀ v : V,
          (if c v = i.val then x v / Real.sqrt (colorClassSqNorm c x i.val) else 0) *
              (if c v = i.val then x v / Real.sqrt (colorClassSqNorm c x i.val) else 0) =
            (if c v = i.val then x v ^ 2 else 0) / colorClassSqNorm c x i.val := fun v ↦ by
        split_ifs
        · rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hpos.le]
        · simp
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hpos.ne'
    · have hne_val : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
      simp only [Matrix.transpose_apply, U, colorRestrictionMatrix, Matrix.of_apply,
        Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hvi : c v = i.val
      · simp [hvi, hne_val]
      · simp [hvi]
  · ext v
    rw [Matrix.mulVec]
    simp only [dotProduct, U, colorRestrictionMatrix, Matrix.of_apply]
    by_cases hxv : x v = 0
    · rw [hxv]; exact Finset.sum_eq_zero fun i _ ↦ by simp
    · let i₀ : {i : Fin k // ∃ v : V, c v = i ∧ x v ≠ 0} := ⟨c v, v, rfl, hxv⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        have hne : c v ≠ i.val := fun h ↦ hi (Subtype.ext h.symm)
        simp [hne]) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      have hsq : Real.sqrt (colorClassSqNorm c x i₀.val) ≠ 0 :=
        (Real.sqrt_pos.mpr (colorClassSqNorm_pos i₀.property)).ne'
      simp [i₀, div_mul_cancel₀ _ hsq]

private lemma colorRestrictionMatrix_diag_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d k : ℕ} {c : V → Fin k} (hc : G.IsImproperColoring d c) (x : V → ℝ)
    (i : {i : Fin k // ∃ v : V, c v = i ∧ x v ≠ 0}) :
    ((colorRestrictionMatrix c x)ᴴ * G.adjMatrix ℝ * colorRestrictionMatrix c x) i i ≤ (d : ℝ) := by
  classical
  let S := colorClassSqNorm c x i.val
  have hS_pos : 0 < S := colorClassSqNorm_pos i.property
  have hB_eq :
      ((colorRestrictionMatrix c x)ᴴ * G.adjMatrix ℝ * colorRestrictionMatrix c x) i i =
        S⁻¹ * ∑ v : V, ∑ u : V,
          if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u * x v else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_apply, colorRestrictionMatrix, Matrix.of_apply, adjMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hcu : c u = i.val <;> by_cases hcv : c v = i.val <;> by_cases hadj : G.Adj u v
    · simp only [hcu, hcv, hadj, ↓reduceIte, mul_one, true_and]
      have hinv : (Real.sqrt S)⁻¹ * (Real.sqrt S)⁻¹ = S⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hS_pos.le]
      calc (x u / Real.sqrt S) * (x v / Real.sqrt S)
          = ((Real.sqrt S)⁻¹ * (Real.sqrt S)⁻¹) * (x u * x v) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = S⁻¹ * (x u * x v) := by rw [hinv]
    all_goals simp [hcu, hcv, hadj]
  have hterm :
      (∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u * x v else 0) ≤
        2⁻¹ * ∑ v : V, ∑ u : V,
          if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 + x v ^ 2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    split_ifs <;> [nlinarith [sq_nonneg (x u - x v)]; norm_num]
  have hsym :
      (∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x v ^ 2 else 0) =
        ∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
      if_congr ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩ rfl rfl
  have hsplit :
      (∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
        2 * ∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 else 0 := by
    have hadd : ∀ v u : V,
        (if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
          (if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 else 0) +
          (if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x v ^ 2 else 0) := fun v u ↦ by
      split_ifs <;> ring
    simp_rw [hadd, Finset.sum_add_distrib]; rw [hsym, two_mul]
  have hdeg_le :
      (∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 else 0) ≤
        (d : ℝ) * S := by
    rw [Finset.sum_comm]; dsimp only [S, colorClassSqNorm]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hcu : c u = i.val
    · have hset : G.monoNeighborSet c u =
          ((Finset.univ.filter fun v : V ↦ c u = i.val ∧ c v = i.val ∧ G.Adj u v : Finset V) :
            Set V) := by
        ext v; simp only [mem_monoNeighborSet_iff, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, hcu]; tauto
      have hcnt :
          (∑ v : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u ^ 2 else 0) =
            ((G.monoNeighborSet c u).ncard : ℝ) * x u ^ 2 := by
        rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      rw [hcnt]; simp only [hcu, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((isImproperColoring_iff_ncard_le.mp hc) u)) (sq_nonneg _)
    · simp [hcu]
  rw [hB_eq]
  calc S⁻¹ * (∑ v : V, ∑ u : V, if c u = i.val ∧ c v = i.val ∧ G.Adj u v then x u * x v else 0)
      ≤ S⁻¹ * ((d : ℝ) * S) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hS_pos.le)
    _ = (d : ℝ) := by field_simp [hS_pos.ne']

/-- **Bilu's adjacency spectral bound (multiplication form, 2006)**: for any nonempty finite simple
graph `G` with largest adjacency eigenvalue `μ_max` and least adjacency eigenvalue `μ_min`, and any
defect bound `d : ℕ`, `μ_max - μ_min ≤ (G.improperChromaticNumber d).toNat * (d - μ_min)`. -/
theorem improperChromaticNumber_ge_adj_mul [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    let μ_max := G.adjEigenvalues ⟨0, Fintype.card_pos⟩
    let μ_min := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    μ_max - μ_min ≤ ((G.improperChromaticNumber d).toNat : ℝ) * ((d : ℝ) - μ_min) := by
  intro μ_max μ_min
  let A := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v₀ := hA.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
  let x : V → ℝ := ⇑v₀
  have hx_norm : x ⬝ᵥ x = 1 := by
    have hinner : inner ℝ v₀ v₀ = dotProduct x x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 _, one_pow]
  have hx_eig : A *ᵥ x = μ_max • x := by
    have heig := Matrix.IsHermitian.mulVec_eigenvectorBasis hA (e ⟨0, Fintype.card_pos⟩)
    have hval : Matrix.IsHermitian.eigenvalues hA (e ⟨0, Fintype.card_pos⟩) = μ_max := by
      simp [Matrix.IsHermitian.eigenvalues, e, μ_max, adjEigenvalues_def]
    rw [← hval]
    exact heig
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
  let k := (G.improperChromaticNumber d).toNat
  obtain ⟨c, hc, _⟩ := G.exists_isImproperColoring_fin_improperChromaticNumber d
  let I := {i : Fin k // ∃ v : V, c v = i ∧ x v ≠ 0}
  have hI_ne : Nonempty I := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx_ne; exact ⟨⟨c v, v, rfl, hv⟩⟩
  let U := colorRestrictionMatrix c x
  obtain ⟨hU, hUy⟩ := colorRestrictionMatrix_orthonormal_and_mulVec c x
  let B : Matrix I I ℝ := Uᴴ * A * U
  let hB := Matrix.isHermitian_conjTranspose_mul_mul U hA
  have hinter : Matrix.Interlaces hB hA := Matrix.Interlaces.conjTranspose_mul_mul hA hU
  let m := Fintype.card I
  have hm_pos : 0 < m := Fintype.card_pos
  have hB_lower : ∀ r : Fin m, μ_min ≤ hB.eigenvaluesInc r := fun r ↦ by
    have h0 := hA.eigenvaluesInc_mono (Fin.zero_le (Fin.castLE hinter.card_le r))
    have hrev : (0 : Fin (Fintype.card V)).rev =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := Fin.ext (by simp)
    rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev] at h0
    exact (adjEigenvalues_def G ▸ h0).trans (hinter.le_eigenvaluesInc r)
  let y : I → ℝ := fun i ↦ Real.sqrt (colorClassSqNorm c x i.val)
  have hy_ne : y ≠ 0 := fun h0 ↦ hx_ne (by
    have h1 : U *ᵥ y = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hUy.symm.trans h1)
  have hB_upper : μ_max ≤ hB.eigenvaluesInc ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ := by
    have hray_B : Matrix.rayleighQuotient B y = μ_max := by
      have hBT : B = Uᵀ * A * U := by simp [B, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hUT : Uᵀ * U = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
      rw [hBT, Matrix.rayleighQuotient_conjTranspose_mul_mul A hUT y, hUy,
        Matrix.rayleighQuotient_def, hx_eig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one,
        div_one]
    exact hray_B ▸ hB.rayleighQuotient_le_eigenvaluesInc_last hy_ne
  have htr_upper : B.trace ≤ (m : ℝ) * (d : ℝ) := by
    rw [Matrix.trace]
    calc ∑ i : I, B i i ≤ ∑ _i : I, (d : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ colorRestrictionMatrix_diag_le G hc x i
      _ = (m : ℝ) * (d : ℝ) := by simp [m]
  have htr_lower : μ_max + ((m : ℝ) - 1) * μ_min ≤ B.trace := by
    let r_last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    have htr_eigs : B.trace = ∑ r : Fin m, hB.eigenvaluesInc r := by
      have h1 := hB.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
      let eI := Fintype.equivOfCardEq (Fintype.card_fin m)
      have h2 : ∑ i : I, hB.eigenvalues i = ∑ r : Fin m, hB.eigenvalues₀ r :=
        Fintype.sum_equiv eI.symm _ _ fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, eI]
      have h3 : ∑ r : Fin m, hB.eigenvalues₀ r = ∑ r : Fin m, hB.eigenvaluesInc r :=
        Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ by
          simp [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
      exact h1.trans (h2.trans h3)
    rw [htr_eigs, ← Finset.add_sum_erase _ _ (Finset.mem_univ r_last)]
    have hrest : ((m : ℝ) - 1) * μ_min ≤ ∑ r ∈ Finset.univ.erase r_last, hB.eigenvaluesInc r := by
      have hcard : ((Finset.univ.erase r_last).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r_last), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hm_pos, Nat.cast_one]
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun r _ ↦ hB_lower r
    linarith
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Fintype.card_subtype_le _ : m ≤ Fintype.card (Fin k)).trans_eq
      (Fintype.card_fin k)
  calc μ_max - μ_min ≤ (m : ℝ) * ((d : ℝ) - μ_min) := by linarith
    _ ≤ (k : ℝ) * ((d : ℝ) - μ_min) :=
        mul_le_mul_of_nonneg_right hm_le_k (by linarith [G.adjEigenvalues_last_nonpos])

/-- **Bilu's adjacency spectral bound (ratio form, 2006)**: for any nonempty finite simple graph
`G` and defect bound `d : ℕ` satisfying `G ≠ ⊥ ∨ 0 < d`, `(μ_max - μ_min) / (d - μ_min) ≤
(G.improperChromaticNumber d).toNat`. -/
theorem improperChromaticNumber_ge_adj [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hGd : G ≠ ⊥ ∨ 0 < d) :
    let μ_max := G.adjEigenvalues ⟨0, Fintype.card_pos⟩
    let μ_min := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (μ_max - μ_min) / ((d : ℝ) - μ_min) ≤ ((G.improperChromaticNumber d).toNat : ℝ) := by
  intro μ_max μ_min
  have hden : 0 < (d : ℝ) - μ_min := by
    rcases hGd with hG | hd
    · linarith [adjEigenvalues_last_le_neg_one_of_ne_bot hG, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [G.adjEigenvalues_last_nonpos]
  exact (div_le_iff₀ hden).mpr (G.improperChromaticNumber_ge_adj_mul d)

end BiluBound

/-! ### 3. Normalized Laplacian Ascending Spectrum and Rayleigh Equality Bridge -/

section NormLapSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending eigenvalues `0 ≤ λ_0 ≤ ... ≤ λ_{n-1} ≤ 2` of Fan Chung's normalized Laplacian
`G.normLapMatrix`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def normLapEigenvaluesInc (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  G.isHermitian_normLapMatrix.eigenvaluesInc

/-- Definitional expansion of `SimpleGraph.normLapEigenvaluesInc`. -/
theorem normLapEigenvaluesInc_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapEigenvaluesInc = G.isHermitian_normLapMatrix.eigenvaluesInc := rfl

/-- Pointwise evaluation of `SimpleGraph.normLapEigenvaluesInc`. -/
@[simp, grind =]
theorem normLapEigenvaluesInc_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.normLapEigenvaluesInc i = G.isHermitian_normLapMatrix.eigenvaluesInc i := rfl

/-- Every ascending normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvaluesInc_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : 0 ≤ G.normLapEigenvaluesInc i := by
  rw [normLapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
  exact G.eigenvalues₀_normLapMatrix_nonneg i.rev

/-- Every ascending normalized Laplacian eigenvalue is at most `2`. -/
theorem normLapEigenvaluesInc_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : G.normLapEigenvaluesInc i ≤ 2 := by
  rw [normLapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
  exact G.eigenvalues₀_normLapMatrix_le_two i.rev

/-- The ascending normalized Laplacian eigenvalue tuple `G.normLapEigenvaluesInc` is monotone. -/
theorem normLapEigenvaluesInc_mono (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone G.normLapEigenvaluesInc := G.isHermitian_normLapMatrix.eigenvaluesInc_mono

/-- On a nonempty finite simple graph, the smallest normalized Laplacian eigenvalue is `0`. -/
theorem normLapEigenvaluesInc_zero_eq_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapEigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by
  have hge := G.normLapEigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩
  have hle : G.normLapEigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ 0 := by
    by_cases hG : G = ⊥
    · subst hG
      let x : V → ℝ := fun _ ↦ 1
      have hx : x ≠ 0 := fun h0 ↦ by have := congrFun h0 (Classical.arbitrary V); simp [x] at this
      have hray : Matrix.rayleighQuotient (⊥ : SimpleGraph V).normLapMatrix x = 0 := by
        simp [Matrix.rayleighQuotient_def]
      have hle0 :=
        (⊥ : SimpleGraph V).isHermitian_normLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hx
      rwa [hray] at hle0
    · obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hG
      let s : V → ℝ := fun w ↦ Real.sqrt (G.degree w)
      have hs : s ≠ 0 := fun h0 ↦ by
        have hu : s u = 0 := congrFun h0 u
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)]
      have hray : Matrix.rayleighQuotient G.normLapMatrix s = 0 := by
        rw [Matrix.rayleighQuotient_def, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, dotProduct_zero,
          zero_div]
      have hle0 := G.isHermitian_normLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hs
      rwa [hray] at hle0
  exact le_antisymm hle hge

/-- On any finite simple graph with at least one edge (`G ≠ ⊥`), the largest normalized Laplacian
eigenvalue strictly exceeds `1`. -/
theorem one_lt_normLapEigenvaluesInc_last [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    1 < G.normLapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hG
  have huv : u ≠ v := G.ne_of_adj hadj
  have hdu : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  have hdv : 0 < G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
  let y : V → ℝ := fun w ↦ if w = u then 1 else if w = v then -1 else 0
  have hy_ne : y ≠ 0 := fun h0 ↦ by have := congrFun h0 u; simp [y] at this
  have hyy : y ⬝ᵥ y = 2 := by
    have hterm : ∀ w : V, y w * y w = (if w = u then (1 : ℝ) else 0) +
        if w = v then 1 else 0 := fun w ↦ by
      by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all [y, huv.symm]
    simp only [dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]; norm_num
  have hyLy : y ⬝ᵥ (G.normLapMatrix *ᵥ y) =
      2 + 2 * (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by
    have hmul : ∀ x : V, (G.normLapMatrix *ᵥ y) x =
        G.normLapMatrix x u - G.normLapMatrix x v := fun x ↦ by
      simp only [Matrix.mulVec, dotProduct, y]
      have hterm : ∀ w : V,
          G.normLapMatrix x w * (if w = u then 1 else if w = v then -1 else 0) =
            (if w = u then G.normLapMatrix x u else 0) -
              if w = v then G.normLapMatrix x v else 0 := fun w ↦ by
        by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all [huv.symm]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdot : y ⬝ᵥ (G.normLapMatrix *ᵥ y) =
        (G.normLapMatrix u u - G.normLapMatrix u v) -
          (G.normLapMatrix v u - G.normLapMatrix v v) := by
      simp only [dotProduct, hmul]
      have hterm : ∀ x : V,
          y x * (G.normLapMatrix x u - G.normLapMatrix x v) =
            (if x = u then G.normLapMatrix u u - G.normLapMatrix u v else 0) -
              if x = v then G.normLapMatrix v u - G.normLapMatrix v v else 0 := fun x ↦ by
        by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp_all [y, huv.symm]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdot, G.normLapMatrix_apply_self_of_degree_pos hdu,
      G.normLapMatrix_apply_self_of_degree_pos hdv, G.normLapMatrix_apply_of_adj hadj,
      G.normLapMatrix_apply_of_adj hadj.symm, mul_comm (G.degree v : ℝ) (G.degree u : ℝ)]
    ring
  have hinv_pos : 0 < (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by positivity
  have hray_gt : 1 < Matrix.rayleighQuotient G.normLapMatrix y := by
    rw [Matrix.rayleighQuotient_def, hyLy, hyy]; linarith
  exact hray_gt.trans_le (by simpa [normLapEigenvaluesInc_def] using
    G.isHermitian_normLapMatrix.rayleighQuotient_le_eigenvaluesInc_last hy_ne)

/-- Equality in the Rayleigh upper bound for `G.normLapMatrix` forces `x` to be an eigenvector
for the largest eigenvalue `λ_max`. -/
theorem normLapMatrix_mulVec_eq_smul_of_dotProduct [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ}
    (hx : x ⬝ᵥ (G.normLapMatrix *ᵥ x) =
      G.normLapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (x ⬝ᵥ x)) :
    G.normLapMatrix *ᵥ x =
      G.normLapEigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x := by
  let hA := G.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let lamMax := G.normLapEigenvaluesInc
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hnorm : x ⬝ᵥ x = ∑ j : Fin (Fintype.card V), (b.repr xL j) ^ 2 := by
    calc x ⬝ᵥ x = ‖xL‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
      _ = ‖b.repr xL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr xL).symm ▸ rfl
      _ = ∑ j : Fin (Fintype.card V), (b.repr xL j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrepr_A : ∀ j : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin G.normLapMatrix xL) j = hA.eigenvalues₀ j * b.repr xL j :=
    fun j ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, xL]
      have hBj : G.normLapMatrix *ᵥ ⇑(b j) = hA.eigenvalues₀ j • ⇑(b j) := by
        simpa [b, Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e j)
      rw [dotProduct_comm, ← G.isSymm_normLapMatrix.dotProduct_mulVec_comm, hBj,
        dotProduct_smul, smul_eq_mul]
  have hquad : x ⬝ᵥ (G.normLapMatrix *ᵥ x) =
      ∑ j : Fin (Fintype.card V), hA.eigenvalues₀ j * (b.repr xL j) ^ 2 := by
    calc x ⬝ᵥ (G.normLapMatrix *ᵥ x) = ⟪xL, Matrix.toEuclideanLin G.normLapMatrix xL⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
      _ = ⟪b.repr xL, b.repr (Matrix.toEuclideanLin G.normLapMatrix xL)⟫_ℝ :=
            (b.repr.inner_map_map _ _).symm
      _ = ∑ j : Fin (Fintype.card V), hA.eigenvalues₀ j * (b.repr xL j) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_A]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hres : ‖Matrix.toEuclideanLin G.normLapMatrix xL - lamMax • xL‖ ^ 2 =
      ∑ j : Fin (Fintype.card V), (lamMax - hA.eigenvalues₀ j) ^ 2 * (b.repr xL j) ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hrepr_A]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hle_eig : ∀ j : Fin (Fintype.card V), hA.eigenvalues₀ j ≤ lamMax := fun j ↦ by
    have h0 : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.eigenvalues₀_antitone (Nat.zero_le j.val)
    have hrev : (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card V)).rev = ⟨0, Fintype.card_pos⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [← hrev] at h0
    simpa [lamMax, normLapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def] using h0
  have hdiff : ∑ j : Fin (Fintype.card V),
      (lamMax - hA.eigenvalues₀ j) * (b.repr xL j) ^ 2 = 0 := by
    have hsub : lamMax * (x ⬝ᵥ x) - x ⬝ᵥ (G.normLapMatrix *ᵥ x) = 0 := sub_eq_zero.mpr hx.symm
    rw [hnorm, hquad, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (Fintype.card V))),
      (lamMax - hA.eigenvalues₀ j) * (b.repr xL j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle_eig j)) (sq_nonneg _)).mp hdiff
  have hres0 : ‖Matrix.toEuclideanLin G.normLapMatrix xL - lamMax • xL‖ ^ 2 = 0 := by
    rw [hres]
    exact Finset.sum_eq_zero fun j hj ↦ by
      calc (lamMax - hA.eigenvalues₀ j) ^ 2 * (b.repr xL j) ^ 2
          = (lamMax - hA.eigenvalues₀ j) * ((lamMax - hA.eigenvalues₀ j) * (b.repr xL j) ^ 2) :=
            by ring
        _ = 0 := by rw [hterm j hj, mul_zero]
  have hlin : Matrix.toEuclideanLin G.normLapMatrix xL = lamMax • xL :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hres0))
  exact funext fun v ↦ congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hlin

/-- When every vertex of `G` has positive degree, `D^{1/2} g` is a `μ`-eigenvector of
`G.normLapMatrix` if and only if `L(G) g = μ • D(G) g`. -/
theorem normLapMatrix_mulVec_sqrtDeg_eq_smul_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (g : V → ℝ) (μ : ℝ) :
    G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ g) = μ • (G.sqrtDegMatrix *ᵥ g) ↔
      G.lapMatrix ℝ *ᵥ g = μ • (G.degMatrix ℝ *ᵥ g) := by
  have hsq : G.sqrtDegMatrix * G.sqrtDegMatrix = G.degMatrix ℝ := by
    rw [G.sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]; ext u v
    by_cases huv : u = v
    · subst huv; simp [degMatrix, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · simp [degMatrix, huv]
  have hinv : G.invSqrtDegMatrix * G.sqrtDegMatrix = 1 := by
    rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix]; ext u v
    by_cases huv : u = v
    · subst huv; simp [(hdeg u).ne']
    · simp [huv]
  constructor
  · intro h
    calc G.lapMatrix ℝ *ᵥ g
        = (G.sqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix) *ᵥ g := by
          rw [G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix]
      _ = G.sqrtDegMatrix *ᵥ (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ g)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = G.sqrtDegMatrix *ᵥ (μ • (G.sqrtDegMatrix *ᵥ g)) := by rw [h]
      _ = μ • (G.degMatrix ℝ *ᵥ g) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hsq]
  · intro h
    calc G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ g)
        = (1 * G.normLapMatrix * G.sqrtDegMatrix) *ᵥ g := by rw [one_mul, Matrix.mulVec_mulVec]
      _ = ((G.invSqrtDegMatrix * G.sqrtDegMatrix) * G.normLapMatrix * G.sqrtDegMatrix) *ᵥ g := by
          rw [hinv]
      _ = G.invSqrtDegMatrix *ᵥ (G.lapMatrix ℝ *ᵥ g) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc G.invSqrtDegMatrix, ← Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc G.sqrtDegMatrix,
            G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix]
      _ = μ • ((G.invSqrtDegMatrix * (G.sqrtDegMatrix * G.sqrtDegMatrix)) *ᵥ g) := by
          rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hsq]
      _ = μ • (G.sqrtDegMatrix *ᵥ g) := by rw [← Matrix.mul_assoc, hinv, one_mul]

end NormLapSpectrum

/-! ### 4. Complete-Graph Normalized Laplacian Spectrum -/

section CompleteGraphSpectrum

private lemma normLapEigenvaluesInc_top_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : Fin (Fintype.card (Fin n)),
      (⊤ : SimpleGraph (Fin n)).normLapEigenvaluesInc k =
        if k.val = 0 then 0 else (n : ℝ) / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let G : SimpleGraph (Fin n) := ⊤
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have hv := congr_fun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
    simp [ones] at hv
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ ones)ᗮ
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace_fin] at hadd
    change 1 + Module.finrank ℝ W = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
    (LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := W)).eigenvectorBasis hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ (Fin n)) else c • ones
  let μ : Fin n → ℝ := fun k ↦ if k.val < n - 1 then (n : ℝ) / ((n : ℝ) - 1) else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).property, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).property
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c, one_div]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hn_pos.ne']
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hdeg : ∀ v : Fin n, G.degree v = n - 1 := fun v ↦ by simp [G, complete_graph_degree]
  have hL_ones : G.normLapMatrix *ᵥ ones.ofLp = 0 := by
    have h0 := G.normLapMatrix_mulVec_sqrtDeg_eq_zero
    have hne_s : Real.sqrt (n - 1 : ℕ) ≠ 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact (Real.sqrt_pos.mpr hn1_pos).ne'
    have hvec : (fun v : Fin n ↦ Real.sqrt (G.degree v)) =
        Real.sqrt (n - 1 : ℕ) • ones.ofLp := by ext v; simp [ones, hdeg v]
    rw [hvec, Matrix.mulVec_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hne_s
  have hL_W : ∀ w ∈ W, G.normLapMatrix *ᵥ w.ofLp = ((n : ℝ) / ((n : ℝ) - 1)) • w.ofLp := by
    intro w hw
    have hsum0 : ∑ v : Fin n, w.ofLp v = 0 := by
      have hmem := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
      simpa [ones, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hmem
    have hsqrt_sq : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, Real.mul_self_sqrt hn1_pos.le]
    ext u
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ v : Fin n, G.normLapMatrix u v * w.ofLp v =
        (if v = u then (1 + ((n : ℝ) - 1)⁻¹) * w.ofLp u else 0) -
          ((n : ℝ) - 1)⁻¹ * w.ofLp v := fun v ↦ by
      by_cases hvu : v = u
      · subst hvu
        have hdu : 0 < G.degree v := by rw [hdeg v]; omega
        rw [G.normLapMatrix_apply_self_of_degree_pos hdu]
        simp only [↓reduceIte]; ring
      · have hadj : G.Adj u v := (top_adj u v).mpr (Ne.symm hvu)
        rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj, hdeg u, hdeg v, hsqrt_sq]
        simp only [hvu, ↓reduceIte, zero_sub, neg_mul]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
    field_simp [hn1_pos.ne']; ring
  have hBeig : ∀ k : Fin n, Matrix.toEuclideanLin G.normLapMatrix (B k) = μ k • B k := fun k ↦ by
    rw [hBk k]
    apply PiLp.ext; intro u
    by_cases hk : k.val < n - 1
    · simp only [Bvec, μ, hk, ↓reduceDIte, ↓reduceIte, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul]
      exact congr_fun (hL_W _ (bW ⟨k.val, hk⟩).property) u
    · simp only [Bvec, μ, hk, ↓reduceDIte, ↓reduceIte, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_smul, Matrix.mulVec_smul, hL_ones, smul_zero, Pi.zero_apply,
        zero_mul]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp [μ, hi, hj]
    · simp only [μ, hi, hj, ↓reduceIte]; exact div_nonneg hn_pos.le hn1_pos.le
    · have : i.val ≤ j.val := hij; omega
    · simp [μ, hi, hj]
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix
  let eN : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hB'eig : ∀ k : Fin (Fintype.card (Fin n)),
      Matrix.toEuclideanLin G.normLapMatrix ((B.reindex eN) k) =
        (μ ∘ eN.symm) k • (B.reindex eN) k := fun k ↦ by
    simpa [OrthonormalBasis.reindex_apply] using hBeig (eN.symm k)
  have heigs := hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace (B.reindex eN).toBasis
    (fun _ _ h ↦ hμ_anti h) hB'eig
  intro k
  rw [normLapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
  have hval : G.isHermitian_normLapMatrix.eigenvalues₀ k.rev = μ (eN.symm k.rev) := by
    simpa [Matrix.IsHermitian.eigenvalues₀] using congrFun heigs k.rev
  rw [hval]
  have hlt_iff : (eN.symm k.rev).val < n - 1 ↔ k.val ≠ 0 := by
    have hklt : k.val < Fintype.card (Fin n) := k.isLt
    simp only [eN, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev, Fintype.card_fin]
      at hklt ⊢
    omega
  by_cases hk0 : k.val = 0
  · have hrev : ¬ (eN.symm k.rev).val < n - 1 := hlt_iff.not.mpr (not_not.mpr hk0)
    simp [μ, hk0, hrev]
  · have hrev : (eN.symm k.rev).val < n - 1 := hlt_iff.mpr hk0
    simp [μ, hk0, hrev]

/-- On `Fin n` with `2 ≤ n`, the smallest normalized Laplacian eigenvalue of `⊤` is `0`. -/
theorem normLapEigenvaluesInc_top_zero {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).normLapEigenvaluesInc ⟨0, by simp; omega⟩ = 0 := by
  rw [normLapEigenvaluesInc_top_eq hn]; simp

/-- On `Fin n` with `2 ≤ n`, every normalized Laplacian eigenvalue of `⊤` at index `1 ≤ i` equals
`n / (n - 1)`. -/
theorem normLapEigenvaluesInc_top_of_pos {n : ℕ} (hn : 2 ≤ n)
    {i : Fin (Fintype.card (Fin n))} (hi : 1 ≤ i.val) :
    (⊤ : SimpleGraph (Fin n)).normLapEigenvaluesInc i = (n : ℝ) / ((n : ℝ) - 1) := by
  rw [normLapEigenvaluesInc_top_eq hn i]
  simp [show i.val ≠ 0 by omega]

end CompleteGraphSpectrum

end SimpleGraph
