/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Top-K Coordinate Sparsification Compressor

Reusable theory of the deterministic Top-$K$ coordinate sparsification compressor on
finite-dimensional real Euclidean spaces `EuclideanSpace ℝ ι`:

- Deterministic tie-breaking rank `Optimization.topKRankFin` on `Fin d`, counting the number of
  coordinates strictly exceeding $u_j$ in the strict total order
  $(|u_i|, -i) > (|u_j|, -j)$, together with its strict range bound `< d`, injectivity,
  bijectivity onto `Fin d`, magnitude monotonicity, and Borel measurability.
- Top-$K$ coordinate support `Optimization.topKSupport` on arbitrary finite index types
  `[Fintype ι] [DecidableEq ι]` via `Fintype.equivFin ι`, exact cardinality
  $\min(K, \mathrm{card}(\iota))$, and entrywise / squared-entry dominance between retained and
  discarded coordinates.
- Deterministic Top-$K$ sparsification operator `Optimization.topKApply`, its boundary identities
  ($K = 0$, $u = 0$, $\mathrm{card}(\iota) \le K$), orthogonality
  $\langle C_{\mathrm{Top}K}(u), u - C_{\mathrm{Top}K}(u) \rangle = 0$, Pythagorean norm
  decomposition $\|C_{\mathrm{Top}K}(u)\|^2 + \|C_{\mathrm{Top}K}(u) - u\|^2 = \|u\|^2$,
  nonexpansiveness $\|C_{\mathrm{Top}K}(u)\| \le \|u\|$, and Borel measurability.
- Compression fraction `Optimization.topKRatio` ($\delta = K / d \in (0, 1]$ for $1 \le K \le d$)
  and exact deterministic contraction inequality
  $\|C_{\mathrm{Top}K}(u) - u\|^2 \le (1 - K / d) \|u\|^2$.
- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 4)` with $K = 2$
  (`Optimization.exists_nontrivial_topK_witness`) and sharpness on the all-ones vector
  (`Optimization.topKApply_sharpness_allOnes`, `Optimization.not_topKApply_contraction_of_gt`).

## Main declarations

- **Deterministic rank on `Fin d`**: `Optimization.topKRankFin`, `Optimization.topKRankFin_def`,
  `Optimization.topKRankFin_lt`, `Optimization.topKRankFin_injective`,
  `Optimization.topKRankFin_bijective`, `Optimization.exists_topKRankFin_eq`,
  `Optimization.image_topKRankFin_univ`, `Optimization.le_abs_of_topKRankFin_lt`,
  `Optimization.measurable_topKRankFin`.
- **Top-K coordinate support**: `Optimization.topKSupport`, `Optimization.topKSupport_def`,
  `Optimization.mem_topKSupport`, `Optimization.card_topKSupport`,
  `Optimization.card_topKSupport_of_le`, `Optimization.abs_le_abs_of_mem_topKSupport`,
  `Optimization.sq_le_sq_of_mem_topKSupport`.
- **Top-K sparsification operator & measurability**: `Optimization.topKApply`,
  `Optimization.topKApply_def`, `Optimization.topKApply_apply`, `Optimization.topKApply_zero_k`,
  `Optimization.topKApply_zero_vec`, `Optimization.topKApply_of_card_le`,
  `Optimization.inner_topKApply_sub_self`, `Optimization.norm_topKApply_sq_eq`,
  `Optimization.norm_topKApply_sub_sq_eq`, `Optimization.norm_topKApply_sq_add_norm_sub_sq`,
  `Optimization.norm_topKApply_le`, `Optimization.measurable_topKApply`.
- **Compression ratio & contraction bound**: `Optimization.topKRatio`, `Optimization.topKRatio_def`,
  `Optimization.topKRatio_mem_Ioc`, `Optimization.card_mul_norm_topKApply_sub_sq_le`,
  `Optimization.norm_topKApply_sub_sq_le`, `Optimization.norm_topKApply_sub_sq_le_div`.
- **Positive and sharpness witnesses**: `Optimization.exists_nontrivial_topK_witness`,
  `Optimization.topKApply_sharpness_allOnes`, `Optimization.not_topKApply_contraction_of_gt`.

## References

* Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, Peter Richtárik, *Kimad: Adaptive Gradient
  Compression with Bandwidth Awareness*, arXiv:2312.08053 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace Optimization

/-! ### Deterministic magnitude-index rank on `Fin d` -/

section TopKRankFin

/-- Deterministic $0$-indexed rank of coordinate `j : Fin d` in `u : EuclideanSpace ℝ (Fin d)`
ordered by decreasing absolute value with ties broken by smaller index. -/
noncomputable def topKRankFin {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ |u j| < |u i| ∨ (|u j| = |u i| ∧ i < j)).card

/-- Definitional unfolding of `Optimization.topKRankFin`. -/
theorem topKRankFin_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    topKRankFin u j =
      (Finset.univ.filter fun i : Fin d ↦ |u j| < |u i| ∨ (|u j| = |u i| ∧ i < j)).card :=
  rfl

private def topKBeats {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : Prop :=
  |u j| < |u i| ∨ (|u j| = |u i| ∧ i < j)

private lemma topKBeats_irrefl {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ¬ topKBeats u j j := by
  simp [topKBeats]

private lemma topKBeats_trans {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {a b c : Fin d}
    (hab : topKBeats u a b) (hbc : topKBeats u b c) :
    topKBeats u a c := by
  rcases hab with hab_lt | ⟨hab_eq, hab_idx⟩
  · rcases hbc with hbc_lt | ⟨hbc_eq, _⟩
    · exact Or.inl (hbc_lt.trans hab_lt)
    · exact Or.inl (hbc_eq ▸ hab_lt)
  · rcases hbc with hbc_lt | ⟨hbc_eq, hbc_idx⟩
    · exact Or.inl (hab_eq ▸ hbc_lt)
    · exact Or.inr ⟨hbc_eq.trans hab_eq, hab_idx.trans hbc_idx⟩

private lemma topKBeats_trichotomy {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {j₁ j₂ : Fin d}
    (hne : j₁ ≠ j₂) :
    topKBeats u j₁ j₂ ∨ topKBeats u j₂ j₁ := by
  rcases lt_trichotomy |u j₁| |u j₂| with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy j₁ j₂ with hij | rfl | hji
    · exact Or.inl (Or.inr ⟨heq.symm, hij⟩)
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inr ⟨heq, hji⟩)
  · exact Or.inl (Or.inl hgt)

private lemma topKRankFin_lt_of_beats {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {a b : Fin d}
    (hab : topKBeats u a b) :
    topKRankFin u a < topKRankFin u b := by
  rw [topKRankFin_def, topKRankFin_def]
  have hsub :
      (Finset.univ.filter fun i : Fin d ↦ |u a| < |u i| ∨ (|u a| = |u i| ∧ i < a)) ⊂
        (Finset.univ.filter fun i : Fin d ↦ |u b| < |u i| ∨ (|u b| = |u i| ∧ i < b)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ a, hab⟩
      · rw [Finset.mem_filter]
        exact fun h ↦ topKBeats_irrefl u a h.2
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, topKBeats_trans u hi.2 hab⟩
  exact Finset.card_lt_card hsub

/-- Every coordinate rank `Optimization.topKRankFin u j` is strictly less than the dimension `d`. -/
theorem topKRankFin_lt {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    topKRankFin u j < d := by
  rw [topKRankFin_def]
  have hsub :
      (Finset.univ.filter fun i : Fin d ↦ |u j| < |u i| ∨ (|u j| = |u i| ∧ i < j)) ⊂
        (Finset.univ : Finset (Fin d)) := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, lt_irrefl, and_false, or_self,
      not_false_eq_true]
  exact (Finset.card_lt_card hsub).trans_eq (Finset.card_fin d)

/-- `Optimization.topKRankFin u` assigns distinct ranks to distinct coordinates. -/
theorem topKRankFin_injective {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Function.Injective (topKRankFin u) := by
  intro j₁ j₂ heq
  by_contra hne
  rcases topKBeats_trichotomy u hne with h12 | h21
  · exact (topKRankFin_lt_of_beats u h12).ne heq
  · exact (topKRankFin_lt_of_beats u h21).ne heq.symm

/-- Viewed as a map `Fin d → Fin d`, `Optimization.topKRankFin u` is a bijection. -/
theorem topKRankFin_bijective {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Function.Bijective (fun j : Fin d ↦ (⟨topKRankFin u j, topKRankFin_lt u j⟩ : Fin d)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun j₁ j₂ h ↦ topKRankFin_injective u (congr_arg Fin.val h), rfl⟩

/-- Every rank `r < d` is attained by some coordinate `j : Fin d`. -/
theorem exists_topKRankFin_eq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {r : ℕ} (hr : r < d) :
    ∃ j : Fin d, topKRankFin u j = r := by
  obtain ⟨j, hj⟩ := (topKRankFin_bijective u).2 ⟨r, hr⟩
  exact ⟨j, congr_arg Fin.val hj⟩

/-- The image of `Finset.univ` under `Optimization.topKRankFin u` is `Finset.range d`. -/
theorem image_topKRankFin_univ {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.image (topKRankFin u) = Finset.range d := by
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ topKRankFin_lt u j, fun hr ↦ exists_topKRankFin_eq u hr⟩

/-- Smaller rank implies larger or equal coordinate magnitude: if
`topKRankFin u j < topKRankFin u j'`, then `|u j'| ≤ |u j|`. -/
theorem le_abs_of_topKRankFin_lt {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {j j' : Fin d}
    (h : topKRankFin u j < topKRankFin u j') :
    |u j'| ≤ |u j| := by
  by_contra! hlt
  have hrank : topKRankFin u j' < topKRankFin u j :=
    topKRankFin_lt_of_beats u (Or.inl hlt)
  exact lt_asymm h hrank

/-- For each coordinate `j : Fin d`, the rank map `u ↦ topKRankFin u j` is Borel measurable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_topKRankFin {d : ℕ} (j : Fin d) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ topKRankFin u j) := by
  have heq :
      (fun u : EuclideanSpace ℝ (Fin d) ↦ topKRankFin u j) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, if (|u j| < |u i| ∨ (|u j| = |u i| ∧ i < j)) then (1 : ℕ) else 0 := by
    ext u
    rw [topKRankFin_def, Finset.card_filter]
  rw [heq]
  have habs : ∀ k : Fin d, Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ |u k|) :=
    fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).abs.measurable
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hlt : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | |u j| < |u i|} :=
    measurableSet_lt (habs j) (habs i)
  have heq_abs : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | |u j| = |u i|} :=
    measurableSet_eq_fun (habs j) (habs i)
  have hidx : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | i < j} := by
    by_cases hij : i < j
    · simp [hij]
    · simp [hij]
  have hpred :
      MeasurableSet {u : EuclideanSpace ℝ (Fin d) | |u j| < |u i| ∨ (|u j| = |u i| ∧ i < j)} :=
    hlt.union (heq_abs.inter hidx)
  exact Measurable.ite hpred measurable_const measurable_const

end TopKRankFin

/-! ### Top-K coordinate support on general finite index types -/

section TopKSupport

/-- Top-$K$ coordinate support of `u : EuclideanSpace ℝ ι`, consisting of the
`min K (Fintype.card ι)` coordinates of largest magnitude (with deterministic tie-breaking via
`Fintype.equivFin ι`). -/
noncomputable def topKSupport (ι : Type*) [Fintype ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) : Finset ι :=
  let e := Fintype.equivFin ι
  Finset.univ.filter fun j : ι ↦ topKRankFin (WithLp.toLp 2 (u ∘ e.symm)) (e j) < K

/-- Definitional unfolding of `Optimization.topKSupport`. -/
theorem topKSupport_def (ι : Type*) [Fintype ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    topKSupport ι K u =
      let e := Fintype.equivFin ι
      Finset.univ.filter fun j : ι ↦ topKRankFin (WithLp.toLp 2 (u ∘ e.symm)) (e j) < K :=
  rfl

/-- Membership characterization for `Optimization.topKSupport`. -/
@[simp, grind =]
theorem mem_topKSupport {ι : Type*} [Fintype ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) (j : ι) :
    j ∈ topKSupport ι K u ↔
      topKRankFin (WithLp.toLp 2 (u ∘ (Fintype.equivFin ι).symm))
        (Fintype.equivFin ι j) < K := by
  rw [topKSupport_def]
  simp

/-- The cardinality of `Optimization.topKSupport ι K u` equals `min K (Fintype.card ι)`. -/
theorem card_topKSupport (ι : Type*) [Fintype ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    (topKSupport ι K u).card = min K (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  let uFin : EuclideanSpace ℝ (Fin (Fintype.card ι)) := WithLp.toLp 2 (u ∘ e.symm)
  let SFin : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ topKRankFin uFin k < K
  have hmap : topKSupport ι K u = SFin.map e.symm.toEmbedding := by
    ext j
    simp [topKSupport_def, SFin, uFin, e]
  have himg : SFin.image (topKRankFin uFin) = Finset.range (min K (Fintype.card ι)) := by
    ext r
    simp only [SFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨k, hkK, rfl⟩
      exact ⟨hkK, topKRankFin_lt uFin k⟩
    · rintro ⟨hrK, hrd⟩
      obtain ⟨k, rfl⟩ := exists_topKRankFin_eq uFin hrd
      exact ⟨k, hrK, rfl⟩
  rw [hmap, Finset.card_map, ← Finset.card_image_of_injective SFin (topKRankFin_injective uFin),
    himg, Finset.card_range]

/-- When `K ≤ Fintype.card ι`, `Optimization.topKSupport ι K u` has cardinality `K`. -/
theorem card_topKSupport_of_le {ι : Type*} [Fintype ι] {K : ℕ}
    (hK : K ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    (topKSupport ι K u).card = K := by
  rw [card_topKSupport, Nat.min_eq_left hK]

/-- Every coordinate in `Optimization.topKSupport ι K u` dominates every coordinate outside it in
absolute value. -/
theorem abs_le_abs_of_mem_topKSupport {ι : Type*} [Fintype ι] {K : ℕ}
    {u : EuclideanSpace ℝ ι} {j j' : ι}
    (hj : j ∈ topKSupport ι K u) (hj' : j' ∉ topKSupport ι K u) :
    |u j'| ≤ |u j| := by
  rw [mem_topKSupport] at hj hj'
  push Not at hj'
  have hrank :
      topKRankFin (WithLp.toLp 2 (u ∘ (Fintype.equivFin ι).symm)) (Fintype.equivFin ι j) <
        topKRankFin (WithLp.toLp 2 (u ∘ (Fintype.equivFin ι).symm))
          (Fintype.equivFin ι j') :=
    lt_of_lt_of_le hj hj'
  have habs := le_abs_of_topKRankFin_lt _ hrank
  simpa using habs

/-- Every coordinate in `Optimization.topKSupport ι K u` dominates every coordinate outside it in
squared value. -/
theorem sq_le_sq_of_mem_topKSupport {ι : Type*} [Fintype ι] {K : ℕ}
    {u : EuclideanSpace ℝ ι} {j j' : ι}
    (hj : j ∈ topKSupport ι K u) (hj' : j' ∉ topKSupport ι K u) :
    (u j') ^ 2 ≤ (u j) ^ 2 :=
  sq_le_sq.mpr (abs_le_abs_of_mem_topKSupport hj hj')

end TopKSupport

/-! ### Top-K coordinate sparsification operator and measurability -/

section TopKOperator

/-- Deterministic Top-$K$ coordinate sparsification operator on `EuclideanSpace ℝ ι`, retaining
the `min K (Fintype.card ι)` largest-magnitude coordinates and zeroing out the rest. -/
noncomputable def topKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ if j ∈ topKSupport ι K u then u j else 0

/-- Definitional unfolding of `Optimization.topKApply`. -/
theorem topKApply_def (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    topKApply ι K u =
      WithLp.toLp 2 fun j ↦ if j ∈ topKSupport ι K u then u j else 0 :=
  rfl

/-- Coordinatewise evaluation of `Optimization.topKApply`. -/
@[simp, grind =]
theorem topKApply_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) (j : ι) :
    topKApply ι K u j = if j ∈ topKSupport ι K u then u j else 0 :=
  rfl

/-- Top-$0$ compression zeroes out every vector. -/
@[simp]
theorem topKApply_zero_k (ι : Type*) [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) :
    topKApply ι 0 u = 0 := by
  ext j
  simp

/-- Top-$K$ compression fixes the zero vector. -/
@[simp]
theorem topKApply_zero_vec (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) :
    topKApply ι K 0 = 0 := by
  ext j
  simp

/-- When `Fintype.card ι ≤ K`, Top-$K$ compression is the identity map. -/
theorem topKApply_of_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : Fintype.card ι ≤ K) (u : EuclideanSpace ℝ ι) :
    topKApply ι K u = u := by
  ext j
  have hmem : j ∈ topKSupport ι K u := by
    rw [mem_topKSupport]
    exact (topKRankFin_lt _ _).trans_le hK
  simp [hmem]

/-- Orthogonality of the Top-$K$ projection `topKApply ι K u` and the residual
`u - topKApply ι K u`. -/
theorem inner_topKApply_sub_self (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    ⟪topKApply ι K u, u - topKApply ι K u⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [PiLp.sub_apply, topKApply_apply]
  by_cases hj : j ∈ topKSupport ι K u <;> simp [hj]

/-- Squared Euclidean norm of `Optimization.topKApply ι K u` as the sum of squared retained
coordinates. -/
theorem norm_topKApply_sq_eq (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    ‖topKApply ι K u‖ ^ 2 = ∑ j ∈ topKSupport ι K u, (u j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ (topKSupport ι K u))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [topKApply_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hj)]
  · intro j _ hj
    rw [topKApply_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), sq, zero_mul]

/-- Squared Euclidean compression error of `Optimization.topKApply ι K u` as the sum of squared
discarded coordinates. -/
theorem norm_topKApply_sub_sq_eq (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    ‖topKApply ι K u - u‖ ^ 2 = ∑ j ∈ Finset.univ \ topKSupport ι K u, (u j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ topKSupport ι K u))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_not : j ∉ topKSupport ι K u := (Finset.mem_sdiff.mp hj).2
    rw [PiLp.sub_apply, topKApply_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hj_not h),
      zero_sub, neg_sq]
  · intro j _ hj
    have hj_mem : j ∈ topKSupport ι K u := by
      by_contra hnot
      exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
    rw [PiLp.sub_apply, topKApply_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hj_mem),
      sub_self, sq, zero_mul]

/-- Pythagorean squared-norm decomposition for Top-$K$ sparsification:
`‖topKApply ι K u‖ ^ 2 + ‖topKApply ι K u - u‖ ^ 2 = ‖u‖ ^ 2`. -/
theorem norm_topKApply_sq_add_norm_sub_sq (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    ‖topKApply ι K u‖ ^ 2 + ‖topKApply ι K u - u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.sub_apply, topKApply_apply]
  by_cases hj : j ∈ topKSupport ι K u <;> simp [hj]

/-- Top-$K$ sparsification never increases the Euclidean norm: `‖topKApply ι K u‖ ≤ ‖u‖`. -/
theorem norm_topKApply_le (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    (u : EuclideanSpace ℝ ι) :
    ‖topKApply ι K u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_topKApply_sq_add_norm_sub_sq ι K u]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The Top-$K$ sparsification map `topKApply ι K` is Borel measurable on `EuclideanSpace ℝ ι`. -/
theorem measurable_topKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) :
    Measurable (topKApply ι K) := by
  let e := Fintype.equivFin ι
  have hlift :
      Measurable (fun u : EuclideanSpace ℝ ι ↦
        (WithLp.toLp 2 (u ∘ e.symm) : EuclideanSpace ℝ (Fin (Fintype.card ι)))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (Fintype.card ι) ↦ ℝ)).measurable.comp ?_
    refine Measurable.of_eval fun k ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (e.symm k)).measurable
  refine (WithLp.measurable_toLp 2 (∀ _ : ι, ℝ)).comp (Measurable.of_eval fun j ↦ ?_)
  have hrank :
      Measurable (fun u : EuclideanSpace ℝ ι ↦
        topKRankFin (WithLp.toLp 2 (u ∘ e.symm)) (e j)) :=
    (measurable_topKRankFin (e j)).comp hlift
  have hsupp : MeasurableSet {u : EuclideanSpace ℝ ι | j ∈ topKSupport ι K u} := by
    have hset :
        {u : EuclideanSpace ℝ ι | j ∈ topKSupport ι K u} =
          {u : EuclideanSpace ℝ ι | topKRankFin (WithLp.toLp 2 (u ∘ e.symm)) (e j) < K} := by
      ext u
      exact mem_topKSupport K u j
    rw [hset]
    exact measurableSet_lt hrank measurable_const
  exact Measurable.ite hsupp
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable measurable_const

end TopKOperator

/-! ### Compression fraction and exact contraction bound -/

section TopKContraction

/-- Compression fraction $\delta = K / d$ of Top-$K$ sparsification on `EuclideanSpace ℝ ι`. -/
noncomputable def topKRatio (ι : Type*) [Fintype ι] (K : ℕ) : ℝ :=
  (K : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `Optimization.topKRatio`. -/
theorem topKRatio_def (ι : Type*) [Fintype ι] (K : ℕ) :
    topKRatio ι K = (K : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- For `1 ≤ K ≤ Fintype.card ι`, the Top-$K$ compression fraction lies in `(0, 1]`. -/
theorem topKRatio_mem_Ioc {ι : Type*} [Fintype ι] {K : ℕ}
    (hK_pos : 1 ≤ K) (hK : K ≤ Fintype.card ι) :
    topKRatio ι K ∈ Set.Ioc (0 : ℝ) 1 := by
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hd_real_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (hK_pos.trans hK)
  refine ⟨div_pos hK_real_pos hd_real_pos, (div_le_one hd_real_pos).mpr ?_⟩
  exact_mod_cast hK

/-- Division-free Top-$K$ contraction inequality: for `K ≤ Fintype.card ι`,
`(Fintype.card ι : ℝ) * ‖topKApply ι K u - u‖ ^ 2 ≤ ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖u‖ ^ 2`. -/
theorem card_mul_norm_topKApply_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : K ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    (Fintype.card ι : ℝ) * ‖topKApply ι K u - u‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖u‖ ^ 2 := by
  let S : Finset ι := topKSupport ι K u
  let T : Finset ι := Finset.univ \ S
  have hS_card : (S.card : ℝ) = (K : ℝ) := by
    exact_mod_cast card_topKSupport_of_le hK u
  have hT_card : (T.card : ℝ) = (Fintype.card ι : ℝ) - (K : ℝ) := by
    have hnat : T.card + S.card = Fintype.card ι := by
      simpa [T, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hcast : (T.card : ℝ) + (S.card : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hdouble :
      ∑ j ∈ S, ∑ j' ∈ T, (u j') ^ 2 ≤ ∑ j ∈ S, ∑ j' ∈ T, (u j) ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun j' hj' ↦ ?_
    exact sq_le_sq_of_mem_topKSupport hj (Finset.mem_sdiff.mp hj').2
  have hlhs :
      ∑ j ∈ S, ∑ j' ∈ T, (u j') ^ 2 = (K : ℝ) * ‖topKApply ι K u - u‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hS_card, ← norm_topKApply_sub_sq_eq ι K u]
  have hrhs :
      ∑ j ∈ S, ∑ j' ∈ T, (u j) ^ 2 = ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖topKApply ι K u‖ ^ 2 := by
    have hinner :
        ∑ j ∈ S, ∑ j' ∈ T, (u j) ^ 2 = ∑ j ∈ S, (T.card : ℝ) * (u j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hinner, ← Finset.mul_sum, hT_card, ← norm_topKApply_sq_eq ι K u]
  have hcore :
      (K : ℝ) * ‖topKApply ι K u - u‖ ^ 2 ≤
        ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖topKApply ι K u‖ ^ 2 := by
    linarith [hdouble, hlhs, hrhs]
  calc
    (Fintype.card ι : ℝ) * ‖topKApply ι K u - u‖ ^ 2
      = (K : ℝ) * ‖topKApply ι K u - u‖ ^ 2 +
          ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖topKApply ι K u - u‖ ^ 2 := by ring
    _ ≤ ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖topKApply ι K u‖ ^ 2 +
          ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖topKApply ι K u - u‖ ^ 2 := by linarith
    _ = ((Fintype.card ι : ℝ) - (K : ℝ)) *
          (‖topKApply ι K u‖ ^ 2 + ‖topKApply ι K u - u‖ ^ 2) := by ring
    _ = ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖u‖ ^ 2 := by
          rw [norm_topKApply_sq_add_norm_sub_sq]

/-- Exact deterministic contraction bound for Top-$K$ sparsification in terms of
`Optimization.topKRatio`: whenever `1 ≤ Fintype.card ι` and `K ≤ Fintype.card ι`,
`‖topKApply ι K u - u‖ ^ 2 ≤ (1 - topKRatio ι K) * ‖u‖ ^ 2`. -/
theorem norm_topKApply_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hd : 1 ≤ Fintype.card ι) (hK : K ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    ‖topKApply ι K u - u‖ ^ 2 ≤ (1 - topKRatio ι K) * ‖u‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hd
  have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := hd_pos.ne'
  have hdiv :
      ‖topKApply ι K u - u‖ ^ 2 ≤
        (((Fintype.card ι : ℝ) - (K : ℝ)) / (Fintype.card ι : ℝ)) * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hd_pos]
    exact card_mul_norm_topKApply_sub_sq_le hK u
  have hratio :
      ((Fintype.card ι : ℝ) - (K : ℝ)) / (Fintype.card ι : ℝ) = 1 - topKRatio ι K := by
    rw [topKRatio_def]
    field_simp [hd_ne]
  rwa [hratio] at hdiv

/-- Expanded-fraction form of `Optimization.norm_topKApply_sub_sq_le`:
`‖topKApply ι K u - u‖ ^ 2 ≤ (1 - (K : ℝ) / (Fintype.card ι : ℝ)) * ‖u‖ ^ 2`. -/
theorem norm_topKApply_sub_sq_le_div {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hd : 1 ≤ Fintype.card ι) (hK : K ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    ‖topKApply ι K u - u‖ ^ 2 ≤ (1 - (K : ℝ) / (Fintype.card ι : ℝ)) * ‖u‖ ^ 2 :=
  norm_topKApply_sub_sq_le hd hK u

end TopKContraction

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Sharpness of the Top-$K$ contraction rate on the all-ones vector in `EuclideanSpace ℝ (Fin d)`
when `1 ≤ K ≤ d`. -/
theorem topKApply_sharpness_allOnes {d K : ℕ} (hK_pos : 1 ≤ K) (hK : K ≤ d) :
    ‖topKApply (Fin d) K (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) -
        WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)‖ ^ 2 =
      (1 - (K : ℝ) / (d : ℝ)) * ‖WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  change ‖topKApply (Fin d) K u - u‖ ^ 2 = (1 - (K : ℝ) / (d : ℝ)) * ‖u‖ ^ 2
  have hd_pos : 1 ≤ d := hK_pos.trans hK
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_norm_sq : ‖u‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u]
  have hsdiff_card : ((Finset.univ \ topKSupport (Fin d) K u).card : ℝ) = (d : ℝ) - (K : ℝ) := by
    have hnat :
        (Finset.univ \ topKSupport (Fin d) K u).card + (topKSupport (Fin d) K u).card = d := by
      simpa [Finset.card_univ] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (topKSupport (Fin d) K u))
    have hcast :
        ((Finset.univ \ topKSupport (Fin d) K u).card : ℝ) +
          (topKSupport (Fin d) K u).card = (d : ℝ) := by exact_mod_cast hnat
    have hK_cast : ((topKSupport (Fin d) K u).card : ℝ) = (K : ℝ) := by
      exact_mod_cast card_topKSupport_of_le (by simpa using hK) u
    linarith
  have herr_sq : ‖topKApply (Fin d) K u - u‖ ^ 2 = (d : ℝ) - (K : ℝ) := by
    rw [norm_topKApply_sub_sq_eq]
    have hsum :
        ∑ j ∈ Finset.univ \ topKSupport (Fin d) K u, (u j) ^ 2 =
          ∑ _ ∈ Finset.univ \ topKSupport (Fin d) K u, (1 : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [u]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hsdiff_card]
  rw [herr_sq, hu_norm_sq]
  field_simp [hd_ne]

/-- No contraction parameter `α > K / d` can hold uniformly for `topKApply (Fin d) K` when
`1 ≤ K ≤ d`. -/
theorem not_topKApply_contraction_of_gt {d K : ℕ} (hK_pos : 1 ≤ K) (hK : K ≤ d) {α : ℝ}
    (hα : (K : ℝ) / (d : ℝ) < α) :
    ¬ ∀ u : EuclideanSpace ℝ (Fin d),
      ‖topKApply (Fin d) K u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2 := by
  intro hall
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (hK_pos.trans hK)
  have hu_norm_sq : ‖u‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u]
  have hle := hall u
  rw [topKApply_sharpness_allOnes hK_pos hK, hu_norm_sq] at hle
  have hlt : (1 - α) * (d : ℝ) < (1 - (K : ℝ) / (d : ℝ)) * (d : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) hd_pos
  linarith

/-- Nontrivial positive witness for Top-$K$ sparsification on `EuclideanSpace ℝ (Fin 4)` with
`K = 2`: `topKApply (Fin 4) 2` preserves `2` coordinates, is Borel measurable, achieves global
contraction factor `1 - 1 / 2 = 1 / 2`, and strictly contracts the squared norm on a nonzero
vector. -/
theorem exists_nontrivial_topK_witness :
    ∃ u : EuclideanSpace ℝ (Fin 4),
      u ≠ 0 ∧
        (topKSupport (Fin 4) 2 u).card = 2 ∧
        topKRatio (Fin 4) 2 = 1 / 2 ∧
        Measurable (topKApply (Fin 4) 2) ∧
        (∀ v : EuclideanSpace ℝ (Fin 4),
          ‖topKApply (Fin 4) 2 v - v‖ ^ 2 ≤ (1 - (1 / 2 : ℝ)) * ‖v‖ ^ 2) ∧
        ‖topKApply (Fin 4) 2 u - u‖ ^ 2 = (1 - (1 / 2 : ℝ)) * ‖u‖ ^ 2 ∧
        ‖topKApply (Fin 4) 2 u - u‖ ^ 2 < ‖u‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ : Fin 4 ↦ (1 : ℝ)
  have hd : 1 ≤ Fintype.card (Fin 4) := by norm_num
  have hK : 2 ≤ Fintype.card (Fin 4) := by norm_num
  have hu_norm_sq : ‖u‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ ^ 2 = 0 := by rw [h0, norm_zero]; norm_num
    linarith [hu_norm_sq, hnorm0]
  have hratio : topKRatio (Fin 4) 2 = 1 / 2 := by rw [topKRatio_def]; norm_num
  have hbound : ∀ v : EuclideanSpace ℝ (Fin 4),
      ‖topKApply (Fin 4) 2 v - v‖ ^ 2 ≤ (1 - (1 / 2 : ℝ)) * ‖v‖ ^ 2 := by
    intro v
    have h := norm_topKApply_sub_sq_le hd hK v
    rwa [hratio] at h
  have hsharp : ‖topKApply (Fin 4) 2 u - u‖ ^ 2 = (1 - (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
    dsimp only [u]
    rw [topKApply_sharpness_allOnes (d := 4) (K := 2) (by decide) (by decide)]
    norm_num
  exact ⟨u, hu_ne, card_topKSupport_of_le hK u, hratio, measurable_topKApply (Fin 4) 2,
    hbound, hsharp, by linarith [hsharp, hu_norm_sq]⟩

end Witnesses

end Optimization
