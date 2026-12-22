module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import PaperLib.Probability.Concentration.FurediKomlosBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Exponential Spectral Concentration for Inhomogeneous Random Graphs

This module combines the Füredi–Komlós expected operator-norm bound
(`ProbabilityTheory.integral_l2_opNorm_symmOfUpperTri_le`) with Talagrand's convex-distance
concentration inequality (`ProbabilityTheory.talagrand_symmMatrix_opNorm_mean_two_sided` and
`ProbabilityTheory.talagrand_convex_lipschitz_upper_tail_le`) to prove non-asymptotic exponential
operator-norm concentration for centered adjacency matrices of inhomogeneous independent-edge
random graphs `SimpleGraph.inhomogeneousRandomMeasure (Fin N) p`.

## Main declarations

* `SimpleGraph.realAdjMatrix`, `SimpleGraph.expectedAdjMatrix`: real-valued adjacency matrix and
  expected adjacency matrix of an inhomogeneous random graph, with `@[simp]` evaluation and
  symmetry APIs.
* `SimpleGraph.inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_le`: two-sided exponential
  concentration around the mean `P(|‖A - E[A]‖ - E[‖A - E[A]‖]| ≥ t) ≤ 4 exp(-t² / 128)`.
* `SimpleGraph.inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le`: explicit
  upper-tail bound `P(‖A - E[A]‖ ≥ 16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t) ≤ 2 exp(-t² / 128)`.
* `SimpleGraph.inhomogeneousRandomMeasure_l2_opNorm_adjMatrix_sub_expected_le`: variant stated
  directly in terms of `SimpleGraph.adjMatrix ℝ`.
* `SimpleGraph.inhomogeneousRandomMeasure_fin64_witness`,
  `SimpleGraph.inhomogeneousRandomMeasure_zero_sharpness_witness`,
  `SimpleGraph.inhomogeneousRandomMeasure_one_sharpness_witness`: non-vacuity and deterministic
  boundary sharpness witnesses.

## References

* Pierfrancesco Dionigi, Dániel Keliger, *The effects of initial conditions on the accuracy of
  mean-field approximations of Markov processes on large random graphs*, arXiv:2506.12872 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SimpleGraph

section InhomogeneousSpectralConcentration

/-- Real adjacency matrix of a simple graph `G` on `V`, taking value `1` on edges of `G` and `0`
elsewhere. -/
noncomputable def realAdjMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  @SimpleGraph.adjMatrix ℝ V G (Classical.decRel G.Adj) _ _

/-- Definitional unfolding of `SimpleGraph.realAdjMatrix`. -/
theorem realAdjMatrix_def {V : Type*} (G : SimpleGraph V) :
    realAdjMatrix G = @SimpleGraph.adjMatrix ℝ V G (Classical.decRel G.Adj) _ _ := by rfl

/-- Entry evaluation of `SimpleGraph.realAdjMatrix`. -/
@[simp, grind =]
theorem realAdjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    realAdjMatrix G i j = if G.Adj i j then 1 else 0 := by
  classical
  simp only [realAdjMatrix_def, SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

/-- `SimpleGraph.realAdjMatrix G` is symmetric. -/
theorem isSymm_realAdjMatrix {V : Type*} (G : SimpleGraph V) : (realAdjMatrix G).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, realAdjMatrix_apply, adj_comm]

/-- Compatibility of `SimpleGraph.realAdjMatrix G` with `G.adjMatrix ℝ` for any decidable
adjacency relation. -/
theorem realAdjMatrix_eq_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    realAdjMatrix G = G.adjMatrix ℝ := by
  ext i j; simp

/-- Expected adjacency matrix of an inhomogeneous random graph on `V` with edge-probability
assignment `p : Sym2 V → unitInterval`: `0` on the diagonal and `(p s(i, j) : ℝ)` off the
diagonal. -/
def expectedAdjMatrix {V : Type*} [DecidableEq V] (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  fun i j ↦ if i = j then 0 else (p s(i, j) : ℝ)

/-- Definitional unfolding of `SimpleGraph.expectedAdjMatrix`. -/
theorem expectedAdjMatrix_def {V : Type*} [DecidableEq V] (p : Sym2 V → unitInterval) :
    expectedAdjMatrix p = fun i j ↦ if i = j then 0 else (p s(i, j) : ℝ) := by rfl

/-- Diagonal entries of `SimpleGraph.expectedAdjMatrix` are `0`. -/
@[simp]
theorem expectedAdjMatrix_apply_self {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) (i : V) :
    expectedAdjMatrix p i i = 0 := by
  simp [expectedAdjMatrix_def]

/-- Off-diagonal entries of `SimpleGraph.expectedAdjMatrix` equal `(p s(i, j) : ℝ)`. -/
@[simp]
theorem expectedAdjMatrix_apply_of_ne {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) :
    expectedAdjMatrix p i j = (p s(i, j) : ℝ) := by
  simp [expectedAdjMatrix_def, hij]

/-- `SimpleGraph.expectedAdjMatrix p` is symmetric. -/
theorem isSymm_expectedAdjMatrix {V : Type*} [DecidableEq V] (p : Sym2 V → unitInterval) :
    (expectedAdjMatrix p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  simp [expectedAdjMatrix_def, eq_comm, Sym2.eq_swap]

private abbrev UpperIdx (N : ℕ) := {q : Fin N × Fin N // q.1 ≤ q.2}

private noncomputable def upperCoordMeasure {N : ℕ} (p : Sym2 (Fin N) → unitInterval)
    (q : UpperIdx N) : Measure ℝ :=
  if q.val.1 = q.val.2 then Measure.dirac (0 : ℝ)
  else ENNReal.ofReal (1 - (p s(q.val.1, q.val.2) : ℝ)) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (p s(q.val.1, q.val.2) : ℝ) • Measure.dirac (1 : ℝ)

private instance instIsProbabilityMeasureUpperCoord {N : ℕ} (p : Sym2 (Fin N) → unitInterval)
    (q : UpperIdx N) : IsProbabilityMeasure (upperCoordMeasure p q) := by
  dsimp only [upperCoordMeasure]
  split_ifs with hdiag
  · exact Measure.dirac.isProbabilityMeasure
  · refine ⟨?_⟩
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (p _).property.2) (p _).property.1, sub_add_cancel,
      ENNReal.ofReal_one]

private def upperToGraph {N : ℕ} (x : UpperIdx N → ℝ) : SimpleGraph (Fin N) where
  Adj i j :=
    if h : i < j then x ⟨(i, j), h.le⟩ = 1
    else if h' : j < i then x ⟨(j, i), h'.le⟩ = 1
    else False
  symm := ⟨fun i j h ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceDIte] at h
      have hnot : ¬ j < i := not_lt.mpr hij.le
      simp [hnot, hij, h]
    · simp at h
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      simp only [hnot, hji, ↓reduceDIte] at h
      simp [hji, h]⟩
  loopless := ⟨fun i h ↦ by simp at h⟩

private lemma measurable_upperToGraph {N : ℕ} :
    Measurable (upperToGraph (N := N)) := by
  refine measurable_iff_adj.mpr fun i j ↦ ?_
  dsimp only [upperToGraph]
  split_ifs with h1 h2
  · exact (measurableSet_eq_fun
      (measurable_pi_apply (⟨(i, j), h1.le⟩ : UpperIdx N)) measurable_const).mem
  · exact (measurableSet_eq_fun
      (measurable_pi_apply (⟨(j, i), h2.le⟩ : UpperIdx N)) measurable_const).mem
  · exact measurable_const

private lemma map_pi_upperCoordMeasure_eq {N : ℕ} (p : Sym2 (Fin N) → unitInterval) :
    (Measure.pi (upperCoordMeasure p)).map upperToGraph = inhomogeneousRandomMeasure (Fin N) p := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [Measure.map_apply measurable_upperToGraph (measurableSet_singleton G),
    inhomogeneousRandomMeasure_singleton]
  let S_G (q : UpperIdx N) : Set ℝ :=
    if h : q.val.1 < q.val.2 then (if G.Adj q.val.1 q.val.2 then {1} else {1}ᶜ) else Set.univ
  have hpre : upperToGraph ⁻¹' {G} = Set.univ.pi S_G := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SimpleGraph.ext_iff, funext_iff,
      eq_iff_iff, Set.mem_pi, Set.mem_univ, forall_true_left, S_G]
    constructor
    · intro hG q
      split_ifs with hlt hadj
      · have h := (hG q.val.1 q.val.2).mpr hadj
        dsimp only [upperToGraph] at h; simp only [hlt, ↓reduceDIte] at h; exact h
      · intro h1
        apply hadj
        have := (hG q.val.1 q.val.2).mp
        dsimp only [upperToGraph] at this; simp only [hlt, ↓reduceDIte] at this
        exact this h1
      · trivial
    · intro hpi i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hq := hpi ⟨(i, j), hij.le⟩
        dsimp only at hq
        simp only [hij, ↓reduceDIte] at hq
        dsimp only [upperToGraph]; simp only [hij, ↓reduceDIte]
        by_cases hadj : G.Adj i j
        · simp only [hadj, ↓reduceIte, Set.mem_singleton_iff] at hq
          exact iff_of_true hq hadj
        · simp only [hadj, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hq
          exact iff_of_false hq hadj
      · simp [upperToGraph]
      · have hq := hpi ⟨(j, i), hji.le⟩
        dsimp only at hq
        simp only [hji, ↓reduceDIte] at hq
        have hnot : ¬ i < j := not_lt.mpr hji.le
        dsimp only [upperToGraph]; simp only [hnot, hji, ↓reduceDIte]
        rw [adj_comm]
        by_cases hadj : G.Adj j i
        · simp only [hadj, ↓reduceIte, Set.mem_singleton_iff] at hq
          exact iff_of_true hq hadj
        · simp only [hadj, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hq
          exact iff_of_false hq hadj
  rw [hpre, Measure.pi_pi]
  let offDiag : Finset (UpperIdx N) := Finset.univ.filter (fun q : UpperIdx N ↦ q.val.1 < q.val.2)
  have hprod_off : ∏ q : UpperIdx N, upperCoordMeasure p q (S_G q) =
      ∏ q ∈ offDiag, upperCoordMeasure p q (S_G q) := by
    have hoff_sub : offDiag ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.prod_subset hoff_sub]
    intro q _ hq
    have hnot : ¬ q.val.1 < q.val.2 := by simpa [offDiag] using hq
    simp [S_G, hnot]
  rw [hprod_off]
  let toSym2 (q : UpperIdx N) : Sym2 (Fin N) := s(q.val.1, q.val.2)
  have himg_off : offDiag.image toSym2 = nonDiagSym2Finset (Fin N) := by
    ext a
    induction a using Sym2.ind with | _ i j =>
    simp only [offDiag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_nonDiagSym2Finset_iff, toSym2, Sym2.eq_iff]
    constructor
    · rintro ⟨q, hlt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hlt.ne, hlt.ne']
    · intro hne
      have hij_ne : i ≠ j := by simpa using hne
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · exact ⟨⟨(i, j), hij.le⟩, hij, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨(j, i), hji.le⟩, hji, Or.inr ⟨rfl, rfl⟩⟩
  have hinj_off : Set.InjOn toSym2 (offDiag : Set (UpperIdx N)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 : q₁.val.1.val < q₁.val.2.val := (Finset.mem_filter.mp hq₁).2
    have h2 : q₂.val.1.val < q₂.val.2.val := (Finset.mem_filter.mp hq₂).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Prod.ext ha hb)
    · have ha' := congrArg Fin.val ha
      have hb' := congrArg Fin.val hb
      omega
  rw [inhomogeneousWeight_def, ← himg_off, Finset.prod_image hinj_off,
    ENNReal.ofReal_prod_of_nonneg (fun q _ ↦ by
      split_ifs
      · exact (p _).property.1
      · exact sub_nonneg.mpr (p _).property.2)]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hlt : q.val.1 < q.val.2 := (Finset.mem_filter.mp hq).2
  have hne : q.val.1 ≠ q.val.2 := hlt.ne
  dsimp only [upperCoordMeasure, S_G]
  simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
  by_cases hadj : G.Adj q.val.1 q.val.2
  · simp [hadj, toSym2]
  · simp only [hadj, ↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Set.mem_compl_iff, Set.mem_singleton_iff, zero_ne_one, not_false_eq_true,
      Measure.dirac_apply_of_mem, mul_one]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 1).compl]
    simp [hadj, toSym2]

private lemma ae_zero_one_upperCoord {N : ℕ} (p : Sym2 (Fin N) → unitInterval) (q : UpperIdx N) :
    ∀ᵐ y ∂(upperCoordMeasure p q), (y = 0 ∨ y = 1) ∧ (q.val.1 = q.val.2 → y = 0) := by
  by_cases hdiag : q.val.1 = q.val.2
  · dsimp only [upperCoordMeasure]
    simp only [hdiag, ↓reduceIte]
    rw [ae_dirac_iff (by measurability)]
    exact ⟨Or.inl rfl, fun _ ↦ rfl⟩
  · rw [ae_iff]
    have hcompl : {y : ℝ | ¬ ((y = 0 ∨ y = 1) ∧ (q.val.1 = q.val.2 → y = 0))} =
        ({0, 1} : Set ℝ)ᶜ := by ext y; simp [hdiag]
    rw [hcompl, measure_compl (by measurability) (measure_ne_top _ _), measure_univ]
    dsimp only [upperCoordMeasure]
    simp only [hdiag, ↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, Measure.dirac_apply_of_mem,
      zero_ne_one, or_true, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (p _).property.2) (p _).property.1, sub_add_cancel,
      ENNReal.ofReal_one, tsub_self]

private lemma ae_zero_one_pi_upperCoord {N : ℕ} (p : Sym2 (Fin N) → unitInterval) :
    ∀ᵐ x ∂(Measure.pi (upperCoordMeasure p)),
      ∀ q : UpperIdx N, (x q = 0 ∨ x q = 1) ∧ (q.val.1 = q.val.2 → x q = 0) :=
  ae_all_iff.mpr fun q ↦
    (measurePreserving_eval (upperCoordMeasure p) q).quasiMeasurePreserving.ae
      (ae_zero_one_upperCoord p q)

private lemma ae_mem_Icc_shifted_upperCoord {N : ℕ} (p : Sym2 (Fin N) → unitInterval)
    (q : UpperIdx N) :
    let c : ℝ := if q.val.1 = q.val.2 then 0 else (p s(q.val.1, q.val.2) : ℝ)
    ∀ᵐ y ∂((upperCoordMeasure p q).map (fun y ↦ y - c)), y ∈ Set.Icc (-c) (1 - c) := by
  intro c
  refine (ae_map_iff (measurable_sub_const c).aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [ae_zero_one_upperCoord p q] with y hy
  rcases hy.1 with rfl | rfl <;> simp

private lemma upperToGraph_sub_expected_ae {N : ℕ} (p : Sym2 (Fin N) → unitInterval) :
    ∀ᵐ x ∂(Measure.pi (upperCoordMeasure p)),
      realAdjMatrix (upperToGraph x) - expectedAdjMatrix p =
        Matrix.symmOfUpperTri (fun q : UpperIdx N ↦
          x q - if q.val.1 = q.val.2 then 0 else (p s(q.val.1, q.val.2) : ℝ)) := by
  filter_upwards [ae_zero_one_pi_upperCoord p] with x hx
  classical
  ext i j
  rw [Matrix.sub_apply, realAdjMatrix_apply, expectedAdjMatrix_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i ≤ j := hij.le
    rw [Matrix.symmOfUpperTri_apply_of_le _ hle]
    rcases (hx ⟨(i, j), hle⟩).1 with h0 | h1
    · simp [hij.ne, hij, upperToGraph, h0]
    · simp [hij.ne, hij, upperToGraph, h1]
  · rw [Matrix.symmOfUpperTri_apply_of_le _ le_rfl]
    have hdiag0 : x ⟨(i, i), le_rfl⟩ = 0 := (hx ⟨(i, i), le_rfl⟩).2 rfl
    simp [upperToGraph, hdiag0]
  · have hnot_lt : ¬ i < j := not_lt.mpr hji.le
    have hne_ij : i ≠ j := hji.ne'
    have hne_ji : j ≠ i := hji.ne
    rw [Matrix.symmOfUpperTri_apply_of_gt _ hji]
    rcases (hx ⟨(j, i), hji.le⟩).1 with h0 | h1
    · simp [hne_ij, hne_ji, hnot_lt, hji, upperToGraph, Sym2.eq_swap, h0]
    · simp [hne_ij, hne_ji, hnot_lt, hji, upperToGraph, Sym2.eq_swap, h1]

private lemma measurable_opNorm_symmOfUpperTri_sub {N : ℕ} (c : UpperIdx N → ℝ) :
    Measurable (fun x : UpperIdx N → ℝ ↦ ‖Matrix.symmOfUpperTri (fun q ↦ x q - c q)‖) := by
  have htoMat : Continuous (Matrix.of : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) :=
    continuous_id
  refine (continuous_norm.comp htoMat).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hij : i ≤ j
  · simp_rw [Matrix.symmOfUpperTri_apply_of_le _ hij]
    exact (measurable_pi_apply _).sub measurable_const
  · simp_rw [Matrix.symmOfUpperTri_apply_of_gt _ (not_le.mp hij)]
    exact (measurable_pi_apply _).sub measurable_const

private lemma isProbabilityMeasure_shifted_upperCoord {N : ℕ}
    (p : Sym2 (Fin N) → unitInterval) (c : UpperIdx N → ℝ) (q : UpperIdx N) :
    IsProbabilityMeasure ((upperCoordMeasure p q).map (fun y ↦ y - c q)) :=
  ⟨by
    rw [Measure.map_apply (measurable_sub_const (c q)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma pi_shifted_upperCoord_eq_map {N : ℕ} (p : Sym2 (Fin N) → unitInterval)
    (c : UpperIdx N → ℝ) :
    Measure.pi (fun q : UpperIdx N ↦ (upperCoordMeasure p q).map (fun y ↦ y - c q)) =
      (Measure.pi (upperCoordMeasure p)).map (fun x q ↦ x q - c q) := by
  have hshift_meas : Measurable (fun x : UpperIdx N → ℝ ↦ fun q ↦ x q - c q) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q).sub measurable_const
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hshift_meas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : UpperIdx N → ℝ ↦ fun q ↦ x q - c q) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun q ↦ (fun y : ℝ ↦ y - c q) ⁻¹' s q) := by ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Measure.map_apply (measurable_sub_const (c q)) (hs q)]

private lemma shifted_upperCoord_int_and_prob_eq {N : ℕ} (p : Sym2 (Fin N) → unitInterval)
    (t : ℝ) :
    let c (q : UpperIdx N) : ℝ := if q.val.1 = q.val.2 then 0 else (p s(q.val.1, q.val.2) : ℝ)
    let ν (q : UpperIdx N) : Measure ℝ := (upperCoordMeasure p q).map (fun y ↦ y - c q)
    let h_norm (z : UpperIdx N → ℝ) : ℝ := ‖Matrix.symmOfUpperTri z‖
    (∫ H, ‖realAdjMatrix H - expectedAdjMatrix p‖ ∂(inhomogeneousRandomMeasure (Fin N) p) =
      ∫ z, h_norm z ∂(Measure.pi ν)) ∧
    ((inhomogeneousRandomMeasure (Fin N) p).real
        {G | t ≤ |‖realAdjMatrix G - expectedAdjMatrix p‖ -
          ∫ H, ‖realAdjMatrix H - expectedAdjMatrix p‖ ∂(inhomogeneousRandomMeasure (Fin N) p)|} =
      (Measure.pi ν).real {z | t ≤ |h_norm z - ∫ w, h_norm w ∂(Measure.pi ν)|}) := by
  intro c ν h_norm
  let P := Measure.pi (upperCoordMeasure p)
  have : ∀ q, IsProbabilityMeasure (ν q) := isProbabilityMeasure_shifted_upperCoord p c
  let f (x : UpperIdx N → ℝ) : ℝ := ‖Matrix.symmOfUpperTri (fun q ↦ x q - c q)‖
  let g (G : SimpleGraph (Fin N)) : ℝ := ‖realAdjMatrix G - expectedAdjMatrix p‖
  have hg_meas : Measurable g := Measurable.of_discrete
  have hh_meas : Measurable h_norm := by
    simpa [h_norm] using measurable_opNorm_symmOfUpperTri_sub (0 : UpperIdx N → ℝ)
  have hshift_meas : Measurable (fun x : UpperIdx N → ℝ ↦ fun q ↦ x q - c q) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q).sub measurable_const
  have hmap := map_pi_upperCoordMeasure_eq p
  have hmap_ν : Measure.pi ν = P.map (fun x q ↦ x q - c q) := pi_shifted_upperCoord_eq_map p c
  have hshift_int : ∫ y, f y ∂P = ∫ z, h_norm z ∂(Measure.pi ν) := by
    rw [hmap_ν]
    exact (integral_map hshift_meas.aemeasurable hh_meas.aestronglyMeasurable).symm
  have hint_eq : ∫ H, g H ∂(inhomogeneousRandomMeasure (Fin N) p) =
      ∫ z, h_norm z ∂(Measure.pi ν) := by
    rw [← hshift_int, ← hmap,
      integral_map measurable_upperToGraph.aemeasurable hg_meas.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [upperToGraph_sub_expected_ae p] with x hx
    simp only [g, f, c, hx]
  refine ⟨hint_eq, ?_⟩
  set μh : ℝ := ∫ z, h_norm z ∂(Measure.pi ν)
  have hs_g : MeasurableSet {G | t ≤ |g G - μh|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hg_meas.sub measurable_const))
  have hs_h : MeasurableSet {z | t ≤ |h_norm z - μh|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hh_meas.sub measurable_const))
  have hprob1 : (inhomogeneousRandomMeasure (Fin N) p).real {G | t ≤ |g G - μh|} =
      P.real {x | t ≤ |f x - μh|} := by
    rw [← hmap, measureReal_def, Measure.map_apply measurable_upperToGraph hs_g, ← measureReal_def]
    refine measureReal_congr ?_
    filter_upwards [upperToGraph_sub_expected_ae p] with x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, g, f, c, hx]
  have hprob2 : P.real {x | t ≤ |f x - μh|} = (Measure.pi ν).real {z | t ≤ |h_norm z - μh|} := by
    rw [measureReal_def, measureReal_def, hmap_ν, Measure.map_apply hshift_meas hs_h]
    rfl
  simpa only [g, hint_eq, μh] using hprob1.trans hprob2

/-- **Two-sided operator-norm concentration around the expectation for inhomogeneous random
graphs**: for any `N : ℕ`, edge-probability assignment `p : Sym2 (Fin N) → unitInterval`, and
`t ≥ 0`,
`P(|‖A - E[A]‖ - E[‖A - E[A]‖]| ≥ t) ≤ 4 exp(-t² / 128)`. -/
theorem inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_le {N : ℕ}
    (p : Sym2 (Fin N) → unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (inhomogeneousRandomMeasure (Fin N) p).real
        {G | t ≤ |‖realAdjMatrix G - expectedAdjMatrix p‖ -
          ∫ H, ‖realAdjMatrix H - expectedAdjMatrix p‖ ∂(inhomogeneousRandomMeasure (Fin N) p)|} ≤
      4 * Real.exp (-(t ^ 2) / 128) := by
  let c (q : UpperIdx N) : ℝ := if q.val.1 = q.val.2 then 0 else (p s(q.val.1, q.val.2) : ℝ)
  let ν (q : UpperIdx N) : Measure ℝ := (upperCoordMeasure p q).map (fun y ↦ y - c q)
  have : ∀ q, IsProbabilityMeasure (ν q) := isProbabilityMeasure_shifted_upperCoord p c
  have hν_supp : ∀ q, ∀ᵐ y ∂ν q, y ∈ Set.Icc (-c q) (1 - c q) :=
    fun q ↦ ae_mem_Icc_shifted_upperCoord p q
  rw [(shifted_upperCoord_int_and_prob_eq p t).2]
  simpa using talagrand_symmMatrix_opNorm_mean_two_sided ν hν_supp (D := 1) zero_lt_one
    (fun q ↦ by ring_nf; exact le_rfl) ht

/-- **One-sided upper-tail operator-norm concentration for inhomogeneous random graphs**: for any
`N : ℕ`, edge-probability assignment `p : Sym2 (Fin N) → unitInterval`, variance proxy `σ ≥ 0`
satisfying `p(i, j)(1 - p(i, j)) ≤ σ²` for all `i ≠ j`, and `t ≥ 0`,
`P(‖A - E[A]‖ ≥ 16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t) ≤ 2 exp(-t² / 128)`. -/
theorem inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le {N : ℕ}
    (p : Sym2 (Fin N) → unitInterval) {σ t : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i j : Fin N, i ≠ j → (p s(i, j) : ℝ) * (1 - (p s(i, j) : ℝ)) ≤ σ ^ 2)
    (ht : 0 ≤ t) :
    (inhomogeneousRandomMeasure (Fin N) p).real
        {G | 16 * σ * Real.sqrt (N : ℝ) +
          96 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 + t ≤
          ‖realAdjMatrix G - expectedAdjMatrix p‖} ≤
      2 * Real.exp (-(t ^ 2) / 128) := by
  let P := Measure.pi (upperCoordMeasure p)
  let c (q : UpperIdx N) : ℝ := if q.val.1 = q.val.2 then 0 else (p s(q.val.1, q.val.2) : ℝ)
  let ν (q : UpperIdx N) : Measure ℝ := (upperCoordMeasure p q).map (fun y ↦ y - c q)
  let h_norm (z : UpperIdx N → ℝ) : ℝ := ‖Matrix.symmOfUpperTri z‖
  set M₀ : ℝ := 16 * σ * Real.sqrt (N : ℝ) + 96 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2
  have : ∀ q, IsProbabilityMeasure (ν q) := isProbabilityMeasure_shifted_upperCoord p c
  have hν_supp : ∀ q, ∀ᵐ y ∂ν q, y ∈ Set.Icc (-c q) (1 - c q) :=
    fun q ↦ ae_mem_Icc_shifted_upperCoord p q
  have hmap_ν : Measure.pi ν = P.map (fun x q ↦ x q - c q) := pi_shifted_upperCoord_eq_map p c
  have hh_meas : Measurable h_norm := by
    simpa [h_norm] using measurable_opNorm_symmOfUpperTri_sub (0 : UpperIdx N → ℝ)
  have hh_conv : ConvexOn ℝ (Set.univ.pi fun q ↦ Set.Icc (-c q) (1 - c q)) h_norm :=
    convexOn_l2_opNorm_symmOfUpperTri.subset (Set.subset_univ _)
      (convex_pi fun _ _ ↦ convex_Icc _ _)
  have hh_lip : ∀ x ∈ Set.univ.pi (fun q ↦ Set.Icc (-c q) (1 - c q)),
      ∀ y ∈ Set.univ.pi (fun q ↦ Set.Icc (-c q) (1 - c q)),
        |h_norm x - h_norm y| ≤ Real.sqrt 2 * Real.sqrt (∑ q, (x q - y q) ^ 2) :=
    fun x _ y _ ↦ abs_l2_opNorm_symmOfUpperTri_sub_le x y
  let X (q : UpperIdx N) (x : UpperIdx N → ℝ) : ℝ := max (-1) (min 1 (x q - c q))
  have hX_meas : ∀ q, Measurable (X q) := fun q ↦
    measurable_const.max (measurable_const.min ((measurable_pi_apply q).sub measurable_const))
  have hX_indep : iIndepFun X P :=
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp
      (fun q y ↦ max (-1) (min 1 (y - c q)))
      (fun q ↦ measurable_const.max (measurable_const.min (measurable_sub_const (c q))))
  have hX_ae : ∀ q, ∀ᵐ x ∂P, X q x = x q - c q := fun q ↦ by
    filter_upwards [ae_zero_one_pi_upperCoord p] with x hx
    have hc_mem : c q ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [c]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact (p _).property
    rcases (hx q).1 with h0 | h1
    · simp only [X, h0, zero_sub]
      rw [min_eq_right (by linarith [hc_mem.1]), max_eq_right (by linarith [hc_mem.2])]
    · simp only [X, h1]
      rw [min_eq_right (by linarith [hc_mem.1]), max_eq_right (by linarith [hc_mem.2])]
  have hX_mean : ∀ q, ∫ x, X q x ∂P = 0 := fun q ↦ by
    have hproj : Measurable (fun x : UpperIdx N → ℝ ↦ x q) := measurable_pi_apply q
    rw [integral_congr_ae (hX_ae q)]
    have heval : ∫ x, (x q - c q) ∂P = ∫ y, (y - c q) ∂(upperCoordMeasure p q) := by
      rw [← (measurePreserving_eval (upperCoordMeasure p) q).map_eq]
      exact (integral_map hproj.aemeasurable
        (measurable_sub_const (c q)).aestronglyMeasurable).symm
    rw [heval]
    dsimp only [upperCoordMeasure, c]
    split_ifs with hdiag
    · simp
    · rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
      simp only [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (p _).property.2),
        ENNReal.toReal_ofReal (p _).property.1, smul_eq_mul]
      ring
  have hX_bd : ∀ q x, |X q x| ≤ 1 := fun q x ↦ by
    dsimp only [X]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hX_var : ∀ q, ∫ x, X q x ^ 2 ∂P ≤ σ ^ 2 := fun q ↦ by
    have hproj : Measurable (fun x : UpperIdx N → ℝ ↦ x q) := measurable_pi_apply q
    have hae2 : ∀ᵐ x ∂P, X q x ^ 2 = (x q - c q) ^ 2 := by
      filter_upwards [hX_ae q] with x hx; rw [hx]
    rw [integral_congr_ae hae2]
    have heval2 : ∫ x, (x q - c q) ^ 2 ∂P = ∫ y, (y - c q) ^ 2 ∂(upperCoordMeasure p q) := by
      rw [← (measurePreserving_eval (upperCoordMeasure p) q).map_eq]
      exact (integral_map hproj.aemeasurable
        ((measurable_sub_const (c q)).pow_const 2).aestronglyMeasurable).symm
    rw [heval2]
    dsimp only [upperCoordMeasure, c]
    split_ifs with hdiag
    · simp [sq_nonneg σ]
    · rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
      simp only [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (p _).property.2),
        ENNReal.toReal_ofReal (p _).property.1, smul_eq_mul]
      have hcalc : (1 - (p s(q.val.1, q.val.2) : ℝ)) * (0 - (p s(q.val.1, q.val.2) : ℝ)) ^ 2 +
          (p s(q.val.1, q.val.2) : ℝ) * (1 - (p s(q.val.1, q.val.2) : ℝ)) ^ 2 =
          (p s(q.val.1, q.val.2) : ℝ) * (1 - (p s(q.val.1, q.val.2) : ℝ)) := by ring
      rw [hcalc]
      exact hvar q.val.1 q.val.2 hdiag
  have hshift_meas : Measurable (fun x : UpperIdx N → ℝ ↦ fun q ↦ x q - c q) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q).sub measurable_const
  have hmean_le_M₀ : ∫ z, h_norm z ∂(Measure.pi ν) ≤ M₀ := by
    have hshift_int : ∫ y, ‖Matrix.symmOfUpperTri (fun q ↦ y q - c q)‖ ∂P =
        ∫ z, h_norm z ∂(Measure.pi ν) := by
      rw [hmap_ν]
      exact (integral_map hshift_meas.aemeasurable hh_meas.aestronglyMeasurable).symm
    rw [← hshift_int]
    have hae_f : ∀ᵐ x ∂P,
        ‖Matrix.symmOfUpperTri (fun q ↦ x q - c q)‖ =
          ‖Matrix.symmOfUpperTri (fun q ↦ X q x)‖ := by
      filter_upwards [ae_all_iff.mpr hX_ae] with x hx
      simp [hx]
    rw [integral_congr_ae hae_f]
    simpa [M₀] using integral_l2_opNorm_symmOfUpperTri_le hX_meas hX_indep hX_mean
      zero_le_one hσ hX_bd hX_var
  have hprob_eq : (inhomogeneousRandomMeasure (Fin N) p).real
      {G | M₀ + t ≤ ‖realAdjMatrix G - expectedAdjMatrix p‖} =
      (Measure.pi ν).real {z | M₀ + t ≤ h_norm z} := by
    have hs_G : MeasurableSet {G : SimpleGraph (Fin N) |
        M₀ + t ≤ ‖realAdjMatrix G - expectedAdjMatrix p‖} :=
      measurableSet_le measurable_const Measurable.of_discrete
    have hs_z : MeasurableSet {z : UpperIdx N → ℝ | M₀ + t ≤ h_norm z} :=
      measurableSet_le measurable_const hh_meas
    rw [← map_pi_upperCoordMeasure_eq p, measureReal_def, measureReal_def, hmap_ν,
      Measure.map_apply measurable_upperToGraph hs_G,
      Measure.map_apply hshift_meas hs_z, ← measureReal_def, ← measureReal_def]
    refine measureReal_congr ?_
    filter_upwards [upperToGraph_sub_expected_ae p] with x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h_norm, c, hx]
  set μh : ℝ := ∫ w, h_norm w ∂(Measure.pi ν)
  have hsub_M₀ : (Measure.pi ν).real {z | M₀ + t ≤ h_norm z} ≤
      (Measure.pi ν).real {z | μh + t ≤ h_norm z} :=
    measureReal_mono fun z hz ↦ by
      change μh + t ≤ h_norm z
      linarith [show M₀ + t ≤ h_norm z from hz]
  rw [hprob_eq]
  refine hsub_M₀.trans ?_
  obtain ⟨M, hM⟩ := exists_isMedian (Measure.pi ν) hh_meas
  have hM_unfold := (isMedian_def (Measure.pi ν) h_norm M).mp hM
  set Δ : ℝ := 2 * Real.sqrt 2 * 1 * Real.sqrt Real.pi
  have hgap := talagrand_convex_lipschitz_abs_integral_sub_median_le ν hν_supp (D := 1)
    zero_lt_one (fun q ↦ by ring_nf; exact le_rfl) hh_meas hh_conv hh_lip
    (Real.sqrt_pos.mpr zero_lt_two) hM
  have hΔ_le6 : Δ ≤ 6 := by
    have hΔsq : Δ ^ 2 ≤ 6 ^ 2 := by
      simp only [Δ]
      rw [show 2 * Real.sqrt 2 * 1 * Real.sqrt Real.pi =
        2 * Real.sqrt 2 * Real.sqrt Real.pi by ring, mul_pow, mul_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
      nlinarith [Real.pi_lt_four]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hΔsq
  by_cases hbig : 8 ≤ t
  · have hsub : {z | μh + t ≤ h_norm z} ⊆ {z | M + t / 4 ≤ h_norm z} := fun z hz ↦ by
      have htri := abs_le.mp hgap
      change M + t / 4 ≤ h_norm z
      linarith [show μh + t ≤ h_norm z from hz]
    calc (Measure.pi ν).real {z | μh + t ≤ h_norm z}
        ≤ (Measure.pi ν).real {z | M + t / 4 ≤ h_norm z} := measureReal_mono hsub
      _ ≤ 2 * Real.exp (-((t / 4) ^ 2) / (4 * Real.sqrt 2 ^ 2 * 1 ^ 2)) := by
          linarith [talagrand_convex_lipschitz_upper_tail_le ν hν_supp (D := 1) zero_lt_one
            (fun q ↦ by ring_nf; exact le_rfl) hh_meas hh_conv hh_lip
            (Real.sqrt_pos.mpr zero_lt_two) (m := M) (by linarith : 0 ≤ t / 4),
            mul_le_mul_of_nonneg_right hM_unfold.1
              (measureReal_nonneg (μ := Measure.pi ν) (s := {z | M + t / 4 ≤ h_norm z}))]
      _ = 2 * Real.exp (-(t ^ 2) / 128) := by
          congr 2
          rw [Real.sq_sqrt zero_le_two]
          ring
  · push Not at hbig
    have hsq_lt : t ^ 2 / 128 ≤ 1 / 2 := by
      have htsq : t ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ ht hbig.le 2
      linarith
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(t ^ 2) / 128) := by
      calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
        _ ≤ (Real.exp (1 / 2))⁻¹ := inv_anti₀ (Real.exp_pos (1 / 2)) hexp_half
        _ = Real.exp (-(1 / 2)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-(t ^ 2) / 128) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hprob_le1 : (Measure.pi ν).real {z | μh + t ≤ h_norm z} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (by simp)
    linarith

/-- **`adjMatrix` variant of the inhomogeneous random-graph operator-norm concentration bound**:
for any family of decidability witnesses `hdec : ∀ G : SimpleGraph (Fin N), DecidableRel G.Adj`,
`P(‖G.adjMatrix ℝ - E[A]‖ ≥ 16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t) ≤ 2 exp(-t² / 128)`. -/
theorem inhomogeneousRandomMeasure_l2_opNorm_adjMatrix_sub_expected_le {N : ℕ}
    (p : Sym2 (Fin N) → unitInterval)
    (hdec : ∀ G : SimpleGraph (Fin N), DecidableRel G.Adj) {σ t : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i j : Fin N, i ≠ j → (p s(i, j) : ℝ) * (1 - (p s(i, j) : ℝ)) ≤ σ ^ 2)
    (ht : 0 ≤ t) :
    (inhomogeneousRandomMeasure (Fin N) p).real
        {G | 16 * σ * Real.sqrt (N : ℝ) +
          96 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 + t ≤
          ‖@SimpleGraph.adjMatrix ℝ (Fin N) G (hdec G) _ _ - expectedAdjMatrix p‖} ≤
      2 * Real.exp (-(t ^ 2) / 128) := by
  have heq : ∀ G : SimpleGraph (Fin N),
      @SimpleGraph.adjMatrix ℝ (Fin N) G (hdec G) _ _ = realAdjMatrix G :=
    fun G ↦ (@realAdjMatrix_eq_adjMatrix (Fin N) G (hdec G)).symm
  simpa only [heq] using
    inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le p hσ hvar ht

end InhomogeneousSpectralConcentration

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for Füredi–Komlós random-graph concentration on `Fin 64`**: for an
inhomogeneous bipartite-parity edge probability assignment `p` (`1 / 4` on even-parity pairs and
`0` on odd-parity pairs) with `σ = 1 / 2` and `t = 16`, all hypotheses hold and the tail bound
is strictly less than `1`. -/
theorem inhomogeneousRandomMeasure_fin64_witness :
    let q₄ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let p : Sym2 (Fin 64) → unitInterval :=
      Sym2.lift ⟨fun i j ↦ if (i.val + j.val) % 2 = 0 then q₄ else 0,
        fun i j ↦ by simp [Nat.add_comm]⟩
    (∀ i j : Fin 64, i ≠ j →
      (p s(i, j) : ℝ) * (1 - (p s(i, j) : ℝ)) ≤ (1 / 2 : ℝ) ^ 2) ∧
    (inhomogeneousRandomMeasure (Fin 64) p).real
        {G | 16 * (1 / 2 : ℝ) * Real.sqrt (64 : ℝ) +
          96 * ((Nat.log 2 64 + 1 : ℕ) : ℝ) ^ 2 + 16 ≤
          ‖realAdjMatrix G - expectedAdjMatrix p‖} < 1 := by
  intro q₄ p
  refine ⟨fun i j _ ↦ ?_, ?_⟩
  · dsimp only [p, Sym2.lift_mk]
    split_ifs <;> norm_num [q₄]
  · have hbound := inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le
      p (σ := 1 / 2) (t := 16) (by norm_num)
      (fun i j _ ↦ by dsimp only [p, Sym2.lift_mk]; split_ifs <;> norm_num [q₄])
      (by norm_num)
    have hexp : 2 * Real.exp (-((16 : ℝ) ^ 2) / 128) < 1 := by
      rw [show -((16 : ℝ) ^ 2) / 128 = -2 by norm_num, Real.exp_neg]
      have he2 : (2 : ℝ) < Real.exp 2 := by
        have h1 := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
        linarith
      rw [mul_inv_lt_iff₀ (Real.exp_pos 2)]
      linarith
    exact hbound.trans_lt hexp

/-- **Sharpness witness at boundary `p = 0`**: when every edge probability is `0`, the centered
adjacency matrix `realAdjMatrix G - expectedAdjMatrix 0` is `0` almost surely, so its operator norm
is `0` almost surely. -/
theorem inhomogeneousRandomMeasure_zero_sharpness_witness {N : ℕ} :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure (Fin N) (fun _ ↦ 0)),
      ‖realAdjMatrix G - expectedAdjMatrix (fun _ ↦ 0)‖ = 0 := by
  have hae := ae_edgeSet_subset_inhomogeneousRandomMeasure
    (V := Fin N) (p := fun _ ↦ 0) (allowed := ∅) (fun _ _ _ ↦ rfl)
  filter_upwards [hae] with G hG
  have hmat : realAdjMatrix G - expectedAdjMatrix (fun _ ↦ 0) = 0 := by
    classical
    ext i j
    rw [Matrix.sub_apply, realAdjMatrix_apply, expectedAdjMatrix_def, Matrix.zero_apply]
    split_ifs with hadj
    · exact False.elim (Finset.notMem_empty _ (hG s(i, j) hadj))
    · simp
  rw [hmat, norm_zero]

/-- **Sharpness witness at boundary `p = 1`**: when every edge probability is `1`, the centered
adjacency matrix `realAdjMatrix G - expectedAdjMatrix 1` is `0` almost surely, so its operator norm
is `0` almost surely. -/
theorem inhomogeneousRandomMeasure_one_sharpness_witness {N : ℕ} :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure (Fin N) (fun _ ↦ 1)),
      ‖realAdjMatrix G - expectedAdjMatrix (fun _ ↦ 1)‖ = 0 := by
  rw [ae_iff_inhomogeneousRandomMeasure]
  intro G hpos
  have hmat : realAdjMatrix G - expectedAdjMatrix (fun _ ↦ 1) = 0 := by
    classical
    ext i j
    rw [Matrix.sub_apply, realAdjMatrix_apply, expectedAdjMatrix_def, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hnd : ¬ (s(i, j)).IsDiag := by simp [hij]
      have hw_pos := inhomogeneousWeight_pos_iff.mp hpos
      have hadj : G.Adj i j := by
        by_contra hnot
        have := (hw_pos.2 s(i, j) hnd (by simp [hnot]))
        norm_num at this
      simp [hij, hadj]
  rw [hmat, norm_zero]

end Witnesses

end SimpleGraph
