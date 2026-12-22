/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Sym.Sym2
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Combinatorics.TraceWord.Coding
import TauCeti.Combinatorics.TraceWord.Counting
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Spectral-Norm Bounds via Discovery-Tree Trace Moments

Pure-proof development under standard Lean axioms of even-moment trace bounds and spectral-norm
upper tail bounds for real symmetric random matrices with mutually independent, centered
upper-triangular entries, via closed-walk trace expansion (`Matrix.trace_pow_eq_sum_prod`),
weighted Füredi–Komlós walk counting (`TauCeti.sum_pow_div_pow_card_image_le_of_no_singleton_edge`),
and Markov's inequality.

## Main definitions
- `PaperLib.ProbabilityTheory.survivingWalks`: length-`2 * k` closed walks on `Fin N` visiting `t`
  distinct vertices in which every traversed undirected `Sym2 (Fin N)` edge is used at least twice.

## Main results
- `PaperLib.ProbabilityTheory.mem_survivingWalks_iff`,
  `PaperLib.ProbabilityTheory.card_survivingWalks_le`: membership characterization and
  Füredi–Komlós counting bound `#(survivingWalks N k t) ≤ 16 ^ k * N ^ t * (2 * k) ^ (2 * g)`.
- `PaperLib.ProbabilityTheory.integral_trace_pow_two_mul_re_le_of_moments`,
  `PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_moments`: general non-asymptotic
  trace-moment and Markov spectral-norm tail bounds under Bernstein-type entry moment bounds.
- `PaperLib.ProbabilityTheory.integral_trace_pow_two_mul_re_le`: high-moment trace bound for
  bounded real symmetric asymptotic Wigner matrices.
- `PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_tendsto_log_sq`,
  `PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le`: superpolynomial spectral-norm tail
  bounds `P.real {ω | t < ‖H ω‖} ≤ N ^ (-D)` for arbitrary threshold `t > 4 √c₂`.

## References

- Z. Füredi and J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica 1 (1981),
  233--241, DOI:10.1007/BF02579329.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2009, DOI:10.1017/CBO9780511801334.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics, vol. 132, American
  Mathematical Society, 2012, DOI:10.1090/gsm/132.
* Angel Chavez, Jacob Waldor, *Limiting Distributions of Sums with Random Spectral Weights*,
  arXiv:2209.11389 (2022) (CC BY 4.0). -/

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace PaperLib.ProbabilityTheory

/-! ### Canonical edges, surviving walks, and Füredi–Komlós counting -/

private lemma finRotate_eq_mk_mod {m : ℕ} (s : Fin m) :
    finRotate m s = ⟨(s.val + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := Fin.pos s; omega⟩
  ext
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ s.isLt) with h | h
  · simp [finRotate_of_lt h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
  · have hs : s = Fin.last n := Fin.ext h
    simp [hs, Nat.mod_self]

private def canonEdge {N : ℕ} (u v : Fin N) : {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
  if h : u ≤ v then ⟨(u, v), h⟩ else ⟨(v, u), le_of_not_ge h⟩

private lemma canonEdge_toSym2 {N : ℕ} (u v : Fin N) :
    s((canonEdge u v).val.1, (canonEdge u v).val.2) = s(u, v) := by
  by_cases h : u ≤ v
  · simp [canonEdge, h]
  · simp [canonEdge, h, Sym2.eq_swap]

private lemma toSym2_injective {N : ℕ} :
    Function.Injective fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ s(e.val.1, e.val.2) := by
  intro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have : a = b := le_antisymm hab hcd; subst this; rfl

private lemma sym2_eq_iff_canonEdge {N : ℕ} (a b c d : Fin N) :
    s(a, b) = s(c, d) ↔ canonEdge a b = canonEdge c d := by
  rw [← canonEdge_toSym2 a b, ← canonEdge_toSym2 c d, toSym2_injective.eq_iff]

private def walkUsedEdges {N m : ℕ} (w : Fin m → Fin N) :
    Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
  Finset.univ.image fun s : Fin m ↦ canonEdge (w s) (w (finRotate m s))

private def walkEdgeMult {N m : ℕ} (w : Fin m → Fin N)
    (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ℕ :=
  (Finset.univ.filter fun s : Fin m ↦ canonEdge (w s) (w (finRotate m s)) = e).card

private lemma sum_walkEdgeMult {N m : ℕ} (w : Fin m → Fin N) :
    ∑ e ∈ walkUsedEdges w, walkEdgeMult w e = m := by
  simp_rw [walkEdgeMult, walkUsedEdges]
  rw [← Finset.card_eq_sum_card_image (f := fun s : Fin m ↦ canonEdge (w s) (w (finRotate m s)))
    Finset.univ, Finset.card_univ, Fintype.card_fin]

private lemma card_vertices_sub_one_le_card_edges {N m : ℕ} (w : Fin m → Fin N) :
    (Finset.univ.image w).card - 1 ≤ (walkUsedEdges w).card := by
  have hcard : (Finset.univ.image fun s : Fin m ↦ s(w s, w (finRotate m s))).card =
      (walkUsedEdges w).card := by
    rw [show (Finset.univ.image fun s : Fin m ↦ s(w s, w (finRotate m s))) =
          (walkUsedEdges w).image (fun e ↦ s(e.val.1, e.val.2)) by
        simp only [walkUsedEdges, Finset.image_image, Function.comp_def, canonEdge_toSym2],
      Finset.card_image_of_injective _ toSym2_injective]
  have h := TauCeti.card_image_le_card_cyclic_edges_add_one w
  omega

/-- Closed walks of length `2 * k` on `Fin N` with exactly `t` distinct vertices where every
traversed undirected `Sym2 (Fin N)` edge is used at least twice. -/
public def survivingWalks (N k t : ℕ) : Finset (Fin (2 * k) → Fin N) :=
  Finset.univ.filter fun w ↦ (Finset.univ.image w).card = t ∧ ∀ s : Fin (2 * k),
    2 ≤ (Finset.univ.filter fun r : Fin (2 * k) ↦
      s(w r, w ⟨(r.val + 1) % (2 * k), Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩) =
      s(w s, w ⟨(s.val + 1) % (2 * k), Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩)).card

/-- Membership characterization of `PaperLib.ProbabilityTheory.survivingWalks` via visited vertex
cardinality and undirected `Sym2 (Fin N)` edge traversal multiplicities. -/
public theorem mem_survivingWalks_iff {N k t : ℕ} {w : Fin (2 * k) → Fin N} :
    w ∈ survivingWalks N k t ↔ (Finset.univ.image w).card = t ∧ ∀ s : Fin (2 * k),
      2 ≤ (Finset.univ.filter fun r : Fin (2 * k) ↦
        s(w r, w ⟨(r.val + 1) % (2 * k), Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩) =
        s(w s, w ⟨(s.val + 1) % (2 * k),
          Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩)).card := by
  simp [survivingWalks]

private lemma mem_survivingWalks_iff_no_singleton {N k t : ℕ} {w : Fin (2 * k) → Fin N} :
    w ∈ survivingWalks N k t ↔ (Finset.univ.image w).card = t ∧ ∀ s : Fin (2 * k),
      ∃ r ≠ s, s(w r, w (finRotate (2 * k) r)) = s(w s, w (finRotate (2 * k) s)) := by
  rw [mem_survivingWalks_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
  simp_rw [← finRotate_eq_mk_mod]
  rw [show (2 : ℕ) ≤ _ ↔ 1 < _ from Iff.rfl, Finset.one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases eq_or_ne a s with rfl | has
    · exact ⟨b, hab.symm, (Finset.mem_filter.mp hb).2⟩
    · exact ⟨a, has, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨r, hrs, hr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
      s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hrs⟩

private lemma mem_survivingWalks_iff_canonEdge {N k t : ℕ} {w : Fin (2 * k) → Fin N} :
    w ∈ survivingWalks N k t ↔
      (Finset.univ.image w).card = t ∧ ∀ e ∈ walkUsedEdges w, 2 ≤ walkEdgeMult w e := by
  rw [mem_survivingWalks_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h s ↦ ?_⟩
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    simpa only [walkEdgeMult, ← finRotate_eq_mk_mod, ← sym2_eq_iff_canonEdge] using h s
  · simpa only [walkEdgeMult, ← finRotate_eq_mk_mod, ← sym2_eq_iff_canonEdge] using
      h (canonEdge (w s) (w (finRotate (2 * k) s)))
        (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)

/-- **Tree-geodesic counting bound**: the number of length-`2 * k` closed walks on `Fin N` with
`t` distinct vertices (`1 ≤ t ≤ k + 1`) and every traversed undirected edge used at least twice
is at most `16 ^ k * N ^ t * (2 * k) ^ (2 * (2 * k - 2 * (t - 1)))`. -/
public theorem card_survivingWalks_le {N k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ k + 1) :
    (survivingWalks N k t).card ≤
      16 ^ k * N ^ t * (2 * k) ^ (2 * (2 * k - 2 * (t - 1))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (Fin (2 * k) → Fin 0) := ⟨fun w ↦ (w ⟨0, by omega⟩).elim0⟩
    simp [Finset.eq_empty_of_isEmpty]
  let g := 2 * k - 2 * (t - 1)
  set γ : ℝ := (2 * (k : ℝ))⁻¹
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hγ₀ : 0 ≤ γ := by positivity
  have hγ₁ : γ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k))
  have hfk := TauCeti.sum_pow_div_pow_card_image_le_of_no_singleton_edge
    (α := Fin N) (L := 2 * k) hγ₀ hγ₁
  have hsub : survivingWalks N k t ⊆
      Finset.univ.filter fun w : Fin (2 * k) → Fin N ↦
        ∀ s, ∃ r ≠ s, s(w r, w (finRotate (2 * k) r)) = s(w s, w (finRotate (2 * k) s)) :=
    fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_survivingWalks_iff_no_singleton.mp hw).2⟩
  have hsum_le : ∑ _w ∈ survivingWalks N k t, γ ^ (2 * g) / (N : ℝ) ^ t ≤
      (2 + (2 * k : ℕ) * γ) ^ (2 * k) := by
    calc ∑ _w ∈ survivingWalks N k t, γ ^ (2 * g) / (N : ℝ) ^ t
        = ∑ w ∈ survivingWalks N k t,
            γ ^ (2 * (2 * k + 2 - 2 * (Finset.univ.image w).card)) /
              (Fintype.card (Fin N) : ℝ) ^ (Finset.univ.image w).card := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hcard := (mem_survivingWalks_iff_no_singleton.mp hw).1
          rw [hcard, Fintype.card_fin, show 2 * k + 2 - 2 * t = g by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (2 + (2 * k : ℕ) * γ) ^ (2 * k) := hfk
  have hrhs : (2 + (2 * k : ℕ) * γ) ^ (2 * k) ≤ (16 : ℝ) ^ k := by
    have hmul : ((2 * k : ℕ) : ℝ) * γ = 1 := by
      simp only [γ, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_inv_cancel₀ hk_pos.ne'
    rw [hmul, show (2 : ℝ) + 1 = 3 by norm_num, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hbound : ((survivingWalks N k t).card : ℝ) * (γ ^ (2 * g) / (N : ℝ) ^ t) ≤ (16 : ℝ) ^ k := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le.trans hrhs
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hreal : ((survivingWalks N k t).card : ℝ) ≤
      (16 : ℝ) ^ k * (N : ℝ) ^ t * (2 * (k : ℝ)) ^ (2 * g) := by
    have h1 := mul_le_mul_of_nonneg_right hbound
      (mul_nonneg (pow_nonneg hN_pos.le t) (pow_nonneg hk_pos.le (2 * g)))
    refine le_trans ?_ (h1.trans_eq (by ring))
    have hcancel : γ ^ (2 * g) / (N : ℝ) ^ t * ((N : ℝ) ^ t * (2 * (k : ℝ)) ^ (2 * g)) = 1 := by
      rw [inv_pow]
      field_simp [hN_pos.ne', hk_pos.ne']
    rw [mul_assoc, hcancel, mul_one]
  exact_mod_cast hreal

/-! ### General high-moment trace bounds and spectral-norm tail bounds -/

private lemma walk_prod_eq_edge_prod {N m : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hreal : ∀ i j : Fin N, (A i j).im = 0) (w : Fin m → Fin N) :
    (∏ s : Fin m, A (w s) (w (finRotate m s))) =
      ∏ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (A e.val.1 e.val.2) ^ (walkEdgeMult w e) := by
  have hentry (u v : Fin N) : A u v = A (canonEdge u v).val.1 (canonEdge u v).val.2 := by
    by_cases huv : u ≤ v
    · simp [canonEdge, huv]
    · simp only [canonEdge, huv, ↓reduceDIte]; have hh := hA.apply u v
      rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (hreal v u)] at hh; exact hh.symm
  calc ∏ s : Fin m, A (w s) (w (finRotate m s))
      = ∏ s : Fin m, A (canonEdge (w s) (w (finRotate m s))).val.1
          (canonEdge (w s) (w (finRotate m s))).val.2 :=
        Finset.prod_congr rfl fun _ _ ↦ hentry _ _
    _ = ∏ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, ∏ _s ∈ Finset.univ.filter
          (fun s : Fin m ↦ canonEdge (w s) (w (finRotate m s)) = e), A e.val.1 e.val.2 := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun s ↦ canonEdge (w s) (w (finRotate m s)))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ hs ↦ by
          rw [(Finset.mem_filter.mp hs).2]
    _ = ∏ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (A e.val.1 e.val.2) ^ (walkEdgeMult w e) :=
        Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.prod_const, walkEdgeMult]
private lemma integrable_closedWalk_of_moments {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}
    (hm : 1 ≤ m) {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j, Measurable fun ω ↦ H ω i j)
    (hint : ∀ i j, Integrable (fun ω ↦ ‖H ω i j‖ ^ m) P) (w : Fin m → Fin N) :
    Integrable (fun ω ↦ ∏ s : Fin m, H ω (w s) (w (finRotate m s))) P :=
  (integrable_finsetSum Finset.univ fun s _ ↦ hint (w s) (w (finRotate m s))).mono'
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ ↦
      (hmeas (w s) (w (finRotate m s))).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [norm_prod]
      obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun s ↦ ‖H ω (w s) (w (finRotate m s))‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun s _ ↦ hs₀ s (Finset.mem_univ s)).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]) |>.trans
        (Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) m) (Finset.mem_univ s₀)))
private lemma max_sq_eq {M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) :
    (max M (Real.sqrt v)) ^ 2 = max (M ^ 2) v := by
  rcases le_total M (Real.sqrt v) with h | h
  · rw [max_eq_right h, Real.sq_sqrt hv, max_eq_right]
    exact (pow_le_pow_left₀ hM h 2).trans_eq (Real.sq_sqrt hv)
  · rw [max_eq_left h, max_eq_left]
    exact (Real.sq_sqrt hv).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg v) h 2)
private lemma integral_closedWalk_norm_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {N k t : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {v M : ℝ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hreal : ∀ ω (i j : Fin N), (H ω i j).im = 0)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤
        ij.2} ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hmom : ∀ (i j : Fin N) (r : ℕ), 2 ≤ r → r ≤ 2 * k →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2))
    {w : Fin (2 * k) → Fin N} (hw : w ∈ survivingWalks N k t) :
    ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P‖ ≤
      v ^ (t - 1) * max (M ^ 2) v ^ (k - (t - 1)) := by
  obtain ⟨hcard, hmult⟩ := mem_survivingWalks_iff_canonEdge.mp hw
  simp_rw [fun ω ↦ walk_prod_eq_edge_prod (hherm ω) (hreal ω) w]
  rw [hindep.integral_fun_prod_comp (fun e ↦ (hmeas e.val.1 e.val.2).aemeasurable)
    (fun e ↦ (continuous_pow (walkEdgeMult w e)).aestronglyMeasurable),
    (Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ by
      have h0 : walkEdgeMult w e = 0 := by
        rw [walkEdgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hse; exact he (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hse⟩)
      simp [h0]).symm, norm_prod]
  let M' := max M (Real.sqrt v); have hM'_nn : 0 ≤ M' := le_trans hM (le_max_left _ _)
  have hv_le : v ≤ M' ^ 2 := by rw [max_sq_eq hM hv]; exact le_max_right _ _
  have hfactor (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (he : e ∈ walkUsedEdges w) :
      ‖∫ ω, H ω e.val.1 e.val.2 ^ walkEdgeMult w e ∂P‖ ≤ v * M' ^ (walkEdgeMult w e - 2) := by
    have hr_le : walkEdgeMult w e ≤ 2 * k :=
      (Finset.single_le_sum (f := walkEdgeMult w) (fun _ _ ↦ Nat.zero_le _) he).trans_eq
        (sum_walkEdgeMult w)
    calc ‖∫ ω, H ω e.val.1 e.val.2 ^ walkEdgeMult w e ∂P‖
        ≤ ∫ ω, ‖H ω e.val.1 e.val.2 ^ walkEdgeMult w e‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, ‖H ω e.val.1 e.val.2‖ ^ walkEdgeMult w e ∂P := by simp_rw [norm_pow]
      _ ≤ v * M ^ (walkEdgeMult w e - 2) := hmom e.val.1 e.val.2 _ (hmult e he) hr_le
      _ ≤ v * M' ^ (walkEdgeMult w e - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (le_max_left _ _) _) hv
  let e_cnt := (walkUsedEdges w).card
  have hprod_le : (∏ e ∈ walkUsedEdges w, ‖∫ ω, H ω e.val.1 e.val.2 ^ walkEdgeMult w e ∂P‖) ≤
      v ^ e_cnt * M' ^ (2 * k - 2 * e_cnt) := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]; congr 2
    have hsum_add : (∑ e ∈ walkUsedEdges w, (walkEdgeMult w e - 2)) + 2 * e_cnt = 2 * k := by
      rw [show 2 * e_cnt = ∑ _e ∈ walkUsedEdges w, 2 by
          rw [Finset.sum_const, smul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel (hmult e he)).trans
        (sum_walkEdgeMult w)
    omega
  have he_ge : t - 1 ≤ e_cnt := hcard ▸ card_vertices_sub_one_le_card_edges w
  have he_le : 2 * e_cnt ≤ 2 * k :=
    (show 2 * e_cnt = ∑ _e ∈ walkUsedEdges w, 2 by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
      ((Finset.sum_le_sum fun e he ↦ hmult e he).trans_eq (sum_walkEdgeMult w))
  let d := e_cnt - (t - 1)
  have hstep_d : v ^ e_cnt * M' ^ (2 * k - 2 * e_cnt) ≤
      v ^ (t - 1) * M' ^ (2 * k - 2 * (t - 1)) := by
    rw [show v ^ e_cnt = v ^ (t - 1) * v ^ d by rw [← pow_add, show t - 1 + d = e_cnt by omega],
        show M' ^ (2 * k - 2 * (t - 1)) = M' ^ (2 * k - 2 * e_cnt) * M' ^ (2 * d) by
          rw [← pow_add, show 2 * k - 2 * e_cnt + 2 * d = 2 * k - 2 * (t - 1) by omega], mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hv _)
    rw [mul_comm (M' ^ (2 * k - 2 * e_cnt)), pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv_le d) (pow_nonneg hM'_nn _)
  refine hprod_le.trans (hstep_d.trans_eq ?_)
  rw [show 2 * k - 2 * (t - 1) = 2 * (k - (t - 1)) by omega, pow_mul, max_sq_eq hM hv]

/-- **General high-moment trace bound**: let `H : Ω → Matrix (Fin N) (Fin N) ℂ` (`k ≥ 1`)
be a real symmetric random matrix with measurable, mutually independent, centered upper-triangular
entries having finite `(2 * k)`-th moments and satisfying `∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2)`
for all `2 ≤ r ≤ 2 * k` (`0 ≤ v`, `0 ≤ M`). Then `E[Re Tr(H ^ (2 * k))]` is at most
`(k + 1) * N * (16 * max (N * v) ((2 * k) ^ 4 * max (M ^ 2) v)) ^ k`. -/
public theorem integral_trace_pow_two_mul_re_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hk : 1 ≤ k) {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {v M : ℝ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hreal : ∀ ω (i j : Fin N), (H ω i j).im = 0)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤
        ij.2} ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (hmean : ∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0)
    (hint : ∀ i j : Fin N, Integrable (fun ω ↦ ‖H ω i j‖ ^ (2 * k)) P)
    (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hmom : ∀ (i j : Fin N) (r : ℕ), 2 ≤ r → r ≤ 2 * k →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2)) :
    ∫ ω, ((H ω ^ (2 * k)).trace).re ∂P ≤
      ((k : ℝ) + 1) * (N : ℝ) *
        (16 * max ((N : ℝ) * v) ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v)) ^ k := by
  have hwalk_int (w : Fin (2 * k) → Fin N) :=
    integrable_closedWalk_of_moments (by omega : 1 ≤ 2 * k) hmeas hint w
  rw [show ∫ ω, ((H ω ^ (2 * k)).trace).re ∂P =
      (∑ w : Fin (2 * k) → Fin N,
        ∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P).re by
    simp_rw [Matrix.trace_pow_eq_sum_prod _ (by omega : 2 * k ≠ 0)]
    rw [← integral_finsetSum _ fun w _ ↦ hwalk_int w]
    exact Complex.reCLM.integral_comp_comm
      (integrable_finsetSum Finset.univ fun w _ ↦ hwalk_int w)]
  let allSurv := Finset.univ.filter fun w : Fin (2 * k) → Fin N ↦
    ∀ e ∈ walkUsedEdges w, 2 ≤ walkEdgeMult w e
  have hsum_surv : (∑ w : Fin (2 * k) → Fin N,
      ∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P) =
      ∑ w ∈ allSurv, ∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P :=
    (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
      simp only [allSurv, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hw
      obtain ⟨e₀, he₀, hlt2⟩ := hw
      have hpos_m : 0 < walkEdgeMult w e₀ := by
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he₀
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      simp_rw [fun ω ↦ walk_prod_eq_edge_prod (hherm ω) (hreal ω) w]
      rw [hindep.integral_fun_prod_comp (fun e ↦ (hmeas e.val.1 e.val.2).aemeasurable)
        (fun e ↦ (continuous_pow (walkEdgeMult w e)).aestronglyMeasurable)]
      exact Finset.prod_eq_zero (Finset.mem_univ e₀)
        (by rw [show walkEdgeMult w e₀ = 1 by omega]; simp [hmean])).symm
  rw [hsum_surv]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hpart : ∀ w ∈ allSurv,
      (Finset.univ.image w).card ∈ Finset.Icc 1 (k + 1) := fun w hw ↦ by
    have hge1 : 1 ≤ (Finset.univ.image w).card := Finset.card_pos.mpr ⟨w ⟨0, by omega⟩,
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have h1 := card_vertices_sub_one_le_card_edges w
    have h2 : 2 * (walkUsedEdges w).card ≤ 2 * k :=
      (show 2 * (walkUsedEdges w).card = ∑ _e ∈ walkUsedEdges w, 2 by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
        ((Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp hw).2 e he).trans_eq
          (sum_walkEdgeMult w))
    exact Finset.mem_Icc.mpr ⟨hge1, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  set Q : ℝ := max ((N : ℝ) * v) ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v)
  have hQ_nn : 0 ≤ Q := le_trans (by positivity) (le_max_left _ _)
  have hterm (t : ℕ) (ht : t ∈ Finset.Icc 1 (k + 1)) :
      (∑ w ∈ allSurv.filter (fun w ↦ (Finset.univ.image w).card = t),
        ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P‖) ≤
        (N : ℝ) * (16 * Q) ^ k := by
    have ht1 := (Finset.mem_Icc.mp ht).1; have ht2 := (Finset.mem_Icc.mp ht).2
    rw [show allSurv.filter (fun w ↦ (Finset.univ.image w).card = t) = survivingWalks N k t by
      ext w; simp only [allSurv, mem_survivingWalks_iff_canonEdge, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto]
    let r := t - 1; let j := k - r; let g := 2 * k - 2 * r
    have hsum_le : (∑ w ∈ survivingWalks N k t,
          ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P‖) ≤
        ((survivingWalks N k t).card : ℝ) * (v ^ r * max (M ^ 2) v ^ j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun w hw ↦
        integral_closedWalk_norm_le_of_moments hherm hreal hmeas hindep hv hM hmom hw
    have hcard_r : ((survivingWalks N k t).card : ℝ) ≤
        16 ^ k * (N : ℝ) ^ t * (2 * (k : ℝ)) ^ (2 * g) := by
      exact_mod_cast card_survivingWalks_le (N := N) hk ht1 ht2
    have hQ_bound : ((N : ℝ) * v) ^ r * ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v) ^ j ≤ Q ^ k :=
      (mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left _ _) r)
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j) (by positivity)
        (pow_nonneg hQ_nn r)).trans_eq (by rw [← pow_add, show r + j = k by omega])
    calc (∑ w ∈ survivingWalks N k t,
            ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s)) ∂P‖)
        ≤ (16 ^ k * (N : ℝ) ^ t * (2 * (k : ℝ)) ^ (2 * g)) * (v ^ r * max (M ^ 2) v ^ j) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hcard_r (by positivity))
      _ = (N : ℝ) * 16 ^ k * (((N : ℝ) * v) ^ r * ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v) ^ j) := by
          rw [show (N : ℝ) ^ t = (N : ℝ) * (N : ℝ) ^ r by
                rw [← pow_succ', show r + 1 = t by omega],
              show 2 * g = 4 * j by omega, pow_mul ((2 * (k : ℝ))) 4 j, mul_pow (N : ℝ) v r,
              mul_pow ((2 * (k : ℝ)) ^ 4) (max (M ^ 2) v) j]; ring
      _ ≤ (N : ℝ) * 16 ^ k * Q ^ k := mul_le_mul_of_nonneg_left hQ_bound (by positivity)
      _ = (N : ℝ) * (16 * Q) ^ k := by rw [mul_pow, mul_assoc]
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul]
    push_cast; ring)

/-- **General non-asymptotic Markov spectral-norm tail bound**: under the hypotheses of
`PaperLib.ProbabilityTheory.integral_trace_pow_two_mul_re_le_of_moments` with `1 ≤ N`, for every
threshold `t > 0`, `P.real {ω | t < ‖H ω‖}` is at most
`(k + 1) * N * (16 * max (N * v) ((2 * k) ^ 4 * max (M ^ 2) v) / t ^ 2) ^ k`. -/
public theorem measureReal_l2_opNorm_gt_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {v M t : ℝ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hreal : ∀ ω (i j : Fin N), (H ω i j).im = 0)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤
        ij.2} ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (hmean : ∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0)
    (hint : ∀ i j : Fin N, Integrable (fun ω ↦ ‖H ω i j‖ ^ (2 * k)) P)
    (hv : 0 ≤ v) (hM : 0 ≤ M) (ht : 0 < t)
    (hmom : ∀ (i j : Fin N) (r : ℕ), 2 ≤ r → r ≤ 2 * k →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2)) :
    P.real {ω | t < ‖H ω‖} ≤
      ((k : ℝ) + 1) * (N : ℝ) *
        (16 * max ((N : ℝ) * v) ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v) / t ^ 2) ^ k := by
  have hnorm_le_tr (ω : Ω) : ‖H ω‖ ^ (2 * k) ≤ ((H ω ^ (2 * k)).trace).re :=
    (hherm ω).l2_opNorm_pow_two_mul_le_re_trace_pow_two_mul k fun _ ↦ ⟨⟨0, hN⟩⟩
  have hint_tr : Integrable (fun ω ↦ ((H ω ^ (2 * k)).trace).re) P := by
    rw [show (fun ω ↦ ((H ω ^ (2 * k)).trace).re) = fun ω ↦ (∑ w : Fin (2 * k) → Fin N,
        ∏ s : Fin (2 * k), H ω (w s) (w (finRotate (2 * k) s))).re from
      funext fun ω ↦ congr_arg Complex.re (Matrix.trace_pow_eq_sum_prod (H ω) (by omega))]
    exact Complex.reCLM.integrable_comp (integrable_finsetSum Finset.univ fun w _ ↦
      integrable_closedWalk_of_moments (by omega) hmeas hint w)
  have hsub : {ω | t < ‖H ω‖} ⊆ {ω | t ^ (2 * k) ≤ ((H ω ^ (2 * k)).trace).re} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    exact (pow_le_pow_left₀ ht.le hω.le (2 * k)).trans (hnorm_le_tr ω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ (pow_nonneg (norm_nonneg (H ω)) (2 * k)).trans (hnorm_le_tr ω))
    hint_tr (t ^ (2 * k))
  have htr_le := integral_trace_pow_two_mul_re_le_of_moments hk hherm hreal hmeas hindep hmean
    hint hv hM hmom
  refine (measureReal_mono hsub).trans ?_
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (sq_pos_of_pos ht) k), mul_comm,
    ← pow_mul t 2 k]
  exact hmarkov.trans htr_le
private lemma moment_bounds_of_wigner_bound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ M : ℝ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hvar_ub : ∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ c₂ / (N : ℝ))
    (hM : 0 ≤ M) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ M) :
    (∀ (i j : Fin N) (r : ℕ), Integrable (fun ω ↦ ‖H ω i j‖ ^ r) P) ∧
    (∀ (i j : Fin N) (r : ℕ), 2 ≤ r →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ (c₂ / (N : ℝ)) * M ^ (r - 2)) := by
  have hint : ∀ (i j : Fin N) (r : ℕ), Integrable (fun ω ↦ ‖H ω i j‖ ^ r) P := fun i j r ↦
    Integrable.of_bound ((hmeas i j).norm.pow_const r).aestronglyMeasurable (M ^ r)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) r)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound ω i j) r)
  refine ⟨hint, fun i j r hr ↦ ?_⟩
  calc ∫ ω, ‖H ω i j‖ ^ r ∂P
      ≤ ∫ ω, M ^ (r - 2) * ‖H ω i j‖ ^ 2 ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) r)
          ((hint i j 2).const_mul _) (.of_forall fun ω ↦ by
            dsimp only; rw [show r = (r - 2) + 2 by omega, pow_add]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hbound ω i j) _) (sq_nonneg _))
    _ = M ^ (r - 2) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (c₂ / (N : ℝ)) * M ^ (r - 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hvar_ub i j) (pow_nonneg hM _)

/-- **High-moment trace bound for bounded real symmetric asymptotic Wigner matrices**:
under `‖H ω i j‖ ≤ M` (`0 ≤ M`) and `(2 * k) ^ 4 * max (M ^ 2) (c₂ / N) ≤ c₂`, we have
`∫ ω, ((H ω ^ (2 * k)).trace).re ∂P ≤ (k + 1) * N * (16 * c₂) ^ k`. -/
public theorem integral_trace_pow_two_mul_re_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {c₁ c₂ c₃ M : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hsym : IsRealSymmetricEnsemble H)
    (hM : 0 ≤ M) (hbound : ∀ ω i j, ‖H ω i j‖ ≤ M)
    (hsmall : (2 * (k : ℝ)) ^ 4 * max (M ^ 2) (c₂ / (N : ℝ)) ≤ c₂) :
    ∫ ω, ((H ω ^ (2 * k)).trace).re ∂P ≤ ((k : ℝ) + 1) * (N : ℝ) * (16 * c₂) ^ k := by
  obtain ⟨hc₁, hc₁₂, _, hherm, hmeas, hindep, _, hmean, _, _, hvar_ub⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hreal := (isRealSymmetricEnsemble_def H).mp hsym
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hint, hmom⟩ := moment_bounds_of_wigner_bound hmeas hvar_ub hM hbound
  have hle := integral_trace_pow_two_mul_re_le_of_moments hk hherm hreal hmeas hindep hmean
    (fun i j ↦ hint i j (2 * k)) (by positivity) hM (fun i j r hr _ ↦ hmom i j r hr)
  rwa [mul_div_cancel₀ c₂ hNpos.ne', max_eq_left hsmall] at hle
private lemma eventually_mul_log_add_le_rpow {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, a * Real.log x + b ≤ x ^ α := by
  have ht := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / (2 * a) by
    positivity)), (tendsto_rpow_atTop hα).eventually_ge_atTop (2 * max b 1),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hxpow hx1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1; have h1 := Metric.mem_ball.mp hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hx1) (by positivity))]
    at h1
  have h2 : a * Real.log x ≤ x ^ α / 2 :=
    (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp h1).le ha.le).trans_eq
      (by field_simp [ha.ne'])
  linarith [le_max_left b 1]

/-- **Superpolynomial spectral-norm tail bound for arbitrary threshold `t > 4 √c₂` and general
entry moment growth**: if `c₂ > 0`, `t > 4 √c₂`, `D > 0`, and `M : ℕ → ℝ` is nonnegative with
`(Real.log N) ^ 2 * M N → 0` as `N → ∞`, then there exists `N₀` such that every real symmetric
random `N × N` matrix (`N ≥ N₀`) with measurable, centered, mutually independent upper-triangular
entries satisfying `∫ ω, ‖H ω i j‖ ^ r ∂P ≤ (c₂ / N) * (M N) ^ (r - 2)` for all `r ≥ 2` obeys
`P.real {ω | t < ‖H ω‖} ≤ N ^ (-D)`. -/
public theorem measureReal_l2_opNorm_gt_le_of_tendsto_log_sq {c₂ t D : ℝ} {M : ℕ → ℝ}
    (hc₂ : 0 < c₂) (ht : 4 * Real.sqrt c₂ < t) (hD : 0 < D) (hM_nn : ∀ N, 0 ≤ M N)
    (hM_lim : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 * M N)
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {H : Ω → Matrix (Fin N) (Fin N) ℂ},
        (∀ ω, (H ω).IsHermitian) → (∀ ω (i j : Fin N), (H ω i j).im = 0) →
        (∀ i j : Fin N, Measurable fun ω ↦ H ω i j) →
        iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.val.1 p.val.2) P →
        (∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0) →
        (∀ (i j : Fin N) (r : ℕ), 2 ≤ r → Integrable (fun ω ↦ ‖H ω i j‖ ^ r) P) →
        (∀ (i j : Fin N) (r : ℕ), 2 ≤ r →
          ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ (c₂ / (N : ℝ)) * (M N) ^ (r - 2)) →
        P.real {ω | t < ‖H ω‖} ≤ (N : ℝ) ^ (-D) := by
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht
  set q : ℝ := 16 * c₂ / t ^ 2; have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (sq_pos_of_pos ht_pos)]
    have hsq := pow_lt_pow_left₀ ht (by positivity) (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hc₂.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
  set L : ℝ := Real.log q⁻¹; have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ hq_pos).mpr hq_lt)
  set a : ℝ := (D + 2) / L; have ha_pos : 0 < a := by positivity
  have hM_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ 2 * M N ≤ Real.sqrt c₂ / (2 * (a + 1)) ^ 2 := by
    filter_upwards [hM_lim.eventually (Metric.ball_mem_nhds 0
      (show 0 < Real.sqrt c₂ / (2 * (a + 1)) ^ 2 by positivity))] with N hN
    have h1 := Metric.mem_ball.mp hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hM_nn N))] at h1
    exact h1.le
  have h4_ev : ∀ᶠ N : ℕ in Filter.atTop, (2 * (a + 1) * Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_mul_log_add_le_rpow (show (0 : ℝ) < 1 / 4 by norm_num)
        (show 0 < 2 * (a + 1) by positivity) (b := 0)), Filter.eventually_ge_atTop 3] with N hN hN3
    have hNpos : (0 : ℝ) < N := by positivity
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact (pow_le_pow_left₀ (by positivity) (by simpa using hN) 4).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num)
  have hk_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (a + 1) * Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_mul_log_add_le_rpow
      (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < a + 1 by positivity) (b := 1))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hM_ev.and h4_ev).and (hk_ev.and (Filter.eventually_ge_atTop 3)))
  refine ⟨N₀, fun {N} hN {Ω} _ {P} _ {H} hherm hreal hmeas hindep hmean hint hmom ↦ ?_⟩
  obtain ⟨⟨hMN, h4N⟩, ⟨hkN, hN3⟩⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := (by omega); have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]; exact le_trans Real.exp_one_lt_d9.le (by linarith)
  let k : ℕ := Nat.ceil (a * Real.log (N : ℝ))
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : a * Real.log (N : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0; nlinarith
  have hk_ge : a * Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ (a + 1) * Real.log (N : ℝ) := by
    have hlt : (k : ℝ) ≤ a * Real.log (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith
  have h2kM : (2 * (k : ℝ)) ^ 4 * M N ^ 2 ≤ c₂ := by
    have h1 : (2 * (k : ℝ)) ^ 2 * M N ≤ Real.sqrt c₂ := by
      have hsq : (2 * (k : ℝ)) ^ 2 ≤ (2 * (a + 1)) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      calc (2 * (k : ℝ)) ^ 2 * M N
          ≤ (2 * (a + 1)) ^ 2 * ((Real.log (N : ℝ)) ^ 2 * M N) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (hM_nn N)
        _ ≤ (2 * (a + 1)) ^ 2 * (Real.sqrt c₂ / (2 * (a + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hMN (by positivity)
        _ = Real.sqrt c₂ := by field_simp [(by positivity : (2 * (a + 1)) ^ 2 ≠ 0)]
    calc (2 * (k : ℝ)) ^ 4 * M N ^ 2 = ((2 * (k : ℝ)) ^ 2 * M N) ^ 2 := by ring
      _ ≤ (Real.sqrt c₂) ^ 2 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (hM_nn N)) h1 2
      _ = c₂ := Real.sq_sqrt hc₂.le
  have h2kv : (2 * (k : ℝ)) ^ 4 * (c₂ / (N : ℝ)) ≤ c₂ := by
    have h4k : (2 * (k : ℝ)) ^ 4 ≤ (N : ℝ) :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith) 4).trans h4N
    rw [mul_div_assoc', div_le_iff₀ hNpos]; nlinarith
  have hmax_eq : max ((N : ℝ) * (c₂ / (N : ℝ)))
      ((2 * (k : ℝ)) ^ 4 * max (M N ^ 2) (c₂ / (N : ℝ))) = c₂ := by
    rw [mul_div_cancel₀ c₂ hNpos.ne', max_eq_left]
    rcases le_total (M N ^ 2) (c₂ / (N : ℝ)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hmarkov := measureReal_l2_opNorm_gt_le_of_moments hN1 hk1 hherm hreal hmeas hindep hmean
    (fun i j ↦ hint i j (2 * k) (by omega)) (by positivity) (hM_nn N) ht_pos
    (fun i j r hr _ ↦ hmom i j r hr)
  rw [hmax_eq] at hmarkov
  have hqk : q ^ k ≤ (N : ℝ) ^ (-(D + 2)) := by
    rw [← Real.rpow_natCast q k, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hNpos]
    refine Real.exp_le_exp.mpr ?_
    have hlogq : Real.log q = -L := by rw [show L = Real.log q⁻¹ from rfl, Real.log_inv]; ring
    have haL : (D + 2) * Real.log (N : ℝ) ≤ L * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk_ge hL_pos.le
      rwa [show L * (a * Real.log (N : ℝ)) = (D + 2) * Real.log (N : ℝ) by
        dsimp only [a]; field_simp [hL_pos.ne']] at h1
    rw [hlogq]; linarith
  have hk1_le : (k : ℝ) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith
  calc P.real {ω | t < ‖H ω‖} ≤ ((k : ℝ) + 1) * (N : ℝ) * q ^ k := hmarkov
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) * (N : ℝ) ^ (-(D + 2)) := by gcongr
    _ = (N : ℝ) ^ (-D - (1 : ℝ) / 2) := by
        rw [show (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 2) by
          conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]; norm_num, ← Real.rpow_add hNpos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- **Superpolynomial spectral-norm tail bound (`P(‖H‖ > t) ≤ N⁻ᴰ`) for arbitrary `t > 4 √c₂`**:
for every `c₂ > 0`, `t > 4 √c₂`, `φ > 0`, `B₀ ≥ 0`, and `D > 0`, there exists `N₀` such that
every real symmetric asymptotic Wigner matrix with `‖H_{ij}‖ ≤ B₀ N⁻ᵠ` satisfies
`P.real {ω | t < ‖H ω‖} ≤ N⁻ᴰ` for all `N ≥ N₀`. -/
public theorem measureReal_l2_opNorm_gt_le {c₂ t φ B₀ D : ℝ}
    (hc₂ : 0 < c₂) (ht : 4 * Real.sqrt c₂ < t) (hφ : 0 < φ) (hB₀ : 0 ≤ B₀) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
        {c₁ c₃ : ℝ},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ → IsRealSymmetricEnsemble H →
        (∀ ω i j, ‖H ω i j‖ ≤ B₀ * (N : ℝ) ^ (-φ)) →
        P.real {ω | t < ‖H ω‖} ≤ (N : ℝ) ^ (-D) := by
  let M : ℕ → ℝ := fun N ↦ B₀ * (N : ℝ) ^ (-φ)
  have hM_nn : ∀ N, 0 ≤ M N := fun N ↦ by positivity
  have hM_lim : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 * M N)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x ↦ B₀ * (log x / x ^ (φ / 2)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using
        ((isLittleO_log_rpow_atTop (half_pos hφ)).tendsto_div_nhds_zero.pow 2).const_mul B₀
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; dsimp only [Function.comp_apply, M]
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (φ / 2)) 2, ← Real.rpow_mul hNpos.le,
      Nat.cast_ofNat, show φ / 2 * 2 = φ by ring, Real.rpow_neg hNpos.le, div_eq_mul_inv]; ring
  obtain ⟨N₀, hN₀⟩ := measureReal_l2_opNorm_gt_le_of_tendsto_log_sq hc₂ ht hD hM_nn hM_lim
  refine ⟨max 1 N₀, fun {N} hN {Ω} _ {P} {H} {c₁} {c₃} hW hsym hbound ↦ ?_⟩
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, hmean, _, _, hvar_ub⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hreal := (isRealSymmetricEnsemble_def H).mp hsym
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨hint, hmom⟩ := moment_bounds_of_wigner_bound hmeas hvar_ub (hM_nn N) hbound
  exact hN₀ ((le_max_right 1 N₀).trans hN) hherm hreal hmeas hindep hmean
    (fun i j r _ ↦ hint i j r) hmom

/-! ### Non-vacuity sanity checks -/

example : (survivingWalks 1 1 1).Nonempty :=
  ⟨fun _ ↦ 0, mem_survivingWalks_iff.mpr ⟨by simp [Finset.image_const], fun _ ↦ by simp⟩⟩

end PaperLib.ProbabilityTheory
