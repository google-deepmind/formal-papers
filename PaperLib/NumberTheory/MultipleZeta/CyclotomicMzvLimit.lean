/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.QHarmonicLimit

import PaperLib.NumberTheory.MultipleZeta.EulerSum
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Cyclotomic Limits of Multiple $q$-Harmonic Sums in the Convergent Regime

Analytic convergence and exact evaluation of cyclotomic multiple $q$-harmonic sums
$z_n(\mathbf{s}; e^{2\pi i / n})$ as $n \to \infty$ for exponent tuples $\mathbf{s}$ with every
entry $s_i \ge 2$, proved unconditionally under standard Lean axioms:
* midpoint splitting of finite sequence harmonic sums `MultipleZeta.seqHarmonicSum` at
  $\lfloor n / 2 \rfloor$, paired with the cyclotomic reflection and reversal-shift identities
  from `PaperLib.NumberTheory.MultipleZeta.QHarmonicLimit`;
* uniform chordal sine majorization and Tannery dominated convergence yielding convergence of
  $z_n(\mathbf{s}; e^{2\pi i / n})$ to an alternating bilinear combination of multiple zeta values;
* exact formula for `MultipleZeta.cyclotomicQHarmonicLimit` $\xi(\mathbf{s})$ when
  $\forall c \in \mathbf{s},\, 2 \le c$, together with concrete depth-$1$ and depth-$2$
  evaluations.

## Main results

- `PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_of_two_le`: convergence of
  $z_n(\mathbf{s}; e^{2\pi i / n})$ as $n \to \infty$ when all entries satisfy $s_i \ge 2$.
- `PaperLib.MultipleZeta.cyclotomicQHarmonicLimit_of_two_le`: exact evaluation
  $\xi(s_1, \dots, s_r) = \sum_{j=0}^r (-1)^{s_{j+1} + \cdots + s_r}
  \zeta(s_j, \dots, s_1)\,\zeta(s_{j+1}, \dots, s_r)$.
- `PaperLib.MultipleZeta.cyclotomicQHarmonicLimit_two_eq_two_mul_multipleZeta`,
  `PaperLib.MultipleZeta.cyclotomicQHarmonicLimit_three_vanish_via_mzv`,
  `PaperLib.MultipleZeta.cyclotomicQHarmonicLimit_two_two_eq`: concrete depth-$1$ and depth-$2$
  evaluations.

## References

- Henrik Bachmann, Yoshihiro Takeyama, and Koji Tasaka, *Cyclotomic analogues of finite multiple
  zeta values*, Compositio Mathematica **154** (2018), no. 12, 2701–2721,
  `doi:10.1112/s0010437x18007583`.
- Jianqiang Zhao, *Multiple $q$-zeta functions and multiple $q$-polylogarithms*, The Ramanujan
  Journal **14** (2007), no. 2, 189–221, `doi:10.1007/s11139-007-9025-9`.
- David M. Bradley, *Duality for finite multiple harmonic $q$-series*, Discrete Mathematics
  **300** (2005), no. 1–3, 44–56, `doi:10.1016/j.disc.2005.06.008`.
- Jianqiang Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications, World Scientific (2015), `doi:10.1142/9634`.
- George E. Andrews, Richard Askey, and Ranjan Roy, *Special Functions*, Cambridge University
  Press (1999), `doi:10.1017/cbo9781107325937`.
* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).

## Tags

multiple zeta values, q-harmonic sums, cyclotomic limits, Tannery theorem
-/

public section

open Filter Finset MultipleZeta
open scoped Topology

namespace PaperLib.MultipleZeta

section ConvergenceTwoLe

private lemma norm_zetaRoot (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma seqHarmonicSum_split_at {R : Type*} [CommRing R] {N M : ℕ} (hMN : M ≤ N)
    (fs : List (ℕ → R)) :
    seqHarmonicSum N fs =
      ∑ j ∈ Finset.range (fs.length + 1),
        seqHarmonicSum (N - M) ((fs.take j).map fun f k ↦ f (k + M)) *
          seqHarmonicSum M (fs.drop j) := by
  induction fs generalizing N with
  | nil => simp
  | cons f fs ih =>
    rw [seqHarmonicSum_cons]
    have hIcc : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hIcc, Finset.sum_union hdisj, ← seqHarmonicSum_cons M f fs]
    have htail : (∑ m ∈ Finset.Icc (M + 1) N, f m * seqHarmonicSum (m - 1) fs) =
        ∑ j ∈ Finset.range (fs.length + 1),
          seqHarmonicSum (N - M) (((f :: fs).take (j + 1)).map fun g k ↦ g (k + M)) *
            seqHarmonicSum M ((f :: fs).drop (j + 1)) := by
      have hterm : ∀ m ∈ Finset.Icc (M + 1) N,
          f m * seqHarmonicSum (m - 1) fs =
            ∑ j ∈ Finset.range (fs.length + 1),
              (f m * seqHarmonicSum (m - 1 - M) ((fs.take j).map fun g k ↦ g (k + M))) *
                seqHarmonicSum M (fs.drop j) := fun m hm ↦ by
        rw [ih (by simp only [Finset.mem_Icc] at hm; omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [List.take_succ_cons, List.map_cons, seqHarmonicSum_cons]
      refine Finset.sum_bij (fun m _ ↦ m - M)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
        (fun k hk ↦ ⟨k + M, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
        (fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm
          rw [Nat.sub_add_cancel (by omega), show m - M - 1 = m - 1 - M by omega])
    rw [List.length_cons, Finset.sum_range_succ' (n := fs.length + 1)]
    simp only [List.take_zero, List.map_nil, seqHarmonicSum_nil, one_mul, List.drop_zero]
    rw [htail, add_comm]

private noncomputable def cyclotomicSplitTerm (L : List ℕ) (M : ℕ) (fn : ℕ → ℕ → ℂ)
    (a : {a : Fin L.length → ℕ // StrictAnti a}) : ℂ :=
  if ∀ i : Fin L.length, a.val i + 1 ≤ M then
    ∏ i : Fin L.length, fn L[i] (a.val i + 1)
  else 0

private lemma tsum_cyclotomicSplitTerm (L : List ℕ) (M : ℕ) (fn : ℕ → ℕ → ℂ) :
    (∑' a : {a : Fin L.length → ℕ // StrictAnti a}, cyclotomicSplitTerm L M fn a) =
      seqHarmonicSum M (L.map fn) := by
  let emb : {u : Fin L.length → Fin M // StrictAnti u} ↪
      {a : Fin L.length → ℕ // StrictAnti a} :=
    ⟨fun u ↦ ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩,
      fun _ _ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hsupp : ∀ a : {a : Fin L.length → ℕ // StrictAnti a},
      a ∉ Finset.univ.map emb → cyclotomicSplitTerm L M fn a = 0 := by
    intro a ha
    dsimp only [cyclotomicSplitTerm]
    split_ifs with hle
    · exact False.elim (ha (Finset.mem_map.mpr
        ⟨⟨fun i ↦ ⟨a.val i, hle i⟩, fun _ _ hij ↦ a.property hij⟩, Finset.mem_univ _, rfl⟩))
    · rfl
  rw [tsum_eq_sum hsupp, Finset.sum_map, seqHarmonicSum_eq_sum_strictAnti]
  let fcong : Fin (L.map fn).length ≃ Fin L.length := finCongr (List.length_map _)
  let eFin : {u : Fin (L.map fn).length → Fin M // StrictAnti u} ≃
      {u : Fin L.length → Fin M // StrictAnti u} :=
    { toFun := fun u ↦ ⟨fun i ↦ u.val (fcong.symm i), fun _ _ hij ↦ u.property hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.val (fcong i), fun _ _ hij ↦ u.property hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eFin.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change (if ∀ i : Fin L.length, (u.val (fcong.symm i) : ℕ) + 1 ≤ M then
      ∏ i : Fin L.length, fn L[i] ((u.val (fcong.symm i) : ℕ) + 1) else 0) = _
  split_ifs with hle
  · rw [← fcong.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_map, fcong, finCongr_apply, Fin.val_cast]
    rfl
  · exact absurd (fun i ↦ (u.val (fcong.symm i)).isLt) hle

private lemma cyclotomicQHarmonic_split_eq_sum (s : List ℕ) (n : ℕ) (hn : 2 ≤ n) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fnL : ℕ → ℕ → ℂ := fun c k ↦ ζ ^ ((k : ℤ) * ((c : ℤ) - 1)) / QAnalogue.qInt ζ k ^ c
    let fnR : ℕ → ℕ → ℂ := fun c k ↦ ζ ^ (k : ℤ) / QAnalogue.qInt ζ k ^ c
    cyclotomicQHarmonic n s ζ =
      ∑ j ∈ Finset.range (s.length + 1),
        (-1 : ℂ) ^ (s.drop j).sum *
          (∑' a : {a : Fin (s.take j).reverse.length → ℕ // StrictAnti a},
            cyclotomicSplitTerm (s.take j).reverse (n / 2) fnL a) *
          (∑' b : {b : Fin (s.drop j).length → ℕ // StrictAnti b},
            cyclotomicSplitTerm (s.drop j) (n - 1 - n / 2) fnR b) := by
  intro ζ fnL fnR
  -- Step 1: Express `cyclotomicQHarmonic` as a `seqHarmonicSum` and split at `n / 2`.
  have hzw : List.zipWith (fun si ti (m : ℕ) ↦
        ζ ^ ((m : ℤ) * ti) / QAnalogue.qInt ζ m ^ si)
      s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1) = s.map fnL := by
    induction s with | nil => rfl | cons a s' ih => simp [fnL, ih]
  rw [cyclotomicQHarmonic_def, qHarmonicSum_def, hzw,
    seqHarmonicSum_split_at (by omega : n / 2 ≤ n - 1) (s.map fnL).reverse, List.length_reverse,
    List.length_map, ← Finset.sum_range_reflect _ (s.length + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ s.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, List.take_reverse, List.drop_reverse, List.length_map,
    Nat.sub_sub_self hjle]
  -- Step 2: Rewrite the left factor directly as a `tsum` of `cyclotomicSplitTerm`.
  have hleft : seqHarmonicSum (n / 2) ((s.map fnL).take j).reverse =
      ∑' a : {a : Fin (s.take j).reverse.length → ℕ // StrictAnti a},
        cyclotomicSplitTerm (s.take j).reverse (n / 2) fnL a := by
    rw [tsum_cyclotomicSplitTerm, ← List.map_take, List.map_reverse]
  -- Step 3: Reflect and shift the right factor via `qInt_sub_refl_term` and
  -- `seqHarmonicSum_eq_reverse_shift`.
  have hright : seqHarmonicSum (n - 1 - n / 2)
      (((s.map fnL).drop j).reverse.map fun f k ↦ f (k + n / 2)) =
      (-1 : ℂ) ^ (s.drop j).sum *
        ∑' b : {b : Fin (s.drop j).length → ℕ // StrictAnti b},
          cyclotomicSplitTerm (s.drop j) (n - 1 - n / 2) fnR b := by
    rw [tsum_cyclotomicSplitTerm, ← List.map_drop, ← List.map_reverse, List.map_map]
    let gs : List (ℕ → ℂ) := (s.drop j).map fun c k ↦ (-1 : ℂ) ^ c * fnR c k
    have hshift_eq : seqHarmonicSum (n - 1 - n / 2)
        ((s.drop j).map (fun c k ↦ fnL c (k + n / 2))).reverse =
        seqHarmonicSum (n - 1 - n / 2) gs := by
      refine seqHarmonicSum_eq_reverse_shift (n - 1 - n / 2) _ gs (by simp [gs])
        fun i k hk1 hkM ↦ ?_
      simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map, gs]; dsimp only [fnL, fnR]
      rw [show n - 1 - n / 2 + 1 - k = n - (k + n / 2) by omega]
      have hq := qInt_sub_refl_term (c := (s.drop j)[i]) hn (by omega : n - (k + n / 2) ≤ n)
      rwa [show n - (n - (k + n / 2)) = k + n / 2 by omega] at hq
    have hcomp_eq : ((s.drop j).map ((fun f k ↦ f (k + n / 2)) ∘ fnL)).reverse =
        ((s.drop j).map fun c k ↦ fnL c (k + n / 2)).reverse := rfl
    rw [List.map_reverse, hcomp_eq, hshift_eq, seqHarmonicSum_eq_sum_strictAnti,
      seqHarmonicSum_eq_sum_strictAnti]
    let e' : {v : Fin gs.length → Fin (n - 1 - n / 2) // StrictAnti v} ≃
        {v : Fin ((s.drop j).map fnR).length → Fin (n - 1 - n / 2) // StrictAnti v} :=
      { toFun := fun v ↦ ⟨fun l ↦ v.val (l.cast (by simp [gs])), fun _ _ hij ↦ v.property hij⟩
        invFun := fun v ↦ ⟨fun l ↦ v.val (l.cast (by simp [gs])), fun _ _ hij ↦ v.property hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e'.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hprod_neg : (-1 : ℂ) ^ (s.drop j).sum =
        ∏ l : Fin (s.drop j).length, (-1 : ℂ) ^ (s.drop j)[l] := by
      rw [← Fin.sum_univ_getElem (s.drop j), ← Finset.prod_pow_eq_pow_sum]; rfl
    let fidx : Fin ((s.drop j).map fnR).length ≃ Fin (s.drop j).length :=
      finCongr (List.length_map _)
    let gidx : Fin ((s.drop j).map fnR).length ≃ Fin gs.length :=
      finCongr (by simp [gs])
    rw [hprod_neg, ← fidx.prod_comp, ← gidx.prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_map, gs, fidx, gidx, finCongr_apply,
      Fin.val_cast, e']
    rfl
  rw [hleft, hright]; ring

private lemma tendsto_cyclotomicSplitTerm_piece {L : List ℕ} (hL : ∀ c ∈ L, 2 ≤ c)
    (M : ℕ → ℕ) (hM : ∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ M n) (fn : ℕ → ℕ → ℕ → ℂ)
    (hpt_fn : ∀ c k, 1 ≤ k →
      Filter.Tendsto (fun n ↦ fn n c k) Filter.atTop (nhds (1 / (k : ℂ) ^ c)))
    (hbd_fn : ∀ᶠ n in Filter.atTop, ∀ c k, 1 ≤ k → k ≤ M n →
      ‖fn n c k‖ ≤ (Real.pi / (2 * (k : ℝ))) ^ c) :
    Filter.Tendsto (fun n : ℕ ↦
        ∑' a : {a : Fin L.length → ℕ // StrictAnti a}, cyclotomicSplitTerm L (M n) (fn n) a)
      Filter.atTop (nhds (multipleZeta L : ℂ)) := by
  let gL : {a : Fin L.length → ℕ // StrictAnti a} → ℂ :=
    fun a ↦ ∏ i : Fin L.length, 1 / ((a.val i + 1 : ℂ) ^ L[i])
  let bL : {a : Fin L.length → ℕ // StrictAnti a} → ℝ :=
    fun a ↦ (Real.pi / 2) ^ L.sum * ∏ i : Fin L.length, 1 / ((a.val i + 1 : ℝ) ^ L[i])
  have hsumL : Summable bL :=
    (summable_multipleZeta (fun c hc ↦ by have := hL c hc; omega)
      (fun hne ↦ hL (L.head hne) (List.head_mem hne))).mul_left _
  have hlimL : ∀ a, Filter.Tendsto (fun n ↦ cyclotomicSplitTerm L (M n) (fn n) a)
      Filter.atTop (nhds (gL a)) := fun a ↦ by
    obtain ⟨N, hN⟩ := hM (Finset.univ.sup (fun i : Fin L.length ↦ a.val i + 1))
    have hpt : Filter.Tendsto (fun n : ℕ ↦ ∏ i : Fin L.length, fn n L[i] (a.val i + 1))
        Filter.atTop (nhds (gL a)) :=
      tendsto_finsetProd Finset.univ fun i _ ↦ by
        simpa only [Nat.cast_add, Nat.cast_one] using hpt_fn L[i] (a.val i + 1) (Nat.succ_pos _)
    refine hpt.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [cyclotomicSplitTerm]
    split_ifs with hle
    · rfl
    · exact absurd (fun i ↦ le_trans (Finset.le_sup (f := fun j : Fin L.length ↦ a.val j + 1)
        (Finset.mem_univ i)) (hN n hn)) hle
  have hdomL : ∀ᶠ n in Filter.atTop, ∀ a, ‖cyclotomicSplitTerm L (M n) (fn n) a‖ ≤ bL a := by
    filter_upwards [hbd_fn] with n hbd a
    dsimp only [cyclotomicSplitTerm, bL]
    split_ifs with hle
    · rw [norm_prod, ← Fin.sum_univ_getElem L, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      calc ‖fn n L[i] (a.val i + 1)‖
        _ ≤ (Real.pi / (2 * ((a.val i + 1 : ℕ) : ℝ))) ^ L[i] :=
              hbd L[i] (a.val i + 1) (Nat.succ_pos _) (hle i)
        _ = (Real.pi / 2) ^ L[i] * (1 / ((a.val i + 1 : ℝ) ^ L[i])) := by
              rw [div_pow, div_pow, mul_pow, one_div, ← inv_pow]; push_cast; ring
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have ht := tendsto_tsum_of_dominated_convergence hsumL hlimL hdomL
  have hm : (∑' a, gL a) = (multipleZeta L : ℂ) := by
    rw [multipleZeta_def, Complex.ofReal_tsum]
    exact tsum_congr fun a ↦ by dsimp only [gL]; push_cast; rfl
  rwa [hm] at ht

/-- Convergence of cyclotomic multiple $q$-harmonic sums at $e^{2\pi i / n}$ for every tuple
$\mathbf{s}$ with all entries $\ge 2$:
$z_n(\mathbf{s}; e^{2\pi i / n}) \to \sum_{j=0}^{|\mathbf{s}|} (-1)^{s_{j+1} + \cdots + s_r}
  \zeta(s_j, \dots, s_1) \zeta(s_{j+1}, \dots, s_r)$. -/
theorem tendsto_cyclotomicQHarmonic_of_two_le {s : List ℕ} (hs : ∀ c ∈ s, 2 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n s (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop
      (nhds (∑ j ∈ Finset.range (s.length + 1),
        (-1 : ℂ) ^ (s.drop j).sum *
          (multipleZeta (s.take j).reverse : ℂ) * (multipleZeta (s.drop j) : ℂ))) := by
  let fnL : ℕ → ℕ → ℕ → ℂ := fun n c k ↦
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    ζ ^ ((k : ℤ) * ((c : ℤ) - 1)) / QAnalogue.qInt ζ k ^ c
  let fnR : ℕ → ℕ → ℕ → ℂ := fun n c k ↦
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    ζ ^ (k : ℤ) / QAnalogue.qInt ζ k ^ c
  -- Step 1: Establish uniform chordal sine bounds on both half-ranges.
  have hbdL : ∀ᶠ n in Filter.atTop, ∀ c k, 1 ≤ k → k ≤ n / 2 →
      ‖fnL n c k‖ ≤ (Real.pi / (2 * (k : ℝ))) ^ c := by
    filter_upwards [eventually_ge_atTop 2] with n hn c k hk1 hk2
    dsimp only [fnL]
    rw [norm_div, norm_zpow, norm_zetaRoot, one_zpow, one_div, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_norm_qInt_exp_le_of_le_half hn hk1 hk2) c
  have hbdR : ∀ᶠ n in Filter.atTop, ∀ c k, 1 ≤ k → k ≤ n - 1 - n / 2 →
      ‖fnR n c k‖ ≤ (Real.pi / (2 * (k : ℝ))) ^ c := by
    filter_upwards [eventually_ge_atTop 2] with n hn c k hk1 hk2
    dsimp only [fnR]
    rw [norm_div, norm_zpow, norm_zetaRoot, one_zpow, one_div, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity)
      (inv_norm_qInt_exp_le_of_le_half hn hk1 (by omega)) c
  -- Step 2: Pass each split summand to its MZV product limit via Tannery convergence.
  have hsum_lim : Filter.Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (s.length + 1),
          (-1 : ℂ) ^ (s.drop j).sum *
            (∑' a : {a : Fin (s.take j).reverse.length → ℕ // StrictAnti a},
              cyclotomicSplitTerm (s.take j).reverse (n / 2) (fnL n) a) *
            (∑' b : {b : Fin (s.drop j).length → ℕ // StrictAnti b},
              cyclotomicSplitTerm (s.drop j) (n - 1 - n / 2) (fnR n) b))
      Filter.atTop
      (nhds (∑ j ∈ Finset.range (s.length + 1),
        (-1 : ℂ) ^ (s.drop j).sum *
          (multipleZeta (s.take j).reverse : ℂ) * (multipleZeta (s.drop j) : ℂ))) := by
    refine tendsto_finsetSum (Finset.range (s.length + 1)) fun j _ ↦ ?_
    have hL := tendsto_cyclotomicSplitTerm_piece (L := (s.take j).reverse)
      (fun c hc ↦ hs c (List.mem_of_mem_take (List.mem_reverse.mp hc)))
      (fun n ↦ n / 2) (fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩) fnL
      (fun c k hk1 ↦ tendsto_zetaRoot_zpow_div_qInt_pow k hk1 _ c) hbdL
    have hR := tendsto_cyclotomicSplitTerm_piece (L := s.drop j)
      (fun c hc ↦ hs c (List.mem_of_mem_drop hc))
      (fun n ↦ n - 1 - n / 2) (fun B ↦ ⟨2 * B + 2, fun n hn ↦ by omega⟩) fnR
      (fun c k hk1 ↦ tendsto_zetaRoot_zpow_div_qInt_pow k hk1 k c) hbdR
    simpa only [mul_assoc] using tendsto_const_nhds.mul (hL.mul hR)
  -- Step 3: Identify the split sum with `cyclotomicQHarmonic` for `n ≥ 2`.
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (cyclotomicQHarmonic_split_eq_sum s n hn).symm

/-- Explicit MZV bilinear evaluation of `MultipleZeta.cyclotomicQHarmonicLimit` for every tuple
$\mathbf{s}$ with all entries $\ge 2$:
$\xi(s_1, \dots, s_r) = \sum_{j=0}^r (-1)^{s_{j+1} + \cdots + s_r}
  \zeta(s_j, \dots, s_1) \zeta(s_{j+1}, \dots, s_r)$. -/
theorem cyclotomicQHarmonicLimit_of_two_le {s : List ℕ} (hs : ∀ c ∈ s, 2 ≤ c) :
    cyclotomicQHarmonicLimit s =
      ∑ j ∈ Finset.range (s.length + 1),
        (-1 : ℂ) ^ (s.drop j).sum *
          (multipleZeta (s.take j).reverse : ℂ) * (multipleZeta (s.drop j) : ℂ) :=
  cyclotomicQHarmonicLimit_eq_of_tendsto (tendsto_cyclotomicQHarmonic_of_two_le hs)

end ConvergenceTwoLe

section Evaluations

/-- Concrete depth-$1$ consistency evaluation via MZV limits:
$\xi([2]) = 2\,\zeta(2)$. -/
theorem cyclotomicQHarmonicLimit_two_eq_two_mul_multipleZeta :
    cyclotomicQHarmonicLimit [2] = 2 * (multipleZeta [2] : ℂ) := by
  rw [cyclotomicQHarmonicLimit_of_two_le (s := [2]) fun c hc ↦ by
    simp only [List.mem_singleton] at hc; subst hc; decide]
  rw [List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [multipleZeta_nil]; ring

/-- Concrete depth-$1$ vanishing via MZV limits: $\xi([3]) = 0$. -/
theorem cyclotomicQHarmonicLimit_three_vanish_via_mzv :
    cyclotomicQHarmonicLimit [3] = 0 := by
  rw [cyclotomicQHarmonicLimit_of_two_le (s := [3]) fun c hc ↦ by
    simp only [List.mem_singleton] at hc; subst hc; decide]
  rw [List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [multipleZeta_nil]

/-- Concrete depth-$2$ cyclotomic limit evaluation via MZV limits:
$\xi([2, 2]) = 2\,\zeta(2, 2) + \zeta(2)^2$. -/
theorem cyclotomicQHarmonicLimit_two_two_eq :
    cyclotomicQHarmonicLimit [2, 2] =
      2 * (multipleZeta [2, 2] : ℂ) + (multipleZeta [2] : ℂ) ^ 2 := by
  rw [cyclotomicQHarmonicLimit_of_two_le (s := [2, 2]) fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide]
  rw [List.length_cons, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [multipleZeta_nil]; ring

end Evaluations

end PaperLib.MultipleZeta
