module

public import PaperLib.Algebra.MVAlgebra.Defs.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.UniversalGroup

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection
import Mathlib.Algebra.BigOperators.Fin

/-!
# Fourier–Motzkin Elimination and Chang's Equational Standard Completeness Theorem

Develops:
1. Elementary Fourier–Motzkin elimination over totally ordered abelian groups
   (`Order.exists_rat_solution_of_linearOrderedAddCommGroup` and its real, unit-normalized
   `q 0 = 1`, and non-strict inequality variants).
2. Totally ordered abelian universal-group representation of MV-chains
   (`MVAlgebra.exists_totalAddCommGroup_unitIntervalEquiv`, `PseudoMVAlgebra.UniversalGroup`).
3. Syntactic MV-terms (`MVTerm`) and Chang's universe-polymorphic equational standard completeness
   theorem (`MVTerm.eval_eq_tfae`, `MVTerm.forall_eval_eq_iff_realUnitInterval`).

## Main declarations

- `Order.exists_rat_solution_of_linearOrderedAddCommGroup`,
  `exists_real_solution_of_linearOrderedAddCommGroup`,
  `exists_rat_unit_solution_le_of_linearOrderedAddCommGroup`,
  `exists_rat_unit_solution_of_linearOrderedAddCommGroup`,
  `exists_real_unit_solution_of_linearOrderedAddCommGroup`, `exists_rat_solution_witness`.
- `MVAlgebra.instFactZeroLeOneReal`, `instFactZeroLeOneRat`, `UnitIntervalPseudoMV.instMVAlgebra`,
  `iccMVHom`, `ofIccMVHom`, `ULift.instMVAlgebra`, `ULift.mvHomUp`, `ULift.mvHomDown`.
- `PseudoMVAlgebra.UniversalGroup`: `add_comm_of_add_comm`,
  `nontrivial_and_total_of_isPseudoMVChain`, `toAddCommGroup`, `toLinearOrder`,
  `toIsOrderedAddMonoid`, `universalUnit_pos_of_isPseudoMVChain`.
- `MVAlgebra.isPseudoMVChain_toPseudoMVAlgebra_iff`, `exists_totalAddCommGroup_unitIntervalEquiv`,
  `exists_totalAddCommGroup_iccEquiv`.
- `MVTerm`, `one`, `eval`, `map`, `bind`, `MVHom.map_eval`, `eval_eq_tfae`,
  `forall_eval_eq_iff_chains`, `forall_eval_eq_iff_realUnitInterval`,
  `forall_eval_eq_iff_realUnitIntervalPseudoMV`, `forall_eval_eq_iff_ratUnitInterval`,
  `forall_eval_eq_iff_ratUnitIntervalPseudoMV`, `forall_eval_add_neg_eq_one`,
  `not_forall_eval_add_self_eq_var`.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Elementary Fourier–Motzkin Elimination over Totally Ordered Abelian Groups -/

namespace Order
section FourierMotzkin
open List (mem_map mem_map_of_mem mem_filter mem_append mem_append_left mem_append_right
  mem_flatMap mem_cons mem_cons_self mem_cons_of_mem mem_singleton)

private lemma zsmul_pos_of_pos {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {k : ℤ} (hk : 0 < k) {g : G} (hg : 0 < g) : 0 < k • g := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  rw [natCast_zsmul]; exact nsmul_pos hg (by omega)

private lemma zsmul_sum {G ι : Type*} [AddCommGroup G] (s : Finset ι) (k : ℤ) (f : ι → G) :
    k • ∑ i ∈ s, f i = ∑ i ∈ s, k • f i := by
  classical induction s using Finset.induction with
  | empty => simp | insert _ _ ha ih => simp [Finset.sum_insert ha, ih, smul_add]

private lemma rat_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℚ) (d : ℚ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  classical induction s using Finset.induction with
  | empty => simp | insert _ _ ha ih => simp [Finset.sum_insert ha, ih, add_div]

private lemma cast_rat_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (q : ι → ℚ) :
    ∑ i ∈ s, (c i : ℝ) * (q i : ℝ) = ((∑ i ∈ s, (c i : ℚ) * q i : ℚ) : ℝ) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha, ih, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]

private lemma exists_rat_between_lists (L U : List ℚ) (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ q : ℚ, (∀ l ∈ L, l < q) ∧ (∀ u ∈ U, q < u) := by
  by_cases hL : L.toFinset.Nonempty <;> by_cases hU : U.toFinset.Nonempty
  · have := h _ (List.mem_toFinset.mp (Finset.max'_mem _ hL))
      _ (List.mem_toFinset.mp (Finset.min'_mem _ hU))
    exact ⟨(L.toFinset.max' hL + U.toFinset.min' hU) / 2,
      fun _ hl ↦ by linarith [Finset.le_max' _ _ (List.mem_toFinset.mpr hl)],
      fun _ hu ↦ by linarith [Finset.min'_le _ _ (List.mem_toFinset.mpr hu)]⟩
  · exact ⟨L.toFinset.max' hL + 1,
      fun _ hl ↦ by linarith [Finset.le_max' _ _ (List.mem_toFinset.mpr hl)],
      fun _ hu ↦ (hU ⟨_, List.mem_toFinset.mpr hu⟩).elim⟩
  · exact ⟨U.toFinset.min' hU - 1, fun _ hl ↦ (hL ⟨_, List.mem_toFinset.mpr hl⟩).elim,
      fun _ hu ↦ by linarith [Finset.min'_le _ _ (List.mem_toFinset.mpr hu)]⟩
  · exact ⟨0, fun _ hl ↦ (hL ⟨_, List.mem_toFinset.mpr hl⟩).elim,
      fun _ hu ↦ (hU ⟨_, List.mem_toFinset.mpr hu⟩).elim⟩

private def elimRow {m : ℕ} (c d : Fin (m + 1) → ℤ) : Fin m → ℤ :=
  fun i ↦ c 0 * d i.succ - d 0 * c i.succ

private lemma sum_elimRow_zsmul {G : Type*} [AddCommGroup G] {m : ℕ}
    (c d : Fin (m + 1) → ℤ) (x : Fin (m + 1) → G) :
    ∑ i : Fin m, elimRow c d i • x i.succ =
      c 0 • (∑ i : Fin (m + 1), d i • x i) - d 0 • (∑ i : Fin (m + 1), c i • x i) := by
  have hsub (i : Fin m) : elimRow c d i • x i.succ =
      c 0 • d i.succ • x i.succ - d 0 • c i.succ • x i.succ := by
    rw [elimRow, sub_zsmul, mul_zsmul, mul_zsmul]; abel
  simp_rw [hsub, Finset.sum_sub_distrib, ← zsmul_sum, Fin.sum_univ_succ, smul_add]
  rw [show c 0 • d 0 • x 0 = d 0 • c 0 • x 0 by rw [← mul_zsmul, ← mul_zsmul, mul_comm]]; abel

private def crossRow {m : ℕ} (p n : Fin (m + 1) → ℤ) : Fin m → ℤ :=
  fun i ↦ (-n 0) * p i.succ + p 0 * n i.succ

private lemma sum_crossRow_zsmul {G : Type*} [AddCommGroup G] {m : ℕ}
    (p n : Fin (m + 1) → ℤ) (x : Fin (m + 1) → G) :
    ∑ i : Fin m, crossRow p n i • x i.succ =
      (-n 0) • (∑ i : Fin (m + 1), p i • x i) + p 0 • (∑ i : Fin (m + 1), n i • x i) := by
  have hadd (i : Fin m) : crossRow p n i • x i.succ =
      (-n 0) • p i.succ • x i.succ + p 0 • n i.succ • x i.succ := by
    simp only [crossRow, add_zsmul, mul_zsmul]
  simp_rw [hadd, Finset.sum_add_distrib, ← zsmul_sum, Fin.sum_univ_succ, smul_add]
  rw [show (-n 0) • p 0 • x 0 = -(p 0 • n 0 • x 0) by
    rw [neg_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm]]; abel

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **Elementary Fourier–Motzkin elimination over totally ordered abelian groups**: if a finite
homogeneous system of integer-coefficient linear equations (`eqs`) and strict inequalities (`gts`)
admits a solution in an arbitrary totally ordered abelian group `G`, then it admits a solution in
`ℚ`. -/
theorem exists_rat_solution_of_linearOrderedAddCommGroup {m : ℕ} (eqs gts : List (Fin m → ℤ))
    (hx : ∃ x : Fin m → G,
      (∀ c ∈ eqs, ∑ i, c i • x i = 0) ∧ (∀ d ∈ gts, 0 < ∑ i, d i • x i)) :
    ∃ q : Fin m → ℚ,
      (∀ c ∈ eqs, ∑ i, (c i : ℚ) * q i = 0) ∧ (∀ d ∈ gts, 0 < ∑ i, (d i : ℚ) * q i) := by
  induction m with
  | zero =>
    obtain ⟨_, _, hgts⟩ := hx
    exact ⟨Fin.elim0, fun _ _ ↦ Fin.sum_univ_zero _, fun d hd ↦
      (lt_irrefl (0 : G) (by simpa [Fin.sum_univ_zero] using hgts d hd)).elim⟩
  | succ m ih =>
    obtain ⟨x, heqs, hgts⟩ := hx
    by_cases hnz : ∃ c ∈ eqs, c 0 ≠ 0
    · obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hnz
      obtain ⟨c, hc_pos, hc_zero⟩ : ∃ c : Fin (m + 1) → ℤ, 0 < c 0 ∧ ∑ i, c i • x i = 0 :=
        (lt_or_gt_of_ne hc₀_ne).elim
          (fun _ ↦ ⟨fun i ↦ -c₀ i, by dsimp; omega, by
            simp only [neg_zsmul, Finset.sum_neg_distrib, heqs c₀ hc₀_mem, neg_zero]⟩)
          (fun hgt ↦ ⟨c₀, hgt, heqs c₀ hc₀_mem⟩)
      obtain ⟨q', hq'_eqs, hq'_gts⟩ := ih (eqs.map (elimRow c)) (gts.map (elimRow c))
        ⟨fun i ↦ x i.succ, fun _ he ↦ by
            obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
            rw [sum_elimRow_zsmul, heqs e₀ he₀, hc_zero, smul_zero, smul_zero, sub_self],
          fun _ hd ↦ by
            obtain ⟨d₀, hd₀, rfl⟩ := mem_map.mp hd
            rw [sum_elimRow_zsmul, hc_zero, smul_zero, sub_zero]
            exact zsmul_pos_of_pos hc_pos (hgts d₀ hd₀)⟩
      have hc0_q : (0 : ℚ) < (c 0 : ℚ) := Int.cast_pos.mpr hc_pos
      let q : Fin (m + 1) → ℚ := Fin.cons (-(∑ i : Fin m, (c i.succ : ℚ) * q' i) / (c 0 : ℚ)) q'
      have hcq : ∑ i : Fin (m + 1), (c i : ℚ) * q i = 0 := by
        rw [Fin.sum_univ_succ]; simp only [q, Fin.cons_zero, Fin.cons_succ]
        field_simp [hc0_q.ne']; ring
      have hrel (d : Fin (m + 1) → ℤ) :
          ∑ i : Fin m, (elimRow c d i : ℚ) * q' i = (c 0 : ℚ) * ∑ i, (d i : ℚ) * q i := by
        simpa only [zsmul_eq_mul, q, Fin.cons_succ, hcq, mul_zero, sub_zero] using
          sum_elimRow_zsmul c d q
      exact ⟨q,
        fun e he ↦ (mul_eq_zero.mp (hrel e ▸ hq'_eqs _ (mem_map_of_mem he))).resolve_left hc0_q.ne',
        fun d hd ↦ pos_of_mul_pos_right (hrel d ▸ hq'_gts _ (mem_map_of_mem hd)) hc0_q.le⟩
    · push Not at hnz
      let pos := gts.filter (fun d ↦ decide (0 < d 0))
      let neg := gts.filter (fun d ↦ decide (d 0 < 0))
      let zer := gts.filter (fun d ↦ decide (d 0 = 0))
      let tail (c : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i ↦ c i.succ
      obtain ⟨q', hq'_eqs, hq'_gts⟩ := ih (eqs.map tail)
        (zer.map tail ++ pos.flatMap (fun p ↦ neg.map (fun n ↦ crossRow p n)))
        ⟨fun i ↦ x i.succ, fun _ hc ↦ by
            obtain ⟨c₀, hc₀, rfl⟩ := mem_map.mp hc
            have h0 := heqs c₀ hc₀; rwa [Fin.sum_univ_succ, hnz c₀ hc₀, zero_zsmul, zero_add] at h0,
          fun _ hd ↦ (mem_append.mp hd).elim
            (fun hz ↦ by
              obtain ⟨d₀, hd₀, rfl⟩ := mem_map.mp hz
              have h0 := hgts d₀ (mem_filter.mp hd₀).1
              rwa [Fin.sum_univ_succ, of_decide_eq_true (mem_filter.mp hd₀).2,
                zero_zsmul, zero_add] at h0)
            (fun hp_ ↦ by
              obtain ⟨p, hp, hm⟩ := mem_flatMap.mp hp_; obtain ⟨n, hn, rfl⟩ := mem_map.mp hm
              have hp' := mem_filter.mp hp; have hn' := mem_filter.mp hn
              rw [sum_crossRow_zsmul]
              exact add_pos (zsmul_pos_of_pos (by have := of_decide_eq_true hn'.2; omega)
                (hgts p hp'.1)) (zsmul_pos_of_pos (of_decide_eq_true hp'.2) (hgts n hn'.1)))⟩
      let S (d : Fin (m + 1) → ℤ) : ℚ := ∑ i : Fin m, (d i.succ : ℚ) * q' i
      obtain ⟨q0, hlo, hhi⟩ := exists_rat_between_lists
        (pos.map (fun p ↦ -S p / (p 0 : ℚ))) (neg.map (fun n ↦ S n / (-(n 0 : ℚ))))
        (fun _ hl _ hu ↦ by
          obtain ⟨p, hp, rfl⟩ := mem_map.mp hl; obtain ⟨n, hn, rfl⟩ := mem_map.mp hu
          have hp0 : (0 : ℚ) < (p 0 : ℚ) :=
            Int.cast_pos.mpr (of_decide_eq_true (mem_filter.mp hp).2)
          have hn0 : (0 : ℚ) < -(n 0 : ℚ) :=
            neg_pos.mpr (Int.cast_lt_zero.mpr (of_decide_eq_true (mem_filter.mp hn).2))
          have hc := hq'_gts _ (mem_append_right _ (mem_flatMap.mpr ⟨p, hp, mem_map_of_mem hn⟩))
          have hr := sum_crossRow_zsmul p n (Fin.cons (0 : ℚ) q')
          simp only [zsmul_eq_mul, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, mul_zero,
            zero_add, Int.cast_neg] at hr
          rw [hr] at hc; rw [div_lt_div_iff₀ hp0 hn0]; dsimp only [S] at hc ⊢; linarith)
      refine ⟨Fin.cons q0 q', fun c hc ↦ by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hnz c hc, Int.cast_zero, zero_mul, zero_add]
          exact hq'_eqs (tail c) (mem_map_of_mem hc), fun d hd ↦ ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rcases lt_trichotomy (d 0) 0 with hlt | heq | hgt
      · have hu := hhi _ (mem_map_of_mem (mem_filter.mpr ⟨hd, decide_eq_true hlt⟩))
        rw [lt_div_iff₀ (neg_pos.mpr (Int.cast_lt_zero.mpr hlt))] at hu
        dsimp only [S] at hu; linarith
      · rw [heq, Int.cast_zero, zero_mul, zero_add]
        exact hq'_gts (tail d) (mem_append_left _
          (mem_map_of_mem (mem_filter.mpr ⟨hd, decide_eq_true heq⟩)))
      · have hl := hlo _ (mem_map_of_mem (mem_filter.mpr ⟨hd, decide_eq_true hgt⟩))
        rw [div_lt_iff₀ (Int.cast_pos.mpr hgt)] at hl; dsimp only [S] at hl; linarith

/-- Real-valued version of `exists_rat_solution_of_linearOrderedAddCommGroup`. -/
theorem exists_real_solution_of_linearOrderedAddCommGroup {m : ℕ} (eqs gts : List (Fin m → ℤ))
    (hx : ∃ x : Fin m → G,
      (∀ c ∈ eqs, ∑ i, c i • x i = 0) ∧ (∀ d ∈ gts, 0 < ∑ i, d i • x i)) :
    ∃ r : Fin m → ℝ,
      (∀ c ∈ eqs, ∑ i, (c i : ℝ) * r i = 0) ∧ (∀ d ∈ gts, 0 < ∑ i, (d i : ℝ) * r i) := by
  obtain ⟨q, hq_eq, hq_gt⟩ := exists_rat_solution_of_linearOrderedAddCommGroup eqs gts hx
  exact ⟨fun i ↦ (q i : ℝ),
    fun c hc ↦ by rw [cast_rat_sum, hq_eq c hc, Rat.cast_zero],
    fun d hd ↦ by rw [cast_rat_sum, ← Rat.cast_zero]; exact Rat.cast_lt.mpr (hq_gt d hd)⟩

/-- Unit-normalized rational Fourier–Motzkin elimination supporting `= 0`, `0 ≤`, and `0 <`. -/
theorem exists_rat_unit_solution_le_of_linearOrderedAddCommGroup {m : ℕ}
    (eqs ges gts : List (Fin (m + 1) → ℤ))
    (hx : ∃ x : Fin (m + 1) → G, 0 < x 0 ∧ (∀ c ∈ eqs, ∑ i, c i • x i = 0) ∧
      (∀ b ∈ ges, 0 ≤ ∑ i, b i • x i) ∧ (∀ d ∈ gts, 0 < ∑ i, d i • x i)) :
    ∃ q : Fin (m + 1) → ℚ, q 0 = 1 ∧ (∀ c ∈ eqs, ∑ i, (c i : ℚ) * q i = 0) ∧
      (∀ b ∈ ges, 0 ≤ ∑ i, (b i : ℚ) * q i) ∧ (∀ d ∈ gts, 0 < ∑ i, (d i : ℚ) * q i) := by
  classical
  let e0 : Fin (m + 1) → ℤ := fun i ↦ if i = 0 then 1 else 0
  obtain ⟨x, hx0, heqs, hges, hgts⟩ := hx
  obtain ⟨q, hq_eq, hq_gt⟩ := exists_rat_solution_of_linearOrderedAddCommGroup
    (eqs ++ ges.filter (fun b ↦ decide (∑ i, b i • x i = 0)))
    (e0 :: (gts ++ ges.filter (fun b ↦ decide (0 < ∑ i, b i • x i))))
    ⟨x, fun c hc ↦ (mem_append.mp hc).elim (heqs c)
        (fun h ↦ of_decide_eq_true (mem_filter.mp h).2),
      fun d hd ↦ (mem_cons.mp hd).elim (fun h ↦ by subst h; simpa [e0] using hx0)
        (fun h ↦ (mem_append.mp h).elim (hgts d) (fun h ↦ of_decide_eq_true (mem_filter.mp h).2))⟩
  have hq0 : 0 < q 0 := by simpa [e0] using hq_gt e0 mem_cons_self
  have hdiv (c : Fin (m + 1) → ℤ) :
      ∑ i, (c i : ℚ) * (q i / q 0) = (∑ i, (c i : ℚ) * q i) / q 0 := by
    rw [rat_sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
  refine ⟨fun i ↦ q i / q 0, div_self hq0.ne',
    fun c hc ↦ by rw [hdiv, hq_eq c (mem_append_left _ hc), zero_div], fun b hb ↦ ?_,
    fun d hd ↦ by rw [hdiv]; exact div_pos (hq_gt d (mem_cons_of_mem _ (mem_append_left _ hd))) hq0⟩
  rcases eq_or_lt_of_le (hges b hb) with heq | hlt
  · rw [hdiv, hq_eq b (mem_append_right _ (mem_filter.mpr ⟨hb, decide_eq_true heq.symm⟩)), zero_div]
  · rw [hdiv]
    exact (div_pos (hq_gt b (mem_cons_of_mem _ (mem_append_right _
      (mem_filter.mpr ⟨hb, decide_eq_true hlt⟩)))) hq0).le

/-- Unit-normalized rational Fourier–Motzkin elimination (`q 0 = 1` from `0 < x 0`). -/
theorem exists_rat_unit_solution_of_linearOrderedAddCommGroup {m : ℕ}
    (eqs gts : List (Fin (m + 1) → ℤ))
    (hx : ∃ x : Fin (m + 1) → G,
      0 < x 0 ∧ (∀ c ∈ eqs, ∑ i, c i • x i = 0) ∧ (∀ d ∈ gts, 0 < ∑ i, d i • x i)) :
    ∃ q : Fin (m + 1) → ℚ, q 0 = 1 ∧ (∀ c ∈ eqs, ∑ i, (c i : ℚ) * q i = 0) ∧
      (∀ d ∈ gts, 0 < ∑ i, (d i : ℚ) * q i) := by
  obtain ⟨x, hx0, heqs, hgts⟩ := hx
  obtain ⟨q, hq0, hq_eq, _, hq_gt⟩ := exists_rat_unit_solution_le_of_linearOrderedAddCommGroup
    eqs [] gts ⟨x, hx0, heqs, by simp, hgts⟩
  exact ⟨q, hq0, hq_eq, hq_gt⟩

/-- Unit-normalized real Fourier–Motzkin elimination (`r 0 = 1` from `0 < x 0`). -/
theorem exists_real_unit_solution_of_linearOrderedAddCommGroup {m : ℕ}
    (eqs gts : List (Fin (m + 1) → ℤ))
    (hx : ∃ x : Fin (m + 1) → G,
      0 < x 0 ∧ (∀ c ∈ eqs, ∑ i, c i • x i = 0) ∧ (∀ d ∈ gts, 0 < ∑ i, d i • x i)) :
    ∃ r : Fin (m + 1) → ℝ, r 0 = 1 ∧ (∀ c ∈ eqs, ∑ i, (c i : ℝ) * r i = 0) ∧
      (∀ d ∈ gts, 0 < ∑ i, (d i : ℝ) * r i) := by
  obtain ⟨q, hq0, hq_eq, hq_gt⟩ := exists_rat_unit_solution_of_linearOrderedAddCommGroup eqs gts hx
  exact ⟨fun i ↦ (q i : ℝ), by dsimp only; rw [hq0, Rat.cast_one],
    fun c hc ↦ by rw [cast_rat_sum, hq_eq c hc, Rat.cast_zero],
    fun d hd ↦ by rw [cast_rat_sum, ← Rat.cast_zero]; exact Rat.cast_lt.mpr (hq_gt d hd)⟩

/-- Witness: `x₀ - 2 x₁ = 0`, `x₁ > 0` solved by `(2, 1) : Fin 2 → ℤ` gives `(1, 1/2)`. -/
theorem exists_rat_solution_witness :
    ∃ q : Fin 2 → ℚ, q 0 = 1 ∧ q 0 - 2 * q 1 = 0 ∧ 0 < q 1 := by
  let c : Fin 2 → ℤ := ![1, -2]; let d : Fin 2 → ℤ := ![0, 1]
  obtain ⟨q, hq0, hq_eq, hq_gt⟩ :=
    exists_rat_unit_solution_of_linearOrderedAddCommGroup (G := ℤ) (m := 1) [c] [d]
      ⟨(![2, 1] : Fin 2 → ℤ), by decide, fun _ h ↦ by rw [mem_singleton.mp h]; decide,
        fun _ h ↦ by rw [mem_singleton.mp h]; decide⟩
  have h1 := hq_eq c mem_cons_self; have h2 := hq_gt d mem_cons_self
  rw [Fin.sum_univ_succ, Fin.sum_univ_one] at h1 h2
  exact ⟨q, hq0, by norm_num [c] at h1; linarith, by norm_num [d] at h2; exact h2⟩

end FourierMotzkin
end Order

/-! ### Section 2: Unit-Interval Bridges, Universe Lifting, and Universal Group Chains -/

section MVAlgebraBridges

/-- Nonnegativity fact `0 ≤ (1 : ℝ)` for standard real unit-interval MV-algebras. -/
instance MVAlgebra.instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Nonnegativity fact `0 ≤ (1 : ℚ)` for standard rational unit-interval MV-algebras. -/
instance MVAlgebra.instFactZeroLeOneRat : Fact ((0 : ℚ) ≤ 1) := ⟨zero_le_one⟩

namespace UnitIntervalPseudoMV
open MVAlgebra
variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]

/-- Canonical Chang `MVAlgebra` structure on `UnitIntervalPseudoMV G u` for an abelian
$\ell$-group `G`, definitionally sharing operations with `instPseudoMVAlgebraFact`. -/
instance instMVAlgebra : MVAlgebra (UnitIntervalPseudoMV G u) :=
  PseudoMVAlgebra.toMVAlgebraOfAddComm (UnitIntervalPseudoMV G u) fun _ _ ↦
    ext (by rw [val_add, val_add, add_comm])

@[simp, grind =] lemma val_mvZero : (mvZero : UnitIntervalPseudoMV G u).val = 0 := rfl

@[simp, grind =] lemma val_mvOne : (mvOne : UnitIntervalPseudoMV G u).val = u := sub_zero u

@[simp, grind =] lemma val_mvNeg (x : UnitIntervalPseudoMV G u) : (mvNeg x).val = u - x.val := rfl

@[simp, grind =] lemma val_mvAdd (x y : UnitIntervalPseudoMV G u) :
    (mvAdd x y).val = (x.val + y.val) ⊓ u := rfl

/-- Canonical MV-homomorphism `UnitIntervalPseudoMV G u → Set.Icc (0 : G) u`. -/
def iccMVHom : MVHom (UnitIntervalPseudoMV G u) (Set.Icc (0 : G) u) :=
  ⟨iccEquiv, Subtype.ext rfl, fun _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩

/-- Inverse MV-homomorphism `Set.Icc (0 : G) u → UnitIntervalPseudoMV G u`. -/
def ofIccMVHom : MVHom (Set.Icc (0 : G) u) (UnitIntervalPseudoMV G u) :=
  ⟨iccEquiv.symm, ext rfl, fun _ ↦ ext rfl, fun _ _ ↦ ext rfl⟩

lemma iccMVHom_def : ⇑(iccMVHom (G := G) (u := u)) = iccEquiv := rfl

lemma ofIccMVHom_def : ⇑(ofIccMVHom (G := G) (u := u)) = iccEquiv.symm := rfl

@[simp, grind =] lemma iccMVHom_apply (x : UnitIntervalPseudoMV G u) :
    iccMVHom x = iccEquiv x := rfl

@[simp, grind =] lemma ofIccMVHom_apply (x : Set.Icc (0 : G) u) :
    ofIccMVHom x = iccEquiv.symm x := rfl
end UnitIntervalPseudoMV

namespace ULift
open MVAlgebra
universe u v
variable {A : Type v} [MVAlgebra A]

/-- Lift a Chang `MVAlgebra` structure across `ULift.{u}`. -/
instance instMVAlgebra : MVAlgebra (ULift.{u} A) where
  mvAdd x y := ULift.up (mvAdd x.down y.down)
  mvNeg x := ULift.up (mvNeg x.down)
  mvZero := ULift.up mvZero
  mvAdd_assoc x y z := congrArg ULift.up (mvAdd_assoc x.down y.down z.down)
  mvAdd_comm x y := congrArg ULift.up (mvAdd_comm x.down y.down)
  mvAdd_zero x := congrArg ULift.up (mvAdd_zero x.down)
  mvNeg_neg x := congrArg ULift.up (mvNeg_neg x.down)
  mvAdd_neg_zero x := congrArg ULift.up (mvAdd_neg_zero x.down)
  lukasiewicz x y := congrArg ULift.up (lukasiewicz x.down y.down)

variable (A) in
/-- Canonical `MVHom` embedding `A → ULift.{u} A`. -/
def mvHomUp : MVHom A (ULift.{u} A) := ⟨ULift.up, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (A) in
/-- Canonical `MVHom` projection `ULift.{u} A → A`. -/
def mvHomDown : MVHom (ULift.{u} A) A := ⟨ULift.down, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma mvHomUp_def : ⇑(mvHomUp.{u} A) = ULift.up := rfl

lemma mvHomDown_def : ⇑(mvHomDown.{u} A) = ULift.down := rfl

@[simp, grind =] lemma mvHomUp_apply (x : A) : mvHomUp.{u} A x = ULift.up x := rfl

@[simp, grind =] lemma mvHomDown_apply (x : ULift.{u} A) : mvHomDown.{u} A x = x.down := rfl

/-- `ULift.{u} A` is an MV-chain if and only if `A` is an MV-chain. -/
theorem isMVChain_iff : IsMVChain (ULift.{u} A) ↔ IsMVChain A := by
  rw [MVAlgebra.isMVChain_iff, MVAlgebra.isMVChain_iff]
  exact and_congr Equiv.ulift.nontrivial_congr
    ⟨fun h x y ↦ (h (ULift.up x) (ULift.up y)).imp (congrArg ULift.down) (congrArg ULift.down),
     fun h x y ↦ (h x.down y.down).imp (congrArg ULift.up) (congrArg ULift.up)⟩
end ULift

namespace PseudoMVAlgebra.UniversalGroup
variable {M : Type*} [PseudoMVAlgebra M]

/-- If addition on `M` is commutative, then addition on `UniversalGroup M` is commutative. -/
theorem add_comm_of_add_comm (hcomm : ∀ x y : M, x + y = y + x) :
    ∀ g h : UniversalGroup M, g + h = h + g :=
  (UnitIntervalPseudoMV.add_comm_iff (isStrongOrderUnit_universalUnit M)).mpr fun x y ↦ by
    let ev := universalUnitIntervalEquiv M
    rw [← ev.apply_symm_apply x, ← ev.apply_symm_apply y, ← map_add, hcomm, map_add]

/-- If `M` is a pseudo MV-chain, then `UniversalGroup M` is nontrivial and totally ordered. -/
theorem nontrivial_and_total_of_isPseudoMVChain (hchain : IsPseudoMVChain M) :
    Nontrivial (UniversalGroup M) ∧ Std.Total (α := UniversalGroup M) (· ≤ ·) := by
  let ev := universalUnitIntervalEquiv M
  refine (UnitIntervalPseudoMV.nontrivial_and_total_iff_isPseudoMVChain
    (isStrongOrderUnit_universalUnit M)).mpr ?_
  rw [isPseudoMVChain_iff]
  exact ⟨fun h10 ↦ hchain.one_ne_zero
      (EquivLike.injective ev (by rw [map_one, map_zero]; exact h10)),
    fun x y ↦ (hchain.le_total (ev.symm x) (ev.symm y)).imp
      (fun hle ↦ by simpa using ev.toOrderIso.monotone hle)
      (fun hle ↦ by simpa using ev.toOrderIso.monotone hle)⟩

/-- Upgrade `UniversalGroup M` to an `AddCommGroup` when addition on `M` is commutative. -/
@[instance_reducible]
noncomputable def toAddCommGroup (hcomm : ∀ x y : M, x + y = y + x) :
    AddCommGroup (UniversalGroup M) :=
  { toAddGroup := inferInstance, add_comm := add_comm_of_add_comm hcomm }

/-- Upgrade `UniversalGroup M` to a `LinearOrder` when `M` is a pseudo MV-chain. -/
@[instance_reducible]
noncomputable def toLinearOrder (hchain : IsPseudoMVChain M) : LinearOrder (UniversalGroup M) :=
  @Lattice.toLinearOrder (UniversalGroup M) inferInstance (Classical.decEq _)
    (Classical.decRel _) (Classical.decRel _) (nontrivial_and_total_of_isPseudoMVChain hchain).2

/-- Equip `UniversalGroup M` with `IsOrderedAddMonoid` for `toAddCommGroup`/`toLinearOrder`. -/
theorem toIsOrderedAddMonoid (hcomm : ∀ x y : M, x + y = y + x) (hchain : IsPseudoMVChain M) :
    @IsOrderedAddMonoid (UniversalGroup M)
      (toAddCommGroup hcomm).toAddCommMonoid (toLinearOrder hchain).toPreorder :=
  @IsOrderedAddMonoid.mk (UniversalGroup M) (toAddCommGroup hcomm).toAddCommMonoid
    (toLinearOrder hchain).toPreorder
    (fun _ _ h c ↦ (inferInstance : AddRightMono (UniversalGroup M)).elim c h)
    (fun _ _ h c ↦ (inferInstance : AddLeftMono (UniversalGroup M)).elim c h)

/-- In a pseudo MV-chain `M`, the strong order unit `universalUnit M` is strictly positive. -/
theorem universalUnit_pos_of_isPseudoMVChain (hchain : IsPseudoMVChain M) :
    0 < universalUnit M := by
  have : Nontrivial (UniversalGroup M) := (nontrivial_and_total_of_isPseudoMVChain hchain).1
  exact (isStrongOrderUnit_universalUnit M).pos
end PseudoMVAlgebra.UniversalGroup

namespace MVAlgebra
open PseudoMVAlgebra UniversalGroup
universe u

/-- Viewing an `MVAlgebra A` as a `PseudoMVAlgebra` preserves the chain property. -/
theorem isPseudoMVChain_toPseudoMVAlgebra_iff (A : Type*) [MVAlgebra A] :
    @IsPseudoMVChain A (toPseudoMVAlgebra A) ↔ IsMVChain A := by
  let : PseudoMVAlgebra A := toPseudoMVAlgebra A
  rw [isPseudoMVChain_iff_nontrivial_and_le_total, isMVChain_iff]
  refine and_congr Iff.rfl (forall₂_congr fun x y ↦ ?_)
  have hle (a b : A) : a ≤ b ↔ mvLe a b := by rw [le_iff_pNegL_add_eq_one, mvLe_def]; rfl
  rw [hle x y, hle y x]

/-- Every MV-chain `A : Type u` is isomorphic to `UnitIntervalPseudoMV G u` for a nontrivial
totally ordered abelian group `(G, u)` in `Type u` with `0 < u`. -/
theorem exists_totalAddCommGroup_unitIntervalEquiv {A : Type u} [MVAlgebra A]
    (hchain : IsMVChain A) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (u : G) (_ : Fact (0 ≤ u)), 0 < u ∧
      ∃ e : A ≃ UnitIntervalPseudoMV G u, e mvZero = mvZero ∧
        (∀ x : A, e (mvNeg x) = mvNeg (e x)) ∧ (∀ x y : A, e (mvAdd x y) = mvAdd (e x) (e y)) := by
  let : PseudoMVAlgebra A := toPseudoMVAlgebra A
  have hpc : IsPseudoMVChain A := (isPseudoMVChain_toPseudoMVAlgebra_iff A).mpr hchain
  have hu : 0 < universalUnit A := universalUnit_pos_of_isPseudoMVChain hpc
  let ev := universalUnitIntervalEquiv A
  exact ⟨UniversalGroup A, toAddCommGroup mvAdd_comm, toLinearOrder hpc,
    toIsOrderedAddMonoid mvAdd_comm hpc, universalUnit A, ⟨hu.le⟩, hu, ev.toEquiv,
    map_zero ev, fun x ↦ ev.map_pNegL' x, fun x y ↦ map_add ev x y⟩

/-- Companion version of `exists_totalAddCommGroup_unitIntervalEquiv` targeting `Set.Icc 0 u`. -/
theorem exists_totalAddCommGroup_iccEquiv {A : Type u} [MVAlgebra A] (hchain : IsMVChain A) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (u : G) (_ : Fact (0 ≤ u)), 0 < u ∧
      ∃ e : A ≃ Set.Icc (0 : G) u, e mvZero = mvZero ∧
        (∀ x : A, e (mvNeg x) = mvNeg (e x)) ∧ (∀ x y : A, e (mvAdd x y) = mvAdd (e x) (e y)) := by
  obtain ⟨G, iA, iL, iO, u, hf, hu, e, h0, hneg, hadd⟩ :=
    exists_totalAddCommGroup_unitIntervalEquiv hchain
  let : AddCommGroup G := iA; let : LinearOrder G := iL; let : IsOrderedAddMonoid G := iO
  let : Fact (0 ≤ u) := hf
  exact ⟨G, iA, iL, iO, u, hf, hu, e.trans UnitIntervalPseudoMV.iccEquiv,
    by rw [Equiv.trans_apply, h0]; exact MVHom.map_mvZero UnitIntervalPseudoMV.iccMVHom,
    fun x ↦ by rw [Equiv.trans_apply, hneg]; exact MVHom.map_mvNeg UnitIntervalPseudoMV.iccMVHom _,
    fun x y ↦ by
      rw [Equiv.trans_apply, hadd]; exact MVHom.map_mvAdd UnitIntervalPseudoMV.iccMVHom _ _⟩
end MVAlgebra
end MVAlgebraBridges

/-! ### Section 3: Syntactic `MVTerm` and Evaluation API -/

/-- First-order term syntax for Chang MV-algebras over a variable type `V`. -/
inductive MVTerm (V : Type*) where
  /-- Variable `v : V`. -/
  | var (v : V) : MVTerm V
  /-- Additive identity constant `0`. -/
  | zero : MVTerm V
  /-- Unary Łukasiewicz negation `¬ t`. -/
  | neg (t : MVTerm V) : MVTerm V
  /-- Binary truncated Łukasiewicz disjunction `t₁ ⊕ t₂`. -/
  | add (t₁ t₂ : MVTerm V) : MVTerm V
  deriving DecidableEq

namespace MVTerm
section SyntaxAndEval
open MVAlgebra
variable {V W U A : Type*} [MVAlgebra A]

/-- Derived top constant term `1 := ¬ 0`. -/
def one : MVTerm V := .neg .zero

lemma one_def : (one : MVTerm V) = .neg .zero := rfl

/-- Evaluate an `MVTerm V` in an `MVAlgebra A` under a variable assignment `v : V → A`. -/
def eval (v : V → A) : MVTerm V → A
  | .var x => v x | .zero => mvZero
  | .neg t => mvNeg (t.eval v) | .add t₁ t₂ => mvAdd (t₁.eval v) (t₂.eval v)

/-- Definitional recursion formula for `MVTerm.eval`. -/
theorem eval_def (v : V → A) (t : MVTerm V) :
    t.eval v = MVTerm.rec v mvZero (fun _ acc ↦ mvNeg acc)
      (fun _ _ acc₁ acc₂ ↦ mvAdd acc₁ acc₂) t := by
  induction t with
  | var _ | zero => rfl | neg _ ih => exact congrArg _ ih
  | add _ _ i₁ i₂ => exact congrArg₂ mvAdd i₁ i₂

@[simp, grind =] theorem eval_var (v : V → A) (x : V) : (var x).eval v = v x := rfl

@[simp, grind =] theorem eval_zero (v : V → A) : (zero : MVTerm V).eval v = mvZero := rfl

@[simp, grind =] theorem eval_neg (v : V → A) (t : MVTerm V) : (neg t).eval v = mvNeg (t.eval v) :=
  rfl

@[simp, grind =] theorem eval_add (v : V → A) (t₁ t₂ : MVTerm V) :
    (add t₁ t₂).eval v = mvAdd (t₁.eval v) (t₂.eval v) := rfl

@[simp, grind =] theorem eval_one (v : V → A) : (one : MVTerm V).eval v = mvOne := rfl

/-- Rename variables in an `MVTerm V` along `f : V → W`. -/
def map (f : V → W) : MVTerm V → MVTerm W
  | .var x => .var (f x) | .zero => .zero
  | .neg t => .neg (t.map f) | .add t₁ t₂ => .add (t₁.map f) (t₂.map f)

@[simp, grind =] theorem map_var (f : V → W) (x : V) : (var x).map f = .var (f x) := rfl

@[simp, grind =] theorem map_zero (f : V → W) : (zero : MVTerm V).map f = .zero := rfl

@[simp, grind =] theorem map_neg (f : V → W) (t : MVTerm V) : (neg t).map f = .neg (t.map f) := rfl

@[simp, grind =] theorem map_add (f : V → W) (t₁ t₂ : MVTerm V) :
    (add t₁ t₂).map f = .add (t₁.map f) (t₂.map f) := rfl

@[simp, grind =] theorem map_id (t : MVTerm V) : t.map id = t := by
  induction t with | var _ | zero => rfl | neg _ ih => simp [ih] | add _ _ i₁ i₂ => simp [i₁, i₂]

/-- Functoriality of `MVTerm.map` under composition. -/
theorem map_comp (g : W → U) (f : V → W) (t : MVTerm V) : t.map (g ∘ f) = (t.map f).map g := by
  induction t with | var _ | zero => rfl | neg _ ih => simp [ih] | add _ _ i₁ i₂ => simp [i₁, i₂]

/-- Naturality of term evaluation under variable renaming. -/
@[simp, grind =] theorem eval_map (f : V → W) (v : W → A) (t : MVTerm V) :
    (t.map f).eval v = t.eval (v ∘ f) := by
  induction t with | var _ | zero => rfl | neg _ ih => simp [ih] | add _ _ i₁ i₂ => simp [i₁, i₂]

/-- Simultaneous term substitution along `σ : V → MVTerm W`. -/
def bind (σ : V → MVTerm W) : MVTerm V → MVTerm W
  | .var x => σ x | .zero => .zero
  | .neg t => .neg (t.bind σ) | .add t₁ t₂ => .add (t₁.bind σ) (t₂.bind σ)

@[simp, grind =] theorem bind_var (σ : V → MVTerm W) (x : V) : (var x).bind σ = σ x := rfl

@[simp, grind =] theorem bind_zero (σ : V → MVTerm W) : (zero : MVTerm V).bind σ = .zero := rfl

@[simp, grind =] theorem bind_neg (σ : V → MVTerm W) (t : MVTerm V) :
    (neg t).bind σ = .neg (t.bind σ) := rfl

@[simp, grind =] theorem bind_add (σ : V → MVTerm W) (t₁ t₂ : MVTerm V) :
    (add t₁ t₂).bind σ = .add (t₁.bind σ) (t₂.bind σ) := rfl

/-- Evaluation of `t.bind σ` equals evaluating `t` at `fun x ↦ (σ x).eval v`. -/
@[simp, grind =] theorem eval_bind (σ : V → MVTerm W) (v : W → A) (t : MVTerm V) :
    (t.bind σ).eval v = t.eval (fun x ↦ (σ x).eval v) := by
  induction t with | var _ | zero => rfl | neg _ ih => simp [ih] | add _ _ i₁ i₂ => simp [i₁, i₂]

end SyntaxAndEval
end MVTerm

/-- Every `MVHom` commutes with `MVTerm.eval`. -/
@[simp, grind =]
theorem MVHom.map_eval {V A B : Type*} [MVAlgebra A] [MVAlgebra B] (f : MVHom A B)
    (v : V → A) (t : MVTerm V) : f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var _ => rfl | zero => exact f.map_mvZero
  | neg _ ih => rw [MVTerm.eval_neg, f.map_mvNeg, ih, MVTerm.eval_neg]
  | add _ _ i₁ i₂ => rw [MVTerm.eval_add, f.map_mvAdd, i₁, i₂, MVTerm.eval_add]

/-! ### Section 4: Chang's Equational Standard Completeness Theorem -/

namespace MVTerm
section PiecewiseLinearCone
open List (mem_cons mem_cons_self mem_cons_of_mem mem_append mem_append_left mem_append_right
  mem_dedup mem_ofFn)

private def vars {V : Type*} : MVTerm V → List V
  | .var x => [x] | .zero => [] | .neg t => vars t | .add t₁ t₂ => vars t₁ ++ vars t₂

private def basisVec {m : ℕ} (k : Fin m) : Fin m → ℤ := fun i ↦ if i = k then 1 else 0

private lemma sum_basisVec {G : Type*} [AddCommGroup G] {m : ℕ} (k : Fin m) (x : Fin m → G) :
    ∑ i : Fin m, basisVec k i • x i = x k := by simp [basisVec]

private lemma sum_add {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (a + b) i • x i = ∑ i, a i • x i + ∑ i, b i • x i := by
  simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

private lemma sum_sub {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (a - b) i • x i = ∑ i, a i • x i - ∑ i, b i • x i := by
  have h (i : Fin m) : (a - b) i • x i = a i • x i - b i • x i := by
    rw [Pi.sub_apply, sub_zsmul]; abel
  simp_rw [h, Finset.sum_sub_distrib]

private lemma exists_linear_cone_of_eval {V G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (vs : List V) (v : V → Set.Icc (0 : G) u)
    (r : MVTerm V) (hr : ∀ a ∈ vars r, a ∈ vs) :
    let x : Fin (vs.length + 1) → G := Fin.cons u fun i ↦ (v (vs.get i)).val
    ∃ (c : Fin (vs.length + 1) → ℤ) (ges gts : List (Fin (vs.length + 1) → ℤ)),
      ∑ i, c i • x i = (r.eval v).val ∧
      (∀ b ∈ ges, 0 ≤ ∑ i, b i • x i) ∧ (∀ d ∈ gts, 0 < ∑ i, d i • x i) ∧
      ∀ (q : Fin (vs.length + 1) → ℚ) (w : V → Set.Icc (0 : ℚ) 1),
        q 0 = 1 → (∀ i : Fin vs.length, (w (vs.get i)).val = q i.succ) →
        (∀ b ∈ ges, 0 ≤ ∑ i, b i • q i) → (∀ d ∈ gts, 0 < ∑ i, d i • q i) →
        (r.eval w).val = ∑ i, c i • q i := by
  intro x
  induction r with
  | var a =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hr a (by simp [vars]))
    exact ⟨basisVec i.succ, [], [], by rw [sum_basisVec]; exact congrArg (fun a ↦ (v a).val) hi,
      by simp, by simp, fun q w _ hw _ _ ↦ by rw [sum_basisVec, eval_var, ← hi, hw i]⟩
  | zero => exact ⟨0, [], [], by simp, by simp, by simp, fun _ _ _ _ _ _ ↦ by simp⟩
  | neg a ih =>
    obtain ⟨ca, gea, gta, hca, hgea, hgta, hqa⟩ := ih hr
    exact ⟨basisVec 0 - ca, gea, gta, by rw [sum_sub, sum_basisVec, hca]; simp [x],
      hgea, hgta, fun q w hq0 hw hge hgt ↦ by
        rw [sum_sub, sum_basisVec, hq0, eval_neg, coe_mvNeg_icc, hqa q w hq0 hw hge hgt]⟩
  | add a b iha ihb =>
    obtain ⟨ca, gea, gta, hca, hgea, hgta, hqa⟩ := iha fun _ hz ↦ hr _ (mem_append_left _ hz)
    obtain ⟨cb, geb, gtb, hcb, hgeb, hgtb, hqb⟩ := ihb fun _ hz ↦ hr _ (mem_append_right _ hz)
    by_cases hle : (a.eval v).val + (b.eval v).val ≤ u
    · refine ⟨ca + cb, (basisVec 0 - ca - cb) :: (gea ++ geb), gta ++ gtb,
        by rw [sum_add, hca, hcb, eval_add, coe_mvAdd_icc, inf_eq_left.mpr hle],
        fun d hd ↦ (mem_cons.mp hd).elim
          (fun h ↦ by subst h; rw [sum_sub, sum_sub, sum_basisVec, hca, hcb, sub_sub]
                      exact sub_nonneg.mpr hle)
          (fun h ↦ (mem_append.mp h).elim (hgea d) (hgeb d)),
        fun d hd ↦ (mem_append.mp hd).elim (hgta d) (hgtb d), fun q w hq0 hw hge hgt ↦ ?_⟩
      have hwa := hqa q w hq0 hw (fun d hd ↦ hge d (mem_cons_of_mem _ (mem_append_left _ hd)))
        (fun d hd ↦ hgt d (mem_append_left _ hd))
      have hwb := hqb q w hq0 hw (fun d hd ↦ hge d (mem_cons_of_mem _ (mem_append_right _ hd)))
        (fun d hd ↦ hgt d (mem_append_right _ hd))
      have hsum_le : (a.eval w).val + (b.eval w).val ≤ 1 := by
        have hb := hge _ mem_cons_self
        rw [sum_sub, sum_sub, sum_basisVec, hq0, ← hwa, ← hwb] at hb; linarith
      rw [eval_add, coe_mvAdd_icc, inf_eq_left.mpr hsum_le, sum_add, hwa, hwb]
    · have hlt : u < (a.eval v).val + (b.eval v).val := lt_of_not_ge hle
      refine ⟨basisVec 0, gea ++ geb, (ca + cb - basisVec 0) :: (gta ++ gtb),
        by rw [sum_basisVec, eval_add, coe_mvAdd_icc, inf_eq_right.mpr hlt.le]; rfl,
        fun d hd ↦ (mem_append.mp hd).elim (hgea d) (hgeb d),
        fun d hd ↦ (mem_cons.mp hd).elim
          (fun h ↦ by subst h; rw [sum_sub, sum_add, sum_basisVec, hca, hcb]; exact sub_pos.mpr hlt)
          (fun h ↦ (mem_append.mp h).elim (hgta d) (hgtb d)), fun q w hq0 hw hge hgt ↦ ?_⟩
      have hwa := hqa q w hq0 hw (fun d hd ↦ hge d (mem_append_left _ hd))
        (fun d hd ↦ hgt d (mem_cons_of_mem _ (mem_append_left _ hd)))
      have hwb := hqb q w hq0 hw (fun d hd ↦ hge d (mem_append_right _ hd))
        (fun d hd ↦ hgt d (mem_cons_of_mem _ (mem_append_right _ hd)))
      have hsum_ge : 1 ≤ (a.eval w).val + (b.eval w).val := by
        have hb := hgt _ mem_cons_self
        rw [sum_sub, sum_add, sum_basisVec, hq0, ← hwa, ← hwb] at hb; linarith
      rw [eval_add, coe_mvAdd_icc, inf_eq_right.mpr hsum_ge, sum_basisVec, hq0]

private lemma exists_rat_icc_ne_of_orderedGroup_ne {V G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (hu : 0 < u)
    {t s : MVTerm V} {v : V → Set.Icc (0 : G) u} (hne : t.eval v ≠ s.eval v) :
    ∃ w : V → Set.Icc (0 : ℚ) 1, t.eval w ≠ s.eval w := by
  classical
  let vs : List V := (vars t ++ vars s).dedup
  have hnd : vs.Nodup := List.nodup_dedup _
  obtain ⟨ct, get, gtt, hct, hget, hgtt, hqt⟩ :=
    exists_linear_cone_of_eval vs v t fun _ ha ↦ mem_dedup.mpr (mem_append_left _ ha)
  obtain ⟨cs, ges_, gts_, hcs, hges_, hgts_, hqs⟩ :=
    exists_linear_cone_of_eval vs v s fun _ ha ↦ mem_dedup.mpr (mem_append_right _ ha)
  let x : Fin (vs.length + 1) → G := Fin.cons u fun i ↦ (v (vs.get i)).val
  have hne_val : (t.eval v).val ≠ (s.eval v).val := fun h ↦ hne (Subtype.ext h)
  let sep := if (s.eval v).val < (t.eval v).val then ct - cs else cs - ct
  let bndLo := List.ofFn (fun i : Fin vs.length ↦ basisVec i.succ)
  let bndHi := List.ofFn (fun i : Fin vs.length ↦ basisVec 0 - basisVec i.succ)
  obtain ⟨q, hq0, _, hq_ge, hq_gt⟩ :=
    Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup
      [] (bndLo ++ bndHi ++ get ++ ges_) (sep :: (gtt ++ gts_))
      ⟨x, hu, by simp, fun b hb ↦ by
          simp only [mem_append] at hb; rcases hb with ((h | h) | h) | h
          · obtain ⟨_, rfl⟩ := mem_ofFn.mp h; rw [sum_basisVec]; exact (v _).property.1
          · obtain ⟨_, rfl⟩ := mem_ofFn.mp h
            rw [sum_sub, sum_basisVec, sum_basisVec]; exact sub_nonneg.mpr (v _).property.2
          · exact hget b h
          · exact hges_ b h,
        fun d hd ↦ (mem_cons.mp hd).elim (fun h ↦ by
          subst h; dsimp only [sep]; split_ifs with hlt
          · rw [sum_sub, hct, hcs]; exact sub_pos.mpr hlt
          · rw [sum_sub, hct, hcs]
            exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne_val))
          (fun h ↦ (mem_append.mp h).elim (hgtt d) (hgts_ d))⟩
  simp_rw [← zsmul_eq_mul] at hq_ge hq_gt
  have hlo (i : Fin vs.length) : 0 ≤ q i.succ := by
    simpa only [sum_basisVec] using hq_ge (basisVec i.succ) (by simp [bndLo, mem_ofFn])
  have hhi (i : Fin vs.length) : q i.succ ≤ 1 := by
    have h := hq_ge (basisVec 0 - basisVec i.succ) (by simp [bndHi, mem_ofFn])
    rw [sum_sub, sum_basisVec, sum_basisVec, hq0] at h; linarith
  let w : V → Set.Icc (0 : ℚ) 1 := fun a ↦
    if h : ∃ i : Fin vs.length, vs.get i = a then ⟨q (Classical.choose h).succ, hlo _, hhi _⟩
    else MVAlgebra.mvZero
  have hw (i : Fin vs.length) : (w (vs.get i)).val = q i.succ := by
    have hex : ∃ j : Fin vs.length, vs.get j = vs.get i := ⟨i, rfl⟩
    dsimp only [w]; simp only [hex, ↓reduceDIte]
    rw [hnd.get_inj_iff.mp (Classical.choose_spec hex)]
  have hwt := hqt q w hq0 hw (fun b hb ↦ hq_ge b (by simp [hb]))
    (fun d hd ↦ hq_gt d (mem_cons_of_mem _ (mem_append_left _ hd)))
  have hws := hqs q w hq0 hw (fun b hb ↦ hq_ge b (by simp [hb]))
    (fun d hd ↦ hq_gt d (mem_cons_of_mem _ (mem_append_right _ hd)))
  refine ⟨w, fun heq ↦ ?_⟩
  have hcoe : (t.eval w).val = (s.eval w).val := congrArg Subtype.val heq
  rw [hwt, hws] at hcoe
  have hsep := hq_gt sep mem_cons_self; dsimp only [sep] at hsep
  split_ifs at hsep <;> (rw [sum_sub] at hsep; linarith)

end PiecewiseLinearCone

section CompletenessTheorems
open UnitIntervalPseudoMV PseudoMVAlgebra
universe u

private def ratIccToRealIcc : MVHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1) where
  toFun x := ⟨(x.val : ℝ), by exact_mod_cast x.property.1, by exact_mod_cast x.property.2⟩
  map_mvZero' := Subtype.ext (by simp)
  map_mvNeg' _ := Subtype.ext (by simp)
  map_mvAdd' x y := Subtype.ext (by
    change ((((x.val + y.val) ⊓ 1 : ℚ) : ℝ)) = ((x.val : ℝ) + (y.val : ℝ)) ⊓ 1; simp [Rat.cast_min])

private lemma isMVChain_realIcc : MVAlgebra.IsMVChain (Set.Icc (0 : ℝ) 1) := by
  rw [MVAlgebra.isMVChain_iff]
  exact ⟨⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    fun x y ↦ by rw [mvLe_icc_iff, mvLe_icc_iff]; exact le_total x y⟩

private lemma forall_eval_eq_iff_unitInterval {V G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (t s : MVTerm V) :
    (∀ v : V → Set.Icc (0 : G) u, t.eval v = s.eval v) ↔
      (∀ v : V → UnitIntervalPseudoMV G u, t.eval v = s.eval v) :=
  ⟨fun h v ↦ by
    have h' := congrArg ofIccMVHom (h (iccMVHom ∘ v))
    rwa [← MVHom.map_eval, ← MVHom.map_eval, MVHom.map_eval, MVHom.map_eval] at h',
   fun h v ↦ by
    have h' := congrArg iccMVHom (h (ofIccMVHom ∘ v))
    rwa [← MVHom.map_eval, ← MVHom.map_eval, MVHom.map_eval, MVHom.map_eval] at h'⟩

/-- **Chang's Equational Standard Completeness Theorem** (6-way `List.TFAE`, universe-polymorphic
in `Type u`): an MV-algebra equation `t = s` over any variable type `V` holds in all MV-algebras
in `Type u` iff it holds in all MV-chains in `Type u`, iff it holds in `Set.Icc (0 : ℝ) 1`,
iff it holds in `UnitIntervalPseudoMV ℝ (1 : ℝ)`, iff it holds in `Set.Icc (0 : ℚ) 1`,
iff it holds in `UnitIntervalPseudoMV ℚ (1 : ℚ)`. -/
theorem eval_eq_tfae {V : Type*} (t s : MVTerm V) :
    List.TFAE
      [∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v,
       ∀ (A : Type u) [MVAlgebra A], MVAlgebra.IsMVChain A → ∀ (v : V → A), t.eval v = s.eval v,
       ∀ v : V → Set.Icc (0 : ℝ) 1, t.eval v = s.eval v,
       ∀ v : V → UnitIntervalPseudoMV ℝ (1 : ℝ), t.eval v = s.eval v,
       ∀ v : V → Set.Icc (0 : ℚ) 1, t.eval v = s.eval v,
       ∀ v : V → UnitIntervalPseudoMV ℚ (1 : ℚ), t.eval v = s.eval v] := by
  tfae_have 1 → 2 := fun h A _ _ v ↦ h A v
  tfae_have 2 → 3 := fun h v ↦ by
    have hd := congrArg (ULift.mvHomDown (Set.Icc (0 : ℝ) 1))
      (h (ULift.{u} (Set.Icc (0 : ℝ) 1)) (ULift.isMVChain_iff.mpr isMVChain_realIcc)
        (ULift.mvHomUp (Set.Icc (0 : ℝ) 1) ∘ v))
    rwa [MVHom.map_eval, MVHom.map_eval] at hd
  tfae_have 3 ↔ 4 := forall_eval_eq_iff_unitInterval t s
  tfae_have 3 → 5 := fun h v ↦ Subtype.ext (Rat.cast_injective (congrArg Subtype.val
    (by rw [MVHom.map_eval, MVHom.map_eval]; exact h (ratIccToRealIcc ∘ v) :
      ratIccToRealIcc (t.eval v) = ratIccToRealIcc (s.eval v))))
  tfae_have 5 ↔ 6 := forall_eval_eq_iff_unitInterval t s
  tfae_have 5 → 1 := by
    intro hQ A _ v; by_contra hne
    let : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    have hinj : Function.Injective (primeNormalQuotientPi A) :=
      (primeNormalQuotientPi A).injective_iff_ker_eq_bot.mpr
        (by rw [ker_primeNormalQuotientPi]; exact MVAlgebra.isRepresentablePseudoMV A)
    have hnot : ¬ ∀ P : {P : PseudoMVIdeal A // P.IsPrime ∧ P.IsNormal},
        P.val.quotientMk (t.eval v) = P.val.quotientMk (s.eval v) :=
            fun hall ↦ hne (hinj (funext hall))
    push Not at hnot; obtain ⟨P, hP_ne⟩ := hnot
    have hcommC : ∀ x y : P.val.Quotient, x + y = y + x := fun x y ↦ by
      obtain ⟨a, rfl⟩ := P.val.quotientMk_surjective x
      obtain ⟨b, rfl⟩ := P.val.quotientMk_surjective y
      rw [← P.val.quotientMk_add, ← P.val.quotientMk_add]
      exact congrArg P.val.quotientMk (MVAlgebra.mvAdd_comm a b)
    let instC : MVAlgebra P.val.Quotient := toMVAlgebraOfAddComm P.val.Quotient hcommC
    have hchainC : @MVAlgebra.IsMVChain P.val.Quotient instC := by
      have hpc := isPseudoMVChain_primeNormalQuotient P; rw [MVAlgebra.isMVChain_iff]
      exact ⟨hpc.nontrivial, fun x y ↦ (hpc.le_total x y).imp
        (le_iff_pNegL_add_eq_one x y).mp (le_iff_pNegL_add_eq_one y x).mp⟩
    let qHom : @MVHom A P.val.Quotient _ instC :=
        ⟨P.val.quotientMk, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hneC : @eval V P.val.Quotient instC (qHom ∘ v) t ≠
        @eval V P.val.Quotient instC (qHom ∘ v) s := by
      rwa [← @MVHom.map_eval V A P.val.Quotient _ instC qHom v t,
        ← @MVHom.map_eval V A P.val.Quotient _ instC qHom v s]
    obtain ⟨G, iA, iL, iO, u, hf, hu, e, h0, hneg, hadd⟩ :=
      @MVAlgebra.exists_totalAddCommGroup_iccEquiv P.val.Quotient instC hchainC
    let : AddCommGroup G := iA; let : LinearOrder G := iL; let : IsOrderedAddMonoid G := iO
    let : Fact (0 ≤ u) := hf
    let eHom : @MVHom P.val.Quotient (Set.Icc (0 : G) u) instC _ := ⟨e, h0, hneg, hadd⟩
    have hneG : t.eval (eHom ∘ qHom ∘ v) ≠ s.eval (eHom ∘ qHom ∘ v) := fun heq ↦ hneC <|
      e.injective (by
        rwa [← @MVHom.map_eval V P.val.Quotient (Set.Icc (0 : G) u) instC _ eHom (qHom ∘ v) t,
          ← @MVHom.map_eval V P.val.Quotient (Set.Icc (0 : G) u) instC _ eHom (qHom ∘ v) s] at heq)
    obtain ⟨w, hw⟩ := exists_rat_icc_ne_of_orderedGroup_ne hu hneG; exact hw (hQ w)
  tfae_finish

/-- An equation holds in all MV-algebras in `Type u` iff it holds in all MV-chains in `Type u`. -/
theorem forall_eval_eq_iff_chains {V : Type*} (t s : MVTerm V) :
    (∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v) ↔
      (∀ (A : Type u) [MVAlgebra A], MVAlgebra.IsMVChain A → ∀ (v : V → A),
        t.eval v = s.eval v) := (eval_eq_tfae.{u} t s).out 1 2

/-- **Chang's Equational Standard Completeness Theorem** (`Set.Icc (0 : ℝ) 1` form). -/
theorem forall_eval_eq_iff_realUnitInterval {V : Type*} (t s : MVTerm V) :
    (∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v) ↔
      (∀ v : V → Set.Icc (0 : ℝ) 1, t.eval v = s.eval v) := (eval_eq_tfae.{u} t s).out 1 3

/-- **Chang's Equational Standard Completeness Theorem** (`UnitIntervalPseudoMV ℝ 1` form). -/
theorem forall_eval_eq_iff_realUnitIntervalPseudoMV {V : Type*} (t s : MVTerm V) :
    (∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v) ↔
      (∀ v : V → UnitIntervalPseudoMV ℝ (1 : ℝ), t.eval v = s.eval v) :=
  (eval_eq_tfae.{u} t s).out 1 4

/-- **Chang's Equational Standard Completeness Theorem** (`Set.Icc (0 : ℚ) 1` form). -/
theorem forall_eval_eq_iff_ratUnitInterval {V : Type*} (t s : MVTerm V) :
    (∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v) ↔
      (∀ v : V → Set.Icc (0 : ℚ) 1, t.eval v = s.eval v) := (eval_eq_tfae.{u} t s).out 1 5

/-- **Chang's Equational Standard Completeness Theorem** (`UnitIntervalPseudoMV ℚ 1` form). -/
theorem forall_eval_eq_iff_ratUnitIntervalPseudoMV {V : Type*} (t s : MVTerm V) :
    (∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v) ↔
      (∀ v : V → UnitIntervalPseudoMV ℚ (1 : ℚ), t.eval v = s.eval v) :=
  (eval_eq_tfae.{u} t s).out 1 6

/-! ### Section 5: Positive and Negative Nontrivial Witnesses -/

/-- Positive witness: `x ⊕ ¬x = 1` holds identically in every MV-algebra in `Type u`. -/
theorem forall_eval_add_neg_eq_one :
    ∀ (A : Type u) [MVAlgebra A] (v : ℕ → A),
      (MVTerm.add (.var 0) (.neg (.var 0))).eval v = (MVTerm.one : MVTerm ℕ).eval v := by
  rw [forall_eval_eq_iff_realUnitInterval.{u}]
  intro v; apply Subtype.ext
  change ((v 0 : ℝ) + (1 - (v 0 : ℝ))) ⊓ 1 = 1 - 0; rw [add_sub_cancel, min_self, sub_zero]

/-- Negative witness: `x ⊕ x = x` fails on `Set.Icc (0 : ℝ) 1` at `x = 1 / 2`. -/
theorem not_forall_eval_add_self_eq_var :
    ¬ (∀ (A : Type u) [MVAlgebra A] (v : ℕ → A),
      (MVTerm.add (.var 0) (.var 0)).eval v = (MVTerm.var 0).eval v) := by
  rw [forall_eval_eq_iff_realUnitInterval.{u}]; push Not
  refine ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩, fun h ↦ ?_⟩
  have hval := congrArg Subtype.val h
  change ((1 / 2 : ℝ) + 1 / 2) ⊓ 1 = 1 / 2 at hval; norm_num at hval

end CompletenessTheorems
end MVTerm
