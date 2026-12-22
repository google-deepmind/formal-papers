module

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs
public import Mathlib.Basic.Real.Basic

import PaperLib.Topology.BorsukUlam.OctahedralTucker
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gale's Hemisphere Lemma, Schrijver's Chromatic Number Theorem, and Lovász's Theorem

This module proves Gale's alternating moment-curve hemisphere lemma, Schrijver's chromatic number
theorem for `SimpleGraph.schrijverGraph` and `SimpleGraph.subsetSchrijverGraph`, and Lovász's
Kneser theorem for `SimpleGraph.kneserGraph`, unconditionally under standard Lean axioms:

1. **Gale's Alternating Moment-Curve Hemisphere Lemma**: For `1 ≤ k`, every open linear
   hemisphere `{i : Fin (d + 2 * k) | 0 < ∑ j, x j * galeMomentVec d i.1 j}` defined by a
   nonzero vector `x : Fin (d + 1) → ℝ` contains a cyclically stable `k`-subset of
   `Fin (d + 2 * k)` (`exists_cyclicallyStable_in_open_hemisphere`).
2. **Upper Bounds**: Explicit greedy `(n - 2 * k + 2)`-colorings for `kneserGraph (Fin n) k` and
   `schrijverGraph n k` when `1 ≤ k` and `2 * k ≤ n` (`SimpleGraph.colorable_kneserGraph_fin`,
   `SimpleGraph.chromaticNumber_kneserGraph_le`).
3. **Borsuk–Ulam Lower Bound & Exact Chromatic Numbers**: Combining Gale's lemma with the
   classical Euclidean Borsuk–Ulam coincidence theorem (`exists_antipodal_eq_of_continuous_sphere`)
   shows `¬ (schrijverGraph n k).Colorable (n - 2 * k + 1)`
   (`SimpleGraph.not_colorable_schrijverGraph`), yielding exact chromatic numbers `n - 2 * k + 2`
   for `schrijverGraph n k`, `subsetSchrijverGraph X k`, `kneserGraph (Fin n) k`, and
   `kneserGraph V k` over any finite type `V` (`SimpleGraph.chromaticNumber_schrijverGraph`,
   `SimpleGraph.chromaticNumber_subsetSchrijverGraph`, `SimpleGraph.chromaticNumber_kneserGraph`),
   together with monochromatic-edge guarantees and boundary/guard witnesses.

## Main declarations

- **Gale's Lemma**: `galeMomentVec`, `galeMomentVec_def`, `galeMomentVec_apply`,
  `exists_cyclicallyStable_in_open_hemisphere`.
- **Colorings & Chromatic Numbers**: `SimpleGraph.colorable_kneserGraph_fin`,
  `SimpleGraph.colorable_kneserGraph`, `SimpleGraph.chromaticNumber_kneserGraph_le`,
  `SimpleGraph.colorable_schrijverGraph`, `SimpleGraph.chromaticNumber_schrijverGraph_le`,
  `SimpleGraph.not_colorable_schrijverGraph`, `SimpleGraph.chromaticNumber_schrijverGraph`,
  `SimpleGraph.chromaticNumber_subsetSchrijverGraph`,
  `SimpleGraph.chromaticNumber_kneserGraph_fin`, `SimpleGraph.chromaticNumber_kneserGraph`,
  `SimpleGraph.exists_monochromatic_edge_schrijverGraph`,
  `SimpleGraph.exists_monochromatic_edge_subsetSchrijverGraph`,
  `SimpleGraph.exists_monochromatic_edge_kneserGraph`.
- **Boundary & Guard Witnesses**: `SimpleGraph.chromaticNumber_schrijverGraph_zero`,
  `SimpleGraph.chromaticNumber_kneserGraph_zero`, `SimpleGraph.chromaticNumber_schrijverGraph_one`,
  `SimpleGraph.chromaticNumber_schrijverGraph_of_lt_two_mul`,
  `SimpleGraph.chromaticNumber_schrijverGraph_five_two`,
  `SimpleGraph.chromaticNumber_kneserGraph_fin_five_two`,
  `SimpleGraph.chromaticNumber_schrijverGraph_four_zero_guard`,
  `SimpleGraph.chromaticNumber_schrijverGraph_three_two_guard`.

## References

* John T. Griesmer, *Bohr topology and difference sets for some abelian groups*,
  arXiv:1608.01014 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Gale's Alternating Moment-Curve Hemisphere Lemma -/

section GaleHemisphere

/-- The `i`-th alternating moment-curve vector `(-1)^i (1, i, i^2, ..., i^d) ∈ ℝ^(d + 1)`. -/
def galeMomentVec (d i : ℕ) : Fin (d + 1) → ℝ :=
  fun j : Fin (d + 1) ↦ (-1 : ℝ) ^ i * (i : ℝ) ^ (j : ℕ)

/-- Definitional unfolding of `galeMomentVec`. -/
theorem galeMomentVec_def (d i : ℕ) :
    galeMomentVec d i = fun j : Fin (d + 1) ↦ (-1 : ℝ) ^ i * (i : ℝ) ^ (j : ℕ) := rfl

@[simp, grind =]
theorem galeMomentVec_apply (d i : ℕ) (j : Fin (d + 1)) :
    galeMomentVec d i j = (-1 : ℝ) ^ i * (i : ℝ) ^ (j : ℕ) := rfl

private lemma val_le_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) (a : Fin m) :
    a.val ≤ (e a).val := by
  obtain ⟨v, hv⟩ := a
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hv' : v < m := Nat.lt_of_succ_lt hv
    have hlt : (⟨v, hv'⟩ : Fin m) < ⟨v + 1, hv⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self v)
    have helt : (e ⟨v, hv'⟩).val < (e ⟨v + 1, hv⟩).val := e.lt_iff_lt.mpr hlt
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hv') helt)

private lemma orderEmb_val_add_le {m n : ℕ} (e : Fin m ↪o Fin n) (a : Fin m) :
    (e a).val + (m - 1 - a.val) ≤ n - 1 := by
  obtain ⟨v, hv⟩ := a
  have haux : ∀ r : ℕ, ∀ v : ℕ, (hv : v < m) → m - 1 - v = r →
      (e ⟨v, hv⟩).val + r ≤ n - 1 := by
    intro r
    induction r with
    | zero =>
      intro v hv _
      have hlt : (e ⟨v, hv⟩).val < n := (e ⟨v, hv⟩).isLt
      omega
    | succ r ih =>
      intro v hv hr
      have hv1 : v + 1 < m := by omega
      have hlt : (⟨v, hv⟩ : Fin m) < ⟨v + 1, hv1⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self v)
      have helt : (e ⟨v, hv⟩).val < (e ⟨v + 1, hv1⟩).val := e.lt_iff_lt.mpr hlt
      have hih := ih (v + 1) hv1 (by omega)
      omega
  exact haux (m - 1 - v) v hv rfl

private lemma map_orderEmb_mem_cyclicallyStableFinsets {m n k : ℕ} (hm : 2 ≤ m)
    (e : Fin m ↪o Fin n) {B : Finset (Fin m)} (hB : B ∈ Finset.cyclicallyStableFinsets m k) :
    B.map e.toEmbedding ∈ Finset.cyclicallyStableFinsets n k := by
  rw [Finset.mem_cyclicallyStableFinsets] at hB ⊢
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding e.toEmbedding
  have hn : 2 ≤ n := hm.trans hmn
  refine ⟨by simp [hB.1], ?_⟩
  rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hm] at hB
  rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn]
  refine ⟨Finset.isLinearlyStable_iff.mpr fun i hi ⟨hi0, hi1⟩ ↦ ?_, fun ⟨h0, hlast⟩ ↦ ?_⟩
  · obtain ⟨a, haB, haeq⟩ := Finset.mem_map.mp hi0
    obtain ⟨b, hbB, hbeq⟩ := Finset.mem_map.mp hi1
    simp only [RelEmbedding.coe_toEmbedding] at haeq hbeq
    have ha1 : (e a).val = i := Fin.val_eq_of_eq haeq
    have hb1 : (e b).val = i + 1 := Fin.val_eq_of_eq hbeq
    have hab : a < b := e.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
    have hab1 : a.val < b.val := hab
    have hsucc : b.val = a.val + 1 := by
      by_contra hne
      have hlt : a.val + 1 < b.val := by omega
      let c : Fin m := ⟨a.val + 1, by omega⟩
      have hc_val : c.val = a.val + 1 := rfl
      have hac : (e a).val < (e c).val := e.lt_iff_lt.mpr (Fin.lt_def.mpr (by omega))
      have hcb : (e c).val < (e b).val := e.lt_iff_lt.mpr (Fin.lt_def.mpr (by omega))
      omega
    have ha_mem : (⟨a.val, by omega⟩ : Fin m) ∈ B := by
      rwa [Fin.eta]
    have hb_mem : (⟨a.val + 1, by omega⟩ : Fin m) ∈ B := by
      rwa [show (⟨a.val + 1, by omega⟩ : Fin m) = b from Fin.ext hsucc.symm]
    exact Finset.isLinearlyStable_iff.mp hB.2.1 a.val (by omega) ⟨ha_mem, hb_mem⟩
  · obtain ⟨a, haB, haeq⟩ := Finset.mem_map.mp h0
    obtain ⟨b, hbB, hbeq⟩ := Finset.mem_map.mp hlast
    simp only [RelEmbedding.coe_toEmbedding] at haeq hbeq
    have ha0 : a.val = 0 := by
      have hle := val_le_orderEmb e a
      have he0 : (e a).val = 0 := Fin.val_eq_of_eq haeq
      omega
    have hblast : b.val = m - 1 := by
      have hle := orderEmb_val_add_le e b
      have he1 : (e b).val = n - 1 := Fin.val_eq_of_eq hbeq
      have hbm : b.val < m := b.isLt
      omega
    have ha_mem : (⟨0, by omega⟩ : Fin m) ∈ B := by
      rwa [show (⟨0, by omega⟩ : Fin m) = a from Fin.ext ha0.symm]
    have hb_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ B := by
      rwa [show (⟨m - 1, by omega⟩ : Fin m) = b from Fin.ext hblast.symm]
    exact hB.2.2 ⟨ha_mem, hb_mem⟩

private lemma exists_cyclicallyStable_of_const_sign {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {f : Fin n → ℝ} (hf : (∀ i, 0 < f i) ∨ (∀ i, f i < 0)) :
    ∃ A ∈ Finset.cyclicallyStableFinsets n k, ∀ i ∈ A, 0 < (-1 : ℝ) ^ i.val * f i := by
  have hn2 : 2 ≤ n := by omega
  rcases hf with hpos | hneg
  · let emb : Fin k ↪ Fin n := ⟨fun j ↦ ⟨2 * j.val, by omega⟩, fun a b hab ↦
      Fin.ext (by have h := Fin.val_eq_of_eq hab; dsimp at h; omega)⟩
    refine ⟨Finset.univ.map emb, Finset.mem_cyclicallyStableFinsets.mpr ⟨by simp, ?_⟩, ?_⟩
    · rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn2]
      refine ⟨Finset.isLinearlyStable_iff.mpr fun i hi ⟨hi0, hi1⟩ ↦ ?_, fun ⟨_, hlast⟩ ↦ ?_⟩
      · obtain ⟨a, _, haeq⟩ := Finset.mem_map.mp hi0
        obtain ⟨b, _, hbeq⟩ := Finset.mem_map.mp hi1
        have h1 : 2 * a.val = i := Fin.val_eq_of_eq haeq
        have h2 : 2 * b.val = i + 1 := Fin.val_eq_of_eq hbeq
        omega
      · obtain ⟨a, _, haeq⟩ := Finset.mem_map.mp hlast
        have h1 : 2 * a.val = n - 1 := Fin.val_eq_of_eq haeq
        have ha : a.val < k := a.isLt
        omega
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      change 0 < (-1 : ℝ) ^ (2 * j.val) * f (emb j)
      rw [pow_mul, neg_one_sq, one_pow, one_mul]
      exact hpos (emb j)
  · let emb : Fin k ↪ Fin n := ⟨fun j ↦ ⟨2 * j.val + 1, by omega⟩, fun a b hab ↦
      Fin.ext (by have h := Fin.val_eq_of_eq hab; dsimp at h; omega)⟩
    refine ⟨Finset.univ.map emb, Finset.mem_cyclicallyStableFinsets.mpr ⟨by simp, ?_⟩, ?_⟩
    · rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn2]
      refine ⟨Finset.isLinearlyStable_iff.mpr fun i hi ⟨hi0, hi1⟩ ↦ ?_, fun ⟨h0, _⟩ ↦ ?_⟩
      · obtain ⟨a, _, haeq⟩ := Finset.mem_map.mp hi0
        obtain ⟨b, _, hbeq⟩ := Finset.mem_map.mp hi1
        have h1 : 2 * a.val + 1 = i := Fin.val_eq_of_eq haeq
        have h2 : 2 * b.val + 1 = i + 1 := Fin.val_eq_of_eq hbeq
        omega
      · obtain ⟨a, _, haeq⟩ := Finset.mem_map.mp h0
        have h1 : 2 * a.val + 1 = 0 := Fin.val_eq_of_eq haeq
        omega
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      change 0 < (-1 : ℝ) ^ (2 * j.val + 1) * f (emb j)
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_pos]
      exact hneg (emb j)

private lemma forall_pos_of_pos_of_no_root_Icc {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ}
    (ht : StrictMono t) {P : Polynomial ℝ} (h0 : 0 < P.eval (t ⟨0, hn⟩))
    (hno : ¬ ∃ r ∈ Set.Icc (t ⟨0, hn⟩) (t ⟨n - 1, by omega⟩), P.IsRoot r) :
    ∀ i : Fin n, 0 < P.eval (t i) := by
  intro i
  by_contra! hle
  have hi_mem : t i ∈ Set.Icc (t ⟨0, hn⟩) (t ⟨n - 1, by omega⟩) :=
    ⟨ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
     ht.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))⟩
  have hne0 : P.eval (t i) ≠ 0 := fun hr ↦ hno ⟨t i, hi_mem, hr⟩
  have hlt : P.eval (t i) < 0 := lt_of_le_of_ne hle hne0
  have h0i : t ⟨0, hn⟩ ≤ t i := ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' h0i P.continuous.continuousOn
    ⟨hlt.le, h0.le⟩
  exact hno ⟨r, ⟨hrIcc.1, hrIcc.2.trans hi_mem.2⟩, hr0⟩

private lemma exists_cyclicallyStable_alternating_poly {d k : ℕ} (hk : 1 ≤ k) :
    ∀ {t : Fin (d + 2 * k) → ℝ}, StrictMono t →
      ∀ {P : Polynomial ℝ}, P ≠ 0 → P.natDegree ≤ d →
        ∃ A ∈ Finset.cyclicallyStableFinsets (d + 2 * k) k,
          ∀ i ∈ A, 0 < (-1 : ℝ) ^ i.val * P.eval (t i) := by
  induction d with
  | zero =>
    intro t _ P hP0 hPdeg
    have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hPdeg
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [hPC, hc, map_zero])
    refine exists_cyclicallyStable_of_const_sign hk (by omega) ?_
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · exact Or.inr fun i ↦ by rw [hPC, Polynomial.eval_C]; exact hneg
    · exact Or.inl fun i ↦ by rw [hPC, Polynomial.eval_C]; exact hpos
  | succ d ih =>
    intro t ht P hP0 hPdeg
    have hn1 : 1 ≤ d + 1 + 2 * k := by omega
    have hn2 : 2 ≤ d + 1 + 2 * k := by omega
    by_cases hroot : ∃ r ∈ Set.Icc (t ⟨0, hn1⟩) (t ⟨d + 1 + 2 * k - 1, by omega⟩), P.IsRoot r
    · obtain ⟨r, ⟨hr0, _⟩, hr⟩ := hroot
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hXsub0 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP0)
      have hdeg_eq : P.natDegree = 1 + Q.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul hXsub0 hQ0, Polynomial.natDegree_X_sub_C]
      have hQdeg : (-Q).natDegree ≤ d := by
        rw [Polynomial.natDegree_neg]
        omega
      let S : Finset (Fin (d + 1 + 2 * k)) := Finset.univ.filter (fun i ↦ t i ≤ r)
      have hS_ne : S.Nonempty := ⟨⟨0, hn1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
      let m : Fin (d + 1 + 2 * k) := S.max' hS_ne
      have hm_mem : t m ≤ r := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
      let g : Fin (d + 2 * k) → Fin (d + 1 + 2 * k) :=
        fun j ↦ if j.val < m.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      have hg_strict : StrictMono g := by
        intro a b hab
        have hab1 : a.val < b.val := hab
        dsimp [g]
        split_ifs with ha hb hb <;> simp only [Fin.mk_lt_mk] <;> omega
      let e : Fin (d + 2 * k) ↪o Fin (d + 1 + 2 * k) :=
        ⟨⟨g, hg_strict.injective⟩, hg_strict.le_iff_le⟩
      obtain ⟨B, hB, hBpos⟩ := ih (ht.comp e.strictMono) (neg_ne_zero.mpr hQ0) hQdeg
      refine ⟨B.map e.toEmbedding,
        map_orderEmb_mem_cyclicallyStableFinsets (by omega) e hB, fun i hi ↦ ?_⟩
      obtain ⟨j, hjB, rfl⟩ := Finset.mem_map.mp hi
      change 0 < (-1 : ℝ) ^ (e j).val * P.eval (t (e j))
      have hjQ : 0 < (-1 : ℝ) ^ j.val * (-Q).eval (t (e j)) := hBpos j hjB
      have hPeval : P.eval (t (e j)) = (t (e j) - r) * Q.eval (t (e j)) := by
        simp [hPQ]
      by_cases hj : j.val < m.val
      · have hej_val : (e j).val = j.val := by dsimp [e, g]; simp [hj]
        have hej_lt_m : e j < m := Fin.lt_def.mpr (by rw [hej_val]; exact hj)
        have hlt_r : t (e j) < r := lt_of_lt_of_le (ht hej_lt_m) hm_mem
        rw [hej_val, hPeval]
        have hmul : (-1 : ℝ) ^ j.val * ((t (e j) - r) * Q.eval (t (e j))) =
            (r - t (e j)) * ((-1 : ℝ) ^ j.val * (-Q).eval (t (e j))) := by
          simp only [Polynomial.eval_neg]
          ring
        rw [hmul]
        exact mul_pos (sub_pos.mpr hlt_r) hjQ
      · have hej_val : (e j).val = j.val + 1 := by dsimp [e, g]; simp [hj]
        have hm_lt_ej : m < e j := Fin.lt_def.mpr (by rw [hej_val]; omega)
        have hr_lt : r < t (e j) := by
          by_contra! hle
          have hmem : e j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          exact not_le_of_gt hm_lt_ej (S.le_max' (e j) hmem)
        rw [hej_val, hPeval]
        have hmul : (-1 : ℝ) ^ (j.val + 1) * ((t (e j) - r) * Q.eval (t (e j))) =
            (t (e j) - r) * ((-1 : ℝ) ^ j.val * (-Q).eval (t (e j))) := by
          simp only [Polynomial.eval_neg, pow_succ]
          ring
        rw [hmul]
        exact mul_pos (sub_pos.mpr hr_lt) hjQ
    · have h0ne : P.eval (t ⟨0, hn1⟩) ≠ 0 := fun hr ↦
        hroot ⟨t ⟨0, hn1⟩, ⟨le_rfl, ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩, hr⟩
      refine exists_cyclicallyStable_of_const_sign hk (by omega) ?_
      rcases lt_or_gt_of_ne h0ne with h0neg | h0pos
      · refine Or.inr fun i ↦ ?_
        have hno_neg : ¬ ∃ r ∈ Set.Icc (t ⟨0, hn1⟩) (t ⟨d + 1 + 2 * k - 1, by omega⟩),
            (-P).IsRoot r := by
          rintro ⟨r, hrIcc, hr⟩
          exact hroot ⟨r, hrIcc, by simpa using hr⟩
        have hpos := forall_pos_of_pos_of_no_root_Icc hn1 ht
          (by simpa using h0neg) hno_neg i
        simpa using hpos
      · exact Or.inl (forall_pos_of_pos_of_no_root_Icc hn1 ht h0pos hroot)

/-- **Gale's alternating moment-curve hemisphere lemma**: for `1 ≤ k` and any nonzero vector
`x : Fin (d + 1) → ℝ`, the open hemisphere
`{i : Fin (d + 2 * k) | 0 < ∑ j, x j * galeMomentVec d i.1 j}` contains a cyclically stable
`k`-subset of `Fin (d + 2 * k)`. -/
theorem exists_cyclicallyStable_in_open_hemisphere {d k : ℕ} (hk : 1 ≤ k)
    {x : Fin (d + 1) → ℝ} (hx : x ≠ 0) :
    ∃ A ∈ Finset.cyclicallyStableFinsets (d + 2 * k) k,
      ∀ i ∈ A, 0 < ∑ j : Fin (d + 1), x j * galeMomentVec d i.val j := by
  let P : Polynomial ℝ := ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (x j)
  have hP0 : P ≠ 0 := by
    intro hP
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have hcoeff : P.coeff (j : ℕ) = x j := by
      dsimp [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [Fin.val_ne_of_ne hbj]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
    rw [hP, Polynomial.coeff_zero] at hcoeff
    exact hj hcoeff.symm
  have hPdeg : P.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le (x j)).trans (Nat.lt_succ_iff.mp j.isLt)
  let t : Fin (d + 2 * k) → ℝ := fun i ↦ (i.val : ℝ)
  have ht : StrictMono t := Nat.strictMono_cast.comp Fin.val_strictMono
  obtain ⟨A, hA, hApos⟩ := exists_cyclicallyStable_alternating_poly hk ht hP0 hPdeg
  refine ⟨A, hA, fun i hi ↦ ?_⟩
  have hsum : (-1 : ℝ) ^ i.val * P.eval (t i) =
      ∑ j : Fin (d + 1), x j * galeMomentVec d i.val j := by
    dsimp [P, t]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    ring
  rw [← hsum]
  exact hApos i hi

end GaleHemisphere

/-! ### 2. Schrijver's Chromatic Number Theorem and Lovász's Kneser Theorem -/

namespace SimpleGraph

section ChromaticBounds

private def kneserGreedyColoring (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph (Fin n) k).Coloring (Fin (n - 2 * k + 2)) :=
  Coloring.mk
    (fun A ↦ ⟨min (A.val.min' (Finset.card_pos.mp (by omega))).val (n - 2 * k + 1), by omega⟩)
    (fun {A B} hadj hcol ↦ by
      have hA_ne : A.val.Nonempty := Finset.card_pos.mp (by omega)
      have hB_ne : B.val.Nonempty := Finset.card_pos.mp (by omega)
      have hdisj : Disjoint A.val B.val := (kneserGraph_adj_iff_disjoint hk A B).mp hadj
      set mA := A.val.min' hA_ne
      set mB := B.val.min' hB_ne
      have hmin_eq : min mA.val (n - 2 * k + 1) = min mB.val (n - 2 * k + 1) := by
        simpa [Fin.ext_iff] using congrArg Fin.val hcol
      by_cases hmA : mA.val ≤ n - 2 * k
      · have h1 : min mA.val (n - 2 * k + 1) = mA.val := min_eq_left (by omega)
        have hmB : mB.val ≤ n - 2 * k := by omega
        have h2 : min mB.val (n - 2 * k + 1) = mB.val := min_eq_left (by omega)
        have heq : mA = mB := Fin.ext (by omega)
        have hmB_mem : mA ∈ B.val := heq ▸ Finset.min'_mem B.val hB_ne
        exact Finset.disjoint_left.mp hdisj (Finset.min'_mem A.val hA_ne) hmB_mem
      · have hmA_ge : n - 2 * k + 1 ≤ mA.val := by omega
        have h1 : min mA.val (n - 2 * k + 1) = n - 2 * k + 1 := min_eq_right hmA_ge
        have hmB_ge : n - 2 * k + 1 ≤ mB.val := by omega
        let T : Finset (Fin n) := Finset.univ.filter (fun x ↦ n - 2 * k + 1 ≤ x.val)
        have hsub : A.val ∪ B.val ⊆ T := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hx with hxA | hxB
          · have hxle : mA.val ≤ x.val := Finset.min'_le A.val x hxA
            omega
          · have hxle : mB.val ≤ x.val := Finset.min'_le B.val x hxB
            omega
        have hTcard : T.card ≤ 2 * k - 1 := by
          have hinj : Set.InjOn (fun x : Fin n ↦ x.val - (n - 2 * k + 1)) (T : Set (Fin n)) := by
            intro x hx y hy hxy
            dsimp only at hxy
            have hx' : n - 2 * k + 1 ≤ x.val := (Finset.mem_filter.mp hx).2
            have hy' : n - 2 * k + 1 ≤ y.val := (Finset.mem_filter.mp hy).2
            exact Fin.ext (by omega)
          have himg : ∀ x ∈ T, x.val - (n - 2 * k + 1) ∈ Finset.range (2 * k - 1) := by
            intro x hx
            have hx' : n - 2 * k + 1 ≤ x.val := (Finset.mem_filter.mp hx).2
            have hxn : x.val < n := x.isLt
            rw [Finset.mem_range]
            omega
          simpa using Finset.card_le_card_of_injOn _ himg hinj
        have hunion : (A.val ∪ B.val).card = 2 * k := by
          rw [Finset.card_union_of_disjoint hdisj, A.property, B.property, two_mul]
        have hle := (Finset.card_le_card hsub).trans hTcard
        omega)

/-- For `1 ≤ k` and `2 * k ≤ n`, `kneserGraph (Fin n) k` is `(n - 2 * k + 2)`-colorable. -/
theorem colorable_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph (Fin n) k).Colorable (n - 2 * k + 2) :=
  ⟨kneserGreedyColoring n k hk hn⟩

/-- For any finite type `V` and `1 ≤ k` with `2 * k ≤ Fintype.card V`, `kneserGraph V k` is
`(Fintype.card V - 2 * k + 2)`-colorable. -/
theorem colorable_kneserGraph {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hV : 2 * k ≤ Fintype.card V) :
    (kneserGraph V k).Colorable (Fintype.card V - 2 * k + 2) :=
  (colorable_congr (kneserGraphIso (Fintype.equivFin V) k)).mpr (colorable_kneserGraph_fin hk hV)

/-- Greedy upper bound: for `1 ≤ k` and `2 * k ≤ n`,
`(kneserGraph (Fin n) k).chromaticNumber ≤ (n - 2 * k + 2 : ℕ)`. -/
theorem chromaticNumber_kneserGraph_le {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph (Fin n) k).chromaticNumber ≤ (n - 2 * k + 2 : ℕ) :=
  (colorable_kneserGraph_fin hk hn).chromaticNumber_le

/-- For `1 ≤ k` and `2 * k ≤ n`, `schrijverGraph n k` is `(n - 2 * k + 2)`-colorable. -/
theorem colorable_schrijverGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (schrijverGraph n k).Colorable (n - 2 * k + 2) :=
  (colorable_kneserGraph_fin hk hn).of_hom (schrijverGraphEmbeddingKneser n k).toHom

/-- Greedy upper bound: for `1 ≤ k` and `2 * k ≤ n`,
`(schrijverGraph n k).chromaticNumber ≤ (n - 2 * k + 2 : ℕ)`. -/
theorem chromaticNumber_schrijverGraph_le {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (schrijverGraph n k).chromaticNumber ≤ (n - 2 * k + 2 : ℕ) :=
  (colorable_schrijverGraph hk hn).chromaticNumber_le

private lemma hemisphereWeight_pos_iff {d n : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1)))
    (A : Finset (Fin n)) :
    0 < (∏ i ∈ A, max 0 (∑ m : Fin (d + 1), y m * galeMomentVec d i.val m)) ↔
      ∀ i ∈ A, 0 < ∑ m : Fin (d + 1), y m * galeMomentVec d i.val m := by
  refine ⟨fun hprod i hi ↦ ?_,
    fun hpos ↦ Finset.prod_pos fun i hi ↦ lt_max_of_lt_right (hpos i hi)⟩
  by_contra! hle
  have hzero : (∏ j ∈ A, max 0 (∑ m : Fin (d + 1), y m * galeMomentVec d j.val m)) = 0 :=
    Finset.prod_eq_zero hi (max_eq_left hle)
  exact lt_irrefl 0 (hzero ▸ hprod)

private lemma disjoint_of_hemisphereWeight_pos {d n : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1)))
    {A B : Finset (Fin n)}
    (hA : 0 < ∏ i ∈ A, max 0 (∑ m : Fin (d + 1), y m * galeMomentVec d i.val m))
    (hB : 0 < ∏ i ∈ B, max 0 (∑ m : Fin (d + 1), (-y) m * galeMomentVec d i.val m)) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  have h1 := (hemisphereWeight_pos_iff y A).mp hA i hiA
  have h2 := (hemisphereWeight_pos_iff (-y) B).mp hB i hiB
  have hneg : (∑ m : Fin (d + 1), (-y) m * galeMomentVec d i.val m) =
      - ∑ m : Fin (d + 1), y m * galeMomentVec d i.val m := by
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- **Schrijver's lower bound**: for `1 ≤ k` and `2 * k ≤ n`, the Schrijver graph `S(n, k)` is not
`(n - 2 * k + 1)`-colorable. -/
theorem not_colorable_schrijverGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (schrijverGraph n k).Colorable (n - 2 * k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  rintro ⟨c⟩
  let w : EuclideanSpace ℝ (Fin (d + 1)) → Finset (Fin (d + 2 * k)) → ℝ :=
    fun y A ↦ ∏ i ∈ A, max 0 (∑ m : Fin (d + 1), y m * galeMomentVec d i.val m)
  have hw_nonneg : ∀ y A, 0 ≤ w y A :=
    fun y A ↦ Finset.prod_nonneg fun _ _ ↦ le_max_left _ _
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → (Fin d → ℝ) :=
    fun x j ↦ ∑ A ∈ Finset.univ.filter
      (fun A : Finset.cyclicallyStableFinsets (d + 2 * k) k ↦ c A = j.castSucc), w x.val A.val
  have hφ : Continuous φ := by
    refine continuous_pi_iff.mpr fun j ↦ continuous_finsetSum _ fun A _ ↦
      continuous_finsetProd _ fun i _ ↦ continuous_const.max (continuous_finsetSum _ fun m _ ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) m).comp
      continuous_subtypeVal).mul continuous_const
  obtain ⟨x, hxeq⟩ := exists_antipodal_eq_of_continuous_sphere (le_rfl : d ≤ d) hφ
  have hsphere : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx0 : x.val ≠ 0 := fun h ↦ by simp [h] at hsphere
  let vx : Fin (d + 1) → ℝ := fun m ↦ x.val m
  have hvx : vx ≠ 0 := fun h ↦ hx0 (PiLp.ext fun m ↦ congrFun h m)
  have hvnegx : -vx ≠ 0 := neg_ne_zero.mpr hvx
  by_cases hex : ∃ j : Fin d, 0 < φ x j
  · obtain ⟨j, hjx⟩ := hex
    have hjneg : 0 < φ (-x) j := (congrFun hxeq j) ▸ hjx
    have hA_ex : ∃ A ∈ Finset.univ.filter
        (fun A : Finset.cyclicallyStableFinsets (d + 2 * k) k ↦ c A = j.castSucc),
        0 < w x.val A.val := by
      by_contra! hle
      have hsum_le : φ x j ≤ 0 := Finset.sum_nonpos fun A hA ↦ hle A hA
      linarith
    have hB_ex : ∃ B ∈ Finset.univ.filter
        (fun B : Finset.cyclicallyStableFinsets (d + 2 * k) k ↦ c B = j.castSucc),
        0 < w (-x.val) B.val := by
      by_contra! hle
      have hsum_le : φ (-x) j ≤ 0 := Finset.sum_nonpos fun B hB ↦ hle B hB
      linarith
    obtain ⟨A, hA, hAw⟩ := hA_ex
    obtain ⟨B, hB, hBw⟩ := hB_ex
    have hcA : c A = j.castSucc := (Finset.mem_filter.mp hA).2
    have hcB : c B = j.castSucc := (Finset.mem_filter.mp hB).2
    have hdisj : Disjoint A.val B.val := disjoint_of_hemisphereWeight_pos x.val hAw hBw
    have hadj : (schrijverGraph (d + 2 * k) k).Adj A B :=
      (schrijverGraph_adj_iff_disjoint hk A B).mpr hdisj
    exact c.valid hadj (hcA.trans hcB.symm)
  · push Not at hex
    obtain ⟨A, hA, hApos⟩ := exists_cyclicallyStable_in_open_hemisphere hk hvx
    obtain ⟨B, hB, hBpos⟩ := exists_cyclicallyStable_in_open_hemisphere hk hvnegx
    let A' : Finset.cyclicallyStableFinsets (d + 2 * k) k := ⟨A, hA⟩
    let B' : Finset.cyclicallyStableFinsets (d + 2 * k) k := ⟨B, hB⟩
    have hAw : 0 < w x.val A'.val := (hemisphereWeight_pos_iff x.val A).mpr hApos
    have hBw : 0 < w (-x.val) B'.val := (hemisphereWeight_pos_iff (-x.val) B).mpr fun i hi ↦ by
      simpa [vx, PiLp.neg_apply, neg_mul] using hBpos i hi
    have hcA : c A' = Fin.last d := by
      cases hca : c A' using Fin.lastCases with
      | last => rfl
      | cast j =>
        have hmem : A' ∈ Finset.univ.filter
            (fun X : Finset.cyclicallyStableFinsets (d + 2 * k) k ↦ c X = j.castSucc) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩
        have hle : w x.val A'.val ≤ φ x j :=
          Finset.single_le_sum (fun X _ ↦ hw_nonneg x.val X.val) hmem
        have hj0 := hex j
        linarith
    have hcB : c B' = Fin.last d := by
      cases hcb : c B' using Fin.lastCases with
      | last => rfl
      | cast j =>
        have hmem : B' ∈ Finset.univ.filter
            (fun X : Finset.cyclicallyStableFinsets (d + 2 * k) k ↦ c X = j.castSucc) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩
        have hle : w (-x.val) B'.val ≤ φ (-x) j :=
          Finset.single_le_sum (fun X _ ↦ hw_nonneg (-x.val) X.val) hmem
        have hj0 : φ (-x) j ≤ 0 := (congrFun hxeq j) ▸ hex j
        linarith
    have hdisj : Disjoint A'.val B'.val := disjoint_of_hemisphereWeight_pos x.val hAw hBw
    have hadj : (schrijverGraph (d + 2 * k) k).Adj A' B' :=
      (schrijverGraph_adj_iff_disjoint hk A' B').mpr hdisj
    exact c.valid hadj (hcA.trans hcB.symm)

/-- **Schrijver's chromatic number theorem**: for `1 ≤ k` and `2 * k ≤ n`,
`(schrijverGraph n k).chromaticNumber = (n - 2 * k + 2 : ℕ)`. -/
theorem chromaticNumber_schrijverGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (schrijverGraph n k).chromaticNumber = (n - 2 * k + 2 : ℕ) := by
  have hcast : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    norm_cast
  rw [hcast, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_schrijverGraph hk hn, not_colorable_schrijverGraph hk hn⟩

/-- **Chromatic number of induced subset Schrijver graphs**: for any finite subset `X : Finset α`
in a linear order and `1 ≤ k` with `2 * k ≤ X.card`,
`(subsetSchrijverGraph X k).chromaticNumber = (X.card - 2 * k + 2 : ℕ)`. -/
theorem chromaticNumber_subsetSchrijverGraph {α : Type*} [LinearOrder α] (X : Finset α)
    {k : ℕ} (hk : 1 ≤ k) (hX : 2 * k ≤ X.card) :
    (subsetSchrijverGraph X k).chromaticNumber = (X.card - 2 * k + 2 : ℕ) := by
  rw [chromaticNumber_congr (subsetSchrijverGraphIso X k), chromaticNumber_schrijverGraph hk hX]

/-- **Lovász's Kneser theorem on `Fin n`**: for `1 ≤ k` and `2 * k ≤ n`,
`(kneserGraph (Fin n) k).chromaticNumber = (n - 2 * k + 2 : ℕ)`. -/
theorem chromaticNumber_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph (Fin n) k).chromaticNumber = (n - 2 * k + 2 : ℕ) := by
  refine le_antisymm (chromaticNumber_kneserGraph_le hk hn) ?_
  rw [← chromaticNumber_schrijverGraph hk hn]
  exact chromaticNumber_mono_of_hom (schrijverGraphEmbeddingKneser n k).toHom

/-- **Lovász's Kneser theorem**: for any finite type `V` and `1 ≤ k` with `2 * k ≤ Fintype.card V`,
`(kneserGraph V k).chromaticNumber = (Fintype.card V - 2 * k + 2 : ℕ)`. -/
theorem chromaticNumber_kneserGraph {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hV : 2 * k ≤ Fintype.card V) :
    (kneserGraph V k).chromaticNumber = (Fintype.card V - 2 * k + 2 : ℕ) := by
  rw [chromaticNumber_congr (kneserGraphIso (Fintype.equivFin V) k),
    chromaticNumber_kneserGraph_fin hk hV]

/-- Every `(n - 2 * k + 1)`-coloring of `schrijverGraph n k` (`1 ≤ k`, `2 * k ≤ n`) admits a
monochromatic edge. -/
theorem exists_monochromatic_edge_schrijverGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {α : Type*} [Fintype α] (hα : Fintype.card α ≤ n - 2 * k + 1)
    (c : Finset.cyclicallyStableFinsets n k → α) :
    ∃ A B : Finset.cyclicallyStableFinsets n k, (schrijverGraph n k).Adj A B ∧ c A = c B := by
  by_contra! hmono
  exact not_colorable_schrijverGraph hk hn
    ((Coloring.mk c fun hadj ↦ hmono _ _ hadj).colorable.mono hα)

/-- Every `(X.card - 2 * k + 1)`-coloring of `subsetSchrijverGraph X k`
(`1 ≤ k`, `2 * k ≤ X.card`) admits a monochromatic edge. -/
theorem exists_monochromatic_edge_subsetSchrijverGraph {β : Type*} [LinearOrder β] (X : Finset β)
    {k : ℕ} (hk : 1 ≤ k) (hX : 2 * k ≤ X.card) {α : Type*} [Fintype α]
    (hα : Fintype.card α ≤ X.card - 2 * k + 1) (c : Finset.cyclicallyStableSubsets X k → α) :
    ∃ A B : Finset.cyclicallyStableSubsets X k,
      (subsetSchrijverGraph X k).Adj A B ∧ c A = c B := by
  by_contra! hmono
  have hcol : (subsetSchrijverGraph X k).Colorable (X.card - 2 * k + 1) :=
    (Coloring.mk c fun hadj ↦ hmono _ _ hadj).colorable.mono hα
  exact not_colorable_schrijverGraph hk hX
    ((colorable_congr (subsetSchrijverGraphIso X k)).mp hcol)

/-- Every `(Fintype.card V - 2 * k + 1)`-coloring of `kneserGraph V k`
(`1 ≤ k`, `2 * k ≤ Fintype.card V`) admits a monochromatic edge. -/
theorem exists_monochromatic_edge_kneserGraph {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hV : 2 * k ≤ Fintype.card V) {α : Type*} [Fintype α]
    (hα : Fintype.card α ≤ Fintype.card V - 2 * k + 1)
    (c : {s : Finset V // s.card = k} → α) :
    ∃ s t : {s : Finset V // s.card = k}, (kneserGraph V k).Adj s t ∧ c s = c t := by
  by_contra! hmono
  have hcol : (kneserGraph V k).Colorable (Fintype.card V - 2 * k + 1) :=
    (Coloring.mk c fun hadj ↦ hmono _ _ hadj).colorable.mono hα
  have hlt : (kneserGraph V k).chromaticNumber < (Fintype.card V - 2 * k + 2 : ℕ) := by
    refine lt_of_le_of_lt hcol.chromaticNumber_le ?_
    norm_cast
    omega
  rw [chromaticNumber_kneserGraph hk hV] at hlt
  exact lt_irrefl _ hlt

end ChromaticBounds

/-! ### 3. Boundary Cases and Concrete Chromatic Witnesses -/

section Witnesses

/-- For every `n`, `(schrijverGraph n 0).chromaticNumber = 1`
(`{∅}` is a single isolated vertex). -/
theorem chromaticNumber_schrijverGraph_zero (n : ℕ) :
    (schrijverGraph n 0).chromaticNumber = 1 := by
  have hne : Nonempty (Finset.cyclicallyStableFinsets n 0) := ⟨⟨∅, by simp⟩⟩
  rw [schrijverGraph_zero, chromaticNumber_bot]

/-- For every type `V`, `(kneserGraph V 0).chromaticNumber = 1`. -/
theorem chromaticNumber_kneserGraph_zero (V : Type*) :
    (kneserGraph V 0).chromaticNumber = 1 := by
  have hne : Nonempty {s : Finset V // s.card = 0} := ⟨⟨∅, Finset.card_empty⟩⟩
  rw [kneserGraph_zero, chromaticNumber_bot]

/-- For every `n`, `(schrijverGraph n 1).chromaticNumber = n`. -/
theorem chromaticNumber_schrijverGraph_one (n : ℕ) :
    (schrijverGraph n 1).chromaticNumber = n := by
  rw [chromaticNumber_congr (schrijverGraphOneIsoTop n), chromaticNumber_top, Fintype.card_fin]

/-- For `2 ≤ n` and `n < 2 * k`, `(schrijverGraph n k).chromaticNumber = 0`
(empty vertex set). -/
theorem chromaticNumber_schrijverGraph_of_lt_two_mul {n k : ℕ} (hn : 2 ≤ n) (h : n < 2 * k) :
    (schrijverGraph n k).chromaticNumber = 0 := by
  have hemp_set := Finset.cyclicallyStableFinsets_eq_empty_of_lt_two_mul hn h
  have hemp : IsEmpty (Finset.cyclicallyStableFinsets n k) := ⟨fun A ↦ by
    have hA : A.val ∈ (∅ : Finset (Finset (Fin n))) := hemp_set ▸ A.property
    exact Finset.notMem_empty _ hA⟩
  exact chromaticNumber_eq_zero_of_isEmpty

/-- Concrete witness: the `5`-cycle Schrijver graph `S(5, 2)` has chromatic number `3`. -/
theorem chromaticNumber_schrijverGraph_five_two :
    (schrijverGraph 5 2).chromaticNumber = 3 := by
  rw [chromaticNumber_schrijverGraph (by omega) (by omega)]
  norm_num

/-- Concrete witness: the Petersen graph `KG(Fin 5, 2)` has chromatic number `3`. -/
theorem chromaticNumber_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).chromaticNumber = 3 := by
  rw [chromaticNumber_kneserGraph_fin (by omega) (by omega)]
  norm_num

/-- Guard witness for `1 ≤ k` in `chromaticNumber_schrijverGraph`:
`(schrijverGraph 4 0).chromaticNumber = 1` whereas totalized `4 - 2 * 0 + 2 = 6`. -/
theorem chromaticNumber_schrijverGraph_four_zero_guard :
    (schrijverGraph 4 0).chromaticNumber = 1 ∧ (4 - 2 * 0 + 2 : ℕ) = 6 :=
  ⟨chromaticNumber_schrijverGraph_zero 4, rfl⟩

/-- Guard witness for `2 * k ≤ n` in `chromaticNumber_schrijverGraph`:
`(schrijverGraph 3 2).chromaticNumber = 0` whereas truncated subtraction gives
`3 - 2 * 2 + 2 = 2`. -/
theorem chromaticNumber_schrijverGraph_three_two_guard :
    (schrijverGraph 3 2).chromaticNumber = 0 ∧ (3 - 2 * 2 + 2 : ℕ) = 2 :=
  ⟨chromaticNumber_schrijverGraph_of_lt_two_mul (by omega) (by omega), rfl⟩

end Witnesses

end SimpleGraph
