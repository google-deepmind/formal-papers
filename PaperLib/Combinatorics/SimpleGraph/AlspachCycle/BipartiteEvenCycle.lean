module

public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.ZigZagOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Even-Cycle Decompositions of Complete Bipartite Graphs and Inductive Reduction

This module establishes the proper `3`-coloring of nonzero cyclic shifts on `ZMod a`, Sotteau-style
even-cycle decompositions of complete bipartite graphs `K_{2a, 2k}` into `2k`-cycles for `k ≥ 2`
and `k ≤ 2a`, and the inductive reduction of the even Alspach–Gavlas cycle decomposition theorem
from arbitrary even order `n ≥ m ≥ 4` to the base range `m ≤ n < 2m`.

## Main results

* `PaperLib.SimpleGraph.exists_proper_three_coloring_circulant_shift`: for `a ≥ 2` and nonzero
  `s : ZMod a`, there exists `p : ZMod a → Fin 3` with `p r ≠ p (r + s)` for all `r : ZMod a`.
* `PaperLib.SimpleGraph.completeBipartite_even_cycle_decomp`: for `k ≥ 2` and `k ≤ 2 * a`, the
  complete bipartite graph `completeBipartiteGraph (Fin (2 * a)) (Fin (2 * k))` admits a
  `cycleGraph (2 * k)`-decomposition.
* `PaperLib.SimpleGraph.even_cycle_decomp_of_base_range`: reduces `cycleGraph m`-decompositions of
  `completeGraph V \ I` for even `m ≥ 4`, even `Fintype.card V ≥ m`, and
  `m ∣ Fintype.card V * (Fintype.card V - 2) / 2` to the base range `m ≤ y < 2 * m`.

## References

* D. Sotteau, *Decomposition of $K_{m,n}$ ($K_{m,n}^*$) into cycles (circuits) of length $2k$*,
  J. Combin. Theory Ser. B **30** (1981), no. 1, 75–81.
* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Proper 3-Coloring of a 2-Regular Circulant -/

private def shiftSetoid {a : ℕ} (s : ZMod a) : Setoid (ZMod a) where
  r x y := ∃ k : ℤ, y = x + k • s
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp⟩
      symm := fun {x y} ⟨k, hk⟩ ↦
        ⟨-k, by rw [hk, add_assoc, ← add_zsmul, add_neg_cancel, zero_zsmul, add_zero]⟩
      trans := fun {x y z} ⟨k₁, h1⟩ ⟨k₂, h2⟩ ↦
        ⟨k₁ + k₂, by rw [h2, h1, add_assoc, add_zsmul]⟩ }

private lemma colorOfMod_ne_next {L t : ℕ} (hL : 2 ≤ L) (ht : t < L) :
    (if Even L then (if Even t then (0 : Fin 3) else 1)
      else if t = L - 1 then 2 else if Even t then 0 else 1) ≠
    (if Even L then (if Even ((t + 1) % L) then (0 : Fin 3) else 1)
      else if (t + 1) % L = L - 1 then 2 else if Even ((t + 1) % L) then 0 else 1) := by
  have hmod : (t + 1) % L = if t + 1 < L then t + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show t + 1 = L by omega, Nat.mod_self]
  rw [hmod]
  by_cases hLe : Even L
  · simp only [hLe, ↓reduceIte]
    by_cases hlt : t + 1 < L
    · simp only [hlt, ↓reduceIte]
      by_cases hte : Even t
      · have hto : ¬ Even (t + 1) := by rw [Nat.even_iff] at hte ⊢; omega
        simp [hte, hto]
      · have hte1 : Even (t + 1) := by rw [Nat.even_iff] at hte ⊢; omega
        simp [hte, hte1]
    · have hto : ¬ Even t := by rw [Nat.even_iff] at hLe ⊢; omega
      simp [hlt, hto]
  · simp only [hLe, ↓reduceIte]
    by_cases hlast : t = L - 1
    · have hzero : (if t + 1 < L then t + 1 else 0) = 0 := by
        simp [show ¬ t + 1 < L by omega]
      rw [hzero]
      have h0ne : (0 : ℕ) ≠ L - 1 := by omega
      simp [hlast, h0ne]
    · have hlt : t + 1 < L := by omega
      simp only [hlast, hlt, ↓reduceIte]
      by_cases hnext : t + 1 = L - 1
      · simp only [hnext, ↓reduceIte]
        by_cases hte : Even t <;> simp [hte]
      · simp only [hnext, ↓reduceIte]
        by_cases hte : Even t
        · have hto : ¬ Even (t + 1) := by rw [Nat.even_iff] at hte ⊢; omega
          simp [hte, hto]
        · have hte1 : Even (t + 1) := by rw [Nat.even_iff] at hte ⊢; omega
          simp [hte, hte1]

/-- For any integer `a ≥ 2` and any nonzero shift `s : ZMod a`, there exists a `3`-coloring
`p : ZMod a → Fin 3` satisfying `p r ≠ p (r + s)` for every `r : ZMod a`. -/
theorem exists_proper_three_coloring_circulant_shift {a : ℕ} (ha : 2 ≤ a)
    {s : ZMod a} (hs : s ≠ 0) :
    ∃ p : ZMod a → Fin 3, ∀ r : ZMod a, p r ≠ p (r + s) := by
  classical
  have has0 : a • s = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hexL : ∃ L : ℕ, 0 < L ∧ L • s = 0 := ⟨a, by omega, has0⟩
  let L : ℕ := Nat.find hexL
  have hL_pos : 0 < L := (Nat.find_spec hexL).1
  have hL_zero : L • s = 0 := (Nat.find_spec hexL).2
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    rw [hL1, one_nsmul] at hL_zero
    exact hs hL_zero
  have hnsmul_mod : ∀ t : ℕ, (t % L) • s = t • s := fun t ↦ by
    have hL' : (L : ZMod a) * s = 0 := by rwa [← nsmul_eq_mul]
    have hmul : (L * (t / L)) • s = 0 := by
      rw [nsmul_eq_mul, Nat.cast_mul, mul_comm (L : ZMod a), mul_assoc, hL', mul_zero]
    conv_rhs => rw [← Nat.div_add_mod t L, add_nsmul, hmul, zero_add]
  have hzsmul_nat : ∀ k : ℤ, ∃ t : ℕ, t < L ∧ k • s = t • s := fun k ↦ by
    have hL_zpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.2 hL_pos
    let t : ℕ := (k % (L : ℤ)).toNat
    have hrem_nn : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (ne_of_gt hL_zpos)
    have hrem_lt : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k hL_zpos
    have ht_cast : (t : ℤ) = k % (L : ℤ) := Int.toNat_of_nonneg hrem_nn
    refine ⟨t, by omega, ?_⟩
    have hdiv : k = (k / (L : ℤ)) * (L : ℤ) + (t : ℤ) := by
      rw [ht_cast]
      linarith [Int.emod_add_mul_ediv k (L : ℤ)]
    conv_lhs =>
      rw [hdiv, add_zsmul, mul_zsmul, natCast_zsmul, hL_zero, smul_zero, zero_add, natCast_zsmul]
  have hnsmul_inj : ∀ {t₁ t₂ : ℕ}, t₁ < L → t₂ < L → t₁ • s = t₂ • s → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exfalso
      have h0 : (t₂ - t₁) • s = 0 := by
        have hadd : (t₂ - t₁) • s + t₁ • s = t₂ • s := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
        rw [heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      exact Nat.find_min hexL (show t₂ - t₁ < L by omega) ⟨by omega, h0⟩
    · rfl
    · exfalso
      have h0 : (t₁ - t₂) • s = 0 := by
        have hadd : (t₁ - t₂) • s + t₂ • s = t₁ • s := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
        rw [← heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      exact Nat.find_min hexL (show t₁ - t₂ < L by omega) ⟨by omega, h0⟩
  let rep : ZMod a → ZMod a := fun r ↦ Quotient.out (Quotient.mk (shiftSetoid s) r)
  have hrep_shift : ∀ r : ZMod a, rep (r + s) = rep r := fun r ↦ by
    dsimp only [rep]
    congr 1
    exact Quotient.sound ⟨-1, by simp⟩
  have hex_idx : ∀ r : ZMod a, ∃ t : ℕ, t < L ∧ r = rep r + t • s := fun r ↦ by
    have hrel : (shiftSetoid s).r (rep r) r := Quotient.exact (Quotient.out_eq _)
    rcases hrel with ⟨k, hk⟩
    rcases hzsmul_nat k with ⟨t, ht, hks⟩
    exact ⟨t, ht, hk.trans (congrArg (rep r + ·) hks)⟩
  let idx : ZMod a → ℕ := fun r ↦ Classical.choose (hex_idx r)
  have hidx_lt : ∀ r : ZMod a, idx r < L := fun r ↦ (Classical.choose_spec (hex_idx r)).1
  have hidx_eq : ∀ r : ZMod a, r = rep r + (idx r) • s :=
    fun r ↦ (Classical.choose_spec (hex_idx r)).2
  have hidx_shift : ∀ r : ZMod a, idx (r + s) = (idx r + 1) % L := fun r ↦ by
    have h1 : r + s = rep r + ((idx r + 1) % L) • s := by
      rw [hnsmul_mod, add_nsmul, one_nsmul, ← add_assoc, ← hidx_eq r]
    have h2 : r + s = rep r + (idx (r + s)) • s := by
      rw [← hrep_shift r]; exact hidx_eq (r + s)
    have hsmul : (idx (r + s)) • s = ((idx r + 1) % L) • s := add_left_cancel (h2.symm.trans h1)
    exact hnsmul_inj (hidx_lt (r + s)) (Nat.mod_lt _ hL_pos) hsmul
  refine ⟨fun r ↦
    if Even L then (if Even (idx r) then 0 else 1)
    else if idx r = L - 1 then 2 else if Even (idx r) then 0 else 1, fun r ↦ ?_⟩
  dsimp only
  rw [hidx_shift r]
  exact colorOfMod_ne_next hL2 (hidx_lt r)

/-! ### Even-Cycle Decompositions of `K_{2a, 2k}` -/

private def completeBipartiteGraphCongr {A A' B B' : Type*} (eA : A ≃ A') (eB : B ≃ B') :
    completeBipartiteGraph A B ≃g completeBipartiteGraph A' B' where
  toEquiv := Equiv.sumCongr eA eB
  map_rel_iff' := by
    intro u v
    rcases u with u | u <;> rcases v with v | v <;> simp [completeBipartiteGraph_adj]

private lemma zmod_val_add_one_eq {N : ℕ} (hN : 2 ≤ N) (r : ZMod N) :
    (r + 1).val = if r.val + 1 < N then r.val + 1 else 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have hlt : r.val < N := r.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with hlt2
  · exact Nat.mod_eq_of_lt hlt2
  · rw [show r.val + 1 = N by omega, Nat.mod_self]

private lemma zmod_even_add_one_iff {m : ℕ} (hm : 1 ≤ m) (r : ZMod (2 * m)) :
    Even (r + 1).val ↔ ¬ Even r.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hr := r.val_lt
  rw [zmod_val_add_one_eq (by omega)]
  split_ifs with hlt
  · rw [Nat.even_iff, Nat.even_iff]; omega
  · rw [Nat.even_iff, Nat.even_iff]; omega

/-- Case 1 of `completeBipartite_even_cycle_decomp`: `k ≥ 2` even and `k ≤ 2 * a`. -/
private theorem completeBipartite_even_cycle_decomp_even {a k : ℕ}
    (hk : 2 ≤ k) (hk_even : Even k) (hka : k ≤ 2 * a) :
    (completeBipartiteGraph (ZMod a × Bool) (Fin k × Bool)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  have ha1 : 1 ≤ a := by omega
  have : NeZero a := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hval_s := zmod_val_add_one_eq (by omega : 2 ≤ 2 * k)
  let f : Bool × ZMod a → ZMod (2 * k) → (ZMod a × Bool) ⊕ (Fin k × Bool) := fun cs r ↦
    if Even r.val then
      Sum.inr (⟨r.val / 2, by have := r.val_lt; omega⟩, cs.1)
    else
      Sum.inl (cs.2 + (((r.val / 2) / 2 : ℕ) : ZMod a), decide (Odd (r.val / 2)))
  have hf_inj : ∀ cs : Bool × ZMod a, Function.Injective (f cs) := by
    intro cs r₁ r₂ heq
    have hr₁ := r₁.val_lt; have hr₂ := r₂.val_lt
    apply ZMod.val_injective (2 * k)
    dsimp only [f] at heq
    by_cases h1 : Even r₁.val <;> by_cases h2 : Even r₂.val
    · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
      rw [Nat.even_iff] at h1 h2; omega
    · simp only [h1, h2, ↓reduceIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, decide_eq_decide] at heq
      have hz := add_left_cancel heq.1
      have hzv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hzv
      have hpar : (r₁.val / 2) % 2 = (r₂.val / 2) % 2 := by
        have hp := heq.2
        rw [Nat.odd_iff, Nat.odd_iff] at hp
        omega
      rw [Nat.even_iff] at h1 h2; omega
  let φ : Bool × ZMod a → ZMod (2 * k) ↪ (ZMod a × Bool) ⊕ (Fin k × Bool) :=
    fun cs ↦ ⟨f cs, hf_inj cs⟩
  let owner : ZMod a × Bool → Fin k × Bool → Bool × ZMod a := fun xb jc ↦
    (jc.2, if xb.2 = decide (Odd jc.1.val) then
        xb.1 - ((jc.1.val / 2 : ℕ) : ZMod a)
      else
        xb.1 - ((((jc.1.val + k - 1) % k) / 2 : ℕ) : ZMod a))
  have howner : ∀ (cs : Bool × ZMod a) (r : ZMod (2 * k)),
      ∃ (xb : ZMod a × Bool) (jc : Fin k × Bool),
        s(φ cs r, φ cs (r + 1)) = s(Sum.inl xb, Sum.inr jc) ∧ owner xb jc = cs := by
    intro cs r
    have hr := r.val_lt
    by_cases hre : Even r.val
    · have hr1_val : (r + 1).val = r.val + 1 := by
        rw [hval_s]; rw [Nat.even_iff] at hre; simp [show r.val + 1 < 2 * k by omega]
      have hr1_o : ¬ Even (r + 1).val := by rw [hr1_val]; rw [Nat.even_iff] at hre ⊢; omega
      have hdiv : (r + 1).val / 2 = r.val / 2 := by rw [hr1_val]; rw [Nat.even_iff] at hre; omega
      refine ⟨(cs.2 + (((r.val / 2) / 2 : ℕ) : ZMod a), decide (Odd (r.val / 2))),
        (⟨r.val / 2, by omega⟩, cs.1), ?_, ?_⟩
      · rw [Sym2.eq_swap]
        simp only [φ, Function.Embedding.coeFn_mk, f, hre, hr1_o, ↓reduceIte, hdiv]
      · ext
        · rfl
        · simp [owner]
    · have hr1_e : Even (r + 1).val := (zmod_even_add_one_iff (by omega) r).2 hre
      let j := r.val / 2
      let j' := (r + 1).val / 2
      have hj_eq : j = (j' + k - 1) % k := by
        dsimp only [j, j']; rw [hval_s]
        split_ifs with hlt
        · have h1 : (r.val + 1) / 2 = r.val / 2 + 1 := by rw [Nat.even_iff] at hre; omega
          rw [h1, show r.val / 2 + 1 + k - 1 = r.val / 2 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · have hlast : r.val = 2 * k - 1 := by omega
          rw [hlast, Nat.zero_div, zero_add, show (2 * k - 1) / 2 = k - 1 by omega,
            Nat.mod_eq_of_lt (by omega)]
      have hpar_ne : decide (Odd j) ≠ decide (Odd j') := by
        rw [ne_eq, decide_eq_decide]
        dsimp only [j, j']; rw [hval_s]
        split_ifs with hlt
        · have h1 : (r.val + 1) / 2 = r.val / 2 + 1 := by rw [Nat.even_iff] at hre; omega
          rw [h1, Nat.odd_iff, Nat.odd_iff]; omega
        · have hlast : r.val = 2 * k - 1 := by omega
          rw [hlast, Nat.zero_div, show (2 * k - 1) / 2 = k - 1 by omega,
            Nat.odd_iff, Nat.odd_iff]
          rw [Nat.even_iff] at hk_even; omega
      refine ⟨(cs.2 + ((j / 2 : ℕ) : ZMod a), decide (Odd j)),
        (⟨j', by have := (r + 1).val_lt; omega⟩, cs.1), ?_, ?_⟩
      · simp only [φ, Function.Embedding.coeFn_mk, f, hre, hr1_e, ↓reduceIte, j, j']
      · ext
        · rfl
        · simp only [owner, hpar_ne, ↓reduceIte, ← hj_eq, add_sub_cancel_right]
  apply hasHDecomposition_cycleGraph_of_embeddings (by omega : 3 ≤ 2 * k) φ
  · intro cs r
    obtain ⟨xb, jc, hsym, _⟩ := howner cs r
    rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [completeBipartiteGraph_adj]
    · rw [h1, h2]; simp [completeBipartiteGraph_adj]
  · intro cs₁ cs₂ hne r₁ r₂ heq
    obtain ⟨xb₁, jc₁, h1, ho1⟩ := howner cs₁ r₁
    obtain ⟨xb₂, jc₂, h2, ho2⟩ := howner cs₂ r₂
    have hs : s(Sum.inl xb₁, Sum.inr jc₁) = s(Sum.inl xb₂, Sum.inr jc₂) :=
      h1.symm.trans (heq.trans h2)
    rcases Sym2.eq_iff.1 hs with ⟨ha', hb'⟩ | ⟨ha', _⟩
    · rw [Sum.inl.injEq] at ha'; rw [Sum.inr.injEq] at hb'
      subst ha'; subst hb'
      exact hne (ho1.symm.trans ho2)
    · cases ha'
  · intro u v huv
    have hlr : ∀ (xb : ZMod a × Bool) (jc : Fin k × Bool),
        ∃ (cs : Bool × ZMod a) (r : ZMod (2 * k)),
          s(Sum.inl xb, Sum.inr jc) = s(φ cs r, φ cs (r + 1)) := by
      intro ⟨x, b⟩ ⟨⟨j, hj⟩, c⟩
      by_cases hb : b = decide (Odd j)
      · let s : ZMod a := x - ((j / 2 : ℕ) : ZMod a)
        let r : ZMod (2 * k) := ((2 * j : ℕ) : ZMod (2 * k))
        have hr_val : r.val = 2 * j := ZMod.val_natCast_of_lt (by omega)
        have hre : Even r.val := ⟨j, by omega⟩
        have hr1_val : (r + 1).val = 2 * j + 1 := by
          rw [hval_s, hr_val]; simp [show 2 * j + 1 < 2 * k by omega]
        have hr1_o : ¬ Even (r + 1).val := by rw [hr1_val, Nat.even_iff]; omega
        refine ⟨(c, s), r, ?_⟩
        rw [Sym2.eq_swap]
        simp only [φ, Function.Embedding.coeFn_mk, f, hre, hr1_o, ↓reduceIte]
        simp only [hr_val, hr1_val, show 2 * j / 2 = j by omega,
          show (2 * j + 1) / 2 = j by omega, s, sub_add_cancel, hb]
      · let j0 := (j + k - 1) % k
        have hj0_lt : j0 < k := Nat.mod_lt _ (by omega)
        let s : ZMod a := x - ((j0 / 2 : ℕ) : ZMod a)
        let r : ZMod (2 * k) := ((2 * j0 + 1 : ℕ) : ZMod (2 * k))
        have hr_val : r.val = 2 * j0 + 1 := ZMod.val_natCast_of_lt (by omega)
        have hro : ¬ Even r.val := by rw [hr_val, Nat.even_iff]; omega
        have hr1_val : (r + 1).val = 2 * j := by
          rw [hval_s, hr_val]
          by_cases hjz : j = 0
          · have hj0_eq : j0 = k - 1 := by
              dsimp only [j0]; rw [hjz, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hj0_eq]; simp [hjz, show ¬ 2 * (k - 1) + 1 + 1 < 2 * k by omega]
          · have hj0_eq : j0 = j - 1 := by
              dsimp only [j0]
              rw [show j + k - 1 = j - 1 + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hj0_eq, show 2 * (j - 1) + 1 + 1 = 2 * j by omega]
            simp [show 2 * j < 2 * k by omega]
        have hr1_e : Even (r + 1).val := ⟨j, by omega⟩
        have hb_eq : b = decide (Odd j0) := by
          have hpar_ne : decide (Odd j0) ≠ decide (Odd j) := by
            rw [ne_eq, decide_eq_decide]
            by_cases hjz : j = 0
            · have hj0_eq : j0 = k - 1 := by
                dsimp only [j0]; rw [hjz, zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hj0_eq, hjz, Nat.odd_iff, Nat.odd_iff]
              rw [Nat.even_iff] at hk_even; omega
            · have hj0_eq : j0 = j - 1 := by
                dsimp only [j0]
                rw [show j + k - 1 = j - 1 + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hj0_eq, Nat.odd_iff, Nat.odd_iff]; omega
          cases b <;> cases h : decide (Odd j) <;> cases h0 : decide (Odd j0) <;> simp_all
        refine ⟨(c, s), r, ?_⟩
        simp only [φ, Function.Embedding.coeFn_mk, f, hro, hr1_e, ↓reduceIte]
        simp only [hr_val, hr1_val, show (2 * j0 + 1) / 2 = j0 by omega,
          show 2 * j / 2 = j by omega, s, sub_add_cancel, hb_eq]
    rcases u with xb | jc <;> rcases v with xb' | jc' <;> simp [completeBipartiteGraph_adj] at huv
    · exact hlr xb jc'
    · obtain ⟨cs, r, hr⟩ := hlr xb' jc
      exact ⟨cs, r, by rw [Sym2.eq_swap]; exact hr⟩

private def thirdFin3 (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

private lemma thirdFin3_ne_left {x y : Fin 3} (h : x ≠ y) : thirdFin3 x y ≠ x := by
  fin_cases x <;> fin_cases y <;> simp_all [thirdFin3]

private lemma thirdFin3_ne_right {x y : Fin 3} (h : x ≠ y) : thirdFin3 x y ≠ y := by
  fin_cases x <;> fin_cases y <;> simp_all [thirdFin3]

private lemma thirdFin3_eq_or {x y z : Fin 3} (h : x ≠ y) :
    z = x ∨ z = y ∨ z = thirdFin3 x y := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [thirdFin3]

private lemma zmod_odd_val_add_one {a : ℕ} (ha : 1 ≤ a) (i : ZMod (2 * a)) :
    Odd (i + 1).val ↔ ¬ Odd i.val := by
  have : NeZero (2 * a) := ⟨by omega⟩
  have hi := i.val_lt
  rw [zmod_val_add_one_eq (by omega)]
  split_ifs with hlt
  · rw [Nat.odd_iff, Nat.odd_iff]; omega
  · rw [Nat.odd_iff, Nat.odd_iff]; omega

private lemma zmod_half_add_one {a : ℕ} (ha : 1 ≤ a) (i : ZMod (2 * a)) :
    (((i + 1).val / 2 : ℕ) : ZMod a) =
      if Odd i.val then ((i.val / 2 : ℕ) : ZMod a) + 1 else ((i.val / 2 : ℕ) : ZMod a) := by
  have : NeZero (2 * a) := ⟨by omega⟩
  have hi := i.val_lt
  rw [zmod_val_add_one_eq (by omega)]
  split_ifs with hlt hodd hodd
  · rw [show (i.val + 1) / 2 = i.val / 2 + 1 by rw [Nat.odd_iff] at hodd; omega]
    push_cast; rfl
  · rw [show (i.val + 1) / 2 = i.val / 2 by rw [Nat.odd_iff] at hodd; omega]
  · have hlast : i.val = 2 * a - 1 := by omega
    rw [hlast, show (2 * a - 1) / 2 = a - 1 by omega, Nat.zero_div, Nat.cast_zero]
    have hsum : ((a - 1 : ℕ) : ZMod a) + ((1 : ℕ) : ZMod a) = ((a : ℕ) : ZMod a) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel ha]
    rw [Nat.cast_one, ZMod.natCast_self] at hsum
    exact hsum.symm
  · exfalso; rw [Nat.odd_iff] at hodd; omega

private lemma zmod_odd_val_add_two_mul {a : ℕ} (ha : 1 ≤ a) (i : ZMod (2 * a)) (m : ℕ) :
    Odd (i + ((2 * m : ℕ) : ZMod (2 * a))).val ↔ Odd i.val := by
  have : NeZero (2 * a) := ⟨by omega⟩
  have hv : (i + ((2 * m : ℕ) : ZMod (2 * a))).val = (i.val + 2 * m) % (2 * a) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hv, Nat.odd_iff, Nat.odd_iff]
  have hdvd : 2 ∣ 2 * a := ⟨a, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

private lemma zmod_half_add_two_mul {a : ℕ} (ha : 1 ≤ a) (i : ZMod (2 * a)) (m : ℕ) :
    (((i + ((2 * m : ℕ) : ZMod (2 * a))).val / 2 : ℕ) : ZMod a) =
      ((i.val / 2 : ℕ) : ZMod a) + (m : ZMod a) := by
  have : NeZero (2 * a) := ⟨by omega⟩
  have hv : (i + ((2 * m : ℕ) : ZMod (2 * a))).val = (i.val + 2 * m) % (2 * a) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hv]
  set q := (i.val + 2 * m) / (2 * a)
  have hdm : (2 * a) * q + (i.val + 2 * m) % (2 * a) = i.val + 2 * m := Nat.div_add_mod _ _
  have h2a : (2 * a) * q = 2 * (a * q) := by ring
  have hdiv : ((i.val + 2 * m) % (2 * a)) / 2 + a * q = i.val / 2 + m := by omega
  have hcast := congrArg (Nat.cast (R := ZMod a)) hdiv
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast

private lemma zmod_odd_val_sub_two_mul {a : ℕ} (ha : 1 ≤ a) (i : ZMod (2 * a)) (m : ℕ) :
    Odd (i - ((2 * m : ℕ) : ZMod (2 * a))).val ↔ Odd i.val := by
  have h := zmod_odd_val_add_two_mul ha (i - ((2 * m : ℕ) : ZMod (2 * a))) m
  rw [sub_add_cancel] at h
  exact h.symm

private lemma zmod_half_sub_two_mul {a : ℕ} (ha : 1 ≤ a) (i : ZMod (2 * a)) (m : ℕ) :
    (((i - ((2 * m : ℕ) : ZMod (2 * a))).val / 2 : ℕ) : ZMod a) =
      ((i.val / 2 : ℕ) : ZMod a) - (m : ZMod a) := by
  have h := zmod_half_add_two_mul ha (i - ((2 * m : ℕ) : ZMod (2 * a))) m
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma oddBit_le_one (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

/-- Case 2 of `completeBipartite_even_cycle_decomp`: `k ≥ 3` odd and `k + 1 ≤ 2 * a`. -/
private theorem completeBipartite_even_cycle_decomp_odd {a k : ℕ}
    (hk : 3 ≤ k) (hk_odd : Odd k) (hka : k + 1 ≤ 2 * a) :
    (completeBipartiteGraph (ZMod (2 * a)) (Fin (2 * k))).HasHDecomposition
      (cycleGraph (2 * k)) := by
  let s_nat : ℕ := (k - 1) / 2
  have hs_eq : 2 * s_nat = k - 1 := by rcases hk_odd with ⟨t, rfl⟩; dsimp [s_nat]; omega
  have ha2 : 2 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have hs_pos : 1 ≤ s_nat := by omega
  have hs_lt : s_nat < a := by omega
  have : NeZero a := ⟨by omega⟩
  have : NeZero (2 * a) := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  let s : ZMod a := (s_nat : ZMod a)
  have hs_ne0 : s ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hs_pos ((ZMod.natCast_eq_zero_iff s_nat a).1 h0)
    omega
  obtain ⟨p, hp⟩ := exists_proper_three_coloring_circulant_shift ha2 hs_ne0
  let h : ZMod a → Fin 3 := fun r ↦ thirdFin3 (p r) (p (r + s))
  let half : ZMod (2 * a) → ZMod a := fun i ↦ ((i.val / 2 : ℕ) : ZMod a)
  let f : ZMod (2 * a) → Fin 4 := fun i ↦ if Odd i.val then (h (half i)).succ else 0
  let g : ZMod (2 * a) → Fin 4 := fun i ↦ (p (half i)).succ
  have hfg_ne : ∀ i : ZMod (2 * a), f i ≠ g i := by
    intro i
    dsimp only [f, g]
    split_ifs
    · intro heq
      exact thirdFin3_ne_left (hp (half i)) (Fin.succ_inj.1 heq)
    · exact (Fin.succ_ne_zero _).symm
  let i₁ : ZMod (2 * a) → ZMod (2 * a) := fun x ↦ x - ((k - 2 : ℕ) : ZMod (2 * a))
  let i₂ : ZMod (2 * a) → ZMod (2 * a) := fun x ↦ x - ((k - 1 : ℕ) : ZMod (2 * a))
  have hi₁_eq : ∀ x : ZMod (2 * a), i₁ x = i₂ x + 1 := fun x ↦ by
    dsimp only [i₁, i₂]
    have hcast : ((k - 1 : ℕ) : ZMod (2 * a)) =
        ((k - 2 : ℕ) : ZMod (2 * a)) + ((1 : ℕ) : ZMod (2 * a)) := by
      rw [← Nat.cast_add, show k - 2 + 1 = k - 1 by omega]
    rw [Nat.cast_one] at hcast
    rw [hcast]; ring
  have hquartet_vals : ∀ x : ZMod (2 * a),
      let r := half x
      (f (i₁ x) = if Odd x.val then 0 else (h (r - s)).succ) ∧
      (f (i₂ x) = if Odd x.val then (h (r - s)).succ else 0) ∧
      (g (i₂ x) = (p (r - s)).succ) ∧
      (g x = (p r).succ) := by
    intro x
    have hi2_odd : Odd (i₂ x).val ↔ Odd x.val := by
      dsimp only [i₂]; rw [← hs_eq]; exact zmod_odd_val_sub_two_mul ha1 x s_nat
    have hi2_half : half (i₂ x) = half x - s := by
      dsimp only [half, i₂, s]; rw [← hs_eq]; exact zmod_half_sub_two_mul ha1 x s_nat
    have hi1_odd : Odd (i₁ x).val ↔ ¬ Odd x.val := by
      rw [hi₁_eq x, zmod_odd_val_add_one ha1, hi2_odd]
    have hi1_half : half (i₁ x) = if Odd x.val then half x - s + 1 else half x - s := by
      rw [hi₁_eq x]
      change (((i₂ x + 1).val / 2 : ℕ) : ZMod a) = _
      rw [zmod_half_add_one ha1 (i₂ x)]
      change (if Odd (i₂ x).val then half (i₂ x) + 1 else half (i₂ x)) = _
      simp only [hi2_odd, hi2_half]
    refine ⟨?_, ?_, ?_, rfl⟩
    · dsimp only [f]
      by_cases hx : Odd x.val
      · simp [hi1_odd, hx]
      · simp [hi1_odd, hx, hi1_half]
    · dsimp only [f]
      by_cases hx : Odd x.val <;> simp [hi2_odd, hx, hi2_half]
    · dsimp only [g]; rw [hi2_half]
  have hq_dist : ∀ x : ZMod (2 * a),
      f (i₁ x) ≠ f (i₂ x) ∧ f (i₁ x) ≠ g (i₂ x) ∧ f (i₁ x) ≠ g x ∧
      f (i₂ x) ≠ g (i₂ x) ∧ f (i₂ x) ≠ g x ∧ g (i₂ x) ≠ g x := by
    intro x
    obtain ⟨hf1, hf2, hg2, hg3⟩ := hquartet_vals x
    have hne_p : p (half x - s) ≠ p (half x) := by
      have := hp (half x - s); rwa [sub_add_cancel] at this
    have hh_l : h (half x - s) ≠ p (half x - s) := by
      dsimp only [h]; rw [sub_add_cancel]; exact thirdFin3_ne_left hne_p
    have hh_r : h (half x - s) ≠ p (half x) := by
      dsimp only [h]; rw [sub_add_cancel]; exact thirdFin3_ne_right hne_p
    rw [hf1, hf2, hg2, hg3]
    by_cases hx : Odd x.val
    · simp only [hx, ↓reduceIte, ne_eq, Fin.succ_inj]
      exact ⟨(Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm,
        hh_l, hh_r, hne_p⟩
    · simp only [hx, ↓reduceIte, ne_eq, Fin.succ_inj]
      exact ⟨Fin.succ_ne_zero _, hh_l, hh_r, (Fin.succ_ne_zero _).symm,
        (Fin.succ_ne_zero _).symm, hne_p⟩
  have hq_cov : ∀ (x : ZMod (2 * a)) (c : Fin 4),
      c = f (i₁ x) ∨ c = f (i₂ x) ∨ c = g (i₂ x) ∨ c = g x := by
    intro x c
    obtain ⟨hf1, hf2, hg2, hg3⟩ := hquartet_vals x
    have hne_p : p (half x - s) ≠ p (half x) := by
      have := hp (half x - s); rwa [sub_add_cancel] at this
    rw [hf1, hf2, hg2, hg3]
    cases c using Fin.cases with
    | zero =>
      by_cases hx : Odd x.val <;> simp [hx]
    | succ c' =>
      have h3 : c' = p (half x - s) ∨ c' = p (half x) ∨ c' = h (half x - s) := by
        dsimp only [h]; rw [sub_add_cancel]; exact thirdFin3_eq_or hne_p
      rcases h3 with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · by_cases hx : Odd x.val
        · exact Or.inr (Or.inl (by simp [hx]))
        · exact Or.inl (by simp [hx])
  let bit : ZMod (2 * a) → ℕ := fun i ↦ if Odd i.val then 1 else 0
  have hbit_le : ∀ i : ZMod (2 * a), bit i ≤ 1 := fun i ↦ oddBit_le_one (Odd i.val)
  let ψFun : ZMod (2 * a) → ZMod (2 * k) → ZMod (2 * a) ⊕ Fin (2 * k) := fun i r ↦
    if Even r.val then
      Sum.inl (i + ((r.val / 2 : ℕ) : ZMod (2 * a)))
    else if r.val / 2 ≤ k - 3 then
      Sum.inr ⟨2 * (r.val / 2) + bit i, by have := r.val_lt; have := hbit_le i; omega⟩
    else if r.val / 2 = k - 2 then
      Sum.inr ⟨2 * k - 4 + (f i).val, by have := (f i).isLt; omega⟩
    else
      Sum.inr ⟨2 * k - 4 + (g i).val, by have := (g i).isLt; omega⟩
  have hψ_inj : ∀ i : ZMod (2 * a), Function.Injective (ψFun i) := by
    intro i r₁ r₂ heq
    have hr₁ := r₁.val_lt; have hr₂ := r₂.val_lt
    have hbi := hbit_le i
    apply ZMod.val_injective (2 * k)
    dsimp only [ψFun] at heq
    by_cases e1 : Even r₁.val <;> by_cases e2 : Even r₂.val
    · simp only [e1, e2, ↓reduceIte, Sum.inl.injEq] at heq
      have hval := congrArg ZMod.val (add_left_cancel heq)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      rw [Nat.even_iff] at e1 e2; omega
    · simp only [e1, e2, ↓reduceIte] at heq; split_ifs at heq
    · simp only [e1, e2, ↓reduceIte] at heq; split_ifs at heq
    · simp only [e1, e2, ↓reduceIte] at heq
      have hfg := hfg_ne i
      have hfg_val : (f i).val ≠ (g i).val := fun hval ↦ hfg (Fin.ext hval)
      have hfi := (f i).isLt; have hgi := (g i).isLt
      rw [Nat.even_iff] at e1 e2
      split_ifs at heq
      all_goals simp only [Sum.inr.injEq, Fin.mk.injEq] at heq
      all_goals omega
  let ψ : ZMod (2 * a) → ZMod (2 * k) ↪ ZMod (2 * a) ⊕ Fin (2 * k) := fun i ↦ ⟨ψFun i, hψ_inj i⟩
  let owner : ZMod (2 * a) → Fin (2 * k) → ZMod (2 * a) := fun x y ↦
    if y.val < 2 * k - 4 then
      if (Odd (x - ((y.val / 2 : ℕ) : ZMod (2 * a))).val ↔ Odd y.val) then
        x - ((y.val / 2 : ℕ) : ZMod (2 * a))
      else
        x - ((y.val / 2 : ℕ) : ZMod (2 * a)) - 1
    else
      let c : Fin 4 := ⟨y.val - (2 * k - 4), by have := y.isLt; omega⟩
      if c = f (i₁ x) then i₁ x
      else if c = f (i₂ x) ∨ c = g (i₂ x) then i₂ x
      else x
  have hval_s := zmod_val_add_one_eq (by omega : 2 ≤ 2 * k)
  have howner : ∀ (i : ZMod (2 * a)) (r : ZMod (2 * k)),
      ∃ (x : ZMod (2 * a)) (y : Fin (2 * k)),
        s(ψ i r, ψ i (r + 1)) = s(Sum.inl x, Sum.inr y) ∧ owner x y = i := by
    intro i r
    have hr := r.val_lt
    have hbi := hbit_le i
    by_cases hre : Even r.val
    · have hr1_val : (r + 1).val = r.val + 1 := by
        rw [hval_s]; rw [Nat.even_iff] at hre; simp [show r.val + 1 < 2 * k by omega]
      have hr1_o : ¬ Even (r + 1).val := by rw [hr1_val]; rw [Nat.even_iff] at hre ⊢; omega
      have hdiv : (r + 1).val / 2 = r.val / 2 := by rw [hr1_val]; rw [Nat.even_iff] at hre; omega
      let t := r.val / 2
      by_cases ht1 : t ≤ k - 3
      · let y : Fin (2 * k) := ⟨2 * t + bit i, by omega⟩
        refine ⟨i + (t : ZMod (2 * a)), y, ?_, ?_⟩
        · simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_o, ↓reduceIte, hdiv,
            show r.val / 2 = t from rfl, ht1, y]
        · have hy_lt : y.val < 2 * k - 4 := by dsimp [y]; omega
          have hy_div : y.val / 2 = t := by dsimp [y]; omega
          have hy_odd : Odd y.val ↔ Odd i.val := by
            dsimp [y, bit]; split_ifs with hi <;> simp only [Nat.odd_iff] at hi ⊢ <;> omega
          simp only [owner, hy_lt, hy_div, hy_odd, add_sub_cancel_right, iff_self, ↓reduceIte]
      · by_cases ht2 : t = k - 2
        · let y : Fin (2 * k) := ⟨2 * k - 4 + (f i).val, by have := (f i).isLt; omega⟩
          refine ⟨i + ((k - 2 : ℕ) : ZMod (2 * a)), y, ?_, ?_⟩
          · simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_o, ↓reduceIte, hdiv,
              show r.val / 2 = k - 2 from ht2, show ¬ k - 2 ≤ k - 3 by omega, y]
          · have hy_nlt : ¬ y.val < 2 * k - 4 := by dsimp [y]; omega
            have hc : (⟨y.val - (2 * k - 4), by have := y.isLt; omega⟩ : Fin 4) = f i := by
              ext; dsimp [y]; omega
            have hi1_eq' : i₁ (i + ((k - 2 : ℕ) : ZMod (2 * a))) = i := by
              dsimp [i₁]; ring
            simp only [owner, hy_nlt, ↓reduceIte, hc, hi1_eq']
        · have ht3 : t = k - 1 := by omega
          let y : Fin (2 * k) := ⟨2 * k - 4 + (g i).val, by have := (g i).isLt; omega⟩
          refine ⟨i + ((k - 1 : ℕ) : ZMod (2 * a)), y, ?_, ?_⟩
          · simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_o, ↓reduceIte, hdiv,
              show r.val / 2 = k - 1 from ht3, show ¬ k - 1 ≤ k - 3 by omega,
              show k - 1 ≠ k - 2 by omega, y]
          · have hy_nlt : ¬ y.val < 2 * k - 4 := by dsimp [y]; omega
            have hc : (⟨y.val - (2 * k - 4), by have := y.isLt; omega⟩ : Fin 4) = g i := by
              ext; dsimp [y]; omega
            have hi2_eq' : i₂ (i + ((k - 1 : ℕ) : ZMod (2 * a))) = i := by
              dsimp [i₂]; ring
            have hne1 : g i ≠ f (i₁ (i + ((k - 1 : ℕ) : ZMod (2 * a)))) := by
              have hq := hq_dist (i + ((k - 1 : ℕ) : ZMod (2 * a)))
              rw [hi2_eq'] at hq; exact hq.2.1.symm
            simp only [owner, hy_nlt, ↓reduceIte, hc, hi2_eq', hne1, or_true]
    · have hr1_e : Even (r + 1).val := (zmod_even_add_one_iff (by omega) r).2 hre
      let t := r.val / 2
      by_cases ht1 : t ≤ k - 3
      · have hr1_val : (r + 1).val = r.val + 1 := by
          rw [hval_s]; simp [show r.val + 1 < 2 * k by omega]
        have hdiv1 : (r + 1).val / 2 = t + 1 := by
          rw [hr1_val]; dsimp [t]; rw [Nat.even_iff] at hre; omega
        let y : Fin (2 * k) := ⟨2 * t + bit i, by omega⟩
        refine ⟨i + ((t + 1 : ℕ) : ZMod (2 * a)), y, ?_, ?_⟩
        · rw [Sym2.eq_swap]
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_e, ↓reduceIte,
            show r.val / 2 = t from rfl, ht1, hdiv1, y]
        · have hy_lt : y.val < 2 * k - 4 := by dsimp [y]; omega
          have hy_div : y.val / 2 = t := by dsimp [y]; omega
          have hy_odd : Odd y.val ↔ Odd i.val := by
            dsimp [y, bit]; split_ifs with hi <;> simp only [Nat.odd_iff] at hi ⊢ <;> omega
          have hsub : i + ((t + 1 : ℕ) : ZMod (2 * a)) - (t : ZMod (2 * a)) = i + 1 := by
            push_cast; ring
          have hnot_iff : ¬ (Odd (i + 1).val ↔ Odd i.val) := by
            rw [zmod_odd_val_add_one ha1]; tauto
          simp only [owner, hy_lt, hy_div, hy_odd, hsub, hnot_iff, ↓reduceIte, add_sub_cancel_right]
      · by_cases ht2 : t = k - 2
        · have hr1_val : (r + 1).val = r.val + 1 := by
            rw [hval_s]; simp [show r.val + 1 < 2 * k by omega]
          have hdiv1 : (r + 1).val / 2 = k - 1 := by
            rw [hr1_val]; rw [Nat.even_iff] at hre; omega
          let y : Fin (2 * k) := ⟨2 * k - 4 + (f i).val, by have := (f i).isLt; omega⟩
          refine ⟨i + ((k - 1 : ℕ) : ZMod (2 * a)), y, ?_, ?_⟩
          · rw [Sym2.eq_swap]
            simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_e, ↓reduceIte,
              show r.val / 2 = k - 2 from ht2, show ¬ k - 2 ≤ k - 3 by omega, hdiv1, y]
          · have hy_nlt : ¬ y.val < 2 * k - 4 := by dsimp [y]; omega
            have hc : (⟨y.val - (2 * k - 4), by have := y.isLt; omega⟩ : Fin 4) = f i := by
              ext; dsimp [y]; omega
            have hi2_eq' : i₂ (i + ((k - 1 : ℕ) : ZMod (2 * a))) = i := by
              dsimp [i₂]; ring
            have hne1 : f i ≠ f (i₁ (i + ((k - 1 : ℕ) : ZMod (2 * a)))) := by
              have hq := hq_dist (i + ((k - 1 : ℕ) : ZMod (2 * a)))
              rw [hi2_eq'] at hq; exact hq.1.symm
            simp only [owner, hy_nlt, ↓reduceIte, hc, hi2_eq', hne1, true_or]
        · have ht3 : t = k - 1 := by omega
          have hr_last : r.val = 2 * k - 1 := by rw [Nat.even_iff] at hre; omega
          have hr1_val : (r + 1).val = 0 := by
            rw [hval_s, hr_last]; simp [show ¬ 2 * k - 1 + 1 < 2 * k by omega]
          let y : Fin (2 * k) := ⟨2 * k - 4 + (g i).val, by have := (g i).isLt; omega⟩
          refine ⟨i, y, ?_, ?_⟩
          · rw [Sym2.eq_swap]
            simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_e, ↓reduceIte]
            simp only [show r.val / 2 = k - 1 from ht3, show ¬ k - 1 ≤ k - 3 by omega,
              show k - 1 ≠ k - 2 by omega, hr1_val, Nat.zero_div, Nat.cast_zero, add_zero,
              ↓reduceIte, y]
          · have hy_nlt : ¬ y.val < 2 * k - 4 := by dsimp [y]; omega
            have hc : (⟨y.val - (2 * k - 4), by have := y.isLt; omega⟩ : Fin 4) = g i := by
              ext; dsimp [y]; omega
            have hq := hq_dist i
            simp only [owner, hy_nlt, ↓reduceIte, hc, hq.2.2.1.symm, hq.2.2.2.2.1.symm,
              hq.2.2.2.2.2.symm, or_self]
  apply hasHDecomposition_cycleGraph_of_embeddings (by omega : 3 ≤ 2 * k) ψ
  · intro i r
    obtain ⟨x, y, hsym, _⟩ := howner i r
    rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [completeBipartiteGraph_adj]
    · rw [h1, h2]; simp [completeBipartiteGraph_adj]
  · intro j₁ j₂ hne r₁ r₂ heq
    obtain ⟨x₁, y₁, h1, ho1⟩ := howner j₁ r₁
    obtain ⟨x₂, y₂, h2, ho2⟩ := howner j₂ r₂
    have hs : s(Sum.inl x₁, Sum.inr y₁) = s(Sum.inl x₂, Sum.inr y₂) :=
      h1.symm.trans (heq.trans h2)
    rcases Sym2.eq_iff.1 hs with ⟨ha', hb'⟩ | ⟨ha', _⟩
    · rw [Sum.inl.injEq] at ha'; rw [Sum.inr.injEq] at hb'
      subst ha'; subst hb'
      exact hne (ho1.symm.trans ho2)
    · cases ha'
  · intro u v huv
    have hlr : ∀ (x : ZMod (2 * a)) (y : Fin (2 * k)),
        ∃ (i : ZMod (2 * a)) (r : ZMod (2 * k)),
          s(Sum.inl x, Sum.inr y) = s(ψ i r, ψ i (r + 1)) := by
      intro x y
      by_cases hy : y.val < 2 * k - 4
      · let t := y.val / 2
        have ht : t ≤ k - 3 := by omega
        by_cases hp_eq : Odd (x - (t : ZMod (2 * a))).val ↔ Odd y.val
        · let i := x - (t : ZMod (2 * a))
          have hbi := hbit_le i
          let r : ZMod (2 * k) := ((2 * t : ℕ) : ZMod (2 * k))
          have hr_val : r.val = 2 * t := ZMod.val_natCast_of_lt (by omega)
          have hre : Even r.val := ⟨t, by omega⟩
          have hr1_val : (r + 1).val = 2 * t + 1 := by
            rw [hval_s, hr_val]; simp [show 2 * t + 1 < 2 * k by omega]
          have hr1_o : ¬ Even (r + 1).val := by rw [hr1_val, Nat.even_iff]; omega
          have hy_eq : (⟨2 * t + bit i, by omega⟩ : Fin (2 * k)) = y := by
            ext; dsimp [t, bit, i]
            split_ifs with hi
            · have hyo : Odd y.val := hp_eq.1 hi; rw [Nat.odd_iff] at hyo; omega
            · have hye : ¬ Odd y.val := fun h ↦ hi (hp_eq.2 h); rw [Nat.odd_iff] at hye; omega
          refine ⟨i, r, ?_⟩
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_o, ↓reduceIte]
          simp only [hr_val, hr1_val, show 2 * t / 2 = t by omega,
            show (2 * t + 1) / 2 = t by omega, ht, ↓reduceIte, i, sub_add_cancel, hy_eq]
        · let i := x - (t : ZMod (2 * a)) - 1
          have hbi := hbit_le i
          let r : ZMod (2 * k) := ((2 * t + 1 : ℕ) : ZMod (2 * k))
          have hr_val : r.val = 2 * t + 1 := ZMod.val_natCast_of_lt (by omega)
          have hro : ¬ Even r.val := by rw [hr_val, Nat.even_iff]; omega
          have hr1_val : (r + 1).val = 2 * t + 2 := by
            rw [hval_s, hr_val]; simp [show 2 * t + 1 + 1 < 2 * k by omega]
          have hr1_e : Even (r + 1).val := ⟨t + 1, by omega⟩
          have hi_odd : Odd i.val ↔ Odd y.val := by
            have h1 : Odd (i + 1).val ↔ ¬ Odd i.val := zmod_odd_val_add_one ha1 i
            have hi1 : i + 1 = x - (t : ZMod (2 * a)) := sub_add_cancel _ _
            rw [hi1] at h1; tauto
          have hy_eq : (⟨2 * t + bit i, by omega⟩ : Fin (2 * k)) = y := by
            ext; dsimp [t, bit]
            split_ifs with hi
            · have hyo : Odd y.val := hi_odd.1 hi; rw [Nat.odd_iff] at hyo; omega
            · have hye : ¬ Odd y.val := fun h ↦ hi (hi_odd.2 h); rw [Nat.odd_iff] at hye; omega
          have hx_eq : i + ((t + 1 : ℕ) : ZMod (2 * a)) = x := by dsimp [i]; push_cast; ring
          refine ⟨i, r, ?_⟩
          rw [Sym2.eq_swap]
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hro, hr1_e, ↓reduceIte]
          simp only [hr_val, hr1_val, show (2 * t + 1) / 2 = t by omega,
            show (2 * t + 2) / 2 = t + 1 by omega, ht, ↓reduceIte, hx_eq, hy_eq]
      · let c : Fin 4 := ⟨y.val - (2 * k - 4), by have := y.isLt; omega⟩
        have hy_c : (⟨2 * k - 4 + c.val, by have := c.isLt; omega⟩ : Fin (2 * k)) = y := by
          ext; dsimp [c]; omega
        rcases hq_cov x c with hc | hc | hc | hc
        · let r : ZMod (2 * k) := ((2 * (k - 2) : ℕ) : ZMod (2 * k))
          have hr_val : r.val = 2 * (k - 2) := ZMod.val_natCast_of_lt (by omega)
          have hre : Even r.val := ⟨k - 2, by omega⟩
          have hr1_val : (r + 1).val = 2 * (k - 2) + 1 := by
            rw [hval_s, hr_val]; simp [show 2 * (k - 2) + 1 < 2 * k by omega]
          have hr1_o : ¬ Even (r + 1).val := by rw [hr1_val, Nat.even_iff]; omega
          refine ⟨i₁ x, r, ?_⟩
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_o, ↓reduceIte]
          simp only [hr_val, hr1_val, show 2 * (k - 2) / 2 = k - 2 by omega,
            show (2 * (k - 2) + 1) / 2 = k - 2 by omega, show ¬ k - 2 ≤ k - 3 by omega,
            ↓reduceIte, i₁, sub_add_cancel, ← hc, hy_c]
        · let r : ZMod (2 * k) := ((2 * (k - 2) + 1 : ℕ) : ZMod (2 * k))
          have hr_val : r.val = 2 * (k - 2) + 1 := ZMod.val_natCast_of_lt (by omega)
          have hro : ¬ Even r.val := by rw [hr_val, Nat.even_iff]; omega
          have hr1_val : (r + 1).val = 2 * (k - 1) := by
            rw [hval_s, hr_val, show 2 * (k - 2) + 1 + 1 = 2 * (k - 1) by omega]
            simp [show 2 * (k - 1) < 2 * k by omega]
          have hr1_e : Even (r + 1).val := ⟨k - 1, by omega⟩
          refine ⟨i₂ x, r, ?_⟩
          rw [Sym2.eq_swap]
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hro, hr1_e, ↓reduceIte]
          simp only [hr_val, hr1_val, show (2 * (k - 2) + 1) / 2 = k - 2 by omega,
            show 2 * (k - 1) / 2 = k - 1 by omega, show ¬ k - 2 ≤ k - 3 by omega,
            ↓reduceIte, i₂, sub_add_cancel, ← hc, hy_c]
        · let r : ZMod (2 * k) := ((2 * (k - 1) : ℕ) : ZMod (2 * k))
          have hr_val : r.val = 2 * (k - 1) := ZMod.val_natCast_of_lt (by omega)
          have hre : Even r.val := ⟨k - 1, by omega⟩
          have hr1_val : (r + 1).val = 2 * (k - 1) + 1 := by
            rw [hval_s, hr_val]; simp [show 2 * (k - 1) + 1 < 2 * k by omega]
          have hr1_o : ¬ Even (r + 1).val := by rw [hr1_val, Nat.even_iff]; omega
          refine ⟨i₂ x, r, ?_⟩
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hre, hr1_o, ↓reduceIte]
          simp only [hr_val, hr1_val, show 2 * (k - 1) / 2 = k - 1 by omega,
            show (2 * (k - 1) + 1) / 2 = k - 1 by omega, show ¬ k - 1 ≤ k - 3 by omega,
            show k - 1 ≠ k - 2 by omega, ↓reduceIte, i₂, sub_add_cancel, ← hc, hy_c]
        · let r : ZMod (2 * k) := ((2 * (k - 1) + 1 : ℕ) : ZMod (2 * k))
          have hr_val : r.val = 2 * (k - 1) + 1 := ZMod.val_natCast_of_lt (by omega)
          have hro : ¬ Even r.val := by rw [hr_val, Nat.even_iff]; omega
          have hr1_val : (r + 1).val = 0 := by
            rw [hval_s, hr_val]; simp [show ¬ 2 * (k - 1) + 1 + 1 < 2 * k by omega]
          have hr1_e : Even (r + 1).val := ⟨0, by omega⟩
          refine ⟨x, r, ?_⟩
          rw [Sym2.eq_swap]
          simp only [ψ, Function.Embedding.coeFn_mk, ψFun, hro, hr1_e, ↓reduceIte]
          simp only [hr_val, hr1_val, show (2 * (k - 1) + 1) / 2 = k - 1 by omega, Nat.zero_div,
            Nat.cast_zero, add_zero, show ¬ k - 1 ≤ k - 3 by omega, show k - 1 ≠ k - 2 by omega,
            ↓reduceIte, ← hc, hy_c]
    rcases u with x | y <;> rcases v with x' | y' <;> simp [completeBipartiteGraph_adj] at huv
    · exact hlr x y'
    · obtain ⟨i, r, hr⟩ := hlr x' y
      exact ⟨i, r, by rw [Sym2.eq_swap]; exact hr⟩

/-- **Bipartite even-cycle decomposition of `K_{2a, 2k}`**: for every `k ≥ 2` and `a` with
`k ≤ 2 * a` (equivalently `2 * a ≥ k` when `k` is even and `2 * a ≥ k + 1` when `k` is odd), the
complete bipartite graph `completeBipartiteGraph (Fin (2 * a)) (Fin (2 * k))` admits a
`cycleGraph (2 * k)`-decomposition. -/
theorem completeBipartite_even_cycle_decomp {a k : ℕ} (hk : 2 ≤ k) (hka : k ≤ 2 * a) :
    (completeBipartiteGraph (Fin (2 * a)) (Fin (2 * k))).HasHDecomposition
      (cycleGraph (2 * k)) := by
  have ha1 : 1 ≤ a := by omega
  have : NeZero a := ⟨by omega⟩
  have : NeZero (2 * a) := ⟨by omega⟩
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hA : Fintype.card (ZMod a × Bool) = Fintype.card (Fin (2 * a)) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin]; omega
    have hB : Fintype.card (Fin k × Bool) = Fintype.card (Fin (2 * k)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]; omega
    exact (completeBipartite_even_cycle_decomp_even hk hk_even hka).congr
      (completeBipartiteGraphCongr (Fintype.equivOfCardEq hA) (Fintype.equivOfCardEq hB)) Iso.refl
  · have hk3 : 3 ≤ k := by rcases hk_odd with ⟨t, rfl⟩; omega
    have hka' : k + 1 ≤ 2 * a := by rcases hk_odd with ⟨t, rfl⟩; omega
    have hA : Fintype.card (ZMod (2 * a)) = Fintype.card (Fin (2 * a)) := by
      rw [ZMod.card, Fintype.card_fin]
    exact (completeBipartite_even_cycle_decomp_odd hk3 hk_odd hka').congr
      (completeBipartiteGraphCongr (Fintype.equivOfCardEq hA) (Equiv.refl _)) Iso.refl

/-! ### Inductive Reduction of the Even Alspach–Gavlas Theorem -/

private def finPairPartner (r : ℕ) (i : Fin (2 * r)) : Fin (2 * r) :=
  ⟨if Even i.val then i.val + 1 else i.val - 1, by
    split_ifs with he
    · rw [Nat.even_iff] at he; have := i.isLt; omega
    · have := i.isLt; omega⟩

private lemma isOneFactor_finPairPartner (r : ℕ) :
    (completeGraph (Fin (2 * r))).IsOneFactor (finPairPartner r) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · ext; dsimp only [finPairPartner]
    by_cases he : Even i.val
    · have ho : ¬ Even (i.val + 1) := by rw [Nat.even_iff] at he ⊢; omega
      simp [he, ho]
    · have he1 : Even (i.val - 1) := by rw [Nat.even_iff] at he ⊢; omega
      have hpos : 1 ≤ i.val := by rw [Nat.even_iff] at he; omega
      simp only [he, ↓reduceIte, he1]; omega
  · simp only [top_adj, ne_eq, finPairPartner, Fin.ext_iff]
    by_cases he : Even i.val
    · simp [he]
    · have hpos : 1 ≤ i.val := by rw [Nat.even_iff] at he; omega
      simp only [he, ↓reduceIte]; omega

private lemma isOneFactor_sum_map {U V : Type*} {μ₁ : U → U} {μ₂ : V → V}
    (h₁ : (completeGraph U).IsOneFactor μ₁) (h₂ : (completeGraph V).IsOneFactor μ₂) :
    (completeGraph (U ⊕ V)).IsOneFactor (Sum.map μ₁ μ₂) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases u with u | v
    · simp [h₁.apply_apply]
    · simp [h₂.apply_apply]
  · rcases u with u | v
    · simpa [top_adj] using h₁.ne u |>.symm
    · simpa [top_adj] using h₂.ne v |>.symm

private lemma completeGraph_sum_sdiff_decomp {U V : Type*} {μ₁ : U → U} {μ₂ : V → V}
    (h₁ : (completeGraph U).IsOneFactor μ₁) (h₂ : (completeGraph V).IsOneFactor μ₂) :
    completeGraph (U ⊕ V) \ (isOneFactor_sum_map h₁ h₂).toSimpleGraph =
      ((completeGraph U \ h₁.toSimpleGraph).map Function.Embedding.inl ⊔
        (completeGraph V \ h₂.toSimpleGraph).map Function.Embedding.inr) ⊔
      completeBipartiteGraph U V := by
  ext u v
  rcases u with u | u <;> rcases v with v | v <;>
    simp [sup_adj, map_adj, completeBipartiteGraph_adj, IsOneFactor.toSimpleGraph_adj]

private lemma dvd_half_step_down {m n : ℕ} (hm_even : Even m) (hn_even : Even n)
    (hm4 : 4 ≤ m) (h2m : 2 * m ≤ n) (hdvd : m ∣ n * (n - 2) / 2) :
    m ∣ (n - m) * (n - m - 2) / 2 := by
  rcases hm_even with ⟨k, hk⟩
  rcases hn_even with ⟨a, ha⟩
  let a' := a - k
  have h1 : n * (n - 2) / 2 = 2 * a * (a - 1) := by
    have hmul : n * (n - 2) = 2 * (2 * a * (a - 1)) := by
      rw [show n = 2 * a by omega]
      zify [show 2 ≤ 2 * a by omega, show 1 ≤ a by omega]
      ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have h2 : (n - m) * (n - m - 2) / 2 = 2 * a' * (a' - 1) := by
    have hmul : (n - m) * (n - m - 2) = 2 * (2 * a' * (a' - 1)) := by
      rw [show n - m = 2 * a' by dsimp [a']; omega]
      zify [show 2 ≤ 2 * a' by dsimp [a']; omega, show 1 ≤ a' by dsimp [a']; omega]
      ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have hdiff : 2 * a * (a - 1) = 2 * a' * (a' - 1) + m * (2 * a' + k - 1) := by
    have ha_eq : a = a' + k := by dsimp [a']; omega
    have hm_eq : m = 2 * k := by omega
    rw [ha_eq, hm_eq]
    zify [show 1 ≤ a' + k by omega, show 1 ≤ a' by omega, show 1 ≤ 2 * a' + k by omega]
    ring
  rw [h1, hdiff] at hdvd
  rw [h2]
  exact (Nat.dvd_add_left ⟨2 * a' + k - 1, rfl⟩).1 hdvd

/-- **Inductive reduction of the even Alspach–Gavlas theorem**: if `completeGraph (Fin y) \ Iy`
admits a `cycleGraph m`-decomposition for every even `y` in the base range `m ≤ y < 2 * m` with
`m ∣ y * (y - 2) / 2` and every `1`-factor `Iy`, then `completeGraph V \ I` admits a
`cycleGraph m`-decomposition for every finite vertex type `V` of even cardinality `n ≥ m` with
`m ∣ n * (n - 2) / 2` and every `1`-factor `I`. -/
theorem even_cycle_decomp_of_base_range {V : Type*} [Fintype V] {I : SimpleGraph V} {m : ℕ}
    (hI : (completeGraph V).IsKFactor I 1)
    (hm_even : Even m) (hn_even : Even (Fintype.card V))
    (hm4 : 4 ≤ m) (hmn : m ≤ Fintype.card V)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 2) / 2)
    (hbase : ∀ (y : ℕ) (Iy : SimpleGraph (Fin y)),
      (completeGraph (Fin y)).IsKFactor Iy 1 → Even y → m ≤ y → y < 2 * m →
      m ∣ y * (y - 2) / 2 → (completeGraph (Fin y) \ Iy).HasHDecomposition (cycleGraph m)) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph m) := by
  have hfin : ∀ n : ℕ, Even n → m ≤ n → m ∣ n * (n - 2) / 2 →
      ∀ (In : SimpleGraph (Fin n)), (completeGraph (Fin n)).IsKFactor In 1 →
      (completeGraph (Fin n) \ In).HasHDecomposition (cycleGraph m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn_ev hmn' hdvd' In hIn
      by_cases hlt : n < 2 * m
      · exact hbase n In hIn hn_ev hmn' hlt hdvd'
      · have h2m : 2 * m ≤ n := by omega
        rcases hm_even with ⟨k, hk⟩
        rcases hn_ev with ⟨a, ha⟩
        have hm_eq : m = 2 * k := by omega
        have hn'_ev : Even (n - m) := ⟨a - k, by omega⟩
        have hn'_eq : n - m = 2 * (a - k) := by omega
        have hμ₁ := isOneFactor_finPairPartner (a - k)
        have hμ₂ := isOneFactor_finPairPartner k
        have hμ := isOneFactor_sum_map hμ₁ hμ₂
        let G₁ : SimpleGraph (Fin (2 * (a - k)) ⊕ Fin (2 * k)) :=
          (completeGraph (Fin (2 * (a - k))) \ hμ₁.toSimpleGraph).map Function.Embedding.inl
        let G₂ : SimpleGraph (Fin (2 * (a - k)) ⊕ Fin (2 * k)) :=
          (completeGraph (Fin (2 * k)) \ hμ₂.toSimpleGraph).map Function.Embedding.inr
        let G₃ : SimpleGraph (Fin (2 * (a - k)) ⊕ Fin (2 * k)) :=
          completeBipartiteGraph (Fin (2 * (a - k))) (Fin (2 * k))
        have hG₁ : G₁.HasHDecomposition (cycleGraph m) := by
          apply hasHDecomposition_map_embedding
          have hsub := ih (n - m) (by omega) hn'_ev (by omega)
            (dvd_half_step_down ⟨k, hk⟩ ⟨a, ha⟩ hm4 h2m hdvd')
          have hcard1 : Fintype.card (Fin (2 * (a - k))) = Fintype.card (Fin (n - m)) := by
            simp [hn'_eq]
          have hI1' := hμ₁.isKFactor_toSimpleGraph.congr
            (Iso.completeGraph (Fintype.equivOfCardEq hcard1))
          obtain ⟨e1⟩ := completeGraph_sdiff_iso_of_isKFactor_one hcard1.symm
            hI1' hμ₁.isKFactor_toSimpleGraph
          exact (hsub _ hI1').congr e1 Iso.refl
        have hG₂ : G₂.HasHDecomposition (cycleGraph m) := by
          apply hasHDecomposition_map_embedding
          have hw := walecki_even_hasHDecomposition (V := Fin (2 * k))
            (by rw [Fintype.card_fin]; exact ⟨k, by omega⟩)
            (by rw [Fintype.card_fin]; omega) hμ₂.isKFactor_toSimpleGraph
          rw [Fintype.card_fin] at hw
          exact hw.congr Iso.refl (hm_eq.symm ▸ Iso.refl)
        have hG₃ : G₃.HasHDecomposition (cycleGraph m) := by
          have hb := completeBipartite_even_cycle_decomp (a := a - k) (k := k)
            (by omega) (by omega)
          exact hb.congr Iso.refl (hm_eq.symm ▸ Iso.refl)
        have hdisj₁₂ : Disjoint G₁ G₂ := by
          rw [disjoint_iff_inf_le]
          intro u v ⟨h1, h2⟩
          simp only [G₁, G₂, map_adj] at h1 h2
          rcases h1 with ⟨_, _, _, rfl, _⟩
          rcases h2 with ⟨_, _, _, h, _⟩
          cases h
        have hdisj₁₂₃ : Disjoint (G₁ ⊔ G₂) G₃ := by
          rw [disjoint_iff_inf_le]
          intro u v ⟨h12, h3⟩
          rw [sup_adj] at h12
          rcases h12 with h1 | h2
          · simp only [G₁, map_adj] at h1
            rcases h1 with ⟨_, _, _, rfl, rfl⟩
            simp [G₃, completeBipartiteGraph_adj] at h3
          · simp only [G₂, map_adj] at h2
            rcases h2 with ⟨_, _, _, rfl, rfl⟩
            simp [G₃, completeBipartiteGraph_adj] at h3
        have hsum_decomp :
            (completeGraph (Fin (2 * (a - k)) ⊕ Fin (2 * k)) \
              hμ.toSimpleGraph).HasHDecomposition (cycleGraph m) := by
          rw [completeGraph_sum_sdiff_decomp hμ₁ hμ₂]
          exact hasHDecomposition_sup_of_disjoint hdisj₁₂₃
            (hasHDecomposition_sup_of_disjoint hdisj₁₂ hG₁ hG₂) hG₃
        have hcard_sum : Fintype.card (Fin (2 * (a - k)) ⊕ Fin (2 * k)) =
            Fintype.card (Fin n) := by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
        obtain ⟨e⟩ := completeGraph_sdiff_iso_of_isKFactor_one hcard_sum
          hμ.isKFactor_toSimpleGraph hIn
        exact hsum_decomp.congr e Iso.refl
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hIfin : (completeGraph (Fin (Fintype.card V))).IsKFactor (I.map eV.toEmbedding) 1 :=
    hI.congr (Iso.completeGraph eV)
  obtain ⟨eG⟩ := completeGraph_sdiff_iso_of_isKFactor_one (Fintype.card_fin (Fintype.card V))
    hIfin hI
  exact (hfin (Fintype.card V) hn_even hmn hdvd _ hIfin).congr eG Iso.refl

end PaperLib.SimpleGraph
