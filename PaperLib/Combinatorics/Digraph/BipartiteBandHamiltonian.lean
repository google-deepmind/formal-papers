module

public import PaperLib.Combinatorics.Digraph.CycleFactorization

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian Cycle Factorizations of Bipartite Band and Matching-Deleted Digraphs

This module develops permutation-cycle period helpers for bipartite lifts and proves explicit
spanning directed `(2 * n)`-cycle factorizations for:

1. **Bipartite shift-pair digraphs (`Digraph.bipartiteShiftPair`)**: for every `n ≥ 2` and every
   shift `a : ℕ`, the bidirected bipartite shift-pair digraph on `Bool × Fin n` connecting
   `(false, x)` and `(true, y)` whenever `y ≡ x + a` or `y ≡ x + a + 1 (mod n)` decomposes into
   `2` arc-disjoint spanning directed `(2 * n)`-cycle factors.
2. **Five-band bipartite digraphs (`Digraph.bipartiteBandFive`)**: for every even `n ≥ 8`, the
   bidirected bipartite band digraph on `Bool × Fin n` with shifts `{-2, -1, 0, 1, 2} (mod n)`
   decomposes into `5` arc-disjoint spanning directed `(2 * n)`-cycle factors.
3. **Complete bipartite digraph minus a matching (`Digraph.completeBipartiteMinusMatching`)**:
   for every `n ≥ 7`, the bidirected complete bipartite digraph on `Bool × Fin n` minus the
   identity matching `(false, x) ↔ (true, x)` decomposes into `n - 1` arc-disjoint spanning
   directed `(2 * n)`-cycle factors.

All results are proved purely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Digraph.completeBipartiteMinusMatching`, `Digraph.completeBipartiteMinusMatching_adj`
- `Digraph.bipartiteShiftPair`, `Digraph.bipartiteShiftPair_adj`
- `Digraph.bipartiteBandFive`, `Digraph.bipartiteBandFive_adj`
- `Digraph.bipartitePerm`, `Digraph.bipartitePerm_false`, `Digraph.bipartitePerm_true`,
  `Digraph.bipartitePerm_symm_false`, `Digraph.bipartitePerm_symm_true`,
  `Digraph.minimalPeriod_conj_fin_add_one`, `Digraph.minimalPeriod_bipartite_of_twoStep`,
  `Digraph.isDirectedCycleFactor_of_perm`
- `Digraph.bipartiteShiftPair_decomp`
- `Digraph.bipartiteBandFive_decomp`
- `Digraph.completeBipartiteMinusMatching_hamiltonian_decomp`,
  `Digraph.completeBipartiteMinusMatching_hasDirectedCycleFactorization`

## References

* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

/-! ### Bipartite digraph definitions -/

/-- The bidirected complete bipartite digraph on `Bool × Fin n` minus the identity matching
`(false, x) ↔ (true, x)`. -/
def completeBipartiteMinusMatching (n : ℕ) : Digraph (Bool × Fin n) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 ≠ v.2

@[simp]
theorem completeBipartiteMinusMatching_adj {n : ℕ} (u v : Bool × Fin n) :
    (completeBipartiteMinusMatching n).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 := by rfl

/-- The bidirected bipartite shift-pair digraph on `Bool × Fin n` connecting `(false, x)` and
`(true, y)` in both directions whenever `y ≡ x + a` or `y ≡ x + a + 1 (mod n)`. -/
def bipartiteShiftPair (n a : ℕ) : Digraph (Bool × Fin n) where
  Adj u v :=
    (u.1 = false ∧ v.1 = true ∧
      (v.2.val = (u.2.val + a) % n ∨ v.2.val = (u.2.val + a + 1) % n)) ∨
    (u.1 = true ∧ v.1 = false ∧
      (u.2.val = (v.2.val + a) % n ∨ u.2.val = (v.2.val + a + 1) % n))

@[simp]
theorem bipartiteShiftPair_adj {n a : ℕ} (u v : Bool × Fin n) :
    (bipartiteShiftPair n a).Adj u v ↔
      (u.1 = false ∧ v.1 = true ∧
        (v.2.val = (u.2.val + a) % n ∨ v.2.val = (u.2.val + a + 1) % n)) ∨
      (u.1 = true ∧ v.1 = false ∧
        (u.2.val = (v.2.val + a) % n ∨ u.2.val = (v.2.val + a + 1) % n)) := by rfl

/-- The bidirected five-band bipartite digraph on `Bool × Fin n` connecting `(false, x)` and
`(true, y)` in both directions whenever their residues differ by an element of
`{-2, -1, 0, 1, 2}` modulo `n`. -/
def bipartiteBandFive (n : ℕ) : Digraph (Bool × Fin n) where
  Adj u v :=
    u.1 ≠ v.1 ∧
      ∃ d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ((u.2.val : ℤ) + d) % (n : ℤ) = (v.2.val : ℤ)

@[simp]
theorem bipartiteBandFive_adj {n : ℕ} (u v : Bool × Fin n) :
    (bipartiteBandFive n).Adj u v ↔
      u.1 ≠ v.1 ∧
        ∃ d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ((u.2.val : ℤ) + d) % (n : ℤ) = (v.2.val : ℤ) := by
  rfl

/-! ### Permutation-cycle and bipartite-lift helpers -/

/-- The bipartite permutation on `Bool × α` sending `(false, x)` to `(true, g x)` and `(true, y)`
to `(false, h y)`. -/
def bipartitePerm {α : Type*} (g h : Equiv.Perm α) : Equiv.Perm (Bool × α) where
  toFun p := match p.1 with | false => (true, g p.2) | true => (false, h p.2)
  invFun p := match p.1 with | false => (true, h.symm p.2) | true => (false, g.symm p.2)
  left_inv p := by rcases p with ⟨_ | _, x⟩ <;> simp
  right_inv p := by rcases p with ⟨_ | _, x⟩ <;> simp

@[simp]
theorem bipartitePerm_false {α : Type*} (g h : Equiv.Perm α) (x : α) :
    bipartitePerm g h (false, x) = (true, g x) := by rfl

@[simp]
theorem bipartitePerm_true {α : Type*} (g h : Equiv.Perm α) (x : α) :
    bipartitePerm g h (true, x) = (false, h x) := by rfl

@[simp]
theorem bipartitePerm_symm_false {α : Type*} (g h : Equiv.Perm α) (x : α) :
    (bipartitePerm g h).symm (false, x) = (true, h.symm x) := by rfl

@[simp]
theorem bipartitePerm_symm_true {α : Type*} (g h : Equiv.Perm α) (x : α) :
    (bipartitePerm g h).symm (true, x) = (false, g.symm x) := by rfl

/-- If a permutation `σ` on `V` is conjugated via `e : Fin n ≃ V` to the cyclic shift
`i ↦ (i + 1) % n`, then every vertex has minimal period `n`. -/
theorem minimalPeriod_conj_fin_add_one {V : Type*} {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm V) (e : Fin n ≃ V)
    (hstep : ∀ i : Fin n, σ (e i) = e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :
    ∀ v : V, Function.minimalPeriod σ v = n := by
  have hiter : ∀ (k : ℕ) (i : Fin n),
      (σ^[k]) (e i) = e ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    induction k with
    | zero =>
      intro i
      simp only [Function.iterate_zero, id_eq, add_zero]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, hstep]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod, add_assoc]
  intro v
  set i : Fin n := e.symm v
  have hv : e i = v := e.apply_symm_apply v
  have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt σ k v ↔ n ∣ k := by
    intro k
    rw [← hv, Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    constructor
    · intro h
      have hval : (i.val + k) % n = i.val := congrArg Fin.val (e.injective h)
      have hdiv := Nat.div_add_mod (i.val + k) n
      exact ⟨(i.val + k) / n, by omega⟩
    · rintro ⟨q, rfl⟩
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdvd1 : Function.minimalPeriod σ v ∣ n :=
    ((hper_iff n).mpr dvd_rfl).minimalPeriod_dvd
  have hdvd2 : n ∣ Function.minimalPeriod σ v :=
    (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod σ v)
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma bipartitePerm_iterate_two_mul {α : Type*} (g h : Equiv.Perm α) (k : ℕ) (x : α) :
    ((bipartitePerm g h)^[2 * k]) (false, x) = (false, ((g.trans h)^[k]) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, bipartitePerm_false, bipartitePerm_true,
      Function.iterate_succ_apply']
    rfl

private lemma bipartitePerm_iterate_two_mul_succ {α : Type*} (g h : Equiv.Perm α) (k : ℕ) (x : α) :
    ((bipartitePerm g h)^[2 * k + 1]) (false, x) = (true, g (((g.trans h)^[k]) x)) := by
  rw [Function.iterate_succ_apply', bipartitePerm_iterate_two_mul, bipartitePerm_false]

private lemma minimalPeriod_perm_apply {V : Type*} (σ : Equiv.Perm V) (v : V) :
    Function.minimalPeriod σ (σ v) = Function.minimalPeriod σ v := by
  have hiff : ∀ k : ℕ, Function.IsPeriodicPt σ k (σ v) ↔ Function.IsPeriodicPt σ k v := by
    intro k
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']
    exact σ.injective.eq_iff
  have hdvd1 : Function.minimalPeriod σ (σ v) ∣ Function.minimalPeriod σ v :=
    ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod σ v)).minimalPeriod_dvd
  have hdvd2 : Function.minimalPeriod σ v ∣ Function.minimalPeriod σ (σ v) :=
    ((hiff _).mp (Function.isPeriodicPt_minimalPeriod σ (σ v))).minimalPeriod_dvd
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- If the two-step permutation `g.trans h` has minimal period `n ≥ 1` at every point, then
`bipartitePerm g h` has minimal period `2 * n` at every point of `Bool × α`. -/
theorem minimalPeriod_bipartite_of_twoStep {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (g h : Equiv.Perm α) (hper : ∀ u : α, Function.minimalPeriod (g.trans h) u = n) :
    ∀ v : Bool × α, Function.minimalPeriod (bipartitePerm g h) v = 2 * n := by
  have hfalse : ∀ x : α, Function.minimalPeriod (bipartitePerm g h) (false, x) = 2 * n := by
    intro x
    have h2n : Function.IsPeriodicPt (bipartitePerm g h) (2 * n) (false, x) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, bipartitePerm_iterate_two_mul]
      have hx : Function.IsPeriodicPt (g.trans h) n x := by
        rw [← hper x]
        exact Function.isPeriodicPt_minimalPeriod (g.trans h) x
      rw [hx.eq]
    have hdvd1 : Function.minimalPeriod (bipartitePerm g h) (false, x) ∣ 2 * n :=
      h2n.minimalPeriod_dvd
    set m := Function.minimalPeriod (bipartitePerm g h) (false, x)
    have h2n_pos : 0 < 2 * n := by omega
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdvd1 h2n_pos
    have hm_per : Function.IsPeriodicPt (bipartitePerm g h) m (false, x) :=
      Function.isPeriodicPt_minimalPeriod (bipartitePerm g h) (false, x)
    have hm_even : Even m := by
      rcases Nat.even_or_odd m with he | ⟨k, hk⟩
      · exact he
      · exfalso
        rw [Function.IsPeriodicPt, Function.IsFixedPt, hk, bipartitePerm_iterate_two_mul_succ]
          at hm_per
        exact Bool.noConfusion (congrArg Prod.fst hm_per)
    obtain ⟨k, hk⟩ := hm_even
    have hk2 : m = 2 * k := by omega
    have hkx : Function.IsPeriodicPt (g.trans h) k x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, hk2, bipartitePerm_iterate_two_mul] at hm_per
      exact congrArg Prod.snd hm_per
    have hnk : n ∣ k := by
      rw [← hper x]
      exact hkx.minimalPeriod_dvd
    have hdvd2 : 2 * n ∣ m := by
      rw [hk2]
      exact Nat.mul_dvd_mul_left 2 hnk
    exact le_antisymm (Nat.le_of_dvd h2n_pos hdvd1) (Nat.le_of_dvd hm_pos hdvd2)
  rintro ⟨_ | _, x⟩
  · exact hfalse x
  · have hEq : (true, x) = bipartitePerm g h (false, g.symm x) := by simp
    rw [hEq, minimalPeriod_perm_apply]
    exact hfalse (g.symm x)

/-- Any directed `1`-factor permutation `σ` of `D` whose every vertex has minimal period `m ≥ 2`
generates a spanning directed `m`-cycle factor of `D`. -/
theorem isDirectedCycleFactor_of_perm {V : Type*} [Nonempty V] {D : Digraph V} {m : ℕ}
    (hm : 2 ≤ m) (σ : Equiv.Perm V) (harc : ∀ v, D.Adj v (σ v))
    (hper : ∀ v, Function.minimalPeriod σ v = m) :
    D.IsDirectedCycleFactor m ⟨fun u v ↦ v = σ u⟩ :=
  (isDirectedCycleFactor_iff_exists_perm hm).mpr ⟨σ, isOneFactor_iff.mpr harc, hper, rfl⟩

/-! ### Private decomposition characterization helpers -/

private lemma isArcDecomposition_iff_adj {V ι : Type*} {D : Digraph V} {H : ι → Digraph V} :
    D.IsArcDecomposition H ↔
      (∀ i j, i ≠ j → ∀ u v, ¬ ((H i).Adj u v ∧ (H j).Adj u v)) ∧
        ∀ u v, D.Adj u v ↔ ∃ i, (H i).Adj u v := by
  rw [isArcDecomposition_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h i j hij u v ⟨hi, hj⟩ ↦ ?_, fun h i j hij ↦ ?_⟩
    · have hbot : (H i ⊓ H j).Adj u v := ⟨hi, hj⟩
      rw [(h hij).eq_bot] at hbot
      exact hbot
    · dsimp only
      rw [disjoint_iff]
      ext u v
      simp only [inf_adj, bot_adj, iff_false]
      exact h i j hij u v
  · refine ⟨fun h u v ↦ by rw [← h, iSup_adj], fun h ↦ ?_⟩
    ext u v
    rw [iSup_adj, h u v]

private lemma nat_add_mod_eq_imp_eq {n x a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (x + a) % n = (x + b) % n) : a = b := by
  have hx : x % n < n := Nat.mod_lt x (by omega)
  have h1 : (x + a) % n = if x % n + a < n then x % n + a else x % n + a - n := by
    rw [← Nat.mod_add_mod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show x % n + a = (x % n + a - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (x + b) % n = if x % n + b < n then x % n + b else x % n + b - n := by
    rw [← Nat.mod_add_mod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show x % n + b = (x % n + b - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma natShift_eq_ite {n : ℕ} (x y : Fin n) :
    (y.val + n - x.val) % n = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  have hx := x.isLt; have hy := y.isLt
  split_ifs with hle
  · rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma natShift_add_eq {n : ℕ} (x y : Fin n) :
    (x.val + (y.val + n - x.val) % n) % n = y.val := by
  have hx := x.isLt; have hy := y.isLt
  rw [natShift_eq_ite]
  split_ifs with hle
  · rw [show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt hy]
  · rw [show x.val + (y.val + n - x.val) = y.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy]

private lemma natShift_eq_iff {n : ℕ} (x y : Fin n) {k : ℕ} (hk : k < n) :
    y.val = (x.val + k) % n ↔ (y.val + n - x.val) % n = k := by
  have hn : 0 < n := by omega
  constructor
  · intro h
    exact nat_add_mod_eq_imp_eq (Nat.mod_lt _ hn) hk ((natShift_add_eq x y).trans h)
  · rintro rfl
    exact (natShift_add_eq x y).symm

/-! ### Shift-pair Hamiltonian cycle decomposition -/

private def shiftPerm (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.val + k) % n, Nat.mod_lt _ (by omega)⟩
  invFun y := ⟨(y.val + (n - k % n)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hlt : k % n < n := Nat.mod_lt k (by omega)
    have hdiv := Nat.div_add_mod k n
    have hmul : n * (k / n + 1) = n * (k / n) + n := Nat.mul_succ n (k / n)
    have hEq : x.val + k + (n - k % n) = x.val + n * (k / n + 1) := by omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hlt : k % n < n := Nat.mod_lt k (by omega)
    have hdiv := Nat.div_add_mod k n
    have hmul : n * (k / n + 1) = n * (k / n) + n := Nat.mul_succ n (k / n)
    have hEq : y.val + (n - k % n) + k = y.val + n * (k / n + 1) := by omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

private lemma shiftPerm_val (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (x : Fin n) :
    (shiftPerm n hn k x).val = (x.val + k) % n := rfl

private lemma shiftPerm_symm_eq (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (y : Fin n) :
    (((shiftPerm n hn k).symm y).val + k) % n = y.val := by
  have h := congrArg Fin.val ((shiftPerm n hn k).apply_symm_apply y)
  rw [shiftPerm_val] at h
  exact h

/-- For every `n ≥ 2` and every `a : ℕ`, the bidirected bipartite shift-pair digraph
`bipartiteShiftPair n a` decomposes into `2` arc-disjoint spanning directed `(2 * n)`-cycle
factors. -/
theorem bipartiteShiftPair_decomp {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    ∃ F : Fin 2 → Digraph (Bool × Fin n),
      (bipartiteShiftPair n a).IsArcDecomposition F ∧
      ∀ i, (bipartiteShiftPair n a).IsDirectedCycleFactor (2 * n) (F i) := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Bool × Fin n) := ⟨(false, ⟨0, by omega⟩)⟩
  let g₀ : Equiv.Perm (Fin n) := shiftPerm n hn1 a
  let h₀ : Equiv.Perm (Fin n) := (shiftPerm n hn1 (a + 1)).symm
  let g₁ : Equiv.Perm (Fin n) := shiftPerm n hn1 (a + 1)
  let h₁ : Equiv.Perm (Fin n) := (shiftPerm n hn1 a).symm
  let σ : Fin 2 → Equiv.Perm (Bool × Fin n) :=
    fun i ↦ if i.val = 0 then bipartitePerm g₀ h₀ else bipartitePerm g₁ h₁
  let F : Fin 2 → Digraph (Bool × Fin n) := fun i ↦ ⟨fun u v ↦ v = σ i u⟩
  have hmod_ne : ∀ x : Fin n, (x.val + a) % n ≠ (x.val + a + 1) % n := by
    intro x hEq
    have h1 := Nat.mod_lt (x.val + a) (by omega : 0 < n)
    have h2 : (x.val + a + 1) % n = ((x.val + a) % n + 1) % n := by rw [Nat.mod_add_mod]
    rw [h2] at hEq
    by_cases hlt : (x.val + a) % n + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hEq; omega
    · rw [show (x.val + a) % n + 1 = n by omega, Nat.mod_self] at hEq; omega
  have hdisj01 : ∀ u : Bool × Fin n, bipartitePerm g₀ h₀ u ≠ bipartitePerm g₁ h₁ u := by
    rintro ⟨_ | _, x⟩ hEq
    · have hx : g₀ x = g₁ x := congrArg Prod.snd hEq
      have hv : (x.val + a) % n = (x.val + a + 1) % n := by
        simpa [g₀, g₁, shiftPerm_val, add_assoc] using congrArg Fin.val hx
      exact hmod_ne x hv
    · have hy : h₀ x = h₁ x := congrArg Prod.snd hEq
      have h1' : ((h₀ x).val + (a + 1)) % n = x.val := shiftPerm_symm_eq n hn1 (a + 1) x
      have h2' : ((h₁ x).val + a) % n = x.val := shiftPerm_symm_eq n hn1 a x
      rw [hy] at h1'
      exact hmod_ne (h₁ x) (by rw [h2', ← h1', add_assoc])
  have hdecomp : (bipartiteShiftPair n a).IsArcDecomposition F := by
    rw [isArcDecomposition_iff_adj]
    refine ⟨?_, ?_⟩
    · intro i j hij u v ⟨hi, hj⟩
      have hEq : σ i u = σ j u := hi.symm.trans hj
      fin_cases i <;> fin_cases j <;> dsimp only [σ] at hEq
      · exact hij rfl
      · exact hdisj01 u hEq
      · exact hdisj01 u hEq.symm
      · exact hij rfl
    · intro u v
      constructor
      · intro huv
        rw [bipartiteShiftPair_adj] at huv
        rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
        · simp at huv
        · rcases huv with ⟨-, -, h0 | h1⟩ | ⟨hfalse, -⟩
          · refine ⟨0, Prod.ext rfl (Fin.ext ?_)⟩
            simpa [σ, g₀, shiftPerm_val] using h0
          · refine ⟨1, Prod.ext rfl (Fin.ext ?_)⟩
            simpa [σ, g₁, shiftPerm_val, add_assoc] using h1
          · exact Bool.noConfusion hfalse
        · rcases huv with ⟨hfalse, -⟩ | ⟨-, -, h0 | h1⟩
          · exact Bool.noConfusion hfalse
          · refine ⟨1, Prod.ext rfl ?_⟩
            have hg : shiftPerm n hn1 a y = x := Fin.ext h0.symm
            exact (Equiv.eq_symm_apply _).mpr hg
          · refine ⟨0, Prod.ext rfl ?_⟩
            have hg : shiftPerm n hn1 (a + 1) y = x := by
              apply Fin.ext
              rw [shiftPerm_val, ← add_assoc]
              exact h1.symm
            exact (Equiv.eq_symm_apply _).mpr hg
        · simp at huv
      · rintro ⟨i, rfl⟩
        fin_cases i <;> rcases u with ⟨_ | _, x⟩
        · left; refine ⟨rfl, rfl, Or.inl ?_⟩
          simp [σ, g₀, shiftPerm_val]
        · right; refine ⟨rfl, rfl, Or.inr ?_⟩
          have h := shiftPerm_symm_eq n hn1 (a + 1) x
          simpa [σ, h₀, add_assoc] using h.symm
        · left; refine ⟨rfl, rfl, Or.inr ?_⟩
          simp [σ, g₁, shiftPerm_val, add_assoc]
        · right; refine ⟨rfl, rfl, Or.inl ?_⟩
          have h := shiftPerm_symm_eq n hn1 a x
          simpa [σ, h₁] using h.symm
  have hfac : ∀ i, (bipartiteShiftPair n a).IsDirectedCycleFactor (2 * n) (F i) := by
    intro i
    refine isDirectedCycleFactor_of_perm (by omega) (σ i) (fun v ↦ ?_) ?_
    · exact hdecomp.adj_iff.mpr ⟨i, rfl⟩
    · fin_cases i
      · change ∀ v, Function.minimalPeriod (bipartitePerm g₀ h₀) v = 2 * n
        refine minimalPeriod_bipartite_of_twoStep hn1 g₀ h₀ ?_
        let eRev : Fin n ≃ Fin n :=
          { toFun := fun k ↦ ⟨(n - k.val) % n, Nat.mod_lt _ (by omega)⟩
            invFun := fun k ↦ ⟨(n - k.val) % n, Nat.mod_lt _ (by omega)⟩
            left_inv := fun k ↦ by
              apply Fin.ext; dsimp only
              by_cases hk : k.val = 0
              · simp [hk]
              · have h1 : n - k.val < n := by omega
                rw [Nat.mod_eq_of_lt h1, show n - (n - k.val) = k.val by omega,
                  Nat.mod_eq_of_lt k.isLt]
            right_inv := fun k ↦ by
              apply Fin.ext; dsimp only
              by_cases hk : k.val = 0
              · simp [hk]
              · have h1 : n - k.val < n := by omega
                rw [Nat.mod_eq_of_lt h1, show n - (n - k.val) = k.val by omega,
                  Nat.mod_eq_of_lt k.isLt] }
        refine minimalPeriod_conj_fin_add_one hn1 (g₀.trans h₀) eRev (fun k ↦ ?_)
        apply (shiftPerm n hn1 (a + 1)).injective
        apply Fin.ext
        change (shiftPerm n hn1 (a + 1) (h₀ (g₀ (eRev k)))).val = _
        rw [Equiv.apply_symm_apply]
        simp only [g₀, shiftPerm_val, eRev, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        by_cases hk0 : k.val = 0
        · simp only [hk0, Nat.sub_zero, zero_add]
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), show n - 1 + (a + 1) = n + a by omega]
        · by_cases hktop : k.val + 1 = n
          · rw [hktop, Nat.mod_self, Nat.sub_zero,
              show n - k.val + a = 1 + a by omega,
              show n + (a + 1) = (1 + a) + n by omega, Nat.add_mod_right]
          · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n)]
            congr 1
            omega
      · change ∀ v, Function.minimalPeriod (bipartitePerm g₁ h₁) v = 2 * n
        refine minimalPeriod_bipartite_of_twoStep hn1 g₁ h₁ ?_
        refine minimalPeriod_conj_fin_add_one hn1 (g₁.trans h₁) (Equiv.refl (Fin n)) (fun k ↦ ?_)
        apply (shiftPerm n hn1 a).injective
        apply Fin.ext
        change (shiftPerm n hn1 a (h₁ (g₁ k))).val = _
        rw [Equiv.apply_symm_apply]
        simp only [g₁, shiftPerm_val, Equiv.refl_apply]
        rw [Nat.mod_add_mod]
        congr 1
        omega
  exact ⟨F, hdecomp, hfac⟩

/-! ### Five-band bipartite Hamiltonian cycle decomposition -/

private lemma int_add_emod_toNat {n u : ℕ} {d : ℤ} (hn : 8 ≤ n) (hu : u < n)
    (hd : -2 ≤ d ∧ d ≤ 2) :
    ((((u : ℤ) + d) % (n : ℤ)).toNat : ℤ) =
      if (u : ℤ) + d < 0 then (u : ℤ) + d + n
      else if (n : ℤ) ≤ (u : ℤ) + d then (u : ℤ) + d - n
      else (u : ℤ) + d := by
  have h0 : 0 ≤ ((u : ℤ) + d) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  rw [Int.toNat_of_nonneg h0]
  split_ifs with h1 h2
  · calc
      ((u : ℤ) + d) % (n : ℤ)
          = ((u : ℤ) + d + n + (-1) * n) % (n : ℤ) := by ring_nf
      _ = ((u : ℤ) + d + n) % (n : ℤ) := Int.add_mul_emod_self_right _ _ _
      _ = (u : ℤ) + d + n := Int.emod_eq_of_lt (by omega) (by omega)
  · calc
      ((u : ℤ) + d) % (n : ℤ)
          = ((u : ℤ) + d - n + 1 * n) % (n : ℤ) := by ring_nf
      _ = ((u : ℤ) + d - n) % (n : ℤ) := Int.add_mul_emod_self_right _ _ _
      _ = (u : ℤ) + d - n := Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma int_add_emod_toNat_eq {n u m : ℕ} {d : ℤ} (hn : 8 ≤ n) (hu : u < n)
    (hd : -2 ≤ d ∧ d ≤ 2) (hmlt : m < n)
    (hm : (m : ℤ) = (u : ℤ) + d ∨ (m : ℤ) = (u : ℤ) + d + n ∨ (m : ℤ) = (u : ℤ) + d - n) :
    (((u : ℤ) + d) % (n : ℤ)).toNat = m := by
  have h := int_add_emod_toNat hn hu hd
  split_ifs at h <;> omega

private def bandFiveRow (u : ℕ) : Fin 6 :=
  if u = 0 then 0
  else if u = 1 then 1
  else if u = 2 then 2
  else if u = 3 then 3
  else if u % 2 = 0 then 4
  else 5

private def bandFiveDTable : Fin 6 → Fin 5 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => -2 | ⟨0, _⟩, ⟨1, _⟩ =>  0 | ⟨0, _⟩, ⟨2, _⟩ => -1
  | ⟨0, _⟩, ⟨3, _⟩ =>  1 | ⟨0, _⟩, ⟨4, _⟩ =>  2
  | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ =>  2 | ⟨1, _⟩, ⟨2, _⟩ =>  1
  | ⟨1, _⟩, ⟨3, _⟩ => -2 | ⟨1, _⟩, ⟨4, _⟩ =>  0
  | ⟨2, _⟩, ⟨0, _⟩ => -1 | ⟨2, _⟩, ⟨1, _⟩ =>  0 | ⟨2, _⟩, ⟨2, _⟩ =>  2
  | ⟨2, _⟩, ⟨3, _⟩ => -2 | ⟨2, _⟩, ⟨4, _⟩ =>  1
  | ⟨3, _⟩, ⟨0, _⟩ =>  0 | ⟨3, _⟩, ⟨1, _⟩ =>  2 | ⟨3, _⟩, ⟨2, _⟩ => -2
  | ⟨3, _⟩, ⟨3, _⟩ => -1 | ⟨3, _⟩, ⟨4, _⟩ =>  1
  | ⟨4, _⟩, ⟨0, _⟩ => -2 | ⟨4, _⟩, ⟨1, _⟩ =>  0 | ⟨4, _⟩, ⟨2, _⟩ =>  2
  | ⟨4, _⟩, ⟨3, _⟩ => -1 | ⟨4, _⟩, ⟨4, _⟩ =>  1
  | ⟨5, _⟩, ⟨0, _⟩ =>  0 | ⟨5, _⟩, ⟨1, _⟩ =>  2 | ⟨5, _⟩, ⟨2, _⟩ => -2
  | ⟨5, _⟩, ⟨3, _⟩ => -1 | ⟨5, _⟩, ⟨4, _⟩ =>  1

private def bandFiveETable : Fin 6 → Fin 5 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ =>  0 | ⟨0, _⟩, ⟨1, _⟩ => -2 | ⟨0, _⟩, ⟨2, _⟩ =>  2
  | ⟨0, _⟩, ⟨3, _⟩ => -1 | ⟨0, _⟩, ⟨4, _⟩ =>  1
  | ⟨1, _⟩, ⟨0, _⟩ =>  2 | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => -2
  | ⟨1, _⟩, ⟨3, _⟩ =>  0 | ⟨1, _⟩, ⟨4, _⟩ =>  1
  | ⟨2, _⟩, ⟨0, _⟩ =>  0 | ⟨2, _⟩, ⟨1, _⟩ => -1 | ⟨2, _⟩, ⟨2, _⟩ => -2
  | ⟨2, _⟩, ⟨3, _⟩ =>  2 | ⟨2, _⟩, ⟨4, _⟩ =>  1
  | ⟨3, _⟩, ⟨0, _⟩ =>  2 | ⟨3, _⟩, ⟨1, _⟩ =>  0 | ⟨3, _⟩, ⟨2, _⟩ => -2
  | ⟨3, _⟩, ⟨3, _⟩ => -1 | ⟨3, _⟩, ⟨4, _⟩ =>  1
  | ⟨4, _⟩, ⟨0, _⟩ =>  0 | ⟨4, _⟩, ⟨1, _⟩ => -2 | ⟨4, _⟩, ⟨2, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ =>  2 | ⟨4, _⟩, ⟨4, _⟩ =>  1
  | ⟨5, _⟩, ⟨0, _⟩ =>  2 | ⟨5, _⟩, ⟨1, _⟩ =>  0 | ⟨5, _⟩, ⟨2, _⟩ => -1
  | ⟨5, _⟩, ⟨3, _⟩ => -2 | ⟨5, _⟩, ⟨4, _⟩ =>  1

private def bandFiveDShift (f : Fin 5) (u : ℕ) : ℤ := bandFiveDTable (bandFiveRow u) f

private def bandFiveEShift (f : Fin 5) (v : ℕ) : ℤ := bandFiveETable (bandFiveRow v) f

private lemma bandFiveDTable_mem : ∀ r f, bandFiveDTable r f ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  decide

private lemma bandFiveETable_mem : ∀ r f, bandFiveETable r f ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  decide

private lemma bandFiveDTable_inj :
    ∀ r f₁ f₂, bandFiveDTable r f₁ = bandFiveDTable r f₂ → f₁ = f₂ := by decide

private lemma bandFiveETable_inj :
    ∀ r f₁ f₂, bandFiveETable r f₁ = bandFiveETable r f₂ → f₁ = f₂ := by decide

private lemma bandFiveDTable_surj :
    ∀ r, ∀ d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∃ f, bandFiveDTable r f = d := by decide

private lemma bandFiveETable_surj :
    ∀ r, ∀ e ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∃ f, bandFiveETable r f = e := by decide

private lemma bandFiveDShift_bounds (f : Fin 5) (u : ℕ) :
    -2 ≤ bandFiveDShift f u ∧ bandFiveDShift f u ≤ 2 := by
  have h := bandFiveDTable_mem (bandFiveRow u) f
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  change -2 ≤ bandFiveDTable (bandFiveRow u) f ∧ bandFiveDTable (bandFiveRow u) f ≤ 2
  omega

private lemma bandFiveEShift_bounds (f : Fin 5) (v : ℕ) :
    -2 ≤ bandFiveEShift f v ∧ bandFiveEShift f v ≤ 2 := by
  have h := bandFiveETable_mem (bandFiveRow v) f
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  change -2 ≤ bandFiveETable (bandFiveRow v) f ∧ bandFiveETable (bandFiveRow v) f ≤ 2
  omega

private lemma bandFiveRow_cases (u : ℕ) :
    (u = 0 ∧ bandFiveRow u = 0) ∨ (u = 1 ∧ bandFiveRow u = 1) ∨
    (u = 2 ∧ bandFiveRow u = 2) ∨ (u = 3 ∧ bandFiveRow u = 3) ∨
    (4 ≤ u ∧ u % 2 = 0 ∧ bandFiveRow u = 4) ∨ (4 ≤ u ∧ u % 2 = 1 ∧ bandFiveRow u = 5) := by
  unfold bandFiveRow
  split_ifs with h0 h1 h2 h3 hp
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hp, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))))

private def bandFiveGFun (n : ℕ) (hn : 8 ≤ n) (f : Fin 5) (u : Fin n) : Fin n :=
  ⟨(((u.val : ℤ) + bandFiveDShift f u.val) % (n : ℤ)).toNat, by
    have hlt : ((u.val : ℤ) + bandFiveDShift f u.val) % (n : ℤ) < (n : ℤ) :=
      Int.emod_lt_of_pos _ (by omega)
    omega⟩

private def bandFiveHFun (n : ℕ) (hn : 8 ≤ n) (f : Fin 5) (v : Fin n) : Fin n :=
  ⟨(((v.val : ℤ) + bandFiveEShift f v.val) % (n : ℤ)).toNat, by
    have hlt : ((v.val : ℤ) + bandFiveEShift f v.val) % (n : ℤ) < (n : ℤ) :=
      Int.emod_lt_of_pos _ (by omega)
    omega⟩

private def bandFiveGVal (n : ℕ) : Fin 5 → ℕ → ℕ
  | ⟨0, _⟩, u =>
      if u = 0 then n - 2 else if u = 1 then 0 else if u = 2 then 1
      else if u = 3 then 3 else if u % 2 = 0 then u - 2 else u
  | ⟨1, _⟩, u =>
      if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 2
      else if u = 3 then 5 else if u % 2 = 0 then u
      else if u = n - 1 then 1 else u + 2
  | ⟨2, _⟩, u =>
      if u = 0 then n - 1 else if u = 1 then 2 else if u = 2 then 4
      else if u = 3 then 1 else if u % 2 = 0 then if u = n - 2 then 0 else u + 2
      else u - 2
  | ⟨3, _⟩, u =>
      if u = 0 then 1 else if u = 1 then n - 1 else if u = 2 then 0
      else if u = 3 then 2 else u - 1
  | ⟨4, _⟩, u =>
      if u = 0 then 2 else if u = 1 then 1 else if u = 2 then 3
      else if u = 3 then 4 else if u = n - 1 then 0 else u + 1

private def bandFiveHVal (n : ℕ) : Fin 5 → ℕ → ℕ
  | ⟨0, _⟩, v =>
      if v = 0 then 0 else if v = 1 then 3 else if v = 2 then 2
      else if v = 3 then 5 else if v % 2 = 0 then v
      else if v = n - 1 then 1 else v + 2
  | ⟨1, _⟩, v =>
      if v = 0 then n - 2 else if v = 1 then 0 else if v = 2 then 1
      else if v = 3 then 3 else if v % 2 = 0 then v - 2 else v
  | ⟨2, _⟩, v =>
      if v = 0 then 2 else if v = 1 then n - 1 else if v = 2 then 0
      else if v = 3 then 1 else v - 1
  | ⟨3, _⟩, v =>
      if v = 0 then n - 1 else if v = 1 then 1 else if v = 2 then 4
      else if v = 3 then 2 else if v % 2 = 0 then if v = n - 2 then 0 else v + 2
      else v - 2
  | ⟨4, _⟩, v =>
      if v = n - 1 then 0 else v + 1

private def bandFiveTwoStepVal (n : ℕ) : Fin 5 → ℕ → ℕ
  | ⟨0, _⟩, u =>
      if u = 0 then n - 2 else if u = 1 then 0 else if u = 2 then 3
      else if u % 2 = 0 then u - 2 else if u = n - 1 then 1 else u + 2
  | ⟨1, _⟩, u =>
      if u = 0 then n - 2 else if u = 2 then 1 else if u % 2 = 0 then u - 2
      else if u = n - 1 then 0 else u + 2
  | ⟨2, _⟩, u =>
      if u = 0 then n - 2 else if u = 1 then 0 else if u = 2 then 3
      else if u = 3 then n - 1 else if u = 5 then 1
      else if u % 2 = 0 then if u = n - 2 then 2 else u + 1
      else u - 3
  | ⟨3, _⟩, u =>
      if u = 0 then 1 else if u = 1 then n - 3 else if u = 2 then n - 1
      else if u = 3 then 4 else if u = 4 then 2
      else if u % 2 = 0 then u - 3 else if u = n - 1 then 0 else u + 1
  | ⟨4, _⟩, u =>
      if u = 0 then 3 else if u = 1 then 2 else if u = n - 2 then 0
      else if u = n - 1 then 1 else u + 2

private lemma bandFiveGFun_val {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5) (u : Fin n) :
    (bandFiveGFun n hn f u).val = bandFiveGVal n f u.val := by
  obtain ⟨s, rfl⟩ := heven
  have hu := u.isLt
  apply int_add_emod_toNat_eq hn hu (bandFiveDShift_bounds f u.val)
  · rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
    all_goals try omega
    all_goals dsimp [bandFiveGVal]; split_ifs <;> omega
  · rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
    all_goals try omega
    all_goals
      unfold bandFiveDShift
      rcases bandFiveRow_cases u.val with
        ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨hge, hp, hr⟩ | ⟨hge, hp, hr⟩
      all_goals rw [hr]; dsimp [bandFiveDTable, bandFiveGVal]; split_ifs <;> omega

private lemma bandFiveHFun_val {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5) (v : Fin n) :
    (bandFiveHFun n hn f v).val = bandFiveHVal n f v.val := by
  obtain ⟨s, rfl⟩ := heven
  have hv := v.isLt
  apply int_add_emod_toNat_eq hn hv (bandFiveEShift_bounds f v.val)
  · rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
    all_goals try omega
    all_goals dsimp [bandFiveHVal]; split_ifs <;> omega
  · rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
    all_goals try omega
    all_goals
      unfold bandFiveEShift
      rcases bandFiveRow_cases v.val with
        ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨hge, hp, hr⟩ | ⟨hge, hp, hr⟩
      all_goals rw [hr]; dsimp [bandFiveETable, bandFiveHVal]; split_ifs <;> omega

private lemma bandFiveGVal_inj {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5)
    {u₁ u₂ : ℕ} (hu₁ : u₁ < n) (hu₂ : u₂ < n)
    (h : bandFiveGVal n f u₁ = bandFiveGVal n f u₂) : u₁ = u₂ := by
  obtain ⟨s, rfl⟩ := heven
  rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
  all_goals try omega
  all_goals dsimp [bandFiveGVal] at h; split_ifs at h <;> omega

private lemma bandFiveHVal_inj {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5)
    {v₁ v₂ : ℕ} (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (h : bandFiveHVal n f v₁ = bandFiveHVal n f v₂) : v₁ = v₂ := by
  obtain ⟨s, rfl⟩ := heven
  rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
  all_goals try omega
  all_goals dsimp [bandFiveHVal] at h; split_ifs at h <;> omega

private noncomputable def bandFiveGPerm {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (bandFiveGFun n hn f) <|
    Finite.injective_iff_bijective.mp fun u₁ u₂ hEq ↦ by
      have hv := congrArg Fin.val hEq
      rw [bandFiveGFun_val hn heven, bandFiveGFun_val hn heven] at hv
      exact Fin.ext (bandFiveGVal_inj hn heven f u₁.isLt u₂.isLt hv)

private noncomputable def bandFiveHPerm {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (bandFiveHFun n hn f) <|
    Finite.injective_iff_bijective.mp fun v₁ v₂ hEq ↦ by
      have hv := congrArg Fin.val hEq
      rw [bandFiveHFun_val hn heven, bandFiveHFun_val hn heven] at hv
      exact Fin.ext (bandFiveHVal_inj hn heven f v₁.isLt v₂.isLt hv)

private def bandFiveOrbVal (n : ℕ) : Fin 5 → ℕ → ℕ
  | ⟨0, _⟩, i =>
      if i = 0 then 0 else if 2 * i < n then n - 2 * i
      else if i < n - 1 then 2 * i - n + 3 else 1
  | ⟨1, _⟩, i =>
      if i = 0 then 0 else if 2 * i < n then n - 2 * i else 2 * i - n + 1
  | ⟨2, _⟩, i =>
      if i = 0 then 0 else if i = 1 then n - 2 else if i = 2 then 2
      else if i = 3 then 3 else if i = 4 then n - 1 else if i = n - 1 then 1
      else if i % 2 = 1 then n + 1 - i else n + 3 - i
  | ⟨3, _⟩, i =>
      if i = 0 then 0 else if i = 1 then 1 else if i = n - 2 then 2
      else if i = n - 1 then n - 1 else if i % 2 = 0 then n - 1 - i else n + 1 - i
  | ⟨4, _⟩, i =>
      if i = 0 then 0 else if 2 * i < n then 2 * i + 1
      else if 2 * i = n then 1 else 2 * i - n

private lemma bandFiveOrbVal_lt {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5)
    {i : ℕ} (hi : i < n) : bandFiveOrbVal n f i < n := by
  obtain ⟨s, rfl⟩ := heven
  rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
  all_goals try omega
  all_goals dsimp [bandFiveOrbVal]; split_ifs <;> omega

private lemma bandFiveOrbVal_inj_2 {s i₁ i₂ : ℕ} (hs : 4 ≤ s) (hi₁ : i₁ < s + s)
    (hi₂ : i₂ < s + s)
    (h : bandFiveOrbVal (s + s) ⟨2, by omega⟩ i₁ = bandFiveOrbVal (s + s) ⟨2, by omega⟩ i₂) :
    i₁ = i₂ := by
  dsimp [bandFiveOrbVal] at h; split_ifs at h <;> omega

private lemma bandFiveOrbVal_inj_3 {s i₁ i₂ : ℕ} (hs : 4 ≤ s) (hi₁ : i₁ < s + s)
    (hi₂ : i₂ < s + s)
    (h : bandFiveOrbVal (s + s) ⟨3, by omega⟩ i₁ = bandFiveOrbVal (s + s) ⟨3, by omega⟩ i₂) :
    i₁ = i₂ := by
  dsimp [bandFiveOrbVal] at h; split_ifs at h <;> omega

private lemma bandFiveOrbVal_inj {s : ℕ} (hs : 4 ≤ s) (f : Fin 5) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < s + s) (hi₂ : i₂ < s + s)
    (h : bandFiveOrbVal (s + s) f i₁ = bandFiveOrbVal (s + s) f i₂) : i₁ = i₂ := by
  rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
  · dsimp [bandFiveOrbVal] at h; split_ifs at h <;> omega
  · dsimp [bandFiveOrbVal] at h; split_ifs at h <;> omega
  · exact bandFiveOrbVal_inj_2 hs hi₁ hi₂ h
  · exact bandFiveOrbVal_inj_3 hs hi₁ hi₂ h
  · dsimp [bandFiveOrbVal] at h; split_ifs at h <;> omega
  · omega

private noncomputable def bandFiveOrbEquiv {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (fun i : Fin n ↦ ⟨bandFiveOrbVal n f i.val,
      bandFiveOrbVal_lt hn heven f i.isLt⟩) <|
    Finite.injective_iff_bijective.mp fun i₁ i₂ hEq ↦ by
      obtain ⟨s, rfl⟩ := heven
      exact Fin.ext (bandFiveOrbVal_inj (by omega) f i₁.isLt i₂.isLt (congrArg Fin.val hEq))

private lemma nat_bandFive_u_cases {s u : ℕ} (hs : 4 ≤ s) (hu : u < s + s) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨
    (6 ≤ u ∧ u < s + s - 2 ∧ u % 2 = 0) ∨ (6 ≤ u ∧ u < s + s - 2 ∧ u % 2 = 1) ∨
    u = s + s - 2 ∨ u = s + s - 1 := by
  omega

private lemma bandFiveHVal_bandFiveGVal_0 {s u : ℕ} (hs : 4 ≤ s) (hu : u < s + s) :
    bandFiveHVal (s + s) ⟨0, by omega⟩ (bandFiveGVal (s + s) ⟨0, by omega⟩ u) =
      bandFiveTwoStepVal (s + s) ⟨0, by omega⟩ u := by
  dsimp only [bandFiveGVal, bandFiveHVal, bandFiveTwoStepVal]
  split_ifs <;> omega

private lemma bandFiveHVal_bandFiveGVal_1 {s u : ℕ} (hs : 4 ≤ s) (hu : u < s + s) :
    bandFiveHVal (s + s) ⟨1, by omega⟩ (bandFiveGVal (s + s) ⟨1, by omega⟩ u) =
      bandFiveTwoStepVal (s + s) ⟨1, by omega⟩ u := by
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = s + s - 1 ∨
      (4 ≤ u ∧ u < s + s - 1 ∧ u % 2 = 0) ∨ (4 ≤ u ∧ u < s + s - 1 ∧ u % 2 = 1) := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi, hp⟩ | ⟨hlo, hhi, hp⟩
  all_goals
    simp only [bandFiveGVal]
    split_ifs <;> first | contradiction |
      (simp only [bandFiveHVal, bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega)

private lemma bandFiveHVal_bandFiveGVal_2 {s u : ℕ} (hs : 4 ≤ s) (hu : u < s + s) :
    bandFiveHVal (s + s) ⟨2, by omega⟩ (bandFiveGVal (s + s) ⟨2, by omega⟩ u) =
      bandFiveTwoStepVal (s + s) ⟨2, by omega⟩ u := by
  rcases nat_bandFive_u_cases hs hu with
    rfl | rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi, hp⟩ | ⟨hlo, hhi, hp⟩ | rfl | rfl
  all_goals
    simp only [bandFiveGVal]
    split_ifs <;> first | contradiction |
      (simp only [bandFiveHVal, bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega)

private lemma bandFiveHVal_bandFiveGVal_3 {s u : ℕ} (hs : 4 ≤ s) (hu : u < s + s) :
    bandFiveHVal (s + s) ⟨3, by omega⟩ (bandFiveGVal (s + s) ⟨3, by omega⟩ u) =
      bandFiveTwoStepVal (s + s) ⟨3, by omega⟩ u := by
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = s + s - 1 ∨
      (5 ≤ u ∧ u < s + s - 1 ∧ u % 2 = 0) ∨ (5 ≤ u ∧ u < s + s - 1 ∧ u % 2 = 1) := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi, hp⟩ | ⟨hlo, hhi, hp⟩
  all_goals
    simp only [bandFiveGVal]
    split_ifs <;> first | contradiction |
      (simp only [bandFiveHVal, bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega)

private lemma bandFiveHVal_bandFiveGVal_4 {s u : ℕ} (hs : 4 ≤ s) :
    bandFiveHVal (s + s) ⟨4, by omega⟩ (bandFiveGVal (s + s) ⟨4, by omega⟩ u) =
      bandFiveTwoStepVal (s + s) ⟨4, by omega⟩ u := by
  dsimp only [bandFiveGVal, bandFiveHVal, bandFiveTwoStepVal]
  split_ifs <;> omega

private lemma bandFiveHVal_bandFiveGVal {s u : ℕ} (hs : 4 ≤ s) (hu : u < s + s) (f : Fin 5) :
    bandFiveHVal (s + s) f (bandFiveGVal (s + s) f u) = bandFiveTwoStepVal (s + s) f u := by
  rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
  · exact bandFiveHVal_bandFiveGVal_0 hs hu
  · exact bandFiveHVal_bandFiveGVal_1 hs hu
  · exact bandFiveHVal_bandFiveGVal_2 hs hu
  · exact bandFiveHVal_bandFiveGVal_3 hs hu
  · exact bandFiveHVal_bandFiveGVal_4 hs
  · omega

private lemma bandFive_twoStep_orbVal_0 {s i : ℕ} (hs : 4 ≤ s) (hi : i < s + s) :
    bandFiveTwoStepVal (s + s) ⟨0, by omega⟩ (bandFiveOrbVal (s + s) ⟨0, by omega⟩ i) =
      bandFiveOrbVal (s + s) ⟨0, by omega⟩ (if i + 1 = s + s then 0 else i + 1) := by
  dsimp only [bandFiveOrbVal, bandFiveTwoStepVal]
  split_ifs <;> first | contradiction | omega

private lemma bandFive_twoStep_orbVal_1 {s i : ℕ} (hs : 4 ≤ s) (hi : i < s + s) :
    bandFiveTwoStepVal (s + s) ⟨1, by omega⟩ (bandFiveOrbVal (s + s) ⟨1, by omega⟩ i) =
      bandFiveOrbVal (s + s) ⟨1, by omega⟩ (if i + 1 = s + s then 0 else i + 1) := by
  dsimp only [bandFiveOrbVal, bandFiveTwoStepVal]
  split_ifs <;> first | contradiction | omega

private lemma bandFiveOrbVal_2_range {s i : ℕ} (h5 : 5 ≤ i) (hi : i < s + s - 1) :
    bandFiveOrbVal (s + s) ⟨2, by omega⟩ i =
      if i % 2 = 1 then s + s + 1 - i else s + s + 3 - i := by
  dsimp only [bandFiveOrbVal]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma bandFiveOrbVal_2_last {s : ℕ} (hs : 4 ≤ s) :
    bandFiveOrbVal (s + s) ⟨2, by omega⟩ (s + s - 1) = 1 := by
  dsimp only [bandFiveOrbVal]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma bandFive_twoStep_orbVal_2 {s i : ℕ} (hs : 4 ≤ s) (hi : i < s + s) :
    bandFiveTwoStepVal (s + s) ⟨2, by omega⟩ (bandFiveOrbVal (s + s) ⟨2, by omega⟩ i) =
      bandFiveOrbVal (s + s) ⟨2, by omega⟩ (if i + 1 = s + s then 0 else i + 1) := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = s + s - 2 ∨ i = s + s - 1 ∨
      (5 ≤ i ∧ i < s + s - 2) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩
  · rw [ite_eq_right_iff.mpr (by omega)]; rfl
  · rw [ite_eq_right_iff.mpr (by omega)]
    change bandFiveTwoStepVal (s + s) ⟨2, by omega⟩ (s + s - 2) = 2
    dsimp only [bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega
  · rw [ite_eq_right_iff.mpr (by omega)]; rfl
  · rw [ite_eq_right_iff.mpr (by omega)]; rfl
  · rw [ite_eq_right_iff.mpr (by omega),
      bandFiveOrbVal_2_range (i := 4 + 1) (by omega) (by omega)]
    change bandFiveTwoStepVal (s + s) ⟨2, by omega⟩ (s + s - 1) =
      if (4 + 1) % 2 = 1 then s + s + 1 - (4 + 1) else s + s + 3 - (4 + 1)
    dsimp only [bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega
  · rw [ite_eq_right_iff.mpr (by omega),
      show s + s - 2 + 1 = s + s - 1 by omega,
      bandFiveOrbVal_2_range (by omega) (by omega), bandFiveOrbVal_2_last hs,
      ite_eq_right_iff.mpr (by omega), show s + s + 3 - (s + s - 2) = 5 by omega]
    rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), bandFiveOrbVal_2_last hs]; rfl
  · rw [ite_eq_right_iff.mpr (by omega),
      bandFiveOrbVal_2_range h1 (by omega), bandFiveOrbVal_2_range (by omega) (by omega)]
    by_cases hp : i % 2 = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_right_iff.mpr (by omega)]
      dsimp only [bandFiveTwoStepVal]; split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      dsimp only [bandFiveTwoStepVal]; split_ifs <;> omega

private lemma bandFiveOrbVal_3_range {s i : ℕ} (h2 : 2 ≤ i) (hi : i < s + s - 2) :
    bandFiveOrbVal (s + s) ⟨3, by omega⟩ i =
      if i % 2 = 0 then s + s - 1 - i else s + s + 1 - i := by
  dsimp only [bandFiveOrbVal]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma bandFiveOrbVal_3_penult {s : ℕ} (hs : 4 ≤ s) :
    bandFiveOrbVal (s + s) ⟨3, by omega⟩ (s + s - 2) = 2 := by
  dsimp only [bandFiveOrbVal]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma bandFiveOrbVal_3_last {s : ℕ} (hs : 4 ≤ s) :
    bandFiveOrbVal (s + s) ⟨3, by omega⟩ (s + s - 1) = s + s - 1 := by
  dsimp only [bandFiveOrbVal]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma bandFive_twoStep_orbVal_3 {s i : ℕ} (hs : 4 ≤ s) (hi : i < s + s) :
    bandFiveTwoStepVal (s + s) ⟨3, by omega⟩ (bandFiveOrbVal (s + s) ⟨3, by omega⟩ i) =
      bandFiveOrbVal (s + s) ⟨3, by omega⟩ (if i + 1 = s + s then 0 else i + 1) := by
  have hcases : i = 0 ∨ i = 1 ∨ i = s + s - 3 ∨ i = s + s - 2 ∨ i = s + s - 1 ∨
      (2 ≤ i ∧ i < s + s - 3) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩
  · rw [ite_eq_right_iff.mpr (by omega)]; rfl
  · rw [ite_eq_right_iff.mpr (by omega),
      bandFiveOrbVal_3_range (i := 1 + 1) (by omega) (by omega)]
    change bandFiveTwoStepVal (s + s) ⟨3, by omega⟩ 1 =
      if (1 + 1) % 2 = 0 then s + s - 1 - (1 + 1) else s + s + 1 - (1 + 1)
    dsimp only [bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega
  · rw [ite_eq_right_iff.mpr (by omega),
      show s + s - 3 + 1 = s + s - 2 by omega,
      bandFiveOrbVal_3_range (by omega) (by omega), bandFiveOrbVal_3_penult hs,
      ite_eq_right_iff.mpr (by omega), show s + s + 1 - (s + s - 3) = 4 by omega]
    rfl
  · rw [ite_eq_right_iff.mpr (by omega),
      show s + s - 2 + 1 = s + s - 1 by omega,
      bandFiveOrbVal_3_penult hs, bandFiveOrbVal_3_last hs]
    rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), bandFiveOrbVal_3_last hs]
    change bandFiveTwoStepVal (s + s) ⟨3, by omega⟩ (s + s - 1) = 0
    dsimp only [bandFiveTwoStepVal]; split_ifs <;> first | contradiction | omega
  · rw [ite_eq_right_iff.mpr (by omega),
      bandFiveOrbVal_3_range h1 (by omega), bandFiveOrbVal_3_range (by omega) (by omega)]
    by_cases hp : i % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_right_iff.mpr (by omega)]
      dsimp only [bandFiveTwoStepVal]; split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      dsimp only [bandFiveTwoStepVal]; split_ifs <;> omega


private lemma bandFive_twoStep_orbVal_4 {s i : ℕ} (hs : 4 ≤ s) (hi : i < s + s) :
    bandFiveTwoStepVal (s + s) ⟨4, by omega⟩ (bandFiveOrbVal (s + s) ⟨4, by omega⟩ i) =
      bandFiveOrbVal (s + s) ⟨4, by omega⟩ (if i + 1 = s + s then 0 else i + 1) := by
  dsimp only [bandFiveOrbVal, bandFiveTwoStepVal]
  split_ifs <;> first | contradiction | omega

private lemma bandFive_twoStep_orbVal {s i : ℕ} (hs : 4 ≤ s) (hi : i < s + s) (f : Fin 5) :
    bandFiveTwoStepVal (s + s) f (bandFiveOrbVal (s + s) f i) =
      bandFiveOrbVal (s + s) f (if i + 1 = s + s then 0 else i + 1) := by
  rcases f with ⟨_ | _ | _ | _ | _ | _, hf⟩
  · exact bandFive_twoStep_orbVal_0 hs hi
  · exact bandFive_twoStep_orbVal_1 hs hi
  · exact bandFive_twoStep_orbVal_2 hs hi
  · exact bandFive_twoStep_orbVal_3 hs hi
  · exact bandFive_twoStep_orbVal_4 hs hi
  · omega

private lemma bandFive_twoStep_orb {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (f : Fin 5) (i : Fin n) :
    (bandFiveGPerm hn heven f |>.trans (bandFiveHPerm hn heven f))
      (bandFiveOrbEquiv hn heven f i) =
      bandFiveOrbEquiv hn heven f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨s, rfl⟩ := heven
  have hi := i.isLt
  apply Fin.ext
  change (bandFiveHFun (s + s) hn f
      (bandFiveGFun (s + s) hn f (bandFiveOrbEquiv hn ⟨s, rfl⟩ f i))).val =
    bandFiveOrbVal (s + s) f ((i.val + 1) % (s + s))
  rw [bandFiveHFun_val hn ⟨s, rfl⟩, bandFiveGFun_val hn ⟨s, rfl⟩]
  have hmod : (i.val + 1) % (s + s) = if i.val + 1 = s + s then 0 else i.val + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  change bandFiveHVal (s + s) f (bandFiveGVal (s + s) f (bandFiveOrbVal (s + s) f i.val)) = _
  rw [bandFiveHVal_bandFiveGVal (by omega) (bandFiveOrbVal_lt hn ⟨s, rfl⟩ f hi) f]
  exact bandFive_twoStep_orbVal (by omega) hi f

private lemma int_shift_emod_eq_iff {n u : ℕ} {d₁ d₂ : ℤ} (hn : 8 ≤ n) (hu : u < n)
    (hd₁ : -2 ≤ d₁ ∧ d₁ ≤ 2) (hd₂ : -2 ≤ d₂ ∧ d₂ ≤ 2) :
    ((u : ℤ) + d₁) % (n : ℤ) = ((u : ℤ) + d₂) % (n : ℤ) ↔ d₁ = d₂ := by
  constructor
  · intro h
    have h1 := int_add_emod_toNat hn hu hd₁
    have h2 := int_add_emod_toNat hn hu hd₂
    have hEq : ((((u : ℤ) + d₁) % (n : ℤ)).toNat : ℤ) =
        ((((u : ℤ) + d₂) % (n : ℤ)).toNat : ℤ) := by rw [h]
    rw [h1, h2] at hEq
    split_ifs at hEq <;> omega
  · rintro rfl; rfl

/-- For every even `n ≥ 8`, the bidirected five-band bipartite digraph `bipartiteBandFive n`
decomposes into `5` arc-disjoint spanning directed `(2 * n)`-cycle factors. -/
theorem bipartiteBandFive_decomp {n : ℕ} (hn : 8 ≤ n) (heven : Even n) :
    ∃ F : Fin 5 → Digraph (Bool × Fin n),
      (bipartiteBandFive n).IsArcDecomposition F ∧
      ∀ f, (bipartiteBandFive n).IsDirectedCycleFactor (2 * n) (F f) := by
  have : Nonempty (Bool × Fin n) := ⟨(false, ⟨0, by omega⟩)⟩
  let σ : Fin 5 → Equiv.Perm (Bool × Fin n) :=
    fun f ↦ bipartitePerm (bandFiveGPerm hn heven f) (bandFiveHPerm hn heven f)
  let F : Fin 5 → Digraph (Bool × Fin n) := fun f ↦ ⟨fun u v ↦ v = σ f u⟩
  have hdecomp : (bipartiteBandFive n).IsArcDecomposition F := by
    rw [isArcDecomposition_iff_adj]
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hne u v ⟨h1, h2⟩
      have hEq : σ f₁ u = σ f₂ u := h1.symm.trans h2
      rcases u with ⟨_ | _, x⟩
      · have hval : (bandFiveGFun n hn f₁ x).val = (bandFiveGFun n hn f₂ x).val :=
          congrArg (fun p ↦ p.2.val) hEq
        have hmod : ((x.val : ℤ) + bandFiveDShift f₁ x.val) % (n : ℤ) =
            ((x.val : ℤ) + bandFiveDShift f₂ x.val) % (n : ℤ) := by
          have h0₁ :=
            Int.emod_nonneg ((x.val : ℤ) + bandFiveDShift f₁ x.val) (by omega : (n : ℤ) ≠ 0)
          have h0₂ :=
            Int.emod_nonneg ((x.val : ℤ) + bandFiveDShift f₂ x.val) (by omega : (n : ℤ) ≠ 0)
          dsimp [bandFiveGFun] at hval
          omega
        have hd := (int_shift_emod_eq_iff hn x.isLt (bandFiveDShift_bounds f₁ x.val)
          (bandFiveDShift_bounds f₂ x.val)).mp hmod
        exact hne (bandFiveDTable_inj (bandFiveRow x.val) f₁ f₂ hd)
      · have hval : (bandFiveHFun n hn f₁ x).val = (bandFiveHFun n hn f₂ x).val :=
          congrArg (fun p ↦ p.2.val) hEq
        have hmod : ((x.val : ℤ) + bandFiveEShift f₁ x.val) % (n : ℤ) =
            ((x.val : ℤ) + bandFiveEShift f₂ x.val) % (n : ℤ) := by
          have h0₁ :=
            Int.emod_nonneg ((x.val : ℤ) + bandFiveEShift f₁ x.val) (by omega : (n : ℤ) ≠ 0)
          have h0₂ :=
            Int.emod_nonneg ((x.val : ℤ) + bandFiveEShift f₂ x.val) (by omega : (n : ℤ) ≠ 0)
          dsimp [bandFiveHFun] at hval
          omega
        have he := (int_shift_emod_eq_iff hn x.isLt (bandFiveEShift_bounds f₁ x.val)
          (bandFiveEShift_bounds f₂ x.val)).mp hmod
        exact hne (bandFiveETable_inj (bandFiveRow x.val) f₁ f₂ he)
    · intro u v
      constructor
      · intro huv
        rw [bipartiteBandFive_adj] at huv
        rcases huv with ⟨hb, d, hd, hmod⟩
        rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
        · exact (hb rfl).elim
        · obtain ⟨f, hf⟩ := bandFiveDTable_surj (bandFiveRow x.val) d hd
          refine ⟨f, Prod.ext rfl (Fin.ext ?_)⟩
          change y.val = (((x.val : ℤ) + bandFiveDShift f x.val) % (n : ℤ)).toNat
          change bandFiveDShift f x.val = d at hf
          rw [hf, hmod]
          exact (Int.toNat_natCast y.val).symm
        · obtain ⟨f, hf⟩ := bandFiveETable_surj (bandFiveRow x.val) d hd
          refine ⟨f, Prod.ext rfl (Fin.ext ?_)⟩
          change y.val = (((x.val : ℤ) + bandFiveEShift f x.val) % (n : ℤ)).toNat
          change bandFiveEShift f x.val = d at hf
          rw [hf, hmod]
          exact (Int.toNat_natCast y.val).symm
        · exact (hb rfl).elim
      · rintro ⟨f, rfl⟩
        rw [bipartiteBandFive_adj]
        rcases u with ⟨_ | _, x⟩
        · refine ⟨by simp [σ], bandFiveDShift f x.val, bandFiveDTable_mem (bandFiveRow x.val) f, ?_⟩
          change ((x.val : ℤ) + bandFiveDShift f x.val) % (n : ℤ) =
            ((((x.val : ℤ) + bandFiveDShift f x.val) % (n : ℤ)).toNat : ℤ)
          exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm
        · refine ⟨by simp [σ], bandFiveEShift f x.val, bandFiveETable_mem (bandFiveRow x.val) f, ?_⟩
          change ((x.val : ℤ) + bandFiveEShift f x.val) % (n : ℤ) =
            ((((x.val : ℤ) + bandFiveEShift f x.val) % (n : ℤ)).toNat : ℤ)
          exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm
  have hfac : ∀ f, (bipartiteBandFive n).IsDirectedCycleFactor (2 * n) (F f) := by
    intro f
    refine isDirectedCycleFactor_of_perm (by omega) (σ f) (fun v ↦ ?_) ?_
    · exact hdecomp.adj_iff.mpr ⟨f, rfl⟩
    · refine minimalPeriod_bipartite_of_twoStep (by omega)
        (bandFiveGPerm hn heven f) (bandFiveHPerm hn heven f) ?_
      exact minimalPeriod_conj_fin_add_one (by omega)
        ((bandFiveGPerm hn heven f).trans (bandFiveHPerm hn heven f))
        (bandFiveOrbEquiv hn heven f)
        (bandFive_twoStep_orb hn heven f)
  exact ⟨F, hdecomp, hfac⟩

/-! ### Complete bipartite digraph minus a matching: Hamiltonian cycle factorization -/

private def bidirShiftDigraph (n : ℕ) (S : ℕ → Prop) : Digraph (Bool × Fin n) where
  Adj u v :=
    (u.1 = false ∧ v.1 = true ∧ S ((v.2.val + n - u.2.val) % n)) ∨
    (u.1 = true ∧ v.1 = false ∧ S ((u.2.val + n - v.2.val) % n))

private lemma bidirShiftDigraph_isArcDecomposition {n : ℕ} {ι : Type*} {T : ℕ → Prop}
    {S : ι → ℕ → Prop}
    (hdisj : ∀ i j, i ≠ j → ∀ d < n, ¬ (S i d ∧ S j d))
    (hcov : ∀ d < n, T d ↔ ∃ i, S i d) :
    (bidirShiftDigraph n T).IsArcDecomposition (fun i ↦ bidirShiftDigraph n (S i)) := by
  rw [isArcDecomposition_iff_adj]
  refine ⟨?_, ?_⟩
  · intro i j hij u v ⟨h1, h2⟩
    rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
    · rcases h1 with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact Bool.noConfusion h
    · have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
      rcases h1 with ⟨-, -, h1⟩ | ⟨h, -⟩
      · rcases h2 with ⟨-, -, h2⟩ | ⟨h, -⟩
        · exact hdisj i j hij _ (Nat.mod_lt _ hn) ⟨h1, h2⟩
        · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
      rcases h1 with ⟨h, -⟩ | ⟨-, -, h1⟩
      · exact Bool.noConfusion h
      · rcases h2 with ⟨h, -⟩ | ⟨-, -, h2⟩
        · exact Bool.noConfusion h
        · exact hdisj i j hij _ (Nat.mod_lt _ hn) ⟨h1, h2⟩
    · rcases h1 with ⟨h, -⟩ | ⟨-, h, -⟩ <;> exact Bool.noConfusion h
  · intro u v
    rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
    · simp [bidirShiftDigraph]
    · have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
      simp only [bidirShiftDigraph, true_and, Bool.false_eq_true, false_and, or_false]
      exact hcov _ (Nat.mod_lt _ hn)
    · have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
      simp only [bidirShiftDigraph, true_and, Bool.true_eq_false, false_and, false_or]
      exact hcov _ (Nat.mod_lt _ hn)
    · simp [bidirShiftDigraph]

private lemma completeBipartiteMinusMatching_eq_bidirShift (n : ℕ) :
    completeBipartiteMinusMatching n = bidirShiftDigraph n (fun d ↦ d ≠ 0) := by
  ext u v
  rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
  · simp [completeBipartiteMinusMatching, bidirShiftDigraph]
  · simp only [completeBipartiteMinusMatching_adj, bidirShiftDigraph, ne_eq, Bool.false_eq_true,
      not_false_eq_true, true_and, false_and, or_false]
    rw [natShift_eq_ite]
    have hx := x.isLt; have hy := y.isLt
    constructor
    · intro hne
      have hval : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
      split_ifs <;> omega
    · intro hne hEq
      have hval : x.val = y.val := congrArg Fin.val hEq
      split_ifs at hne <;> omega
  · simp only [completeBipartiteMinusMatching_adj, bidirShiftDigraph, ne_eq, Bool.true_eq_false,
      not_false_eq_true, true_and, false_and, false_or]
    rw [natShift_eq_ite]
    have hx := x.isLt; have hy := y.isLt
    constructor
    · intro hne
      have hval : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
      split_ifs <;> omega
    · intro hne hEq
      have hval : x.val = y.val := congrArg Fin.val hEq
      split_ifs at hne <;> omega
  · simp [completeBipartiteMinusMatching, bidirShiftDigraph]

private lemma bipartiteShiftPair_eq_bidirShift {n a : ℕ} (ha : a + 1 < n) :
    bipartiteShiftPair n a = bidirShiftDigraph n (fun d ↦ d = a ∨ d = a + 1) := by
  ext u v
  rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
  · simp [bipartiteShiftPair, bidirShiftDigraph]
  · simp only [bipartiteShiftPair_adj, bidirShiftDigraph, true_and, Bool.false_eq_true, false_and,
      or_false]
    rw [natShift_eq_iff x y (by omega), show x.val + a + 1 = x.val + (a + 1) by omega,
      natShift_eq_iff x y ha]
  · simp only [bipartiteShiftPair_adj, bidirShiftDigraph, true_and, Bool.true_eq_false, false_and,
      false_or]
    rw [natShift_eq_iff y x (by omega), show y.val + a + 1 = y.val + (a + 1) by omega,
      natShift_eq_iff y x ha]
  · simp [bipartiteShiftPair, bidirShiftDigraph]

private lemma bandFive_iff_nat_shift {n : ℕ} (hn : 8 ≤ n) {x y : Fin n} :
    (∃ d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ((x.val : ℤ) + d) % (n : ℤ) = (y.val : ℤ)) ↔
      (y.val + n - x.val) % n ∈ ({0, 1, 2, n - 2, n - 1} : Finset ℕ) := by
  have hx := x.isLt; have hy := y.isLt
  rw [natShift_eq_ite]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, hd, hmod⟩
    have hto := int_add_emod_toNat hn hx (by omega : -2 ≤ d ∧ d ≤ 2)
    have hval : ((((x.val : ℤ) + d) % (n : ℤ)).toNat : ℤ) = (y.val : ℤ) := by
      rw [hmod]; simp
    rw [hval] at hto
    split_ifs at hto ⊢ <;> omega
  · intro h
    have hmk : ∀ d : ℤ, -2 ≤ d ∧ d ≤ 2 →
        (if (x.val : ℤ) + d < 0 then (x.val : ℤ) + d + n
         else if (n : ℤ) ≤ (x.val : ℤ) + d then (x.val : ℤ) + d - n
         else (x.val : ℤ) + d) = (y.val : ℤ) →
        ((x.val : ℤ) + d) % (n : ℤ) = (y.val : ℤ) := by
      intro d hd heq
      have hto := int_add_emod_toNat hn hx hd
      have h0 := Int.emod_nonneg ((x.val : ℤ) + d) (by omega : (n : ℤ) ≠ 0)
      omega
    split_ifs at h with hle <;> rcases h with h | h | h | h | h
    · exact ⟨0, by omega, hmk 0 (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨1, by omega, hmk 1 (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨2, by omega, hmk 2 (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨-2, by omega, hmk (-2) (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨-1, by omega, hmk (-1) (by omega) (by split_ifs <;> omega)⟩
    · omega
    · exact ⟨1, by omega, hmk 1 (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨2, by omega, hmk 2 (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨-2, by omega, hmk (-2) (by omega) (by split_ifs <;> omega)⟩
    · exact ⟨-1, by omega, hmk (-1) (by omega) (by split_ifs <;> omega)⟩

private lemma bipartiteBandFive_eq_bidirShift {n : ℕ} (hn : 8 ≤ n) :
    bipartiteBandFive n =
      bidirShiftDigraph n (fun d ↦ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = n - 2 ∨ d = n - 1) := by
  ext u v
  rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
  · simp [bipartiteBandFive, bidirShiftDigraph]
  · simp only [bipartiteBandFive_adj, bidirShiftDigraph, ne_eq, Bool.false_eq_true,
      not_false_eq_true, true_and, false_and, or_false]
    rw [bandFive_iff_nat_shift hn]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  · simp only [bipartiteBandFive_adj, bidirShiftDigraph, ne_eq, Bool.true_eq_false,
      not_false_eq_true, true_and, false_and, false_or]
    rw [bandFive_iff_nat_shift hn]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [natShift_eq_ite, natShift_eq_ite]
    have hx := x.isLt; have hy := y.isLt
    split_ifs <;> omega
  · simp [bipartiteBandFive, bidirShiftDigraph]

private lemma completeBipartiteMinusMatching_decomp_odd {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ F : Fin (n - 1) → Digraph (Bool × Fin n),
      (completeBipartiteMinusMatching n).IsArcDecomposition F ∧
      ∀ i, (completeBipartiteMinusMatching n).IsDirectedCycleFactor (2 * n) (F i) := by
  obtain ⟨s, hs⟩ := hodd
  let P : Fin s → Digraph (Bool × Fin n) := fun j ↦ bipartiteShiftPair n (2 * j.val + 1)
  have hP_eq : P = fun j ↦ bidirShiftDigraph n (fun d ↦ d = 2 * j.val + 1 ∨ d = 2 * j.val + 2) := by
    funext j
    exact bipartiteShiftPair_eq_bidirShift (by omega)
  have hP : (completeBipartiteMinusMatching n).IsArcDecomposition P := by
    rw [completeBipartiteMinusMatching_eq_bidirShift, hP_eq]
    refine bidirShiftDigraph_isArcDecomposition ?_ ?_
    · intro j₁ j₂ hne d _ ⟨h1, h2⟩
      exact hne (Fin.ext (by omega))
    · intro d hd
      constructor
      · intro hd0
        refine ⟨⟨(d - 1) / 2, by omega⟩, ?_⟩
        dsimp only
        omega
      · rintro ⟨j, hj⟩
        omega
  have hsub : ∀ j : Fin s, ∃ G : Fin 2 → Digraph (Bool × Fin n),
      (P j).IsArcDecomposition G ∧ ∀ k, (P j).IsDirectedCycleFactor (2 * n) (G k) :=
    fun j ↦ bipartiteShiftPair_decomp (by omega) (2 * j.val + 1)
  choose G hGdecomp hGfac using hsub
  have hsig := hP.sigma hGdecomp
  let eIdx : Fin (n - 1) ≃ Σ _ : Fin s, Fin 2 :=
    (Fintype.equivFinOfCardEq (by simp [hs]; omega)).symm
  refine ⟨(fun p : Σ _ : Fin s, Fin 2 ↦ G p.1 p.2) ∘ eIdx, hsig.comp_equiv eIdx, fun i ↦ ?_⟩
  exact (hGfac (eIdx i).1 (eIdx i).2).mono (hP.le (eIdx i).1)

private def evenPartIdx (s : ℕ) : Unit ⊕ Fin (s - 3) → Type
  | Sum.inl _ => Fin 5
  | Sum.inr _ => Fin 2

private lemma completeBipartiteMinusMatching_decomp_even {n : ℕ} (hn : 8 ≤ n) (heven : Even n) :
    ∃ F : Fin (n - 1) → Digraph (Bool × Fin n),
      (completeBipartiteMinusMatching n).IsArcDecomposition F ∧
      ∀ i, (completeBipartiteMinusMatching n).IsDirectedCycleFactor (2 * n) (F i) := by
  obtain ⟨s, hs⟩ := heven
  have hn1 : 1 ≤ n := by omega
  let D_exc : Digraph (Bool × Fin n) := bidirShiftDigraph n (fun d ↦ d ≠ n - 3)
  let P : Unit ⊕ Fin (s - 3) → Digraph (Bool × Fin n) :=
    Sum.elim (fun _ ↦ bipartiteBandFive n) (fun j ↦ bipartiteShiftPair n (2 * j.val + 3))
  let S : Unit ⊕ Fin (s - 3) → ℕ → Prop :=
    Sum.elim (fun _ d ↦ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = n - 2 ∨ d = n - 1)
      (fun j d ↦ d = 2 * j.val + 3 ∨ d = 2 * j.val + 4)
  have hP_eq : P = fun p ↦ bidirShiftDigraph n (S p) := by
    funext p
    rcases p with ⟨⟩ | j
    · exact bipartiteBandFive_eq_bidirShift hn
    · exact bipartiteShiftPair_eq_bidirShift (by omega)
  have hP : D_exc.IsArcDecomposition P := by
    rw [hP_eq]
    refine bidirShiftDigraph_isArcDecomposition ?_ ?_
    · intro p₁ p₂ hne d hd ⟨h1, h2⟩
      rcases p₁ with ⟨⟩ | j₁ <;> rcases p₂ with ⟨⟩ | j₂
      · exact hne rfl
      · dsimp [S] at h1 h2; omega
      · dsimp [S] at h1 h2; omega
      · dsimp [S] at h1 h2; exact hne (congrArg Sum.inr (Fin.ext (by omega)))
    · intro d hd
      constructor
      · intro hd3
        by_cases hb : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = n - 2 ∨ d = n - 1
        · exact ⟨Sum.inl (), hb⟩
        · refine ⟨Sum.inr ⟨(d - 3) / 2, by omega⟩, ?_⟩
          dsimp [S]
          omega
      · rintro ⟨⟨⟩ | j, hj⟩ <;> dsimp [S] at hj <;> omega
  have : ∀ p : Unit ⊕ Fin (s - 3), Fintype (evenPartIdx s p) := fun p ↦
    match p with
    | Sum.inl _ => inferInstanceAs (Fintype (Fin 5))
    | Sum.inr _ => inferInstanceAs (Fintype (Fin 2))
  have hsub : ∀ p : Unit ⊕ Fin (s - 3), ∃ G : evenPartIdx s p → Digraph (Bool × Fin n),
      (P p).IsArcDecomposition G ∧ ∀ k, (P p).IsDirectedCycleFactor (2 * n) (G k) := by
    rintro (⟨⟩ | j)
    · exact bipartiteBandFive_decomp hn ⟨s, hs⟩
    · exact bipartiteShiftPair_decomp (by omega) (2 * j.val + 3)
  choose G hGdecomp hGfac using hsub
  have hsig := hP.sigma hGdecomp
  let φEquiv : Bool × Fin n ≃ Bool × Fin n :=
    { toFun := fun p ↦ match p.1 with
        | false => (false, p.2)
        | true => (true, shiftPerm n hn1 3 p.2)
      invFun := fun p ↦ match p.1 with
        | false => (false, p.2)
        | true => (true, (shiftPerm n hn1 3).symm p.2)
      left_inv := fun p ↦ by rcases p with ⟨_ | _, x⟩ <;> simp
      right_inv := fun p ↦ by rcases p with ⟨_ | _, x⟩ <;> simp }
  have hshift3 : ∀ x y : Fin n,
      (y.val + n - x.val) % n ≠ n - 3 ↔ x ≠ shiftPerm n hn1 3 y := by
    intro x y
    have hx := x.isLt; have hy := y.isLt
    rw [natShift_eq_ite]
    constructor
    · intro h hEq
      have hv : x.val = (y.val + 3) % n := congrArg Fin.val hEq
      by_cases h3 : y.val + 3 < n
      · rw [Nat.mod_eq_of_lt h3] at hv; split_ifs at h <;> omega
      · rw [show y.val + 3 = (y.val + 3 - n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv
        split_ifs at h <;> omega
    · intro h hEq
      apply h
      apply Fin.ext
      change x.val = (y.val + 3) % n
      by_cases h3 : y.val + 3 < n
      · rw [Nat.mod_eq_of_lt h3]; split_ifs at hEq <;> omega
      · rw [show y.val + 3 = (y.val + 3 - n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        split_ifs at hEq <;> omega
  let φ : D_exc.Iso (completeBipartiteMinusMatching n) :=
    { toEquiv := φEquiv
      map_rel_iff' := by
        intro u v
        rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩
        · simp [D_exc, bidirShiftDigraph, φEquiv]
        · simp only [D_exc, bidirShiftDigraph, φEquiv, completeBipartiteMinusMatching_adj,
            Equiv.coe_fn_mk, true_and, Bool.false_eq_true, false_and, or_false, ne_eq,
            not_false_eq_true]
          exact (hshift3 x y).symm
        · simp only [D_exc, bidirShiftDigraph, φEquiv, completeBipartiteMinusMatching_adj,
            Equiv.coe_fn_mk, true_and, Bool.true_eq_false, false_and, false_or, ne_eq,
            not_false_eq_true]
          rw [eq_comm]
          exact (hshift3 y x).symm
        · simp [D_exc, bidirShiftDigraph, φEquiv] }
  have hcard : Fintype.card (Σ p : Unit ⊕ Fin (s - 3), evenPartIdx s p) = n - 1 := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type]
    have h1 : (∑ x : Unit, Fintype.card (evenPartIdx s (Sum.inl x))) = 5 := by
      rw [Fintype.sum_unique]
      convert Fintype.card_fin 5
      rfl
    have h2 : (∑ j : Fin (s - 3), Fintype.card (evenPartIdx s (Sum.inr j))) = 2 * (s - 3) := by
      have hc : ∀ j : Fin (s - 3), Fintype.card (evenPartIdx s (Sum.inr j)) = 2 := fun _ ↦ by
        convert Fintype.card_fin 2
        rfl
      simp [hc, mul_comm]
    omega
  let eIdx : Fin (n - 1) ≃ Σ p : Unit ⊕ Fin (s - 3), evenPartIdx s p :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (G (eIdx i).1 (eIdx i).2).mapEquiv φ.toEquiv,
    (hsig.congr φ).comp_equiv eIdx, fun i ↦ ?_⟩
  exact ((hGfac (eIdx i).1 (eIdx i).2).mono (hP.le (eIdx i).1)).congr φ

/-- **Hamiltonian cycle factorization of `K_{n,n}^*` minus a matching**: for every `n ≥ 7`, the
bidirected complete bipartite digraph minus the identity matching on `Bool × Fin n` decomposes into
`n - 1` arc-disjoint spanning directed `(2 * n)`-cycle factors. -/
theorem completeBipartiteMinusMatching_hamiltonian_decomp {n : ℕ} (hn : 7 ≤ n) :
    ∃ F : Fin (n - 1) → Digraph (Bool × Fin n),
      (completeBipartiteMinusMatching n).IsArcDecomposition F ∧
      ∀ i, (completeBipartiteMinusMatching n).IsDirectedCycleFactor (2 * n) (F i) := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact completeBipartiteMinusMatching_decomp_even (by obtain ⟨s, rfl⟩ := heven; omega) heven
  · exact completeBipartiteMinusMatching_decomp_odd hn hodd

/-- For every `n ≥ 7`, the bidirected complete bipartite digraph minus the identity matching on
`Bool × Fin n` admits a spanning directed `(2 * n)`-cycle factorization. -/
theorem completeBipartiteMinusMatching_hasDirectedCycleFactorization {n : ℕ} (hn : 7 ≤ n) :
    (completeBipartiteMinusMatching n).HasDirectedCycleFactorization (2 * n) := by
  obtain ⟨F, hdecomp, hfac⟩ := completeBipartiteMinusMatching_hamiltonian_decomp hn
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  exact HasDirectedCycleFactorization.of_isArcDecomposition hdecomp hfac

end Digraph

end
