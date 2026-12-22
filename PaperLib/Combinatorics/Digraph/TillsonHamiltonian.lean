module

public import PaperLib.Combinatorics.Digraph.CycleFactorization

import PaperLib.Combinatorics.Digraph.BipartiteBandHamiltonian
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Tillson's Hamiltonian Decomposition Theorem and the Six-Vertex Obstruction

This module proves Tillson's Hamiltonian cycle decomposition theorem for even-order bidirected
complete digraphs of order at least eight together with the complementary six-vertex obstruction:

1. **Tillson's Hamiltonian decomposition theorem
   (`Digraph.tillson_even_hamiltonian_directedCycleFactorization`)**:
   for every `t ≥ 4` and every finite vertex type `V` of cardinality `2 * t`, the bidirected
   complete digraph `((⊤ : SimpleGraph V).toDigraph)` ($K_{2t}^*$) admits a uniform spanning
   directed `(2 * t)`-cycle factorization. The proof combines explicit finite decompositions for
   orders `8`, `10`, and `12`, a path-doubling lift paired with the matching-deleted complete
   bipartite decomposition of `BipartiteBandHamiltonian`, odd half-splitting by vertex deletion
   from order `2 * (s + 1)` under strong induction, and even half-splitting via cyclic translates
   of a Walecki Hamiltonian terrace path on `Fin (2 * s)`.
2. **Tillson's six-vertex obstruction (`Digraph.not_hasDirectedCycleFactorization_six_fin6`)**:
   the six-vertex bidirected complete digraph `((⊤ : SimpleGraph (Fin 6)).toDigraph)` ($K_6^*$)
   admits no directed `6`-cycle factorization, witnessing necessity of `(m, k) ≠ (6, 1)` in the
   even-cycle directed Oberwolfach theorem.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Digraph.tillson_even_hamiltonian_directedCycleFactorization`
- `Digraph.not_hasDirectedCycleFactorization_six_fin6`

## References

* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

/-! ### Private cycle-table and decomposition helpers -/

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

private def cycleShiftPerm (m : ℕ) (hm : 1 ≤ m) : Equiv.Perm (Fin m) where
  toFun k := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, show k.val + 1 + (m - 1) = k.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, show k.val + (m - 1) + 1 = k.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]

private lemma minimalPeriod_conj_equiv {V W : Type*} (σ : Equiv.Perm V) (e : W ≃ V) (w : W) :
    Function.minimalPeriod (e.trans (σ.trans e.symm)) w = Function.minimalPeriod σ (e w) := by
  have hiter : ∀ k : ℕ, ((e.trans (σ.trans e.symm))^[k]) w = e.symm ((σ^[k]) (e w)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp
  have hiff : ∀ k : ℕ, Function.IsPeriodicPt (e.trans (σ.trans e.symm)) k w ↔
      Function.IsPeriodicPt σ k (e w) := by
    intro k
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    exact ⟨fun h ↦ by simpa using congrArg e h, fun h ↦ by simp [h]⟩
  have hdvd1 : Function.minimalPeriod (e.trans (σ.trans e.symm)) w ∣
      Function.minimalPeriod σ (e w) :=
    ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod σ (e w))).minimalPeriod_dvd
  have hdvd2 : Function.minimalPeriod σ (e w) ∣
      Function.minimalPeriod (e.trans (σ.trans e.symm)) w :=
    ((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ w)).minimalPeriod_dvd
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma exists_perm_of_cycle_fn {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n)
    (hper_n : (f^[n]) ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hper_lt : ∀ k : Fin n, 0 < k.val → (f^[k.val]) ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) :
    ∃ σ : Equiv.Perm (Fin n), (∀ v, σ v = f v) ∧ ∀ v, Function.minimalPeriod σ v = n := by
  let g : Fin n → Fin n := fun k ↦ (f^[k.val]) ⟨0, by omega⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hlt : ∀ x y : Fin n, x.val < y.val → g x = g y → False := by
      intro x y hxy heq
      let c : Fin n := ⟨n - y.val + x.val, by omega⟩
      have hc0 : 0 < c.val := by dsimp only [c]; omega
      have hcEq : (f^[c.val]) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        have heq' : (f^[x.val]) ⟨0, by omega⟩ = (f^[y.val]) ⟨0, by omega⟩ := heq
        calc
          (f^[c.val]) ⟨0, by omega⟩
              = (f^[n - y.val]) ((f^[x.val]) ⟨0, by omega⟩) :=
                Function.iterate_add_apply f (n - y.val) x.val ⟨0, by omega⟩
          _ = (f^[n - y.val]) ((f^[y.val]) ⟨0, by omega⟩) := by rw [heq']
          _ = (f^[n - y.val + y.val]) ⟨0, by omega⟩ :=
                (Function.iterate_add_apply f (n - y.val) y.val ⟨0, by omega⟩).symm
          _ = (f^[n]) ⟨0, by omega⟩ := by congr 1; omega
          _ = ⟨0, by omega⟩ := hper_n
      exact hper_lt c hc0 hcEq
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
    · exact hlt a b h hab
    · exact hlt b a h hab.symm
  let e : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hf_step : ∀ k : Fin n, f (e k) = e ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    change f ((f^[k.val]) ⟨0, by omega⟩) = (f^[(k.val + 1) % n]) ⟨0, by omega⟩
    rw [← Function.iterate_succ_apply' f k.val ⟨0, by omega⟩, Nat.succ_eq_add_one]
    by_cases htop : k.val + 1 = n
    · rw [htop, Nat.mod_self, hper_n]; rfl
    · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n)]
  let σ : Equiv.Perm (Fin n) := e.symm.trans ((cycleShiftPerm n (by omega)).trans e)
  have hσ_eq : ∀ v, σ v = f v := by
    intro v
    have hv := e.apply_symm_apply v
    conv_rhs => rw [← hv]
    rw [hf_step]
    rfl
  refine ⟨σ, hσ_eq, minimalPeriod_conj_fin_add_one (by omega) σ e (fun k ↦ ?_)⟩
  simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private lemma hasDirectedCycleFactorization_top_fin_of_table {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (n - 1) → Fin n → Fin n)
    (hper_n : ∀ i, ((f i)^[n]) ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hper_lt : ∀ i (k : Fin n), 0 < k.val → ((f i)^[k.val]) ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hdisj : ∀ i j u, f i u = f j u → i = j) :
    ((⊤ : SimpleGraph (Fin n)).toDigraph).HasDirectedCycleFactorization n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hex : ∀ i : Fin (n - 1), ∃ σ : Equiv.Perm (Fin n),
      (∀ v, σ v = f i v) ∧ ∀ v, Function.minimalPeriod σ v = n :=
    fun i ↦ exists_perm_of_cycle_fn hn (f i) (hper_n i) (hper_lt i)
  choose σ hσ_eq hσ_per using hex
  have hne : ∀ i u, f i u ≠ u := by
    intro i u heq
    have hfix : Function.IsPeriodicPt (σ i) 1 u := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, hσ_eq, heq]
    have hdvd := hfix.minimalPeriod_dvd
    rw [hσ_per i u] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcov : ∀ u v : Fin n, u ≠ v → ∃ i : Fin (n - 1), f i u = v := by
    intro u v huv
    let φ : Fin (n - 1) → {w : Fin n // w ≠ u} := fun i ↦ ⟨f i u, hne i u⟩
    have hφ_inj : Function.Injective φ := fun i j hij ↦ hdisj i j u (congrArg Subtype.val hij)
    have hcard : Fintype.card (Fin (n - 1)) = Fintype.card {w : Fin n // w ≠ u} := by
      simp [Fintype.card_subtype_compl]
    have hφ_surj : Function.Surjective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩ |>.2
    obtain ⟨i, hi⟩ := hφ_surj ⟨v, huv.symm⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let F : Fin (n - 1) → Digraph (Fin n) := fun i ↦ ⟨fun u v ↦ v = σ i u⟩
  have hdecomp : ((⊤ : SimpleGraph (Fin n)).toDigraph).IsArcDecomposition F := by
    rw [isArcDecomposition_iff_adj]
    refine ⟨fun i j hij u v ⟨hi, hj⟩ ↦ hij ?_, fun u v ↦ ?_⟩
    · have hEq : f i u = f j u := by rw [← hσ_eq i, ← hσ_eq j]; exact hi.symm.trans hj
      exact hdisj i j u hEq
    · simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, F]
      refine ⟨fun huv ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · obtain ⟨i, hi⟩ := hcov u v huv
        exact ⟨i, by rw [hσ_eq, hi]⟩
      · rw [hi, hσ_eq]
        exact (hne i u).symm
  refine HasDirectedCycleFactorization.of_isArcDecomposition hdecomp fun i ↦ ?_
  refine isDirectedCycleFactor_of_perm hn (σ i) (fun v ↦ ?_) (hσ_per i)
  simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, hσ_eq]
  exact (hne i v).symm

/-! ### Explicit finite base cases `K_8^*`, `K_{10}^*`, `K_{12}^*` -/

private def fin8Table : Fin 7 → Fin 8 → Fin 8
  | ⟨0, _⟩, u => ![5, 4, 1, 7, 0, 6, 3, 2] u
  | ⟨1, _⟩, u => ![6, 3, 0, 5, 2, 4, 7, 1] u
  | ⟨2, _⟩, u => ![3, 0, 5, 2, 1, 7, 4, 6] u
  | ⟨3, _⟩, u => ![7, 2, 6, 4, 5, 1, 0, 3] u
  | ⟨4, _⟩, u => ![2, 7, 3, 1, 6, 0, 5, 4] u
  | ⟨5, _⟩, u => ![4, 5, 7, 6, 3, 2, 1, 0] u
  | ⟨6, _⟩, u => ![1, 6, 4, 0, 7, 3, 2, 5] u

private def fin10Table : Fin 9 → Fin 10 → Fin 10
  | ⟨0, _⟩, u => ![2, 7, 9, 6, 5, 0, 8, 4, 1, 3] u
  | ⟨1, _⟩, u => ![6, 9, 1, 5, 8, 4, 2, 3, 0, 7] u
  | ⟨2, _⟩, u => ![4, 6, 3, 1, 2, 7, 9, 0, 5, 8] u
  | ⟨3, _⟩, u => ![9, 0, 5, 8, 3, 6, 7, 1, 2, 4] u
  | ⟨4, _⟩, u => ![3, 8, 0, 4, 6, 2, 1, 9, 7, 5] u
  | ⟨5, _⟩, u => ![7, 5, 8, 0, 1, 9, 4, 6, 3, 2] u
  | ⟨6, _⟩, u => ![8, 4, 7, 2, 0, 1, 3, 5, 9, 6] u
  | ⟨7, _⟩, u => ![5, 3, 6, 7, 9, 8, 0, 2, 4, 1] u
  | ⟨8, _⟩, u => ![1, 2, 4, 9, 7, 3, 5, 8, 6, 0] u

private def fin12Table : Fin 11 → Fin 12 → Fin 12
  | ⟨0, _⟩, u => ![6, 10, 7, 0, 2, 8, 1, 9, 3, 11, 4, 5] u
  | ⟨1, _⟩, u => ![11, 3, 9, 10, 7, 1, 5, 8, 6, 0, 2, 4] u
  | ⟨2, _⟩, u => ![2, 8, 11, 6, 3, 9, 7, 5, 4, 10, 0, 1] u
  | ⟨3, _⟩, u => ![5, 2, 3, 9, 1, 4, 8, 6, 10, 7, 11, 0] u
  | ⟨4, _⟩, u => ![7, 5, 4, 8, 11, 3, 0, 1, 9, 2, 6, 10] u
  | ⟨5, _⟩, u => ![1, 9, 6, 7, 8, 0, 11, 10, 2, 4, 5, 3] u
  | ⟨6, _⟩, u => ![8, 11, 1, 4, 0, 6, 10, 2, 7, 5, 3, 9] u
  | ⟨7, _⟩, u => ![3, 0, 5, 2, 10, 7, 4, 11, 1, 8, 9, 6] u
  | ⟨8, _⟩, u => ![9, 4, 10, 1, 5, 11, 2, 3, 0, 6, 7, 8] u
  | ⟨9, _⟩, u => ![10, 6, 0, 5, 9, 2, 3, 4, 11, 1, 8, 7] u
  | ⟨10, _⟩, u => ![4, 7, 8, 11, 6, 10, 9, 0, 5, 3, 1, 2] u

private lemma hasDirectedCycleFactorization_top_fin8 :
    ((⊤ : SimpleGraph (Fin 8)).toDigraph).HasDirectedCycleFactorization 8 :=
  hasDirectedCycleFactorization_top_fin_of_table (by decide) fin8Table
    (by decide) (by decide) (by decide)

private lemma hasDirectedCycleFactorization_top_fin10 :
    ((⊤ : SimpleGraph (Fin 10)).toDigraph).HasDirectedCycleFactorization 10 :=
  hasDirectedCycleFactorization_top_fin_of_table (by decide) fin10Table
    (by decide) (by decide) (by decide)

private lemma hasDirectedCycleFactorization_top_fin12 :
    ((⊤ : SimpleGraph (Fin 12)).toDigraph).HasDirectedCycleFactorization 12 :=
  hasDirectedCycleFactorization_top_fin_of_table (by decide) fin12Table
    (by decide) (by decide) (by decide)

/-! ### Path-doubling lift from directed Hamiltonian path decompositions -/

private def pathCycleEquiv {n : ℕ} (p : Fin n ≃ Fin n) : Fin (2 * n) ≃ Bool × Fin n where
  toFun k :=
    if h : k.val < n then (false, p ⟨k.val, h⟩)
    else (true, p ⟨2 * n - 1 - k.val, by omega⟩)
  invFun q :=
    match q.1 with
    | false => ⟨(p.symm q.2).val, by omega⟩
    | true => ⟨2 * n - 1 - (p.symm q.2).val, by omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    split_ifs with h
    · simp
    · simp only [Equiv.symm_apply_apply]
      omega
  right_inv q := by
    rcases q with ⟨_ | _, x⟩
    · dsimp only
      split_ifs with h
      · simp
      · exact absurd (p.symm x).isLt h
    · dsimp only
      split_ifs with h
      · exfalso; have := (p.symm x).isLt; omega
      · refine Prod.ext rfl ?_
        have hfin : (⟨2 * n - 1 - (2 * n - 1 - (p.symm x).val), by omega⟩ : Fin n) = p.symm x :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.apply_symm_apply]

private def pathDoublePerm {n : ℕ} (hn : 1 ≤ n) (p : Fin n ≃ Fin n) :
    Equiv.Perm (Bool × Fin n) :=
  (pathCycleEquiv p).symm.trans ((cycleShiftPerm (2 * n) (by omega)).trans (pathCycleEquiv p))

private lemma pathDoublePerm_minimalPeriod {n : ℕ} (hn : 1 ≤ n) (p : Fin n ≃ Fin n) :
    ∀ v : Bool × Fin n, Function.minimalPeriod (pathDoublePerm hn p) v = 2 * n :=
  minimalPeriod_conj_fin_add_one (by omega) (pathDoublePerm hn p) (pathCycleEquiv p) fun k ↦ by
    simp only [pathDoublePerm, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

private lemma pathDoublePerm_false {n : ℕ} (hn : 1 ≤ n) (p : Fin n ≃ Fin n) (j : Fin n) :
    pathDoublePerm hn p (false, p j) =
      if h : j.val + 1 < n then (false, p ⟨j.val + 1, h⟩) else (true, p j) := by
  have hk : pathCycleEquiv p ⟨j.val, by omega⟩ = (false, p j) := by
    dsimp only [pathCycleEquiv, Equiv.coe_fn_mk]
    split_ifs with h
    · rfl
    · exact absurd j.isLt h
  rw [← hk]
  simp only [pathDoublePerm, Equiv.trans_apply, Equiv.symm_apply_apply, cycleShiftPerm,
    Equiv.coe_fn_mk]
  dsimp only [pathCycleEquiv, Equiv.coe_fn_mk]
  have hmod : (j.val + 1) % (2 * n) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
  split_ifs with h1 h2
  · congr 2; exact Fin.ext hmod
  · omega
  · omega
  · refine Prod.ext rfl (congrArg p (Fin.ext ?_))
    dsimp only
    omega

private lemma pathDoublePerm_true {n : ℕ} (hn : 1 ≤ n) (p : Fin n ≃ Fin n) (j : Fin n) :
    pathDoublePerm hn p (true, p j) =
      if h : 0 < j.val then (true, p ⟨j.val - 1, by omega⟩) else (false, p j) := by
  have hk : pathCycleEquiv p ⟨2 * n - 1 - j.val, by omega⟩ = (true, p j) := by
    dsimp only [pathCycleEquiv, Equiv.coe_fn_mk]
    split_ifs with h
    · exfalso; have := j.isLt; omega
    · refine Prod.ext rfl (congrArg p (Fin.ext (by dsimp only; omega)))
  rw [← hk]
  simp only [pathDoublePerm, Equiv.trans_apply, Equiv.symm_apply_apply, cycleShiftPerm,
    Equiv.coe_fn_mk]
  dsimp only [pathCycleEquiv, Equiv.coe_fn_mk]
  have hjlt := j.isLt
  by_cases hj0 : 0 < j.val
  · simp only [hj0, ↓reduceDIte]
    have hmod : (2 * n - 1 - j.val + 1) % (2 * n) = 2 * n - j.val := by
      rw [show 2 * n - 1 - j.val + 1 = 2 * n - j.val by omega, Nat.mod_eq_of_lt (by omega)]
    split_ifs with h1
    · omega
    · refine Prod.ext rfl (congrArg p (Fin.ext ?_))
      dsimp only
      omega
  · simp only [hj0, ↓reduceDIte]
    have hmod : (2 * n - 1 - j.val + 1) % (2 * n) = 0 := by
      rw [show 2 * n - 1 - j.val + 1 = 2 * n by omega, Nat.mod_self]
    split_ifs with h1
    · refine Prod.ext rfl (congrArg p (Fin.ext ?_))
      dsimp only
      omega
    · omega

private lemma pathDoublePerm_adj_iff {n : ℕ} (hn : 1 ≤ n) (p : Fin n ≃ Fin n)
    (u v : Bool × Fin n) :
    v = pathDoublePerm hn p u ↔
      (u.1 = false ∧ v.1 = false ∧ ∃ j : Fin (n - 1),
        p ⟨j.val, by omega⟩ = u.2 ∧ p ⟨j.val + 1, by omega⟩ = v.2) ∨
      (u.1 = true ∧ v.1 = true ∧ ∃ j : Fin (n - 1),
        p ⟨j.val + 1, by omega⟩ = u.2 ∧ p ⟨j.val, by omega⟩ = v.2) ∨
      (u.1 = false ∧ v.1 = true ∧ u.2 = p ⟨n - 1, by omega⟩ ∧ v.2 = u.2) ∨
      (u.1 = true ∧ v.1 = false ∧ u.2 = p ⟨0, by omega⟩ ∧ v.2 = u.2) := by
  rcases u with ⟨b₁, x⟩
  rcases v with ⟨b₂, y⟩
  set j : Fin n := p.symm x
  have hjlt : j.val < n := j.isLt
  have hjx : p j = x := p.apply_symm_apply x
  rw [← hjx]
  cases b₁
  · rw [pathDoublePerm_false hn p j]
    split_ifs with hlt
    · constructor
      · rintro ⟨⟩
        left
        refine ⟨rfl, rfl, ⟨j.val, by omega⟩, rfl, rfl⟩
      · rintro (⟨-, hb2, k, hk1, hk2⟩ | ⟨hfalse, -⟩ | ⟨-, -, heq, -⟩ | ⟨hfalse, -⟩)
        · have hkj : k.val = j.val := congrArg Fin.val (p.injective hk1)
          subst hb2
          refine Prod.ext rfl ?_
          rw [← hk2]
          exact congrArg p (Fin.ext (by dsimp only; omega))
        · cases hfalse
        · have hjeq := congrArg Fin.val (p.injective heq)
          dsimp only at hjeq
          omega
        · cases hfalse
    · have hjtop : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      constructor
      · rintro ⟨⟩
        right; right; left
        exact ⟨rfl, rfl, congrArg p hjtop, rfl⟩
      · rintro (⟨-, -, k, hk1, -⟩ | ⟨hfalse, -⟩ | ⟨-, hb2, -, hy⟩ | ⟨hfalse, -⟩)
        · have hkj : k.val = j.val := congrArg Fin.val (p.injective hk1)
          omega
        · cases hfalse
        · subst hb2; exact Prod.ext rfl hy
        · cases hfalse
  · rw [pathDoublePerm_true hn p j]
    split_ifs with hpos
    · constructor
      · rintro ⟨⟩
        right; left
        refine ⟨rfl, rfl, ⟨j.val - 1, by omega⟩, ?_, rfl⟩
        exact congrArg p (Fin.ext (by dsimp only; omega))
      · rintro (⟨hfalse, -⟩ | ⟨-, hb2, k, hk1, hk2⟩ | ⟨hfalse, -⟩ | ⟨-, -, heq, -⟩)
        · cases hfalse
        · have hkj : k.val + 1 = j.val := congrArg Fin.val (p.injective hk1)
          subst hb2
          refine Prod.ext rfl ?_
          rw [← hk2]
          exact congrArg p (Fin.ext (by dsimp only; omega))
        · cases hfalse
        · have hjeq := congrArg Fin.val (p.injective heq)
          dsimp only at hjeq
          omega
    · have hjbot : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      constructor
      · rintro ⟨⟩
        right; right; right
        exact ⟨rfl, rfl, congrArg p hjbot, rfl⟩
      · rintro (⟨hfalse, -⟩ | ⟨-, -, k, hk1, -⟩ | ⟨hfalse, -⟩ | ⟨-, hb2, -, hy⟩)
        · cases hfalse
        · have hkj : k.val + 1 = j.val := congrArg Fin.val (p.injective hk1)
          omega
        · cases hfalse
        · subst hb2; exact Prod.ext rfl hy

private lemma hasDirectedCycleFactorization_double_of_hamPaths {n : ℕ} (hn : 7 ≤ n)
    (P : Fin n → Fin n ≃ Fin n)
    (hdisj : ∀ i₁ i₂ (j₁ j₂ : Fin (n - 1)),
      P i₁ ⟨j₁.val, by omega⟩ = P i₂ ⟨j₂.val, by omega⟩ →
      P i₁ ⟨j₁.val + 1, by omega⟩ = P i₂ ⟨j₂.val + 1, by omega⟩ → i₁ = i₂)
    (hcov : ∀ u v : Fin n, u ≠ v → ∃ (i : Fin n) (j : Fin (n - 1)),
      P i ⟨j.val, by omega⟩ = u ∧ P i ⟨j.val + 1, by omega⟩ = v)
    (hstart : Function.Bijective fun i : Fin n ↦ P i ⟨0, by omega⟩)
    (hend : Function.Bijective fun i : Fin n ↦ P i ⟨n - 1, by omega⟩) :
    ((⊤ : SimpleGraph (Fin (2 * n))).toDigraph).HasDirectedCycleFactorization (2 * n) := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Bool × Fin n) := ⟨(false, ⟨0, by omega⟩)⟩
  have : Nonempty (Fin n ⊕ Fin (n - 1)) := ⟨Sum.inl ⟨0, by omega⟩⟩
  obtain ⟨Fbip, hFbip_decomp, hFbip_fac⟩ := completeBipartiteMinusMatching_hamiltonian_decomp hn
  let σ : Fin n → Equiv.Perm (Bool × Fin n) := fun i ↦ pathDoublePerm hn1 (P i)
  let Fpath : Fin n → Digraph (Bool × Fin n) := fun i ↦ ⟨fun u v ↦ v = σ i u⟩
  let F : Fin n ⊕ Fin (n - 1) → Digraph (Bool × Fin n) := Sum.elim Fpath Fbip
  have hpath_ne : ∀ (i : Fin n) (u : Bool × Fin n), σ i u ≠ u := by
    intro i u heq
    have hfix : Function.IsPeriodicPt (σ i) 1 u := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, heq]
    have hdvd := hfix.minimalPeriod_dvd
    rw [pathDoublePerm_minimalPeriod hn1 (P i) u] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpath_disj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ u v, ¬ ((Fpath i₁).Adj u v ∧ (Fpath i₂).Adj u v) := by
    intro i₁ i₂ hne u v ⟨h1, h2⟩
    apply hne
    rw [show (Fpath i₁).Adj u v ↔ v = pathDoublePerm hn1 (P i₁) u from Iff.rfl,
      pathDoublePerm_adj_iff] at h1
    rw [show (Fpath i₂).Adj u v ↔ v = pathDoublePerm hn1 (P i₂) u from Iff.rfl,
      pathDoublePerm_adj_iff] at h2
    rcases u with ⟨b₁, x⟩
    rcases v with ⟨b₂, y⟩
    cases b₁ <;> cases b₂
    · rcases h1 with ⟨-, -, j₁, ha1, hb1⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
      · rcases h2 with ⟨-, -, j₂, ha2, hb2⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
        · exact hdisj i₁ i₂ j₁ j₂ (ha1.trans ha2.symm) (hb1.trans hb2.symm)
        · cases h
        · cases h
        · cases h
      · cases h
      · cases h
      · cases h
    · rcases h1 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, ha1, -⟩ | ⟨h, -⟩
      · cases h
      · cases h
      · rcases h2 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, ha2, -⟩ | ⟨h, -⟩
        · cases h
        · cases h
        · exact hend.1 (ha1.symm.trans ha2)
        · cases h
      · cases h
    · rcases h1 with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, ha1, -⟩
      · cases h
      · cases h
      · cases h
      · rcases h2 with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, ha2, -⟩
        · cases h
        · cases h
        · cases h
        · exact hstart.1 (ha1.symm.trans ha2)
    · rcases h1 with ⟨h, -⟩ | ⟨-, -, j₁, ha1, hb1⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      · cases h
      · rcases h2 with ⟨h, -⟩ | ⟨-, -, j₂, ha2, hb2⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
        · cases h
        · exact hdisj i₁ i₂ j₁ j₂ (hb1.trans hb2.symm) (ha1.trans ha2.symm)
        · cases h
        · cases h
      · cases h
      · cases h
  have hpath_not_bip : ∀ i u v, (Fpath i).Adj u v →
      ¬ (completeBipartiteMinusMatching n).Adj u v := by
    intro i u v hp hb
    rw [show (Fpath i).Adj u v ↔ v = pathDoublePerm hn1 (P i) u from Iff.rfl,
      pathDoublePerm_adj_iff] at hp
    rw [completeBipartiteMinusMatching_adj] at hb
    rcases hp with ⟨hu, hv, -⟩ | ⟨hu, hv, -⟩ | ⟨-, -, -, hEq⟩ | ⟨-, -, -, hEq⟩
    · exact hb.1 (hu.trans hv.symm)
    · exact hb.1 (hu.trans hv.symm)
    · exact hb.2 hEq.symm
    · exact hb.2 hEq.symm
  have hdecomp : ((⊤ : SimpleGraph (Bool × Fin n)).toDigraph).IsArcDecomposition F := by
    rw [isArcDecomposition_iff_adj]
    refine ⟨fun x y hxy u v ⟨hx, hy⟩ ↦ ?_, fun u v ↦ ?_⟩
    · rcases x with i₁ | k₁ <;> rcases y with i₂ | k₂
      · exact hpath_disj i₁ i₂ (fun h ↦ hxy (congrArg Sum.inl h)) u v ⟨hx, hy⟩
      · exact hpath_not_bip i₁ u v hx (hFbip_decomp.le k₂ hy)
      · exact hpath_not_bip i₂ u v hy (hFbip_decomp.le k₁ hx)
      · exact hxy (congrArg Sum.inr (hFbip_decomp.adj_unique hx hy))
    · simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      constructor
      · intro huv
        rcases u with ⟨b₁, x⟩
        rcases v with ⟨b₂, y⟩
        cases b₁ <;> cases b₂
        · have hxy : x ≠ y := fun h ↦ huv (Prod.ext rfl h)
          obtain ⟨i, j, hx, hy⟩ := hcov x y hxy
          refine ⟨Sum.inl i, ?_⟩
          exact (pathDoublePerm_adj_iff hn1 (P i) (false, x) (false, y)).mpr
            (Or.inl ⟨rfl, rfl, j, hx, hy⟩)
        · by_cases hxy : x = y
          · subst hxy
            obtain ⟨i, hi⟩ := hend.2 x
            refine ⟨Sum.inl i, ?_⟩
            exact (pathDoublePerm_adj_iff hn1 (P i) (false, x) (true, x)).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hi.symm, rfl⟩)))
          · have hbip : (completeBipartiteMinusMatching n).Adj (false, x) (true, y) :=
              (completeBipartiteMinusMatching_adj (false, x) (true, y)).mpr
                ⟨Bool.false_ne_true, hxy⟩
            obtain ⟨k, hk⟩ := hFbip_decomp.adj_iff.mp hbip
            exact ⟨Sum.inr k, hk⟩
        · by_cases hxy : x = y
          · subst hxy
            obtain ⟨i, hi⟩ := hstart.2 x
            refine ⟨Sum.inl i, ?_⟩
            exact (pathDoublePerm_adj_iff hn1 (P i) (true, x) (false, x)).mpr
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hi.symm, rfl⟩)))
          · have hbip : (completeBipartiteMinusMatching n).Adj (true, x) (false, y) :=
              (completeBipartiteMinusMatching_adj (true, x) (false, y)).mpr
                ⟨Bool.false_ne_true.symm, hxy⟩
            obtain ⟨k, hk⟩ := hFbip_decomp.adj_iff.mp hbip
            exact ⟨Sum.inr k, hk⟩
        · have hxy : x ≠ y := fun h ↦ huv (Prod.ext rfl h)
          obtain ⟨i, j, hy, hx⟩ := hcov y x hxy.symm
          refine ⟨Sum.inl i, ?_⟩
          exact (pathDoublePerm_adj_iff hn1 (P i) (true, x) (true, y)).mpr
            (Or.inr (Or.inl ⟨rfl, rfl, j, hx, hy⟩))
      · rintro ⟨i | k, hik⟩
        · intro heq
          subst heq
          exact hpath_ne i u hik.symm
        · have hb := (completeBipartiteMinusMatching_adj u v).mp (hFbip_decomp.le k hik)
          intro heq
          exact hb.1 (congrArg Prod.fst heq)
  have hbip_le : completeBipartiteMinusMatching n ≤ (⊤ : SimpleGraph (Bool × Fin n)).toDigraph :=
    fun u v huv ↦ by
      rw [completeBipartiteMinusMatching_adj] at huv
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      intro heq
      exact huv.1 (congrArg Prod.fst heq)
  have hcf_prod : ((⊤ : SimpleGraph (Bool × Fin n)).toDigraph).HasDirectedCycleFactorization
      (2 * n) := by
    refine HasDirectedCycleFactorization.of_isArcDecomposition hdecomp fun x ↦ ?_
    rcases x with i | k
    · exact isDirectedCycleFactor_of_perm (by omega) (σ i)
        (fun v ↦ (SimpleGraph.toDigraph_adj _ _ _).mpr (hpath_ne i v).symm)
        (pathDoublePerm_minimalPeriod hn1 (P i))
    · exact (hFbip_fac k).mono hbip_le
  let eFin : Bool × Fin n ≃ Fin (2 * n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
  let eIso : ((⊤ : SimpleGraph (Bool × Fin n)).toDigraph).Iso
      ((⊤ : SimpleGraph (Fin (2 * n))).toDigraph) :=
    { toEquiv := eFin
      map_rel_iff' := by
        intro u v
        simp [SimpleGraph.toDigraph_adj, eFin.injective.eq_iff] }
  exact (eIso.hasDirectedCycleFactorization_iff).mp hcf_prod

/-! ### Odd half-splitting via vertex deletion -/

private lemma hasDirectedCycleFactorization_double_of_succ {n : ℕ} (hn : 7 ≤ n)
    (hsucc : ((⊤ : SimpleGraph (Option (Fin n))).toDigraph).HasDirectedCycleFactorization (n + 1)) :
    ((⊤ : SimpleGraph (Fin (2 * n))).toDigraph).HasDirectedCycleFactorization (2 * n) := by
  let D : Digraph (Option (Fin n)) := (⊤ : SimpleGraph (Option (Fin n))).toDigraph
  have hdeg : ∀ v : Option (Fin n), D.outDegree v = n := by
    intro v
    classical
    rw [outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w : Option (Fin n) ↦ D.Adj v w) = Finset.univ.erase v := by
      ext w
      simp [D, SimpleGraph.toDigraph_adj, eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
    omega
  obtain ⟨-, F, hdecomp, hfac⟩ := hsucc.exists_fin_of_outDegree hdeg
  have hex : ∀ i : Fin n, ∃ τ : Equiv.Perm (Option (Fin n)),
      D.IsOneFactor τ ∧ (∀ v, Function.minimalPeriod τ v = n + 1) ∧
      F i = ⟨fun u v ↦ v = τ u⟩ :=
    fun i ↦ (isDirectedCycleFactor_iff_exists_perm (by omega)).mp (hfac i)
  choose τ _ hτ_per hF_eq using hex
  have hiter_ne_none : ∀ (i : Fin n) (j : Fin n), ((τ i)^[j.val + 1]) none ≠ none := by
    intro i j heq
    have h0 : 0 < Function.minimalPeriod (τ i) none := by rw [hτ_per i none]; omega
    have hj : j.val + 1 < Function.minimalPeriod (τ i) none := by rw [hτ_per i none]; omega
    have hEq := Function.iterate_injOn_Iio_minimalPeriod hj h0 heq
    omega
  let Pfun : Fin n → Fin n → Fin n := fun i j ↦
    (((τ i)^[j.val + 1]) none).get (Option.isSome_iff_ne_none.mpr (hiter_ne_none i j))
  have hPfun_some : ∀ (i j : Fin n), some (Pfun i j) = ((τ i)^[j.val + 1]) none :=
    fun i j ↦ Option.some_get _
  have hPfun_inj : ∀ i : Fin n, Function.Injective (Pfun i) := by
    intro i j₁ j₂ hEq
    have hsome : ((τ i)^[j₁.val + 1]) none = ((τ i)^[j₂.val + 1]) none := by
      rw [← hPfun_some, ← hPfun_some, hEq]
    have h1 : j₁.val + 1 < Function.minimalPeriod (τ i) none := by rw [hτ_per i none]; omega
    have h2 : j₂.val + 1 < Function.minimalPeriod (τ i) none := by rw [hτ_per i none]; omega
    have hval := Function.iterate_injOn_Iio_minimalPeriod h1 h2 hsome
    exact Fin.ext (by omega)
  let P : Fin n → Fin n ≃ Fin n := fun i ↦
    Equiv.ofBijective (Pfun i) (Finite.injective_iff_bijective.mp (hPfun_inj i))
  have hP_step : ∀ (i : Fin n) (j : Fin (n - 1)),
      τ i (some (P i ⟨j.val, by omega⟩)) = some (P i ⟨j.val + 1, by omega⟩) := by
    intro i j
    change τ i (some (Pfun i ⟨j.val, by omega⟩)) = some (Pfun i ⟨j.val + 1, by omega⟩)
    rw [hPfun_some, hPfun_some, ← Function.iterate_succ_apply' (τ i) (j.val + 1) none]
  have hP_start_eq : ∀ i : Fin n, τ i none = some (P i ⟨0, by omega⟩) := by
    intro i
    change τ i none = some (Pfun i ⟨0, by omega⟩)
    rw [hPfun_some]
    simp
  have hP_end_eq : ∀ i : Fin n, τ i (some (P i ⟨n - 1, by omega⟩)) = none := by
    intro i
    change τ i (some (Pfun i ⟨n - 1, by omega⟩)) = none
    rw [hPfun_some, ← Function.iterate_succ_apply' (τ i) (n - 1 + 1) none,
      show Nat.succ (n - 1 + 1) = Function.minimalPeriod (τ i) none by rw [hτ_per i none]; omega]
    exact Function.iterate_minimalPeriod
  refine hasDirectedCycleFactorization_double_of_hamPaths hn P ?_ ?_ ?_ ?_
  · intro i₁ i₂ j₁ j₂ hu hv
    have ha1 : (F i₁).Adj (some (P i₁ ⟨j₁.val, by omega⟩))
        (some (P i₁ ⟨j₁.val + 1, by omega⟩)) := by
      rw [hF_eq i₁]; exact (hP_step i₁ j₁).symm
    have ha2 : (F i₂).Adj (some (P i₁ ⟨j₁.val, by omega⟩))
        (some (P i₁ ⟨j₁.val + 1, by omega⟩)) := by
      rw [hu, hv, hF_eq i₂]; exact (hP_step i₂ j₂).symm
    exact hdecomp.adj_unique ha1 ha2
  · intro u v huv
    have hD : D.Adj (some u) (some v) := by
      simp [D, SimpleGraph.toDigraph_adj, huv]
    obtain ⟨i, hi⟩ := hdecomp.adj_iff.mp hD
    rw [hF_eq i] at hi
    change some v = τ i (some u) at hi
    set j : Fin n := (P i).symm u
    have hjlt : j.val < n := j.isLt
    have hju : P i j = u := (P i).apply_symm_apply u
    have hj_lt : j.val < n - 1 := by
      by_contra hge
      have hjtop : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hnone : τ i (some u) = none := by rw [← hju, hjtop, hP_end_eq i]
      rw [hnone] at hi
      cases hi
    refine ⟨i, ⟨j.val, hj_lt⟩, hju, ?_⟩
    have hnext : some (P i ⟨j.val + 1, by omega⟩) = some v := by
      rw [← hP_step i ⟨j.val, hj_lt⟩, hju, ← hi]
    exact Option.some.inj hnext
  · refine Finite.injective_iff_bijective.mp fun i₁ i₂ hEq ↦ ?_
    have ha1 : (F i₁).Adj none (some (P i₁ ⟨0, by omega⟩)) := by
      rw [hF_eq i₁]; exact (hP_start_eq i₁).symm
    have ha2 : (F i₂).Adj none (some (P i₁ ⟨0, by omega⟩)) := by
      rw [hEq, hF_eq i₂]; exact (hP_start_eq i₂).symm
    exact hdecomp.adj_unique ha1 ha2
  · refine Finite.injective_iff_bijective.mp fun i₁ i₂ hEq ↦ ?_
    have ha1 : (F i₁).Adj (some (P i₁ ⟨n - 1, by omega⟩)) none := by
      rw [hF_eq i₁]; exact (hP_end_eq i₁).symm
    have ha2 : (F i₂).Adj (some (P i₁ ⟨n - 1, by omega⟩)) none := by
      rw [hEq, hF_eq i₂]; exact (hP_end_eq i₂).symm
    exact hdecomp.adj_unique ha1 ha2

/-! ### Even half-splitting via Walecki terrace paths -/

private def waleckiVal (n j : ℕ) : ℕ :=
  if j % 2 = 1 then (j + 1) / 2
  else if j = 0 then 0
  else n - j / 2

private lemma waleckiVal_lt {s j : ℕ} (hj : j < 2 * s) : waleckiVal (2 * s) j < 2 * s := by
  unfold waleckiVal
  split_ifs <;> omega

private lemma waleckiVal_inj {s j₁ j₂ : ℕ} (h1 : j₁ < 2 * s) (h2 : j₂ < 2 * s)
    (heq : waleckiVal (2 * s) j₁ = waleckiVal (2 * s) j₂) : j₁ = j₂ := by
  unfold waleckiVal at heq
  split_ifs at heq <;> omega

private lemma waleckiVal_diff {s j : ℕ} (hj : j + 1 < 2 * s) :
    (waleckiVal (2 * s) (j + 1) + 2 * s - waleckiVal (2 * s) j) % (2 * s) =
      if j % 2 = 0 then j + 1 else 2 * s - (j + 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : waleckiVal (2 * s) 1 = 1 := rfl
    have h0 : waleckiVal (2 * s) 0 = 0 := rfl
    rw [Nat.zero_add, h1, h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  · by_cases he : j % 2 = 0
    · have h1 : waleckiVal (2 * s) (j + 1) = (j + 1 + 1) / 2 := by
        unfold waleckiVal; split_ifs <;> omega
      have h2 : waleckiVal (2 * s) j = 2 * s - j / 2 := by
        unfold waleckiVal; split_ifs <;> omega
      rw [h1, h2, ite_eq_left_iff.mpr (fun h ↦ absurd he h),
        show (j + 1 + 1) / 2 + 2 * s - (2 * s - j / 2) = j + 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    · have h1 : waleckiVal (2 * s) (j + 1) = 2 * s - (j + 1) / 2 := by
        unfold waleckiVal; split_ifs <;> first | contradiction | omega
      have h2 : waleckiVal (2 * s) j = (j + 1) / 2 := by
        unfold waleckiVal; split_ifs <;> omega
      rw [h1, h2, ite_eq_right_iff.mpr (fun h ↦ absurd h he),
        show 2 * s - (j + 1) / 2 + 2 * s - (j + 1) / 2 = (2 * s - (j + 1)) + 2 * s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_eq_imp_eq {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have ha : a % n < n := Nat.mod_lt a (by omega)
  have h1 : (a + b) % n = if a % n + b < n then a % n + b else a % n + b - n := by
    rw [← Nat.mod_add_mod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show a % n + b = (a % n + b - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (a + c) % n = if a % n + c < n then a % n + c else a % n + c - n := by
    rw [← Nat.mod_add_mod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show a % n + c = (a % n + c - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma nat_diff_mod_add_eq {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + (y + n - x) % n) % n = y := by
  by_cases hle : x ≤ y
  · have hd : (y + n - x) % n = y - x := by
      rw [show y + n - x = (y - x) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hd, show x + (y - x) = y by omega, Nat.mod_eq_of_lt hy]
  · have hd : (y + n - x) % n = y + n - x := Nat.mod_eq_of_lt (by omega)
    rw [hd, show x + (y + n - x) = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma nat_diff_mod_translate {n a b i : ℕ} (ha : a < n) (hb : b < n) :
    ((b + i) % n + n - (a + i) % n) % n = (b + n - a) % n := by
  have hn : 0 < n := by omega
  apply add_mod_eq_imp_eq (a := (a + i) % n) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
  rw [nat_diff_mod_add_eq (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), Nat.mod_add_mod,
    show a + i + (b + n - a) % n = (a + (b + n - a) % n) + i by omega]
  conv_rhs => rw [← Nat.mod_add_mod, nat_diff_mod_add_eq ha hb]

private lemma hasDirectedCycleFactorization_top_four_mul {s : ℕ} (hs : 4 ≤ s) :
    ((⊤ : SimpleGraph (Fin (2 * (2 * s)))).toDigraph).HasDirectedCycleFactorization
      (2 * (2 * s)) := by
  let n : ℕ := 2 * s
  let Pfun : Fin n → Fin n → Fin n := fun i j ↦
    ⟨(waleckiVal n j.val + i.val) % n, Nat.mod_lt _ (by omega)⟩
  have hPfun_inj : ∀ i : Fin n, Function.Injective (Pfun i) := by
    intro i j₁ j₂ hEq
    have hv : (waleckiVal n j₁.val + i.val) % n = (waleckiVal n j₂.val + i.val) % n :=
      congrArg Fin.val hEq
    rw [add_comm (waleckiVal n j₁.val), add_comm (waleckiVal n j₂.val)] at hv
    exact Fin.ext (waleckiVal_inj j₁.isLt j₂.isLt
      (add_mod_eq_imp_eq (waleckiVal_lt j₁.isLt) (waleckiVal_lt j₂.isLt) hv))
  let P : Fin n → Fin n ≃ Fin n := fun i ↦
    Equiv.ofBijective (Pfun i) (Finite.injective_iff_bijective.mp (hPfun_inj i))
  refine hasDirectedCycleFactorization_double_of_hamPaths (by omega) P ?_ ?_ ?_ ?_
  · intro i₁ i₂ j₁ j₂ hu hv
    have hu' : (waleckiVal n j₁.val + i₁.val) % n = (waleckiVal n j₂.val + i₂.val) % n :=
      congrArg Fin.val hu
    have hv' : (waleckiVal n (j₁.val + 1) + i₁.val) % n =
        (waleckiVal n (j₂.val + 1) + i₂.val) % n := congrArg Fin.val hv
    have hdiff : (waleckiVal n (j₁.val + 1) + n - waleckiVal n j₁.val) % n =
        (waleckiVal n (j₂.val + 1) + n - waleckiVal n j₂.val) % n := by
      calc
        (waleckiVal n (j₁.val + 1) + n - waleckiVal n j₁.val) % n
            = ((waleckiVal n (j₁.val + 1) + i₁.val) % n + n -
                (waleckiVal n j₁.val + i₁.val) % n) % n :=
              (nat_diff_mod_translate (waleckiVal_lt (by omega)) (waleckiVal_lt (by omega))).symm
        _ = ((waleckiVal n (j₂.val + 1) + i₂.val) % n + n -
              (waleckiVal n j₂.val + i₂.val) % n) % n := by rw [hu', hv']
        _ = (waleckiVal n (j₂.val + 1) + n - waleckiVal n j₂.val) % n :=
              nat_diff_mod_translate (waleckiVal_lt (by omega)) (waleckiVal_lt (by omega))
    rw [waleckiVal_diff (by omega), waleckiVal_diff (by omega)] at hdiff
    have hjEq : j₁.val = j₂.val := by split_ifs at hdiff <;> omega
    rw [hjEq] at hu'
    exact Fin.ext (add_mod_eq_imp_eq i₁.isLt i₂.isLt hu')
  · intro u v huv
    let d : ℕ := (v.val + n - u.val) % n
    have hd_lt : d < n := Nat.mod_lt _ (by omega)
    have hd_pos : 0 < d := by
      by_contra h0
      have hdz : d = 0 := by omega
      have hEq : u.val = v.val := by
        have hsum := nat_diff_mod_add_eq u.isLt v.isLt
        rw [show (v.val + n - u.val) % n = 0 from hdz, add_zero, Nat.mod_eq_of_lt u.isLt] at hsum
        exact hsum
      exact huv (Fin.ext hEq)
    let jval : ℕ := if d % 2 = 1 then d - 1 else n - 1 - d
    have hj_lt : jval < n - 1 := by dsimp only [jval]; split_ifs <;> omega
    let j : Fin (n - 1) := ⟨jval, hj_lt⟩
    let i : Fin n := ⟨(u.val + n - waleckiVal n jval) % n, Nat.mod_lt _ (by omega)⟩
    refine ⟨i, j, Fin.ext ?_, Fin.ext ?_⟩
    · change (waleckiVal n jval + (u.val + n - waleckiVal n jval) % n) % n = u.val
      exact nat_diff_mod_add_eq (waleckiVal_lt (by omega)) u.isLt
    · change (waleckiVal n (jval + 1) + i.val) % n = v.val
      have hwd : (waleckiVal n (jval + 1) + n - waleckiVal n jval) % n = d := by
        rw [waleckiVal_diff (by omega)]
        dsimp only [jval]
        split_ifs <;> omega
      have hstep : (waleckiVal n jval + d) % n = waleckiVal n (jval + 1) := by
        rw [← hwd]
        exact nat_diff_mod_add_eq (waleckiVal_lt (by omega)) (waleckiVal_lt (by omega))
      calc
        (waleckiVal n (jval + 1) + i.val) % n
            = ((waleckiVal n jval + d) % n + i.val) % n := by rw [hstep]
        _ = (waleckiVal n jval + d + i.val) % n := Nat.mod_add_mod _ _ _
        _ = ((waleckiVal n jval + i.val) + d) % n := by congr 1; omega
        _ = ((waleckiVal n jval + i.val) % n + d) % n := (Nat.mod_add_mod _ _ _).symm
        _ = (u.val + d) % n := by
              rw [nat_diff_mod_add_eq (waleckiVal_lt (by omega)) u.isLt]
        _ = v.val := nat_diff_mod_add_eq u.isLt v.isLt
  · refine Finite.injective_iff_bijective.mp fun i₁ i₂ hEq ↦ ?_
    have hv := congrArg Fin.val hEq
    change (waleckiVal n 0 + i₁.val) % n = (waleckiVal n 0 + i₂.val) % n at hv
    exact Fin.ext (add_mod_eq_imp_eq i₁.isLt i₂.isLt hv)
  · refine Finite.injective_iff_bijective.mp fun i₁ i₂ hEq ↦ ?_
    have hv := congrArg Fin.val hEq
    change (waleckiVal n (n - 1) + i₁.val) % n = (waleckiVal n (n - 1) + i₂.val) % n at hv
    exact Fin.ext (add_mod_eq_imp_eq i₁.isLt i₂.isLt hv)

private lemma hasDirectedCycleFactorization_top_two_mul_fin :
    ∀ t : ℕ, 4 ≤ t →
      ((⊤ : SimpleGraph (Fin (2 * t))).toDigraph).HasDirectedCycleFactorization (2 * t) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases h4 : t = 4
    · subst h4; exact hasDirectedCycleFactorization_top_fin8
    by_cases h5 : t = 5
    · subst h5; exact hasDirectedCycleFactorization_top_fin10
    by_cases h6 : t = 6
    · subst h6; exact hasDirectedCycleFactorization_top_fin12
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · have h2s : t = 2 * s := by omega
      subst h2s
      exact hasDirectedCycleFactorization_top_four_mul (by omega)
    · subst hs
      have hih := ih (s + 1) (by omega) (by omega)
      let eOpt : Fin (2 * (s + 1)) ≃ Option (Fin (2 * s + 1)) :=
        (Fintype.equivFinOfCardEq (by simp; omega)).symm
      let eIso : ((⊤ : SimpleGraph (Fin (2 * (s + 1)))).toDigraph).Iso
          ((⊤ : SimpleGraph (Option (Fin (2 * s + 1)))).toDigraph) :=
        { toEquiv := eOpt
          map_rel_iff' := by
            intro u v
            simp [SimpleGraph.toDigraph_adj, eOpt.injective.eq_iff] }
      have hsucc : ((⊤ : SimpleGraph (Option (Fin (2 * s + 1)))).toDigraph)
          |>.HasDirectedCycleFactorization ((2 * s + 1) + 1) := by
        rw [show (2 * s + 1) + 1 = 2 * (s + 1) by omega]
        exact (eIso.hasDirectedCycleFactorization_iff).mp hih
      exact hasDirectedCycleFactorization_double_of_succ (by omega) hsucc

/-- **Tillson's Hamiltonian decomposition theorem** (T. W. Tillson, *A Hamiltonian decomposition
of $K_{2m}^*$, $2m \ge 8$*, Journal of Combinatorial Theory, Series B **29**(1) (1980), 68–74):
for every `t ≥ 4` and every finite vertex set `V` of cardinality `2 * t`, the bidirected complete
digraph `((⊤ : SimpleGraph V).toDigraph)` admits a uniform directed `(2 * t)`-cycle
factorization. -/
theorem tillson_even_hamiltonian_directedCycleFactorization {V : Type*} [Fintype V] {t : ℕ}
    (ht : 4 ≤ t) (hcard : Fintype.card V = 2 * t) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization (2 * t) := by
  let e : V ≃ Fin (2 * t) := Fintype.equivFinOfCardEq hcard
  let eIso : ((⊤ : SimpleGraph V).toDigraph).Iso
      ((⊤ : SimpleGraph (Fin (2 * t))).toDigraph) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [SimpleGraph.toDigraph_adj, e.injective.eq_iff] }
  exact (eIso.hasDirectedCycleFactorization_iff).mpr
    (hasDirectedCycleFactorization_top_two_mul_fin t ht)

/-! ### Tillson's six-vertex Hamiltonian obstruction (`K_6^*`) -/

private abbrev SixTuple := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def permToSixTuple (τ : Equiv.Perm (Fin 6)) : SixTuple :=
  (τ 0, τ 1, τ 2, τ 3, τ 4, τ 5)

private def cycleFun6 (v₁ v₂ v₃ v₄ v₅ x : Fin 6) : Fin 6 :=
  if x = 0 then v₁
  else if x = v₁ then v₂
  else if x = v₂ then v₃
  else if x = v₃ then v₄
  else if x = v₄ then v₅
  else 0

private def cycleTuple6 (v₁ v₂ v₃ v₄ v₅ : Fin 6) : SixTuple :=
  (cycleFun6 v₁ v₂ v₃ v₄ v₅ 0, cycleFun6 v₁ v₂ v₃ v₄ v₅ 1,
   cycleFun6 v₁ v₂ v₃ v₄ v₅ 2, cycleFun6 v₁ v₂ v₃ v₄ v₅ 3,
   cycleFun6 v₁ v₂ v₃ v₄ v₅ 4, cycleFun6 v₁ v₂ v₃ v₄ v₅ 5)

private def nonZeroFin6 : List (Fin 6) := [1, 2, 3, 4, 5]

private lemma mem_nonZeroFin6 {x : Fin 6} (hx : x ≠ 0) : x ∈ nonZeroFin6 := by
  fin_cases x <;> simp [nonZeroFin6] at hx ⊢

private def validCycleTuples6 (a : Fin 6) : List SixTuple :=
  (nonZeroFin6.filter fun v₂ ↦ decide (v₂ ≠ a ∧ v₂.val ≠ (a.val + 1) % 6)).flatMap fun v₂ ↦
  (nonZeroFin6.filter fun v₃ ↦
    decide (v₃ ≠ a ∧ v₃ ≠ v₂ ∧ v₃.val ≠ (v₂.val + 1) % 6)).flatMap fun v₃ ↦
  (nonZeroFin6.filter fun v₄ ↦
    decide (v₄ ≠ a ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃ ∧ v₄.val ≠ (v₃.val + 1) % 6)).flatMap fun v₄ ↦
  (nonZeroFin6.filter fun v₅ ↦
    decide (v₅ ≠ a ∧ v₅ ≠ v₂ ∧ v₅ ≠ v₃ ∧ v₅ ≠ v₄ ∧
      v₅.val ≠ (v₄.val + 1) % 6 ∧ v₅ ≠ 5)).map fun v₅ ↦
    cycleTuple6 a v₂ v₃ v₄ v₅

private def sixTupleDisj (t₁ t₂ : SixTuple) : Bool :=
  (t₁.1 != t₂.1) && (t₁.2.1 != t₂.2.1) && (t₁.2.2.1 != t₂.2.2.1) &&
  (t₁.2.2.2.1 != t₂.2.2.2.1) && (t₁.2.2.2.2.1 != t₂.2.2.2.2.1) &&
  (t₁.2.2.2.2.2 != t₂.2.2.2.2.2)

private lemma sixTupleDisj_of_ne {τ₁ τ₂ : Equiv.Perm (Fin 6)} (h : ∀ x : Fin 6, τ₁ x ≠ τ₂ x) :
    sixTupleDisj (permToSixTuple τ₁) (permToSixTuple τ₂) = true := by
  simp only [sixTupleDisj, permToSixTuple, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

private def hasDisjointQuad6 : Bool :=
  (validCycleTuples6 2).any fun t₂ ↦
  (validCycleTuples6 3).any fun t₃ ↦
    sixTupleDisj t₂ t₃ &&
    (validCycleTuples6 4).any fun t₄ ↦
      sixTupleDisj t₂ t₄ && sixTupleDisj t₃ t₄ &&
      (validCycleTuples6 5).any fun t₅ ↦
        sixTupleDisj t₂ t₅ && sixTupleDisj t₃ t₅ && sixTupleDisj t₄ t₅

private lemma hasDisjointQuad6_eq_false : hasDisjointQuad6 = false := by decide

private lemma permToSixTuple_mem_validCycleTuples6 {τ : Equiv.Perm (Fin 6)} {a : Fin 6}
    (hper : Function.minimalPeriod τ 0 = 6) (h0 : τ 0 = a)
    (havoid : ∀ x : Fin 6, (τ x).val ≠ (x.val + 1) % 6) :
    permToSixTuple τ ∈ validCycleTuples6 a := by
  let g : Fin 6 → Fin 6 := fun k ↦ (τ^[k.val]) 0
  have hg_inj : Function.Injective g := fun j₁ j₂ hEq ↦ by
    have h1 : j₁.val < Function.minimalPeriod τ 0 := by rw [hper]; exact j₁.isLt
    have h2 : j₂.val < Function.minimalPeriod τ 0 := by rw [hper]; exact j₂.isLt
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod h1 h2 hEq)
  have hg_surj : Function.Surjective g := (Finite.injective_iff_bijective.mp hg_inj).2
  have hg0 : g 0 = 0 := rfl
  have hg1 : g 1 = a := by simp [g, h0]
  have hg_step : ∀ k : Fin 6, τ (g k) = g ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    change τ ((τ^[k.val]) 0) = (τ^[(k.val + 1) % 6]) 0
    rw [← Function.iterate_succ_apply' τ k.val 0]
    by_cases h5 : k.val = 5
    · rw [h5, show (5 + 1) % 6 = 0 by decide,
        show Nat.succ 5 = Function.minimalPeriod τ 0 by omega]
      exact Function.iterate_minimalPeriod
    · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 6)]
  have hne : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → g j₁ ≠ g j₂ := fun _ _ h ↦ hg_inj.ne h
  have hfun_eq : ∀ x : Fin 6, τ x = cycleFun6 a (g 2) (g 3) (g 4) (g 5) x := by
    intro x
    obtain ⟨k, rfl⟩ := hg_surj x
    rw [hg_step k]
    unfold cycleFun6
    fin_cases k <;> dsimp only <;> split_ifs with c0 c1 c2 c3 c4
    all_goals first
      | exact hg1
      | exact hg0
      | rfl
      | exact absurd hg0 c0
      | exact absurd hg1 c1
      | exact absurd rfl c2
      | exact absurd rfl c3
      | exact absurd rfl c4
      | exact absurd c0 (hne _ 0 (by decide))
      | exact absurd (c1.trans hg1.symm) (hne _ 1 (by decide))
      | exact absurd c2 (hne _ 2 (by decide))
      | exact absurd c3 (hne _ 3 (by decide))
      | exact absurd c4 (hne _ 4 (by decide))
  have htup : permToSixTuple τ = cycleTuple6 a (g 2) (g 3) (g 4) (g 5) := by
    simp only [permToSixTuple, cycleTuple6, hfun_eq]
  rw [htup]
  simp only [validCycleTuples6, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  have hstep1 : τ a = g 2 := by rw [← hg1, hg_step 1]; rfl
  have hstep2 : τ (g 2) = g 3 := by rw [hg_step 2]; rfl
  have hstep3 : τ (g 3) = g 4 := by rw [hg_step 3]; rfl
  have hstep4 : τ (g 4) = g 5 := by rw [hg_step 4]; rfl
  have hstep5 : τ (g 5) = 0 := by rw [hg_step 5]; exact hg0
  have hav5 : g 5 ≠ 5 := by
    intro h5
    have h0' := havoid (g 5)
    rw [hstep5, h5] at h0'
    exact h0' (by decide)
  refine ⟨g 2, ⟨mem_nonZeroFin6 (hne 2 0 (by decide)),
      ⟨fun h ↦ hne 2 1 (by decide) (h.trans hg1.symm), by rw [← hstep1]; exact havoid a⟩⟩,
    g 3, ⟨mem_nonZeroFin6 (hne 3 0 (by decide)),
      ⟨fun h ↦ hne 3 1 (by decide) (h.trans hg1.symm), hne 3 2 (by decide),
        by rw [← hstep2]; exact havoid (g 2)⟩⟩,
    g 4, ⟨mem_nonZeroFin6 (hne 4 0 (by decide)),
      ⟨fun h ↦ hne 4 1 (by decide) (h.trans hg1.symm), hne 4 2 (by decide), hne 4 3 (by decide),
        by rw [← hstep3]; exact havoid (g 3)⟩⟩,
    g 5, ⟨mem_nonZeroFin6 (hne 5 0 (by decide)),
      ⟨fun h ↦ hne 5 1 (by decide) (h.trans hg1.symm), hne 5 2 (by decide), hne 5 3 (by decide),
        hne 5 4 (by decide), by rw [← hstep4]; exact havoid (g 4), hav5⟩⟩, rfl⟩

/-- **Tillson's `(m, k) = (6, 1)` sharpness counterexample**: the six-vertex bidirected complete
digraph `((⊤ : SimpleGraph (Fin 6)).toDigraph)` ($K_6^*$) admits no directed `6`-cycle
factorization, witnessing necessity of `(m, k) ≠ (6, 1)` in the even-cycle directed Oberwolfach
theorem. -/
theorem not_hasDirectedCycleFactorization_six_fin6 :
    ¬ ((⊤ : SimpleGraph (Fin 6)).toDigraph).HasDirectedCycleFactorization 6 := by
  intro hcf
  let D : Digraph (Fin 6) := (⊤ : SimpleGraph (Fin 6)).toDigraph
  let : DecidableRel D.Adj := fun a b ↦ inferInstanceAs (Decidable (a ≠ b))
  have hdeg : ∀ v : Fin 6, D.outDegree v = 5 := fun v ↦ by
    rw [outDegree_eq_card_filter]
    fin_cases v <;> decide
  obtain ⟨-, F, hdecomp, hfac⟩ := hcf.exists_fin_of_outDegree hdeg
  have hex : ∀ i : Fin 5, ∃ σ : Equiv.Perm (Fin 6),
      D.IsOneFactor σ ∧ (∀ v, Function.minimalPeriod σ v = 6) ∧
      F i = ⟨fun u v ↦ v = σ u⟩ :=
    fun i ↦ (isDirectedCycleFactor_iff_exists_perm (by decide)).mp (hfac i)
  choose σ _ hσ_per hF_eq using hex
  let g0 : Fin 6 → Fin 6 := fun k ↦ ((σ 0)^[k.val]) 0
  have hg0_inj : Function.Injective g0 := fun j₁ j₂ hEq ↦ by
    have h1 : j₁.val < Function.minimalPeriod (σ 0) 0 := by rw [hσ_per 0 0]; exact j₁.isLt
    have h2 : j₂.val < Function.minimalPeriod (σ 0) 0 := by rw [hσ_per 0 0]; exact j₂.isLt
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod h1 h2 hEq)
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective g0 (Finite.injective_iff_bijective.mp hg0_inj)
  let ρ : Fin 5 → Equiv.Perm (Fin 6) := fun i ↦ e.trans ((σ i).trans e.symm)
  have hρ_per : ∀ i v, Function.minimalPeriod (ρ i) v = 6 := fun i v ↦ by
    rw [minimalPeriod_conj_equiv, hσ_per]
  have hρ0 : ∀ k : Fin 6, (ρ 0 k).val = (k.val + 1) % 6 := by
    intro k
    have hstep : σ 0 (e k) = e ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
      change σ 0 (((σ 0)^[k.val]) 0) = ((σ 0)^[(k.val + 1) % 6]) 0
      rw [← Function.iterate_succ_apply' (σ 0) k.val 0]
      by_cases h5 : k.val = 5
      · rw [h5, show (5 + 1) % 6 = 0 by decide,
          show Nat.succ 5 = Function.minimalPeriod (σ 0) 0 by rw [hσ_per 0 0]]
        exact Function.iterate_minimalPeriod
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 6)]
    change (e.symm (σ 0 (e k))).val = (k.val + 1) % 6
    rw [hstep, Equiv.symm_apply_apply]
  have hρ_disj : ∀ i j, i ≠ j → ∀ x : Fin 6, ρ i x ≠ ρ j x := by
    intro i j hij x heq
    apply hij
    have hσeq : σ i (e x) = σ j (e x) := e.symm.injective heq
    have ha1 : (F i).Adj (e x) (σ i (e x)) := by rw [hF_eq i]
    have ha2 : (F j).Adj (e x) (σ i (e x)) := by rw [hF_eq j]; exact hσeq
    exact hdecomp.adj_unique ha1 ha2
  have hex_start : ∀ a : Fin 6, a ≠ 0 → a ≠ 1 →
      ∃ i : Fin 5, ρ i 0 = a ∧ permToSixTuple (ρ i) ∈ validCycleTuples6 a := by
    intro a ha0 ha1
    have hadj : D.Adj (e 0) (e a) := by
      simp [D, SimpleGraph.toDigraph_adj, e.injective.ne ha0.symm]
    obtain ⟨i, hi⟩ := hdecomp.adj_iff.mp hadj
    rw [hF_eq i] at hi
    have hρi0 : ρ i 0 = a := by
      change e.symm (σ i (e 0)) = a
      rw [← hi, Equiv.symm_apply_apply]
    have hi0 : i ≠ 0 := by
      intro hEq
      subst hEq
      have hv := congrArg Fin.val hρi0
      rw [hρ0 0] at hv
      exact ha1 (Fin.ext hv.symm)
    refine ⟨i, hρi0, permToSixTuple_mem_validCycleTuples6 (hρ_per i 0) hρi0 fun x heq ↦ ?_⟩
    exact hρ_disj i 0 hi0 x (Fin.ext (heq.trans (hρ0 x).symm))
  obtain ⟨i₂, h2, hm2⟩ := hex_start 2 (by decide) (by decide)
  obtain ⟨i₃, h3, hm3⟩ := hex_start 3 (by decide) (by decide)
  obtain ⟨i₄, h4, hm4⟩ := hex_start 4 (by decide) (by decide)
  obtain ⟨i₅, h5, hm5⟩ := hex_start 5 (by decide) (by decide)
  have h23 : i₂ ≠ i₃ := fun h ↦ by subst h; exact absurd (h2.symm.trans h3) (by decide)
  have h24 : i₂ ≠ i₄ := fun h ↦ by subst h; exact absurd (h2.symm.trans h4) (by decide)
  have h25 : i₂ ≠ i₅ := fun h ↦ by subst h; exact absurd (h2.symm.trans h5) (by decide)
  have h34 : i₃ ≠ i₄ := fun h ↦ by subst h; exact absurd (h3.symm.trans h4) (by decide)
  have h35 : i₃ ≠ i₅ := fun h ↦ by subst h; exact absurd (h3.symm.trans h5) (by decide)
  have h45 : i₄ ≠ i₅ := fun h ↦ by subst h; exact absurd (h4.symm.trans h5) (by decide)
  have htrue : hasDisjointQuad6 = true := by
    unfold hasDisjointQuad6
    rw [List.any_eq_true]
    refine ⟨permToSixTuple (ρ i₂), hm2, ?_⟩
    rw [List.any_eq_true]
    refine ⟨permToSixTuple (ρ i₃), hm3, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨sixTupleDisj_of_ne (hρ_disj i₂ i₃ h23), ?_⟩
    rw [List.any_eq_true]
    refine ⟨permToSixTuple (ρ i₄), hm4, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨sixTupleDisj_of_ne (hρ_disj i₂ i₄ h24),
        sixTupleDisj_of_ne (hρ_disj i₃ i₄ h34)⟩, ?_⟩
    rw [List.any_eq_true]
    refine ⟨permToSixTuple (ρ i₅), hm5, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨sixTupleDisj_of_ne (hρ_disj i₂ i₅ h25),
      sixTupleDisj_of_ne (hρ_disj i₃ i₅ h35)⟩,
      sixTupleDisj_of_ne (hρ_disj i₄ i₅ h45)⟩
  rw [hasDisjointQuad6_eq_false] at htrue
  exact Bool.noConfusion htrue

end Digraph

end
