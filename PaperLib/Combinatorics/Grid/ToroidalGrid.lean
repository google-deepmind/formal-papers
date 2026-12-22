module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Toroidal Grid Graphs: Adjacency, Periodic Distance, Degree Regularity, and Symmetries

This module develops the foundational combinatorial and symmetry theory of finite $N \times M$
toroidal grid graphs `SimpleGraph.toroidalGridGraph N M` on `Fin N × Fin M`:
- unit cyclic step adjacency `SimpleGraph.cycleStep` on `Fin n`, the toroidal grid graph
  `SimpleGraph.toroidalGridGraph N M`, and their equivalence and canonical graph isomorphism with
  `SimpleGraph.cycleGraph` and Cartesian box product `SimpleGraph.boxProd`;
- the periodic integer-shift metric `SimpleGraph.cycleIntDist` and the characterization
  `SimpleGraph.toroidalGridGraph_adj_iff_cycleIntDist` that two vertices are adjacent if and only
  if their coordinate periodic distances sum to $1$ (for $N, M \ge 3$);
- the exact $4$-element neighbor finset `SimpleGraph.toroidalGridGraph_neighborFinset`,
  $4$-regularity `SimpleGraph.toroidalGridGraph_degree`, and concrete degree benchmarks
  (`SimpleGraph.toroidalGridGraph_three_degree`,
  `SimpleGraph.not_toroidalGridGraph_two_degree_four`);
- cyclic translation, coordinate reflection, and coordinate-swap graph isomorphisms, together with
  transitive action on directed edges (`SimpleGraph.exists_toroidalGridIso_adj`) and orthogonal
  coordinate frames (`SimpleGraph.exists_toroidalGridIso_frame`).

## Main declarations

- `SimpleGraph.cycleStep`, `SimpleGraph.cycleStep_def`, `SimpleGraph.cycleStep_iff`,
  `SimpleGraph.cycleStep_comm`, `SimpleGraph.cycleStep_irrefl`,
  `SimpleGraph.instDecidableRelCycleStep`, `SimpleGraph.cycleStep_iff_cycleGraph_adj`.
- `SimpleGraph.toroidalGridGraph`, `SimpleGraph.toroidalGridGraph_def`,
  `SimpleGraph.toroidalGridGraph_adj`, `SimpleGraph.instDecidableRelToroidalGridGraphAdj`,
  `SimpleGraph.toroidalGridGraph_eq_boxProd`, `SimpleGraph.toroidalGridIsoBoxProd`.
- `SimpleGraph.cycleIntDist`, `SimpleGraph.cycleIntDist_def`,
  `SimpleGraph.toroidalGridGraph_adj_iff_cycleIntDist`.
- `SimpleGraph.toroidalGridGraph_neighborFinset`, `SimpleGraph.toroidalGridGraph_degree`,
  `SimpleGraph.isRegularOfDegree_toroidalGridGraph`, `SimpleGraph.toroidalGridGraph_three_degree`,
  `SimpleGraph.not_toroidalGridGraph_two_degree_four`.
- `SimpleGraph.toroidalGridTranslateIso`, `SimpleGraph.toroidalGridNegFstIso`,
  `SimpleGraph.toroidalGridNegSndIso`, `SimpleGraph.toroidalGridSwapIso`,
  `SimpleGraph.exists_toroidalGridIso_adj`, `SimpleGraph.exists_toroidalGridIso_frame`.

## References

* Ge Chen, Yongyuan Yu, *Convergence Analysis and Strategy Control of Evolutionary Games with
  Imitation Rule on Toroidal Grid: A Full Version*, arXiv:2306.16628 (2023) (source licensed
  under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cyclic Step Relation and Toroidal Grid Graph -/

section CycleStepAndGraph

/-- Two elements `a, b : Fin n` are adjacent along the $n$-cycle if they are distinct and differ
by $1$ modulo $n$. -/
@[expose]
def cycleStep' {n : ℕ} (a b : Fin n) : Prop :=
  let : NeZero n := a.neZero
  a ≠ b ∧ (a + 1 = b ∨ b + 1 = a)

/-- Definitional unfolding of `SimpleGraph.cycleStep`. -/
lemma cycleStep_def {n : ℕ} [NeZero n] (a b : Fin n) :
    cycleStep' a b = (a ≠ b ∧ (a + 1 = b ∨ b + 1 = a)) :=
  rfl

/-- Characterization of `SimpleGraph.cycleStep`. -/
@[simp, grind =]
lemma cycleStep_iff {n : ℕ} [NeZero n] (a b : Fin n) :
    cycleStep' a b ↔ a ≠ b ∧ (a + 1 = b ∨ b + 1 = a) :=
  Iff.rfl

/-- Symmetry of `SimpleGraph.cycleStep`. -/
lemma cycleStep_comm {n : ℕ} (a b : Fin n) : cycleStep' a b ↔ cycleStep' b a := by
  let : NeZero n := a.neZero
  simp only [cycleStep_iff, ne_comm, or_comm]

/-- Irreflexivity of `SimpleGraph.cycleStep`. -/
lemma cycleStep_irrefl {n : ℕ} (a : Fin n) : ¬ cycleStep' a a := by
  let : NeZero n := a.neZero
  simp

/-- Decidability of `SimpleGraph.cycleStep`. -/
instance instDecidableRelCycleStep {n : ℕ} : DecidableRel (@cycleStep' n) := fun a b ↦
  let : NeZero n := a.neZero
  inferInstanceAs <| Decidable (a ≠ b ∧ (a + 1 = b ∨ b + 1 = a))

/-- Natural-number value characterization of `SimpleGraph.cycleStep` without `[NeZero n]`. -/
lemma cycleStep_iff_val {n : ℕ} (a b : Fin n) :
    cycleStep' a b ↔ a ≠ b ∧ ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val) := by
  let : NeZero n := a.neZero
  rw [cycleStep_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_add, Fin.val_add, Fin.val_one']
  simp only [Nat.add_mod_mod]

/-- Additive/subtractive characterization of `SimpleGraph.cycleStep`. -/
lemma cycleStep_iff_eq_add_or_sub {n : ℕ} [NeZero n] (a b : Fin n) :
    cycleStep' a b ↔ a ≠ b ∧ (b = a + 1 ∨ b = a - 1) := by
  rw [cycleStep_iff]
  refine and_congr_right fun _ ↦ or_congr eq_comm ?_
  rw [eq_sub_iff_add_eq, eq_comm]

/-- Stepping by $+1$ along `Fin n` satisfies `SimpleGraph.cycleStep` for $n \ge 2$. -/
lemma cycleStep_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    cycleStep' a (a + 1) :=
  (cycleStep_iff a (a + 1)).mpr ⟨(TauCeti.add_one_ne_self hn a).symm, Or.inl rfl⟩

/-- Stepping by $-1$ along `Fin n` satisfies `SimpleGraph.cycleStep` for $n \ge 2$. -/
lemma cycleStep_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    cycleStep' a (a - 1) :=
  (cycleStep_iff a (a - 1)).mpr
    ⟨(TauCeti.sub_one_ne_self hn a).symm, Or.inr (sub_add_cancel a 1)⟩

/-- Consecutive `Fin.mk` indices satisfy `SimpleGraph.cycleStep`. -/
lemma cycleStep_mk_succ {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    cycleStep' (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ := by
  rw [cycleStep_iff_val]
  refine ⟨Fin.ne_of_val_ne (by dsimp only; omega), Or.inl ?_⟩
  exact Nat.mod_eq_of_lt hk

/-- Right translation invariance of `SimpleGraph.cycleStep`. -/
lemma cycleStep_add_right {n : ℕ} (a b c : Fin n) :
    cycleStep' (a + c) (b + c) ↔ cycleStep' a b := by
  let : NeZero n := a.neZero
  simp only [cycleStep_iff, ne_eq, add_left_inj]
  have h1 : a + c + 1 = b + c ↔ a + 1 = b := by
    rw [add_right_comm a c 1]
    exact add_left_inj c
  have h2 : b + c + 1 = a + c ↔ b + 1 = a := by
    rw [add_right_comm b c 1]
    exact add_left_inj c
  rw [h1, h2]

/-- Negation invariance of `SimpleGraph.cycleStep`. -/
lemma cycleStep_neg {n : ℕ} (a b : Fin n) :
    cycleStep' (-a) (-b) ↔ cycleStep' a b := by
  let : NeZero n := a.neZero
  simp only [cycleStep_iff, ne_eq, neg_inj]
  have h1 : -a + 1 = -b ↔ b + 1 = a := by
    rw [neg_add_eq_sub, sub_eq_iff_eq_add, add_comm (-b) a, ← sub_eq_add_neg,
      eq_sub_iff_add_eq, add_comm 1 b]
  have h2 : -b + 1 = -a ↔ a + 1 = b := by
    rw [neg_add_eq_sub, sub_eq_iff_eq_add, add_comm (-a) b, ← sub_eq_add_neg,
      eq_sub_iff_add_eq, add_comm 1 a]
  rw [h1, h2]
  exact and_congr_right fun _ ↦ or_comm

/-- The finite $N \times M$ toroidal grid graph $C_N \mathbin{\square} C_M$ on `Fin N × Fin M`,
joining two vertices when one coordinate agrees and the other differs by $1$ modulo the grid
side length. -/
@[expose]
def toroidalGridGraph (N M : ℕ) : SimpleGraph (Fin N × Fin M) where
  Adj u v := (cycleStep' u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ cycleStep' u.2 v.2)
  symm := ⟨fun _ _ h ↦ h.imp
    (fun ⟨h1, h2⟩ ↦ ⟨(cycleStep_comm _ _).mp h1, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, (cycleStep_comm _ _).mp h2⟩)⟩
  loopless := ⟨fun u h ↦ h.elim
    (fun ⟨h1, _⟩ ↦ cycleStep_irrefl u.1 h1)
    (fun ⟨_, h2⟩ ↦ cycleStep_irrefl u.2 h2)⟩

/-- Definitional unfolding of `SimpleGraph.toroidalGridGraph`. -/
lemma toroidalGridGraph_def (N M : ℕ) :
    toroidalGridGraph N M =
      { Adj := fun u v ↦ (cycleStep' u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ cycleStep' u.2 v.2)
        symm := ⟨fun _ _ h ↦ h.imp
          (fun ⟨h1, h2⟩ ↦ ⟨(cycleStep_comm _ _).mp h1, h2.symm⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, (cycleStep_comm _ _).mp h2⟩)⟩
        loopless := ⟨fun u h ↦ h.elim
          (fun ⟨h1, _⟩ ↦ cycleStep_irrefl u.1 h1)
          (fun ⟨_, h2⟩ ↦ cycleStep_irrefl u.2 h2)⟩ } :=
  rfl

/-- Adjacency characterization for `SimpleGraph.toroidalGridGraph`. -/
@[simp, grind =]
lemma toroidalGridGraph_adj {N M : ℕ} {u v : Fin N × Fin M} :
    (toroidalGridGraph N M).Adj u v ↔
      (cycleStep' u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ cycleStep' u.2 v.2) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.toroidalGridGraph`. -/
instance instDecidableRelToroidalGridGraphAdj (N M : ℕ) :
    DecidableRel (toroidalGridGraph N M).Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((cycleStep' u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ cycleStep' u.2 v.2))

/-- `SimpleGraph.cycleStep` coincides with adjacency in `SimpleGraph.cycleGraph` $n$ for all
$n \in \mathbb{N}$ (edgeless for $n \le 1$). -/
theorem cycleStep_iff_cycleGraph_adj {n : ℕ} {a b : Fin n} :
    cycleStep' a b ↔ (cycleGraph n).Adj a b := by
  match n with
  | 0 => exact a.elim0
  | 1 =>
    rw [Subsingleton.elim a b]
    exact iff_of_false (cycleStep_irrefl b) cycleGraph_one_adj
  | m + 2 =>
    rw [cycleStep_iff, cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
      add_comm 1 b, add_comm 1 a]
    refine ⟨fun ⟨_, h⟩ ↦ h.symm.imp Eq.symm Eq.symm, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨TauCeti.add_one_ne_self (by omega) b, Or.inr rfl⟩
    · exact ⟨(TauCeti.add_one_ne_self (by omega) a).symm, Or.inl rfl⟩

/-- `SimpleGraph.toroidalGridGraph` $N$ $M$ coincides with the Cartesian box product
`SimpleGraph.boxProd` of `SimpleGraph.cycleGraph` $N$ and `SimpleGraph.cycleGraph` $M$ on
$\mathrm{Fin}\,N \times \mathrm{Fin}\,M$. -/
theorem toroidalGridGraph_eq_boxProd (N M : ℕ) :
    toroidalGridGraph N M =
      SimpleGraph.boxProd (SimpleGraph.cycleGraph N) (SimpleGraph.cycleGraph M) := by
  ext u v
  rw [toroidalGridGraph_adj, SimpleGraph.boxProd_adj, cycleStep_iff_cycleGraph_adj,
    cycleStep_iff_cycleGraph_adj]
  exact or_congr_right and_comm

/-- Canonical identity graph isomorphism between `SimpleGraph.toroidalGridGraph` $N$ $M$ and the
Cartesian box product of `SimpleGraph.cycleGraph` $N$ and `SimpleGraph.cycleGraph` $M$. -/
def toroidalGridIsoBoxProd (N M : ℕ) :
    toroidalGridGraph N M ≃g
      SimpleGraph.boxProd (SimpleGraph.cycleGraph N) (SimpleGraph.cycleGraph M) where
  toEquiv := Equiv.refl (Fin N × Fin M)
  map_rel_iff' {u v} := by simp only [Equiv.refl_apply, ← toroidalGridGraph_eq_boxProd]

/-- The underlying equivalence of `SimpleGraph.toroidalGridIsoBoxProd` is `Equiv.refl`. -/
lemma toroidalGridIsoBoxProd_def (N M : ℕ) :
    (toroidalGridIsoBoxProd N M).toEquiv = Equiv.refl (Fin N × Fin M) := by
  rfl

/-- Forward action of `SimpleGraph.toroidalGridIsoBoxProd`. -/
@[simp, grind =]
lemma toroidalGridIsoBoxProd_apply {N M : ℕ} (u : Fin N × Fin M) :
    toroidalGridIsoBoxProd N M u = u := by
  rfl

/-- Inverse action of `SimpleGraph.toroidalGridIsoBoxProd`. -/
@[simp, grind =]
lemma toroidalGridIsoBoxProd_symm_apply {N M : ℕ} (u : Fin N × Fin M) :
    (toroidalGridIsoBoxProd N M).symm u = u := by
  rfl

end CycleStepAndGraph

/-! ### 2. Periodic Integer-Shift Distance -/

section CycleIntDist

/-- Periodic Lee distance on `Fin N`, defined as the minimum of $|a - b + k N|$ over
$k \in \mathbb{Z}$. -/
noncomputable def cycleIntDist (N : ℕ) (a b : Fin N) : ℕ :=
  sInf {d : ℕ | ∃ k : ℤ, ((a : ℤ) - b + k * N).natAbs = d}

/-- Definitional unfolding of `SimpleGraph.cycleIntDist`. -/
lemma cycleIntDist_def (N : ℕ) (a b : Fin N) :
    cycleIntDist N a b = sInf {d : ℕ | ∃ k : ℤ, ((a : ℤ) - b + k * N).natAbs = d} := by
  rfl

private lemma cycleIntDist_set_nonempty (N : ℕ) (a b : Fin N) :
    {d : ℕ | ∃ k : ℤ, ((a : ℤ) - b + k * N).natAbs = d}.Nonempty :=
  ⟨((a : ℤ) - b).natAbs, 0, by simp⟩

/-- Reflexivity of `SimpleGraph.cycleIntDist`. -/
@[simp, grind =]
lemma cycleIntDist_self (N : ℕ) (a : Fin N) : cycleIntDist N a a = 0 := by
  rw [cycleIntDist_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, by simp⟩)

/-- `SimpleGraph.cycleIntDist N a b` vanishes if and only if `a = b`. -/
@[simp, grind =]
lemma cycleIntDist_eq_zero_iff (N : ℕ) (a b : Fin N) :
    cycleIntDist N a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cycleIntDist_self N a⟩
  rw [cycleIntDist_def] at h
  have hmem := Nat.sInf_mem (cycleIntDist_set_nonempty N a b)
  rw [h] at hmem
  rcases hmem with ⟨k, hk⟩
  have hzero : (a : ℤ) - b + k * N = 0 := Int.natAbs_eq_zero.mp hk
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a.val
  have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b.val
  have ha : (a : ℤ) < N := Int.ofNat_lt.mpr a.isLt
  have hb : (b : ℤ) < N := Int.ofNat_lt.mpr b.isLt
  have hN1 : (1 : ℤ) ≤ N := Int.ofNat_le.mpr a.pos
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hk1 : k ≤ -1 := by omega
      have hmul : k * N ≤ -1 * N := Int.mul_le_mul_of_nonneg_right hk1 (by omega)
      omega
    · rfl
    · have hk1 : 1 ≤ k := by omega
      have hmul : 1 * N ≤ k * N := Int.mul_le_mul_of_nonneg_right hk1 (by omega)
      omega
  rw [hk0, zero_mul, add_zero, sub_eq_zero] at hzero
  exact Fin.ext (Int.ofNat.inj hzero)

/-- Symmetry of `SimpleGraph.cycleIntDist`. -/
lemma cycleIntDist_comm (N : ℕ) (a b : Fin N) :
    cycleIntDist N a b = cycleIntDist N b a := by
  rw [cycleIntDist_def, cycleIntDist_def]
  congr 1
  ext d
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
  · rw [← hk, ← Int.natAbs_neg]
    congr 1
    ring
  · rw [← hk, ← Int.natAbs_neg]
    congr 1
    ring

/-- For $N \ge 3$, `SimpleGraph.cycleIntDist N a b = 1` if and only if
`SimpleGraph.cycleStep a b`. -/
lemma cycleIntDist_eq_one_iff {N : ℕ} (hN : 3 ≤ N) (a b : Fin N) :
    cycleIntDist N a b = 1 ↔ cycleStep' a b := by
  constructor
  · intro h
    rw [cycleIntDist_def] at h
    have hmem := Nat.sInf_mem (cycleIntDist_set_nonempty N a b)
    rw [h] at hmem
    rcases hmem with ⟨k, hk⟩
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a.val
    have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b.val
    have haN : (a : ℤ) < N := Int.ofNat_lt.mpr a.isLt
    have hbN : (b : ℤ) < N := Int.ofNat_lt.mpr b.isLt
    have hN3 : (3 : ℤ) ≤ N := Int.ofNat_le.mpr hN
    have hcases : (a : ℤ) - b + k * N = 1 ∨ (a : ℤ) - b + k * N = -1 :=
      Int.natAbs_eq_natAbs_iff.mp hk |>.imp id (fun h' ↦ by omega)
    have hk_bound : k = -1 ∨ k = 0 ∨ k = 1 := by
      rcases (by omega : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k) with
        hk2 | rfl | rfl | rfl | hk2
      · have hmul : k * N ≤ -2 * N := Int.mul_le_mul_of_nonneg_right hk2 (by omega)
        exfalso; rcases hcases with hc | hc <;> omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · have hmul : 2 * N ≤ k * N := Int.mul_le_mul_of_nonneg_right hk2 (by omega)
        exfalso; rcases hcases with hc | hc <;> omega
    rw [cycleStep_iff_val]
    have hab : a ≠ b := by
      intro hab_eq
      subst hab_eq
      rw [sub_self, zero_add] at hcases
      rcases hk_bound with rfl | rfl | rfl <;> rcases hcases with hc | hc <;> omega
    refine ⟨hab, ?_⟩
    rcases hk_bound with rfl | rfl | rfl
    · rcases hcases with hc | hc
      · exfalso; omega
      · have ha_eq : a.val = N - 1 := by omega
        have hb_eq : b.val = 0 := by omega
        left
        rw [ha_eq, hb_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [zero_mul, add_zero] at hcases
      rcases hcases with hc | hc
      · right
        have ha_eq : a.val = b.val + 1 := by omega
        rw [← ha_eq, Nat.mod_eq_of_lt a.isLt]
      · left
        have hb_eq : b.val = a.val + 1 := by omega
        rw [← hb_eq, Nat.mod_eq_of_lt b.isLt]
    · rcases hcases with hc | hc
      · have ha_eq : a.val = 0 := by omega
        have hb_eq : b.val = N - 1 := by omega
        right
        rw [ha_eq, hb_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
      · exfalso; omega
  · intro hstep
    rw [cycleStep_iff_val] at hstep
    rcases hstep with ⟨hab, hmod | hmod⟩
    · have hle : cycleIntDist N a b ≤ 1 := by
        rw [cycleIntDist_def]
        rcases Nat.lt_or_ge (a.val + 1) N with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hmod
          refine Nat.sInf_le ⟨0, ?_⟩
          have : (a : ℤ) - b + 0 * N = -1 := by omega
          rw [this]; rfl
        · have ha_eq : a.val + 1 = N := by have := a.isLt; omega
          rw [ha_eq, Nat.mod_self] at hmod
          refine Nat.sInf_le ⟨-1, ?_⟩
          have : (a : ℤ) - b + (-1 : ℤ) * N = -1 := by omega
          rw [this]; rfl
      have hne0 : cycleIntDist N a b ≠ 0 := (cycleIntDist_eq_zero_iff N a b).not.mpr hab
      omega
    · have hle : cycleIntDist N a b ≤ 1 := by
        rw [cycleIntDist_def]
        rcases Nat.lt_or_ge (b.val + 1) N with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hmod
          refine Nat.sInf_le ⟨0, ?_⟩
          have : (a : ℤ) - b + 0 * N = 1 := by omega
          rw [this]; rfl
        · have hb_eq : b.val + 1 = N := by have := b.isLt; omega
          rw [hb_eq, Nat.mod_self] at hmod
          refine Nat.sInf_le ⟨1, ?_⟩
          have : (a : ℤ) - b + (1 : ℤ) * N = 1 := by omega
          rw [this]; rfl
      have hne0 : cycleIntDist N a b ≠ 0 := (cycleIntDist_eq_zero_iff N a b).not.mpr hab
      omega

/-- For $N, M \ge 3$, two vertices in `SimpleGraph.toroidalGridGraph N M` are adjacent if and
only if their coordinate periodic distances sum to $1$. -/
theorem toroidalGridGraph_adj_iff_cycleIntDist (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (u v : Fin N × Fin M) :
    (toroidalGridGraph N M).Adj u v ↔ cycleIntDist N u.1 v.1 + cycleIntDist M u.2 v.2 = 1 := by
  rw [toroidalGridGraph_adj, ← cycleIntDist_eq_one_iff hN, ← cycleIntDist_eq_one_iff hM,
    ← cycleIntDist_eq_zero_iff N, ← cycleIntDist_eq_zero_iff M]
  omega

end CycleIntDist

/-! ### 3. Exact 4-Regularity and Concrete Degree Benchmarks -/

section DegreeAndBenchmarks

/-- For $N, M \ge 3$, the neighbor finset of `u` in `SimpleGraph.toroidalGridGraph N M` consists
of the four cardinal neighbors `(u.1 ± 1, u.2)` and `(u.1, u.2 ± 1)`. -/
theorem toroidalGridGraph_neighborFinset {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 3 ≤ M) (u : Fin N × Fin M) :
    (toroidalGridGraph N M).neighborFinset u =
      {(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1), (u.1, u.2 - 1)} := by
  ext v
  simp only [mem_neighborFinset, toroidalGridGraph_adj, cycleStep_iff_eq_add_or_sub,
    Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro (⟨⟨_, h1 | h1⟩, h2⟩ | ⟨h1, ⟨_, h2 | h2⟩⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨⟨h1 ▸ (TauCeti.add_one_ne_self (by omega) u.1).symm, Or.inl h1⟩, h2.symm⟩
    · exact Or.inl ⟨⟨h1 ▸ (TauCeti.sub_one_ne_self (by omega) u.1).symm, Or.inr h1⟩, h2.symm⟩
    · exact Or.inr ⟨h1.symm, ⟨h2 ▸ (TauCeti.add_one_ne_self (by omega) u.2).symm, Or.inl h2⟩⟩
    · exact Or.inr ⟨h1.symm, ⟨h2 ▸ (TauCeti.sub_one_ne_self (by omega) u.2).symm, Or.inr h2⟩⟩

/-- For $N, M \ge 3$, every vertex of `SimpleGraph.toroidalGridGraph N M` has degree $4$. -/
theorem toroidalGridGraph_degree {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (u : Fin N × Fin M) :
    (toroidalGridGraph N M).degree u = 4 := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  rw [← card_neighborFinset_eq_degree, toroidalGridGraph_neighborFinset hN hM u]
  have h12 : (u.1 + 1, u.2) ≠ (u.1 - 1, u.2) :=
    fun h ↦ TauCeti.add_one_ne_sub_one hN u.1 (congrArg Prod.fst h)
  have h13 : (u.1 + 1, u.2) ≠ (u.1, u.2 + 1) :=
    fun h ↦ TauCeti.add_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h14 : (u.1 + 1, u.2) ≠ (u.1, u.2 - 1) :=
    fun h ↦ TauCeti.add_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h23 : (u.1 - 1, u.2) ≠ (u.1, u.2 + 1) :=
    fun h ↦ TauCeti.sub_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h24 : (u.1 - 1, u.2) ≠ (u.1, u.2 - 1) :=
    fun h ↦ TauCeti.sub_one_ne_self (by omega) u.1 (congrArg Prod.fst h)
  have h34 : (u.1, u.2 + 1) ≠ (u.1, u.2 - 1) :=
    fun h ↦ TauCeti.add_one_ne_sub_one hM u.2 (congrArg Prod.snd h)
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]),
    Finset.card_singleton]

/-- For $N, M \ge 3$, `SimpleGraph.toroidalGridGraph N M` is $4$-regular. -/
theorem isRegularOfDegree_toroidalGridGraph {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    (toroidalGridGraph N M).IsRegularOfDegree 4 := fun u ↦
  toroidalGridGraph_degree hN hM u

/-- Benchmark: every vertex of the $3 \times 3$ toroidal grid graph has degree $4$. -/
theorem toroidalGridGraph_three_degree (u : Fin 3 × Fin 3) :
    (toroidalGridGraph 3 3).degree u = 4 :=
  toroidalGridGraph_degree (by omega) (by omega) u

/-- Sharpness benchmark: the $2 \times 2$ toroidal grid graph does not have degree $4$ at `(0, 0)`
(its degree is $2$ due to wrap-around identification of $+1$ and $-1$). -/
theorem not_toroidalGridGraph_two_degree_four :
    ¬ ((toroidalGridGraph 2 2).degree (0, 0) = 4) := by
  decide

end DegreeAndBenchmarks

/-! ### 4. Graph Isomorphisms and Transitivity on Edges and Frames -/

section Isomorphisms

/-- Cyclic translation automorphism `(x, y) ↦ (x + dx, y + dy)` of
`SimpleGraph.toroidalGridGraph N M`. -/
def toroidalGridTranslateIso (N M : ℕ) (dx : Fin N) (dy : Fin M) :
    toroidalGridGraph N M ≃g toroidalGridGraph N M where
  toFun u := (u.1 + dx, u.2 + dy)
  invFun u := (u.1 - dx, u.2 - dy)
  left_inv u := by
    let : NeZero N := u.1.neZero
    let : NeZero M := u.2.neZero
    exact Prod.ext (add_sub_cancel_right u.1 dx) (add_sub_cancel_right u.2 dy)
  right_inv u := by
    let : NeZero N := u.1.neZero
    let : NeZero M := u.2.neZero
    exact Prod.ext (sub_add_cancel u.1 dx) (sub_add_cancel u.2 dy)
  map_rel_iff' {u v} := by
    let : NeZero N := u.1.neZero
    let : NeZero M := u.2.neZero
    change (toroidalGridGraph N M).Adj (u.1 + dx, u.2 + dy) (v.1 + dx, v.2 + dy) ↔
      (toroidalGridGraph N M).Adj u v
    rw [toroidalGridGraph_adj, toroidalGridGraph_adj, cycleStep_add_right, cycleStep_add_right,
      add_left_inj, add_left_inj]

/-- Definitional unfolding of `SimpleGraph.toroidalGridTranslateIso`. -/
lemma toroidalGridTranslateIso_def (N M : ℕ) (dx : Fin N) (dy : Fin M) (u : Fin N × Fin M) :
    toroidalGridTranslateIso N M dx dy u = (u.1 + dx, u.2 + dy) := by
  rfl

/-- Forward action of `SimpleGraph.toroidalGridTranslateIso`. -/
@[simp, grind =]
lemma toroidalGridTranslateIso_apply (N M : ℕ) (dx : Fin N) (dy : Fin M) (u : Fin N × Fin M) :
    toroidalGridTranslateIso N M dx dy u = (u.1 + dx, u.2 + dy) := by
  rfl

/-- Inverse action of `SimpleGraph.toroidalGridTranslateIso`. -/
@[simp, grind =]
lemma toroidalGridTranslateIso_symm_apply (N M : ℕ) (dx : Fin N) (dy : Fin M)
    (u : Fin N × Fin M) :
    (toroidalGridTranslateIso N M dx dy).symm u = (u.1 - dx, u.2 - dy) := by
  rfl

/-- First-coordinate reflection automorphism `(x, y) ↦ (-x, y)` of
`SimpleGraph.toroidalGridGraph N M`. -/
def toroidalGridNegFstIso (N M : ℕ) :
    toroidalGridGraph N M ≃g toroidalGridGraph N M where
  toFun u := (-u.1, u.2)
  invFun u := (-u.1, u.2)
  left_inv u := by
    let : NeZero N := u.1.neZero
    exact Prod.ext (neg_neg u.1) rfl
  right_inv u := by
    let : NeZero N := u.1.neZero
    exact Prod.ext (neg_neg u.1) rfl
  map_rel_iff' {u v} := by
    let : NeZero N := u.1.neZero
    change (toroidalGridGraph N M).Adj (-u.1, u.2) (-v.1, v.2) ↔
      (toroidalGridGraph N M).Adj u v
    rw [toroidalGridGraph_adj, toroidalGridGraph_adj, cycleStep_neg, neg_inj]

/-- Definitional unfolding of `SimpleGraph.toroidalGridNegFstIso`. -/
lemma toroidalGridNegFstIso_def (N M : ℕ) (u : Fin N × Fin M) :
    toroidalGridNegFstIso N M u = (-u.1, u.2) := by
  rfl

/-- Forward action of `SimpleGraph.toroidalGridNegFstIso`. -/
@[simp, grind =]
lemma toroidalGridNegFstIso_apply (N M : ℕ) (u : Fin N × Fin M) :
    toroidalGridNegFstIso N M u = (-u.1, u.2) := by
  rfl

/-- Inverse action of `SimpleGraph.toroidalGridNegFstIso`. -/
@[simp, grind =]
lemma toroidalGridNegFstIso_symm_apply (N M : ℕ) (u : Fin N × Fin M) :
    (toroidalGridNegFstIso N M).symm u = (-u.1, u.2) := by
  rfl

/-- Second-coordinate reflection automorphism `(x, y) ↦ (x, -y)` of
`SimpleGraph.toroidalGridGraph N M`. -/
def toroidalGridNegSndIso (N M : ℕ) :
    toroidalGridGraph N M ≃g toroidalGridGraph N M where
  toFun u := (u.1, -u.2)
  invFun u := (u.1, -u.2)
  left_inv u := by
    let : NeZero M := u.2.neZero
    exact Prod.ext rfl (neg_neg u.2)
  right_inv u := by
    let : NeZero M := u.2.neZero
    exact Prod.ext rfl (neg_neg u.2)
  map_rel_iff' {u v} := by
    let : NeZero M := u.2.neZero
    change (toroidalGridGraph N M).Adj (u.1, -u.2) (v.1, -v.2) ↔
      (toroidalGridGraph N M).Adj u v
    rw [toroidalGridGraph_adj, toroidalGridGraph_adj, cycleStep_neg, neg_inj]

/-- Definitional unfolding of `SimpleGraph.toroidalGridNegSndIso`. -/
lemma toroidalGridNegSndIso_def (N M : ℕ) (u : Fin N × Fin M) :
    toroidalGridNegSndIso N M u = (u.1, -u.2) := by
  rfl

/-- Forward action of `SimpleGraph.toroidalGridNegSndIso`. -/
@[simp, grind =]
lemma toroidalGridNegSndIso_apply (N M : ℕ) (u : Fin N × Fin M) :
    toroidalGridNegSndIso N M u = (u.1, -u.2) := by
  rfl

/-- Inverse action of `SimpleGraph.toroidalGridNegSndIso`. -/
@[simp, grind =]
lemma toroidalGridNegSndIso_symm_apply (N M : ℕ) (u : Fin N × Fin M) :
    (toroidalGridNegSndIso N M).symm u = (u.1, -u.2) := by
  rfl

/-- Coordinate-transpose graph isomorphism `(x, y) ↦ (y, x)` between
`SimpleGraph.toroidalGridGraph N M` and `SimpleGraph.toroidalGridGraph M N`. -/
def toroidalGridSwapIso (N M : ℕ) :
    toroidalGridGraph N M ≃g toroidalGridGraph M N where
  toEquiv := Equiv.prodComm (Fin N) (Fin M)
  map_rel_iff' {u v} := by
    change (toroidalGridGraph M N).Adj (u.2, u.1) (v.2, v.1) ↔
      (toroidalGridGraph N M).Adj u v
    rw [toroidalGridGraph_adj, toroidalGridGraph_adj]
    dsimp only
    tauto

/-- Definitional unfolding of `SimpleGraph.toroidalGridSwapIso`. -/
lemma toroidalGridSwapIso_def (N M : ℕ) (u : Fin N × Fin M) :
    toroidalGridSwapIso N M u = (u.2, u.1) := by
  rfl

/-- Forward action of `SimpleGraph.toroidalGridSwapIso`. -/
@[simp, grind =]
lemma toroidalGridSwapIso_apply (N M : ℕ) (u : Fin N × Fin M) :
    toroidalGridSwapIso N M u = (u.2, u.1) := by
  rfl

/-- Inverse action of `SimpleGraph.toroidalGridSwapIso`. -/
@[simp, grind =]
lemma toroidalGridSwapIso_symm_apply (N M : ℕ) (u : Fin M × Fin N) :
    (toroidalGridSwapIso N M).symm u = (u.2, u.1) := by
  rfl

private lemma cycleStep_zero_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    cycleStep' 0 x ↔ x = 1 ∨ x = -1 := by
  rw [cycleStep_iff_eq_add_or_sub, zero_add, zero_sub]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h1 | h1
  · exact TauCeti.add_one_ne_self hn 0 (by simpa using h1.symm)
  · exact TauCeti.sub_one_ne_self hn 0 (by simpa using h1.symm)

private lemma exists_toroidalGridIso_adj_aux {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 3 ≤ M) {u v : Fin N × Fin M} (huv : (toroidalGridGraph N M).Adj u v) :
    (∃ φ : toroidalGridGraph N M ≃g toroidalGridGraph N M,
        φ u = (0, 0) ∧ φ v = (0, 1)) ∨
      (∃ φ : toroidalGridGraph N M ≃g toroidalGridGraph M N,
        φ u = (0, 0) ∧ φ v = (0, 1)) := by
  let τ := toroidalGridTranslateIso N M (-u.1) (-u.2)
  have huv' : (toroidalGridGraph N M).Adj (τ u) (τ v) := τ.map_adj_iff.mpr huv
  have huτ : τ u = (0, 0) := Prod.ext (add_neg_cancel u.1) (add_neg_cancel u.2)
  rw [huτ, toroidalGridGraph_adj] at huv'
  rcases huv' with ⟨hstep, hv2⟩ | ⟨hv1, hstep⟩
  · rw [cycleStep_zero_iff (by omega)] at hstep
    have hv_eq : τ v = ((τ v).1, 0) := Prod.ext rfl hv2.symm
    rcases hstep with hv1 | hv1
    · refine Or.inr ⟨τ.trans (toroidalGridSwapIso N M), ?_, ?_⟩
      · rw [RelIso.trans_apply, huτ, toroidalGridSwapIso_apply]
      · rw [RelIso.trans_apply, hv_eq, hv1, toroidalGridSwapIso_apply]
    · refine Or.inr ⟨τ.trans ((toroidalGridNegFstIso N M).trans (toroidalGridSwapIso N M)),
        ?_, ?_⟩
      · rw [RelIso.trans_apply, huτ, RelIso.trans_apply, toroidalGridNegFstIso_apply, neg_zero,
          toroidalGridSwapIso_apply]
      · rw [RelIso.trans_apply, hv_eq, hv1, RelIso.trans_apply, toroidalGridNegFstIso_apply,
          neg_neg, toroidalGridSwapIso_apply]
  · rw [cycleStep_zero_iff (by omega)] at hstep
    have hv_eq : τ v = (0, (τ v).2) := Prod.ext hv1.symm rfl
    rcases hstep with hv2 | hv2
    · exact Or.inl ⟨τ, huτ, hv_eq.trans (congrArg (Prod.mk 0) hv2)⟩
    · refine Or.inl ⟨τ.trans (toroidalGridNegSndIso N M), ?_, ?_⟩
      · rw [RelIso.trans_apply, huτ, toroidalGridNegSndIso_apply, neg_zero]
      · rw [RelIso.trans_apply, hv_eq, hv2, toroidalGridNegSndIso_apply, neg_neg]

private lemma fin_zero_eq_mk {n : ℕ} [NeZero n] (h : 0 < n) : (0 : Fin n) = ⟨0, h⟩ :=
  Fin.ext (Fin.val_zero n)

private lemma fin_one_eq_mk {n : ℕ} [NeZero n] (h : 1 < n) : (1 : Fin n) = ⟨1, h⟩ :=
  Fin.ext (Fin.val_one_of_two_le h)

/-- For $N, M \ge 3$ and any adjacent pair `u ~ v` in `SimpleGraph.toroidalGridGraph N M`, there
exists a graph isomorphism onto `SimpleGraph.toroidalGridGraph N' M'` (with `(N', M')` equal to
`(N, M)` or `(M, N)`) mapping `u ↦ (0, 0)` and `v ↦ (0, 1)`. -/
theorem exists_toroidalGridIso_adj {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {u v : Fin N × Fin M} (huv : (toroidalGridGraph N M).Adj u v) :
    ∃ N' M' : ℕ, ∃ _ : (N' = N ∧ M' = M) ∨ (N' = M ∧ M' = N),
      ∃ φ : toroidalGridGraph N M ≃g toroidalGridGraph N' M',
        φ u = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
        φ v = (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  rcases exists_toroidalGridIso_adj_aux hN hM huv with ⟨φ, hu, hv⟩ | ⟨φ, hu, hv⟩
  · exact ⟨N, M, Or.inl ⟨rfl, rfl⟩, φ,
      hu.trans (Prod.ext (fin_zero_eq_mk _) (fin_zero_eq_mk _)),
      hv.trans (Prod.ext (fin_zero_eq_mk _) (fin_one_eq_mk _))⟩
  · exact ⟨M, N, Or.inr ⟨rfl, rfl⟩, φ,
      hu.trans (Prod.ext (fin_zero_eq_mk _) (fin_zero_eq_mk _)),
      hv.trans (Prod.ext (fin_zero_eq_mk _) (fin_one_eq_mk _))⟩

private lemma exists_fst_unit_iso (N M : ℕ) [NeZero N] [NeZero M]
    (x : Fin N) (hx : x = 1 ∨ x = -1) :
    ∃ α : toroidalGridGraph N M ≃g toroidalGridGraph N M,
      α (0, 0) = (0, 0) ∧ α (x, 0) = (1, 0) ∧ ∀ y : Fin M, α (0, y) = (0, y) := by
  rcases hx with rfl | rfl
  · exact ⟨SimpleGraph.Iso.refl, rfl, rfl, fun _ ↦ rfl⟩
  · exact ⟨toroidalGridNegFstIso N M,
      Prod.ext neg_zero rfl, Prod.ext (neg_neg 1) rfl, fun _ ↦ Prod.ext neg_zero rfl⟩

private lemma exists_snd_unit_iso (N M : ℕ) [NeZero N] [NeZero M]
    (y : Fin M) (hy : y = 1 ∨ y = -1) :
    ∃ β : toroidalGridGraph N M ≃g toroidalGridGraph N M,
      β (0, 0) = (0, 0) ∧ β (0, y) = (0, 1) ∧ ∀ x : Fin N, β (x, 0) = (x, 0) := by
  rcases hy with rfl | rfl
  · exact ⟨SimpleGraph.Iso.refl, rfl, rfl, fun _ ↦ rfl⟩
  · exact ⟨toroidalGridNegSndIso N M,
      Prod.ext rfl neg_zero, Prod.ext rfl (neg_neg 1), fun _ ↦ Prod.ext rfl neg_zero⟩

private lemma exists_toroidalGridIso_frame_aux {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {u v w : Fin N × Fin M} (huv : (toroidalGridGraph N M).Adj u v)
    (huw : (toroidalGridGraph N M).Adj u w) (hvw : v.1 ≠ w.1 ∧ v.2 ≠ w.2) :
    (∃ φ : toroidalGridGraph N M ≃g toroidalGridGraph N M,
        φ u = (0, 0) ∧ φ v = (0, 1) ∧ φ w = (1, 0)) ∨
      (∃ φ : toroidalGridGraph N M ≃g toroidalGridGraph M N,
        φ u = (0, 0) ∧ φ v = (0, 1) ∧ φ w = (1, 0)) := by
  let τ := toroidalGridTranslateIso N M (-u.1) (-u.2)
  have huv' : (toroidalGridGraph N M).Adj (τ u) (τ v) := τ.map_adj_iff.mpr huv
  have huw' : (toroidalGridGraph N M).Adj (τ u) (τ w) := τ.map_adj_iff.mpr huw
  have huτ : τ u = (0, 0) := Prod.ext (add_neg_cancel u.1) (add_neg_cancel u.2)
  rw [huτ, toroidalGridGraph_adj] at huv' huw'
  rcases huv' with ⟨hv_step, hv2⟩ | ⟨hv1, hv_step⟩
  · rcases huw' with ⟨_, hw2⟩ | ⟨hw1, hw_step⟩
    · exact absurd (add_right_cancel (hv2.symm.trans hw2)) hvw.2
    · rw [cycleStep_zero_iff hN] at hv_step
      rw [cycleStep_zero_iff hM] at hw_step
      obtain ⟨α, hα0, hα1, hαy⟩ := exists_fst_unit_iso M N (τ w).2 hw_step
      obtain ⟨β, hβ0, hβ1, hβx⟩ := exists_snd_unit_iso M N (τ v).1 hv_step
      refine Or.inr ⟨(τ.trans (toroidalGridSwapIso N M)).trans (α.trans β), ?_, ?_, ?_⟩
      · rw [RelIso.trans_apply, RelIso.trans_apply, RelIso.trans_apply, huτ,
          toroidalGridSwapIso_apply, hα0, hβ0]
      · have hv_eq : τ v = ((τ v).1, 0) := Prod.ext rfl hv2.symm
        rw [RelIso.trans_apply, RelIso.trans_apply, RelIso.trans_apply, hv_eq,
          toroidalGridSwapIso_apply, hαy, hβ1]
      · have hw_eq : τ w = (0, (τ w).2) := Prod.ext hw1.symm rfl
        rw [RelIso.trans_apply, RelIso.trans_apply, RelIso.trans_apply, hw_eq,
          toroidalGridSwapIso_apply, hα1, hβx]
  · rcases huw' with ⟨hw_step, hw2⟩ | ⟨hw1, _⟩
    · rw [cycleStep_zero_iff hM] at hv_step
      rw [cycleStep_zero_iff hN] at hw_step
      obtain ⟨α, hα0, hα1, hαy⟩ := exists_fst_unit_iso N M (τ w).1 hw_step
      obtain ⟨β, hβ0, hβ1, hβx⟩ := exists_snd_unit_iso N M (τ v).2 hv_step
      refine Or.inl ⟨τ.trans (α.trans β), ?_, ?_, ?_⟩
      · rw [RelIso.trans_apply, huτ, RelIso.trans_apply, hα0, hβ0]
      · have hv_eq : τ v = (0, (τ v).2) := Prod.ext hv1.symm rfl
        rw [RelIso.trans_apply, hv_eq, RelIso.trans_apply, hαy, hβ1]
      · have hw_eq : τ w = ((τ w).1, 0) := Prod.ext rfl hw2.symm
        rw [RelIso.trans_apply, hw_eq, RelIso.trans_apply, hα1, hβx]
    · exact absurd (add_right_cancel (hv1.symm.trans hw1)) hvw.1

/-- For $N, M \ge 3$ and any two orthogonal neighbors `v, w` of `u` in
`SimpleGraph.toroidalGridGraph N M` (meaning `v.1 ≠ w.1 ∧ v.2 ≠ w.2`), there exists a graph
isomorphism onto `SimpleGraph.toroidalGridGraph N' M'` (with `(N', M')` equal to `(N, M)` or
`(M, N)`) mapping `u ↦ (0, 0)`, `v ↦ (0, 1)`, and `w ↦ (1, 0)`. -/
theorem exists_toroidalGridIso_frame {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {u v w : Fin N × Fin M} (huv : (toroidalGridGraph N M).Adj u v)
    (huw : (toroidalGridGraph N M).Adj u w) (hvw : v.1 ≠ w.1 ∧ v.2 ≠ w.2) :
    ∃ N' M' : ℕ, ∃ _ : (N' = N ∧ M' = M) ∨ (N' = M ∧ M' = N),
      ∃ φ : toroidalGridGraph N M ≃g toroidalGridGraph N' M',
        φ u = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
        φ v = (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
        φ w = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  rcases exists_toroidalGridIso_frame_aux (by omega) (by omega) huv huw hvw with
    ⟨φ, hu, hv, hw⟩ | ⟨φ, hu, hv, hw⟩
  · exact ⟨N, M, Or.inl ⟨rfl, rfl⟩, φ,
      hu.trans (Prod.ext (fin_zero_eq_mk _) (fin_zero_eq_mk _)),
      hv.trans (Prod.ext (fin_zero_eq_mk _) (fin_one_eq_mk _)),
      hw.trans (Prod.ext (fin_one_eq_mk _) (fin_zero_eq_mk _))⟩
  · exact ⟨M, N, Or.inr ⟨rfl, rfl⟩, φ,
      hu.trans (Prod.ext (fin_zero_eq_mk _) (fin_zero_eq_mk _)),
      hv.trans (Prod.ext (fin_zero_eq_mk _) (fin_one_eq_mk _)),
      hw.trans (Prod.ext (fin_one_eq_mk _) (fin_zero_eq_mk _))⟩

end Isomorphisms

end SimpleGraph
