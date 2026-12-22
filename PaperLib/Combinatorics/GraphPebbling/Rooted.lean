/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.PebblingNumber

import PaperLib.Combinatorics.GraphPebbling.WeightBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rooted Graph Pebbling Numbers and Transfer Helpers

This module develops the rooted worst-case graph pebbling theory extending
`PaperLib.Combinatorics.GraphPebbling.Defs` and
`PaperLib.Combinatorics.GraphPebbling.PebblingNumber`:

1. **In-place transfer helpers**: `SimpleGraph.PebblingSteps.transfer_mul`,
   `SimpleGraph.CanReachTarget.of_two_pow_walk`, and
   `SimpleGraph.PebblingReachable.of_two_pow_walk` / `of_two_pow_dist`.
2. **Rooted pebbling universality and rooted pebbling numbers**:
   `SimpleGraph.IsDemandRootPebblingUniversal`, `SimpleGraph.IsRootPebblingUniversal`,
   `SimpleGraph.demandRootPebblingNumber` ($\pi_T(G, r)$), and
   `SimpleGraph.rootPebblingNumber` ($\pi(G, r) = \pi_1(G, r)$) in `ℕ∞`, with `_def` and `@[simp]`
   `_iff` / Galois API.
3. **Supremum relation, finiteness, and rooted lower bounds**:
   `SimpleGraph.demandPebblingNumber_eq_iSup_demandRootPebblingNumber`,
   `SimpleGraph.pebblingNumber_eq_iSup_rootPebblingNumber`,
   `SimpleGraph.rootPebblingNumber_le_pebblingNumber`,
   `SimpleGraph.rootPebblingNumber_lt_top_iff_forall_reachable`,
   `SimpleGraph.rootPebblingNumber_lt_top_iff_preconnected`,
   `SimpleGraph.rootPebblingNumber_eq_sSup_blocking_add_one`,
   `SimpleGraph.add_one_le_rootPebblingNumber_of_blocking`,
   `SimpleGraph.two_pow_dist_le_rootPebblingNumber`, supergraph antitonicity, and graph
   isomorphism invariance.

## Main declarations

- `SimpleGraph.PebblingSteps.transfer_mul`
- `SimpleGraph.CanReachTarget.of_two_pow_walk`, `SimpleGraph.PebblingReachable.of_two_pow_walk`,
  `SimpleGraph.PebblingReachable.of_two_pow_dist`
- `SimpleGraph.IsDemandRootPebblingUniversal`, `SimpleGraph.IsRootPebblingUniversal`
- `SimpleGraph.demandRootPebblingNumber`, `SimpleGraph.rootPebblingNumber`
- `SimpleGraph.demandPebblingNumber_eq_iSup_demandRootPebblingNumber`,
  `SimpleGraph.pebblingNumber_eq_iSup_rootPebblingNumber`,
  `SimpleGraph.rootPebblingNumber_le_pebblingNumber`
- `SimpleGraph.rootPebblingNumber_lt_top_iff_forall_reachable`,
  `SimpleGraph.rootPebblingNumber_lt_top_iff_preconnected`,
  `SimpleGraph.rootPebblingNumber_eq_sSup_blocking_add_one`
- `SimpleGraph.add_one_le_rootPebblingNumber_of_blocking`,
  `SimpleGraph.two_pow_dist_le_rootPebblingNumber`

## References

* Lingwen Li, *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling
  Numbers*, arXiv:2509.11024 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. In-Place Edge Transfer and Walk Push Helpers -/

section WalkTransferHelpers

variable {V : Type*}

/-- Moving `2 * k` pebbles in place from `u` to an adjacent vertex `v` in `G` increases `D v`
by `k`, reduces `D u` by `2 * k`, and leaves all other vertices unchanged. -/
theorem PebblingSteps.transfer_mul {G : SimpleGraph V} {D : V → ℕ} {u v : V}
    (hadj : G.Adj u v) (k : ℕ) (hk : 2 * k ≤ D u) :
    ∃ D' : V → ℕ, G.PebblingSteps D D' ∧ D' u + 2 * k = D u ∧ D' v = D v + k ∧
      ∀ z : V, z ≠ u → z ≠ v → D' z = D z := by
  classical
  let E : V → ℕ := Function.update D u (D u - 2 * k)
  have hDE : D = pebblingSingleStack u (2 * k) + E := funext fun z ↦ by
    obtain rfl | hzu := eq_or_ne z u
    · simp only [E, Pi.add_apply, pebblingSingleStack_self, Function.update_self]; omega
    · simp only [E, Pi.add_apply, pebblingSingleStack_of_ne (2 * k) hzu,
        Function.update_of_ne hzu, zero_add]
  have hsteps := (PebblingSteps.pebblingSingleStack_adj hadj k).add_right E
  rw [← hDE] at hsteps
  refine ⟨pebblingSingleStack v k + E, hsteps, ?_, ?_, ?_⟩
  · simp only [E, Pi.add_apply, pebblingSingleStack_of_ne k hadj.ne, Function.update_self,
      zero_add]
    omega
  · simp only [E, Pi.add_apply, pebblingSingleStack_self, Function.update_of_ne hadj.ne.symm]
    omega
  · intro z hzu hzv
    simp only [E, Pi.add_apply, pebblingSingleStack_of_ne k hzv, Function.update_of_ne hzu,
      zero_add]

/-- Concentrating `T * 2 ^ p.length` pebbles at the start of a walk `p : G.Walk u v` suffices
for `v` to be `T`-reachable from `D` in `G`. -/
theorem CanReachTarget.of_two_pow_walk {G : SimpleGraph V} {D : V → ℕ} {u v : V}
    (p : G.Walk u v) {T : ℕ} (hp : T * 2 ^ p.length ≤ D u) : G.CanReachTarget D v T :=
  (p.canReachTarget_pebblingSingleStack le_rfl).mono_dist (pebblingSingleStack_le_iff.mpr hp)

/-- Concentrating `2 ^ p.length` pebbles at the start of a walk `p : G.Walk u v` suffices for `v`
to be `1`-reachable from `D` in `G`. -/
theorem PebblingReachable.of_two_pow_walk {G : SimpleGraph V} {D : V → ℕ} {u v : V}
    (p : G.Walk u v) (hp : 2 ^ p.length ≤ D u) : G.PebblingReachable D v :=
  CanReachTarget.of_two_pow_walk p (by simpa using hp)

/-- Having at least `2 ^ G.dist u r` pebbles at a vertex `u` walk-connected to `r` makes `r`
pebbling-reachable from `D`. -/
theorem PebblingReachable.of_two_pow_dist {G : SimpleGraph V} {D : V → ℕ} {u r : V}
    (hreach : G.Reachable u r) (hu : 2 ^ G.dist u r ≤ D u) : G.PebblingReachable D r := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  exact PebblingReachable.of_two_pow_walk p (hp ▸ hu)

end WalkTransferHelpers

/-! ### 2. Rooted Pebbling Universality and Rooted Pebbling Numbers -/

section RootedUniversality

/-- Rooted universal `T`-pebbling predicate at size `n` on a finite graph `G`: every distribution
`D` with `pebblingSize D = n` can `T`-reach root `r`. -/
@[expose] def IsDemandRootPebblingUniversal {V : Type*} (G : SimpleGraph V) [Fintype V]
    (T : ℕ) (r : V) (n : ℕ) : Prop :=
  ∀ D : V → ℕ, pebblingSize D = n → G.CanReachTarget D r T

lemma isDemandRootPebblingUniversal_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    (T : ℕ) (r : V) (n : ℕ) :
    G.IsDemandRootPebblingUniversal T r n =
      (∀ D : V → ℕ, pebblingSize D = n → G.CanReachTarget D r T) := rfl

@[simp, grind =]
lemma isDemandRootPebblingUniversal_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {r : V} {n : ℕ} :
    G.IsDemandRootPebblingUniversal T r n ↔
      ∀ D : V → ℕ, pebblingSize D = n → G.CanReachTarget D r T := Iff.rfl

/-- Rooted universal unit-demand (`T = 1`) pebbling predicate at size `n`. -/
@[expose] def IsRootPebblingUniversal {V : Type*} (G : SimpleGraph V) [Fintype V]
    (r : V) (n : ℕ) : Prop :=
  G.IsDemandRootPebblingUniversal 1 r n

lemma isRootPebblingUniversal_def {V : Type*} (G : SimpleGraph V) [Fintype V] (r : V) (n : ℕ) :
    G.IsRootPebblingUniversal r n = G.IsDemandRootPebblingUniversal 1 r n := rfl

@[simp, grind =]
lemma isRootPebblingUniversal_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {n : ℕ} :
    G.IsRootPebblingUniversal r n ↔ G.IsDemandRootPebblingUniversal 1 r n := Iff.rfl

lemma isRootPebblingUniversal_iff_forall {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {n : ℕ} :
    G.IsRootPebblingUniversal r n ↔ ∀ D : V → ℕ, pebblingSize D = n → G.PebblingReachable D r :=
  Iff.rfl

/-- `G.IsDemandRootPebblingUniversal T r n` holds iff every distribution of size at least `n`
`T`-reaches `r`. -/
theorem isDemandRootPebblingUniversal_iff_forall_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {r : V} {n : ℕ} :
    G.IsDemandRootPebblingUniversal T r n ↔
      ∀ D : V → ℕ, n ≤ pebblingSize D → G.CanReachTarget D r T := by
  refine ⟨fun h D hn ↦ ?_, fun h D hEq ↦ h D hEq.symm.le⟩
  obtain ⟨D₀, hle, hsz⟩ := exists_le_pebblingSize_eq hn
  exact (h D₀ hsz).mono_dist hle

/-- `G.IsRootPebblingUniversal r n` holds iff every distribution of size at least `n`
`1`-reaches `r`. -/
theorem isRootPebblingUniversal_iff_forall_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {n : ℕ} :
    G.IsRootPebblingUniversal r n ↔
      ∀ D : V → ℕ, n ≤ pebblingSize D → G.PebblingReachable D r := by
  rw [isRootPebblingUniversal_iff, isDemandRootPebblingUniversal_iff_forall_le]
  rfl

/-- Global universal `T`-pebbling holds iff rooted universal `T`-pebbling holds at every root. -/
theorem isDemandPebblingUniversal_iff_forall_isDemandRootPebblingUniversal {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T n : ℕ} :
    G.IsDemandPebblingUniversal T n ↔ ∀ r : V, G.IsDemandRootPebblingUniversal T r n :=
  ⟨fun h r D hD ↦ h D hD r, fun h D hD r ↦ h r D hD⟩

/-- Global universal pebbling holds iff rooted universal pebbling holds at every root. -/
theorem isPebblingUniversal_iff_forall_isRootPebblingUniversal {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} :
    G.IsPebblingUniversal n ↔ ∀ r : V, G.IsRootPebblingUniversal r n :=
  isDemandPebblingUniversal_iff_forall_isDemandRootPebblingUniversal

/-- Upward monotonicity of `SimpleGraph.IsDemandRootPebblingUniversal` in the pebble count `n`. -/
theorem IsDemandRootPebblingUniversal.mono_size {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {r : V} {m n : ℕ} (h : G.IsDemandRootPebblingUniversal T r m) (hle : m ≤ n) :
    G.IsDemandRootPebblingUniversal T r n :=
  isDemandRootPebblingUniversal_iff_forall_le.mpr fun D hn ↦
    isDemandRootPebblingUniversal_iff_forall_le.mp h D (hle.trans hn)

/-- Upward monotonicity of `SimpleGraph.IsRootPebblingUniversal` in the pebble count `n`. -/
theorem IsRootPebblingUniversal.mono_size {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {m n : ℕ} (h : G.IsRootPebblingUniversal r m) (hle : m ≤ n) :
    G.IsRootPebblingUniversal r n :=
  IsDemandRootPebblingUniversal.mono_size h hle

/-- Downward monotonicity of `SimpleGraph.IsDemandRootPebblingUniversal` in demand `T`. -/
theorem IsDemandRootPebblingUniversal.mono_demand {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T₁ T₂ : ℕ} {r : V} {n : ℕ} (h : G.IsDemandRootPebblingUniversal T₂ r n) (hle : T₁ ≤ T₂) :
    G.IsDemandRootPebblingUniversal T₁ r n :=
  fun D hD ↦ (h D hD).mono_demand hle

/-- Supergraph monotonicity of `SimpleGraph.IsDemandRootPebblingUniversal`. -/
theorem IsDemandRootPebblingUniversal.mono_graph {V : Type*} {G G' : SimpleGraph V} [Fintype V]
    (hle : G ≤ G') {T : ℕ} {r : V} {n : ℕ} (h : G.IsDemandRootPebblingUniversal T r n) :
    G'.IsDemandRootPebblingUniversal T r n :=
  fun D hD ↦ (h D hD).mono_graph hle

/-- Supergraph monotonicity of `SimpleGraph.IsRootPebblingUniversal`. -/
theorem IsRootPebblingUniversal.mono_graph {V : Type*} {G G' : SimpleGraph V} [Fintype V]
    (hle : G ≤ G') {r : V} {n : ℕ} (h : G.IsRootPebblingUniversal r n) :
    G'.IsRootPebblingUniversal r n :=
  IsDemandRootPebblingUniversal.mono_graph hle h

/-- Positive demand forces a positive threshold in `IsDemandRootPebblingUniversal`. -/
theorem IsDemandRootPebblingUniversal.pos {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} (hT : 1 ≤ T) {r : V} {n : ℕ} (hn : G.IsDemandRootPebblingUniversal T r n) :
    0 < n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  obtain ⟨D', hsteps, hDr⟩ := hn 0 pebblingSize_zero
  have hEq := hsteps.eq_of_forall_lt_two fun _ ↦ by simp
  rw [hEq] at hDr
  simp only [Pi.zero_apply] at hDr
  omega

/-- Rooted unit-demand universality requires at least one pebble. -/
theorem IsRootPebblingUniversal.pos {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {n : ℕ} (hn : G.IsRootPebblingUniversal r n) : 0 < n :=
  IsDemandRootPebblingUniversal.pos le_rfl hn

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDemandRootPebblingUniversal`. -/
theorem Iso.isDemandRootPebblingUniversal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {T : ℕ} {r : V} {n : ℕ} :
    G'.IsDemandRootPebblingUniversal T (e r) n ↔ G.IsDemandRootPebblingUniversal T r n := by
  rw [SimpleGraph.isDemandRootPebblingUniversal_iff,
    SimpleGraph.isDemandRootPebblingUniversal_iff]
  constructor
  · intro h D hD
    have hsz : pebblingSize (D ∘ e.symm) = n :=
      (pebblingSize_comp_equiv e.toEquiv.symm D).trans hD
    exact (e.canReachTarget_iff).mp (h (D ∘ e.symm) hsz)
  · intro h E hE
    have hcomp : (E ∘ e) ∘ e.symm = E := by ext w; simp
    have hsz : pebblingSize (E ∘ e) = n := (pebblingSize_comp_equiv e.toEquiv E).trans hE
    have hreach := (e.canReachTarget_iff (D := E ∘ e) (v := r) (T := T)).mpr (h (E ∘ e) hsz)
    simpa [hcomp] using hreach

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsRootPebblingUniversal`. -/
theorem Iso.isRootPebblingUniversal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {r : V} {n : ℕ} :
    G'.IsRootPebblingUniversal (e r) n ↔ G.IsRootPebblingUniversal r n :=
  e.isDemandRootPebblingUniversal_iff (T := 1)

/-- Rooted `T`-demand pebbling number $\pi_T(G, r) \in \mathbb{N} \cup \{\infty\}$ of a finite
simple graph `G` at root `r`. -/
@[expose] noncomputable def demandRootPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    (T : ℕ) (r : V) : ℕ∞ :=
  sInf ((Nat.cast '' {n : ℕ | G.IsDemandRootPebblingUniversal T r n}) : Set ℕ∞)

lemma demandRootPebblingNumber_def {V : Type*} (G : SimpleGraph V) [Fintype V] (T : ℕ) (r : V) :
    G.demandRootPebblingNumber T r =
      sInf ((Nat.cast '' {n : ℕ | G.IsDemandRootPebblingUniversal T r n}) : Set ℕ∞) := rfl

/-- Rooted unit-demand pebbling number $\pi(G, r) = \pi_1(G, r) \in \mathbb{N} \cup \{\infty\}$
of a finite simple graph `G` at root `r`. -/
@[expose] noncomputable def rootPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    (r : V) : ℕ∞ :=
  G.demandRootPebblingNumber 1 r

lemma rootPebblingNumber_def {V : Type*} (G : SimpleGraph V) [Fintype V] (r : V) :
    G.rootPebblingNumber r = G.demandRootPebblingNumber 1 r := rfl

/-- Galois connection: `G.demandRootPebblingNumber T r ≤ (n : ℕ∞)` iff
`G.IsDemandRootPebblingUniversal T r n`. -/
@[simp, grind =]
theorem demandRootPebblingNumber_le_coe_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {r : V} {n : ℕ} :
    G.demandRootPebblingNumber T r ≤ (n : ℕ∞) ↔ G.IsDemandRootPebblingUniversal T r n := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨n, h, rfl⟩⟩
  by_contra hnot
  have hlt : G.demandRootPebblingNumber T r < (n + 1 : ℕ) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  obtain ⟨x, ⟨s, hs, rfl⟩, hxs⟩ := sInf_lt_iff.mp hlt
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hxs)
  exact hnot (hs.mono_size hsn)

/-- Galois connection: `G.rootPebblingNumber r ≤ (n : ℕ∞)` iff `G.IsRootPebblingUniversal r n`. -/
@[simp, grind =]
theorem rootPebblingNumber_le_coe_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {n : ℕ} :
    G.rootPebblingNumber r ≤ (n : ℕ∞) ↔ G.IsRootPebblingUniversal r n := by
  rw [rootPebblingNumber_def, demandRootPebblingNumber_le_coe_iff, isRootPebblingUniversal_iff]

/-- Strict lower-bound characterization: `(n : ℕ∞) < G.demandRootPebblingNumber T r` iff some
distribution of size `n` is `T`-blocking at `r`. -/
theorem lt_demandRootPebblingNumber_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {r : V} {n : ℕ} :
    (n : ℕ∞) < G.demandRootPebblingNumber T r ↔
      ∃ D : V → ℕ, pebblingSize D = n ∧ ¬ G.CanReachTarget D r T := by
  rw [← not_le, demandRootPebblingNumber_le_coe_iff, isDemandRootPebblingUniversal_iff]
  push Not
  rfl

/-- Strict lower-bound characterization: `(n : ℕ∞) < G.rootPebblingNumber r` iff some
distribution of size `n` fails to `1`-reach `r`. -/
theorem lt_rootPebblingNumber_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {r : V} {n : ℕ} :
    (n : ℕ∞) < G.rootPebblingNumber r ↔
      ∃ D : V → ℕ, pebblingSize D = n ∧ ¬ G.PebblingReachable D r := by
  rw [rootPebblingNumber_def, lt_demandRootPebblingNumber_iff]
  rfl

/-- `G.demandRootPebblingNumber T r = ⊤` iff no finite size `n : ℕ` is `T`-universal at `r`. -/
theorem demandRootPebblingNumber_eq_top_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {r : V} :
    G.demandRootPebblingNumber T r = ⊤ ↔ ∀ n : ℕ, ¬ G.IsDemandRootPebblingUniversal T r n := by
  rw [demandRootPebblingNumber_def, sInf_eq_top]
  constructor
  · intro h n hn
    exact ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n, hn, rfl⟩)
  · rintro h _ ⟨n, hn, rfl⟩
    exact absurd hn (h n)

/-- `G.rootPebblingNumber r = ⊤` iff no finite size `n : ℕ` is `1`-universal at `r`. -/
theorem rootPebblingNumber_eq_top_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {r : V} :
    G.rootPebblingNumber r = ⊤ ↔ ∀ n : ℕ, ¬ G.IsRootPebblingUniversal r n := by
  rw [rootPebblingNumber_def, demandRootPebblingNumber_eq_top_iff]
  rfl

end RootedUniversality

/-! ### 3. Supremum Relation, Finiteness, and Rooted Lower Bounds -/

section RootedProperties

/-- The global `T`-demand pebbling number equals the supremum over roots `r : V` of the rooted
`T`-demand pebbling numbers: $\pi_T(G) = \sup_{r \in V} \pi_T(G, r)$. -/
theorem demandPebblingNumber_eq_iSup_demandRootPebblingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : ℕ) :
    G.demandPebblingNumber T = ⨆ r : V, G.demandRootPebblingNumber T r := by
  refine le_antisymm ?_ ?_
  · cases hS : (⨆ r : V, G.demandRootPebblingNumber T r) with
    | top => exact le_top
    | coe n =>
      rw [demandPebblingNumber_le_coe_iff,
        isDemandPebblingUniversal_iff_forall_isDemandRootPebblingUniversal]
      intro r
      rw [← demandRootPebblingNumber_le_coe_iff]
      exact (le_iSup (fun r ↦ G.demandRootPebblingNumber T r) r).trans_eq hS
  · refine iSup_le fun r ↦ ?_
    cases hG : G.demandPebblingNumber T with
    | top => exact le_top
    | coe n =>
      rw [demandRootPebblingNumber_le_coe_iff]
      have huniv := demandPebblingNumber_le_coe_iff.mp hG.le
      exact isDemandPebblingUniversal_iff_forall_isDemandRootPebblingUniversal.mp huniv r

/-- The classical pebbling number equals the supremum of rooted pebbling numbers:
$\pi(G) = \sup_{r \in V} \pi(G, r)$. -/
theorem pebblingNumber_eq_iSup_rootPebblingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.pebblingNumber = ⨆ r : V, G.rootPebblingNumber r :=
  G.demandPebblingNumber_eq_iSup_demandRootPebblingNumber 1

/-- Every rooted `T`-demand pebbling number is bounded above by `G.demandPebblingNumber T`. -/
theorem demandRootPebblingNumber_le_demandPebblingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : ℕ) (r : V) :
    G.demandRootPebblingNumber T r ≤ G.demandPebblingNumber T := by
  rw [demandPebblingNumber_eq_iSup_demandRootPebblingNumber]
  exact le_iSup (fun r ↦ G.demandRootPebblingNumber T r) r

/-- Every rooted pebbling number is bounded above by the global pebbling number:
$\pi(G, r) \le \pi(G)$. -/
theorem rootPebblingNumber_le_pebblingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) :
    G.rootPebblingNumber r ≤ G.pebblingNumber :=
  G.demandRootPebblingNumber_le_demandPebblingNumber 1 r

/-- Monotonicity of `SimpleGraph.demandRootPebblingNumber` in demand `T`. -/
theorem demandRootPebblingNumber_mono_demand {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T₁ T₂ : ℕ} (hle : T₁ ≤ T₂) (r : V) :
    G.demandRootPebblingNumber T₁ r ≤ G.demandRootPebblingNumber T₂ r := by
  cases h₂ : G.demandRootPebblingNumber T₂ r with
  | top => exact le_top
  | coe n =>
    rw [demandRootPebblingNumber_le_coe_iff]
    exact (demandRootPebblingNumber_le_coe_iff.mp h₂.le).mono_demand hle

/-- Supergraph antitonicity of `SimpleGraph.demandRootPebblingNumber`. -/
theorem demandRootPebblingNumber_anti_graph {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (T : ℕ) (r : V) :
    G'.demandRootPebblingNumber T r ≤ G.demandRootPebblingNumber T r := by
  cases h : G.demandRootPebblingNumber T r with
  | top => exact le_top
  | coe n =>
    rw [demandRootPebblingNumber_le_coe_iff]
    exact (demandRootPebblingNumber_le_coe_iff.mp h.le).mono_graph hle

/-- Supergraph antitonicity of `SimpleGraph.rootPebblingNumber`: adding edges never increases
$\pi(G, r)$. -/
theorem rootPebblingNumber_anti_graph {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (r : V) :
    G'.rootPebblingNumber r ≤ G.rootPebblingNumber r :=
  demandRootPebblingNumber_anti_graph hle 1 r

/-- Graph isomorphism invariance of `SimpleGraph.demandRootPebblingNumber`. -/
theorem Iso.demandRootPebblingNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (T : ℕ) (r : V) :
    G'.demandRootPebblingNumber T (e r) = G.demandRootPebblingNumber T r := by
  simp only [demandRootPebblingNumber_def, e.isDemandRootPebblingUniversal_iff]

/-- Graph isomorphism invariance of `SimpleGraph.rootPebblingNumber`. -/
theorem Iso.rootPebblingNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (r : V) :
    G'.rootPebblingNumber (e r) = G.rootPebblingNumber r :=
  e.demandRootPebblingNumber_eq 1 r

/-- Exact finiteness characterization of `G.rootPebblingNumber r`: $\pi(G, r) < \infty$ holds iff
every vertex `u : V` is walk-connected to `r`. -/
theorem rootPebblingNumber_lt_top_iff_forall_reachable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : V} :
    G.rootPebblingNumber r < ⊤ ↔ ∀ u : V, G.Reachable u r := by
  classical
  constructor
  · intro hlt u
    by_contra hnr
    have huniv : ∀ n : ℕ, ¬ G.IsRootPebblingUniversal r n := fun n hn ↦ by
      have hreach : G.PebblingReachable (pebblingSingleStack u n) r :=
        isRootPebblingUniversal_iff_forall.mp hn (pebblingSingleStack u n)
          (pebblingSize_pebblingSingleStack u n)
      exact hnr (pebblingReachable_pebblingSingleStack_iff.mp hreach).1
    exact hlt.ne (rootPebblingNumber_eq_top_iff.mpr huniv)
  · intro hreach
    let N : ℕ := 1 + ∑ u : V, (2 ^ G.dist u r - 1)
    have hN : G.IsRootPebblingUniversal r N := by
      rw [isRootPebblingUniversal_iff_forall]
      intro D hD
      have hex : ∃ u : V, 2 ^ G.dist u r ≤ D u := by
        by_contra hno
        push Not at hno
        have hsum : pebblingSize D ≤ ∑ u : V, (2 ^ G.dist u r - 1) := by
          rw [pebblingSize_def]
          exact Finset.sum_le_sum fun u _ ↦ Nat.le_sub_one_of_lt (hno u)
        omega
      obtain ⟨u, hu⟩ := hex
      exact PebblingReachable.of_two_pow_dist (hreach u) hu
    exact lt_of_le_of_lt (rootPebblingNumber_le_coe_iff.mpr hN) (ENat.natCast_lt_top N)

/-- Exact finiteness characterization of `G.rootPebblingNumber r` via preconnectivity:
$\pi(G, r) < \infty$ iff `G.Preconnected`. -/
theorem rootPebblingNumber_lt_top_iff_preconnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : V} :
    G.rootPebblingNumber r < ⊤ ↔ G.Preconnected := by
  rw [rootPebblingNumber_lt_top_iff_forall_reachable]
  exact ⟨fun h u v ↦ (h u).trans (h v).symm, fun h u ↦ h u r⟩

/-- Rooted blocking-supremum formula in `ℕ∞` for any finite graph `G` and demand `1 ≤ T`:
$\pi_T(G, r) = \sup \{|D| \mid D \text{ is $T$-blocking at } r\} + 1$. -/
theorem demandRootPebblingNumber_eq_sSup_blocking_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) {T : ℕ} (hT : 1 ≤ T) (r : V) :
    G.demandRootPebblingNumber T r =
      sSup ((Nat.cast '' {n : ℕ | ∃ D : V → ℕ, pebblingSize D = n ∧
        G.IsDemandPebblingBlocking T D r}) : Set ℕ∞) + 1 := by
  let S : Set ℕ∞ := Nat.cast '' {n : ℕ | ∃ D : V → ℕ, pebblingSize D = n ∧
    G.IsDemandPebblingBlocking T D r}
  change G.demandRootPebblingNumber T r = sSup S + 1
  have hmem_iff : ∀ n : ℕ, (n : ℕ∞) ∈ S ↔ (n : ℕ∞) < G.demandRootPebblingNumber T r := fun n ↦ by
    simp only [S, Set.mem_image, Set.mem_ofPred, Nat.cast_inj, exists_eq_right,
      isDemandPebblingBlocking_iff, lt_demandRootPebblingNumber_iff]
  have hzero_lt : (0 : ℕ∞) < G.demandRootPebblingNumber T r := by
    rw [← Nat.cast_zero, lt_demandRootPebblingNumber_iff]
    refine ⟨0, pebblingSize_zero, ?_⟩
    rintro ⟨D', hsteps, hDr⟩
    have hEq := hsteps.eq_of_forall_lt_two fun _ ↦ by simp
    rw [hEq] at hDr
    simp only [Pi.zero_apply] at hDr
    omega
  cases hπ : G.demandRootPebblingNumber T r with
  | top =>
    have hSup : sSup S = ⊤ := by
      rw [sSup_eq_top]
      intro b hb
      cases b with
      | top => exact absurd hb (lt_irrefl ⊤)
      | coe n =>
        refine ⟨((n + 1 : ℕ) : ℕ∞), (hmem_iff (n + 1)).mpr (by simp [hπ]), ?_⟩
        exact_mod_cast Nat.lt_succ_self n
    rw [hSup, top_add]
  | coe m =>
    have hm_pos : 1 ≤ m := by
      rw [hπ] at hzero_lt
      exact_mod_cast hzero_lt
    have hm_pred_mem : ((m - 1 : ℕ) : ℕ∞) ∈ S := by
      rw [hmem_iff, hπ]
      exact_mod_cast Nat.sub_lt hm_pos zero_lt_one
    have hSup_le : sSup S ≤ ((m - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨n, hn, rfl⟩
      have hlt : (n : ℕ∞) < (m : ℕ∞) := by
        rw [← hπ, lt_demandRootPebblingNumber_iff]
        simpa [isDemandPebblingBlocking_iff] using hn
      have hnm : n < m := Nat.cast_lt.mp hlt
      exact_mod_cast Nat.le_sub_one_of_lt hnm
    have hSup_eq : sSup S = ((m - 1 : ℕ) : ℕ∞) := le_antisymm hSup_le (le_sSup hm_pred_mem)
    rw [hSup_eq]
    exact_mod_cast (Nat.sub_add_cancel hm_pos).symm

/-- Rooted blocking-supremum formula in `ℕ∞` for unit demand:
$\pi(G, r) = \sup \{|D| \mid D \text{ fails to reach } r\} + 1$. -/
theorem rootPebblingNumber_eq_sSup_blocking_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) :
    G.rootPebblingNumber r =
      sSup ((Nat.cast '' {n : ℕ | ∃ D : V → ℕ, pebblingSize D = n ∧
        G.IsPebblingBlocking D r}) : Set ℕ∞) + 1 := by
  rw [rootPebblingNumber_def, G.demandRootPebblingNumber_eq_sSup_blocking_add_one le_rfl r]
  rfl

/-- Any single `r`-blocking configuration `D` of size `m` forces
`((m + 1 : ℕ) : ℕ∞) ≤ G.rootPebblingNumber r`. -/
theorem add_one_le_rootPebblingNumber_of_blocking {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : V → ℕ} {r : V} {m : ℕ} (hm : pebblingSize D = m) (hblock : ¬ G.PebblingReachable D r) :
    ((m + 1 : ℕ) : ℕ∞) ≤ G.rootPebblingNumber r :=
  Order.add_one_le_of_lt (lt_rootPebblingNumber_iff.mpr ⟨D, hm, hblock⟩)

/-- Rooted exponential distance lower bound: for any walk-connected pair `u, r` in finite `G`,
$2^{\mathrm{dist}_G(u, r)} \le \pi(G, r)$. -/
theorem two_pow_dist_le_rootPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    {u r : V} (hreach : G.Reachable u r) :
    ((2 ^ G.dist u r : ℕ) : ℕ∞) ≤ G.rootPebblingNumber r := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hpow : 1 ≤ 2 ^ p.length := Nat.one_le_two_pow
  let D : V → ℕ := pebblingSingleStack u (2 ^ p.length - 1)
  have hcnt : pebblingSize D = 2 ^ p.length - 1 := pebblingSize_pebblingSingleStack u _
  have hblock : ¬ G.PebblingReachable D r := by
    rw [pebblingReachable_pebblingSingleStack_iff, ← hp]
    intro hr
    have hle := hr.2
    omega
  have hadd := add_one_le_rootPebblingNumber_of_blocking hcnt hblock
  rw [← hp]
  rwa [Nat.sub_add_cancel hpow] at hadd

end RootedProperties

end SimpleGraph
