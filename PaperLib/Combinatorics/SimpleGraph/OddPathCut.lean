/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Odd-Length Path Connectivity Across Cuts Under Minimum Degree

This module proves that in every finite connected simple graph `H` whose minimum degree is at least
an odd integer `k`, every nontrivial bipartition `(R, S)` of the vertex set is crossed by a simple
path of exact length `k`. We first establish modular `gcd(k, L)`-periodicity and chord-reflection
monochromaticity for arbitrary vertex labelings on simple cycles avoiding dichromatic simple paths
of odd length `k`, deduce monochromaticity of all cycles of length at least `k + 1` under minimum
degree `k`, prove the odd-path cut theorem and its `Fintype` degree specialization, and provide
nontrivial counterexamples demonstrating sharpness of both `Odd k` and minimum degree `k`.

## Main declarations

* `SimpleGraph.Walk.IsCycle.periodic_natMod_gcd_and_odd`: on a simple cycle `c` of length
  `c.length ≥ k + 1` (`Odd k`), any `φ : W → α` constant across simple paths of length `k` induces
  a `ℤ`-indexed cyclic labeling `i ↦ φ (c.getVert (i.natMod c.length))` of odd period
  `Nat.gcd k c.length`.
* `SimpleGraph.Walk.IsCycle.apply_eq_of_chord_of_isPath_length_odd`: if such a cycle `c` admits a
  chord between `c.getVert 0` and `c.getVert t` (`2 ≤ t ≤ c.length - 2`), `φ` is constant on `c`.
* `SimpleGraph.Walk.IsCycle.apply_eq_of_isPath_length_odd`: in a finite simple graph with
  `∀ w, k ≤ (H.neighborSet w).ncard` (`Odd k`), any `φ : W → α` constant across simple paths of
  length `k` is constant on `c.support` for every simple cycle `c` with `k + 1 ≤ c.length`.
* `SimpleGraph.Connected.exists_isPath_length_odd_between`: in any finite connected simple graph
  with `∀ w, k ≤ (H.neighborSet w).ncard` and `Odd k`, every nontrivial partition `(R, S)` of the
  vertex set admits a simple path of length `k` from `R` to `S`.
* `SimpleGraph.Connected.exists_isPath_length_odd_between_of_le_degree`: `Fintype` degree
  specialization under `∀ w, k ≤ H.degree w`.
* `SimpleGraph.exists_counterexample_even_path_between_bipartite`: sharpness of `Odd k` on the
  connected `2`-regular graph `completeBipartiteGraph (Fin 2) (Fin 2)` at even length `2`.
* `SimpleGraph.not_exists_isPath_length_three_between_top_fin_three`: sharpness of minimum degree
  `k` on `⊤ : SimpleGraph (Fin 3)` (`2`-regular, i.e., `k - 1` for `k = 3`), avoiding `3`-paths.

## References

* Maria Axenovich, Wouter Cames van Batenburg, Oliver Janzer, Lukas Michel, Mathieu Rundström,
  *An improved upper bound for the multicolour Ramsey number of odd cycles*, arXiv:2510.17981
  (2025) (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

/-! ### 1. Cyclic Arcs and Modular Periodicity Helpers -/

section CycleHelpers

variable {W : Type*} {H : SimpleGraph W}

private lemma cycle_vert_adj {u : W} {c : H.Walk u u} (hc : c.IsCycle) (i : ℕ) :
    H.Adj (c.getVert (i % c.length)) (c.getVert ((i + 1) % c.length)) := by
  have hlen := hc.three_le_length; have hlt : i % c.length < c.length := Nat.mod_lt i (by omega)
  have hadj := c.adj_getVert_succ hlt
  by_cases hlast : i % c.length = c.length - 1
  · have hnext : (i + 1) % c.length = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length),
        show i % c.length + 1 = c.length by omega, Nat.mod_self]
    rw [hnext, Walk.getVert_zero]
    rwa [show i % c.length + 1 = c.length by omega, Walk.getVert_length] at hadj
  · rw [show (i + 1) % c.length = i % c.length + 1 by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length),
        Nat.mod_eq_of_lt (by omega : i % c.length + 1 < c.length)]]
    exact hadj

private def cycleArc {u : W} (c : H.Walk u u) (hc : c.IsCycle) (a : ℕ) :
    (m : ℕ) → H.Walk (c.getVert (a % c.length)) (c.getVert ((a + m) % c.length))
  | 0 => Walk.nil
  | m + 1 =>
    (Walk.cons (cycle_vert_adj hc a) (cycleArc c hc (a + 1) m)).copy rfl
      (by rw [Nat.add_assoc, Nat.add_comm 1 m])

private lemma cycleArc_length {u : W} {c : H.Walk u u} (hc : c.IsCycle) (a m : ℕ) :
    (cycleArc c hc a m).length = m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [cycleArc, Walk.length_copy, Walk.length_cons, ih (a + 1)]

private lemma cycleArc_support {u : W} {c : H.Walk u u} (hc : c.IsCycle) (a m : ℕ) :
    (cycleArc c hc a m).support =
      (List.range (m + 1)).map (fun j ↦ c.getVert ((a + j) % c.length)) := by
  induction m generalizing a with
  | zero => simp [cycleArc]
  | succ m ih =>
    simp only [cycleArc, Walk.support_copy, Walk.support_cons, ih (a + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2
    exact List.map_congr_left fun j _ ↦ by rw [show a + 1 + (j + 1) = a + (j + 1 + 1) by omega]

private lemma mem_edges_cycleArc {u : W} {c : H.Walk u u} (hc : c.IsCycle) {a m : ℕ}
    {e : Sym2 W} (he : e ∈ (cycleArc c hc a m).edges) :
    ∃ j < m, e = s(c.getVert ((a + j) % c.length), c.getVert ((a + j + 1) % c.length)) := by
  induction m generalizing a with
  | zero => simp [cycleArc] at he
  | succ m ih =>
    simp only [cycleArc, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨0, Nat.zero_lt_succ m, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := ih he'
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      congr 1 <;> [rw [show a + 1 + j = a + (j + 1) by omega];
        rw [show a + 1 + j + 1 = a + (j + 1) + 1 by omega]]

private lemma cycleArc_isPath {u : W} {c : H.Walk u u} (hc : c.IsCycle) (a m : ℕ)
    (hm : m < c.length) : (cycleArc c hc a m).IsPath := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hmod_lt : ∀ x, x % c.length < c.length := fun x ↦ Nat.mod_lt x (by omega)
  have h_ord : ∀ i j, i ≤ j → j < m + 1 → (a + i) % c.length = (a + j) % c.length → i = j := by
    intro i j hij hj hmod
    have hdvd : c.length ∣ (j - i) := by
      simpa [show a + j - (a + i) = j - i by omega] using
        (Nat.modEq_iff_dvd' (by omega : a + i ≤ a + j)).mp hmod
    by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  refine Walk.IsPath.mk' (by
    rw [cycleArc_support]; refine List.nodup_range.map_on fun i hi j hj heq ↦ ?_
    rw [List.mem_range] at hi hj; have hmod := hc.getVert_injOn' (hmod_lt _) (hmod_lt _) heq
    rcases le_total i j with hle | hle
    · exact h_ord i j hle hj hmod
    · exact (h_ord j i hle hi hmod.symm).symm)

private lemma cycleArc_cons_isCycle {u : W} {c : H.Walk u u} (hc : c.IsCycle) (a : ℕ) :
    (Walk.cons (cycle_vert_adj hc a)
      ((cycleArc c hc (a + 1) (c.length - 1)).copy rfl (by
        rw [show a + 1 + (c.length - 1) = a + c.length by have := hc.three_le_length; omega,
          Nat.add_mod_right]))).IsCycle := by
  have hL : 3 ≤ c.length := hc.three_le_length
  rw [Walk.cons_isCycle_iff]
  refine ⟨(Walk.isPath_copy _ _ _).mpr (cycleArc_isPath hc (a + 1) (c.length - 1) (by omega)),
    fun hmem ↦ ?_⟩
  rw [Walk.edges_copy] at hmem
  obtain ⟨j, hj, heq⟩ := mem_edges_cycleArc hc hmem
  have hdvd_sub : ∀ x y, x ≤ y →
      c.getVert (x % c.length) = c.getVert (y % c.length) → c.length ∣ (y - x) := fun x y hxy h ↦ by
    have hmod_lt : ∀ z, z % c.length < c.length := fun z ↦ Nat.mod_lt z (by omega)
    exact (Nat.modEq_iff_dvd' hxy).mp (hc.getVert_injOn' (hmod_lt x) (hmod_lt y) h)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact absurd (Nat.le_of_dvd (by omega) (hdvd_sub a (a + 1 + j) (by omega) h1)) (by omega)
  · have hlen_le := Nat.le_of_dvd (by omega) (hdvd_sub a (a + 1 + j + 1) (by omega) h1)
    exact absurd (Nat.le_of_dvd (by omega) (hdvd_sub (a + 1) (a + 1 + j) (by omega) h2)) (by omega)

private lemma mem_cycleArc_support {u : W} {c : H.Walk u u} (hc : c.IsCycle) {a m : ℕ} {x : W} :
    x ∈ (cycleArc c hc a m).support ↔ ∃ j ≤ m, x = c.getVert ((a + j) % c.length) := by
  rw [cycleArc_support, List.mem_map]; simp [List.mem_range, eq_comm]

private lemma periodic_add_mul {α : Type*} {p : ℕ} (f : ℕ → α) (hf : ∀ x, f x = f (x + p)) :
    ∀ m x, f x = f (x + m * p)
  | 0, x => by simp
  | m + 1, x => by rw [Nat.succ_mul, ← Nat.add_assoc, periodic_add_mul f hf m x, hf]

private lemma periodic_mod_eq {α : Type*} {p : ℕ} (f : ℕ → α) (hf : ∀ x, f x = f (x + p)) :
    ∀ x, f (x % p) = f x := fun x ↦ by
  have hdiv := Nat.div_add_mod x p; have hmul := periodic_add_mul f hf (x / p) (x % p)
  rwa [Nat.mul_comm, Nat.add_comm, hdiv] at hmul

private lemma periodic_gcd {α : Type*} {L k : ℕ} (f : ℕ → α) (hL : 0 < L) (hk : 0 < k)
    (hperL : ∀ x, f (x % L) = f x) (hperk : ∀ x, f x = f (x + k)) :
    ∀ x, f x = f (x + Nat.gcd k L) := fun x ↦ by
  set g := Nat.gcd k L; have hbez := Nat.gcd_eq_gcd_ab k L
  set a := Nat.gcdA k L; set b := Nat.gcdB k L; set m : ℕ := a.natAbs + b.natAbs + 1
  have hma : 0 ≤ a + (m : ℤ) * (L : ℤ) := by
    have hmul : (a.natAbs : ℤ) ≤ (m : ℤ) * (L : ℤ) := by
      exact_mod_cast le_trans (by omega) (Nat.le_mul_of_pos_right m hL)
    omega
  have hmb : 0 ≤ -b + (m : ℤ) * (k : ℤ) := by
    have hmul : (b.natAbs : ℤ) ≤ (m : ℤ) * (k : ℤ) := by
      exact_mod_cast le_trans (by omega) (Nat.le_mul_of_pos_right m hk)
    omega
  let q : ℕ := (a + (m : ℤ) * (L : ℤ)).toNat; let r : ℕ := (-b + (m : ℤ) * (k : ℤ)).toNat
  have hqr : g + r * L = q * k := by
    have hq : (q : ℤ) = a + (m : ℤ) * (L : ℤ) := Int.toNat_of_nonneg hma
    have hr : (r : ℤ) = -b + (m : ℤ) * (k : ℤ) := Int.toNat_of_nonneg hmb
    exact_mod_cast (by rw [hq, hr, hbez]; ring : (g : ℤ) + r * L = q * k)
  calc f x = f (x + q * k) := periodic_add_mul f hperk q x
    _ = f ((x + g) + r * L) := by rw [← hqr, Nat.add_assoc, Nat.add_comm g (r * L)]
    _ = f (((x + g) + r * L) % L) := (hperL _).symm
    _ = f ((x + g) % L) := by simp [Nat.add_mul_mod_self_right]
    _ = f (x + g) := hperL (x + g)

private lemma const_of_period_two_and_odd {α : Type*} {d : ℕ} (hd : Odd d) (f : ℕ → α)
    (h2 : ∀ x, f x = f (x + 2)) (hdper : ∀ x, f x = f (x + d)) : ∀ x, f x = f 0 := by
  obtain ⟨m, hm⟩ := hd
  have h1 : ∀ x, f x = f (x + 1) := fun x ↦ by
    rw [hdper x, show x + d = (x + 1) + m * 2 by omega, ← periodic_add_mul f h2 m (x + 1)]
  intro x; induction x with | zero => rfl | succ x ih => rw [← h1 x, ih]

private def liftZ {α : Type*} (f : ℕ → α) (d : ℕ) (z : ℤ) : α := f (z.emod d).toNat

private lemma liftZ_nat {α : Type*} {d : ℕ} (f : ℕ → α) (hf : ∀ x, f x = f (x + d)) (n : ℕ) :
    liftZ f d n = f n := by
  have hn : ((n : ℤ).emod d).toNat = n % d := by
    change ((n : ℤ) % (d : ℤ)).toNat = n % d; rw [Int.ofNat_mod_ofNat, Int.toNat_natCast]
  simp [liftZ, hn, periodic_mod_eq f hf]

private lemma liftZ_congr {α : Type*} {d : ℕ} (f : ℕ → α) {z₁ z₂ : ℤ} (h : (d : ℤ) ∣ z₁ - z₂) :
    liftZ f d z₁ = liftZ f d z₂ := by
  obtain ⟨q, hq⟩ := h; have hz : z₁ = z₂ + q * (d : ℤ) := by rw [mul_comm]; omega
  change f (z₁ % (d : ℤ)).toNat = f (z₂ % (d : ℤ)).toNat
  rw [hz, Int.add_mul_emod_self_right]

private lemma pick_mod_in_interval {d : ℕ} (hd0 : 0 < d) (a b : ℕ) (z : ℤ) (hab : a ≤ b)
    (hwid : d ≤ b + 1 - a) : ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ (d : ℤ) ∣ (z - (s : ℤ)) := by
  let r : ℕ := ((z - a) % (d : ℤ)).toNat
  have hr_lt : r < d := by
    have hlt := Int.emod_lt_of_pos (z - a) (by omega : (0 : ℤ) < d)
    have hnn := Int.emod_nonneg (z - a) (by omega : (d : ℤ) ≠ 0); omega
  refine ⟨a + r, Nat.le_add_right a r, by omega, ⟨(z - a) / d, ?_⟩⟩
  have hr_eq : (r : ℤ) = (z - a) % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hdiv : (d : ℤ) * ((z - a) / d) + (z - a) % (d : ℤ) = z - a := Int.mul_ediv_add_emod (z - a) d
  rw [Nat.cast_add, hr_eq]; omega

private lemma const_of_period_and_reflections {α : Type*} {d t k L : ℕ} (hd : Odd d) (hd0 : 0 < d)
    (hk1 : 1 ≤ k) (hdk : d ∣ k) (hdL : d ∣ L) (f : ℕ → α) (hperd : ∀ x, f x = f (x + d))
    {a₁ b₁ a₂ b₂ : ℕ} (hw₁ : d ≤ b₁ + 1 - a₁) (hab₁ : a₁ ≤ b₁) (htk₁ : b₁ ≤ t + k - 1)
    (href₁ : ∀ s, a₁ ≤ s → s ≤ b₁ → f s = f (t + k - 1 - s))
    (hw₂ : d ≤ b₂ + 1 - a₂) (hab₂ : a₂ ≤ b₂) (hbL₂ : b₂ ≤ L) (hb₂k : b₂ ≤ k - 1)
    (htk₂ : k - 1 ≤ t + a₂) (href₂ : ∀ s, a₂ ≤ s → s ≤ b₂ → f (L - s) = f (t - (k - 1 - s))) :
    ∀ x, f x = f 0 := by
  obtain ⟨mk, hmk⟩ := hdk; obtain ⟨mL, hmL⟩ := hdL
  have hkd : (k : ℤ) = d * mk := by exact_mod_cast hmk
  have hLd : (L : ℤ) = d * mL := by exact_mod_cast hmL
  have hg_ref1 : ∀ z : ℤ, liftZ f d z = liftZ f d ((t : ℤ) - 1 - z) := fun z ↦ by
    obtain ⟨s, hsa, hsb, q, hq⟩ := pick_mod_in_interval hd0 a₁ b₁ z hab₁ hw₁
    have hfs := href₁ s hsa hsb
    rw [← liftZ_nat f hperd s, ← liftZ_nat f hperd (t + k - 1 - s)] at hfs
    have hs_le : s ≤ t + k - 1 := hsb.trans htk₁
    have hdvd : (d : ℤ) ∣ ((t : ℤ) - 1 - z) - ((t + k - 1 - s : ℕ) : ℤ) := ⟨-(mk : ℤ) - q, by
      rw [show ((t + k - 1 - s : ℕ) : ℤ) = t + k - 1 - s by omega, hkd,
        show z = s + d * q by omega]; ring⟩
    rwa [liftZ_congr f ⟨q, hq⟩, liftZ_congr f hdvd]
  have hg_ref2 : ∀ z : ℤ, liftZ f d z = liftZ f d ((t : ℤ) + 1 - z) := fun z ↦ by
    obtain ⟨s, hsa, hsb, q, hq⟩ := pick_mod_in_interval hd0 a₂ b₂ (-z) hab₂ hw₂
    have hfs := href₂ s hsa hsb
    rw [← liftZ_nat f hperd (L - s), ← liftZ_nat f hperd (t - (k - 1 - s))] at hfs
    have hs_leL := hsb.trans hbL₂; have hs_lek := hsb.trans hb₂k
    have hzs : z = -(s : ℤ) - (d : ℤ) * q := by omega
    have hdvd_l : (d : ℤ) ∣ z - ((L - s : ℕ) : ℤ) := ⟨-(mL : ℤ) - q, by
      rw [show ((L - s : ℕ) : ℤ) = L - s by omega, hLd, hzs]; ring⟩
    have hdvd_r : (d : ℤ) ∣ ((t : ℤ) + 1 - z) - ((t - (k - 1 - s) : ℕ) : ℤ) := ⟨(mk : ℤ) + q, by
      rw [show ((t - (k - 1 - s) : ℕ) : ℤ) = t - (k - 1 - s) by omega, hkd, hzs]; ring⟩
    rwa [liftZ_congr f hdvd_l, liftZ_congr f hdvd_r]
  have hg2 : ∀ x : ℕ, liftZ f d x = liftZ f d ((x + 2 : ℕ) : ℤ) := fun x ↦ by
    have h2 := hg_ref2 ((t : ℤ) - 1 - (x : ℤ))
    rw [show (t : ℤ) + 1 - ((t : ℤ) - 1 - (x : ℤ)) = ((x + 2 : ℕ) : ℤ) by omega] at h2
    exact (hg_ref1 x).trans h2
  have hconst := const_of_period_two_and_odd hd (fun x : ℕ ↦ liftZ f d (x : ℤ)) hg2
    (fun x ↦ by rw [liftZ_nat f hperd x, liftZ_nat f hperd (x + d)]; exact hperd x)
  intro x; rw [← liftZ_nat f hperd x, ← liftZ_nat f hperd 0]; exact hconst x

end CycleHelpers

/-! ### 2. Modular Periodicity, Chord Reflection, and Cycle Monochromaticity -/

section CycleMonochromatic

variable {W : Type*} {H : SimpleGraph W}

/-- Modular periodicity on a simple cycle avoiding dichromatic simple paths of odd length `k`:
if `c` is a simple cycle in `H` of length `c.length ≥ k + 1` with `Odd k`, and `φ : W → α` takes
equal values at the endpoints of every simple path of length `k` in `H`, then the `ℤ`-indexed
cyclic vertex-labeling `i ↦ φ (c.getVert (i.natMod c.length))` is periodic of period
`Nat.gcd k c.length`, and `Nat.gcd k c.length` is odd. -/
public theorem Walk.IsCycle.periodic_natMod_gcd_and_odd {α : Type*} {u : W} {c : H.Walk u u}
    (hc : c.IsCycle) {k : ℕ} (hk : Odd k) (hL : k + 1 ≤ c.length) (φ : W → α)
    (hφ : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y) :
    Function.Periodic (fun i : ℤ ↦ φ (c.getVert (i.natMod c.length))) (Nat.gcd k c.length) ∧
      Odd (Nat.gcd k c.length) := by
  let f : ℕ → α := fun n ↦ φ (c.getVert (n % c.length))
  let g := Nat.gcd k c.length
  have hk0 : 0 < k := by rcases hk with ⟨m, hm⟩; omega
  have hperg : ∀ n, f n = f (n + g) := periodic_gcd f (by omega) hk0 (fun n ↦ by simp [f])
    fun a ↦ hφ (cycleArc c hc a k) (cycleArc_isPath hc a k (by omega)) (cycleArc_length hc a k)
  obtain ⟨qL, hqL⟩ := Nat.gcd_dvd_right k c.length
  have hfz : ∀ z : ℤ, φ (c.getVert (z.natMod c.length)) = liftZ f g z := fun z ↦ by
    have hlt : z.natMod c.length < c.length := Int.natMod_lt (by omega)
    have hmod : (z.natMod c.length : ℤ) = z % (c.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    have hdiv := Int.mul_ediv_add_emod z c.length
    have hdvd : (g : ℤ) ∣ (z.natMod c.length : ℤ) - z := ⟨-(qL : ℤ) * (z / c.length), by
      have hLc : (c.length : ℤ) = g * qL := by exact_mod_cast hqL
      rw [hmod, show z % (c.length : ℤ) - z = -((c.length : ℤ) * (z / c.length)) by omega, hLc]
      ring⟩
    calc φ (c.getVert (z.natMod c.length))
        = f (z.natMod c.length) := by simp [f, Nat.mod_eq_of_lt hlt]
      _ = liftZ f g (z.natMod c.length) := (liftZ_nat f hperg _).symm
      _ = liftZ f g z := liftZ_congr f hdvd
  refine ⟨fun i ↦ ?_, hk.of_dvd_nat (Nat.gcd_dvd_left k c.length)⟩
  dsimp only; rw [hfz (i + g), hfz i]; exact liftZ_congr f ⟨1, by ring⟩

private lemma cycle_chord_concat {α : Type*} {u : W} {c : H.Walk u u} (hc : c.IsCycle)
    {k a₁ m₁ t m₂ : ℕ} (hm₂ : m₂ < c.length) (hlen : m₁ + 1 + m₂ = k)
    (hdisj₁ : ∀ j₁ ≤ m₁, (a₁ + j₁) % c.length ≠ 0 →
      ∀ j₂ ≤ m₂, (a₁ + j₁) % c.length ≠ (t + j₂) % c.length)
    (hdisj₀ : ∀ j₂ ≤ m₂, (t + j₂) % c.length ≠ 0)
    (hchord : H.Adj (c.getVert 0) (c.getVert (t % c.length)))
    (φ : W → α) (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    {start₁ : W} (p₁ : H.Walk start₁ (c.getVert 0)) (hp₁ : p₁.IsPath) (hp₁_len : p₁.length = m₁)
    (hp₁_supp : ∀ x ∈ p₁.support, ∃ j₁ ≤ m₁, x = c.getVert ((a₁ + j₁) % c.length)) :
    φ start₁ = φ (c.getVert ((t + m₂) % c.length)) := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hmod_lt : ∀ x, x % c.length < c.length := fun x ↦ Nat.mod_lt x (by omega)
  let p₂ := cycleArc c hc t m₂
  let p := p₁.append (Walk.cons hchord p₂)
  refine hno p ?_ (by simp only [p, Walk.length_append, Walk.length_cons, hp₁_len, p₂,
    cycleArc_length]; omega)
  rw [Walk.isPath_append]
  refine ⟨hp₁, ?_, fun x hx₁ hx₂ ↦ ?_⟩
  · refine ((cycleArc_isPath hc t m₂ hm₂).cons fun hmem ↦ ?_).tail
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := (mem_cycleArc_support hc).mp hmem
    exact hdisj₀ j₂ hj₂ (hc.getVert_injOn' (by omega : 0 < c.length) (hmod_lt _) hj₂_eq).symm
  · obtain ⟨j₁, hj₁, rfl⟩ := hp₁_supp x hx₁
    rw [Walk.support_cons, List.tail_cons, mem_cycleArc_support hc] at hx₂
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := hx₂
    have heq := hc.getVert_injOn' (hmod_lt _) (hmod_lt _) hj₂_eq
    by_cases h0 : (a₁ + j₁) % c.length = 0
    · exact hdisj₀ j₂ hj₂ (heq.symm.trans h0)
    · exact hdisj₁ j₁ hj₁ h0 j₂ hj₂ heq

private lemma adj_reverse_chord {u : W} {c : H.Walk u u} {t : ℕ} (ht0 : 0 < t) (htL : t < c.length)
    (hchord : H.Adj (c.getVert 0) (c.getVert (t % c.length))) :
    H.Adj (c.reverse.getVert 0) (c.reverse.getVert ((c.length - t) % c.reverse.length)) := by
  rw [c.length_reverse, Nat.mod_eq_of_lt (by omega : c.length - t < c.length),
    c.getVert_reverse (c.length - t), Nat.sub_sub_self (le_of_lt htL)]
  simpa [Walk.getVert_zero, Nat.mod_eq_of_lt htL] using hchord

private lemma cycle_chord_reflect_fwd {α : Type*} {u : W} {c : H.Walk u u} (hc : c.IsCycle)
    {k t s : ℕ} (hk1 : 1 ≤ k) (hL : k + 1 ≤ c.length) (ht0 : 0 < t) (htL : t < c.length)
    (hs1 : t + k - c.length ≤ s) (hs2 : s ≤ k - 1) (hs3 : s ≤ t - 1)
    (hchord : H.Adj (c.getVert 0) (c.getVert (t % c.length))) (φ : W → α)
    (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y) :
    φ (c.getVert (s % c.length)) = φ (c.getVert ((t + k - 1 - s) % c.length)) := by
  let p₁ := (cycleArc c hc 0 s).reverse.copy (by rw [Nat.zero_add]) (by rw [Nat.zero_mod])
  have hp₁ : p₁.IsPath := (Walk.isPath_copy _ _ _).mpr (cycleArc_isPath hc 0 s (by omega)).reverse
  have hres := cycle_chord_concat hc (m₁ := s) (m₂ := k - 1 - s) (by omega) (by omega)
    (fun j₁ hj₁ _ j₂ hj₂ heq ↦ by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : j₁ < c.length),
        Nat.mod_eq_of_lt (by omega : t + j₂ < c.length)] at heq; omega)
    (fun j₂ hj₂ heq ↦ by rw [Nat.mod_eq_of_lt (by omega : t + j₂ < c.length)] at heq; omega)
    hchord φ hno p₁ hp₁
    (by simp only [p₁, Walk.length_copy, Walk.length_reverse, cycleArc_length])
    (fun x hx ↦ by
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
        mem_cycleArc_support hc] at hx; exact hx)
  simpa [show t + (k - 1 - s) = t + k - 1 - s by omega] using hres

private lemma cycle_period_pred_of_chord_lt {α : Type*} {u : W} {c : H.Walk u u} (hc : c.IsCycle)
    {k g t : ℕ} (hk3 : 3 ≤ k) (hg_pos : 1 ≤ g) (hg_dvd_k : g ∣ k) (hg_dvd_L : g ∣ c.length)
    (ht2 : 2 ≤ t) (ht_le : t ≤ c.length - k)
    (hchord : H.Adj (c.getVert 0) (c.getVert (t % c.length)))
    (φ : W → α) (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    (hperg : ∀ x, φ (c.getVert (x % c.length)) = φ (c.getVert ((x + g) % c.length))) :
    ∀ x, φ (c.getVert (x % c.length)) = φ (c.getVert ((x + (t - 1)) % c.length)) := by
  let f : ℕ → α := fun x ↦ φ (c.getVert (x % c.length))
  have hfamA : ∀ s < k, f (c.length - s) = f (t + k - 1 - s) := fun s hs ↦ by
    let p₁ : H.Walk (c.getVert ((c.length - s) % c.length)) (c.getVert 0) :=
      (cycleArc c hc (c.length - s) s).copy rfl (by
        rw [show c.length - s + s = c.length by omega, Nat.mod_self])
    have hp₁ : p₁.IsPath :=
      (Walk.isPath_copy _ _ _).mpr (cycleArc_isPath hc (c.length - s) s (by omega))
    have hres := cycle_chord_concat hc (m₁ := s) (m₂ := k - 1 - s) (t := t) (a₁ := c.length - s)
      (by omega) (by omega)
      (fun j₁ hj₁ hnz j₂ hj₂ heq ↦ by
        have hlt₁ : c.length - s + j₁ < c.length :=
          lt_of_le_of_ne (by omega) fun heql ↦ hnz (by rw [heql, Nat.mod_self])
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt (by omega : t + j₂ < c.length)] at heq; omega)
      (fun j₂ hj₂ heq ↦ by rw [Nat.mod_eq_of_lt (by omega : t + j₂ < c.length)] at heq; omega)
      hchord φ hno p₁ hp₁ (by simp only [p₁, Walk.length_copy, cycleArc_length])
      (fun x hx ↦ by rw [Walk.support_copy, mem_cycleArc_support hc] at hx; exact hx)
    simpa [f, show t + (k - 1 - s) = t + k - 1 - s by omega] using hres
  intro x
  let s := (g - x % g) % g
  have hs_lt : s < k := (Nat.mod_lt _ (by omega)).trans_le (Nat.le_of_dvd (by omega) hg_dvd_k)
  obtain ⟨qk, hqk⟩ := hg_dvd_k; obtain ⟨qL, hqL⟩ := hg_dvd_L
  have hdiv := Nat.div_add_mod x g
  have hxs : (g : ℤ) ∣ (x : ℤ) + (s : ℤ) := by
    rcases Nat.eq_zero_or_pos (x % g) with h0 | hp
    · simp only [s, h0, Nat.sub_zero, Nat.mod_self]; exact ⟨(x / g : ℕ), by omega⟩
    · have hlt : x % g < g := Nat.mod_lt x (by omega)
      have hseq : s = g - x % g := Nat.mod_eq_of_lt (by omega)
      exact ⟨((x / g + 1 : ℕ) : ℤ), by
        exact_mod_cast (show x + s = g * (x / g + 1) by rw [Nat.mul_add, Nat.mul_one]; omega)⟩
  obtain ⟨qxs, hqxs⟩ := hxs
  have hx_eq : (x : ℤ) = (g : ℤ) * qxs - (s : ℤ) := by omega
  let nL := c.length - s; let nR := t + k - 1 - s; let nx := x + (t - 1)
  have hdL : (g : ℤ) ∣ (x : ℤ) - (nL : ℤ) := ⟨qxs - (qL : ℤ), by
    have hLc : (c.length : ℤ) = g * qL := by exact_mod_cast hqL
    rw [show (nL : ℤ) = c.length - s by omega, hLc, hx_eq]; ring⟩
  have hdR : (g : ℤ) ∣ (nR : ℤ) - (nx : ℤ) := ⟨(qk : ℤ) - qxs, by
    have hkc : (k : ℤ) = g * qk := by exact_mod_cast hqk
    rw [show (nR : ℤ) = t + k - 1 - s by omega, show (nx : ℤ) = x + t - 1 by omega, hkc, hx_eq]
    ring⟩
  calc f x = liftZ f g (x : ℤ) := (liftZ_nat f hperg x).symm
    _ = liftZ f g (nL : ℤ) := liftZ_congr f hdL
    _ = f nL := liftZ_nat f hperg nL
    _ = f nR := hfamA s hs_lt
    _ = liftZ f g (nR : ℤ) := (liftZ_nat f hperg nR).symm
    _ = liftZ f g (nx : ℤ) := liftZ_congr f hdR
    _ = f nx := liftZ_nat f hperg nx

private lemma cycle_monochromatic_of_chord_le {α : Type*} {u : W} {c : H.Walk u u} (hc : c.IsCycle)
    {k : ℕ} (hkodd : Odd k) (hL : k + 1 ≤ c.length) (φ : W → α)
    (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    {t : ℕ} (ht2 : 2 ≤ t) (ht_side : Nat.gcd k c.length ≤ c.length - t)
    (hchord : H.Adj (c.getVert 0) (c.getVert (t % c.length))) :
    ∀ x, φ (c.getVert (x % c.length)) = φ (c.getVert 0) := by
  have hk1 : 1 ≤ k := by rcases hkodd with ⟨m, hm⟩; omega
  let f : ℕ → α := fun x ↦ φ (c.getVert (x % c.length))
  have hperL : ∀ x, f (x % c.length) = f x := fun x ↦ by simp [f]
  have hperk : ∀ x, f x = f (x + k) := fun a ↦
    hno (cycleArc c hc a k) (cycleArc_isPath hc a k (by omega)) (cycleArc_length hc a k)
  let g := Nat.gcd k c.length
  have hperg : ∀ x, f x = f (x + g) := periodic_gcd f (by omega) (by omega) hperL hperk
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k c.length
  have hg_dvd_L : g ∣ c.length := Nat.gcd_dvd_right k c.length
  have hg_le_k : g ≤ k := Nat.le_of_dvd (by omega) hg_dvd_k
  have hg_odd : Odd g := hkodd.of_dvd_nat hg_dvd_k
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 ↦ by
    have hkz := Nat.eq_zero_of_gcd_eq_zero_left h0; omega
  rcases eq_or_lt_of_le hg_pos with hg1 | hg3
  · have h1 : ∀ x, f x = f (x + 1) := fun x ↦ by simpa [← hg1] using hperg x
    intro x; induction x with | zero => rfl | succ x ih => simpa [f] using (h1 x).symm.trans ih
  · have hg3' : 3 ≤ g := by rcases hg_odd with ⟨m, hm⟩; omega
    have hk3 : 3 ≤ k := hg3'.trans hg_le_k
    have hLk_ge_g : g ≤ c.length - k := by
      obtain ⟨a, ha⟩ := hg_dvd_k; obtain ⟨b, hb⟩ := hg_dvd_L
      have hab : a + 1 ≤ b := by_contra fun hnot ↦
        absurd (Nat.mul_le_mul_left g (by omega : b ≤ a)) (by rw [← ha, ← hb]; omega)
      calc g = g * 1 := (Nat.mul_one g).symm
        _ ≤ g * (b - a) := Nat.mul_le_mul_left g (by omega)
        _ = c.length - k := by rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
    have hfamC : ∀ s, t + k - c.length ≤ s → s ≤ k - 1 → s ≤ t - 1 → f s = f (t + k - 1 - s) :=
      fun s hs1 hs2 hs3 ↦
        cycle_chord_reflect_fwd hc hk1 hL (by omega) (by omega) hs1 hs2 hs3 hchord φ hno
    have hfamD : ∀ s, k - t ≤ s → s ≤ k - 1 → s ≤ c.length - t - 1 →
        f (c.length - s) = f (t - (k - 1 - s)) := fun s hs1 hs2 hs3 ↦ by
      have hrev_len : c.reverse.length = c.length := c.length_reverse
      have hfc := cycle_chord_reflect_fwd hc.reverse (t := c.length - t) (s := s) hk1
        (by rw [hrev_len]; exact hL) (by omega) (by rw [hrev_len]; omega)
        (by rw [hrev_len]; omega) hs2 hs3 (adj_reverse_chord (by omega) (by omega) hchord) φ hno
      rw [hrev_len, Nat.mod_eq_of_lt (by omega : s < c.length), c.getVert_reverse s,
        show c.length - t + k - 1 - s = c.length - (t - (k - 1 - s)) by omega,
        Nat.mod_eq_of_lt (by omega : c.length - (t - (k - 1 - s)) < c.length),
        c.getVert_reverse, Nat.sub_sub_self (by omega)] at hfc
      have hmod_cs : c.getVert (c.length - s) = c.getVert ((c.length - s) % c.length) := by
        rcases Nat.eq_zero_or_pos s with rfl | hsp <;> [simp; rw [Nat.mod_eq_of_lt (by omega)]]
      rw [hmod_cs] at hfc
      simpa [f, Nat.mod_eq_of_lt (by omega : t - (k - 1 - s) < c.length)] using hfc
    have hrefl_const : ∀ d, Odd d → 3 ≤ d → d ≤ g → d ≤ t → d ∣ k → d ∣ c.length →
        (∀ x, f x = f (x + d)) → ∀ x, f x = f 0 :=
      fun d hd hd3 hdg hdt hdk hdL hpd ↦
        const_of_period_and_reflections hd (by omega) hk1 hdk hdL f hpd
          (a₁ := t + k - c.length) (b₁ := min (k - 1) (t - 1))
          (a₂ := k - t) (b₂ := min (k - 1) (c.length - t - 1))
          (by omega) (by omega) (by omega) (fun s h1 h2 ↦ hfamC s h1 (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun s h1 h2 ↦ hfamD s h1 (by omega) (by omega))
    by_cases htg : g ≤ t
    · exact hrefl_const g hg_odd hg3' le_rfl htg hg_dvd_k hg_dvd_L hperg
    · have hper_t1 : ∀ x, f x = f (x + (t - 1)) :=
        cycle_period_pred_of_chord_lt hc hk3 hg_pos hg_dvd_k hg_dvd_L ht2 (by omega)
          hchord φ hno hperg
      let d := Nat.gcd (t - 1) g
      have hd_dvd_g : d ∣ g := Nat.gcd_dvd_right (t - 1) g
      have hd_odd : Odd d := hg_odd.of_dvd_nat hd_dvd_g
      have hperd : ∀ x, f x = f (x + d) :=
        periodic_gcd f (by omega) (by omega) (periodic_mod_eq f hperg) hper_t1
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
        have hgz := Nat.eq_zero_of_gcd_eq_zero_right h0; omega
      rcases eq_or_lt_of_le hd_pos with hd1 | hd3
      · have h1 : ∀ x, f x = f (x + 1) := fun x ↦ by simpa [← hd1] using hperd x
        intro x; induction x with | zero => rfl | succ x ih => simpa [f] using (h1 x).symm.trans ih
      · have hd_le_t1 : d ≤ t - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (t - 1) g)
        have hd_le_g : d ≤ g := Nat.le_of_dvd (by omega) hd_dvd_g
        exact hrefl_const d hd_odd (by rcases hd_odd with ⟨m, hm⟩; omega) hd_le_g (by omega)
          (hd_dvd_g.trans hg_dvd_k) (hd_dvd_g.trans hg_dvd_L) hperd

private lemma cycle_monochromatic_of_chord {α : Type*} {u : W} {c : H.Walk u u} (hc : c.IsCycle)
    {k : ℕ} (hkodd : Odd k) (hL : k + 1 ≤ c.length) (φ : W → α)
    (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    {t : ℕ} (ht2 : 2 ≤ t) (htL : t ≤ c.length - 2)
    (hchord : H.Adj (c.getVert 0) (c.getVert (t % c.length))) :
    ∀ x, φ (c.getVert (x % c.length)) = φ (c.getVert 0) := by
  let g := Nat.gcd k c.length
  by_cases hg_side : g ≤ c.length - t
  · exact cycle_monochromatic_of_chord_le hc hkodd hL φ hno ht2 hg_side hchord
  · have hk1 : 1 ≤ k := by rcases hkodd with ⟨m, hm⟩; omega
    have hg_dvd_L : g ∣ c.length := Nat.gcd_dvd_right k c.length
    have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k c.length
    have hL_ge_2g : 2 * g ≤ c.length := by
      obtain ⟨a, ha⟩ := hg_dvd_k; obtain ⟨b, hb⟩ := hg_dvd_L
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at ha; omega
      have hlt : a < b := by_contra fun hnot ↦
        absurd (Nat.mul_le_mul_left g (by omega : b ≤ a)) (by rw [← ha, ← hb]; omega)
      rw [hb, Nat.mul_comm 2 g]; exact Nat.mul_le_mul_left g (by omega)
    have hrev_len : c.reverse.length = c.length := c.length_reverse
    have hchord_rev := adj_reverse_chord (by omega : 0 < t) (by omega : t < c.length) hchord
    have hmono := cycle_monochromatic_of_chord_le hc.reverse hkodd (by rw [hrev_len]; exact hL)
      φ hno (t := c.length - t) (by omega) (by rw [hrev_len]; omega) hchord_rev
    intro x
    rcases Nat.eq_zero_or_pos (x % c.length) with hx0 | hxp
    · rw [hx0]
    · have hlt_L : x % c.length < c.length := Nat.mod_lt x (by omega)
      have hx := hmono (c.length - x % c.length)
      rw [hrev_len, Nat.mod_eq_of_lt (by omega : c.length - x % c.length < c.length),
        c.getVert_reverse (c.length - x % c.length), Nat.sub_sub_self (by omega)] at hx
      simpa [Walk.getVert_zero] using hx

private lemma apply_eq_of_forall_getVert_mod {α : Type*} {u : W} {c : H.Walk u u} (φ : W → α)
    (hvert : ∀ i : ℕ, φ (c.getVert (i % c.length)) = φ (c.getVert 0)) {x : W}
    (hx : x ∈ c.support) : φ x = φ u := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rcases lt_or_eq_of_le hi with hlt | rfl
  · simpa [Nat.mod_eq_of_lt hlt, Walk.getVert_zero] using hvert i
  · rw [Walk.getVert_length]

/-- Chord-reflection monochromaticity on a simple cycle: if `c` is a simple cycle in `H` of length
`c.length ≥ k + 1` with `Odd k`, `φ : W → α` takes equal values at the endpoints of every simple
path of length `k` in `H`, and `H` contains a chord joining `c.getVert 0` to `c.getVert t` with
`2 ≤ t` and `t ≤ c.length - 2`, then `φ` is constant on `c.support`. -/
public theorem Walk.IsCycle.apply_eq_of_chord_of_isPath_length_odd {α : Type*} {u : W}
    {c : H.Walk u u} (hc : c.IsCycle) {k : ℕ} (hk : Odd k) (hL : k + 1 ≤ c.length) (φ : W → α)
    (hφ : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    {t : ℕ} (ht2 : 2 ≤ t) (htL : t ≤ c.length - 2) (hchord : H.Adj (c.getVert 0) (c.getVert t))
    {x : W} (hx : x ∈ c.support) : φ x = φ u := by
  have ht_lt : t < c.length := by have := hc.three_le_length; omega
  exact apply_eq_of_forall_getVert_mod φ (cycle_monochromatic_of_chord hc hk hL φ hφ ht2 htL
    (by rwa [Nat.mod_eq_of_lt ht_lt])) hx

private lemma cycle_monochromatic_of_chordless {α : Type*} [Finite W] {u : W} {c : H.Walk u u}
    (hc : c.IsCycle) {k : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hL : k + 1 ≤ c.length)
    (hdeg : ∀ w : W, k ≤ (H.neighborSet w).ncard) (φ : W → α)
    (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    (hchord_ex : ∀ a b : ℕ, a < c.length → b < c.length →
      a + 2 ≤ b ∧ b ≤ a + c.length - 2 → ¬ H.Adj (c.getVert a) (c.getVert b)) :
    ∀ i : ℕ, φ (c.getVert (i % c.length)) = φ (c.getVert 0) := by
  have hcongr_k : ∀ a : ℕ,
      φ (c.getVert (a % c.length)) = φ (c.getVert ((a + k) % c.length)) :=
    fun a ↦ hno (cycleArc c hc a k) (cycleArc_isPath hc a k (by omega)) (cycleArc_length hc a k)
  have hcongr_2 : ∀ a : ℕ,
      φ (c.getVert (a % c.length)) = φ (c.getVert ((a + 2) % c.length)) := by
    intro a
    let i := (a + 1) % c.length
    have hi : i < c.length := Nat.mod_lt _ (by omega)
    let vi := c.getVert i
    have hcard_c : (H.neighborSet vi ∩ {w | w ∈ c.support}).ncard ≤ 2 := by
      let n₁ := c.getVert ((i + 1) % c.length)
      let n₂ := c.getVert ((i + c.length - 1) % c.length)
      have hsub2 : H.neighborSet vi ∩ {w | w ∈ c.support} ⊆ ({n₁, n₂} : Set W) := by
        intro w ⟨hw_adj, hw_supp⟩
        obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_supp
        have hj : j % c.length < c.length := Nat.mod_lt _ (by omega)
        have hveq : c.getVert j = c.getVert (j % c.length) := by
          rcases lt_or_eq_of_le hj_le with hlt | rfl
          · rw [Nat.mod_eq_of_lt hlt]
          · rw [Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
        rw [hveq] at hw_adj ⊢
        have hne : j % c.length ≠ i := fun heq ↦ H.loopless.irrefl vi (by rwa [heq] at hw_adj)
        rcases lt_or_gt_of_ne hne with hji | hij
        · by_cases h1 : j % c.length + 1 = i
          · right; simp [n₂, show (i + c.length - 1) % c.length = j % c.length by
              rw [← h1, show j % c.length + 1 + c.length - 1 = j % c.length + c.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
          · by_cases h2 : j % c.length = 0 ∧ i = c.length - 1
            · left; simp [n₁, h2.1, h2.2, show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
            · exact absurd hw_adj.symm (hchord_ex (j % c.length) i hj hi ⟨by omega, by omega⟩)
        · by_cases h1 : i + 1 = j % c.length
          · left; simp [n₁, h1, Nat.mod_eq_of_lt hj]
          · by_cases h2 : i = 0 ∧ j % c.length = c.length - 1
            · right; simp [n₂, h2.1, h2.2, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
            · exact absurd hw_adj (hchord_ex i (j % c.length) hi hj ⟨by omega, by omega⟩)
      calc (H.neighborSet vi ∩ {w | w ∈ c.support}).ncard
          ≤ ({n₁, n₂} : Set W).ncard := Set.ncard_le_ncard hsub2 (by simp)
        _ ≤ 2 := by by_cases h12 : n₁ = n₂ <;> simp [h12]
    have hne_ext : (H.neighborSet vi \ {w | w ∈ c.support}).Nonempty := by
      by_contra hempty
      have hsub_c : H.neighborSet vi ⊆ H.neighborSet vi ∩ {w | w ∈ c.support} := fun w hw ↦
        ⟨hw, by_contra fun hnc ↦ hempty ⟨w, hw, hnc⟩⟩
      have hle := Set.ncard_le_ncard hsub_c (Set.toFinite _)
      have hd := hdeg vi; omega
    obtain ⟨w, hwadj, hw_not_c⟩ := hne_ext
    have hw_step : ∀ {y} (p₁ : H.Walk vi y), p₁.IsPath → p₁.length = k - 1 →
        (∀ z ∈ p₁.support, z ∈ c.support) → φ w = φ y := fun p₁ hp₁ hlen hsupp ↦
      hno (Walk.cons hwadj.symm p₁) (hp₁.cons fun hm ↦ hw_not_c (hsupp _ hm))
        (by simp only [Walk.length_cons, hlen]; omega)
    have hw_left : φ w = φ (c.getVert ((i + k - 1) % c.length)) := by
      refine hw_step ((cycleArc c hc i (k - 1)).copy (by rw [Nat.mod_eq_of_lt hi])
        (by rw [show i + (k - 1) = i + k - 1 by omega]))
        ((Walk.isPath_copy _ _ _).mpr (cycleArc_isPath hc i (k - 1) (by omega)))
        (by simp only [Walk.length_copy, cycleArc_length]) fun z hz ↦ ?_
      rw [Walk.support_copy, mem_cycleArc_support hc] at hz
      obtain ⟨j, _, rfl⟩ := hz; exact Walk.getVert_mem_support c _
    have hw_right : φ w = φ (c.getVert ((i + c.length - (k - 1)) % c.length)) := by
      refine hw_step ((cycleArc c hc (i + c.length - (k - 1)) (k - 1)).reverse.copy
        (by rw [show i + c.length - (k - 1) + (k - 1) = i + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]) rfl)
        ((Walk.isPath_copy _ _ _).mpr (cycleArc_isPath hc _ (k - 1) (by omega)).reverse)
        (by simp only [Walk.length_copy, Walk.length_reverse, cycleArc_length]) fun z hz ↦ ?_
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
        mem_cycleArc_support hc] at hz
      obtain ⟨j, _, rfl⟩ := hz; exact Walk.getVert_mem_support c _
    have hmod1 : (i + k - 1) % c.length = (a + k) % c.length := by
      rw [show i + k - 1 = i + (k - 1) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a + 1 + (k - 1) = a + k by omega]
    have hmod2 : (i + c.length - (k - 1) + k) % c.length = (a + 2) % c.length := by
      rw [show i + c.length - (k - 1) + k = i + 1 + c.length by omega, Nat.add_mod_right,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + 1 + 1 = a + 2 by omega]
    have hwa : φ w = φ (c.getVert (a % c.length)) := by rw [hw_left, hmod1, ← hcongr_k a]
    have hwa2 : φ w = φ (c.getVert ((a + 2) % c.length)) := by rw [hw_right, hcongr_k, hmod2]
    exact hwa.symm.trans hwa2
  intro i
  simpa using const_of_period_two_and_odd hkodd (fun x ↦ φ (c.getVert (x % c.length)))
    hcongr_2 hcongr_k i

/-- Monochromaticity of long cycles under minimum degree: in a finite simple graph `H` where every
vertex has at least `k` neighbors (`Odd k`), if `φ : W → α` takes equal values at the endpoints of
every simple path of length `k` in `H`, then `φ` is constant on `c.support` for every simple cycle
`c` in `H` of length `c.length ≥ k + 1`. -/
public theorem Walk.IsCycle.apply_eq_of_isPath_length_odd {α : Type*} [Finite W] {u : W}
    {c : H.Walk u u} (hc : c.IsCycle) {k : ℕ} (hk : Odd k) (hL : k + 1 ≤ c.length)
    (hdeg : ∀ w : W, k ≤ (H.neighborSet w).ncard) (φ : W → α)
    (hφ : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → φ x = φ y)
    {x : W} (hx : x ∈ c.support) : φ x = φ u := by
  refine apply_eq_of_forall_getVert_mod φ ?_ hx
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, hm⟩; omega
  rcases eq_or_lt_of_le hk1 with rfl | hk3_lt
  · have h1 : ∀ a, φ (c.getVert (a % c.length)) = φ (c.getVert ((a + 1) % c.length)) := fun a ↦
      hφ (cycleArc c hc a 1) (cycleArc_isPath hc a 1 (by omega)) (cycleArc_length hc a 1)
    intro i; induction i with | zero => rfl | succ i ih => exact (h1 i).symm.trans ih
  · have hk3 : 3 ≤ k := by rcases hk with ⟨m, hm⟩; omega
    by_cases hchord_ex : ∃ a b : ℕ, a < c.length ∧ b < c.length ∧
        (a + 2 ≤ b ∧ b ≤ a + c.length - 2) ∧ H.Adj (c.getVert a) (c.getVert b)
    · obtain ⟨a, b, ha, hb, ⟨hab1, hab2⟩, hadj⟩ := hchord_ex
      let arc₀ := (cycleArc c hc (a + 1) (c.length - 1)).copy rfl (by
        rw [show a + 1 + (c.length - 1) = a + c.length by omega, Nat.add_mod_right])
      let c₀ := Walk.cons (cycle_vert_adj hc a) arc₀
      have hc₀ : c₀.IsCycle := cycleArc_cons_isCycle hc a
      have hc₀_len : c₀.length = c.length := by
        simp only [c₀, arc₀, Walk.length_cons, Walk.length_copy, cycleArc_length]; omega
      have hc₀_vert : ∀ i : ℕ,
          c₀.getVert (i % c.length) = c.getVert ((a + i) % c.length) := fun i ↦ by
        have hi_lt : i % c.length < c.length := Nat.mod_lt i (by omega)
        rcases Nat.eq_zero_or_pos (i % c.length) with hi0 | hipos
        · rw [hi0, Walk.getVert_zero, Nat.add_mod, hi0, Nat.add_zero, Nat.mod_mod]
        · have hcons : c₀.getVert (i % c.length) = arc₀.getVert (i % c.length - 1) := by
            change (Walk.cons _ arc₀).getVert (i % c.length) = _
            conv_lhs => rw [show i % c.length = (i % c.length - 1) + 1 by omega]
            exact Walk.getVert_cons_succ _ _
          rw [hcons, Walk.getVert_copy,
            Walk.getVert_eq_support_getElem (cycleArc c hc (a + 1) (c.length - 1))
              (by rw [cycleArc_length]; omega)]
          simp only [cycleArc_support, List.getElem_map, List.getElem_range]
          rw [show a + 1 + (i % c.length - 1) = a + (i % c.length) by omega, Nat.add_mod_mod]
      have hchord0 : H.Adj (c₀.getVert 0) (c₀.getVert ((b - a) % c₀.length)) := by
        rwa [hc₀_len, ← Nat.zero_mod c.length, hc₀_vert 0, hc₀_vert (b - a), Nat.add_zero,
          show a + (b - a) = b by omega, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      have hmono := cycle_monochromatic_of_chord hc₀ hk (by rw [hc₀_len]; exact hL) φ hφ
        (t := b - a) (by omega) (by rw [hc₀_len]; omega) hchord0
      intro i
      have h1 := hmono ((i + c.length - a % c.length) % c.length)
      have h2 := hmono ((c.length - a % c.length) % c.length)
      rw [hc₀_len, Nat.mod_mod] at h1 h2
      have hdiv := Nat.div_add_mod a c.length; rw [Nat.mul_comm] at hdiv
      have hlt_a : a % c.length < c.length := Nat.mod_lt a (by omega)
      have h1' : φ (c.getVert (i % c.length)) = φ (c₀.getVert 0) := by
        simpa [hc₀_vert, show a + (i + c.length - a % c.length) =
          i + (a / c.length + 1) * c.length by rw [Nat.add_mul, Nat.one_mul]; omega,
          Nat.add_mul_mod_self_right] using h1
      have h2' : φ (c.getVert 0) = φ (c₀.getVert 0) := by
        simpa [hc₀_vert, show a + (c.length - a % c.length) = (a / c.length + 1) * c.length by
          rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_mod_left] using h2
      exact h1'.trans h2'.symm
    · push Not at hchord_ex
      exact cycle_monochromatic_of_chordless hc hk hk3 hL hdeg φ hφ hchord_ex

end CycleMonochromatic

/-! ### 3. Odd-Length Path Connectivity Across Cuts -/

section OddPathCut

private lemma maximal_isPath_monochromatic_and_prefix {W : Type*} [Finite W] {H : SimpleGraph W}
    {v₀ vₘ : W} {P : H.Walk v₀ vₘ} (hP : P.IsPath)
    (hPmax : ∀ (u' v' : W) (p' : H.Walk u' v'), p'.IsPath → p'.length ≤ P.length)
    {k : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hdeg : ∀ w : W, k ≤ (H.neighborSet w).ncard)
    (col : W → Bool) (hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → col x = col y) :
    (∀ x ∈ P.support, col x = col v₀) ∧
      ∀ u ∈ P.support, ∀ m ≤ k - 1,
        ∃ (y : W) (r : H.Walk u y), r.IsPath ∧ r.length = m ∧ ∀ z ∈ r.support, z ∈ P.support := by
  classical
  have hnbr_sub : ∀ w, H.Adj v₀ w → w ∈ P.support := fun w hw ↦ by_contra fun hnot ↦ by
    have hlen := hPmax w vₘ (Walk.cons hw.symm P) (hP.cons hnot)
    simp only [Walk.length_cons] at hlen; omega
  let J : Finset ℕ := (Finset.range (P.length + 1)).filter fun t ↦ H.Adj v₀ (P.getVert t)
  have hJ_card : k ≤ J.card := by
    have hsub : H.neighborSet v₀ ⊆ (J.image P.getVert : Set W) := fun w hw ↦ by
      obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hnbr_sub w hw)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_eq ▸ hw⟩, ht_eq⟩)
    have hncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hncard
    exact (hdeg v₀).trans (hncard.trans Finset.card_image_le)
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  let j := J.max' hJ_ne; have hj_mem : j ∈ J := Finset.max'_mem J hJ_ne
  have hj_le : j ≤ P.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
  have hadj_j : H.Adj v₀ (P.getVert j) := (Finset.mem_filter.mp hj_mem).2
  have hJ_sub : J ⊆ (Finset.range (j + 1)).erase 0 := fun t ht ↦
    Finset.mem_erase.mpr ⟨fun ht0 ↦
      H.loopless.irrefl v₀ (by simpa [ht0] using (Finset.mem_filter.mp ht).2),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J t ht))⟩
  have hj_ge_k : k ≤ j := by
    have h1 := hJ_card.trans (Finset.card_le_card hJ_sub)
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ j)),
      Finset.card_range] at h1; omega
  let C : H.Walk (P.getVert j) (P.getVert j) := Walk.cons hadj_j.symm (P.take j)
  have hC_cyc : C.IsCycle := by
    rw [Walk.cons_isCycle_iff]; refine ⟨hP.take j, fun hmem ↦ ?_⟩
    have hadj_take := (hP.take j).eq_snd_of_mem_edges (Sym2.eq_swap ▸ hmem)
    have htake_len : (P.take j).length = j := by rw [Walk.take_length, Nat.min_eq_left hj_le]
    have hget1 : (P.take j).snd = P.getVert 1 := by
      have hlt1 : 1 < (P.take j).support.length := by rw [Walk.length_support, htake_len]; omega
      rw [← Walk.support_getElem_one hlt1, ← Walk.getVert_eq_support_getElem (P.take j) (by omega),
        Walk.take_getVert, Nat.min_eq_right (by omega : 1 ≤ j)]
    have hinj := hP.getVert_injOn (by omega : 1 ≤ P.length) hj_le (hget1.symm.trans hadj_take.symm)
    omega
  have hC_len : C.length = j + 1 := by simp [C, Walk.take_length, Nat.min_eq_left hj_le]
  have hC_mono : ∀ x ∈ C.support, col x = col (P.getVert j) := fun x hx ↦
    hC_cyc.apply_eq_of_isPath_length_odd hkodd (by omega) hdeg col hno hx
  have hv₀_col : col (P.getVert j) = col v₀ :=
    (hC_mono v₀ (by simp [C, Walk.start_mem_support])).symm
  have hP_vert_mono : ∀ t ≤ P.length, col (P.getVert t) = col v₀ := fun t ↦ by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht; rcases le_or_gt t j with htj | hjt
      · refine (hC_mono _ ?_).trans hv₀_col
        simp only [C, Walk.support_cons, List.mem_cons]; right
        rw [show P.getVert t = (P.take j).getVert t by rw [Walk.take_getVert, Nat.min_eq_right htj]]
        exact Walk.getVert_mem_support _ t
      · have hsub_len : ((P.drop (t - k)).take k).length = k := by
          rw [Walk.take_length, Walk.drop_length]; omega
        have hcol_sub : col (P.getVert (t - k)) = col (P.getVert t) := by
          simpa [Walk.drop_getVert, show t - k + k = t by omega] using
            hno ((P.drop (t - k)).take k) ((hP.drop (t - k)).take k) hsub_len
        exact hcol_sub.symm.trans (ih (t - k) (by omega) (by omega))
  refine ⟨fun x hx ↦ ?_, fun u hu m hm ↦ ?_⟩
  · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx; exact hP_vert_mono t ht
  · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    rcases le_or_gt t j with htj | hjt
    · have hC_vert : P.getVert t = C.getVert ((t + 1) % C.length) := by
        rcases lt_or_eq_of_le htj with hltj | rfl
        · rw [Nat.mod_eq_of_lt (by omega : t + 1 < C.length)]
          simp only [C, Walk.getVert_cons_succ, Walk.take_getVert, Nat.min_eq_right htj]
        · rw [← hC_len, Nat.mod_self, Walk.getVert_zero]
      let arc := (cycleArc C hC_cyc (t + 1) m).copy hC_vert.symm rfl
      refine ⟨_, arc, (Walk.isPath_copy _ _ _).mpr (cycleArc_isPath hC_cyc (t + 1) m (by omega)),
        by simp [arc, cycleArc_length], fun z hz ↦ ?_⟩
      rw [Walk.support_copy, mem_cycleArc_support hC_cyc] at hz; obtain ⟨s, _, rfl⟩ := hz
      have hmemC : C.getVert ((t + 1 + s) % C.length) ∈ C.support := Walk.getVert_mem_support _ _
      simp only [C, Walk.support_cons, List.mem_cons] at hmemC
      rcases hmemC with heq | hmem_take
      · rw [heq]; exact Walk.getVert_mem_support P j
      · rw [Walk.support_take] at hmem_take; exact List.mem_of_mem_take hmem_take
    · refine ⟨_, (P.take t).reverse.take m, (hP.take t).reverse.take m,
        by rw [Walk.take_length, Walk.length_reverse, Walk.take_length, Nat.min_eq_left ht]; omega,
        fun z hz ↦ ?_⟩
      have hz1 := List.mem_of_mem_take (by rwa [Walk.support_take] at hz)
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_take] at hz1
      exact List.mem_of_mem_take hz1

/-- **Odd-length path connectivity across cuts under minimum degree**: in any finite connected
simple graph `H` in which every vertex has at least `k` neighbors (`k` odd), every nontrivial
partition `(R, S)` of the vertex set (`R ∪ S = Set.univ`, `Disjoint R S`, `R.Nonempty`,
`S.Nonempty`) admits a simple path of length `k` with initial vertex in `R` and terminal vertex
in `S`. -/
public theorem Connected.exists_isPath_length_odd_between {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected) {k : ℕ} (hkodd : Odd k)
    (hdeg : ∀ w : W, k ≤ (H.neighborSet w).ncard)
    {R S : Set W} (hRS : R ∪ S = Set.univ) (hdisj : Disjoint R S)
    (hR : R.Nonempty) (hS : S.Nonempty) :
    ∃ r ∈ R, ∃ s ∈ S, ∃ p : H.Walk r s, p.IsPath ∧ p.length = k := by
  classical
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hkodd
  rcases eq_or_lt_of_le hk1 with rfl | hk3_lt
  · obtain ⟨r₀, hr₀⟩ := hR; obtain ⟨s₀, hs₀⟩ := hS; obtain ⟨w⟩ := hconn r₀ s₀
    have hstep : ∀ {a b : W} (q : H.Walk a b), a ∈ R → b ∈ S → ∃ r ∈ R, ∃ s ∈ S, H.Adj r s := by
      intro a b q; induction q with
      | nil => intro ha hb; exact False.elim (hdisj.le_bot ⟨ha, hb⟩)
      | @cons x y z hxy q' ih =>
        intro hx hz
        rcases (show y ∈ R ∪ S by rw [hRS]; exact Set.mem_univ y) with hyR | hyS
        · exact ih hyR hz
        · exact ⟨x, hx, y, hyS, hxy⟩
    obtain ⟨r, hr, s, hs, hadj⟩ := hstep w hr₀ hs₀
    exact ⟨r, hr, s, hs, Walk.cons hadj Walk.nil, hadj.isPath_toWalk, rfl⟩
  · have hk3 : 3 ≤ k := by rcases hkodd with ⟨m, hm⟩; omega
    by_contra hnone; push Not at hnone
    let col : W → Bool := fun w ↦ decide (w ∈ R)
    have hno : ∀ ⦃x y : W⦄ (p : H.Walk x y), p.IsPath → p.length = k → col x = col y := by
      intro x y p hp hlen; by_contra hne
      have hx_or : x ∈ R ∨ x ∈ S := by have hxU := Set.mem_univ x; rwa [← hRS] at hxU
      have hy_or : y ∈ R ∨ y ∈ S := by have hyU := Set.mem_univ y; rwa [← hRS] at hyU
      rcases hx_or with hxR | hxS <;> rcases hy_or with hyR | hyS
      · simp [col, hxR, hyR] at hne
      · exact hnone x hxR y hyS p hp hlen
      · exact hnone y hyR x hxS p.reverse hp.reverse (by simpa using hlen)
      · have hxR' : x ∉ R := fun h ↦ hdisj.le_bot ⟨h, hxS⟩
        have hyR' : y ∉ R := fun h ↦ hdisj.le_bot ⟨h, hyS⟩
        simp [col, hxR', hyR'] at hne
    have hW_ne : Nonempty W := ⟨hR.some⟩
    obtain ⟨v₀, vₘ, P, hP, hPmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
    obtain ⟨hP_mono, hP_prefix_from⟩ :=
      maximal_isPath_monochromatic_and_prefix hP hPmax hkodd hk3 hdeg col hno
    let Opp : Set W := {w : W | col w ≠ col v₀}
    have hOpp_ne : Opp.Nonempty := by
      rcases Bool.dichotomy (col v₀) with hv0 | hv0
      · obtain ⟨r, hr⟩ := hR; exact ⟨r, by simp [Opp, col, hr, hv0]⟩
      · obtain ⟨s, hs⟩ := hS
        exact ⟨s, by simp [Opp, col, show s ∉ R from fun h ↦ hdisj.le_bot ⟨h, hs⟩, hv0]⟩
    let Slen : Set ℕ := {n : ℕ | ∃ u ∈ P.support, ∃ y ∈ Opp, ∃ q : H.Walk u y, q.length = n}
    have hSlen_ne : Slen.Nonempty := by
      obtain ⟨y, hy⟩ := hOpp_ne; obtain ⟨q⟩ := hconn v₀ y
      exact ⟨q.length, v₀, P.start_mem_support, y, hy, q, rfl⟩
    let d := sInf Slen
    obtain ⟨u₀, hu₀, opp₀, hopp₀, Q, hQd⟩ := Nat.sInf_mem hSlen_ne
    have hQmin : ∀ {u' y'} (q' : H.Walk u' y'), u' ∈ P.support → y' ∈ Opp → d ≤ q'.length :=
      fun q' hu' hy' ↦ Nat.sInf_le ⟨_, hu', _, hy', q', rfl⟩
    have hQ_path : Q.IsPath := by
      rw [← Walk.bypass_eq_self_iff_isPath, ← Walk.length_le_bypass_length_iff, hQd]
      exact hQmin Q.bypass hu₀ hopp₀
    have hd_pos : 1 ≤ d := by_contra fun hd0 ↦ by
      have heq : u₀ = opp₀ := Q.eq_of_length_eq_zero (by omega)
      exact (heq ▸ hopp₀) (hP_mono u₀ hu₀)
    have hQ_int_P : ∀ r ≤ d, r > 0 → Q.getVert r ∉ P.support := fun r hr hrpos hmem ↦ by
      have hlen_drop := hQmin (Q.drop r) hmem hopp₀; rw [Walk.drop_length, hQd] at hlen_drop; omega
    have hQ_int_Opp : ∀ r < d, Q.getVert r ∉ Opp := fun r hr hmem ↦ by
      have hlen_take := hQmin (Q.take r) hu₀ hmem; rw [Walk.take_length, hQd] at hlen_take; omega
    rcases le_or_gt k d with hkd | hdk
    · let Qsub := (Q.drop (d - k)).take k
      have hQsub_len : Qsub.length = k := by rw [Walk.take_length, Walk.drop_length, hQd]; omega
      have hQsub_col : col (Q.getVert (d - k)) = col opp₀ := by
        have h := hno Qsub ((hQ_path.drop (d - k)).take k) hQsub_len
        rwa [Walk.drop_getVert, show d - k + k = Q.length by omega, Walk.getVert_length] at h
      have hnot_opp : ¬ (col (Q.getVert (d - k)) ≠ col v₀) := hQ_int_Opp (d - k) (by omega)
      rw [not_not] at hnot_opp; exact hopp₀ (hQsub_col.symm.trans hnot_opp)
    · obtain ⟨y, P'', hP''_path, hP''_len, hP''_supp⟩ := hP_prefix_from u₀ hu₀ (k - d) (by omega)
      let Wwalk : H.Walk opp₀ y := Q.reverse.append P''
      have hW_path : Wwalk.IsPath := by
        rw [Walk.isPath_append]; refine ⟨hQ_path.reverse, hP''_path.tail, fun z hz₁ hz₂ ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hz₁
        obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁
        have hzP : Q.getVert r ∈ P.support := hP''_supp _ (List.mem_of_mem_tail hz₂)
        have hr0 : r = 0 := by_contra fun hrpos ↦
          hQ_int_P r (by omega) (Nat.pos_of_ne_zero hrpos) hzP
        subst hr0; rw [Walk.getVert_zero] at hz₂
        exact hP''_path.start_notMem_tail_support hz₂
      have hW_len : Wwalk.length = k := by
        simp only [Wwalk, Walk.length_append, Walk.length_reverse, hQd, hP''_len]; omega
      exact hopp₀ ((hno Wwalk hW_path hW_len).trans (hP_mono y (hP''_supp y P''.end_mem_support)))

/-- Finset-degree specialization of `SimpleGraph.Connected.exists_isPath_length_odd_between`: in
any finite connected simple graph `H` on a `Fintype` with `∀ w, k ≤ H.degree w` (`k` odd), every
nontrivial partition `(R, S)` of the vertex set admits a simple path of length `k` from `R` to
`S`. -/
public theorem Connected.exists_isPath_length_odd_between_of_le_degree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) {k : ℕ} (hkodd : Odd k)
    (hdeg : ∀ w : W, k ≤ H.degree w)
    {R S : Set W} (hRS : R ∪ S = Set.univ) (hdisj : Disjoint R S)
    (hR : R.Nonempty) (hS : S.Nonempty) :
    ∃ r ∈ R, ∃ s ∈ S, ∃ p : H.Walk r s, p.IsPath ∧ p.length = k :=
  hconn.exists_isPath_length_odd_between hkodd (fun w ↦ by rw [ncard_neighborSet]; exact hdeg w)
    hRS hdisj hR hS

end OddPathCut

end SimpleGraph

/-! ### 4. Sharpness Counterexamples -/

public section

namespace SimpleGraph

section SharpnessWitnesses

/-- Sharpness of the oddness hypothesis `Odd k`: the complete bipartite graph
`completeBipartiteGraph (Fin 2) (Fin 2)` on the nontrivial vertex type `Fin 2 ⊕ Fin 2` is
connected with minimum degree `2`, and its canonical bipartition `R = Set.range Sum.inl`,
`S = Set.range Sum.inr` satisfies `R ∪ S = Set.univ`, `Disjoint R S`, `R.Nonempty`, and
`S.Nonempty`, yet no walk (and hence no simple path) of even length `2` runs from `R` to `S`. -/
theorem exists_counterexample_even_path_between_bipartite :
    Nontrivial (Fin 2 ⊕ Fin 2) ∧ (completeBipartiteGraph (Fin 2) (Fin 2)).Connected ∧
      (∀ w, 2 ≤ ((completeBipartiteGraph (Fin 2) (Fin 2)).neighborSet w).ncard) ∧
      (Set.range Sum.inl : Set (Fin 2 ⊕ Fin 2)) ∪ Set.range Sum.inr = Set.univ ∧
      Disjoint (Set.range Sum.inl : Set (Fin 2 ⊕ Fin 2)) (Set.range Sum.inr) ∧
      (Set.range Sum.inl : Set (Fin 2 ⊕ Fin 2)).Nonempty ∧
      (Set.range Sum.inr : Set (Fin 2 ⊕ Fin 2)).Nonempty ∧
      ¬ ∃ r ∈ (Set.range Sum.inl : Set (Fin 2 ⊕ Fin 2)),
        ∃ s ∈ (Set.range Sum.inr : Set (Fin 2 ⊕ Fin 2)),
          ∃ p : (completeBipartiteGraph (Fin 2) (Fin 2)).Walk r s, p.length = 2 := by
  let H := completeBipartiteGraph (Fin 2) (Fin 2)
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by simp⟩, ⟨fun u v ↦ ?_⟩, ?_, ?_, ?_,
    ⟨Sum.inl 0, 0, rfl⟩, ⟨Sum.inr 0, 0, rfl⟩, ?_⟩
  · rcases u with i | i <;> rcases v with j | j
    · exact ((by simp [H] : H.Adj (Sum.inl i) (Sum.inr 0)).reachable).trans
        ((by simp [H] : H.Adj (Sum.inr 0) (Sum.inl j)).reachable)
    · exact (by simp [H] : H.Adj (Sum.inl i) (Sum.inr j)).reachable
    · exact (by simp [H] : H.Adj (Sum.inr i) (Sum.inl j)).reachable
    · exact ((by simp [H] : H.Adj (Sum.inr i) (Sum.inl 0)).reachable).trans
        ((by simp [H] : H.Adj (Sum.inl 0) (Sum.inr j)).reachable)
  · rintro (i | i)
    · rw [show H.neighborSet (Sum.inl i) = Set.range Sum.inr by ext (_ | _) <;> simp [H],
        Set.ncard_range_of_injective Sum.inr_injective]; simp
    · rw [show H.neighborSet (Sum.inr i) = Set.range Sum.inl by ext (_ | _) <;> simp [H],
        Set.ncard_range_of_injective Sum.inl_injective]; simp
  · ext (_ | _) <;> simp
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; simp at hj
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, p, hp⟩
    cases p with
    | @cons _ y _ h₁ q =>
      rcases y with m | m
      · simp at h₁
      · cases q with
        | nil => simp at hp
        | @cons _ z _ h₂ q' =>
          rcases z with n | n
          · cases q' with | cons _ _ => simp at hp
          · simp at h₂

/-- Sharpness of the minimum-degree lower bound `k`: the complete graph `⊤ : SimpleGraph (Fin 3)`
on `[Nontrivial]` `Fin 3` is connected and `2`-regular (degree `k - 1 = 2` for odd `k = 3`), and
`R = {0}`, `S = {1, 2}` form a nontrivial partition of `Fin 3`, yet no simple path in
`⊤ : SimpleGraph (Fin 3)` has length `3`. -/
theorem not_exists_isPath_length_three_between_top_fin_three :
    Nontrivial (Fin 3) ∧ (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (∀ w : Fin 3, ((⊤ : SimpleGraph (Fin 3)).neighborSet w).ncard = 2) ∧
      ({0} : Set (Fin 3)) ∪ {1, 2} = Set.univ ∧ Disjoint ({0} : Set (Fin 3)) {1, 2} ∧
      ({0} : Set (Fin 3)).Nonempty ∧ ({1, 2} : Set (Fin 3)).Nonempty ∧
      ¬ ∃ r ∈ ({0} : Set (Fin 3)), ∃ s ∈ ({1, 2} : Set (Fin 3)),
        ∃ p : (⊤ : SimpleGraph (Fin 3)).Walk r s, p.IsPath ∧ p.length = 3 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := IsRegularOfDegree.top
  refine ⟨inferInstance, ⟨fun u v ↦ ?_⟩, hreg, fun w ↦ by rw [ncard_neighborSet]; exact hreg w,
    ?_, by simp, ⟨0, rfl⟩, ⟨1, by simp⟩, ?_⟩
  · by_cases huv : u = v
    · subst huv; rfl
    · exact Adj.reachable (by simpa using huv)
  · ext ⟨x, hx⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_univ, iff_true,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  · rintro ⟨_, _, _, _, p, hp, hlen⟩; have hlt := hp.length_lt; simp [hlen] at hlt

end SharpnessWitnesses

end SimpleGraph

end
