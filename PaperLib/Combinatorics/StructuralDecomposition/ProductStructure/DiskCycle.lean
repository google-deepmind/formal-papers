module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskSplit

import PaperLib.Combinatorics.RibbonGraph.Contraction
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Cycle-List Algebra, Submap Planarity, and Disk Boundary Cycles

This module provides the permutation and boundary-cycle foundations for combinatorial disks
(`PaperLib.ProductStructure.Disk`):

1. **Cycle-List Algebra (`IsCycleList`)**:
   - `IsCycleList.merge_mul_swap`: splicing two disjoint cycles of `σ` under `σ * Equiv.swap x y`.
   - `IsCycleList.split_mul_swap`: splitting one cycle of `σ` into two disjoint cycles under
     `σ * Equiv.swap x y`.
2. **Unconditional Submap Planarity**:
   - `isPlanarMap_faceOn_intSwap`: for every face subset `K : Finset (Face M)` of a `2`-connected
     `PlanarMap M`, `(faceOn M K, intSwap M K)` satisfies `SimpleGraph.IsPlanarMap`.
   - `dartEulerChar_eq_two_mul_orbits_of_isPlanarMap`: equates `TauCeti.dartEulerChar` with twice
     the number of dual orbits.
3. **Boundary Cycle Structure**:
   - `Disk.psi_sameCycle_bdy_of_fst_bdyVerts`: every dart in `DartIn M D.faces` whose tail lies on
     the boundary belongs to the unique boundary cycle of `psi M D.faces`.
   - `Disk.exists_bdyCycleList`: enumerates `bdyDarts M D.faces` as a simple directed cycle whose
     head-to-tail adjacency matches `D`'s boundary walk.

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open Equiv Equiv.Perm SimpleGraph

universe u

local instance instFiniteDartCycle {V : Type u} [Finite V] {T : SimpleGraph V} : Finite T.Dart :=
  Finite.of_injective (fun d : T.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)

/-! ### 1. Cycle-List Algebra for `σ * Equiv.swap x y` -/

section CycleList

variable {X : Type*}

/-- A nonempty duplicate-free list `L` whose cyclic successor equals `σ`. -/
def IsCycleList (σ : Perm X) (L : List X) : Prop :=
  L ≠ [] ∧ L.Nodup ∧
    ∀ (i : ℕ) (hi : i < L.length), σ L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))

theorem IsCycleList.ne_nil {σ : Perm X} {L : List X} (hL : IsCycleList σ L) : L ≠ [] := hL.1

theorem IsCycleList.nodup {σ : Perm X} {L : List X} (hL : IsCycleList σ L) : L.Nodup := hL.2.1

theorem IsCycleList.step {σ : Perm X} {L : List X} (hL : IsCycleList σ L) (i : ℕ)
    (hi : i < L.length) :
    σ L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
  hL.2.2 i hi

theorem IsCycleList.congr {σ τ : Perm X} {L : List X} (hL : IsCycleList σ L)
    (heq : ∀ x ∈ L, τ x = σ x) : IsCycleList τ L :=
  ⟨hL.1, hL.2.1, fun i hi ↦ (heq _ (List.getElem_mem hi)).trans (hL.2.2 i hi)⟩

theorem IsCycleList.mem_apply {σ : Perm X} {L : List X} (hL : IsCycleList σ L)
    {x : X} (hx : x ∈ L) : σ x ∈ L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [hL.2.2 i hi]
  exact List.getElem_mem _

theorem IsCycleList.sameCycle_of_mem {σ : Perm X} {L : List X} (hL : IsCycleList σ L)
    {x y : X} (hx : x ∈ L) (hy : y ∈ L) : σ.SameCycle x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hpow : ∀ k : ℕ, (σ ^ k) L[i] = L[(i + k) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, hL.2.2 ((i + k) % L.length) (Nat.mod_lt _ (by omega))]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  refine ⟨((j + L.length - i : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, hpow]
  congr 1
  have hmod : (i + (j + L.length - i)) % L.length = j := by
    rw [show i + (j + L.length - i) = j + L.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  exact hmod

theorem IsCycleList.mem_of_sameCycle {σ : Perm X} {L : List X} (hL : IsCycleList σ L)
    {x y : X} (hx : x ∈ L) (hxy : σ.SameCycle x y) : y ∈ L := by
  obtain ⟨k, rfl⟩ := hxy
  have hinv : ∀ z ∈ L, σ⁻¹ z ∈ L := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    set p := (i + L.length - 1) % L.length
    have hp : p < L.length := Nat.mod_lt _ (by omega)
    have hsucc : σ L[p] = L[i] := by
      rw [hL.2.2 p hp]
      congr 1
      rw [show (p + 1) % L.length = ((i + L.length - 1) + 1) % L.length from by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
      rw [show i + L.length - 1 + 1 = i + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    have : σ⁻¹ L[i] = L[p] := by rw [← hsucc]; simp
    rw [this]
    exact List.getElem_mem hp
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by omega, zpow_add, Perm.mul_apply, zpow_one]
    exact hL.mem_apply ih
  | pred n ih =>
    rw [show (-(n : ℤ) - 1) = (-1) + (-(n : ℤ)) by omega, zpow_add, Perm.mul_apply, zpow_neg_one]
    exact hinv _ ih

theorem IsCycleList.rotate {σ : Perm X} {A B : List X} (h : IsCycleList σ (A ++ B)) :
    IsCycleList σ (B ++ A) := by
  rcases h with ⟨hne, hnod, hstep⟩
  have hlen : (B ++ A).length = (A ++ B).length := by simp [Nat.add_comm]
  have hne' : B ++ A ≠ [] := by
    intro h0
    have hba := List.append_eq_nil_iff.mp h0
    exact hne (by simp [hba.1, hba.2])
  have hnod' : (B ++ A).Nodup := by
    rw [List.nodup_append] at hnod ⊢
    exact ⟨hnod.2.1, hnod.1, fun x hx y hy ↦ (hnod.2.2 y hy x hx).symm⟩
  have hget : ∀ k (hk : k < (B ++ A).length),
      (B ++ A)[k] = (A ++ B)[(k + A.length) % (A ++ B).length]'(Nat.mod_lt _ (by omega)) := by
    intro k hk
    by_cases hkb : k < B.length
    · rw [List.getElem_append_left hkb]
      have hlt : k + A.length < (A ++ B).length := by simp; omega
      have hmod : (k + A.length) % (A ++ B).length = k + A.length := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · rw [List.getElem_append_right (by omega)]
      have hmod : (k + A.length) % (A ++ B).length = k - B.length := by
        have h1 : k + A.length = (k - B.length) + (A ++ B).length := by simp at hk ⊢; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by simp at hk; omega)]
      simp only [hmod]
      rw [List.getElem_append_left (by simp at hk; omega)]
  refine ⟨hne', hnod', fun i hi ↦ ?_⟩
  rw [hget i hi, hget ((i + 1) % (B ++ A).length) (Nat.mod_lt _ (by omega))]
  rw [hstep ((i + A.length) % (A ++ B).length) (Nat.mod_lt _ (by omega))]
  congr 1
  rw [hlen]
  have h1 : ((i + A.length) % (A ++ B).length + 1) % (A ++ B).length =
      (i + A.length + 1) % (A ++ B).length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((i + 1) % (A ++ B).length + A.length) % (A ++ B).length =
      (i + 1 + A.length) % (A ++ B).length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]
  congr 1; omega

theorem IsCycleList.exists_split_last {σ : Perm X} {L : List X} (hL : IsCycleList σ L)
    {x : X} (hx : x ∈ L) :
    ∃ A : List X, IsCycleList σ (A ++ [x]) ∧ ∀ z, z ∈ A ++ [x] ↔ z ∈ L := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have h1 : IsCycleList σ ((B ++ A) ++ [x]) := by
    have h0 : IsCycleList σ ((A ++ [x]) ++ B) := by simpa [List.append_assoc] using hL
    have := h0.rotate
    simpa [List.append_assoc] using this
  refine ⟨B ++ A, h1, fun z ↦ ?_⟩
  simp only [List.mem_append, List.mem_cons]
  tauto

theorem IsCycleList.exists_split_two {σ : Perm X} {L : List X} (hL : IsCycleList σ L)
    {x y : X} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    ∃ P Q : List X, IsCycleList σ (P ++ [y] ++ Q ++ [x]) ∧
      ∀ z, z ∈ P ++ [y] ++ Q ++ [x] ↔ z ∈ L := by
  obtain ⟨A, hA, hmem⟩ := hL.exists_split_last hx
  have hyA : y ∈ A := by
    have := (hmem y).mpr hy
    simp only [List.mem_append, List.mem_singleton] at this
    exact this.resolve_right hxy.symm
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hyA
  refine ⟨P, Q, by simpa [List.append_assoc] using hA, fun z ↦ ?_⟩
  have := hmem z
  simpa [List.append_assoc] using this

/-- Every element `x` in a finite type lies in an explicit `IsCycleList σ`. -/
theorem exists_isCycleList [Finite X] (σ : Perm X) (x : X) :
    ∃ L : List X, IsCycleList σ L ∧ x ∈ L := by
  classical
  have hper : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x
  set p := Function.minimalPeriod σ x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let L : List X := List.ofFn fun i : Fin p ↦ (σ ^ i.val) x
  have hlen : L.length = p := List.length_ofFn
  have hne : L ≠ [] := by intro h; simp [L] at h; omega
  have hnod : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < p := hlen ▸ hi
    have hj' : j < p := hlen ▸ hj
    have heq' : (σ ^ i) x = (σ ^ j) x := by simpa [L] using heq
    have hle : ∀ a b : ℕ, a < p → b < p → (σ ^ a) x = (σ ^ b) x → a ≤ b → a = b := by
      intro a b ha hb hab hle
      by_contra hlt
      have hpos : 0 < b - a := by omega
      have hper_ba : Function.IsPeriodicPt σ (b - a) x := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
        have hba : (σ ^ a) ((σ ^ (b - a)) x) = (σ ^ a) x := by
          rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, hab]
        exact (σ ^ a).injective hba
      have hmin := hper_ba.minimalPeriod_le hpos
      omega
    rcases le_total i j with hij | hji
    · exact Fin.ext (hle i j hi' hj' heq' hij)
    · exact Fin.ext (hle j i hj' hi' heq'.symm hji).symm
  refine ⟨L, ⟨hne, hnod, fun i hi ↦ ?_⟩, ?_⟩
  · have hi' : i < p := hlen ▸ hi
    simp only [L, List.getElem_ofFn]
    have hstep : σ ((σ ^ i) x) = (σ ^ (i + 1)) x := by rw [pow_succ', Perm.mul_apply]
    rw [hstep]
    have hmod_eq : (i + 1) % L.length = (i + 1) % p := by rw [hlen]
    rw [hmod_eq]
    by_cases hlt : i + 1 < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i + 1 = p := by omega
      rw [heq, Nat.mod_self, pow_zero, Perm.one_apply, Perm.coe_pow]
      exact Function.iterate_minimalPeriod
  · rw [List.mem_iff_getElem]
    exact ⟨0, by rw [hlen]; exact hp, by simp [L]⟩

/-- Helper: indexing `A ++ [x] ++ B ++ [y]` at any index `k`. -/
private theorem getElem_append4 {A B : List X} {x y : X} (k : ℕ)
    (hk : k < (A ++ [x] ++ B ++ [y]).length) :
    (A ++ [x] ++ B ++ [y])[k] =
      if h1 : k < A.length then A[k]
      else if h2 : k = A.length then x
      else if h3 : k < A.length + 1 + B.length then B[k - (A.length + 1)]'(by omega)
      else y := by
  by_cases h1 : k < A.length
  · simp only [h1, ↓reduceDIte, List.append_assoc]
    rw [List.getElem_append_left h1]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k = A.length
    · subst h2
      simp only [↓reduceDIte, List.append_assoc]
      rw [List.getElem_append_right (le_refl _)]
      simp
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : k < A.length + 1 + B.length
      · simp only [h3, ↓reduceDIte, List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        congr 1
      · simp only [h3, ↓reduceDIte, List.append_assoc]
        simp only [List.length_append, List.length_singleton] at hk
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        have hsub : k - A.length - 1 - B.length = 0 := by omega
        simp [hsub]

/-- **Cycle-merge lemma**: multiplying `σ` on the right by `swap x y` when `x ∈ A ++ [x]` and
`y ∈ B ++ [y]` are in disjoint cycles splices `B ++ [y]` right after `x`. -/
theorem IsCycleList.merge_mul_swap [DecidableEq X] {σ : Perm X} {A B : List X} {x y : X}
    (h1 : IsCycleList σ (A ++ [x])) (h2 : IsCycleList σ (B ++ [y]))
    (hdisj : ∀ z, z ∈ A ++ [x] → z ∉ B ++ [y]) :
    IsCycleList (σ * Equiv.swap x y) (A ++ [x] ++ B ++ [y]) := by
  have hx_not_A : x ∉ A := by
    have hn := List.nodup_append.mp h1.2.1
    exact fun hx ↦ hn.2.2 x hx x (by simp) rfl
  have hy_not_B : y ∉ B := by
    have hn := List.nodup_append.mp h2.2.1
    exact fun hy ↦ hn.2.2 y hy y (by simp) rfl
  have hne : A ++ [x] ++ B ++ [y] ≠ [] := by simp
  have hnod : (A ++ [x] ++ B ++ [y]).Nodup := by
    rw [show A ++ [x] ++ B ++ [y] = (A ++ [x]) ++ (B ++ [y]) by simp [List.append_assoc]]
    rw [List.nodup_append]
    exact ⟨h1.2.1, h2.2.1, fun a ha b hb hab ↦ hdisj a ha (hab ▸ hb)⟩
  set L := A ++ [x] ++ B ++ [y]
  have hlen : L.length = A.length + 1 + B.length + 1 := by simp [L]; omega
  have hσx : σ x = (A ++ [x])[0]'(by simp) := by
    have := h1.2.2 A.length (by simp)
    simpa [Nat.mod_self] using this
  have hσy : σ y = (B ++ [y])[0]'(by simp) := by
    have := h2.2.2 B.length (by simp)
    simpa [Nat.mod_self] using this
  refine ⟨hne, hnod, fun i hi ↦ ?_⟩
  rw [getElem_append4 i hi, getElem_append4 ((i + 1) % L.length) (Nat.mod_lt _ (by omega))]
  by_cases hi1 : i < A.length
  · simp only [hi1, ↓reduceDIte]
    have hmemA : A[i] ∈ A := List.getElem_mem hi1
    have hnex : A[i] ≠ x := fun h ↦ hx_not_A (h ▸ hmemA)
    have hney : A[i] ≠ y := fun h ↦ hdisj A[i] (by simp [hmemA]) (by simp [h])
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnex hney]
    have hstep := h1.2.2 i (by simp; omega)
    rw [List.getElem_append_left hi1] at hstep
    have hm1 : (i + 1) % (A ++ [x]).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
    have hm2 : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm1] at hstep
    simp only [hstep, hm2]
    by_cases hlt : i + 1 < A.length
    · simp only [hlt, ↓reduceDIte, List.getElem_append_left hlt]
    · have heq : i + 1 = A.length := by omega
      simp [heq]
  · simp only [hi1, ↓reduceDIte]
    by_cases hi2 : i = A.length
    · subst hi2
      simp only [↓reduceDIte, Perm.mul_apply, Equiv.swap_apply_left, hσy]
      have hm2 : (A.length + 1) % L.length = A.length + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm2]
      have hna : ¬ (A.length + 1 < A.length) := by omega
      have hne' : A.length + 1 ≠ A.length := by omega
      simp only [hna, hne', ↓reduceDIte]
      by_cases hB : 0 < B.length
      · have hlt : A.length + 1 < A.length + 1 + B.length := by omega
        simp only [hlt, ↓reduceDIte, Nat.sub_self, List.getElem_append_left hB]
      · have hBnil : B = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hBnil]
    · simp only [hi2, ↓reduceDIte]
      by_cases hi3 : i < A.length + 1 + B.length
      · simp only [hi3, ↓reduceDIte]
        set j := i - (A.length + 1)
        have hj : j < B.length := by omega
        have hmemB : B[j] ∈ B := List.getElem_mem hj
        have hney : B[j] ≠ y := fun h ↦ hy_not_B (h ▸ hmemB)
        have hnex : B[j] ≠ x := fun h ↦ hdisj x (by simp) (by simp [← h, hmemB])
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnex hney]
        have hstep := h2.2.2 j (by simp; omega)
        rw [List.getElem_append_left hj] at hstep
        have hm1 : (j + 1) % (B ++ [y]).length = j + 1 := Nat.mod_eq_of_lt (by simp; omega)
        have hm2 : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm1] at hstep
        simp only [hstep, hm2]
        have hna : ¬ (i + 1 < A.length) := by omega
        have hne' : i + 1 ≠ A.length := by omega
        simp only [hna, hne', ↓reduceDIte]
        by_cases hjlt : j + 1 < B.length
        · have hilt : i + 1 < A.length + 1 + B.length := by omega
          simp only [hilt, ↓reduceDIte, List.getElem_append_left hjlt]
          congr 1; omega
        · have hjeq : j + 1 = B.length := by omega
          have hilt : ¬ (i + 1 < A.length + 1 + B.length) := by omega
          simp [hilt, hjeq]
      · simp only [hi3, ↓reduceDIte, Perm.mul_apply, Equiv.swap_apply_right, hσx]
        have hi4 : i = A.length + 1 + B.length := by omega
        have hmod : (i + 1) % L.length = 0 := by rw [show i + 1 = L.length by omega, Nat.mod_self]
        simp only [hmod]
        by_cases hA : 0 < A.length
        · simp [hA, List.getElem_append_left hA]
        · have hAnil : A = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hAnil]

/-- **Cycle-split lemma**: multiplying `σ` on the right by `swap x y` when `x ≠ y` lie in the
same cycle `P ++ [y] ++ Q ++ [x]` splits it into two disjoint cycles `P ++ [y]` and `Q ++ [x]`. -/
theorem IsCycleList.split_mul_swap [DecidableEq X] {σ : Perm X} {P Q : List X} {x y : X}
    (h : IsCycleList σ (P ++ [y] ++ Q ++ [x])) :
    IsCycleList (σ * Equiv.swap x y) (P ++ [y]) ∧
      IsCycleList (σ * Equiv.swap x y) (Q ++ [x]) := by
  set L := P ++ [y] ++ Q ++ [x]
  have hlen : L.length = P.length + 1 + Q.length + 1 := by simp [L]; omega
  have hnod_split : (P ++ [y]).Nodup ∧ (Q ++ [x]).Nodup ∧
      ∀ a ∈ P ++ [y], ∀ b ∈ Q ++ [x], a ≠ b := by
    have h' : ((P ++ [y]) ++ (Q ++ [x])).Nodup := by simpa [L, List.append_assoc] using h.2.1
    exact List.nodup_append.mp h'
  have hx_not_P : x ∉ P := fun hx ↦ hnod_split.2.2 x (by simp [hx]) x (by simp) rfl
  have hy_not_P : y ∉ P := by
    have := List.nodup_append.mp hnod_split.1
    exact fun hy ↦ this.2.2 y hy y (by simp) rfl
  have hx_not_Q : x ∉ Q := by
    have := List.nodup_append.mp hnod_split.2.1
    exact fun hx ↦ this.2.2 x hx x (by simp) rfl
  have hy_not_Q : y ∉ Q := fun hy ↦ hnod_split.2.2 y (by simp) y (by simp [hy]) rfl
  have hlen' : (P ++ [y] ++ Q ++ [x]).length = P.length + 1 + Q.length + 1 := hlen
  have hσx : σ x = (P ++ [y])[0]'(by simp) := by
    have hstep := h.2.2 (P.length + 1 + Q.length) (by rw [hlen']; omega)
    rw [getElem_append4 (P.length + 1 + Q.length) (by rw [hlen']; omega),
      getElem_append4 ((P.length + 1 + Q.length + 1) % L.length)
        (Nat.mod_lt _ (by rw [hlen]; omega))] at hstep
    have h1 : ¬ (P.length + 1 + Q.length < P.length) := by omega
    have h2 : P.length + 1 + Q.length ≠ P.length := by omega
    have h3 : ¬ (P.length + 1 + Q.length < P.length + 1 + Q.length) := by omega
    have hm : (P.length + 1 + Q.length + 1) % L.length = 0 := by
      rw [show P.length + 1 + Q.length + 1 = L.length by omega, Nat.mod_self]
    simp only [h1, h2, h3, hm, ↓reduceDIte] at hstep
    rw [hstep]
    by_cases hP : 0 < P.length
    · simp [hP, List.getElem_append_left hP]
    · have hPnil : P = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hPnil]
  have hσy : σ y = (Q ++ [x])[0]'(by simp) := by
    have hstep := h.2.2 P.length (by rw [hlen']; omega)
    rw [getElem_append4 P.length (by rw [hlen']; omega),
      getElem_append4 ((P.length + 1) % L.length) (Nat.mod_lt _ (by rw [hlen]; omega))] at hstep
    have hm : (P.length + 1) % L.length = P.length + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : ¬ (P.length < P.length) := by omega
    have h2 : ¬ (P.length + 1 < P.length) := by omega
    have h3 : P.length + 1 ≠ P.length := by omega
    simp only [hm, h1, h2, h3, ↓reduceDIte] at hstep
    rw [hstep]
    by_cases hQ : 0 < Q.length
    · have hlt : P.length + 1 < P.length + 1 + Q.length := by omega
      simp [hlt, List.getElem_append_left hQ]
    · have hQnil : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hQnil]
  constructor
  · refine ⟨by simp, hnod_split.1, fun i hi ↦ ?_⟩
    by_cases hip : i < P.length
    · have hmemP : P[i] ∈ P := List.getElem_mem hip
      have hnex : P[i] ≠ x := fun hx ↦ hx_not_P (hx ▸ hmemP)
      have hney : P[i] ≠ y := fun hy ↦ hy_not_P (hy ▸ hmemP)
      rw [List.getElem_append_left hip, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnex hney]
      have hstep := h.2.2 i (by rw [hlen']; omega)
      rw [getElem_append4 i (by rw [hlen']; omega),
        getElem_append4 ((i + 1) % L.length) (Nat.mod_lt _ (by rw [hlen]; omega))] at hstep
      have hm1 : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (i + 1) % (P ++ [y]).length = i + 1 := Nat.mod_eq_of_lt (by simp at hi ⊢; omega)
      simp only [hip, hm1, ↓reduceDIte] at hstep
      simp only [hstep, hm2]
      by_cases hlt : i + 1 < P.length
      · simp [hlt, List.getElem_append_left hlt]
      · have heq : i + 1 = P.length := by omega
        simp [heq]
    · have hieq : i = P.length := by simp at hi; omega
      subst hieq
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton, Perm.mul_apply, Equiv.swap_apply_right, hσx]
      have hm : (P.length + 1) % (P ++ [y]).length = 0 := by simp
      simp only [hm]
  · refine ⟨by simp, hnod_split.2.1, fun i hi ↦ ?_⟩
    by_cases hiq : i < Q.length
    · have hmemQ : Q[i] ∈ Q := List.getElem_mem hiq
      have hnex : Q[i] ≠ x := fun hx ↦ hx_not_Q (hx ▸ hmemQ)
      have hney : Q[i] ≠ y := fun hy ↦ hy_not_Q (hy ▸ hmemQ)
      rw [List.getElem_append_left hiq, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnex hney]
      have hstep := h.2.2 (P.length + 1 + i) (by rw [hlen']; omega)
      rw [getElem_append4 (P.length + 1 + i) (by rw [hlen']; omega),
        getElem_append4 ((P.length + 1 + i + 1) % L.length)
          (Nat.mod_lt _ (by rw [hlen]; omega))] at hstep
      have hm1 : (P.length + 1 + i + 1) % L.length = P.length + 1 + i + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hm2 : (i + 1) % (Q ++ [x]).length = i + 1 := Nat.mod_eq_of_lt (by simp at hi ⊢; omega)
      have h1 : ¬ (P.length + 1 + i < P.length) := by omega
      have h2 : P.length + 1 + i ≠ P.length := by omega
      have h3 : P.length + 1 + i < P.length + 1 + Q.length := by omega
      have h4 : ¬ (P.length + 1 + i + 1 < P.length) := by omega
      have h5 : P.length + 1 + i + 1 ≠ P.length := by omega
      simp only [hm1, h1, h2, h3, h4, h5, ↓reduceDIte, Nat.add_sub_cancel_left] at hstep
      simp only [hstep, hm2]
      by_cases hlt : i + 1 < Q.length
      · have h6 : P.length + 1 + i + 1 < P.length + 1 + Q.length := by omega
        simp only [h6, ↓reduceDIte, List.getElem_append_left hlt]
        congr 1; omega
      · have heq : i + 1 = Q.length := by omega
        have h6 : ¬ (P.length + 1 + i + 1 < P.length + 1 + Q.length) := by omega
        simp [h6, heq]
    · have hieq : i = Q.length := by simp at hi; omega
      subst hieq
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton, Perm.mul_apply, Equiv.swap_apply_left, hσy]
      have hm : (Q.length + 1) % (Q ++ [x]).length = 0 := by simp
      simp only [hm]

/-- A cycle `L` disjoint from `{x, y}` is completely unaffected by multiplying `σ` by `swap x y`. -/
theorem IsCycleList.mul_swap_of_not_mem [DecidableEq X] {σ : Perm X} {L : List X} {x y : X}
    (hL : IsCycleList σ L) (hx : x ∉ L) (hy : y ∉ L) :
    IsCycleList (σ * Equiv.swap x y) L := by
  refine ⟨hL.1, hL.2.1, fun i hi ↦ ?_⟩
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hnex : L[i] ≠ x := fun h ↦ hx (by rwa [← h])
  have hney : L[i] ≠ y := fun h ↦ hy (by rwa [← h])
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnex hney]
  exact hL.2.2 i hi

end CycleList

/-! ### 2. Unconditional Submap Planarity and Euler-Characteristic Orbit Formula -/

section SubmapPlanarity

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- For any finite type `X` and `IsPlanarMap ρ α`, `dartEulerChar ρ α` equals twice the number
of `⟨ρ, α⟩`-orbits. -/
theorem dartEulerChar_eq_two_mul_orbits_of_isPlanarMap {X : Type*} [Fintype X] {ρ α : Perm X}
    (h : IsPlanarMap ρ α) :
    TauCeti.dartEulerChar ρ α =
      2 * (Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ, α} : Set (Perm X))) X) : ℤ) := by
  rw [TauCeti.dartEulerChar_def]
  have hedge := TauCeti.involutionEdgeCount_add_orbitCount α
  have hpm := h.2
  rw [Nat.card_eq_fintype_card] at hpm
  omega

/-- Any `2`-connected `PlanarMap M` satisfies `IsPlanarMap M.facePerm T.dartSymmPerm`. -/
theorem isPlanarMap_facePerm_dartSymm {M : PlanarMap T} (h2 : T.IsVertexConnected 2) :
    IsPlanarMap M.facePerm T.dartSymmPerm := by
  refine ⟨T.involutive_dartSymmPerm, ?_⟩
  have h1 : TauCeti.orbitCount (T.dartSymmPerm * M.facePerm) = TauCeti.orbitCount M.rot := by
    rw [M.facePerm_def, TauCeti.orbitCount_mul_comm T.dartSymmPerm (M.rot * T.dartSymmPerm)]
    have hsq : T.dartSymmPerm * T.dartSymmPerm = 1 := Equiv.ext T.involutive_dartSymmPerm
    rw [mul_assoc, hsq, mul_one]
  have h2f : TauCeti.orbitCount M.facePerm = TauCeti.orbitCount (T.dartSymmPerm * M.rot) := by
    rw [M.facePerm_def, TauCeti.orbitCount_mul_comm]
  set G := Subgroup.closure ({M.facePerm, T.dartSymmPerm} : Set (Perm T.Dart))
  have hconn : MulAction.IsPretransitive G T.Dart := by
    have hrot : M.rot ∈ G := by
      have hsq : T.dartSymmPerm * T.dartSymmPerm = 1 := Equiv.ext T.involutive_dartSymmPerm
      have : M.facePerm * T.dartSymmPerm = M.rot := by
        rw [M.facePerm_def, mul_assoc, hsq, mul_one]
      rw [← this]
      exact G.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have hsymm : T.dartSymmPerm ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨fun d₁ d₂ ↦ ?_⟩
    obtain ⟨w⟩ := (h2.connected (by decide)).preconnected d₁.fst d₂.fst
    suffices ∀ {u v : V} (p : T.Walk u v) (a b : T.Dart), a.fst = u → b.fst = v →
        ∃ g : G, g • a = b from this w d₁ d₂ rfl rfl
    intro u v p
    induction p with
    | nil =>
      intro a b ha hb
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq a b (ha.trans hb.symm)
      exact ⟨⟨M.rot ^ k, G.zpow_mem hrot k⟩, hk⟩
    | @cons u₁ u₂ v hadj rest ih =>
      intro a b ha hb
      let e : T.Dart := ⟨(u₁, u₂), hadj⟩
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq a e ha
      obtain ⟨g₂, hg₂⟩ := ih e.symm b rfl hb
      refine ⟨g₂ * ⟨T.dartSymmPerm, hsymm⟩ * ⟨M.rot ^ k, G.zpow_mem hrot k⟩, ?_⟩
      change g₂.val (T.dartSymmPerm ((M.rot ^ k) a)) = b
      rw [hk, T.dartSymmPerm_apply]
      exact hg₂
  have hne : Nonempty T.Dart := by
    let _ : Fintype V := Fintype.ofFinite V
    have hcard : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card T).mp h2).1
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    have hv : ∃ w, w ≠ v := by
      by_contra hall; push Not at hall
      have hsub : Subsingleton V := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr hsub.elim
      omega
    obtain ⟨w, hne_wv⟩ := hv
    obtain ⟨p⟩ := (h2.connected (by decide)).preconnected v w
    cases p with
    | nil => exact absurd rfl hne_wv
    | @cons _ u _ hadj _ => exact ⟨⟨(v, u), hadj⟩⟩
  have _ : Nonempty (MulAction.orbitRel.Quotient G T.Dart) :=
    ⟨Quotient.mk (MulAction.orbitRel G T.Dart) (Classical.arbitrary T.Dart)⟩
  have _ : Subsingleton (MulAction.orbitRel.Quotient G T.Dart) := by
    refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ Quotient.sound ?_⟩
    obtain ⟨g, hg⟩ := hconn.exists_smul_eq b a
    exact ⟨g, hg⟩
  have hq : Nat.card (MulAction.orbitRel.Quotient G T.Dart) = 1 := Nat.card_unique
  have heu := M.euler_eq_two
  change TauCeti.orbitCount M.facePerm + TauCeti.orbitCount T.dartSymmPerm +
      TauCeti.orbitCount (T.dartSymmPerm * M.facePerm) =
    Nat.card T.Dart + 2 * Nat.card (MulAction.orbitRel.Quotient G T.Dart)
  rw [h1, h2f, hq]
  omega

/-- Deleting a list of edges from a planar map preserves `IsPlanarMap`. -/
theorem isPlanarMap_delete_list {X : Type*} [Finite X] [DecidableEq X] {ρ α : Perm X}
    (h : IsPlanarMap ρ α) (L : List X) :
    IsPlanarMap ρ (L.foldl TauCeti.deleteInvolution α) := by
  induction L generalizing α with
  | nil => exact h
  | cons x xs ih => exact ih (h.delete x)

/-- Folding `deleteInvolution` over a list `L` on an involution `α` fixes every `d ∈ L` and `α d`,
and agrees with `α` on all elements outside `{d, α d | d ∈ L}`. -/
theorem foldl_deleteInvolution_apply {X : Type*} [DecidableEq X] {α : Perm X}
    (hα : Function.Involutive α) (L : List X) (z : X) :
    L.foldl TauCeti.deleteInvolution α z =
      if z ∈ L ∨ α z ∈ L then z else α z := by
  induction L generalizing α with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hα' : Function.Involutive (TauCeti.deleteInvolution α x) :=
      TauCeti.involutive_deleteInvolution hα x
    rw [ih hα']
    by_cases hzx : z = x ∨ z = α x
    · have hfix : TauCeti.deleteInvolution α x z = z := by
        rcases hzx with rfl | rfl
        · exact TauCeti.deleteInvolution_apply_self α z
        · exact TauCeti.deleteInvolution_apply_partner hα x
      have hcond : (z = x ∨ z ∈ xs) ∨ (α z = x ∨ α z ∈ xs) := by
        rcases hzx with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl (hα x))
      rw [hfix]
      simp only [hcond, ↓reduceIte]
      split_ifs <;> rfl
    · push Not at hzx
      have hne1 : z ≠ x := hzx.1
      have hne2 : z ≠ α x := hzx.2
      have hne3 : α z ≠ x := fun h ↦ hne2 (by rw [← h, hα z])
      have hsame : TauCeti.deleteInvolution α x z = α z :=
        TauCeti.deleteInvolution_apply_of_ne hα hne1 hne2
      simp [hsame, hne1, hne3]

/-- **Unconditional Submap Planarity**: for EVERY face subset `K : Finset (Face M)` of a
`2`-connected `PlanarMap M`, `(faceOn M K, intSwap M K)` satisfies `IsPlanarMap`. -/
theorem isPlanarMap_faceOn_intSwap {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (K : Finset (Face M)) :
    IsPlanarMap (faceOn M K) (intSwap M K) := by
  classical
  set L : List T.Dart := (bdyDarts M K).toList
  set α' : Perm T.Dart := L.foldl TauCeti.deleteInvolution T.dartSymmPerm
  have hPM' : IsPlanarMap M.facePerm α' :=
    isPlanarMap_delete_list (isPlanarMap_facePerm_dartSymm h2) L
  have hα'_apply : ∀ d : T.Dart, α' d =
      if (faceOf M d ∈ K ∧ faceOf M d.symm ∉ K) ∨
         (faceOf M d.symm ∈ K ∧ faceOf M d ∉ K) then d else d.symm := by
    intro d
    rw [foldl_deleteInvolution_apply T.involutive_dartSymmPerm L d]
    simp [L, T.dartSymmPerm_apply, mem_bdyDarts_iff]
  have hρ_inv : ∀ d : T.Dart, M.facePerm d ∈ {d : T.Dart | faceOf M d ∈ K} ↔
      d ∈ {d : T.Dart | faceOf M d ∈ K} := fun d ↦ by
    change faceOf M (M.facePerm d) ∈ K ↔ faceOf M d ∈ K
    rw [faceOf_facePerm]
  have hα_inv : ∀ d : T.Dart, α' d ∈ {d : T.Dart | faceOf M d ∈ K} ↔
      d ∈ {d : T.Dart | faceOf M d ∈ K} := fun d ↦ by
    change faceOf M (α' d) ∈ K ↔ faceOf M d ∈ K
    rw [hα'_apply]
    by_cases h1 : faceOf M d ∈ K <;> by_cases h2' : faceOf M d.symm ∈ K <;> simp [h1, h2']
  have hres := hPM'.restrict {d : T.Dart | faceOf M d ∈ K} hρ_inv hα_inv
  let e : {d : T.Dart // d ∈ {d : T.Dart | faceOf M d ∈ K}} ≃ DartIn M K :=
    { toFun := fun a ↦ ⟨a.val, a.property⟩
      invFun := fun a ↦ ⟨a.val, a.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hres' := hres.permCongr e
  have hρ_eq : e.permCongr (M.facePerm.subtypePerm hρ_inv) = faceOn M K := by
    ext a
    apply Subtype.ext
    exact (faceOn_apply_val M K a).symm
  have hα_eq : e.permCongr (α'.subtypePerm hα_inv) = intSwap M K := by
    ext a
    apply Subtype.ext
    change α' a.val = (intSwap M K a).val
    rw [hα'_apply]
    by_cases h : faceOf M a.val.symm ∈ K
    · simp [h, a.property, intSwap_apply_of_int M K a h]
    · simp [h, a.property, intSwap_apply_of_bdy M K a h]
  rwa [hρ_eq, hα_eq] at hres'

end SubmapPlanarity

/-! ### 3. Boundary Cycle API on a `Disk` -/

section BoundaryCycle

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Every dart in `DartIn M D.faces` whose tail is a boundary vertex lies in the unique boundary
cycle of `psi M D.faces`. -/
theorem Disk.psi_sameCycle_bdy_of_fst_bdyVerts {M : PlanarMap T} (D : Disk M)
    {a : DartIn M D.faces} (ha : a.val.fst ∈ bdyVerts M D.faces)
    {b : DartIn M D.faces} (hb : b.val ∈ bdyDarts M D.faces) :
    (psi M D.faces).SameCycle a b := by
  obtain ⟨db, hdb_bdy, hdb_fst⟩ := (mem_bdyVerts_iff M D.faces a.val.fst).mp ha
  have hsc : M.rot.SameCycle a.val db := M.sameCycle_of_fst_eq a.val db hdb_fst.symm
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  have hex : ∃ k : ℕ, ((psi M D.faces ^ k) a).val ∈ bdyDarts M D.faces := by
    by_contra hno
    push Not at hno
    have hpow : ∀ k : ℕ, ((psi M D.faces ^ k) a).val = (M.rot ^ k) a.val := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
        have hnb := hno k
        have hint : faceOf M ((psi M D.faces ^ k) a).val.symm ∈ D.faces := by
          by_contra hns
          exact hnb ((mem_bdyDarts_iff M D.faces _).mpr ⟨((psi M D.faces ^ k) a).property, hns⟩)
        rw [psi_apply_of_int M D.faces _ hint, ih]
    have := hno n
    rw [hpow n, hn] at this
    exact this hdb_bdy
  obtain ⟨k, hk⟩ := hex
  have hsc1 : (psi M D.faces).SameCycle a ((psi M D.faces ^ k) a) := ⟨(k : ℤ), by simp⟩
  exact hsc1.trans (D.bdy_sameCycle _ b hk hb)

/-- For any boundary dart `d ∈ bdyDarts M D.faces`, its head `d.snd` also lies in
`bdyVerts M D.faces`. -/
theorem Disk.bdy_snd_mem_bdyVerts {M : PlanarMap T} (D : Disk M)
    {d : T.Dart} (hd : d ∈ bdyDarts M D.faces) :
    d.snd ∈ bdyVerts M D.faces := by
  have hd_mem : faceOf M d ∈ D.faces := ((mem_bdyDarts_iff M D.faces d).mp hd).1
  have hd_out : faceOf M d.symm ∉ D.faces := ((mem_bdyDarts_iff M D.faces d).mp hd).2
  set a : DartIn M D.faces := ⟨d, hd_mem⟩
  set a₁ : DartIn M D.faces := psi M D.faces a
  have ha₁_fst : a₁.val.fst = d.snd := by
    have : a₁.val = M.facePerm d := psi_apply_of_bdy M D.faces a hd_out
    rw [this, M.facePerm_fst]
  have hsc_a : (psi M D.faces).SameCycle a a₁ := ⟨1, by simp [a₁]⟩
  have hret : ∃ k : ℕ, ((psi M D.faces ^ k) a₁).val ∈ bdyDarts M D.faces := by
    obtain ⟨m, hm⟩ := hsc_a.symm.exists_nat_pow_eq
    exact ⟨m, hm ▸ hd⟩
  classical
  set k := Nat.find hret
  have hk_bdy : ((psi M D.faces ^ k) a₁).val ∈ bdyDarts M D.faces := Nat.find_spec hret
  have hfst : ∀ j ≤ k, ((psi M D.faces ^ j) a₁).val.fst = d.snd := by
    intro j hj
    induction j with
    | zero => simpa using ha₁_fst
    | succ j ih =>
      have hnb : ((psi M D.faces ^ j) a₁).val ∉ bdyDarts M D.faces := Nat.find_min hret (by omega)
      have hint : faceOf M ((psi M D.faces ^ j) a₁).val.symm ∈ D.faces := by
        by_contra hns
        exact hnb ((mem_bdyDarts_iff M D.faces _).mpr ⟨((psi M D.faces ^ j) a₁).property, hns⟩)
      rw [pow_succ', Perm.mul_apply, psi_apply_of_int M D.faces _ hint, M.rot_fst, ih (by omega)]
  exact (mem_bdyVerts_iff M D.faces d.snd).mpr ⟨((psi M D.faces ^ k) a₁).val, hk_bdy, hfst k le_rfl⟩

/-- Helper: first element of `l.filter p` equals `l[m]` when `m` is the smallest index
satisfying `p l[m]`. -/
private theorem first_filter_eq_getElem {α : Type*} (l : List α) (p : α → Bool) (m : ℕ)
    (hm : m < l.length) (hbef : ∀ r (hr : r < m), p (l[r]'(by omega)) = false)
    (hpm : p l[m] = true) (hne : l.filter p ≠ []) :
    (l.filter p)[0]'(List.length_pos_of_ne_nil hne) = l[m] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons u t ih =>
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at hpm ⊢
      simp [hpm]
    | succ m' =>
      have hpu : p u = false := hbef 0 (Nat.zero_lt_succ m')
      have hfilt : (u :: t).filter p = t.filter p := by simp [hpu]
      have hne' : t.filter p ≠ [] := by rwa [← hfilt]
      have hres := ih m' (by simpa using hm)
        (fun r hr ↦ by simpa using hbef (r + 1) (Nat.succ_lt_succ hr))
        (by simpa using hpm) hne'
      simp only [hfilt]
      exact hres

/-- Filtering the unique boundary `IsCycleList` of `psi M D.faces` to `bdyDarts M D.faces` produces
a nonempty duplicate-free cyclic list of all boundary darts where consecutive darts satisfy
`L[i].snd = L[(i + 1) % L.length].fst`. -/
theorem Disk.exists_bdyCycleList {M : PlanarMap T} (D : Disk M) :
    ∃ L : List T.Dart,
      L ≠ [] ∧ L.Nodup ∧
      (∀ d, d ∈ L ↔ d ∈ bdyDarts M D.faces) ∧
      ∀ (i : ℕ) (hi : i < L.length),
        L[i].snd = (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).fst := by
  classical
  obtain ⟨b₀, hb₀⟩ := D.bdy_nonempty
  set a₀ : DartIn M D.faces := ⟨b₀, ((mem_bdyDarts_iff M D.faces b₀).mp hb₀).1⟩
  obtain ⟨C, hC, ha₀C⟩ := exists_isCycleList (psi M D.faces) a₀
  let dartVal : DartIn M D.faces → T.Dart := fun x ↦ x.val
  let L : List T.Dart := (C.map dartVal).filter (fun d ↦ d ∈ bdyDarts M D.faces)
  have hmemL : ∀ d, d ∈ L ↔ d ∈ bdyDarts M D.faces := by
    intro d
    simp only [L, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h ↦ h.2
    · intro hd
      refine ⟨?_, hd⟩
      rw [List.mem_map]
      refine ⟨⟨d, ((mem_bdyDarts_iff M D.faces d).mp hd).1⟩, ?_, rfl⟩
      exact hC.mem_of_sameCycle ha₀C (D.bdy_sameCycle a₀ _ hb₀ hd)
  have hneL : L ≠ [] := by
    intro h0
    have : b₀ ∈ L := (hmemL b₀).mpr hb₀
    simp [h0] at this
  have hnodL : L.Nodup := List.Nodup.filter _ (hC.2.1.map Subtype.val_injective)
  have hnext : ∀ (idx : ℕ) (hidx : idx < L.length),
      L[idx].snd = (L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega))).fst := by
    intro idx hidx
    set d := L[idx]
    have hd_bdy : d ∈ bdyDarts M D.faces := (hmemL d).mp (List.getElem_mem hidx)
    set d' := L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega))
    set a : DartIn M D.faces := ⟨d, ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).1⟩
    have haC : a ∈ C := hC.mem_of_sameCycle ha₀C (D.bdy_sameCycle a₀ a hb₀ hd_bdy)
    obtain ⟨pa, hpa, hCpa⟩ := List.getElem_of_mem haC
    have hgap : ∀ (k : ℕ), 0 < k →
        (∀ j, 0 < j → j < k →
          (C[(pa + j) % C.length]'(Nat.mod_lt _ (by omega))).val ∉ bdyDarts M D.faces) →
        (C[(pa + k) % C.length]'(Nat.mod_lt _ (by omega))).val ∈ bdyDarts M D.faces →
        (C[(pa + k) % C.length]'(Nat.mod_lt _ (by omega))).val = d' := by
      intro k hk_pos hmid hk_bdy
      have hsplit : C = C.take pa ++ [a] ++ C.drop (pa + 1) := by
        have h1 := List.take_append_drop pa C
        have h2 : C.drop pa = C[pa] :: C.drop (pa + 1) := List.drop_eq_getElem_cons hpa
        rw [h2, hCpa] at h1
        simpa [List.append_assoc] using h1.symm
      set pref := (C.take pa).map dartVal |>.filter (fun x ↦ x ∈ bdyDarts M D.faces)
      set suff := (C.drop (pa + 1)).map dartVal |>.filter (fun x ↦ x ∈ bdyDarts M D.faces)
      have hfilt_a : ([a].map dartVal).filter (fun x ↦ x ∈ bdyDarts M D.faces) = [d] := by
        have h1 : [a].map dartVal = [d] := rfl
        rw [h1, List.filter_cons, List.filter_nil, decide_eq_true hd_bdy]
        rfl
      have hL_eq : L = pref ++ [d] ++ suff := by
        simp only [L, pref, suff]
        conv_lhs => rw [hsplit]
        rw [List.map_append, List.map_append, List.filter_append, List.filter_append, hfilt_a]
      have hidx_eq : idx = pref.length := by
        have hget : L[pref.length]'(by rw [hL_eq]; simp) = d := by
          simp only [hL_eq, List.append_assoc]
          rw [List.getElem_append_right (le_refl _)]
          simp
        have hnod_inj := List.nodup_iff_injective_getElem.mp hnodL
        have hfin : (⟨idx, hidx⟩ : Fin L.length) = ⟨pref.length, by rw [hL_eq]; simp⟩ :=
          hnod_inj (show L[idx] = L[pref.length]'(by rw [hL_eq]; simp) from hget.symm)
        exact congrArg Fin.val hfin
      have hd'_eq : d' = (suff ++ pref ++ [d])[0]'(by simp) := by
        change L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = _
        by_cases hsuff : suff = []
        · have hlenL : L.length = pref.length + 1 := by simp [hL_eq, hsuff]
          have hmod : (idx + 1) % L.length = 0 := by rw [hidx_eq, ← hlenL, Nat.mod_self]
          have hstep : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
            congr 1
          rw [hstep]
          simp only [hL_eq, hsuff, List.append_nil, List.nil_append]
        · have hpos : 0 < suff.length := List.length_pos_of_ne_nil hsuff
          have hlt : idx + 1 < L.length := by rw [hidx_eq, hL_eq]; simp; omega
          have hmod : (idx + 1) % L.length = idx + 1 := Nat.mod_eq_of_lt hlt
          have hstep : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[idx + 1]'hlt := by
            congr 1
          rw [hstep]
          simp only [hL_eq, hidx_eq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp)]
          rw [List.getElem_append_left hpos]
          congr 1; simp
      set M_rot := C.drop (pa + 1) ++ C.take pa ++ [a]
      have hMlen : M_rot.length = C.length := by
        simp only [M_rot, List.length_append, List.length_drop, List.length_take,
          List.length_singleton]
        omega
      have hMget : ∀ (j : ℕ) (_ : 0 < j) (_ : j ≤ C.length),
          M_rot[j - 1]'(by rw [hMlen]; omega) =
            C[(pa + j) % C.length]'(Nat.mod_lt _ (by omega)) := by
        intro j hj1 hj2
        by_cases hlt : pa + j < C.length
        · have hmod : (pa + j) % C.length = pa + j := Nat.mod_eq_of_lt hlt
          have hjdrop : j - 1 < (C.drop (pa + 1)).length := by simp; omega
          simp only [hmod, M_rot, List.append_assoc]
          rw [List.getElem_append_left hjdrop, List.getElem_drop]
          congr 1; omega
        · by_cases hlt2 : j < C.length
          · have hmod : (pa + j) % C.length = pa + j - C.length := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : C.length ≤ pa + j)]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod, M_rot, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega)]
            have hjtake : j - 1 - (C.drop (pa + 1)).length < (C.take pa).length := by
              simp only [List.length_drop, List.length_take]; omega
            rw [List.getElem_append_left hjtake, List.getElem_take]
            congr 1; simp only [List.length_drop]; omega
          · have hjeq : j = C.length := by omega
            subst hjeq
            have hmod : (pa + C.length) % C.length = pa := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hpa]
            simp only [hmod, hCpa, M_rot, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
      have hk_le : k ≤ C.length := by
        by_contra hgt
        push Not at hgt
        have hmod : (pa + C.length) % C.length = pa := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hpa]
        have hC_bdy : (C[(pa + C.length) % C.length]'(Nat.mod_lt _ (by omega))).val ∈
            bdyDarts M D.faces := by
          simp only [hmod, hCpa]; exact hd_bdy
        exact hmid C.length (by omega) hgt hC_bdy
      have hfilt_eq : (M_rot.map dartVal).filter (fun x ↦ x ∈ bdyDarts M D.faces) =
          suff ++ pref ++ [d] := by
        simp only [M_rot, suff, pref]
        rw [List.map_append, List.map_append, List.filter_append, List.filter_append, hfilt_a]
      have hres := first_filter_eq_getElem (M_rot.map dartVal)
        (fun x ↦ decide (x ∈ bdyDarts M D.faces))
        (k - 1) (by rw [List.length_map, hMlen]; omega)
        (fun r hr ↦ by
          rw [List.getElem_map]
          simp only [decide_eq_false_iff_not, dartVal]
          have hMg := hMget (r + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hMg
          rw [hMg]
          exact hmid (r + 1) (by omega) (by omega))
        (by
          rw [List.getElem_map]
          simp only [decide_eq_true_eq, dartVal]
          rw [hMget k hk_pos hk_le]
          exact hk_bdy)
        (by rw [hfilt_eq]; simp)
      have hhd_eq : ((M_rot.map dartVal).filter (fun x ↦ decide (x ∈ bdyDarts M D.faces)))[0]'(
          List.length_pos_of_ne_nil (by rw [hfilt_eq]; simp)) =
          (suff ++ pref ++ [d])[0]'(by simp) := by
        simp only [hfilt_eq]
      rw [hd'_eq, ← hhd_eq, hres, List.getElem_map, hMget k hk_pos hk_le]
    have hex_k : ∃ k : ℕ, 0 < k ∧
        (C[(pa + k) % C.length]'(Nat.mod_lt _ (by omega))).val ∈ bdyDarts M D.faces := by
      refine ⟨C.length, by omega, ?_⟩
      have hmod : (pa + C.length) % C.length = pa := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hpa]
      simp only [hmod, hCpa]
      exact hd_bdy
    set k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hmid : ∀ j, 0 < j → j < k →
        (C[(pa + j) % C.length]'(Nat.mod_lt _ (by omega))).val ∉ bdyDarts M D.faces :=
      fun j hj1 hj2 hb ↦ Nat.find_min hex_k hj2 ⟨hj1, hb⟩
    have hd'_val := hgap k hk_spec.1 hmid hk_spec.2
    have hfst : ∀ j, 1 ≤ j → j ≤ k →
        (C[(pa + j) % C.length]'(Nat.mod_lt _ (by omega))).val.fst = d.snd := by
      intro j hj1 hj2
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0
          have hstep := hC.2.2 pa hpa
          rw [hCpa] at hstep
          rw [← hstep, psi_apply_of_bdy M D.faces a ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2]
          exact M.facePerm_fst d
        · have hjpos : 0 < j := by omega
          have hnb := hmid j hjpos (by omega)
          set aj := C[(pa + j) % C.length]'(Nat.mod_lt _ (by omega))
          have hstep := hC.2.2 ((pa + j) % C.length) (Nat.mod_lt _ (by omega))
          have hidx_eq' : ((pa + j) % C.length + 1) % C.length = (pa + (j + 1)) % C.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hstep' : psi M D.faces aj =
              C[(pa + (j + 1)) % C.length]'(Nat.mod_lt _ (by omega)) := by
            simpa [aj, hidx_eq'] using hstep
          have hint : faceOf M aj.val.symm ∈ D.faces := by
            by_contra hns
            exact hnb ((mem_bdyDarts_iff M D.faces aj.val).mpr ⟨aj.property, hns⟩)
          rw [← hstep', psi_apply_of_int M D.faces aj hint, M.rot_fst]
          exact ih (by omega) (by omega)
    rw [← hd'_val]
    exact (hfst k (by omega) le_rfl).symm
  exact ⟨L, hneL, hnodL, hmemL, hnext⟩

end BoundaryCycle

end PaperLib.ProductStructure
