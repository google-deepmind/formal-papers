/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.LeastAction
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Unsigned Chip-Firing Dynamics, Reachability, and Isomorphism Equivariance

This module develops unsigned chip-firing dynamics on `V → ℕ`, sequential prefix legality,
nonempty reachability, and graph-isomorphism equivariance on finite simple graphs
`G : SimpleGraph V`, building directly on `SimpleGraph.chipFire`, `SimpleGraph.firingVector`, and
`SimpleGraph.IsLegalLendingSeq` from `PaperLib.Combinatorics.ChipFiring` (cf. Björner, Lovász,
and Shor, *Chip-firing games on graphs*, European J. Combin. 12 (1991), 283–291; Klivans, *The
Mathematics of Chip-Firing*, CRC Press, 2018):

1. **Sequential Laplacian firing updates (`SimpleGraph.fireSeqInt`)**: for a vertex word
   `Φ : List V` and `c : V → ℤ`, `G.fireSeqInt Φ c = G.chipFire c (firingVector Φ)` applies the
   integer Laplacian action along `firingVector Φ`, depending only on vertex multiplicities
   (`fireSeqInt_eq_of_count_eq`, `fireSeqInt_eq_of_perm`), conserving total chip count
   (`sum_fireSeqInt_eq`), and fixing `c` whenever every vertex fires uniformly once
   (`fireSeqInt_eq_self_of_count_eq_one`).
2. **Unsigned single-step and sequential legal firings (`SimpleGraph.fire`,
   `SimpleGraph.IsLegalFiring`, `SimpleGraph.fireSeq`, `SimpleGraph.IsLegalFiringSeq`)**: firing
   `v` from `c : V → ℕ` sends `v` to `c v - G.degree v` and adds `1` to each neighbor of `v`. Under
   `G.IsLegalFiring c v` (`G.degree v ≤ c v`), coercion to `V → ℤ` agrees with `G.chipFire` and
   `G.fireSeqInt [v]` (`coe_fire_eq_chipFire`, `coe_fire_eq_fireSeqInt`). Sequential legality
   `G.IsLegalFiringSeq c Φ` coincides with `G.IsLegalLendingSeq`
   (`isLegalFiringSeq_iff_isLegalLendingSeq`) and admits the prefix criterion
   `isLegalFiringSeq_iff_forall_take`.
3. **Nonempty reachability and isomorphism equivariance (`SimpleGraph.reachableConfigs`,
   `SimpleGraph.Iso.mem_reachableConfigs_iff`)**: `G.reachableConfigs c` collects chip
   configurations reachable from `c` via nonempty legal firing sequences, conserving total chip sum
   (`sum_eq_of_mem_reachableConfigs`), closed under composition (`mem_reachableConfigs_trans`), and
   equivariant under graph isomorphisms (`Iso.isLegalFiring_iff`, `Iso.fire_comp`,
   `Iso.fireSeq_comp`, `Iso.isLegalFiringSeq_iff`, `Iso.mem_reachableConfigs_iff`).
4. **Concrete witnesses**: on `pathGraph 2`, firing vertex `0` from `![2, 0]` legally reaches
   `![1, 1]` (`fire_pathGraph_two_mem_reachableConfigs`), whereas the zero configuration `0` admits
   no nonempty legal firing sequences (`reachableConfigs_pathGraph_two_zero_eq_empty`).

## Main declarations

- `SimpleGraph.firingVector_eq_sum_single`
- `SimpleGraph.fireSeqInt`, `SimpleGraph.fireSeqInt_def`, `SimpleGraph.fireSeqInt_eq_chipFire`,
  `SimpleGraph.fireSeqInt_nil`, `SimpleGraph.fireSeqInt_single_self`,
  `SimpleGraph.fireSeqInt_single_of_adj`, `SimpleGraph.fireSeqInt_single_of_ne_not_adj`,
  `SimpleGraph.fireSeqInt_cons`, `SimpleGraph.fireSeqInt_append`, `SimpleGraph.fireSeqInt_add`,
  `SimpleGraph.sum_fireSeqInt_eq`, `SimpleGraph.fireSeqInt_eq_of_count_eq`,
  `SimpleGraph.fireSeqInt_eq_of_perm`, `SimpleGraph.fireSeqInt_eq_self_of_count_eq_one`
- `SimpleGraph.fire`, `SimpleGraph.fire_def`, `SimpleGraph.fire_apply_self`,
  `SimpleGraph.fire_apply_of_adj`, `SimpleGraph.fire_apply_of_ne_not_adj`,
  `SimpleGraph.coe_fire_eq_chipFire`, `SimpleGraph.coe_fire_eq_fireSeqInt`,
  `SimpleGraph.sum_fire_eq`
- `SimpleGraph.IsLegalFiring`, `SimpleGraph.isLegalFiring_def`, `SimpleGraph.isLegalFiring_iff`,
  `SimpleGraph.isLegalFiring_iff_fireSeqInt_nonneg`, `SimpleGraph.IsLegalFiring.mono`
- `SimpleGraph.fireSeq`, `SimpleGraph.fireSeq_nil`, `SimpleGraph.fireSeq_cons`,
  `SimpleGraph.fireSeq_append`
- `SimpleGraph.IsLegalFiringSeq`, `SimpleGraph.isLegalFiringSeq_nil`,
  `SimpleGraph.isLegalFiringSeq_cons`, `SimpleGraph.isLegalFiringSeq_append`,
  `SimpleGraph.isLegalFiringSeq_iff_isLegalLendingSeq`,
  `SimpleGraph.IsLegalFiringSeq.coe_fireSeq_eq_chipFire`,
  `SimpleGraph.IsLegalFiringSeq.coe_fireSeq_eq_fireSeqInt`,
  `SimpleGraph.IsLegalFiringSeq.sum_fireSeq_eq`, `SimpleGraph.IsLegalFiringSeq.take`,
  `SimpleGraph.IsLegalFiringSeq.drop`, `SimpleGraph.isLegalFiringSeq_iff_forall_take`
- `SimpleGraph.reachableConfigs`, `SimpleGraph.reachableConfigs_def`,
  `SimpleGraph.mem_reachableConfigs_iff`, `SimpleGraph.sum_eq_of_mem_reachableConfigs`,
  `SimpleGraph.mem_reachableConfigs_trans`, `SimpleGraph.fire_mem_reachableConfigs`
- `SimpleGraph.Iso.isLegalFiring_iff`, `SimpleGraph.Iso.fire_comp`,
  `SimpleGraph.Iso.fireSeq_comp`, `SimpleGraph.Iso.isLegalFiringSeq_iff`,
  `SimpleGraph.Iso.mem_reachableConfigs_iff`
- `SimpleGraph.fire_pathGraph_two_mem_reachableConfigs`,
  `SimpleGraph.reachableConfigs_pathGraph_two_zero_eq_empty`

## References

* Benjamin Lyons, McCabe Olsen, *Self-Reachable Chip Configurations on Trees*, arXiv:2409.00763
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Sequential Integer Laplacian Firing Dynamics -/

section FireSeqInt

variable {V : Type*} [DecidableEq V]

/-- The firing vector of a list `Φ` equals the sum of unit basis vectors along `Φ`. -/
theorem firingVector_eq_sum_single (Φ : List V) :
    firingVector Φ = (Φ.map fun v ↦ Pi.single v (1 : ℤ)).sum := by
  induction Φ with
  | nil => simp
  | cons v rest ih => simp [ih]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signed configuration obtained from `c : V → ℤ` by applying `G.chipFire` along
`firingVector Φ`, i.e., `c - Matrix.mulVec (G.lapMatrix ℤ) (firingVector Φ)`. -/
def fireSeqInt (Φ : List V) (c : V → ℤ) : V → ℤ :=
  G.chipFire c (firingVector Φ)

/-- Definitional unfolding of `SimpleGraph.fireSeqInt` via `G.lapMatrix ℤ`. -/
theorem fireSeqInt_def (Φ : List V) (c : V → ℤ) :
    G.fireSeqInt Φ c = c - Matrix.mulVec (G.lapMatrix ℤ) (firingVector Φ) := rfl

/-- Agreement between `SimpleGraph.fireSeqInt` and `SimpleGraph.chipFire`. -/
theorem fireSeqInt_eq_chipFire (Φ : List V) (c : V → ℤ) :
    G.fireSeqInt Φ c = G.chipFire c (firingVector Φ) := rfl

@[simp]
theorem fireSeqInt_nil (c : V → ℤ) :
    G.fireSeqInt [] c = c := by
  simp [fireSeqInt_eq_chipFire]

/-- Firing a single vertex `v` in `fireSeqInt` subtracts `G.degree v` at `v`. -/
theorem fireSeqInt_single_self (v : V) (c : V → ℤ) :
    G.fireSeqInt [v] c v = c v - (G.degree v : ℤ) := by
  have h1 : firingVector [v] = Pi.single v (1 : ℤ) := by simp
  rw [fireSeqInt_eq_chipFire, h1, G.chipFire_single_apply]
  simp

variable {G} in
/-- Firing a single vertex `v` in `fireSeqInt` adds `1` at every neighbor `w` of `v`. -/
theorem fireSeqInt_single_of_adj {v w : V} (hadj : G.Adj v w) (c : V → ℤ) :
    G.fireSeqInt [v] c w = c w + 1 := by
  have h1 : firingVector [v] = Pi.single v (1 : ℤ) := by simp
  rw [fireSeqInt_eq_chipFire, h1, G.chipFire_single_apply]
  simp [hadj.ne.symm, hadj]

variable {G} in
/-- Firing a single vertex `v` in `fireSeqInt` leaves unchanged any vertex `w ≠ v` not adjacent to
`v`. -/
theorem fireSeqInt_single_of_ne_not_adj {v w : V} (hne : w ≠ v) (hnadj : ¬G.Adj v w)
    (c : V → ℤ) :
    G.fireSeqInt [v] c w = c w := by
  have h1 : firingVector [v] = Pi.single v (1 : ℤ) := by simp
  rw [fireSeqInt_eq_chipFire, h1, G.chipFire_single_apply]
  simp [hne, hnadj]

/-- Prepending `v` to a firing sequence in `fireSeqInt` performs `fireSeqInt [v]` followed by
`fireSeqInt Φ`. -/
theorem fireSeqInt_cons (v : V) (Φ : List V) (c : V → ℤ) :
    G.fireSeqInt (v :: Φ) c = G.fireSeqInt Φ (G.fireSeqInt [v] c) := by
  simp [fireSeqInt_eq_chipFire]

/-- Concatenating two firing sequences in `fireSeqInt` composes their signed updates in order. -/
theorem fireSeqInt_append (Φ Ψ : List V) (c : V → ℤ) :
    G.fireSeqInt (Φ ++ Ψ) c = G.fireSeqInt Ψ (G.fireSeqInt Φ c) := by
  simp [fireSeqInt_eq_chipFire]

/-- Adding an offset configuration commutes with `fireSeqInt`. -/
theorem fireSeqInt_add (Φ : List V) (c d : V → ℤ) :
    G.fireSeqInt Φ (c + d) = G.fireSeqInt Φ c + d := by
  ext w
  rw [fireSeqInt_def, fireSeqInt_def, Pi.add_apply, Pi.sub_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- Integer Laplacian firing preserves the total signed sum of chips across `V`. -/
theorem sum_fireSeqInt_eq (Φ : List V) (c : V → ℤ) :
    ∑ v, G.fireSeqInt Φ c v = ∑ v, c v :=
  G.sum_chipFire c (firingVector Φ)

variable {G} in
/-- `fireSeqInt` depends on the firing sequence only through its vertex multiplicities. -/
theorem fireSeqInt_eq_of_count_eq {Φ Ψ : List V} (h : ∀ v, Φ.count v = Ψ.count v)
    (c : V → ℤ) :
    G.fireSeqInt Φ c = G.fireSeqInt Ψ c := by
  have hf : firingVector Φ = firingVector Ψ := by
    ext v
    simp [h v]
  rw [fireSeqInt_eq_chipFire, fireSeqInt_eq_chipFire, hf]

variable {G} in
/-- Permuting a firing sequence leaves `fireSeqInt` unchanged. -/
theorem fireSeqInt_eq_of_perm {Φ Ψ : List V} (h : Φ.Perm Ψ) (c : V → ℤ) :
    G.fireSeqInt Φ c = G.fireSeqInt Ψ c :=
  G.fireSeqInt_eq_of_count_eq h.count_eq c

variable {G} in
/-- If every vertex of `G` occurs with multiplicity `1` in `Φ`, then `fireSeqInt Φ` fixes every
signed configuration `c`. -/
theorem fireSeqInt_eq_self_of_count_eq_one {Φ : List V} (h : ∀ v, Φ.count v = 1)
    (c : V → ℤ) :
    G.fireSeqInt Φ c = c := by
  have hf : firingVector Φ = fun _ ↦ 1 := by
    ext v
    simp [h v]
  rw [fireSeqInt_eq_chipFire, hf, ← zero_add (fun _ : V ↦ (1 : ℤ)), G.chipFire_add_const,
    G.chipFire_zero]

end FireSeqInt

/-! ### 2. Single-Step and Sequential Chip Firing on `V → ℕ` -/

section Fire

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Firing a vertex `v` in a chip configuration `c : V → ℕ` sends `G.degree v` chips from `v`,
one to each neighbor of `v` (with natural-number truncated subtraction at `v` when unguarded). -/
def fire (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (v : V) : V → ℕ :=
  fun w ↦ if w = v then c v - G.degree v else if G.Adj v w then c w + 1 else c w

/-- Definitional unfolding of `SimpleGraph.fire`. -/
theorem fire_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (v : V) :
    G.fire c v =
      fun w ↦ if w = v then c v - G.degree v else if G.Adj v w then c w + 1 else c w := rfl

@[simp]
theorem fire_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (v : V) :
    G.fire c v v = c v - G.degree v := by
  simp [fire]

/-- Firing `v` increases the chip count at every neighbor `w` of `v` by `1`. -/
theorem fire_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (c : V → ℕ) {v w : V}
    (hadj : G.Adj v w) :
    G.fire c v w = c w + 1 := by
  simp [fire, hadj.ne.symm, hadj]

/-- Firing `v` leaves unchanged the chip count at any vertex `w ≠ v` not adjacent to `v`. -/
theorem fire_apply_of_ne_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] (c : V → ℕ) {v w : V}
    (hne : w ≠ v) (hnadj : ¬G.Adj v w) :
    G.fire c v w = c w := by
  simp [fire, hne, hnadj]

/-- Under `G.degree v ≤ c v`, coercing `G.fire c v` to `V → ℤ` coincides with `G.fireSeqInt [v]`. -/
theorem coe_fire_eq_fireSeqInt {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ} {v : V}
    (h : G.degree v ≤ c v) :
    (fun w ↦ (G.fire c v w : ℤ)) = G.fireSeqInt [v] (fun w ↦ (c w : ℤ)) := by
  ext w
  by_cases hw : w = v
  · subst hw
    rw [fire_apply_self, fireSeqInt_single_self, Nat.cast_sub h]
  · by_cases hadj : G.Adj v w
    · rw [G.fire_apply_of_adj c hadj, G.fireSeqInt_single_of_adj hadj, Nat.cast_add, Nat.cast_one]
    · rw [G.fire_apply_of_ne_not_adj c hw hadj, G.fireSeqInt_single_of_ne_not_adj hw hadj]

/-- Under `G.degree v ≤ c v`, coercing `G.fire c v` to `V → ℤ` coincides with
`G.chipFire (fun w ↦ (c w : ℤ)) (Pi.single v 1)`. -/
theorem coe_fire_eq_chipFire {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ} {v : V}
    (h : G.degree v ≤ c v) :
    (fun w ↦ (G.fire c v w : ℤ)) = G.chipFire (fun w ↦ (c w : ℤ)) (Pi.single v 1) := by
  have h1 : firingVector [v] = Pi.single v (1 : ℤ) := by simp
  rw [G.coe_fire_eq_fireSeqInt h, G.fireSeqInt_eq_chipFire, h1]

/-- Under `G.degree v ≤ c v`, firing `v` preserves the total number of chips across `V`. -/
theorem sum_fire_eq {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ} {v : V}
    (h : G.degree v ≤ c v) :
    ∑ w, G.fire c v w = ∑ w, c w := by
  have hcast : (∑ w, (G.fire c v w : ℤ)) = ∑ w, (c w : ℤ) := by
    have hfun := congr_arg (fun f : V → ℤ ↦ ∑ w, f w) (G.coe_fire_eq_fireSeqInt h)
    exact hfun.trans (G.sum_fireSeqInt_eq [v] fun w ↦ (c w : ℤ))
  exact_mod_cast hcast

/-- Sequential chip firing along a vertex list `Φ : List V`, applying `G.fire` from left to
right. -/
def fireSeq (G : SimpleGraph V) [DecidableRel G.Adj] : List V → (V → ℕ) → (V → ℕ)
  | [], c => c
  | v :: rest, c => fireSeq G rest (G.fire c v)

@[simp]
theorem fireSeq_nil (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) :
    G.fireSeq [] c = c := rfl

@[simp]
theorem fireSeq_cons (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (rest : List V)
    (c : V → ℕ) :
    G.fireSeq (v :: rest) c = G.fireSeq rest (G.fire c v) := rfl

@[simp]
theorem fireSeq_append (G : SimpleGraph V) [DecidableRel G.Adj] (Φ Ψ : List V) (c : V → ℕ) :
    G.fireSeq (Φ ++ Ψ) c = G.fireSeq Ψ (G.fireSeq Φ c) := by
  induction Φ generalizing c with
  | nil => rfl
  | cons v rest ih => exact ih (G.fire c v)

end Fire

section IsLegalFiring

variable {V : Type*} [Fintype V]

/-- Firing vertex `v` from configuration `c : V → ℕ` is *legal* if `v` holds at least `G.degree v`
chips. -/
def IsLegalFiring (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (v : V) : Prop :=
  G.degree v ≤ c v

/-- Definitional characterization of `SimpleGraph.IsLegalFiring`. -/
theorem isLegalFiring_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (v : V) :
    G.IsLegalFiring c v ↔ G.degree v ≤ c v := Iff.rfl

@[simp, grind =]
theorem isLegalFiring_iff (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℕ} {v : V} :
    G.IsLegalFiring c v ↔ G.degree v ≤ c v := Iff.rfl

/-- Single-step firing legality is decidable whenever `G.Adj` is decidable. -/
instance instDecidableIsLegalFiring (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ)
    (v : V) : Decidable (G.IsLegalFiring c v) :=
  inferInstanceAs (Decidable (G.degree v ≤ c v))

/-- Firing `v` is legal from `c` if and only if the integer Laplacian update `fireSeqInt [v]` is
entrywise nonnegative. -/
theorem isLegalFiring_iff_fireSeqInt_nonneg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : V → ℕ} {v : V} :
    G.IsLegalFiring c v ↔ ∀ w, 0 ≤ G.fireSeqInt [v] (fun u ↦ (c u : ℤ)) w := by
  rw [isLegalFiring_iff]
  constructor
  · intro h w
    rw [← G.coe_fire_eq_fireSeqInt h]
    exact Nat.cast_nonneg _
  · intro h
    have hv := h v
    rw [G.fireSeqInt_single_self] at hv
    omega

/-- Pointwise dominance of chip configurations preserves legality of firing `v`. -/
theorem IsLegalFiring.mono {G : SimpleGraph V} [DecidableRel G.Adj] {c d : V → ℕ} {v : V}
    (h : G.IsLegalFiring c v) (hcd : ∀ w, c w ≤ d w) :
    G.IsLegalFiring d v :=
  le_trans h (hcd v)

end IsLegalFiring

section IsLegalFiringSeq

variable {V : Type*} [Fintype V]

/-- Sequential legality of a firing list `Φ : List V` starting from `c : V → ℕ`: each step fires a
vertex holding at least its degree in the current configuration. -/
def IsLegalFiringSeq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) :
    List V → Prop
  | [] => True
  | v :: rest => G.IsLegalFiring c v ∧ IsLegalFiringSeq G (G.fire c v) rest

@[simp]
theorem isLegalFiringSeq_nil [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) :
    G.IsLegalFiringSeq c [] := trivial

@[simp]
theorem isLegalFiringSeq_cons [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (v : V) (rest : List V) :
    G.IsLegalFiringSeq c (v :: rest) ↔
      G.IsLegalFiring c v ∧ G.IsLegalFiringSeq (G.fire c v) rest := Iff.rfl

@[simp]
theorem isLegalFiringSeq_append [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (Φ Ψ : List V) :
    G.IsLegalFiringSeq c (Φ ++ Ψ) ↔
      G.IsLegalFiringSeq c Φ ∧ G.IsLegalFiringSeq (G.fireSeq Φ c) Ψ := by
  induction Φ generalizing c with
  | nil => simp
  | cons v rest ih =>
    rw [List.cons_append, isLegalFiringSeq_cons, isLegalFiringSeq_cons, fireSeq_cons, ih,
      and_assoc]

/-- Sequential unsigned legality `G.IsLegalFiringSeq c Φ` coincides with signed lending legality
`G.IsLegalLendingSeq (fun w ↦ (c w : ℤ)) Φ`. -/
theorem isLegalFiringSeq_iff_isLegalLendingSeq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℕ) (Φ : List V) :
    G.IsLegalFiringSeq c Φ ↔ G.IsLegalLendingSeq (fun w ↦ (c w : ℤ)) Φ := by
  induction Φ generalizing c with
  | nil => simp
  | cons v rest ih =>
    rw [isLegalFiringSeq_cons, G.isLegalLendingSeq_cons]
    refine ⟨fun ⟨hv, hrest⟩ ↦ ⟨Nat.cast_le.mpr hv, ?_⟩, fun ⟨hv, hrest⟩ ↦ ?_⟩
    · rwa [← G.coe_fire_eq_chipFire hv, ← ih]
    · have hv' : G.degree v ≤ c v := Nat.cast_le.mp hv
      exact ⟨hv', (ih _).mpr (G.coe_fire_eq_chipFire hv' ▸ hrest)⟩

/-- Along any legal firing sequence `Φ`, coercing `G.fireSeq Φ c` to `V → ℤ` coincides with the
integer Laplacian update `G.fireSeqInt Φ`. -/
theorem IsLegalFiringSeq.coe_fireSeq_eq_fireSeqInt [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℕ} {Φ : List V} (h : G.IsLegalFiringSeq c Φ) :
    (fun w ↦ (G.fireSeq Φ c w : ℤ)) = G.fireSeqInt Φ (fun w ↦ (c w : ℤ)) := by
  induction Φ generalizing c with
  | nil => simp
  | cons v rest ih =>
    rw [isLegalFiringSeq_cons] at h
    rw [fireSeq_cons, ih h.2, G.coe_fire_eq_fireSeqInt h.1, ← G.fireSeqInt_cons]

/-- Along any legal firing sequence `Φ`, coercing `G.fireSeq Φ c` to `V → ℤ` coincides with
`G.chipFire (fun w ↦ (c w : ℤ)) (firingVector Φ)`. -/
theorem IsLegalFiringSeq.coe_fireSeq_eq_chipFire [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℕ} {Φ : List V} (h : G.IsLegalFiringSeq c Φ) :
    (fun w ↦ (G.fireSeq Φ c w : ℤ)) = G.chipFire (fun w ↦ (c w : ℤ)) (firingVector Φ) :=
  h.coe_fireSeq_eq_fireSeqInt

/-- Legal sequential chip firing preserves the total number of chips across `V`. -/
theorem IsLegalFiringSeq.sum_fireSeq_eq [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℕ} {Φ : List V} (h : G.IsLegalFiringSeq c Φ) :
    ∑ w, G.fireSeq Φ c w = ∑ w, c w := by
  have hcast : (∑ w, (G.fireSeq Φ c w : ℤ)) = ∑ w, (c w : ℤ) := by
    have hfun := congr_arg (fun f : V → ℤ ↦ ∑ w, f w) h.coe_fireSeq_eq_fireSeqInt
    exact hfun.trans (G.sum_fireSeqInt_eq Φ fun w ↦ (c w : ℤ))
  exact_mod_cast hcast

/-- Every prefix of a legal firing sequence is legal. -/
theorem IsLegalFiringSeq.take [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → ℕ} {Φ : List V} (h : G.IsLegalFiringSeq c Φ) (i : ℕ) :
    G.IsLegalFiringSeq c (Φ.take i) := by
  rw [← List.take_append_drop i Φ, isLegalFiringSeq_append] at h
  exact h.1

/-- After legally executing `Φ.take i`, the remaining suffix `Φ.drop i` is legal from
`G.fireSeq (Φ.take i) c`. -/
theorem IsLegalFiringSeq.drop [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → ℕ} {Φ : List V} (h : G.IsLegalFiringSeq c Φ) (i : ℕ) :
    G.IsLegalFiringSeq (G.fireSeq (Φ.take i) c) (Φ.drop i) := by
  rw [← List.take_append_drop i Φ, isLegalFiringSeq_append] at h
  exact h.2

/-- A firing sequence `Φ` is legal from `c` if and only if every proper prefix `Φ.take i`
(`i < Φ.length`) leaves enough chips at `Φ[i]` in the integer Laplacian state to fire `Φ[i]`. -/
theorem isLegalFiringSeq_iff_forall_take [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (Φ : List V) :
    G.IsLegalFiringSeq c Φ ↔
      ∀ (i : ℕ) (hi : i < Φ.length),
        (G.degree Φ[i] : ℤ) ≤ G.fireSeqInt (Φ.take i) (fun w ↦ (c w : ℤ)) Φ[i] := by
  induction Φ generalizing c with
  | nil => simp
  | cons v rest ih =>
    rw [isLegalFiringSeq_cons, ih]
    constructor
    · rintro ⟨hv, hrest⟩ i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_zero, fireSeqInt_nil]
        exact_mod_cast hv
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        rw [List.getElem_cons_succ, List.take_succ_cons, G.fireSeqInt_cons,
          ← G.coe_fire_eq_fireSeqInt hv]
        exact hrest j hi
    · intro hall
      have hv : G.IsLegalFiring c v := by
        have h0 := hall 0 (Nat.zero_lt_succ rest.length)
        rw [List.getElem_cons_zero, List.take_zero, fireSeqInt_nil] at h0
        exact_mod_cast h0
      refine ⟨hv, fun j hj ↦ ?_⟩
      have hj' := hall (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getElem_cons_succ, List.take_succ_cons, G.fireSeqInt_cons,
        ← G.coe_fire_eq_fireSeqInt hv] at hj'
      exact hj'

end IsLegalFiringSeq

/-! ### 3. Nonempty Legal Reachability and Graph Isomorphism Invariance -/

section Reachable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of chip configurations reachable from `c : V → ℕ` via a nonempty legal firing
sequence. -/
def reachableConfigs (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) : Set (V → ℕ) :=
  {c' | ∃ Φ : List V, Φ ≠ [] ∧ G.IsLegalFiringSeq c Φ ∧ G.fireSeq Φ c = c'}

/-- Definitional unfolding of `SimpleGraph.reachableConfigs`. -/
theorem reachableConfigs_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) :
    G.reachableConfigs c =
      {c' | ∃ Φ : List V, Φ ≠ [] ∧ G.IsLegalFiringSeq c Φ ∧ G.fireSeq Φ c = c'} := rfl

@[simp, grind =]
theorem mem_reachableConfigs_iff (G : SimpleGraph V) [DecidableRel G.Adj] {c c' : V → ℕ} :
    c' ∈ G.reachableConfigs c ↔
      ∃ Φ : List V, Φ ≠ [] ∧ G.IsLegalFiringSeq c Φ ∧ G.fireSeq Φ c = c' := Iff.rfl

/-- Every configuration in `G.reachableConfigs c` has the same total chip sum as `c`. -/
theorem sum_eq_of_mem_reachableConfigs {G : SimpleGraph V} [DecidableRel G.Adj] {c c' : V → ℕ}
    (h : c' ∈ G.reachableConfigs c) :
    ∑ v, c' v = ∑ v, c v := by
  obtain ⟨Φ, -, hleg, rfl⟩ := h
  exact hleg.sum_fireSeq_eq

/-- Reachability via nonempty legal firing sequences is transitive. -/
theorem mem_reachableConfigs_trans {G : SimpleGraph V} [DecidableRel G.Adj] {c₁ c₂ c₃ : V → ℕ}
    (h₁₂ : c₂ ∈ G.reachableConfigs c₁) (h₂₃ : c₃ ∈ G.reachableConfigs c₂) :
    c₃ ∈ G.reachableConfigs c₁ := by
  obtain ⟨Φ, hΦ, hleg₁, rfl⟩ := h₁₂
  obtain ⟨Ψ, _, hleg₂, rfl⟩ := h₂₃
  refine ⟨Φ ++ Ψ, List.append_ne_nil_of_left_ne_nil hΦ Ψ, ?_, ?_⟩
  · exact (G.isLegalFiringSeq_append c₁ Φ Ψ).mpr ⟨hleg₁, hleg₂⟩
  · exact G.fireSeq_append Φ Ψ c₁

/-- Any single legal firing from `c` produces a configuration in `G.reachableConfigs c`. -/
theorem fire_mem_reachableConfigs {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ} {v : V}
    (h : G.IsLegalFiring c v) :
    G.fire c v ∈ G.reachableConfigs c :=
  ⟨[v], List.cons_ne_nil v [], ⟨h, trivial⟩, rfl⟩

end Reachable

section Iso

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Graph isomorphisms preserve single-step firing legality. -/
theorem Iso.isLegalFiring_iff (e : G ≃g G') (c : W → ℕ) (v : V) :
    G.IsLegalFiring (c ∘ e) v ↔ G'.IsLegalFiring c (e v) := by
  simp [e.degree_eq v]

/-- Graph isomorphisms intertwine single-step chip firing via pullback along `e : G ≃g G'`. -/
theorem Iso.fire_comp [DecidableEq V] [DecidableEq W] (e : G ≃g G') (c : W → ℕ) (v : V) :
    G.fire (c ∘ e) v = G'.fire c (e v) ∘ e := by
  ext u
  simp only [Function.comp_apply, fire_def, EmbeddingLike.apply_eq_iff_eq, e.map_adj_iff,
    e.degree_eq v]

/-- Graph isomorphisms intertwine sequential chip firing. -/
theorem Iso.fireSeq_comp [DecidableEq V] [DecidableEq W] (e : G ≃g G') (Φ : List V)
    (c : W → ℕ) :
    G.fireSeq Φ (c ∘ e) = G'.fireSeq (Φ.map e) c ∘ e := by
  induction Φ generalizing c with
  | nil => rfl
  | cons v rest ih =>
    rw [List.map_cons, fireSeq_cons, fireSeq_cons, Iso.fire_comp e, ih]

/-- Graph isomorphisms preserve legality of firing sequences. -/
theorem Iso.isLegalFiringSeq_iff [DecidableEq V] [DecidableEq W] (e : G ≃g G') (Φ : List V)
    (c : W → ℕ) :
    G.IsLegalFiringSeq (c ∘ e) Φ ↔ G'.IsLegalFiringSeq c (Φ.map e) := by
  induction Φ generalizing c with
  | nil => simp
  | cons v rest ih =>
    rw [List.map_cons, isLegalFiringSeq_cons, isLegalFiringSeq_cons, e.isLegalFiring_iff,
      Iso.fire_comp e, ih]

/-- Graph isomorphisms preserve membership in `reachableConfigs`. -/
theorem Iso.mem_reachableConfigs_iff [DecidableEq V] [DecidableEq W] (e : G ≃g G')
    {c c' : W → ℕ} :
    c' ∘ e ∈ G.reachableConfigs (c ∘ e) ↔ c' ∈ G'.reachableConfigs c := by
  rw [SimpleGraph.mem_reachableConfigs_iff, SimpleGraph.mem_reachableConfigs_iff]
  constructor
  · rintro ⟨Φ, hΦ, hleg, hseq⟩
    refine ⟨Φ.map e, by simpa using hΦ, (Iso.isLegalFiringSeq_iff e Φ c).mp hleg, ?_⟩
    ext w
    have hw := congr_fun (Iso.fireSeq_comp e Φ c ▸ hseq) (e.symm w)
    simpa using hw
  · rintro ⟨Ψ, hΨ, hleg, hseq⟩
    refine ⟨Ψ.map e.symm, by simpa using hΨ, ?_, ?_⟩
    · rw [Iso.isLegalFiringSeq_iff e, List.map_map]
      simpa [Function.comp_def] using hleg
    · rw [Iso.fireSeq_comp e, List.map_map]
      have hmap : Ψ.map ((e : V → W) ∘ (e.symm : W → V)) = Ψ := by
        simp [Function.comp_def]
      rw [hmap, hseq]

end Iso

/-! ### 4. Concrete Textbook Witnesses -/

section Witnesses

/-- On `pathGraph 2`, firing vertex `0` from `![2, 0]` legally reaches `![1, 1]`. -/
theorem fire_pathGraph_two_mem_reachableConfigs :
    ![1, 1] ∈ (pathGraph 2).reachableConfigs ![2, 0] := by
  refine ⟨[0], List.cons_ne_nil 0 [], ⟨by decide, trivial⟩, ?_⟩
  ext i
  fin_cases i <;> decide

/-- On `pathGraph 2`, the zero configuration `0` admits no nonempty legal firing sequences because
both vertices have degree `1`. -/
theorem reachableConfigs_pathGraph_two_zero_eq_empty :
    (pathGraph 2).reachableConfigs 0 = ∅ := by
  ext c
  simp only [mem_reachableConfigs_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Φ, hΦ, hleg, -⟩
  cases Φ with
  | nil => exact hΦ rfl
  | cons v rest =>
    have hv : (pathGraph 2).degree v ≤ 0 := hleg.1
    have hdeg : (pathGraph 2).degree v = 1 := by
      fin_cases v <;> decide
    omega

end Witnesses

end SimpleGraph
