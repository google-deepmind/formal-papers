/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# $(m, n)$-Hypermodules over Commutative Krasner $(m, n)$-Hyperrings

Under standard Lean axioms, this module develops the theory of $(m, n)$-hypermodules over
commutative Krasner $(m, n)$-hyperrings (`CommKrasnerMNHyperring`), building on the $n$-ary
operation, $m$-ary canonical hypergroup, and Krasner $(m, n)$-hyperring infrastructure in
`PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Defs`:

1. **Tuple and associativity slice helpers (`MNModule.snoc`, `MNModule.assocSlice`)**:
   appending an element to an $(n - 1)$-tuple (`MNModule.snoc`) and extracting the $i$-th
   contiguous $n$-ary multiplication slice from a $(2n - 2)$-tuple of scalars
   (`MNModule.assocSlice`).
2. **$(m, n)$-Hypermodules (`MNModule`)**: canonical $m$-ary hypergroups $(M, f')$ equipped with
   a nonempty external hyperaction $g' : A^{n - 1} \times M \to \mathcal{P}^*(M)$ distributing
   over $m$-ary hyperaddition in both $M$ and every scalar coordinate of $A^{n - 1}$, satisfying
   mixed $(2n - 2)$-ary associativity with $n$-ary ring multiplication, and absorbing scalar $0$.
3. **Setwise lifting and Nakayama iteration (`MNModule.smulTwo`, `MNModule.smulSet`,
   `MNModule.smulTwoSet`)**: binary-style scalar action $g'(a, 1_A^{(n - 2)}, x)$, setwise
   liftings, mixed associativity `MNModule.smulTwo_smulTwo` and `MNModule.smulTwoSet_smulTwoSet`,
   iterated $k$-fold product containment `MNModule.subset_smulTwoSet_mpow`, $n$-ary product
   containment `MNModule.subset_smulTwoSet_opSet_hmul`, and Nakayama vanishing
   `MNModule.eq_zero_of_univ_eq_smulTwoSet`.
4. **Self-hypermodule construction (`MNModule.self`, `exists_mnModule`)**: every commutative
   Krasner $(m, n)$-hyperring $A$ forms an $(m, n)$-hypermodule over itself via
   $(a_0, \dots, a_{n - 2}, x) \mapsto \{g(a_0, \dots, a_{n - 2}, x)\}$, yielding a nontrivial
   $(m, n)$-hypermodule witness for all arities $m \ge 2$ and $n \ge 2$.

## Main definitions

- `MNModule.snoc`, `MNModule.assocSlice`: tuple-extension and $(2n - 2)$-ary slice primitives.
- `MNModule`: typeclass for $(m, n)$-hypermodules over a commutative Krasner $(m, n)$-hyperring.
- `MNModule.smulTwo`, `MNModule.smulSet`, `MNModule.smulTwoSet`: binary-style and setwise scalar
  hyperactions.

## Main results

- `MNModule.smulTwo_smulTwo`, `MNModule.smulTwoSet_smulTwoSet`, `MNModule.smulTwo_zero_left`,
  `MNModule.subset_smulTwoSet_mpow`, `MNModule.subset_smulTwoSet_opSet_hmul`,
  `MNModule.eq_zero_of_univ_eq_smulTwoSet`: action composition and Nakayama iteration lemmas.
- `MNModule.self`, `exists_mnModule`: canonical self-hypermodule instance and nontriviality
  witness.

## References

- S. Mirvakili and B. Davvaz, *Relations on Krasner $(m,n)$-hyperrings*, European Journal of
  Combinatorics **31** (2010), no. 3, 790–802.
- B. Davvaz and V. Leoreanu-Fotea, *Hyperring Theory and Applications*, International Academic
  Press, Palm Harbor, FL, 2007, ISBN 978-1-57485-064-2.
* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).

## Tags

hyperstructure, Krasner hyperring, hypermodule, Nakayama lemma, n-ary hyperoperation
-/

public section

/-! ### Section 1: Tuple Extension and Associativity Slice Helpers -/

namespace MNModule

section TupleAndSlice
variable {A : Type*}

/-- Appends an element `x : A` at the final coordinate of an `(n - 1)`-tuple `a` to form an
`n`-tuple `(a_0, ..., a_{n - 2}, x)`. -/
@[expose] def snoc {n : ℕ} (a : Fin (n - 1) → A) (x : A) : Fin n → A :=
  fun j ↦ if h : j.val < n - 1 then a ⟨j.val, h⟩ else x

/-- Definitional unfolding of `MNModule.snoc`. -/
lemma snoc_def {n : ℕ} (a : Fin (n - 1) → A) (x : A) :
    snoc a x = fun j ↦ if h : j.val < n - 1 then a ⟨j.val, h⟩ else x := rfl

/-- Pointwise evaluation of `MNModule.snoc`. -/
lemma snoc_apply {n : ℕ} (a : Fin (n - 1) → A) (x : A) (j : Fin n) :
    snoc a x j = if h : j.val < n - 1 then a ⟨j.val, h⟩ else x := rfl

/-- Evaluation of `MNModule.snoc` on prefix indices `j.val < n - 1`. -/
@[simp] lemma snoc_lt {n : ℕ} (a : Fin (n - 1) → A) (x : A) {j : Fin n} (hj : j.val < n - 1) :
    snoc a x j = a ⟨j.val, hj⟩ :=
  dite_eq_left hj

/-- Evaluation of `MNModule.snoc` on trailing indices `n - 1 ≤ j.val`. -/
@[simp] lemma snoc_of_le {n : ℕ} (a : Fin (n - 1) → A) (x : A) {j : Fin n} (hj : n - 1 ≤ j.val) :
    snoc a x j = x :=
  dite_eq_right (by omega)

/-- Evaluation of `MNModule.snoc` at the final index `n - 1` when `1 ≤ n`. -/
lemma snoc_last {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → A) (x : A) :
    snoc a x ⟨n - 1, by omega⟩ = x :=
  snoc_of_le a x le_rfl

/-- Updating the final coordinate of `MNModule.snoc a x` replaces `x`. -/
lemma snoc_update_last {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → A) (x y : A) :
    Function.update (snoc a x) ⟨n - 1, by omega⟩ y = snoc a y := by
  let last : Fin n := ⟨n - 1, by omega⟩
  ext j
  rcases eq_or_ne j last with rfl | hj
  · simp [last]
  · have hjlt : j.val < n - 1 := by
      have hne : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h)
      omega
    simp [last, hj, hjlt]

/-- Updating an initial coordinate `i : Fin (n - 1)` of `MNModule.snoc a x` updates `a i`. -/
lemma snoc_update_init {n : ℕ} (a : Fin (n - 1) → A) (x : A) (i : Fin (n - 1)) (u : A) :
    Function.update (snoc a x) ⟨i.val, by omega⟩ u = snoc (Function.update a i u) x := by
  let idx : Fin n := ⟨i.val, by omega⟩
  ext j
  rcases eq_or_ne j idx with rfl | hj
  · simp [idx, i.isLt]
  · by_cases hjlt : j.val < n - 1
    · have hji : (⟨j.val, hjlt⟩ : Fin (n - 1)) ≠ i :=
        fun h ↦ hj (Fin.ext (congrArg Fin.val h : j.val = i.val))
      simp [idx, hj, hjlt, hji]
    · have hjle : n - 1 ≤ j.val := by omega
      simp [idx, hj, hjle]

/-- Contiguous `i`-th slice evaluation of an `n`-ary multiplication `g` inside an
`(n - 1)`-tuple of scalars extracted from a `(2 * n - 2)`-tuple `v` (`2 ≤ n`):
`(v_0, ..., v_{i - 1}, g(v_i, ..., v_{i + n - 1}), v_{i + n}, ..., v_{2n - 3})`. -/
@[expose] def assocSlice {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) : Fin (n - 1) → A :=
  fun k ↦
    if k.val < i.val then v ⟨k.val, by omega⟩
    else if k.val = i.val then
      g (fun r : Fin n ↦ v ⟨i.val + r.val, by omega⟩)
    else v ⟨k.val + n - 1, by omega⟩

/-- Definitional unfolding of `MNModule.assocSlice`. -/
lemma assocSlice_def {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) :
    assocSlice hn i g v =
      fun k ↦
        if k.val < i.val then v ⟨k.val, by omega⟩
        else if k.val = i.val then g (fun r : Fin n ↦ v ⟨i.val + r.val, by omega⟩)
        else v ⟨k.val + n - 1, by omega⟩ := rfl

/-- Pointwise evaluation of `MNModule.assocSlice`. -/
lemma assocSlice_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) (k : Fin (n - 1)) :
    assocSlice hn i g v k =
      if k.val < i.val then v ⟨k.val, by omega⟩
      else if k.val = i.val then g (fun r : Fin n ↦ v ⟨i.val + r.val, by omega⟩)
      else v ⟨k.val + n - 1, by omega⟩ := rfl

/-- Evaluation of `MNModule.assocSlice` strictly before the slice index `i`. -/
@[simp] lemma assocSlice_of_lt {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) {k : Fin (n - 1)} (hk : k.val < i.val) :
    assocSlice hn i g v k = v ⟨k.val, by omega⟩ := by
  simp [assocSlice_apply, hk]

/-- Evaluation of `MNModule.assocSlice` at the slice index `i`. -/
@[simp] lemma assocSlice_self {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) :
    assocSlice hn i g v i = g (fun r : Fin n ↦ v ⟨i.val + r.val, by omega⟩) := by
  simp [assocSlice_apply]

/-- Evaluation of `MNModule.assocSlice` strictly after the slice index `i`. -/
@[simp] lemma assocSlice_of_gt {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) {k : Fin (n - 1)} (hk : i.val < k.val) :
    assocSlice hn i g v k = v ⟨k.val + n - 1, by omega⟩ := by
  have hnotlt : ¬ k.val < i.val := by omega
  have hne : k.val ≠ i.val := by omega
  simp [assocSlice_apply, hnotlt, hne]

end TupleAndSlice

end MNModule

/-! ### Section 2: Definition of $(m, n)$-Hypermodules (`MNModule`) -/

/-- An `(m, n)`-hypermodule `M` over a commutative Krasner `(m, n)`-hyperring `A` (`2 ≤ m`,
`2 ≤ n`): a canonical `m`-ary hypergroup `(M, hadd)` equipped with a nonempty external
`(n - 1)`-ary scalar hypermultiplication `smul : (Fin (n - 1) → A) → M → Set M` distributing over
`hadd` in `M` and in each scalar coordinate, satisfying mixed `(2 * n - 2)`-ary associativity with
`CommKrasnerMNHyperring.hmul`, and absorbing scalar `0`. -/
class MNModule (A M : Type*) (m n : outParam ℕ) [CommKrasnerMNHyperring A m n] extends
    CanonicalNAryHypergroup M m where
  /-- External `(n - 1)`-ary scalar hypermultiplication `A^{n - 1} × M → Set M`. -/
  smul : (Fin (n - 1) → A) → M → Set M
  /-- Every scalar hyperproduct `smul a x` is nonempty. -/
  smul_nonempty : ∀ (a : Fin (n - 1) → A) (x : M), (smul a x).Nonempty
  /-- Distributivity of scalar hypermultiplication over `m`-ary hyperaddition in `M`. -/
  smul_hadd : ∀ (a : Fin (n - 1) → A) (x : Fin m → M),
    (⋃ y ∈ NAryHyperAdd.hadd x, smul a y) =
      NAry.hyperopSet NAryHyperAdd.hadd (fun k : Fin m ↦ smul a (x k))
  /-- Distributivity of scalar hypermultiplication in any scalar coordinate `i` over `m`-ary
  hyperaddition in `A`. -/
  hadd_smul : ∀ (i : Fin (n - 1)) (a : Fin (n - 1) → A) (b : Fin m → A) (x : M),
    (⋃ u ∈ NAryHyperAdd.hadd b, smul (Function.update a i u) x) =
      NAry.hyperopSet NAryHyperAdd.hadd (fun k : Fin m ↦ smul (Function.update a i (b k)) x)
  /-- Mixed associativity of `n`-ary ring multiplication `hmul` and external scalar
  hypermultiplication `smul` on `(2 * n - 2)`-tuples of ring scalars. -/
  smul_assoc : ∀ (i : Fin (n - 1)) (v : Fin (2 * n - 2) → A) (x : M),
    smul (MNModule.assocSlice (CommKrasnerMNHyperring.two_le_mul A) i
      CommKrasnerMNHyperring.hmul v) x =
      ⋃ y ∈ smul (fun k : Fin (n - 1) ↦ v ⟨n - 1 + k.val, by omega⟩) x,
        smul (fun k : Fin (n - 1) ↦ v ⟨k.val, by omega⟩) y
  /-- Scalar zero absorption: if any scalar coordinate `a i` equals `0`, then `smul a x = {0}`. -/
  smul_zero : ∀ (i : Fin (n - 1)) (a : Fin (n - 1) → A) (x : M), a i = 0 → smul a x = {0}

/-! ### Section 3: Setwise Lifting and Nakayama Iteration Calculus -/

namespace MNModule
open CanonicalNAryHypergroup CommKrasnerMNHyperring NAryHyperAdd

private lemma twoSlot_comp_swap_one_last {A : Type*} [One A] {n : ℕ} (hn : 2 ≤ n) (a b : A) :
    NAry.twoSlot n a b 1 ∘ Equiv.swap ⟨1, by omega⟩ ⟨n - 1, by omega⟩ =
      fun r : Fin n ↦ if r.val = 0 then a else if r.val = n - 1 then b else 1 := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let jn1 : Fin n := ⟨n - 1, by omega⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap j₁ jn1
  have h01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have h0n : j₀ ≠ jn1 := by simp [j₀, jn1, Fin.ext_iff]; omega
  ext r
  by_cases hr0 : r.val = 0
  · have hr_eq : r = j₀ := Fin.ext hr0
    rw [Function.comp_apply, hr_eq, Equiv.swap_apply_of_ne_of_ne h01 h0n]
    simp [j₀]
  · by_cases hrn : r.val = n - 1
    · have hr_eq : r = jn1 := Fin.ext hrn
      have hτ : τ r = j₁ := hr_eq ▸ Equiv.swap_apply_right j₁ jn1
      have hn0 : n - 1 ≠ 0 := by omega
      rw [Function.comp_apply, hτ]
      simp [j₁, hrn, hn0]
    · have hr_ne0 : r ≠ j₀ := fun h ↦ hr0 (congrArg Fin.val h)
      have hr_nen : r ≠ jn1 := fun h ↦ hrn (congrArg Fin.val h)
      have hτ0 : (τ r).val ≠ 0 := by
        intro h
        exact hr_ne0 (τ.injective ((Fin.ext h).trans (Equiv.swap_apply_of_ne_of_ne h01 h0n).symm))
      have hτ1 : (τ r).val ≠ 1 := by
        intro h
        exact hr_nen (τ.injective ((Fin.ext h).trans (Equiv.swap_apply_right j₁ jn1).symm))
      rw [Function.comp_apply, NAry.twoSlot_of_two_le _ _ _ (by omega : 2 ≤ (τ r).val)]
      simp [hr0, hrn]

section Calculus
variable {A M : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n] [MNModule A M m n]

/-- Binary-style scalar hyperaction `smulTwo a x := smul (a, 1, ..., 1) x` of a single ring
element `a : A` on a hypermodule element `x : M`. -/
@[expose] def smulTwo (a : A) (x : M) : Set M :=
  smul (NAry.oneSlot (n - 1) a 1) x

/-- Definitional unfolding of `MNModule.smulTwo`. -/
lemma smulTwo_def (a : A) (x : M) :
    smulTwo a x = smul (NAry.oneSlot (n - 1) a 1) x := rfl

/-- The binary-style scalar hyperproduct `smulTwo a x` is nonempty for all `a : A` and `x : M`. -/
theorem smulTwo_nonempty (a : A) (x : M) : (smulTwo a x).Nonempty :=
  smul_nonempty (NAry.oneSlot (n - 1) a 1) x

/-- Left scalar zero absorption for `smulTwo`: `smulTwo (0 : A) x = {0}`. -/
@[simp] theorem smulTwo_zero_left (x : M) : smulTwo (0 : A) x = {0} := by
  have hn : 2 ≤ n := two_le_mul A
  exact smul_zero ⟨0, by omega⟩ (NAry.oneSlot (n - 1) 0 1) x rfl

/-- Distributivity of `smulTwo a` over `m`-ary hyperaddition in `M`. -/
theorem smulTwo_hadd (a : A) (x : Fin m → M) :
    (⋃ y ∈ hadd x, smulTwo a y) =
      NAry.hyperopSet hadd (fun k : Fin m ↦ smulTwo a (x k)) :=
  smul_hadd (NAry.oneSlot (n - 1) a 1) x

private lemma update_oneSlot_one_zero (hn : 2 ≤ n) (u : A) :
    Function.update (NAry.oneSlot (n - 1) (1 : A) 1) ⟨0, by omega⟩ u =
      NAry.oneSlot (n - 1) u 1 := by
  ext j
  rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj
  · simp
  · have hjpos : 0 < j.val := by
      have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      omega
    simp [hj, hjpos]

/-- Distributivity of `smulTwo · x` over `m`-ary hyperaddition in `A`. -/
theorem hadd_smulTwo (b : Fin m → A) (x : M) :
    (⋃ u ∈ hadd b, smulTwo u x) =
      NAry.hyperopSet hadd (fun k : Fin m ↦ smulTwo (b k) x) := by
  have hn : 2 ≤ n := two_le_mul A
  have hdist := hadd_smul ⟨0, by omega⟩ (NAry.oneSlot (n - 1) (1 : A) 1) b x
  simp_rw [update_oneSlot_one_zero hn] at hdist
  exact hdist

/-- Distributivity of `smul` in scalar coordinate `i` over binary hyperaddition `haddTwo`. -/
theorem haddTwo_smul (i : Fin (n - 1)) (a : Fin (n - 1) → A) (b₁ b₂ : A) (x : M) :
    (⋃ u ∈ haddTwo b₁ b₂, smul (Function.update a i u) x) =
      ⋃ y₁ ∈ smul (Function.update a i b₁) x,
        ⋃ y₂ ∈ smul (Function.update a i b₂) x, haddTwo y₁ y₂ := by
  have hm : 2 ≤ m := two_le_add M
  have hdist := hadd_smul i a (NAry.twoSlot m b₁ b₂ 0) x
  rw [← haddTwo_def] at hdist
  rw [hdist]
  ext z
  simp only [NAry.mem_hyperopSet_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, hw, hz⟩
    have hw0 := hw ⟨0, by omega⟩
    have hw1 := hw ⟨1, by omega⟩
    simp only [NAry.twoSlot_mk_zero] at hw0
    simp only [NAry.twoSlot_mk_one] at hw1
    refine ⟨w ⟨0, by omega⟩, hw0, w ⟨1, by omega⟩, hw1, ?_⟩
    have hweq : w = NAry.twoSlot m (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) 0 := by
      ext k
      by_cases hk0 : k.val = 0
      · have hwk : w k = w ⟨0, by omega⟩ := congrArg w (Fin.ext hk0)
        rw [hwk, NAry.twoSlot_of_val_eq_zero _ _ _ hk0]
      · by_cases hk1 : k.val = 1
        · have hwk : w k = w ⟨1, by omega⟩ := congrArg w (Fin.ext hk1)
          rw [hwk, NAry.twoSlot_of_val_eq_one _ _ _ hk1]
        · have hk2 : 2 ≤ k.val := by omega
          have hwk := hw k
          simp only [NAry.twoSlot_of_two_le _ _ _ hk2] at hwk
          rw [smul_zero i _ x (Function.update_self i 0 a)] at hwk
          rw [Set.mem_singleton_iff.mp hwk, NAry.twoSlot_of_two_le _ _ _ hk2]
    rw [haddTwo_def, ← hweq]
    exact hz
  · rintro ⟨y₁, hy₁, y₂, hy₂, hz⟩
    refine ⟨NAry.twoSlot m y₁ y₂ 0, fun k ↦ ?_, hz⟩
    by_cases hk0 : k.val = 0
    · simp [NAry.twoSlot_of_val_eq_zero, hk0, hy₁]
    · by_cases hk1 : k.val = 1
      · simp [NAry.twoSlot_of_val_eq_one, hk1, hy₂]
      · have hk2 : 2 ≤ k.val := by omega
        simp only [NAry.twoSlot_of_two_le _ _ _ hk2]
        rw [smul_zero i _ x (Function.update_self i 0 a)]
        rfl

/-- Distributivity of `smulTwo · x` over binary hyperaddition `haddTwo` in `A`. -/
theorem haddTwo_smulTwo (b₁ b₂ : A) (x : M) :
    (⋃ u ∈ haddTwo b₁ b₂, smulTwo u x) =
      ⋃ y₁ ∈ smulTwo b₁ x, ⋃ y₂ ∈ smulTwo b₂ x, haddTwo y₁ y₂ := by
  have hn : 2 ≤ n := two_le_mul A
  have hdist := haddTwo_smul ⟨0, by omega⟩ (NAry.oneSlot (n - 1) (1 : A) 1) b₁ b₂ x
  simp_rw [update_oneSlot_one_zero hn] at hdist
  exact hdist

/-- Mixed associativity for the binary-style scalar action:
`(⋃ y ∈ smulTwo b x, smulTwo a y) = smulTwo (mulTwo a b) x`. -/
theorem smulTwo_smulTwo (a b : A) (x : M) :
    (⋃ y ∈ smulTwo b x, smulTwo a y) = smulTwo (mulTwo a b) x := by
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let v : Fin (2 * n - 2) → A := fun t ↦
    if t.val = 0 then a else if t.val = n - 1 then b else 1
  have hassoc := smul_assoc i₀ v x
  have hlhs : assocSlice hn i₀ hmul v = NAry.oneSlot (n - 1) (mulTwo a b) 1 := by
    ext k
    by_cases hk0 : k.val = 0
    · have hki : k = i₀ := Fin.ext hk0
      rw [hki, assocSlice_self, NAry.oneSlot_mk_zero]
      have hcomp := twoSlot_comp_swap_one_last hn a b
      have hsub : (fun r : Fin n ↦ v ⟨i₀.val + r.val, by omega⟩) =
          fun r : Fin n ↦ if r.val = 0 then a else if r.val = n - 1 then b else 1 := by
        ext r
        simp [i₀, v]
      rw [hsub, ← hcomp, hmul_comm _ (NAry.twoSlot n a b 1), mulTwo_def]
    · have hkpos : 0 < k.val := by omega
      have hki : i₀.val < k.val := hkpos
      rw [assocSlice_of_gt hn i₀ hmul v hki, NAry.oneSlot_of_pos _ _ hkpos]
      have hkn0 : k.val + n - 1 ≠ 0 := by omega
      have hknn : k.val + n - 1 ≠ n - 1 := by omega
      simp [v, hkn0, hknn]
  have hrhs1 : (fun k : Fin (n - 1) ↦ v ⟨k.val, by omega⟩) = NAry.oneSlot (n - 1) a 1 := by
    ext k
    by_cases hk0 : k.val = 0
    · have hk : k = i₀ := Fin.ext hk0
      rw [hk, NAry.oneSlot_mk_zero]
      dsimp only [i₀, v]
      simp
    · have hkpos : 0 < k.val := by omega
      have hkn : k.val ≠ n - 1 := by omega
      rw [NAry.oneSlot_of_pos _ _ hkpos]
      simp [v, hk0, hkn]
  have hrhs2 : (fun k : Fin (n - 1) ↦ v ⟨n - 1 + k.val, by omega⟩) =
      NAry.oneSlot (n - 1) b 1 := by
    ext k
    by_cases hk0 : k.val = 0
    · have hk : k = i₀ := Fin.ext hk0
      have hn0 : n - 1 ≠ 0 := by omega
      rw [hk, NAry.oneSlot_mk_zero]
      dsimp only [i₀, v]
      simp [hn0]
    · have hkpos : 0 < k.val := by omega
      rw [NAry.oneSlot_of_pos _ _ hkpos]
      dsimp only [v]
      split_ifs <;> first | rfl | omega
  rw [hlhs, hrhs1, hrhs2] at hassoc
  exact hassoc.symm

/-- Setwise lifting of `(n - 1)`-ary scalar hypermultiplication to an `(n - 1)`-tuple of scalar
subsets `S : Fin (n - 1) → Set A` and a subset `N : Set M`. -/
@[expose] def smulSet (S : Fin (n - 1) → Set A) (N : Set M) : Set M :=
  ⋃ (a : Fin (n - 1) → A) (_ : ∀ i, a i ∈ S i) (x ∈ N), smul a x

/-- Definitional unfolding of `MNModule.smulSet`. -/
lemma smulSet_def (S : Fin (n - 1) → Set A) (N : Set M) :
    smulSet S N = ⋃ (a : Fin (n - 1) → A) (_ : ∀ i, a i ∈ S i) (x ∈ N), smul a x := rfl

/-- Membership characterization for `MNModule.smulSet`. -/
@[simp, grind =] lemma mem_smulSet_iff (S : Fin (n - 1) → Set A) (N : Set M) (z : M) :
    z ∈ smulSet S N ↔
      ∃ a : Fin (n - 1) → A, (∀ i, a i ∈ S i) ∧ ∃ x ∈ N, z ∈ smul a x := by
  simp [smulSet_def]

/-- Setwise scalar hypermultiplication on singleton sets `{a i}` and `{x}` reduces to
`smul a x`. -/
@[simp] lemma smulSet_singleton (a : Fin (n - 1) → A) (x : M) :
    smulSet (fun i ↦ {a i}) {x} = smul a x := by
  ext z
  simp only [mem_smulSet_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨b, hb, hz⟩ ↦ (funext hb : b = a) ▸ hz, fun hz ↦ ⟨a, fun _ ↦ rfl, hz⟩⟩

/-- Monotonicity of `MNModule.smulSet` in both arguments. -/
theorem smulSet_mono {S₁ S₂ : Fin (n - 1) → Set A} {N₁ N₂ : Set M}
    (hS : ∀ i, S₁ i ⊆ S₂ i) (hN : N₁ ⊆ N₂) :
    smulSet S₁ N₁ ⊆ smulSet S₂ N₂ := by
  intro z hz
  obtain ⟨a, ha, x, hx, hzx⟩ := (mem_smulSet_iff _ _ _).mp hz
  exact (mem_smulSet_iff _ _ _).mpr ⟨a, fun i ↦ hS i (ha i), x, hN hx, hzx⟩

/-- Setwise scalar hypermultiplication over `∅` on the right is `∅`. -/
@[simp] theorem smulSet_empty_right (S : Fin (n - 1) → Set A) :
    smulSet S (∅ : Set M) = ∅ := by
  ext z
  simp

/-- Setwise binary-style scalar hyperaction `smulTwoSet S N := ⋃ a ∈ S, ⋃ x ∈ N, smulTwo a x`,
representing `g'(S, 1_A^{(n - 2)}, N)`. -/
@[expose] def smulTwoSet (S : Set A) (N : Set M) : Set M :=
  ⋃ a ∈ S, ⋃ x ∈ N, smulTwo a x

/-- Definitional unfolding of `MNModule.smulTwoSet`. -/
lemma smulTwoSet_def (S : Set A) (N : Set M) :
    smulTwoSet S N = ⋃ a ∈ S, ⋃ x ∈ N, smulTwo a x := rfl

/-- Membership characterization for `MNModule.smulTwoSet`. -/
@[simp, grind =] lemma mem_smulTwoSet_iff (S : Set A) (N : Set M) (z : M) :
    z ∈ smulTwoSet S N ↔ ∃ a ∈ S, ∃ x ∈ N, z ∈ smulTwo a x := by
  simp [smulTwoSet_def]

/-- Setwise binary-style scalar hyperaction on singleton sets `{a}` and `{x}` reduces to
`smulTwo a x`. -/
@[simp] lemma smulTwoSet_singleton (a : A) (x : M) :
    smulTwoSet {a} {x} = smulTwo a x := by
  ext z
  simp

/-- Monotonicity of `MNModule.smulTwoSet` in both arguments. -/
theorem smulTwoSet_mono {S₁ S₂ : Set A} {N₁ N₂ : Set M} (hS : S₁ ⊆ S₂) (hN : N₁ ⊆ N₂) :
    smulTwoSet S₁ N₁ ⊆ smulTwoSet S₂ N₂ := by
  intro z hz
  obtain ⟨a, ha, x, hx, hzx⟩ := (mem_smulTwoSet_iff _ _ _).mp hz
  exact (mem_smulTwoSet_iff _ _ _).mpr ⟨a, hS ha, x, hN hx, hzx⟩

/-- Setwise binary-style scalar hyperaction over `∅` on the left is `∅`. -/
@[simp] theorem smulTwoSet_empty_left (N : Set M) :
    smulTwoSet (∅ : Set A) N = ∅ := by
  ext z
  simp

/-- Setwise binary-style scalar hyperaction over `∅` on the right is `∅`. -/
@[simp] theorem smulTwoSet_empty_right (S : Set A) :
    smulTwoSet S (∅ : Set M) = ∅ := by
  ext z
  simp

/-- Equivalence of `smulTwoSet S N` with `smulSet (NAry.oneSlot (n - 1) S {1}) N`. -/
theorem smulTwoSet_eq_smulSet (S : Set A) (N : Set M) :
    smulTwoSet S N = smulSet (NAry.oneSlot (n - 1) S {1}) N := by
  have hn : 2 ≤ n := two_le_mul A
  ext z
  simp only [mem_smulTwoSet_iff, mem_smulSet_iff]
  constructor
  · rintro ⟨a, ha, x, hx, hz⟩
    refine ⟨NAry.oneSlot (n - 1) a 1, fun i ↦ ?_, x, hx, hz⟩
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, NAry.oneSlot_mk_zero, NAry.oneSlot_mk_zero]
      exact ha
    · have hipos : 0 < i.val := by omega
      simp [NAry.oneSlot_of_pos, hipos]
  · rintro ⟨f, hf, x, hx, hz⟩
    have hf0 : f ⟨0, by omega⟩ ∈ S := by
      have hmem := hf ⟨0, by omega⟩
      simpa using hmem
    have hfeq : f = NAry.oneSlot (n - 1) (f ⟨0, by omega⟩) 1 := by
      ext i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, NAry.oneSlot_mk_zero]
      · have hipos : 0 < i.val := by omega
        have hmem := hf i
        simp only [NAry.oneSlot_of_pos _ _ hipos, Set.mem_singleton_iff] at hmem
        simp [NAry.oneSlot_of_pos _ _ hipos, hmem]
    refine ⟨f ⟨0, by omega⟩, hf0, x, hx, ?_⟩
    rw [smulTwo_def, ← hfeq]
    exact hz

/-- Composition law for setwise binary-style scalar hyperactions:
`smulTwoSet S (smulTwoSet T N) = smulTwoSet {mulTwo a b | a ∈ S, b ∈ T} N`. -/
theorem smulTwoSet_smulTwoSet (S T : Set A) (N : Set M) :
    smulTwoSet S (smulTwoSet T N) =
      smulTwoSet {c | ∃ a ∈ S, ∃ b ∈ T, c = mulTwo a b} N := by
  ext z
  simp only [mem_smulTwoSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, y, ⟨b, hb, x, hx, hy⟩, hz⟩
    refine ⟨mulTwo a b, ⟨a, ha, b, hb, rfl⟩, x, hx, ?_⟩
    rw [← smulTwo_smulTwo]
    exact Set.mem_biUnion hy hz
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, x, hx, hz⟩
    rw [← smulTwo_smulTwo] at hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨a, ha, y, ⟨b, hb, x, hx, hy⟩, hzy⟩

/-- Scalar zero absorption for `smulTwoSet`: `smulTwoSet {0} N ⊆ {0}`. -/
theorem smulTwoSet_zero_left_subset (N : Set M) :
    smulTwoSet ({0} : Set A) N ⊆ ({0} : Set M) := by
  intro z hz
  obtain ⟨a, ha, x, _, hzx⟩ := (mem_smulTwoSet_iff _ _ _).mp hz
  rw [Set.mem_singleton_iff.mp ha, smulTwo_zero_left] at hzx
  exact hzx

/-- Scalar zero absorption for `smulTwoSet` on nonempty subsets `N`: `smulTwoSet {0} N = {0}`. -/
theorem smulTwoSet_zero_left (N : Set M) (hN : N.Nonempty) :
    smulTwoSet ({0} : Set A) N = ({0} : Set M) := by
  refine Set.Subset.antisymm (smulTwoSet_zero_left_subset N) ?_
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]
  obtain ⟨x, hx⟩ := hN
  refine (mem_smulTwoSet_iff _ _ _).mpr ⟨0, rfl, x, hx, ?_⟩
  rw [smulTwo_zero_left]
  rfl

/-- Nakayama iteration lemma: if `N = smulTwoSet Q N`, then for every `k ≥ 1`, `N` is contained in
`smulTwoSet P_k N`, where `P_k` is the set of `k`-fold products of elements of `Q`. -/
theorem subset_smulTwoSet_mpow (Q : Set A) (N : Set M) (hN : N = smulTwoSet Q N)
    (k : ℕ) (hk : 1 ≤ k) :
    N ⊆ smulTwoSet
      {y | ∃ v : Fin k → A, (∀ j, v j ∈ Q) ∧
        y = (List.ofFn v).foldr mulTwo 1} N := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction l with
  | zero =>
      nth_rw 1 [hN]
      refine smulTwoSet_mono (fun a ha ↦ ?_) Set.Subset.rfl
      refine ⟨fun _ ↦ a, fun _ ↦ ha, ?_⟩
      rw [List.ofFn_succ, List.ofFn_zero]
      simp
  | succ l ih =>
      have hsub : N ⊆ smulTwoSet Q (smulTwoSet
          {y | ∃ v : Fin (l + 1) → A, (∀ j, v j ∈ Q) ∧
            y = (List.ofFn v).foldr mulTwo 1} N) := by
        nth_rw 1 [hN]
        exact smulTwoSet_mono Set.Subset.rfl ih
      rw [smulTwoSet_smulTwoSet] at hsub
      refine Set.Subset.trans hsub (smulTwoSet_mono ?_ Set.Subset.rfl)
      rintro c ⟨a, ha, b, ⟨w, hw, rfl⟩, rfl⟩
      let v : Fin (l + 1 + 1) → A := fun j ↦
        if j.val = 0 then a else w ⟨j.val - 1, by omega⟩
      refine ⟨v, fun j ↦ ?_, ?_⟩
      · by_cases h0 : j.val = 0
        · have hvj : v j = a := ite_eq_left h0
          rw [hvj]
          exact ha
        · have hvj : v j = w ⟨j.val - 1, by omega⟩ := ite_eq_right h0
          rw [hvj]
          exact hw _
      · have hv : (List.ofFn v).foldr mulTwo 1 =
            mulTwo a ((List.ofFn w).foldr mulTwo 1) := by
          rw [List.ofFn_succ, List.foldr_cons]
          have hv0 : v 0 = a := rfl
          have hvtail : (fun j : Fin (l + 1) ↦ v j.succ) = w := by
            ext j
            exact ite_eq_right (Nat.succ_ne_zero j.val)
          rw [hv0, hvtail]
        exact hv.symm

/-- `n`-ary Nakayama iteration lemma: if `N = smulTwoSet Q N`, then
`N ⊆ smulTwoSet (NAry.opSet CommKrasnerMNHyperring.hmul (fun _ ↦ Q)) N`. -/
theorem subset_smulTwoSet_opSet_hmul (Q : Set A) (N : Set M) (hN : N = smulTwoSet Q N) :
    N ⊆ smulTwoSet (NAry.opSet hmul (fun _ ↦ Q)) N := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (two_le_mul A)
  have hpow := subset_smulTwoSet_mpow Q N hN n hn
  refine Set.Subset.trans hpow (smulTwoSet_mono ?_ Set.Subset.rfl)
  rintro y ⟨v, hv, rfl⟩
  exact (NAry.mem_opSet_iff _ _ _).mpr ⟨v, hv, hmul_eq_foldr v⟩

/-- Vanishing inclusion for Nakayama iteration: if `N = smulTwoSet Q N` and every `n`-ary product
of elements of `Q` is `0`, then `N ⊆ {0}`. -/
theorem subset_singleton_zero_of_eq_smulTwoSet (Q : Set A) (N : Set M)
    (hN : N = smulTwoSet Q N)
    (hQ : NAry.opSet hmul (fun _ ↦ Q) ⊆ ({0} : Set A)) :
    N ⊆ ({0} : Set M) := by
  intro x hx
  obtain ⟨q, hq, y, _, hxy⟩ := (mem_smulTwoSet_iff _ _ _).mp
    (subset_smulTwoSet_opSet_hmul Q N hN hx)
  rw [Set.mem_singleton_iff.mp (hQ hq), smulTwo_zero_left] at hxy
  exact hxy

/-- Vanishing equality for Nakayama iteration on nonempty subsets: if `N` is nonempty,
`N = smulTwoSet Q N`, and every `n`-ary product of elements of `Q` is `0`, then `N = {0}`. -/
theorem eq_singleton_zero_of_eq_smulTwoSet (Q : Set A) (N : Set M)
    (hN_ne : N.Nonempty) (hN : N = smulTwoSet Q N)
    (hQ : NAry.opSet hmul (fun _ ↦ Q) ⊆ ({0} : Set A)) :
    N = ({0} : Set M) := by
  have hsub := subset_singleton_zero_of_eq_smulTwoSet Q N hN hQ
  obtain ⟨x, hx⟩ := hN_ne
  have hx0 : x = 0 := Set.mem_singleton_iff.mp (hsub hx)
  refine Set.Subset.antisymm hsub ?_
  intro y hy
  rw [Set.mem_singleton_iff.mp hy, ← hx0]
  exact hx

/-- Global Nakayama vanishing on an `(m, n)`-hypermodule `M`: if `Set.univ = smulTwoSet Q Set.univ`
and every `n`-ary product of elements of `Q` is `0`, then every element of `M` equals `0`. -/
theorem eq_zero_of_univ_eq_smulTwoSet (Q : Set A)
    (hM : (Set.univ : Set M) = smulTwoSet Q Set.univ)
    (hQ : NAry.opSet hmul (fun _ ↦ Q) ⊆ ({0} : Set A))
    (x : M) : x = 0 := by
  have hx : x ∈ ({0} : Set M) :=
    subset_singleton_zero_of_eq_smulTwoSet Q Set.univ hM hQ (Set.mem_univ x)
  exact Set.mem_singleton_iff.mp hx

end Calculus

/-! ### Section 4: Self-Hypermodule Construction and Non-Vacuity Witness -/

section SelfModule
open CommKrasnerMNHyperring NAryHyperAdd

private lemma iUnion_singleton_eq_hyperopSet_singleton {α β : Type*} {m : ℕ}
    (s : Set α) (g : α → β) (f : (Fin m → β) → Set β) (x : Fin m → α)
    (hdist : g '' s = f (fun k : Fin m ↦ g (x k))) :
    (⋃ y ∈ s, ({g y} : Set β)) =
      NAry.hyperopSet f (fun k : Fin m ↦ ({g (x k)} : Set β)) := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, NAry.mem_hyperopSet_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hz : g y ∈ f (fun k : Fin m ↦ g (x k)) := hdist ▸ ⟨y, hy, rfl⟩
    exact ⟨fun k ↦ g (x k), fun _ ↦ rfl, hz⟩
  · rintro ⟨w, hw, hz⟩
    have hweq : w = fun k : Fin m ↦ g (x k) := funext hw
    rw [hweq, ← hdist] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, rfl⟩

private lemma self_opAssocSlice_left {A : Type*} {n : ℕ} (hn : 2 ≤ n)
    (g : (Fin n → A) → A) (i : Fin (n - 1)) (v : Fin (2 * n - 2) → A) (x : A) :
    NAry.opAssocSlice ⟨i.val, by omega⟩ g
      (fun t : Fin (2 * n - 1) ↦ if h : t.val < 2 * n - 2 then v ⟨t.val, h⟩ else x) =
      g (snoc (assocSlice hn i g v) x) := by
  rw [NAry.opAssocSlice_def]
  refine congrArg g (funext fun k ↦ ?_)
  dsimp only
  by_cases hkn : k.val < n - 1
  · rw [snoc_lt _ _ hkn]
    by_cases hki : k.val < i.val
    · have hk2 : k.val < 2 * n - 2 := by omega
      simp [hki, hk2]
    · by_cases hkeq : k.val = i.val
      · have hkeqFin : (⟨k.val, hkn⟩ : Fin (n - 1)) = i := Fin.ext hkeq
        rw [ite_eq_right hki, ite_eq_left hkeq, hkeqFin, assocSlice_self]
        refine congrArg g (funext fun r ↦ ?_)
        have hir2 : i.val + r.val < 2 * n - 2 := by omega
        simp [hir2]
      · have hgt : i.val < k.val := by omega
        have hkn2 : k.val + n - 1 < 2 * n - 2 := by omega
        simp [hki, hkeq, hgt, hkn2]
  · have hkn_eq : k.val = n - 1 := by omega
    have hk_last : k = ⟨n - 1, by omega⟩ := Fin.ext hkn_eq
    rw [hk_last, snoc_last (by omega : 1 ≤ n)]
    have hki : ¬ (n - 1 : ℕ) < i.val := by omega
    have hkeq : (n - 1 : ℕ) ≠ i.val := by omega
    have hnot2 : ¬ ((n - 1) + n - 1 < 2 * n - 2) := by omega
    simp [hki, hkeq, hnot2]

private lemma self_opAssocSlice_right {A : Type*} {n : ℕ} (hn : 2 ≤ n)
    (g : (Fin n → A) → A) (v : Fin (2 * n - 2) → A) (x : A) :
    NAry.opAssocSlice ⟨n - 1, by omega⟩ g
      (fun t : Fin (2 * n - 1) ↦ if h : t.val < 2 * n - 2 then v ⟨t.val, h⟩ else x) =
      g (snoc (fun k : Fin (n - 1) ↦ v ⟨k.val, by omega⟩)
        (g (snoc (fun k : Fin (n - 1) ↦ v ⟨n - 1 + k.val, by omega⟩) x))) := by
  rw [NAry.opAssocSlice_def]
  refine congrArg g (funext fun k ↦ ?_)
  dsimp only
  by_cases hkn : k.val < n - 1
  · have hk2 : k.val < 2 * n - 2 := by omega
    simp [hkn, hk2]
  · have hkn_eq : k.val = n - 1 := by omega
    have hk_last : k = ⟨n - 1, by omega⟩ := Fin.ext hkn_eq
    rw [hk_last, snoc_last (by omega : 1 ≤ n)]
    have hkj : ¬ (n - 1 : ℕ) < n - 1 := by omega
    rw [ite_eq_right hkj, ite_eq_left rfl]
    refine congrArg g (funext fun r ↦ ?_)
    by_cases hrn : r.val < n - 1
    · have hjr2 : (n - 1) + r.val < 2 * n - 2 := by omega
      simp [hrn, hjr2]
    · have hrn_eq : r.val = n - 1 := by omega
      have hr_last : r = ⟨n - 1, by omega⟩ := Fin.ext hrn_eq
      rw [hr_last, snoc_last (by omega : 1 ≤ n)]
      have hnot2 : ¬ ((n - 1) + (n - 1) < 2 * n - 2) := by omega
      simp [hnot2]

/-- Canonical `(m, n)`-hypermodule structure on any commutative Krasner `(m, n)`-hyperring `A`
over itself, with scalar hyperaction `smul a x = {hmul (a_0, ..., a_{n - 2}, x)}`. -/
instance self {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n] :
    MNModule A A m n where
  smul a x := {hmul (snoc a x)}
  smul_nonempty a x := ⟨_, rfl⟩
  smul_hadd a x := by
    have hn : 2 ≤ n := two_le_mul A
    let in1 : Fin n := ⟨n - 1, by omega⟩
    have hupd : ∀ y : A, snoc a y = Function.update (snoc a 0) in1 y :=
      fun y ↦ (snoc_update_last (by omega : 1 ≤ n) a 0 y).symm
    have hdist := hmul_hadd in1 (snoc a 0) x
    simp_rw [← hupd] at hdist
    exact iUnion_singleton_eq_hyperopSet_singleton (hadd x) (fun y ↦ hmul (snoc a y)) hadd x hdist
  hadd_smul i a b x := by
    have hn : 2 ≤ n := two_le_mul A
    let i' : Fin n := ⟨i.val, by omega⟩
    have hupd : ∀ u : A,
        snoc (Function.update a i u) x = Function.update (snoc a x) i' u :=
      fun u ↦ (snoc_update_init a x i u).symm
    have hdist := hmul_hadd i' (snoc a x) b
    simp_rw [← hupd] at hdist
    exact iUnion_singleton_eq_hyperopSet_singleton (hadd b)
      (fun u ↦ hmul (snoc (Function.update a i u) x)) hadd b hdist
  smul_assoc i v x := by
    have hn : 2 ≤ n := two_le_mul A
    let w : Fin (2 * n - 1) → A := fun t ↦
      if h : t.val < 2 * n - 2 then v ⟨t.val, h⟩ else x
    let i' : Fin n := ⟨i.val, by omega⟩
    let jn1 : Fin n := ⟨n - 1, by omega⟩
    have hij : i' < jn1 := by
      simp [i', jn1, Fin.lt_def]
    have hassoc := hmul_assoc i' jn1 hij w
    have hmul_eq : hmul (snoc (assocSlice hn i hmul v) x) =
        hmul (snoc (fun k : Fin (n - 1) ↦ v ⟨k.val, by omega⟩)
          (hmul (snoc (fun k : Fin (n - 1) ↦ v ⟨n - 1 + k.val, by omega⟩) x))) :=
      (self_opAssocSlice_left hn hmul i v x).symm.trans
        (hassoc.trans (self_opAssocSlice_right hn hmul v x))
    ext z
    simp [hmul_eq]
  smul_zero i a x hi := by
    have hn : 2 ≤ n := two_le_mul A
    have h0 : hmul (snoc a x) = 0 := by
      refine hmul_zero (snoc a x) ⟨⟨i.val, by omega⟩, ?_⟩
      simp [hi]
    rw [h0]

/-- Evaluation of `MNModule.smul` on the self-hypermodule `MNModule.self`. -/
@[simp] theorem self_smul {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (a : Fin (n - 1) → A) (x : A) :
    smul a x = {hmul (snoc a x)} := rfl

/-- Evaluation of `MNModule.smulTwo` on the self-hypermodule `MNModule.self`. -/
@[simp] theorem self_smulTwo {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (a x : A) :
    smulTwo a x = {mulTwo a x} := by
  have hn : 2 ≤ n := two_le_mul A
  rw [smulTwo_def, self_smul, mulTwo_def]
  congr 1
  have hcomp := twoSlot_comp_swap_one_last hn a x
  have hsub : snoc (NAry.oneSlot (n - 1) a 1) x =
      fun r : Fin n ↦ if r.val = 0 then a else if r.val = n - 1 then x else 1 := by
    ext r
    by_cases hr0 : r.val = 0
    · have hrlt : r.val < n - 1 := by omega
      rw [snoc_lt _ _ hrlt]
      have hr_eq : (⟨r.val, hrlt⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq, NAry.oneSlot_mk_zero]
      simp [hr0]
    · by_cases hrn : r.val = n - 1
      · have hr_eq : r = ⟨n - 1, by omega⟩ := Fin.ext hrn
        rw [hr_eq, snoc_last (by omega : 1 ≤ n)]
        split_ifs <;> first | rfl | omega
      · have hrlt : r.val < n - 1 := by omega
        have hrpos : 0 < r.val := by omega
        rw [snoc_lt _ _ hrlt, @NAry.oneSlot_of_pos A (n - 1) a 1 ⟨r.val, hrlt⟩ hrpos]
        simp [hr0, hrn]
  rw [hsub, ← hcomp, hmul_comm _ (NAry.twoSlot n a x 1)]

end SelfModule

end MNModule

/-- Non-vacuity witness: for every `m ≥ 2` and `n ≥ 2`, `DiscreteMN ℤ m n` is a nontrivial
commutative Krasner `(m, n)`-hyperring admitting a nontrivial `(m, n)`-hypermodule structure over
itself. -/
theorem exists_mnModule {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (A M : Type), Nontrivial A ∧ Nontrivial M ∧
      Nonempty (Σ' (_ : CommKrasnerMNHyperring A m n), MNModule A M m n) := by
  let instRing : CommKrasnerMNHyperring (DiscreteMN ℤ m n) m n :=
    DiscreteMN.commKrasnerMNHyperring hm hn
  exact ⟨DiscreteMN ℤ m n, DiscreteMN ℤ m n, inferInstance, inferInstance,
    ⟨⟨instRing, @MNModule.self (DiscreteMN ℤ m n) m n instRing⟩⟩⟩
