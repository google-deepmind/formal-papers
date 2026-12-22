/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Perm.FirstReturn.Orbit

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# First-Return Splicing of Acyclic Partial Bijections

This module develops acyclic partial bijections $f : T \xrightarrow{\sim} A$ between finite
subsets $T, A \subseteq \alpha$, the deterministic chain-exit bijection `Equiv.Perm.chainExit`
from $\{x : \alpha \mid x \notin A\}$ onto $\{y : \alpha \mid y \notin T\}$, and the
first-return splicing equivalence `Equiv.Perm.splicingPermEquiv` identifying permutations
$w \in \mathrm{Perm}(\alpha)$ extending $f$ with permutations of $\{x : \alpha \mid x \notin A\}$
while preserving cycle orbit counts (`Equiv.Perm.orbitCount_firstReturn_compl_eq_of_extends`) and
single-cycle extensions (`Equiv.Perm.splicingCycleEquiv`). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Equiv.Perm.PartialBijStep`: one-step transition relation induced by a partial bijection
  `f : T ≃ A`.
- `Equiv.Perm.IsAcyclicPartialBij`: acyclicity predicate asserting `PartialBijStep f` has no
  directed cycles.
- `Equiv.Perm.chainStep`, `Equiv.Perm.chainExitTime`, `Equiv.Perm.chainExit`: totalized step map,
  exit-time bound, and canonical chain-exit bijection `{x : α // x ∉ A} ≃ {y : α // y ∉ T}`.
- `Equiv.Perm.splicingPerm`, `Equiv.Perm.splicingPermEquiv`, `Equiv.Perm.splicingCycleEquiv`:
  spliced permutation extending `f`, first-return splicing equivalence, and single-cycle
  restriction.

## Main results

- `Equiv.Perm.IsAcyclicPartialBij.symm`, `Equiv.Perm.IsAcyclicPartialBij.exists_iterate_notMem`:
  inversion stability and finite exit bound for acyclic partial bijections.
- `Equiv.Perm.exists_inv_pow_notMem_of_extends`,
  `Equiv.Perm.firstReturnTime_compl_eq_chainExitTime_add_one`,
  `Equiv.Perm.firstReturn_compl_apply`: orbit-meeting property and first-return evaluation on
  `{x : α // x ∉ A}`.
- `Equiv.Perm.firstReturn_compl_splicingPerm`, `Equiv.Perm.splicingPerm_firstReturn_compl`,
  `Equiv.Perm.orbitCount_firstReturn_compl_eq_of_extends`: two-sided inverse identities for
  splicing and cycle-orbit count preservation under first return.
- `Equiv.Perm.card_splicingCycle_fin_four`, `Equiv.Perm.not_isAcyclicPartialBij_swap_fin_four`:
  explicit single-cycle count and non-acyclic counterexample on `Fin 4`.

## References

- M. Kac, "On the notion of recurrence in discrete stochastic processes", *Bulletin of the
  American Mathematical Society* **53** (1947), no. 10, 1002–1010,
  `doi:10.1090/s0002-9904-1947-08927-8`.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, Cambridge Studies in Advanced
  Mathematics, Cambridge University Press, 1997, `doi:10.1017/cbo9780511805967`.
- D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN `0-201-89683-4`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, Springer,
  1996, `doi:10.1007/978-1-4612-0731-3`.
* Holden Mui, *Coalescence Probabilities of Cycle Products*, arXiv:2409.01415 (2024) (source
  licensed under CC BY 4.0).

## Tags

permutation, first-return map, partial bijection, acyclic, splicing, orbit count
-/

public section

namespace Equiv.Perm

/-! ### 1. Acyclic Partial Bijections and Chain-Exit Bijection -/

section AcyclicChainExit

variable {α : Type*}

/-- One-step directed transition relation induced by a partial bijection `f : T ≃ A` between
finsets `T, A : Finset α`: `PartialBijStep f x y` holds when `x ∈ T` and `f ⟨x, hx⟩ = y`. -/
@[expose] def PartialBijStep {T A : Finset α} (f : T ≃ A) (x y : α) : Prop :=
  ∃ hx : x ∈ T, (f ⟨x, hx⟩).val = y

/-- Definitional expansion of `Equiv.Perm.PartialBijStep`. -/
theorem partialBijStep_def {T A : Finset α} (f : T ≃ A) (x y : α) :
    PartialBijStep f x y ↔ ∃ hx : x ∈ T, (f ⟨x, hx⟩).val = y :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.PartialBijStep`. -/
theorem partialBijStep_iff {T A : Finset α} (f : T ≃ A) (x y : α) :
    PartialBijStep f x y ↔ ∃ hx : x ∈ T, (f ⟨x, hx⟩).val = y :=
  Iff.rfl

/-- The step relation of `f.symm` is the converse of `PartialBijStep f`. -/
theorem partialBijStep_symm_iff {T A : Finset α} (f : T ≃ A) (y x : α) :
    PartialBijStep f.symm y x ↔ PartialBijStep f x y := by
  constructor
  · rintro ⟨hy, rfl⟩
    exact ⟨(f.symm ⟨y, hy⟩).property, congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨(f ⟨x, hx⟩).property, congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)⟩

/-- Transitive closure of `PartialBijStep f.symm` is the converse of transitive closure of
`PartialBijStep f`. -/
theorem transGen_partialBijStep_symm_iff {T A : Finset α} (f : T ≃ A) (y x : α) :
    Relation.TransGen (PartialBijStep f.symm) y x ↔ Relation.TransGen (PartialBijStep f) x y := by
  have h : PartialBijStep f.symm = Function.swap (PartialBijStep f) := by
    ext u v
    exact partialBijStep_symm_iff f u v
  rw [h, Relation.transGen_swap]

/-- A partial bijection `f : T ≃ A` is acyclic if its transitive step closure contains no
directed cycle. -/
@[expose] def IsAcyclicPartialBij {T A : Finset α} (f : T ≃ A) : Prop :=
  ∀ x : α, ¬ Relation.TransGen (PartialBijStep f) x x

/-- Definitional expansion of `Equiv.Perm.IsAcyclicPartialBij`. -/
theorem isAcyclicPartialBij_def {T A : Finset α} (f : T ≃ A) :
    IsAcyclicPartialBij f ↔ ∀ x : α, ¬ Relation.TransGen (PartialBijStep f) x x :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.IsAcyclicPartialBij`. -/
theorem isAcyclicPartialBij_iff {T A : Finset α} (f : T ≃ A) :
    IsAcyclicPartialBij f ↔ ∀ x : α, ¬ Relation.TransGen (PartialBijStep f) x x :=
  Iff.rfl

/-- The inverse of an acyclic partial bijection is acyclic. -/
theorem IsAcyclicPartialBij.symm {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) :
    IsAcyclicPartialBij f.symm := fun x hcyc ↦
  hf x ((transGen_partialBijStep_symm_iff f x x).mp hcyc)

/-- Symmetry equivalence for acyclicity of a partial bijection and its inverse. -/
theorem isAcyclicPartialBij_symm {T A : Finset α} (f : T ≃ A) :
    IsAcyclicPartialBij f.symm ↔ IsAcyclicPartialBij f :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

section ChainStep

variable [DecidableEq α]

/-- Totalized one-step transition along `f : T ≃ A`, acting as the identity off `T`. -/
@[expose] def chainStep {T A : Finset α} (f : T ≃ A) (x : α) : α :=
  if hx : x ∈ T then (f ⟨x, hx⟩).val else x

/-- Definitional expansion of `Equiv.Perm.chainStep`. -/
theorem chainStep_def {T A : Finset α} (f : T ≃ A) (x : α) :
    chainStep f x = if hx : x ∈ T then (f ⟨x, hx⟩).val else x :=
  rfl

/-- On `x ∈ T`, `Equiv.Perm.chainStep` evaluates to `(f ⟨x, hx⟩).1`. -/
@[simp, grind =]
theorem chainStep_of_mem {T A : Finset α} (f : T ≃ A) {x : α} (hx : x ∈ T) :
    chainStep f x = (f ⟨x, hx⟩).val :=
  dite_eq_left hx

/-- Off `T`, `Equiv.Perm.chainStep` fixes `x`. -/
@[simp, grind =]
theorem chainStep_of_notMem {T A : Finset α} (f : T ≃ A) {x : α} (hx : x ∉ T) :
    chainStep f x = x :=
  dite_eq_right hx

private lemma iterate_chainStep_transGen_of_mem {T A : Finset α} (f : T ≃ A) (x : α) (a : ℕ)
    (m : ℕ) (hm : 0 < m) (hmem : ∀ j < m, (chainStep f)^[a + j] x ∈ T) :
    Relation.TransGen (PartialBijStep f) ((chainStep f)^[a] x) ((chainStep f)^[a + m] x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have ha : (chainStep f)^[a + m] x ∈ T := hmem m (Nat.lt_succ_self m)
    have hstep : PartialBijStep f ((chainStep f)^[a + m] x) ((chainStep f)^[a + (m + 1)] x) := by
      refine ⟨ha, ?_⟩
      rw [← chainStep_of_mem f ha, ← Nat.add_assoc, Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa using Relation.TransGen.single hstep
    · exact Relation.TransGen.tail (ih hmpos fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)) hstep

/-- Every element exits `T` within `T.card` steps of iterating an acyclic partial bijection `f`. -/
theorem IsAcyclicPartialBij.exists_iterate_notMem {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) (x : α) :
    ∃ k ≤ T.card, (chainStep f)^[k] x ∉ T := by
  by_contra h
  push Not at h
  let g : Fin (T.card + 1) → T :=
      fun i ↦ ⟨(chainStep f)^[i.val] x, h i.val (Nat.le_of_lt_succ i.isLt)⟩
  have hlt : Fintype.card T < Fintype.card (Fin (T.card + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hnot_lt : ∀ a b : Fin (T.card + 1), a.val < b.val → g a = g b → False :=
    fun a b hab heq' ↦ by
      have hval : (chainStep f)^[a.val] x = (chainStep f)^[b.val] x := congrArg Subtype.val heq'
      have hcyc := iterate_chainStep_transGen_of_mem f x a.val (b.val -
          a.val) (Nat.sub_pos_of_lt hab)
        fun d _ ↦ h (a.val + d) (by omega)
      rw [Nat.add_sub_cancel' hab.le, ← hval] at hcyc
      exact hf ((chainStep f)^[a.val] x) hcyc
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hijlt | hjilt
  · exact hnot_lt i j hijlt heq
  · exact hnot_lt j i hjilt heq.symm

/-- Least step `k ≥ 0` at which iterating `chainStep f` from `x` exits `T`. -/
@[expose] def chainExitTime {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : α) : ℕ :=
  Nat.find ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2)

/-- Definitional expansion of `Equiv.Perm.chainExitTime`. -/
theorem chainExitTime_def {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f) (x : α) :
    chainExitTime f hf x = Nat.find ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2) :=
  rfl

/-- After `chainExitTime f hf x` steps, the iterate has exited `T`. -/
theorem iterate_chainStep_chainExitTime_notMem {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) (x : α) :
    (chainStep f)^[chainExitTime f hf x] x ∉ T :=
  Nat.find_spec ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2)

/-- Before `chainExitTime f hf x`, all iterates remain in `T`. -/
theorem iterate_chainStep_mem_of_lt_chainExitTime {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) {x : α} {k : ℕ} (hk : k < chainExitTime f hf x) :
    (chainStep f)^[k] x ∈ T := by
  by_contra hnot
  exact Nat.find_min ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2) hk hnot

/-- Minimality characterization of `Equiv.Perm.chainExitTime`. -/
theorem chainExitTime_eq_iff {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : α) {k : ℕ} :
    chainExitTime f hf x = k ↔
      (chainStep f)^[k] x ∉ T ∧ ∀ j < k, (chainStep f)^[j] x ∈ T := by
  refine ⟨fun h ↦ h ▸ ⟨iterate_chainStep_chainExitTime_notMem f hf x,
    fun _ hj ↦ iterate_chainStep_mem_of_lt_chainExitTime f hf hj⟩, fun ⟨hk, hlt⟩ ↦ ?_⟩
  refine le_antisymm (Nat.find_min' ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2) hk) ?_
  exact Nat.le_of_not_lt fun hlt' ↦ iterate_chainStep_chainExitTime_notMem f hf x (hlt _ hlt')

/-- `chainExitTime f hf x = 0` if and only if `x ∉ T`. -/
@[simp, grind =]
theorem chainExitTime_eq_zero_iff {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : α) :
    chainExitTime f hf x = 0 ↔ x ∉ T := by
  rw [chainExitTime_eq_iff]
  simp

private lemma iterate_chainStep_mem_codomain_of_pos {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) {x : α} {k : ℕ} (hk₀ : 0 < k)
    (hk : k ≤ chainExitTime f hf x) :
    (chainStep f)^[k] x ∈ A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have hm : (chainStep f)^[m] x ∈ T := iterate_chainStep_mem_of_lt_chainExitTime f hf (by omega)
  rw [Function.iterate_succ_apply', chainStep_of_mem f hm]
  exact (f ⟨(chainStep f)^[m] x, hm⟩).property

private lemma iterate_chainStep_symm_cancel {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) (x : α) :
    ∀ m ≤ chainExitTime f hf x,
      (chainStep f.symm)^[m] ((chainStep f)^[chainExitTime f hf x] x) =
        (chainStep f)^[chainExitTime f hf x - m] x := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ chainExitTime f hf x := Nat.le_of_succ_le hm
    have ih' := ih hm'
    have hstep : chainExitTime f hf x - m = (chainExitTime f hf x - (m + 1)) + 1 := by omega
    have hu : (chainStep f)^[chainExitTime f hf x - (m + 1)] x ∈ T :=
      iterate_chainStep_mem_of_lt_chainExitTime f hf (by omega)
    have hfu : (f ⟨(chainStep f)^[chainExitTime f hf x - (m + 1)] x, hu⟩).val ∈ A :=
      (f ⟨_, hu⟩).property
    rw [Function.iterate_succ_apply', ih', hstep, Function.iterate_succ_apply',
      chainStep_of_mem f hu, chainStep_of_mem f.symm hfu]
    exact congrArg Subtype.val (f.symm_apply_apply ⟨_, hu⟩)

private lemma chainExitTime_symm_iterate_chainStep {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) {x : α} (hx : x ∉ A) :
    chainExitTime f.symm hf.symm ((chainStep f)^[chainExitTime f hf x] x) =
      chainExitTime f hf x := by
  rw [chainExitTime_eq_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [iterate_chainStep_symm_cancel f hf x _ le_rfl, Nat.sub_self, Function.iterate_zero_apply]
    exact hx
  · rw [iterate_chainStep_symm_cancel f hf x j hj.le]
    exact iterate_chainStep_mem_codomain_of_pos f hf (Nat.sub_pos_of_lt hj) (Nat.sub_le _ j)

/-- Canonical chain-exit bijection `{x : α // x ∉ A} ≃ {y : α // y ∉ T}` sending each entry point
outside `A` to the unique exit point outside `T` reached by iterating `f`. -/
@[expose] def chainExit {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f) :
    {x : α // x ∉ A} ≃ {y : α // y ∉ T} where
  toFun x :=
    ⟨(chainStep f)^[chainExitTime f hf x.val] x.val,
      iterate_chainStep_chainExitTime_notMem f hf x.val⟩
  invFun y :=
    ⟨(chainStep f.symm)^[chainExitTime f.symm hf.symm y.val] y.val,
      iterate_chainStep_chainExitTime_notMem f.symm hf.symm y.val⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [chainExitTime_symm_iterate_chainStep f hf x.property,
      iterate_chainStep_symm_cancel f hf x.val _ le_rfl, Nat.sub_self, Function.iterate_zero_apply]
  right_inv y := Subtype.ext <| by
    dsimp only
    let z := (chainStep f.symm)^[chainExitTime f.symm hf.symm y.val] y.val
    have htime : chainExitTime f hf z = chainExitTime f.symm hf.symm y.val :=
      chainExitTime_symm_iterate_chainStep f.symm hf.symm y.property
    rw [htime]
    have hcan := iterate_chainStep_symm_cancel f.symm hf.symm y.val
      (chainExitTime f.symm hf.symm y.val) le_rfl
    simpa [z, Nat.sub_self] using hcan

/-- Underlying value of `Equiv.Perm.chainExit` at `x`. -/
@[simp, grind =]
theorem chainExit_apply_coe {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : {x : α // x ∉ A}) :
    ((chainExit f hf x : {y : α // y ∉ T}) : α) = (chainStep f)^[chainExitTime f hf x.val] x.val :=
  rfl

/-- Underlying value of `(Equiv.Perm.chainExit f hf).symm` at `y`. -/
@[simp, grind =]
theorem chainExit_symm_apply_coe {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (y : {y : α // y ∉ T}) :
    (((chainExit f hf).symm y : {x : α // x ∉ A}) : α) =
      (chainStep f.symm)^[chainExitTime f.symm hf.symm y.val] y.val :=
  rfl

/-- Evaluating `chainExitTime f.symm` at `chainExit f hf x` equals `chainExitTime f hf x`. -/
@[grind =]
theorem chainExitTime_symm_chainExit {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : {x : α // x ∉ A}) :
    chainExitTime f.symm hf.symm (chainExit f hf x).val = chainExitTime f hf x.val :=
  chainExitTime_symm_iterate_chainStep f hf x.property

end ChainStep

end AcyclicChainExit

/-! ### 2. Splicing Bijection and Cycle-Count Preservation -/

section SplicingHelpers

variable {α : Type*}

private lemma symm_apply_of_extends {T A : Finset α} {f : T ≃ A} {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) {y : α} (hy : y ∈ A) :
    w⁻¹ y = (f.symm ⟨y, hy⟩).val := by
  apply w.injective
  change w (w.symm y) = w (f.symm ⟨y, hy⟩).val
  rw [w.apply_symm_apply, hw (f.symm ⟨y, hy⟩)]
  exact (congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)).symm

private lemma apply_notMem_of_extends {T A : Finset α} {f : T ≃ A} {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) {y : α} (hy : y ∉ T) :
    w y ∉ A := by
  intro hmem
  let x := f.symm ⟨w y, hmem⟩
  have heq : w x.val = w y := by
    rw [hw x]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨w y, hmem⟩)
  exact hy ((w.injective heq) ▸ x.property)

/-- Every element `z : α` reaches `{a // a ∉ A}` along backward iterates of any permutation `w`
extending an acyclic partial bijection `f : T ≃ A`. -/
theorem exists_inv_pow_notMem_of_extends {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) (z : α) :
    ∃ m : ℕ, ((w⁻¹ : Perm α) ^ m) z ∉ A := by
  classical
  have step : ∀ k ≤ chainExitTime f.symm hf.symm z,
      ((w⁻¹ : Perm α) ^ k) z = (chainStep f.symm)^[k] z := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : (chainStep f.symm)^[k] z ∈ A :=
        iterate_chainStep_mem_of_lt_chainExitTime f.symm hf.symm hk
      rw [pow_succ', mul_apply, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply',
        chainStep_of_mem f.symm hmem, symm_apply_of_extends hw hmem]
  refine ⟨chainExitTime f.symm hf.symm z, ?_⟩
  rw [step _ le_rfl]
  exact iterate_chainStep_chainExitTime_notMem f.symm hf.symm z

end SplicingHelpers

section SplicingEquiv

variable {α : Type*} [DecidableEq α]

/-- Spliced permutation `w_σ ∈ Perm α` extending an acyclic partial bijection `f : T ≃ A` on `T`
and acting as `σ ∘ (chainExit f hf).symm` on `{y // y ∉ T}`. -/
@[expose] def splicingPerm {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) : Perm α where
  toFun x :=
    if hx : x ∈ T then (f ⟨x, hx⟩).val else (σ ((chainExit f hf).symm ⟨x, hx⟩)).val
  invFun y :=
    if hy : y ∈ A then (f.symm ⟨y, hy⟩).val else (chainExit f hf (σ.symm ⟨y, hy⟩)).val
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ T
    · have hmem : (f ⟨x, hx⟩).val ∈ A := (f ⟨x, hx⟩).property
      rw [dite_eq_left hx, dite_eq_left hmem]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)
    · have hna : (σ ((chainExit f hf).symm ⟨x, hx⟩)).val ∉ A := (σ _).property
      rw [dite_eq_right hx, dite_eq_right hna]
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv y := by
    dsimp only
    by_cases hy : y ∈ A
    · have hmem : (f.symm ⟨y, hy⟩).val ∈ T := (f.symm ⟨y, hy⟩).property
      rw [dite_eq_left hy, dite_eq_left hmem]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)
    · have hnt : (chainExit f hf (σ.symm ⟨y, hy⟩)).val ∉ T := (chainExit f hf _).property
      rw [dite_eq_right hy, dite_eq_right hnt]
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Definitional expansion of `Equiv.Perm.splicingPerm`. -/
theorem splicingPerm_def {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) (x : α) :
    splicingPerm f hf σ x =
      if hx : x ∈ T then (f ⟨x, hx⟩).val else (σ ((chainExit f hf).symm ⟨x, hx⟩)).val :=
  rfl

/-- On `T`, `Equiv.Perm.splicingPerm` agrees with `f`. -/
@[simp, grind =]
theorem splicingPerm_apply_of_mem {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) {x : α} (hx : x ∈ T) :
    splicingPerm f hf σ x = (f ⟨x, hx⟩).val :=
  dite_eq_left hx

/-- Outside `T`, `Equiv.Perm.splicingPerm` evaluates to `σ ((chainExit f hf).symm ⟨x, hx⟩)`. -/
@[simp, grind =]
theorem splicingPerm_apply_of_notMem {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) {x : α} (hx : x ∉ T) :
    splicingPerm f hf σ x = (σ ((chainExit f hf).symm ⟨x, hx⟩)).val :=
  dite_eq_right hx

/-- On `A`, `(splicingPerm f hf σ)⁻¹` agrees with `f.symm`. -/
@[simp, grind =]
theorem splicingPerm_symm_apply_of_mem {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) {y : α} (hy : y ∈ A) :
    (splicingPerm f hf σ)⁻¹ y = (f.symm ⟨y, hy⟩).val :=
  symm_apply_of_extends (fun x ↦ splicingPerm_apply_of_mem f hf σ x.property) hy

/-- Outside `A`, `(splicingPerm f hf σ)⁻¹` evaluates to `chainExit f hf (σ.symm ⟨y, hy⟩)`. -/
@[simp, grind =]
theorem splicingPerm_symm_apply_of_notMem {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) {y : α} (hy : y ∉ A) :
    (splicingPerm f hf σ)⁻¹ y = (chainExit f hf (σ.symm ⟨y, hy⟩)).val := by
  apply (splicingPerm f hf σ).injective
  change (splicingPerm f hf σ) ((splicingPerm f hf σ).symm y) =
    (splicingPerm f hf σ) (chainExit f hf (σ.symm ⟨y, hy⟩)).val
  rw [(splicingPerm f hf σ).apply_symm_apply,
    splicingPerm_apply_of_notMem f hf σ (chainExit f hf _).property,
    Subtype.coe_eta, (chainExit f hf).symm_apply_apply, σ.apply_symm_apply]

private lemma pow_apply_eq_iterate_chainStep_of_extends {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) (x : α) :
    ∀ k ≤ chainExitTime f hf x, (w ^ k) x = (chainStep f)^[k] x := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : (chainStep f)^[k] x ∈ T := iterate_chainStep_mem_of_lt_chainExitTime f hf hk
    rw [pow_succ', mul_apply, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply',
      chainStep_of_mem f hmem, hw ⟨_, hmem⟩]

section FiniteSplicing

variable [Finite α]

/-- If `w : Perm α` extends `f : T ≃ A`, the first-return time of `x ∉ A` to `{a | a ∉ A}` under
`w` equals `chainExitTime f hf x.1 + 1`. -/
theorem firstReturnTime_compl_eq_chainExitTime_add_one {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val)
    (x : {a : α // a ∉ A}) :
    w.firstReturnTime (· ∉ A) x = chainExitTime f hf x.val + 1 := by
  rw [firstReturnTime_eq_iff]
  refine ⟨Nat.succ_pos _, ?_, fun k hk₀ hk ↦ ?_⟩
  · rw [pow_succ', mul_apply, pow_apply_eq_iterate_chainStep_of_extends hf hw x.val _ le_rfl]
    exact apply_notMem_of_extends hw (iterate_chainStep_chainExitTime_notMem f hf x.val)
  · rw [pow_apply_eq_iterate_chainStep_of_extends hf hw x.val k (Nat.lt_succ_iff.mp hk)]
    exact not_not.mpr
      (iterate_chainStep_mem_codomain_of_pos f hf hk₀ (Nat.lt_succ_iff.mp hk))

/-- For any `w : Perm α` extending `f : T ≃ A`, the induced first-return permutation on
`{a // a ∉ A}` maps `x` to `w (chainExit f hf x).1`. -/
theorem firstReturn_compl_apply {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f)
    {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) (x : {a : α // a ∉ A}) :
    ((w.firstReturn (· ∉ A) x : {a : α // a ∉ A}) : α) = w (chainExit f hf x).val := by
  rw [coe_firstReturn_apply, firstReturnTime_compl_eq_chainExitTime_add_one hf hw x,
    pow_succ', mul_apply, pow_apply_eq_iterate_chainStep_of_extends hf hw x.val _ le_rfl,
    chainExit_apply_coe]

/-- Taking first return to `{a // a ∉ A}` of `splicingPerm f hf σ` recovers `σ`. -/
@[simp]
theorem firstReturn_compl_splicingPerm {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (σ : Perm {x : α // x ∉ A}) :
    (splicingPerm f hf σ).firstReturn (· ∉ A) = σ := by
  ext x
  rw [firstReturn_compl_apply hf (fun y ↦ splicingPerm_apply_of_mem f hf σ y.property) x,
    splicingPerm_apply_of_notMem f hf σ (chainExit f hf x).property,
    Subtype.coe_eta, (chainExit f hf).symm_apply_apply]

/-- Re-splicing the first-return permutation `w.firstReturn (· ∉ A)` recovers `w`. -/
theorem splicingPerm_firstReturn_compl {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) :
    splicingPerm f hf (w.firstReturn (· ∉ A)) = w := by
  ext y
  by_cases hy : y ∈ T
  · rw [splicingPerm_apply_of_mem f hf _ hy, hw ⟨y, hy⟩]
  · rw [splicingPerm_apply_of_notMem f hf _ hy, firstReturn_compl_apply hf hw,
      (chainExit f hf).apply_symm_apply]

/-- **First-Return Splicing Bijection**: permutations `w : Perm α` extending an acyclic partial
bijection `f : T ≃ A` are in explicit bijection with `Perm {x : α // x ∉ A}` via first return
onto `{x : α // x ∉ A}`. -/
@[expose] def splicingPermEquiv {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f) :
    {w : Perm α // ∀ x : T, w x.val = (f x).val} ≃ Perm {x : α // x ∉ A} where
  toFun w := w.val.firstReturn (· ∉ A)
  invFun σ := ⟨splicingPerm f hf σ, fun x ↦ splicingPerm_apply_of_mem f hf σ x.property⟩
  left_inv w := Subtype.ext (splicingPerm_firstReturn_compl f hf w.property)
  right_inv σ := firstReturn_compl_splicingPerm f hf σ

/-- Forward evaluation of `Equiv.Perm.splicingPermEquiv`. -/
@[simp, grind =]
theorem splicingPermEquiv_apply {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (w : {w : Perm α // ∀ x : T, w x.val = (f x).val}) :
    splicingPermEquiv f hf w = w.val.firstReturn (· ∉ A) :=
  rfl

/-- Inverse evaluation of `Equiv.Perm.splicingPermEquiv`. -/
@[simp, grind =]
theorem splicingPermEquiv_symm_apply_coe {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) (σ : Perm {x : α // x ∉ A}) :
    ((splicingPermEquiv f hf).symm σ : Perm α) = splicingPerm f hf σ :=
  rfl

/-- Any permutation `w` extending an acyclic partial bijection `f : T ≃ A` has the same number of
cycle orbits as its induced first-return permutation `w.firstReturn (· ∉ A)`. -/
theorem orbitCount_firstReturn_compl_eq_of_extends {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) :
    TauCeti.orbitCount (w.firstReturn (· ∉ A)) = TauCeti.orbitCount w := by
  classical
  let instFintype : Fintype α := Fintype.ofFinite α
  rw [← card_orbitsFinset, ← card_orbitsFinset, card_orbitsFinset_firstReturn]
  congr 1
  ext O
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hO
  obtain ⟨z, rfl⟩ := mem_orbitsFinset.mp hO
  obtain ⟨m, hm⟩ := exists_inv_pow_notMem_of_extends hf hw z
  refine ⟨((w⁻¹ : Perm α) ^ m) z, mem_permOrbit.mpr ?_, hm⟩
  exact ⟨-(m : ℤ), by simp [zpow_neg, zpow_natCast, inv_pow]⟩

/-- Restricting `Equiv.Perm.splicingPermEquiv` gives an explicit bijection between single-cycle
permutations on `α` extending `f` and single-cycle permutations on `{x : α // x ∉ A}`. -/
@[expose] def splicingCycleEquiv {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f) :
    {w : Perm α // (∀ x : T, w x.val = (f x).val) ∧ TauCeti.orbitCount w = 1} ≃
      {σ : Perm {x : α // x ∉ A} // TauCeti.orbitCount σ = 1} where
  toFun w := ⟨w.val.firstReturn (· ∉ A),
    (orbitCount_firstReturn_compl_eq_of_extends hf w.property.1).trans w.property.2⟩
  invFun σ :=
    ⟨splicingPerm f hf σ.val, fun x ↦ splicingPerm_apply_of_mem f hf σ.val x.property, by
      have hext : ∀ x : T, splicingPerm f hf σ.val x.val = (f x).val :=
        fun x ↦ splicingPerm_apply_of_mem f hf σ.val x.property
      rw [← orbitCount_firstReturn_compl_eq_of_extends hf hext, firstReturn_compl_splicingPerm]
      exact σ.property⟩
  left_inv w := Subtype.ext (splicingPerm_firstReturn_compl f hf w.property.1)
  right_inv σ := Subtype.ext (firstReturn_compl_splicingPerm f hf σ.val)

/-- Forward evaluation of `Equiv.Perm.splicingCycleEquiv`. -/
@[simp, grind =]
theorem splicingCycleEquiv_apply_coe {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (w : {w : Perm α // (∀ x : T, w x.val = (f x).val) ∧ TauCeti.orbitCount w = 1}) :
    (splicingCycleEquiv f hf w : Perm {x : α // x ∉ A}) = w.val.firstReturn (· ∉ A) :=
  rfl

/-- Inverse evaluation of `Equiv.Perm.splicingCycleEquiv`. -/
@[simp, grind =]
theorem splicingCycleEquiv_symm_apply_coe {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) (σ : {σ : Perm {x : α // x ∉ A} // TauCeti.orbitCount σ = 1}) :
    ((splicingCycleEquiv f hf).symm σ : Perm α) = splicingPerm f hf σ.val :=
  rfl

end FiniteSplicing

end SplicingEquiv

/-! ### 3. Explicit Evaluations on `Fin 4` -/

section Examples

/-- Explicit cycle-count evaluation on `Fin 4`: there is a unique full cycle on `Fin 4` extending
the acyclic partial bijection `0 ↦ 1, 2 ↦ 3` (since `|{1, 3}ᶜ| = 2` has `(2 - 1)! = 1` single
cycle). -/
theorem card_splicingCycle_fin_four :
    let T : Finset (Fin 4) := {0, 2}
    let A : Finset (Fin 4) := {1, 3}
    let f : T ≃ A :=
      { toFun := fun x ↦ if x.val = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
        invFun := fun y ↦ if y.val = 1 then ⟨0, by decide⟩ else ⟨2, by decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only at hx ⊢
          fin_cases x <;> simp [T] at hx ⊢
        right_inv := fun ⟨y, hy⟩ ↦ by
          dsimp only at hy ⊢
          fin_cases y <;> simp [A] at hy ⊢ }
    IsAcyclicPartialBij f ∧
      Fintype.card {w : Perm (Fin 4) // (∀ x : T, w x.val = (f x).val) ∧ TauCeti.orbitCount w = 1} =
        1 := by
  classical
  intro T A f
  have hstep : ∀ x y : Fin 4, PartialBijStep f x y → x ∈ T ∧ y ∈ A := by
    rintro x y ⟨hx, rfl⟩
    exact ⟨hx, (f ⟨x, hx⟩).property⟩
  have hdisj : _root_.Disjoint T A := by decide
  have hf : IsAcyclicPartialBij f := by
    intro x hcyc
    obtain ⟨z, hz1, _⟩ := Relation.TransGen.head'_iff.mp hcyc
    obtain ⟨w, _, hzw⟩ := Relation.TransGen.tail'_iff.mp hcyc
    exact Finset.disjoint_left.mp hdisj (hstep x z hz1).1 (hstep w x hzw).2
  refine ⟨hf, ?_⟩
  rw [Fintype.card_congr (splicingCycleEquiv f hf)]
  let e : {x : Fin 4 // x ∉ A} ≃ Fin 2 :=
    { toFun := fun ⟨x, _⟩ ↦ if x = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only at hx ⊢
        fin_cases x <;> simp [A] at hx ⊢
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hcard :
      Fintype.card {σ : Perm {x : Fin 4 // x ∉ A} // TauCeti.orbitCount σ = 1} =
        Fintype.card {σ : Perm (Fin 2) // TauCeti.orbitCount σ = 1} :=
    Fintype.card_congr
      (Equiv.subtypeEquiv e.permCongr fun σ ↦ by simp only [Equiv.orbitCount_permCongr])
  rw [hcard, Fintype.card_subtype, Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_fin]
  decide

/-- Non-acyclic counterexample on `Fin 4`: swapping `0` and `1` on `{0, 1}` fails
`IsAcyclicPartialBij`. -/
theorem not_isAcyclicPartialBij_swap_fin_four :
    let T : Finset (Fin 4) := {0, 1}
    let f : T ≃ T :=
      { toFun := fun x ↦ if x.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
        invFun := fun x ↦ if x.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only at hx ⊢
          fin_cases x <;> simp [T] at hx ⊢
        right_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only at hx ⊢
          fin_cases x <;> simp [T] at hx ⊢ }
    ¬ IsAcyclicPartialBij f := by
  intro T f hf
  apply hf 0
  have h01 : PartialBijStep f 0 1 := ⟨by decide, by simp [f]⟩
  have h10 : PartialBijStep f 1 0 := ⟨by decide, by simp [f]⟩
  exact Relation.TransGen.tail (Relation.TransGen.single h01) h10

end Examples

end Equiv.Perm
