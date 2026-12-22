module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Sublattice
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Reachable Subautomata, Regular Fibers, Pointwise Algebra, and Finite Modifications

Given a deterministic automaton with output `M : DFAO α σ Δ` over an arbitrary state type `σ`, the
subset `M.reachable = Set.range M.eval` of states reached from `M.start` is closed under
transitions, so restricting `M` to `M.reachable` yields the reachable subautomaton
`M.restrictReachable` with identical word evaluations and outputs. In particular, an automaton over
`Fin k` whose reachable state set is finite computes a `k`-automatic sequence even when `σ` is
infinite, whereas every element of `kernel k a` ($k \ge 2$) is reached by the canonical kernel
automaton `kernelDFAO k a`.

On top of `TauCeti.Computability.AutomaticSequence`, this module establishes:
- regularity of output preimage languages `(M.toDFA S).accepts` for finite-state output automata,
  the regular-fiber characterization of `IsAutomatic k a`, two-valued indicator equivalences, and
  reconstruction of `k`-automatic sequences from finite range together with Boolean fiber
  indicators;
- pointwise closure of `k`-automatic sequences under arbitrary binary maps, conditional selection,
  arithmetic and lattice operations, finite sums and products, and bundled algebraic subobjects
  (`automaticAddSubmonoid`, `automaticAddSubgroup`, `automaticSubsemiring`, `automaticSubring`,
  `automaticSubmodule`, `automaticSubalgebra`, `automaticSublattice`);
- automaticity of eventually constant and finitely supported sequences, closure under
  `Function.update` without decidable equality on the output alphabet, and invariance of
  `IsAutomatic k` under modifications on finite sets of indices.

## Main declarations

- `TauCeti.DFAO.reachable`, `TauCeti.DFAO.restrictReachable`: reachable state set and reachable
  subautomaton of an output automaton.
- `TauCeti.DFAO.isAutomatic_of_finite_reachable`, `TauCeti.paddedDigitsWord`,
  `TauCeti.length_paddedDigitsWord`, `TauCeti.ofDigits_map_val_paddedDigitsWord`,
  `TauCeti.coe_eval_kernelDFAO_paddedDigitsWord`, `TauCeti.exists_eval_kernelDFAO_eq`,
  `TauCeti.reachable_kernelDFAO`: finite-reachability automaticity criterion, zero-padded base-`k`
  digit words, and surjectivity of evaluation onto the `k`-kernel for `2 ≤ k`.
- `TauCeti.DFAO.isRegular_accepts_toDFA`, `TauCeti.IsAutomatic.exists_isRegular_digits_mem_iff`,
  `TauCeti.IsAutomatic.decide_mem`, `TauCeti.isAutomatic_ite_const_iff`,
  `TauCeti.isAutomatic_ite_mem_const_iff`,
  `TauCeti.isAutomatic_iff_finite_range_and_forall_decide_eq`,
  `TauCeti.isAutomatic_iff_finite_range_and_forall_exists_bool`:
  regular preimage fibers, two-valued
  indicators, and Boolean fiber characterizations.
- `TauCeti.IsAutomatic.map₂`, `TauCeti.IsAutomatic.ite`, `TauCeti.IsAutomatic.ite_prop`,
  `TauCeti.IsAutomatic.finset_sum`, `TauCeti.IsAutomatic.finset_prod`,
  `TauCeti.automaticAddSubmonoid`, `TauCeti.automaticAddSubgroup`, `TauCeti.automaticSubsemiring`,
  `TauCeti.automaticSubring`, `TauCeti.automaticSubmodule`, `TauCeti.automaticSubalgebra`,
  `TauCeti.automaticSublattice`: pointwise algebraic and lattice closure and bundled subobjects.
- `TauCeti.isAutomatic_of_eventually_const`, `TauCeti.isAutomatic_of_finite_ne`,
  `TauCeti.isAutomatic_update_const`, `TauCeti.IsAutomatic.update`,
  `TauCeti.IsAutomatic.of_finite_ne`, `TauCeti.isAutomatic_congr_of_finite_ne`,
  `TauCeti.isAutomatic_congr_of_eventually_eq`: finite modifications and finitely supported
  sequences.

## References

* Jacques Peyrière, *Moore machines duality*, arXiv:2106.13124 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace TauCeti

/-! ### Reachable states and the reachable subautomaton -/

namespace DFAO

section Reachable

variable {α σ Δ : Type*} (M : DFAO α σ Δ)

/-- The set of states of `M` reachable from `M.start` along finite input words. -/
def reachable : Set σ :=
  Set.range M.eval

/-- Definitional unfolding of `DFAO.reachable` as the range of `M.eval`. -/
theorem reachable_def : M.reachable = Set.range M.eval :=
  (rfl)

/-- A state `q` belongs to `M.reachable` if and only if `M.eval w = q` for some word `w`. -/
@[simp, grind =]
theorem mem_reachable_iff {q : σ} : q ∈ M.reachable ↔ ∃ w, M.eval w = q :=
  Set.mem_range

/-- The initial state `M.start` is reachable along the empty word. -/
theorem start_mem_reachable : M.start ∈ M.reachable :=
  ⟨[], M.eval_nil⟩

/-- Reachable states of `M` are closed under single-letter transitions. -/
theorem step_mem_reachable {q : σ} (hq : q ∈ M.reachable) (a : α) :
    M.step q a ∈ M.reachable := by
  obtain ⟨w, rfl⟩ := M.mem_reachable_iff.mp hq
  exact M.mem_reachable_iff.mpr ⟨w ++ [a], M.eval_append_singleton w a⟩

/-- Reachable states of `M` are closed under multi-letter transitions `M.evalFrom`. -/
theorem evalFrom_mem_reachable {q : σ} (hq : q ∈ M.reachable) (w : List α) :
    M.evalFrom q w ∈ M.reachable := by
  obtain ⟨u, rfl⟩ := M.mem_reachable_iff.mp hq
  exact M.mem_reachable_iff.mpr ⟨u ++ w, M.eval_append u w⟩

/-- The reachable subautomaton of `M`, restricting transitions, start state, and output to
`M.reachable`. -/
def restrictReachable : DFAO α M.reachable Δ where
  step q a := ⟨M.step q.val a, M.step_mem_reachable q.property a⟩
  start := ⟨M.start, M.start_mem_reachable⟩
  output q := M.output q.val

/-- Definitional unfolding of `DFAO.restrictReachable`. -/
theorem restrictReachable_def :
    M.restrictReachable =
      { step := fun q a ↦ ⟨M.step q.val a, M.step_mem_reachable q.property a⟩
        start := ⟨M.start, M.start_mem_reachable⟩
        output := fun q ↦ M.output q.val } :=
  (rfl)

/-- The transition of `M.restrictReachable` agrees with `M.step` upon coercion to `σ`. -/
@[simp, grind =]
theorem coe_restrictReachable_step (q : M.reachable) (a : α) :
    (M.restrictReachable.step q a : σ) = M.step q.val a :=
  (rfl)

/-- The initial state of `M.restrictReachable` coerces to `M.start`. -/
@[simp, grind =]
theorem coe_restrictReachable_start :
    (M.restrictReachable.start : σ) = M.start :=
  (rfl)

/-- The output of `M.restrictReachable` at a reachable state `q` equals `M.output q.1`. -/
@[simp, grind =]
theorem restrictReachable_output (q : M.reachable) :
    M.restrictReachable.output q = M.output q.val :=
  (rfl)

/-- Evaluating `M.restrictReachable` from a reachable state `q` along a word `w` tracks `M.evalFrom`
in the ambient state type `σ`. -/
@[simp, grind =]
theorem coe_evalFrom_restrictReachable (q : M.reachable) (w : List α) :
    (M.restrictReachable.evalFrom q w : σ) = M.evalFrom q.val w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Evaluating `M.restrictReachable` from the start state along `w` reaches the same ambient state
as `M.eval w`. -/
@[simp, grind =]
theorem coe_eval_restrictReachable (w : List α) :
    (M.restrictReachable.eval w : σ) = M.eval w := by
  simp [eval_eq_evalFrom]

/-- The reachable subautomaton produces the exact same output as `M` on every input word. -/
@[grind =]
theorem output_eval_restrictReachable (w : List α) :
    M.restrictReachable.output (M.restrictReachable.eval w) = M.output (M.eval w) := by
  simp

/-- An output automaton over `Fin k` whose reachable state set is finite computes a `k`-automatic
sequence, even if its ambient state type `σ` is infinite. -/
theorem isAutomatic_of_finite_reachable {k : ℕ} [NeZero k] {σ : Type*}
    (M : DFAO (Fin k) σ Δ) (h : M.reachable.Finite) :
    IsAutomatic k fun n ↦ M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k))) := by
  have := h.to_subtype
  simpa using M.restrictReachable.isAutomatic

end Reachable

/-! ### Regularity of output fibers -/

section RegularFibers

variable {α σ Δ : Type*} [Finite σ] (M : DFAO α σ Δ)

/-- For a finite-state output automaton `M` and any subset `S` of the output alphabet, the language
of words on which `M` outputs an element of `S` is regular. -/
theorem isRegular_accepts_toDFA (S : Set Δ) : (M.toDFA S).accepts.IsRegular := by
  have := Fintype.ofFinite σ
  exact Language.isRegular_iff.mpr ⟨σ, inferInstance, M.toDFA S, rfl⟩

end RegularFibers

end DFAO

/-! ### Kernel reachability -/

section KernelReachability

/-- For nonzero `k`, the base-`k` digit word over `Fin k` obtained by appending
`e - (Nat.digits k r).length` trailing zeros to `Nat.digits k r` and mapping digits via
`Fin.ofNat k`. -/
def paddedDigitsWord (k : ℕ) [NeZero k] (e r : ℕ) : List (Fin k) :=
  (Nat.digits k r ++ List.replicate (e - (Nat.digits k r).length) 0).map (Fin.ofNat k)

/-- Definitional unfolding of `paddedDigitsWord`. -/
theorem paddedDigitsWord_def (k : ℕ) [NeZero k] (e r : ℕ) :
    paddedDigitsWord k e r =
      (Nat.digits k r ++ List.replicate (e - (Nat.digits k r).length) 0).map (Fin.ofNat k) :=
  (rfl)

/-- For `2 ≤ k` and `r < k ^ e`, the zero-padded base-`k` word `paddedDigitsWord k e r` has length
`e`. -/
@[simp, grind =]
theorem length_paddedDigitsWord {k e r : ℕ} [NeZero k] (hk : 2 ≤ k) (hr : r < k ^ e) :
    (paddedDigitsWord k e r).length = e := by
  have hlen : (Nat.digits k r).length ≤ e := (Nat.digits_length_le_iff hk r).mpr hr
  simp only [paddedDigitsWord_def, List.length_map, List.length_append, List.length_replicate]
  omega

/-- For `2 ≤ k`, reading `paddedDigitsWord k e r` least significant digit first in base `k`
evaluates to `r`. -/
@[simp, grind =]
theorem ofDigits_map_val_paddedDigitsWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) (e r : ℕ) :
    Nat.ofDigits k ((paddedDigitsWord k e r).map Fin.val) = r := by
  rw [paddedDigitsWord_def, List.map_append, List.map_append, Nat.map_val_map_ofNat_digits hk]
  simp only [List.map_replicate, Fin.val_ofNat, Nat.zero_mod,
    Nat.ofDigits_append, Nat.ofDigits_replicate_zero, mul_zero, add_zero, Nat.ofDigits_digits]

/-- For `2 ≤ k` and `r < k ^ e`, evaluating `kernelDFAO k a` on `paddedDigitsWord k e r` reaches
the decimated subsequence `n ↦ a (k ^ e * n + r)`. -/
@[grind =]
theorem coe_eval_kernelDFAO_paddedDigitsWord {k e r : ℕ} [NeZero k] {Δ : Type*}
    (hk : 2 ≤ k) (hr : r < k ^ e) (a : ℕ → Δ) :
    ((kernelDFAO k a).eval (paddedDigitsWord k e r) : ℕ → Δ) = fun n ↦ a (k ^ e * n + r) := by
  rw [coe_kernelDFAO_eval, length_paddedDigitsWord hk hr, ofDigits_map_val_paddedDigitsWord hk]

variable {k : ℕ} {Δ : Type*}

/-- For `2 ≤ k`, every sequence `b` in `kernel k a` is reached by `kernelDFAO k a` on a base-`k`
digit word obtained by padding `Nat.digits k r` with trailing zeros. -/
theorem exists_eval_kernelDFAO_eq (hk : 2 ≤ k) (a : ℕ → Δ) (b : kernel k a) :
    ∃ w : List (Fin k), (kernelDFAO k a).eval w = b := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨e, r, hr, hb⟩ := mem_kernel.mp b.property
  exact ⟨paddedDigitsWord k e r,
    Subtype.ext ((coe_eval_kernelDFAO_paddedDigitsWord hk hr a).trans hb.symm)⟩

/-- For `2 ≤ k`, every state of the canonical kernel automaton `kernelDFAO k a` is reachable. -/
@[simp]
theorem reachable_kernelDFAO (hk : 2 ≤ k) (a : ℕ → Δ) :
    (kernelDFAO k a).reachable = Set.univ :=
  Set.eq_univ_of_forall fun b ↦
    (kernelDFAO k a).mem_reachable_iff.mpr (exists_eval_kernelDFAO_eq hk a b)

end KernelReachability

/-! ### Fiber characterizations and conditional closure -/

section FibersAndConditional

variable {k : ℕ} [NeZero k] {Δ Δ' Δ'' : Type*} {a : ℕ → Δ} {b : ℕ → Δ'}

/-- If `a : ℕ → Δ` is `k`-automatic, then for every subset `S ⊆ Δ` there exists a regular language
`L` over `Fin k` recognizing the canonical base-`k` expansions of `{n | a n ∈ S}`. -/
theorem IsAutomatic.exists_isRegular_digits_mem_iff (ha : IsAutomatic k a) (S : Set Δ) :
    ∃ L : Language (Fin k), L.IsRegular ∧
      ∀ n, a n ∈ S ↔ (Nat.digits k n).map (Fin.ofNat k) ∈ L := by
  obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff.mp ha
  refine ⟨(M.toDFA S).accepts, M.isRegular_accepts_toDFA S, fun n ↦ ?_⟩
  rw [DFAO.mem_accepts_toDFA, ← hM]

/-- If `a : ℕ → Δ` is `k`-automatic and `S ⊆ Δ` has decidable membership, then the Boolean preimage
indicator `n ↦ decide (a n ∈ S)` is `k`-automatic. -/
theorem IsAutomatic.decide_mem (ha : IsAutomatic k a) (S : Set Δ) [DecidablePred (· ∈ S)] :
    IsAutomatic k fun n ↦ decide (a n ∈ S) :=
  ha.map fun x ↦ decide (x ∈ S)

/-- For distinct values `x₁ ≠ x₀` in `Δ`, the two-valued sequence `n ↦ if p n then x₁ else x₀` is
`k`-automatic if and only if the Boolean sequence `p : ℕ → Bool` is `k`-automatic. -/
theorem isAutomatic_ite_const_iff {p : ℕ → Bool} {x₁ x₀ : Δ} (hx : x₁ ≠ x₀) :
    IsAutomatic k (fun n ↦ if p n then x₁ else x₀) ↔ IsAutomatic k p := by
  constructor
  · intro h
    classical
    convert h.decide_mem ({x₁} : Set Δ) with n
    cases p n <;> simp [hx.symm]
  · intro hp
    exact hp.map fun b ↦ if b then x₁ else x₀

/-- For a decidable set `E ⊆ ℕ` and distinct values `x₁ ≠ x₀` in `Δ`, the indicator sequence
`n ↦ if n ∈ E then x₁ else x₀` is `k`-automatic if and only if `n ↦ decide (n ∈ E)` is
`k`-automatic. -/
theorem isAutomatic_ite_mem_const_iff {E : Set ℕ} [DecidablePred (· ∈ E)] {x₁ x₀ : Δ}
    (hx : x₁ ≠ x₀) :
    IsAutomatic k (fun n ↦ if n ∈ E then x₁ else x₀) ↔ IsAutomatic k fun n ↦ decide (n ∈ E) := by
  simpa using isAutomatic_ite_const_iff (k := k) (p := fun n ↦ decide (n ∈ E)) hx

/-- Pointwise application of a binary operation `f : Δ → Δ' → Δ''` preserves `k`-automaticity. -/
theorem IsAutomatic.map₂ (ha : IsAutomatic k a) (hb : IsAutomatic k b) (f : Δ → Δ' → Δ'') :
    IsAutomatic k fun n ↦ f (a n) (b n) :=
  (ha.prodMk hb).map fun p ↦ f p.1 p.2

/-- Conditional selection along a `k`-automatic Boolean sequence `p` preserves `k`-automaticity. -/
theorem IsAutomatic.ite {p : ℕ → Bool} {b : ℕ → Δ} (hp : IsAutomatic k p) (ha : IsAutomatic k a)
    (hb : IsAutomatic k b) :
    IsAutomatic k fun n ↦ if p n then a n else b n :=
  (hp.prodMk (ha.prodMk hb)).map fun q ↦ if q.1 then q.2.1 else q.2.2

/-- Conditional selection along a decidable predicate `P : ℕ → Prop` with `k`-automatic Boolean
indicator preserves `k`-automaticity. -/
theorem IsAutomatic.ite_prop {P : ℕ → Prop} [DecidablePred P] {b : ℕ → Δ}
    (hp : IsAutomatic k fun n ↦ decide (P n)) (ha : IsAutomatic k a) (hb : IsAutomatic k b) :
    IsAutomatic k fun n ↦ if P n then a n else b n := by
  simpa using hp.ite ha hb

/-- **Boolean fiber characterization of automatic sequences.** Over a type `Δ` with decidable
equality, a sequence `a : ℕ → Δ` is `k`-automatic if and only if its range is finite and every
singleton fiber indicator `n ↦ decide (a n = δ)` is `k`-automatic. -/
theorem isAutomatic_iff_finite_range_and_forall_decide_eq [DecidableEq Δ] :
    IsAutomatic k a ↔ (Set.range a).Finite ∧ ∀ δ : Δ, IsAutomatic k fun n ↦ decide (a n = δ) := by
  constructor
  · intro ha
    exact ⟨ha.finite_range, fun δ ↦ ha.map fun x ↦ decide (x = δ)⟩
  · rintro ⟨hrange, hfib⟩
    suffices ∀ (s : Finset Δ) (g : ℕ → Δ), IsAutomatic k g →
        IsAutomatic k fun n ↦ if a n ∈ s then a n else g n by
      have hmain := this hrange.toFinset (fun _ ↦ a 0) (isAutomatic_const (a 0))
      have heq : (fun n ↦ if a n ∈ hrange.toFinset then a n else a 0) = a := by
        funext n
        rw [ite_eq_left_iff]
        intro hn
        exact False.elim (hn (hrange.mem_toFinset.mpr (Set.mem_range_self n)))
      rwa [heq] at hmain
    intro s
    induction s using Finset.induction with
    | empty =>
      intro g hg
      simpa using hg
    | @insert δ s _ ih =>
      intro g hg
      have hstep : IsAutomatic k fun n ↦ if a n = δ then δ else if a n ∈ s then a n else g n :=
        (hfib δ).ite_prop (isAutomatic_const δ) (ih g hg)
      have heq : (fun n ↦ if a n = δ then δ else if a n ∈ s then a n else g n) =
          (fun n ↦ if a n ∈ insert δ s then a n else g n) := by
        funext n
        by_cases h1 : a n = δ <;> simp [h1]
      rwa [heq] at hstep

/-- Decidability-free Boolean fiber characterization of `k`-automatic sequences: `a : ℕ → Δ` is
`k`-automatic if and only if its range is finite and every fiber `a ⁻¹' {δ}` is recognized by a
`k`-automatic Boolean indicator sequence. -/
theorem isAutomatic_iff_finite_range_and_forall_exists_bool :
    IsAutomatic k a ↔
      (Set.range a).Finite ∧
        ∀ δ : Δ, ∃ p : ℕ → Bool, IsAutomatic k p ∧ ∀ n, p n = true ↔ a n = δ := by
  classical
  rw [isAutomatic_iff_finite_range_and_forall_decide_eq]
  refine and_congr_right' (forall_congr' fun δ ↦ ⟨fun h ↦ ⟨_, h, fun _ ↦ decide_eq_true_iff⟩, ?_⟩)
  rintro ⟨p, hp, hp_iff⟩
  have heq : (fun n ↦ decide (a n = δ)) = p :=
    funext fun n ↦ Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hp_iff n).symm)
  rwa [heq]

end FibersAndConditional

/-! ### Pointwise operations and bundled algebraic subobjects -/

section PointwiseAlgebra

variable {k : ℕ} [NeZero k]

/-- Pointwise addition preserves `k`-automaticity. -/
theorem IsAutomatic.add {R : Type*} [Add R] {a b : ℕ → R}
    (ha : IsAutomatic k a) (hb : IsAutomatic k b) : IsAutomatic k (a + b) :=
  ha.map₂ hb (· + ·)

/-- Pointwise multiplication preserves `k`-automaticity. -/
theorem IsAutomatic.mul {R : Type*} [Mul R] {a b : ℕ → R}
    (ha : IsAutomatic k a) (hb : IsAutomatic k b) : IsAutomatic k (a * b) :=
  ha.map₂ hb (· * ·)

/-- Pointwise negation preserves `k`-automaticity. -/
theorem IsAutomatic.neg {R : Type*} [Neg R] {a : ℕ → R}
    (ha : IsAutomatic k a) : IsAutomatic k (-a) :=
  ha.map (- ·)

/-- Pointwise subtraction preserves `k`-automaticity. -/
theorem IsAutomatic.sub {R : Type*} [Sub R] {a b : ℕ → R}
    (ha : IsAutomatic k a) (hb : IsAutomatic k b) : IsAutomatic k (a - b) :=
  ha.map₂ hb (· - ·)

/-- Pointwise scalar multiplication by a `k`-automatic scalar sequence preserves
`k`-automaticity. -/
theorem IsAutomatic.smul {R M : Type*} [SMul R M] {r : ℕ → R} {a : ℕ → M}
    (hr : IsAutomatic k r) (ha : IsAutomatic k a) : IsAutomatic k (r • a) :=
  hr.map₂ ha (· • ·)

/-- Pointwise scalar multiplication by a constant scalar preserves `k`-automaticity. -/
theorem IsAutomatic.const_smul {R M : Type*} [SMul R M] (c : R) {a : ℕ → M}
    (ha : IsAutomatic k a) : IsAutomatic k (c • a) :=
  ha.map (c • ·)

/-- Pointwise natural powers `a ^ m` preserve `k`-automaticity. -/
theorem IsAutomatic.pow {R : Type*} [Monoid R] {a : ℕ → R}
    (ha : IsAutomatic k a) (m : ℕ) : IsAutomatic k (a ^ m) :=
  ha.map (· ^ m)

/-- Pointwise supremum preserves `k`-automaticity. -/
theorem IsAutomatic.sup {L : Type*} [Max L] {a b : ℕ → L}
    (ha : IsAutomatic k a) (hb : IsAutomatic k b) : IsAutomatic k (a ⊔ b) :=
  ha.map₂ hb (· ⊔ ·)

/-- Pointwise infimum preserves `k`-automaticity. -/
theorem IsAutomatic.inf {L : Type*} [Min L] {a b : ℕ → L}
    (ha : IsAutomatic k a) (hb : IsAutomatic k b) : IsAutomatic k (a ⊓ b) :=
  ha.map₂ hb (· ⊓ ·)

/-- Pointwise finite sums indexed by a `Finset` preserve `k`-automaticity. -/
theorem IsAutomatic.finset_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) {f : ι → ℕ → R}
    (hf : ∀ i ∈ s, IsAutomatic k (f i)) :
    IsAutomatic k fun n ↦ ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isAutomatic_const (k := k) (0 : R)
  | @insert i s hi ih =>
    have hstep := (hf i (Finset.mem_insert_self i s)).map₂
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (· + ·)
    simpa [Finset.sum_insert hi] using hstep

/-- Pointwise finite products indexed by a `Finset` preserve `k`-automaticity. -/
theorem IsAutomatic.finset_prod {ι R : Type*} [CommMonoid R] (s : Finset ι) {f : ι → ℕ → R}
    (hf : ∀ i ∈ s, IsAutomatic k (f i)) :
    IsAutomatic k fun n ↦ ∏ i ∈ s, f i n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isAutomatic_const (k := k) (1 : R)
  | @insert i s hi ih =>
    have hstep := (hf i (Finset.mem_insert_self i s)).map₂
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (· * ·)
    simpa [Finset.prod_insert hi] using hstep

end PointwiseAlgebra

section BundledSubobjects

/-- The additive submonoid of `k`-automatic sequences valued in an additive monoid `R`. -/
def automaticAddSubmonoid (k : ℕ) [NeZero k] (R : Type*) [AddMonoid R] :
    AddSubmonoid (ℕ → R) where
  carrier := {a | IsAutomatic k a}
  zero_mem' := isAutomatic_const 0
  add_mem' ha hb := ha.add hb

/-- Definitional unfolding of `automaticAddSubmonoid`. -/
theorem automaticAddSubmonoid_def (k : ℕ) [NeZero k] (R : Type*) [AddMonoid R] :
    automaticAddSubmonoid k R =
      { carrier := {a | IsAutomatic k a}
        zero_mem' := isAutomatic_const 0
        add_mem' := fun ha hb ↦ ha.add hb } :=
  (rfl)

/-- Membership characterization of `automaticAddSubmonoid`. -/
@[simp, grind =]
theorem mem_automaticAddSubmonoid_iff {k : ℕ} [NeZero k] {R : Type*} [AddMonoid R]
    {a : ℕ → R} :
    a ∈ automaticAddSubmonoid k R ↔ IsAutomatic k a :=
  Iff.rfl

/-- The additive subgroup of `k`-automatic sequences valued in an additive group `R`. -/
def automaticAddSubgroup (k : ℕ) [NeZero k] (R : Type*) [AddGroup R] :
    AddSubgroup (ℕ → R) where
  carrier := {a | IsAutomatic k a}
  zero_mem' := isAutomatic_const 0
  add_mem' ha hb := ha.add hb
  neg_mem' ha := ha.neg

/-- Definitional unfolding of `automaticAddSubgroup`. -/
theorem automaticAddSubgroup_def (k : ℕ) [NeZero k] (R : Type*) [AddGroup R] :
    automaticAddSubgroup k R =
      { carrier := {a | IsAutomatic k a}
        zero_mem' := isAutomatic_const 0
        add_mem' := fun ha hb ↦ ha.add hb
        neg_mem' := fun ha ↦ ha.neg } :=
  (rfl)

/-- Membership characterization of `automaticAddSubgroup`. -/
@[simp, grind =]
theorem mem_automaticAddSubgroup_iff {k : ℕ} [NeZero k] {R : Type*} [AddGroup R]
    {a : ℕ → R} :
    a ∈ automaticAddSubgroup k R ↔ IsAutomatic k a :=
  Iff.rfl

/-- The subsemiring of `k`-automatic sequences valued in a semiring `R`. -/
def automaticSubsemiring (k : ℕ) [NeZero k] (R : Type*) [Semiring R] :
    Subsemiring (ℕ → R) where
  carrier := {a | IsAutomatic k a}
  zero_mem' := isAutomatic_const 0
  one_mem' := isAutomatic_const 1
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb

/-- Definitional unfolding of `automaticSubsemiring`. -/
theorem automaticSubsemiring_def (k : ℕ) [NeZero k] (R : Type*) [Semiring R] :
    automaticSubsemiring k R =
      { carrier := {a | IsAutomatic k a}
        zero_mem' := isAutomatic_const 0
        one_mem' := isAutomatic_const 1
        add_mem' := fun ha hb ↦ ha.add hb
        mul_mem' := fun ha hb ↦ ha.mul hb } :=
  (rfl)

/-- Membership characterization of `automaticSubsemiring`. -/
@[simp, grind =]
theorem mem_automaticSubsemiring_iff {k : ℕ} [NeZero k] {R : Type*} [Semiring R]
    {a : ℕ → R} :
    a ∈ automaticSubsemiring k R ↔ IsAutomatic k a :=
  Iff.rfl

/-- The subring of `k`-automatic sequences valued in a ring `R`. -/
def automaticSubring (k : ℕ) [NeZero k] (R : Type*) [Ring R] :
    Subring (ℕ → R) where
  carrier := {a | IsAutomatic k a}
  zero_mem' := isAutomatic_const 0
  one_mem' := isAutomatic_const 1
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb
  neg_mem' ha := ha.neg

/-- Definitional unfolding of `automaticSubring`. -/
theorem automaticSubring_def (k : ℕ) [NeZero k] (R : Type*) [Ring R] :
    automaticSubring k R =
      { carrier := {a | IsAutomatic k a}
        zero_mem' := isAutomatic_const 0
        one_mem' := isAutomatic_const 1
        add_mem' := fun ha hb ↦ ha.add hb
        mul_mem' := fun ha hb ↦ ha.mul hb
        neg_mem' := fun ha ↦ ha.neg } :=
  (rfl)

/-- Membership characterization of `automaticSubring`. -/
@[simp, grind =]
theorem mem_automaticSubring_iff {k : ℕ} [NeZero k] {R : Type*} [Ring R] {a : ℕ → R} :
    a ∈ automaticSubring k R ↔ IsAutomatic k a :=
  Iff.rfl

/-- The `R`-submodule of `k`-automatic sequences valued in an `R`-module `M`. -/
def automaticSubmodule (k : ℕ) [NeZero k] (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] : Submodule R (ℕ → M) where
  carrier := {a | IsAutomatic k a}
  zero_mem' := isAutomatic_const 0
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.const_smul c

/-- Definitional unfolding of `automaticSubmodule`. -/
theorem automaticSubmodule_def (k : ℕ) [NeZero k] (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] :
    automaticSubmodule k R M =
      { carrier := {a | IsAutomatic k a}
        zero_mem' := isAutomatic_const 0
        add_mem' := fun ha hb ↦ ha.add hb
        smul_mem' := fun c _ ha ↦ ha.const_smul c } :=
  (rfl)

/-- Membership characterization of `automaticSubmodule`. -/
@[simp, grind =]
theorem mem_automaticSubmodule_iff {k : ℕ} [NeZero k] {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {a : ℕ → M} :
    a ∈ automaticSubmodule k R M ↔ IsAutomatic k a :=
  Iff.rfl

/-- The `R`-subalgebra of `k`-automatic sequences valued in an `R`-algebra `A`. -/
def automaticSubalgebra (k : ℕ) [NeZero k] (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : Subalgebra R (ℕ → A) where
  carrier := {a | IsAutomatic k a}
  zero_mem' := isAutomatic_const 0
  one_mem' := isAutomatic_const 1
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb
  algebraMap_mem' r := isAutomatic_const (algebraMap R A r)

/-- Definitional unfolding of `automaticSubalgebra`. -/
theorem automaticSubalgebra_def (k : ℕ) [NeZero k] (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] :
    automaticSubalgebra k R A =
      { carrier := {a | IsAutomatic k a}
        zero_mem' := isAutomatic_const 0
        one_mem' := isAutomatic_const 1
        add_mem' := fun ha hb ↦ ha.add hb
        mul_mem' := fun ha hb ↦ ha.mul hb
        algebraMap_mem' := fun r ↦ isAutomatic_const (algebraMap R A r) } :=
  (rfl)

/-- Membership characterization of `automaticSubalgebra`. -/
@[simp, grind =]
theorem mem_automaticSubalgebra_iff {k : ℕ} [NeZero k] {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] {a : ℕ → A} :
    a ∈ automaticSubalgebra k R A ↔ IsAutomatic k a :=
  Iff.rfl

/-- The sublattice of `k`-automatic sequences valued in a lattice `L`. -/
def automaticSublattice (k : ℕ) [NeZero k] (L : Type*) [Lattice L] :
    Sublattice (ℕ → L) where
  carrier := {a | IsAutomatic k a}
  supClosed' _ ha _ hb := ha.sup hb
  infClosed' _ ha _ hb := ha.inf hb

/-- Definitional unfolding of `automaticSublattice`. -/
theorem automaticSublattice_def (k : ℕ) [NeZero k] (L : Type*) [Lattice L] :
    automaticSublattice k L =
      { carrier := {a | IsAutomatic k a}
        supClosed' := fun _ ha _ hb ↦ ha.sup hb
        infClosed' := fun _ ha _ hb ↦ ha.inf hb } :=
  (rfl)

/-- Membership characterization of `automaticSublattice`. -/
@[simp, grind =]
theorem mem_automaticSublattice_iff {k : ℕ} [NeZero k] {L : Type*} [Lattice L]
    {a : ℕ → L} :
    a ∈ automaticSublattice k L ↔ IsAutomatic k a :=
  Iff.rfl

end BundledSubobjects

/-! ### Finite modifications and finitely supported sequences -/

section FiniteModifications

variable {k : ℕ} [NeZero k] {Δ : Type*} {a b : ℕ → Δ}

private lemma exists_forall_lt_of_finset_nat (s : Finset ℕ) : ∃ N : ℕ, ∀ m ∈ s, m < N := by
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ hm ↦ False.elim (Finset.notMem_empty _ hm)⟩
  | @insert m₀ s _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max (m₀ + 1) N, fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hms
    · omega
    · have := hN m hms
      omega

/-- Every eventually constant sequence is `k`-automatic in every nonzero base `k`. -/
theorem isAutomatic_of_eventually_const {N : ℕ} {c : Δ} (h : ∀ n, N ≤ n → a n = c) :
    IsAutomatic k a :=
  isAutomatic_of_eventually_periodic (N := N) (p := 1) one_pos fun n hn ↦ by
    rw [h (n + 1) (by omega), h n hn]

/-- Every sequence differing from a constant `c` on only finitely many indices is `k`-automatic. -/
theorem isAutomatic_of_finite_ne {c : Δ} (h : {n | a n ≠ c}.Finite) : IsAutomatic k a := by
  obtain ⟨N, hN⟩ := exists_forall_lt_of_finset_nat h.toFinset
  refine isAutomatic_of_eventually_const (N := N) (c := c) fun n hn ↦ ?_
  by_contra hne
  have := hN n (h.mem_toFinset.mpr hne)
  omega

/-- Every point-mass modification `Function.update (fun _ ↦ x₀) n₀ x₁` of a constant sequence is
`k`-automatic. -/
theorem isAutomatic_update_const (n₀ : ℕ) (x₁ x₀ : Δ) :
    IsAutomatic k (Function.update (fun _ ↦ x₀) n₀ x₁) := by
  refine isAutomatic_of_finite_ne (c := x₀) ((Set.finite_singleton n₀).subset ?_)
  intro n hn
  by_contra hne
  exact hn (Function.update_of_ne (f := fun _ ↦ x₀) hne x₁)

/-- Updating a `k`-automatic sequence at a single index preserves `k`-automaticity without
requiring decidable equality on the output alphabet `Δ`. -/
theorem IsAutomatic.update (ha : IsAutomatic k a) (n₀ : ℕ) (x : Δ) :
    IsAutomatic k (Function.update a n₀ x) := by
  have hp : IsAutomatic k fun n ↦ decide (n = n₀) := by
    refine isAutomatic_of_finite_ne (c := false) ((Set.finite_singleton n₀).subset ?_)
    intro n hn
    simpa using hn
  have hstep : IsAutomatic k fun n ↦ if n = n₀ then x else a n :=
    hp.ite_prop (isAutomatic_const x) ha
  have heq : (fun n ↦ if n = n₀ then x else a n) = Function.update a n₀ x := by
    funext n
    by_cases hn : n = n₀ <;> simp [hn]
  rwa [heq] at hstep

/-- Modifying a `k`-automatic sequence on a finite set of indices preserves `k`-automaticity. -/
theorem IsAutomatic.of_finite_ne (ha : IsAutomatic k a) (h : {n | a n ≠ b n}.Finite) :
    IsAutomatic k b := by
  classical
  rcases Set.eq_empty_or_nonempty {n | a n ≠ b n} with hemp | ⟨d₀, _⟩
  · have hab : a = b := by
      funext n
      by_contra hne
      have : n ∈ ({m | a m ≠ b m} : Set ℕ) := hne
      rw [hemp] at this
      exact this
    exact hab ▸ ha
  · have hp : IsAutomatic k fun n ↦ decide (a n ≠ b n) := by
      refine isAutomatic_of_finite_ne (c := false) (h.subset ?_)
      intro n hn
      simpa using hn
    let g : ℕ → Δ := fun n ↦ if a n ≠ b n then b n else b d₀
    have hg : IsAutomatic k g := by
      refine isAutomatic_of_finite_ne (c := b d₀) (h.subset ?_)
      intro n hn
      by_contra hne
      exact hn (ite_eq_right hne)
    have hstep : IsAutomatic k fun n ↦ if a n ≠ b n then g n else a n :=
      hp.ite_prop hg ha
    have heq : (fun n ↦ if a n ≠ b n then g n else a n) = b := by
      funext n
      by_cases hne : a n ≠ b n
      · simp [g, hne]
      · push Not at hne
        simp [hne]
    rwa [heq] at hstep

/-- Two sequences agreeing outside a finite set of indices are simultaneously `k`-automatic or not
`k`-automatic. -/
theorem isAutomatic_congr_of_finite_ne (h : {n | a n ≠ b n}.Finite) :
    IsAutomatic k a ↔ IsAutomatic k b :=
  ⟨fun ha ↦ ha.of_finite_ne h, fun hb ↦ hb.of_finite_ne (by simpa [ne_comm] using h)⟩

/-- Two sequences agreeing from some index `N` onward are simultaneously `k`-automatic or not
`k`-automatic. -/
theorem isAutomatic_congr_of_eventually_eq {N : ℕ} (h : ∀ n, N ≤ n → a n = b n) :
    IsAutomatic k a ↔ IsAutomatic k b := by
  refine isAutomatic_congr_of_finite_ne ((Set.finite_lt_nat N).subset ?_)
  intro n hn
  change n < N
  by_contra hge
  exact hn (h n (by omega))

end FiniteModifications

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- An output automaton on the infinite ambient state space `ℕ` over `Fin 2` toggling between `0`
and `1` and fixing every state `q ≥ 2`. -/
def twoStateNatDFAO : DFAO (Fin 2) ℕ Bool where
  step q _ := if q = 0 then 1 else if q = 1 then 0 else q
  start := 0
  output q := q == 1

/-- Definitional unfolding of `twoStateNatDFAO`. -/
theorem twoStateNatDFAO_def :
    twoStateNatDFAO =
      { step := fun q _ ↦ if q = 0 then 1 else if q = 1 then 0 else q
        start := 0
        output := fun q ↦ q == 1 } :=
  (rfl)

/-- Transition function of `twoStateNatDFAO`. -/
@[simp, grind =]
theorem twoStateNatDFAO_step (q : ℕ) (a : Fin 2) :
    twoStateNatDFAO.step q a = if q = 0 then 1 else if q = 1 then 0 else q :=
  (rfl)

/-- Initial state of `twoStateNatDFAO` is $0$. -/
@[simp, grind =]
theorem twoStateNatDFAO_start : twoStateNatDFAO.start = 0 :=
  (rfl)

/-- Output map of `twoStateNatDFAO` tests equality with $1$. -/
@[simp, grind =]
theorem twoStateNatDFAO_output (q : ℕ) : twoStateNatDFAO.output q = (q == 1) :=
  (rfl)

/-- The reachable state set of `twoStateNatDFAO` inside `ℕ` is the two-element set `{0, 1}`. -/
theorem twoStateNatDFAO_reachable : twoStateNatDFAO.reachable = {0, 1} := by
  ext q
  simp only [DFAO.mem_reachable_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    suffices ∀ s : ℕ, (s = 0 ∨ s = 1) →
        (twoStateNatDFAO.evalFrom s w = 0 ∨ twoStateNatDFAO.evalFrom s w = 1) by
      rw [DFAO.eval_eq_evalFrom]
      exact this 0 (Or.inl rfl)
    induction w with
    | nil =>
      intro s hs
      simpa using hs
    | cons a w ih =>
      intro s hs
      rw [DFAO.evalFrom_cons]
      apply ih
      rcases hs with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨[], by simp⟩
    · exact ⟨[0], by simp⟩

/-- Although `twoStateNatDFAO` has state carrier `ℕ`, its reachable state set `{0, 1}` is finite,
witnessing `DFAO.isAutomatic_of_finite_reachable`. -/
theorem twoStateNatDFAO_finite_reachable : twoStateNatDFAO.reachable.Finite := by
  rw [twoStateNatDFAO_reachable]
  exact (Set.finite_singleton 1).insert 0

/-- State `2 : ℕ` is not reachable in `twoStateNatDFAO`, witnessing non-triviality of
`DFAO.reachable`. -/
theorem two_notMem_twoStateNatDFAO_reachable : (2 : ℕ) ∉ twoStateNatDFAO.reachable := by
  rw [twoStateNatDFAO_reachable]
  simp

/-- The integer-valued parity sequence `n ↦ (n % 2 : ℤ)` belongs to `automaticSubring 2 ℤ`. -/
theorem parityIntSeq_mem_automaticSubring :
    (fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ)) ∈ automaticSubring 2 ℤ :=
  mem_automaticSubring_iff.mpr <|
    (isAutomatic_of_eventually_periodic (N := 0) (p := 2) two_pos
      fun n _ ↦ Nat.add_mod_right n 2).map Nat.cast

/-- The unbounded integer sequence `n ↦ (n : ℤ)` does not belong to `automaticSubring 2 ℤ`. -/
theorem natCastIntSeq_notMem_automaticSubring :
    (fun n : ℕ ↦ (n : ℤ)) ∉ automaticSubring 2 ℤ := fun h ↦
  Set.infinite_range_of_injective Nat.cast_injective
    (mem_automaticSubring_iff.mp h).finite_range

end Witnesses

end TauCeti
