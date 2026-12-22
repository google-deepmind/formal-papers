module

public import PaperLib.Algebra.Universal.Clone.Basic
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Cardinal.NatCard

import PaperLib.Order.WellQuasiOrder.Higman
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Relational Preservation and Aichinger's Finite-Relatedness Theorem

This module develops relational preservation, polymorphism clones, and Aichinger's
finite-relatedness theorem (Aichinger 2010, *Proc. Amer. Math. Soc.* 138(10), 3501–3507) on
function clones:

1. **Polymorphism clones and finite relatedness**: relational preservation
   `PaperLib.OpPreservesRel`, the polymorphism clone `PaperLib.Clone.polRel R` of a finitary
   relation `R : Set (Fin m → A)`, finite relatedness `PaperLib.Clone.IsFinitelyRelated`, and the
   countability bound `PaperLib.Clone.card_isFinitelyRelated_le_aleph0` on finite carriers.
2. **Operation-table relations and the arity-slice chain**: the `|A|^N`-ary operation-table
   relation `PaperLib.Clone.opTableRel` on finite carriers and the antitone polymorphism chain
   `PaperLib.Clone.polRel (C.opTableRel N)` whose arity-`k` slices stabilize to `C.ops k` for
   `k ≤ N` and whose infimum recovers `C`.
3. **Lexicographic forks, Mal'cev subpower rigidity, and subword fork transfer**: lexicographic
   forks `PaperLib.Clone.HasLexFork`, Mal'cev subpower rigidity
   (`PaperLib.Clone.ops_eq_of_le_of_hasLexFork`, `PaperLib.Clone.eq_of_le_of_hasLexFork`), and
   downward scattered-subword transfer of forks (`PaperLib.Clone.HasLexFork.of_strictMono`,
   `PaperLib.Clone.not_hasLexFork_of_strictMono`).
4. **Aichinger's theorem, countability of constantive Mal'cev clones, and benchmarks**: scattered
   subword extraction via Higman's lemma (`PaperLib.exists_lt_strictMono_subword`), the descending
   chain condition for constantive Mal'cev clones
   (`PaperLib.Clone.not_exists_strictAnti_isConstantive_malcev`), Aichinger's finite-relatedness
   theorem (`PaperLib.Clone.IsConstantive.exists_pos_eq_polRel_opTableRel`,
   `PaperLib.Clone.IsConstantive.isFinitelyRelated_of_isMalcev`), countability of constantive
   Mal'cev clones (`PaperLib.Clone.card_constantive_malcev_le_aleph0`), finite additive group
   specializations, and nontrivial benchmarks on `Bool` and `ZMod 2`.

## Main declarations

- `PaperLib.OpPreservesRel`, `PaperLib.opPreservesRel_proj`, `PaperLib.OpPreservesRel.comp`,
  `PaperLib.opPreservesRel_univ`, `PaperLib.opPreservesRel_singleton_iff`,
  `PaperLib.Clone.polRel`, `PaperLib.Clone.polRel_univ`, `PaperLib.Clone.IsFinitelyRelated`,
  `PaperLib.Clone.isFinitelyRelated_polRel`, `PaperLib.Clone.isFinitelyRelated_iff_exists_pos`,
  `PaperLib.Clone.isFinitelyRelated_top`, `PaperLib.Clone.isFinitelyRelated_of_subsingleton`,
  `PaperLib.Clone.countable_isFinitelyRelated`, `PaperLib.Clone.card_isFinitelyRelated_le_aleph0`.
- `PaperLib.Clone.opTableRel`, `PaperLib.Clone.opPreservesRel_opTableRel_iff`,
  `PaperLib.Clone.mem_polRel_opTableRel_ops_iff`, `PaperLib.Clone.le_polRel_opTableRel`,
  `PaperLib.Clone.polRel_opTableRel_anti`, `PaperLib.Clone.polRel_opTableRel_succ_le`,
  `PaperLib.Clone.polRel_opTableRel_ops_eq_of_le`, `PaperLib.Clone.polRel_opTableRel_ops_self`,
  `PaperLib.Clone.iInf_polRel_opTableRel`, `PaperLib.Clone.iInf_pos_polRel_opTableRel`.
- `PaperLib.Clone.HasLexFork`, `PaperLib.Clone.HasLexFork.pos`, `PaperLib.Clone.HasLexFork.mono`,
  `PaperLib.Clone.ops_eq_of_le_of_hasLexFork`, `PaperLib.Clone.eq_of_le_of_hasLexFork`,
  `PaperLib.Clone.HasLexFork.of_strictMono`, `PaperLib.Clone.not_hasLexFork_of_strictMono`.
- `PaperLib.exists_lt_strictMono_subword`,
  `PaperLib.Clone.not_exists_strictAnti_isConstantive_malcev`,
  `PaperLib.Clone.IsConstantive.exists_pos_eq_polRel_opTableRel`,
  `PaperLib.Clone.IsConstantive.isFinitelyRelated_of_isMalcev`,
  `PaperLib.Clone.countable_constantive_malcev`, `PaperLib.Clone.card_constantive_malcev_le_aleph0`,
  `PaperLib.FirstOrder.Language.isFinitelyRelated_polyClone_addMagmaLang`,
  `PaperLib.FirstOrder.Language.isFinitelyRelated_polyClone_addMagmaLang_zmod_two`,
  `PaperLib.Clone.bot_lt_polRel_false_bool`, `PaperLib.Clone.polRel_false_lt_top_bool`,
  `PaperLib.Clone.not_isConstantive_polRel_false_bool`, `PaperLib.Clone.hasLexFork_bot_bool`,
  `PaperLib.Clone.not_hasLexFork_bot_unary_bool`.

## References

* Erhard Aichinger, Bernardo Rossi, *On the number of universal algebraic geometries*,
  arXiv:2107.11063 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

universe u

section RelationalPreservation

variable {A : Type u}

/-- A `k`-ary operation `f : (Fin k → A) → A` preserves an `m`-ary relation `R : Set (Fin m → A)`
(is a polymorphism of `R`) if applying `f` coordinatewise to any `k` tuples in `R` produces a tuple
in `R`. -/
@[expose]
def OpPreservesRel {k m : ℕ} (f : (Fin k → A) → A) (R : Set (Fin m → A)) : Prop :=
  ∀ M : Fin k → Fin m → A, (∀ i, M i ∈ R) → (fun j ↦ f (fun i ↦ M i j)) ∈ R

/-- Definitional unfolding of `OpPreservesRel`. -/
lemma opPreservesRel_def {k m : ℕ} (f : (Fin k → A) → A) (R : Set (Fin m → A)) :
    OpPreservesRel f R =
      ∀ M : Fin k → Fin m → A, (∀ i, M i ∈ R) → (fun j ↦ f (fun i ↦ M i j)) ∈ R :=
  rfl

/-- Characterization of `OpPreservesRel f R`. -/
@[grind =]
lemma opPreservesRel_iff {k m : ℕ} {f : (Fin k → A) → A} {R : Set (Fin m → A)} :
    OpPreservesRel f R ↔
      ∀ M : Fin k → Fin m → A, (∀ i, M i ∈ R) → (fun j ↦ f (fun i ↦ M i j)) ∈ R :=
  Iff.rfl

/-- Every coordinate projection preserves every finitary relation `R`. -/
theorem opPreservesRel_proj {n m : ℕ} (i : Fin n) (R : Set (Fin m → A)) :
    OpPreservesRel (fun x : Fin n → A ↦ x i) R :=
  fun _ hM ↦ hM i

/-- Superposition of operations preserving `R` again preserves `R`. -/
theorem OpPreservesRel.comp {n k m : ℕ} {f : (Fin n → A) → A} {g : Fin n → (Fin k → A) → A}
    {R : Set (Fin m → A)} (hf : OpPreservesRel f R) (hg : ∀ i, OpPreservesRel (g i) R) :
    OpPreservesRel (fun x ↦ f (fun i ↦ g i x)) R :=
  fun M hM ↦ hf (fun i j ↦ g i (fun l ↦ M l j)) fun i ↦ hg i M hM

/-- Every operation preserves the full relation `Set.univ`. -/
@[simp, grind =]
theorem opPreservesRel_univ {k m : ℕ} (f : (Fin k → A) → A) :
    OpPreservesRel f (Set.univ : Set (Fin m → A)) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ _ _ ↦ Set.mem_univ _⟩

/-- An operation `f : (Fin k → A) → A` preserves the unary singleton relation
`{x : Fin 1 → A | x 0 = a}` if and only if `a` is an idempotent fixed point of `f` (`f (a, …, a) =
a`). -/
@[simp]
theorem opPreservesRel_singleton_iff {k : ℕ} {f : (Fin k → A) → A} {a : A} :
    OpPreservesRel f {x : Fin 1 → A | x 0 = a} ↔ f (fun _ ↦ a) = a := by
  constructor
  · intro hf
    exact hf (fun _ _ ↦ a) fun _ ↦ rfl
  · intro ha M hM
    change f (fun i ↦ M i 0) = a
    have hconst : (fun i ↦ M i 0) = fun _ ↦ a := funext fun i ↦ hM i
    rw [hconst, ha]

end RelationalPreservation

namespace Clone

section PolymorphismClones

variable {A : Type u}

/-- The polymorphism clone `Pol(R)` of an `m`-ary relation `R : Set (Fin m → A)`, consisting of all
positive-arity operations on `A` that preserve `R`. -/
@[expose]
def polRel {m : ℕ} (R : Set (Fin m → A)) : Clone A where
  ops n := {f | 0 < n ∧ OpPreservesRel f R}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, opPreservesRel_proj i R⟩
  comp_mem {_ _ _ g} hf hg := ⟨(hg ⟨0, hf.1⟩).1, hf.2.comp fun i ↦ (hg i).2⟩

/-- Definitional unfolding of `Clone.polRel`. -/
lemma polRel_def {m : ℕ} (R : Set (Fin m → A)) (n : ℕ) :
    (polRel R).ops n = {f | 0 < n ∧ OpPreservesRel f R} :=
  rfl

/-- Membership characterization for `Clone.polRel R` at arity `n`. -/
@[simp, grind =]
lemma mem_polRel_ops_iff {m n : ℕ} {R : Set (Fin m → A)} {f : (Fin n → A) → A} :
    f ∈ (polRel R).ops n ↔ 0 < n ∧ OpPreservesRel f R :=
  Iff.rfl

/-- The polymorphism clone of the full `m`-ary relation `Set.univ` is the top clone `⊤`. -/
@[simp]
theorem polRel_univ (m : ℕ) : polRel (Set.univ : Set (Fin m → A)) = ⊤ := by
  ext n f
  simp [mem_polRel_ops_iff, mem_top_ops_iff]

/-- A clone `C : Clone A` is finitely related if it equals the polymorphism clone `Clone.polRel R`
of a single finitary relation `R : Set (Fin m → A)`. -/
@[expose]
def IsFinitelyRelated (C : Clone A) : Prop :=
  ∃ (m : ℕ) (R : Set (Fin m → A)), C = polRel R

/-- Definitional unfolding of `Clone.IsFinitelyRelated`. -/
lemma isFinitelyRelated_def (C : Clone A) :
    C.IsFinitelyRelated = ∃ (m : ℕ) (R : Set (Fin m → A)), C = polRel R :=
  rfl

/-- Characterization of `Clone.IsFinitelyRelated`. -/
@[grind =]
lemma isFinitelyRelated_iff {C : Clone A} :
    C.IsFinitelyRelated ↔ ∃ (m : ℕ) (R : Set (Fin m → A)), C = polRel R :=
  Iff.rfl

/-- Every polymorphism clone `Clone.polRel R` is finitely related. -/
theorem isFinitelyRelated_polRel {m : ℕ} (R : Set (Fin m → A)) : (polRel R).IsFinitelyRelated :=
  ⟨m, R, rfl⟩

/-- The top clone `⊤ : Clone A` of all positive-arity operations is finitely related. -/
theorem isFinitelyRelated_top (A : Type u) : (⊤ : Clone A).IsFinitelyRelated :=
  ⟨1, Set.univ, (polRel_univ (A := A) 1).symm⟩

/-- A clone is finitely related if and only if it equals `Clone.polRel R` for a relation of
strictly positive arity `m > 0`. -/
theorem isFinitelyRelated_iff_exists_pos {C : Clone A} :
    C.IsFinitelyRelated ↔ ∃ m : ℕ, 0 < m ∧ ∃ R : Set (Fin m → A), C = polRel R := by
  refine ⟨?_, fun ⟨m, _, R, hC⟩ ↦ ⟨m, R, hC⟩⟩
  rintro ⟨_ | m, R, rfl⟩
  · refine ⟨1, Nat.one_pos, Set.univ, ?_⟩
    rw [polRel_univ]
    ext n f
    simp only [mem_polRel_ops_iff, mem_top_ops_iff, and_iff_left_iff_imp]
    intro hn M hM
    have h0 : M ⟨0, hn⟩ ∈ R := hM ⟨0, hn⟩
    rwa [Subsingleton.elim (fun j : Fin 0 ↦ f (fun i ↦ M i j)) (M ⟨0, hn⟩)]
  · exact ⟨m + 1, Nat.succ_pos m, R, rfl⟩

/-- On any subsingleton (empty or one-element) carrier, every clone is finitely related. -/
theorem isFinitelyRelated_of_subsingleton [Subsingleton A] (C : Clone A) :
    C.IsFinitelyRelated := by
  rw [Subsingleton.elim C (⊤ : Clone A)]
  exact isFinitelyRelated_top A

/-- On a finite carrier `A`, the subtype of finitely related clones is countable. -/
theorem countable_isFinitelyRelated (A : Type u) [Finite A] :
    Countable {C : Clone A // C.IsFinitelyRelated} := by
  classical
  let φ : {C : Clone A // C.IsFinitelyRelated} → Σ m : ℕ, Set (Fin m → A) :=
    fun C ↦ ⟨C.property.choose, C.property.choose_spec.choose⟩
  have hφ : ∀ C : {C : Clone A // C.IsFinitelyRelated}, polRel (φ C).2 = C.val :=
    fun C ↦ C.property.choose_spec.choose_spec.symm
  have hinj : Function.Injective φ := fun C₁ C₂ h ↦ Subtype.ext <| by
    rw [← hφ C₁, ← hφ C₂, h]
  exact hinj.countable

/-- On a finite carrier `A`, there are at most countably many (`≤ ℵ₀`) finitely related clones. -/
theorem card_isFinitelyRelated_le_aleph0 (A : Type u) [Finite A] :
    Cardinal.mk {C : Clone A // C.IsFinitelyRelated} ≤ Cardinal.aleph0 := by
  have _ : Countable {C : Clone A // C.IsFinitelyRelated} := countable_isFinitelyRelated A
  exact Cardinal.mk_le_aleph0

end PolymorphismClones

section OpTableChain

variable {A : Type u} [Finite A]

/-- For a clone `C` on a finite carrier `A` and an arity `N : ℕ`, the `|A|^N`-ary operation-table
relation `C.opTableRel N : Set (Fin (Nat.card (Fin N → A)) → A)` obtained by evaluating operations
`g ∈ C.ops N` along `(Finite.equivFin (Fin N → A)).symm`. -/
@[expose]
noncomputable def opTableRel (C : Clone A) (N : ℕ) :
    Set (Fin (Nat.card (Fin N → A)) → A) :=
  {t | ∃ g ∈ C.ops N, t = fun j ↦ g ((Finite.equivFin (Fin N → A)).symm j)}

/-- Definitional unfolding of `Clone.opTableRel`. -/
lemma opTableRel_def (C : Clone A) (N : ℕ) :
    C.opTableRel N =
      {t | ∃ g ∈ C.ops N, t = fun j ↦ g ((Finite.equivFin (Fin N → A)).symm j)} :=
  rfl

/-- Membership characterization for `Clone.opTableRel`: a tuple `t` belongs to `C.opTableRel N` if
and only if the associated `N`-ary operation `y ↦ t (Finite.equivFin (Fin N → A) y)` belongs to
`C.ops N`. -/
@[simp, grind =]
theorem mem_opTableRel_iff (C : Clone A) (N : ℕ)
    {t : Fin (Nat.card (Fin N → A)) → A} :
    t ∈ C.opTableRel N ↔
      (fun y : Fin N → A ↦ t (Finite.equivFin (Fin N → A) y)) ∈ C.ops N := by
  let e := Finite.equivFin (Fin N → A)
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa [e] using hg
  · intro ht
    exact ⟨fun y ↦ t (e y), ht, funext fun j ↦ by simp [e]⟩

/-- An operation `f : (Fin k → A) → A` preserves `C.opTableRel N` if and only if `C.ops N` is
closed under post-composing `N`-ary tuples of operations in `C.ops N` with `f`. -/
@[grind =]
theorem opPreservesRel_opTableRel_iff (C : Clone A) (N : ℕ) {k : ℕ}
    {f : (Fin k → A) → A} :
    OpPreservesRel f (C.opTableRel N) ↔
      ∀ g : Fin k → (Fin N → A) → A, (∀ i, g i ∈ C.ops N) →
        (fun y ↦ f (fun i ↦ g i y)) ∈ C.ops N := by
  let e := Finite.equivFin (Fin N → A)
  rw [opPreservesRel_iff]
  constructor
  · intro hf g hg
    have hmem := hf (fun i j ↦ g i (e.symm j)) fun i ↦ by
      rw [mem_opTableRel_iff]
      simpa [e] using hg i
    rw [mem_opTableRel_iff] at hmem
    simpa [e] using hmem
  · intro hf M hM
    rw [mem_opTableRel_iff]
    exact hf (fun i y ↦ M i (e y)) fun i ↦ (mem_opTableRel_iff C N).mp (hM i)

/-- Membership characterization for the polymorphism clone `Clone.polRel (C.opTableRel N)` of the
`N`-ary operation-table relation of `C`. -/
@[grind =]
theorem mem_polRel_opTableRel_ops_iff (C : Clone A) (N : ℕ) {k : ℕ}
    {f : (Fin k → A) → A} :
    f ∈ (polRel (C.opTableRel N)).ops k ↔
      0 < k ∧ ∀ g : Fin k → (Fin N → A) → A, (∀ i, g i ∈ C.ops N) →
        (fun y ↦ f (fun i ↦ g i y)) ∈ C.ops N := by
  rw [mem_polRel_ops_iff, opPreservesRel_opTableRel_iff]

/-- For every `N : ℕ`, `Clone.polRel (C.opTableRel N)` is finitely related. -/
theorem isFinitelyRelated_polRel_opTableRel (C : Clone A) (N : ℕ) :
    (polRel (C.opTableRel N)).IsFinitelyRelated :=
  isFinitelyRelated_polRel (C.opTableRel N)

/-- Every clone `C` is contained in `Clone.polRel (C.opTableRel N)` for every `N : ℕ`. -/
theorem le_polRel_opTableRel (C : Clone A) (N : ℕ) :
    C ≤ polRel (C.opTableRel N) :=
  fun _ _ hf ↦ (mem_polRel_opTableRel_ops_iff C N).mpr
    ⟨C.pos_of_mem hf, fun _ hg ↦ C.comp_mem hf hg⟩

/-- At `N = 0`, the operation-table polymorphism clone `Clone.polRel (C.opTableRel 0)` is `⊤`. -/
@[simp]
theorem polRel_opTableRel_zero (C : Clone A) : polRel (C.opTableRel 0) = ⊤ := by
  ext k f
  simp only [mem_polRel_opTableRel_ops_iff, mem_top_ops_iff, and_iff_left_iff_imp]
  exact fun hk g hg ↦ False.elim (C.notMem_ops_zero (g ⟨0, hk⟩) (hg ⟨0, hk⟩))

/-- The family `N ↦ Clone.polRel (C.opTableRel N)` is antitone: increasing the slice arity shrinks
or preserves the polymorphism clone. -/
theorem polRel_opTableRel_anti (C : Clone A) :
    Antitone (fun N : ℕ ↦ polRel (C.opTableRel N)) := by
  intro N₁ N₂ hN
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · dsimp only
    rw [polRel_opTableRel_zero]
    exact le_top
  · intro k f hf
    rcases (mem_polRel_opTableRel_ops_iff C N₂).mp hf with ⟨hk, hfN₂⟩
    refine (mem_polRel_opTableRel_ops_iff C N₁).mpr ⟨hk, fun g hg ↦ ?_⟩
    let ι : Fin N₁ → Fin N₂ := Fin.castLE hN
    let ρ : Fin N₂ → Fin N₁ := fun r ↦ if hr : r.val < N₁ then ⟨r.val, hr⟩ else ⟨0, hN₁⟩
    have hcomp : ∀ x : Fin N₁ → A, (x ∘ ρ) ∘ ι = x := fun x ↦
      funext fun s ↦ by simp [ι, ρ, s.isLt]
    have hH : (fun z : Fin N₂ → A ↦ f (fun i ↦ minorOp (g i) ι z)) ∈ C.ops N₂ :=
      hfN₂ (fun i ↦ minorOp (g i) ι) fun i ↦ C.minorOp_mem (hg i) ι
    have hminor := C.minorOp_mem hH ρ
    have heq : minorOp (fun z : Fin N₂ → A ↦ f (fun i ↦ minorOp (g i) ι z)) ρ =
        fun y ↦ f (fun i ↦ g i y) :=
      funext fun y ↦ by
        rw [minorOp_apply]
        exact congrArg f <| funext fun i ↦ by rw [minorOp_apply, hcomp y]
    rwa [heq] at hminor

/-- One-step antitonicity `Clone.polRel (C.opTableRel (N + 1)) ≤ Clone.polRel (C.opTableRel N)`. -/
theorem polRel_opTableRel_succ_le (C : Clone A) (N : ℕ) :
    polRel (C.opTableRel (N + 1)) ≤ polRel (C.opTableRel N) :=
  polRel_opTableRel_anti C (Nat.le_succ N)

/-- For every `k ≤ N`, `Clone.polRel (C.opTableRel N)` agrees with `C` on `k`-ary operations. -/
theorem polRel_opTableRel_ops_eq_of_le (C : Clone A) {k N : ℕ} (hkN : k ≤ N) :
    (polRel (C.opTableRel N)).ops k = C.ops k := by
  refine Set.Subset.antisymm (fun f hf ↦ ?_) (le_polRel_opTableRel C N k)
  rcases (mem_polRel_opTableRel_ops_iff C N).mp hf with ⟨hk, hfN⟩
  let ι : Fin k → Fin N := Fin.castLE hkN
  let ρ : Fin N → Fin k := fun r ↦ if hr : r.val < k then ⟨r.val, hr⟩ else ⟨0, hk⟩
  have hH : (fun y : Fin N → A ↦ f (fun i ↦ y (ι i))) ∈ C.ops N :=
    hfN (fun i y ↦ y (ι i)) fun i ↦ C.proj_mem (ι i)
  have hminor := C.minorOp_mem hH ρ
  have heq : minorOp (fun y : Fin N → A ↦ f (fun i ↦ y (ι i))) ρ = f :=
    funext fun x ↦ by
      rw [minorOp_apply]
      exact congrArg f <| funext fun i ↦ by simp [ι, ρ, i.isLt]
  rwa [heq] at hminor

/-- For every arity `k : ℕ`, `(Clone.polRel (C.opTableRel k)).ops k = C.ops k`. -/
@[simp]
theorem polRel_opTableRel_ops_self (C : Clone A) (k : ℕ) :
    (polRel (C.opTableRel k)).ops k = C.ops k :=
  polRel_opTableRel_ops_eq_of_le C le_rfl

/-- Every clone on a finite carrier is the infimum of its operation-table polymorphism clones over
all `N : ℕ`. -/
theorem iInf_polRel_opTableRel (C : Clone A) :
    (⨅ N : ℕ, polRel (C.opTableRel N)) = C := by
  refine le_antisymm (fun k f hf ↦ ?_) (le_iInf fun N ↦ le_polRel_opTableRel C N)
  rw [← polRel_opTableRel_ops_self C k]
  exact ((mem_iInf_ops_iff (C := fun N ↦ polRel (C.opTableRel N))).mp hf).2 k

/-- Every clone on a finite carrier is the infimum of its positive-arity operation-table
polymorphism clones `Clone.polRel (C.opTableRel N)` (`N > 0`). -/
theorem iInf_pos_polRel_opTableRel (C : Clone A) :
    (⨅ N : {N : ℕ // 0 < N}, polRel (C.opTableRel N.val)) = C := by
  refine le_antisymm (fun k f hf ↦ ?_) (le_iInf fun N ↦ le_polRel_opTableRel C N.val)
  rcases mem_iInf_ops_iff.mp hf with ⟨hk, hmem⟩
  rw [← polRel_opTableRel_ops_self C k]
  exact hmem ⟨k, hk⟩

end OpTableChain

section LexForksAndSubpowerRigidity

variable {A : Type u} [LinearOrder A]

/-- A triple `(v, a, b)` with `v : Fin n → A` and `a, b : A` is a lexicographic fork of a clone `C`
at arity `n` if `C.ops n` contains operations `f` and `g` agreeing on all `u : Fin n → A` strictly
lexicographically below `v` (`toLex u < toLex v`) while taking values `f v = a` and `g v = b`. -/
@[expose]
def HasLexFork (C : Clone A) (n : ℕ) (v : Fin n → A) (a b : A) : Prop :=
  ∃ f ∈ C.ops n, ∃ g ∈ C.ops n,
    (∀ u : Fin n → A, toLex u < toLex v → f u = g u) ∧ f v = a ∧ g v = b

/-- Definitional unfolding of `Clone.HasLexFork`. -/
lemma hasLexFork_def (C : Clone A) (n : ℕ) (v : Fin n → A) (a b : A) :
    C.HasLexFork n v a b =
      ∃ f ∈ C.ops n, ∃ g ∈ C.ops n,
        (∀ u : Fin n → A, toLex u < toLex v → f u = g u) ∧ f v = a ∧ g v = b :=
  rfl

/-- Characterization of `Clone.HasLexFork`. -/
@[grind =]
lemma hasLexFork_iff {C : Clone A} {n : ℕ} {v : Fin n → A} {a b : A} :
    C.HasLexFork n v a b ↔
      ∃ f ∈ C.ops n, ∃ g ∈ C.ops n,
        (∀ u : Fin n → A, toLex u < toLex v → f u = g u) ∧ f v = a ∧ g v = b :=
  Iff.rfl

/-- Every lexicographic fork of a clone occurs at a strictly positive arity. -/
theorem HasLexFork.pos {C : Clone A} {n : ℕ} {v : Fin n → A} {a b : A}
    (h : C.HasLexFork n v a b) : 0 < n := by
  rcases h with ⟨_, hf, _⟩
  exact C.pos_of_mem hf

/-- Lexicographic forks are upward closed with respect to clone inclusion. -/
theorem HasLexFork.mono {C₁ C₂ : Clone A} {n : ℕ} {v : Fin n → A} {a b : A}
    (h : C₁.HasLexFork n v a b) (hle : C₁ ≤ C₂) : C₂.HasLexFork n v a b := by
  rcases h with ⟨f, hf, g, hg, hlt, hfv, hgv⟩
  exact ⟨f, hle n hf, g, hle n hg, hlt, hfv, hgv⟩

/-- **Mal'cev Subpower Rigidity at Arity `n`**: If `C₂ ≤ C₁` are clones on a finite linearly ordered
carrier `A`, `C₂` contains a ternary Mal'cev operation `d`, and every `n`-ary lexicographic fork of
`C₁` is already a lexicographic fork of `C₂`, then `C₁.ops n = C₂.ops n`. -/
theorem ops_eq_of_le_of_hasLexFork [Finite A] {C₁ C₂ : Clone A} (hle : C₂ ≤ C₁)
    {d : (Fin 3 → A) → A} (hd_mem : d ∈ C₂.ops 3)
    (hd : PaperLib.IsMalcevOperation (fun a b c ↦ d ![a, b, c])) {n : ℕ}
    (hfork : ∀ (v : Fin n → A) (a b : A), C₁.HasLexFork n v a b → C₂.HasLexFork n v a b) :
    C₁.ops n = C₂.ops n := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (hle n)
  have hn : 0 < n := C₁.pos_of_mem hx
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (Lex (Fin n → A)) := Fintype.ofEquiv (Fin n → A) toLex
  let M : ℕ := Fintype.card (Lex (Fin n → A))
  let enum : Fin M ≃o Lex (Fin n → A) := Fintype.orderIsoFinOfCardEq (Lex (Fin n → A)) rfl
  have hlex_not_le : ∀ {u w : Fin n → A}, toLex u < toLex w → ¬ (toLex w ≤ toLex u) := by
    rintro u w ⟨i, hi_eq, hi_lt⟩ hle
    exact hi_lt.not_ge (Pi.apply_le_of_toLex hle fun j hj ↦ (hi_eq j hj).symm)
  have hlex_of_not_le : ∀ {u w : Fin n → A}, ¬ (toLex w ≤ toLex u) → toLex u < toLex w := by
    intro u w hnot_le
    by_contra hnot_lt
    by_cases hwu : toLex w < toLex u
    · exact hnot_le (le_of_not_ge (hlex_not_le hwu))
    · have heq : u = w :=
        (Pi.trichotomous_lex (r := (· < · : Fin n → Fin n → Prop))
          (s := fun {_} ↦ (· < · : A → A → Prop))).trichotomous u w hnot_lt hwu
      exact hnot_le (heq ▸ le_rfl)
  have hind : ∀ k : ℕ, k ≤ M →
      ∃ y ∈ C₂.ops n, ∀ r : Fin M, r.val < k → y (ofLex (enum r)) = x (ofLex (enum r)) := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨fun z ↦ z ⟨0, hn⟩, C₂.proj_mem ⟨0, hn⟩,
        fun _ hr ↦ False.elim (Nat.not_lt_zero _ hr)⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨y, hy, hy_eq⟩
      let v : Fin n → A := ofLex (enum ⟨k, hk⟩)
      have hc₁ : C₁.HasLexFork n v (y v) (x v) := by
        refine ⟨y, hle n hy, x, hx, fun u hlt ↦ ?_, rfl, rfl⟩
        have hnot_le : ¬ (enum ⟨k, hk⟩ ≤ toLex u) := by
          simpa [v] using hlex_not_le hlt
        have hlt' : (enum.symm (toLex u)).val < k := by
          by_contra hge
          have hle_fin : (⟨k, hk⟩ : Fin M) ≤ enum.symm (toLex u) :=
            Fin.le_def.mpr (Nat.le_of_not_lt hge)
          exact hnot_le (by simpa using enum.monotone hle_fin)
        simpa using hy_eq (enum.symm (toLex u)) hlt'
      rcases hfork v (y v) (x v) hc₁ with ⟨p, hp, q, hq, hpq, hpv, hqv⟩
      let y' : (Fin n → A) → A := fun z ↦ d ![y z, p z, q z]
      have hy'_mem : y' ∈ C₂.ops n := by
        have hcomp := C₂.comp_mem hd_mem (g := ![y, p, q]) fun i ↦ by
          fin_cases i <;> assumption
        have heq :
            (fun z : Fin n → A ↦ d (fun i ↦ (![y, p, q] : Fin 3 → (Fin n → A) → A) i z)) = y' :=
          funext fun z ↦ congrArg d <| funext fun i ↦ by fin_cases i <;> rfl
        rwa [heq] at hcomp
      refine ⟨y', hy'_mem, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq_k
      · have hnot_le : ¬ (toLex v ≤ toLex (ofLex (enum r))) := by
          intro hle_v
          have hle_r : (⟨k, hk⟩ : Fin M) ≤ r := by
            simpa [v] using enum.symm.monotone hle_v
          exact Nat.not_le_of_lt hlt (Fin.le_def.mp hle_r)
        have hpq_r : p (ofLex (enum r)) = q (ofLex (enum r)) :=
          hpq _ (hlex_of_not_le hnot_le)
        calc
          y' (ofLex (enum r)) =
              d ![y (ofLex (enum r)), p (ofLex (enum r)), p (ofLex (enum r))] := by
            simp [y', hpq_r]
          _ = y (ofLex (enum r)) := hd.apply_self_right _ _
          _ = x (ofLex (enum r)) := hy_eq r hlt
      · have hr_eq : r = ⟨k, hk⟩ := Fin.ext heq_k
        subst hr_eq
        calc
          y' v = d ![y v, y v, x v] := by simp [y', hpv, hqv]
          _ = x v := hd.apply_self_left (y v) (x v)
  rcases hind M le_rfl with ⟨y, hy, hy_eq⟩
  have hxy : x = y := funext fun z ↦ by
    have hz := hy_eq (enum.symm (toLex z)) (enum.symm (toLex z)).isLt
    simpa using hz.symm
  rwa [hxy]

/-- **Global Mal'cev Subpower Rigidity**: Nested clones `C₂ ≤ C₁` on a finite linearly ordered
carrier `A` sharing a ternary Mal'cev operation `d ∈ C₂.ops 3` coincide whenever every
lexicographic fork of `C₁` is a lexicographic fork of `C₂`. -/
theorem eq_of_le_of_hasLexFork [Finite A] {C₁ C₂ : Clone A} (hle : C₂ ≤ C₁)
    {d : (Fin 3 → A) → A} (hd_mem : d ∈ C₂.ops 3)
    (hd : PaperLib.IsMalcevOperation (fun a b c ↦ d ![a, b, c]))
    (hfork : ∀ (n : ℕ) (v : Fin n → A) (a b : A),
      C₁.HasLexFork n v a b → C₂.HasLexFork n v a b) :
    C₁ = C₂ := by
  ext n f
  rw [ops_eq_of_le_of_hasLexFork hle hd_mem hd (hfork n)]

/-- **Downward Subword Transfer of Lexicographic Forks**: In a constantive clone `C`, if `w` embeds
as a scattered subword into `v` along a strictly monotone map `τ : Fin m → Fin n` (`m > 0`), then
every lexicographic fork `(v, a, b)` of `C` at arity `n` transfers downward to a lexicographic fork
`(w, a, b)` of `C` at arity `m`. -/
theorem HasLexFork.of_strictMono {C : Clone A} (hC : C.IsConstantive) {m n : ℕ} (hm : 0 < m)
    {w : Fin m → A} {v : Fin n → A} {τ : Fin m → Fin n} (hτ : StrictMono τ)
    (hvw : ∀ r : Fin m, v (τ r) = w r) {a b : A} (hfork : C.HasLexFork n v a b) :
    C.HasLexFork m w a b := by
  classical
  rcases hfork with ⟨f', hf', g', hg', hlt_fg, hfv, hgv⟩
  let ψ : Fin n → (Fin m → A) → A := fun s ↦
    if h : ∃ r : Fin m, τ r = s then fun z ↦ z h.choose else fun _ ↦ v s
  have hψ_mem : ∀ s : Fin n, ψ s ∈ C.ops m := fun s ↦ by
    by_cases h : ∃ r : Fin m, τ r = s
    · simpa [ψ, h] using C.proj_mem h.choose
    · simpa [ψ, h] using hC.const_mem hm (v s)
  let Ψ : (Fin m → A) → Fin n → A := fun z s ↦ ψ s z
  have hΨ_tau : ∀ (z : Fin m → A) (r : Fin m), Ψ z (τ r) = z r := fun z r ↦ by
    have hex : ∃ r' : Fin m, τ r' = τ r := ⟨r, rfl⟩
    have hchoose : hex.choose = r := hτ.injective hex.choose_spec
    simp [Ψ, ψ, hex, hchoose]
  have hΨ_w : Ψ w = v := funext fun s ↦ by
    by_cases h : ∃ r : Fin m, τ r = s
    · rcases h with ⟨r, rfl⟩
      rw [hΨ_tau, ← hvw r]
    · simp [Ψ, ψ, h]
  have hΨ_lex : ∀ z : Fin m → A, toLex z < toLex w → toLex (Ψ z) < toLex v := by
    rintro z ⟨r₀, hr₀_eq, hr₀_lt⟩
    refine ⟨τ r₀, fun s hs ↦ ?_, ?_⟩
    · by_cases h : ∃ r : Fin m, τ r = s
      · rcases h with ⟨r, rfl⟩
        have hr_lt : r < r₀ := hτ.lt_iff_lt.mp hs
        have hzr : z r = w r := hr₀_eq r hr_lt
        simpa [hΨ_tau, hvw r] using hzr
      · simp [Ψ, ψ, h]
    · simpa [hΨ_tau, hvw r₀] using hr₀_lt
  refine ⟨fun z ↦ f' (Ψ z), C.comp_mem hf' hψ_mem, fun z ↦ g' (Ψ z), C.comp_mem hg' hψ_mem,
    fun z hz ↦ hlt_fg (Ψ z) (hΨ_lex z hz), ?_, ?_⟩
  · simpa [hΨ_w] using hfv
  · simpa [hΨ_w] using hgv

/-- Contrapositive upward-closure of non-forks: in a constantive clone `C`, if `(w, a, b)` is not
a lexicographic fork at arity `m > 0` and `w` embeds as a scattered subword into `v`, then
`(v, a, b)` is not a lexicographic fork at arity `n`. -/
theorem not_hasLexFork_of_strictMono {C : Clone A} (hC : C.IsConstantive) {m n : ℕ} (hm : 0 < m)
    {w : Fin m → A} {v : Fin n → A} {τ : Fin m → Fin n} (hτ : StrictMono τ)
    (hvw : ∀ r : Fin m, v (τ r) = w r) {a b : A} (hnot : ¬ C.HasLexFork m w a b) :
    ¬ C.HasLexFork n v a b :=
  fun hv ↦ hnot (hv.of_strictMono hC hm hτ hvw)

end LexForksAndSubpowerRigidity

end Clone

section HigmanSubword

/-- **Higman's Subword Extraction for Colored Finite-Alphabet Tuples**: Given finite types `A` and
`B`, arities `n : ℕ → ℕ`, tuples `v : ∀ i, Fin (n i) → A`, and colors `c : ℕ → B`, there exist
indices `i < j` with `c i = c j` and a strictly monotone embedding `τ : Fin (n i) → Fin (n j)` such
that `v j (τ r) = v i r` for all `r : Fin (n i)`. -/
theorem exists_lt_strictMono_subword {A B : Type*} [Finite A] [Finite B] (n : ℕ → ℕ)
    (v : ∀ i : ℕ, Fin (n i) → A) (c : ℕ → B) :
    ∃ i j : ℕ, i < j ∧ c i = c j ∧
      ∃ τ : Fin (n i) → Fin (n j), StrictMono τ ∧ ∀ r : Fin (n i), v j (τ r) = v i r := by
  have hwqo :=
    (Finite.wellQuasiOrdered (· = · : B → B → Prop)).prod_rel
      (List.wellQuasiOrdered_sublist (α := A))
  obtain ⟨i, j, hij, hcij, hsub⟩ := hwqo fun k ↦ (c k, List.ofFn (v k))
  have hdom := Order.dominatedSubword_eq_iff_sublist.mpr hsub
  obtain ⟨f, hf, hrel⟩ := Order.dominatedSubword_iff_exists_strictMono.mp hdom
  let ei : Fin (n i) ≃o Fin (List.ofFn (v i)).length := Fin.castOrderIso List.length_ofFn.symm
  let ej : Fin (List.ofFn (v j)).length ≃o Fin (n j) := Fin.castOrderIso List.length_ofFn
  refine ⟨i, j, hij, hcij, fun r ↦ ej (f (ei r)), ej.strictMono.comp (hf.comp ei.strictMono),
    fun r ↦ ?_⟩
  have hr := hrel (ei r)
  simp only [List.get_ofFn] at hr
  have hei : Fin.cast List.length_ofFn (ei r) = r := Fin.ext rfl
  have hej : Fin.cast List.length_ofFn (f (ei r)) = ej (f (ei r)) := Fin.ext rfl
  rw [hei, hej] at hr
  exact hr.symm

end HigmanSubword

namespace Clone

section AichingerTheorem

variable {A : Type u} [Finite A]

/-- **Descending Chain Condition for Constantive Mal'cev Clones**: On any finite carrier `A`, there
is no strictly descending infinite chain `D 0 > D 1 > D 2 > ⋯` of constantive clones containing a
common ternary Mal'cev operation `d`. -/
theorem not_exists_strictAnti_isConstantive_malcev {d : (Fin 3 → A) → A}
    (hd : PaperLib.IsMalcevOperation (fun a b c ↦ d ![a, b, c])) :
    ¬ ∃ D : ℕ → Clone A, ∀ i : ℕ, (D i).IsConstantive ∧ d ∈ (D i).ops 3 ∧ D (i + 1) < D i := by
  classical
  rintro ⟨D, hD⟩
  let _ : LinearOrder A :=
    LinearOrder.lift' (Finite.equivFin A) (Finite.equivFin A).injective
  have hanti : Antitone D := antitone_nat_of_succ_le fun i ↦ (hD i).2.2.le
  have hex : ∀ i : ℕ, ∃ (n : ℕ) (v : Fin n → A) (ab : A × A),
      (D i).HasLexFork n v ab.1 ab.2 ∧ ¬ (D (i + 1)).HasLexFork n v ab.1 ab.2 := by
    intro i
    have hlt : D (i + 1) < D i := (hD i).2.2
    have hne : ∃ n : ℕ, (D i).ops n ≠ (D (i + 1)).ops n := by
      by_contra h_all
      push Not at h_all
      exact hlt.ne (Clone.ext (funext fun n ↦ (h_all n).symm))
    rcases hne with ⟨n, hn_ne⟩
    have hnot_all :
        ¬ ∀ (v : Fin n → A) (a b : A),
          (D i).HasLexFork n v a b → (D (i + 1)).HasLexFork n v a b :=
      fun hall ↦ hn_ne (ops_eq_of_le_of_hasLexFork hlt.le (hD (i + 1)).2.1 hd hall)
    push Not at hnot_all
    rcases hnot_all with ⟨v, a, b, hfi, hnot_fi1⟩
    exact ⟨n, v, (a, b), hfi, hnot_fi1⟩
  choose n v ab hfork_i hnot_fork_succ using hex
  obtain ⟨i, j, hij, hab, τ, hτ, hvw⟩ := exists_lt_strictMono_subword n v ab
  have hni_pos : 0 < n i := (hfork_i i).pos
  have hfork_j_sub : (D j).HasLexFork (n i) (v i) (ab j).1 (ab j).2 :=
    (hfork_i j).of_strictMono (hD j).1 hni_pos hτ hvw
  rw [← hab] at hfork_j_sub
  have hle_ji : D j ≤ D (i + 1) := hanti (Nat.succ_le_of_lt hij)
  exact hnot_fork_succ i (hfork_j_sub.mono hle_ji)

/-- **Explicit Arity-Slice Stabilization for Constantive Mal'cev Clones**: For every constantive
Mal'cev clone `C` on a finite carrier `A`, there exists `N > 0` such that
`C = Clone.polRel (C.opTableRel N)`. -/
theorem IsConstantive.exists_pos_eq_polRel_opTableRel {C : Clone A} (hC : C.IsConstantive)
    (hM : C.IsMalcev) : ∃ N : ℕ, 0 < N ∧ C = polRel (C.opTableRel N) := by
  classical
  rcases isMalcev_iff.mp hM with ⟨d, hd_mem, hd⟩
  let E : ℕ → Clone A := fun N ↦ polRel (C.opTableRel N)
  by_cases hstab : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → E N = E N₀
  · rcases hstab with ⟨N₀, hN₀⟩
    refine ⟨max 1 N₀, Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 N₀), ?_⟩
    have hE_eq : E (max 1 N₀) = E N₀ := hN₀ (max 1 N₀) (le_max_right 1 N₀)
    change C = E (max 1 N₀)
    rw [hE_eq]
    refine le_antisymm (le_polRel_opTableRel C N₀) fun k f hf ↦ ?_
    have hmax : E (max k N₀) = E N₀ := hN₀ (max k N₀) (le_max_right k N₀)
    rw [← hmax] at hf
    have hle_k : E (max k N₀) ≤ E k := polRel_opTableRel_anti C (le_max_left k N₀)
    rw [← polRel_opTableRel_ops_self C k]
    exact hle_k k hf
  · push Not at hstab
    have hstep : ∀ m : ℕ, ∃ n : ℕ, E n < E m := by
      intro m
      rcases hstab m with ⟨n, hmn, hne⟩
      exact ⟨n, lt_of_le_of_ne (polRel_opTableRel_anti C hmn) hne⟩
    choose next hnext using hstep
    let idx : ℕ → ℕ := fun i ↦ Nat.rec 1 (fun _ r ↦ next r) i
    refine False.elim (not_exists_strictAnti_isConstantive_malcev hd ⟨fun i ↦ E (idx i), ?_⟩)
    intro i
    exact ⟨hC.mono (le_polRel_opTableRel C (idx i)),
      le_polRel_opTableRel C (idx i) 3 hd_mem, hnext (idx i)⟩

/-- **Aichinger's Finite-Relatedness Theorem** (Aichinger 2010): Every constantive Mal'cev clone on
a finite carrier `A` is finitely related. -/
theorem IsConstantive.isFinitelyRelated_of_isMalcev {C : Clone A} (hC : C.IsConstantive)
    (hM : C.IsMalcev) : C.IsFinitelyRelated := by
  rcases hC.exists_pos_eq_polRel_opTableRel hM with ⟨N, _, hEq⟩
  exact ⟨Nat.card (Fin N → A), C.opTableRel N, hEq⟩

end AichingerTheorem

section CountableConstantiveMalcev

/-- On a finite carrier `A`, the subtype of constantive Mal'cev clones is countable. -/
theorem countable_constantive_malcev (A : Type u) [Finite A] :
    Countable {C : Clone A // C.IsConstantive ∧ C.IsMalcev} := by
  have _ : Countable {C : Clone A // C.IsFinitelyRelated} := countable_isFinitelyRelated A
  let ι : {C : Clone A // C.IsConstantive ∧ C.IsMalcev} →
      {C : Clone A // C.IsFinitelyRelated} :=
    fun C ↦ ⟨C.val, C.property.1.isFinitelyRelated_of_isMalcev C.property.2⟩
  have hinj : Function.Injective ι := fun C₁ C₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.val) h)
  exact hinj.countable

/-- **Countability of Constantive Mal'cev Clones**: On any finite carrier `A`, there are at most
countably many (`≤ ℵ₀`) constantive Mal'cev clones. -/
theorem card_constantive_malcev_le_aleph0 (A : Type u) [Finite A] :
    Cardinal.mk {C : Clone A // C.IsConstantive ∧ C.IsMalcev} ≤ Cardinal.aleph0 := by
  have _ : Countable {C : Clone A // C.IsConstantive ∧ C.IsMalcev} :=
    countable_constantive_malcev A
  exact Cardinal.mk_le_aleph0

end CountableConstantiveMalcev

end Clone

section Benchmarks

namespace FirstOrder.Language

/-- For every finite additive group `(G, +)`, its additive-magma polynomial clone is finitely
related. -/
theorem isFinitelyRelated_polyClone_addMagmaLang (G : Type u)
    [AddGroup G] [Finite G] :
    (polyClone addMagmaLang G).IsFinitelyRelated :=
  (isConstantive_polyClone addMagmaLang G).isFinitelyRelated_of_isMalcev
    isMalcev_polyClone_addMagmaLang

/-- On the nontrivial finite additive group `ZMod 2`, the additive-magma polynomial clone is
finitely related. -/
theorem isFinitelyRelated_polyClone_addMagmaLang_zmod_two :
    (polyClone addMagmaLang (ZMod 2)).IsFinitelyRelated :=
  isFinitelyRelated_polyClone_addMagmaLang (ZMod 2)

end FirstOrder.Language

/-- On `Bool`, the polymorphism clone preserving `{false}` strictly contains the projection clone
`⊥`. -/
theorem Clone.bot_lt_polRel_false_bool :
    (⊥ : Clone Bool) < Clone.polRel {x : Fin 1 → Bool | x 0 = false} := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (fun _ : Fin 1 → Bool ↦ false) ∈
      (Clone.polRel {x : Fin 1 → Bool | x 0 = false}).ops 1 := by
    simp
  rw [← h] at hmem
  rcases Clone.mem_bot_ops_iff.mp hmem with ⟨i, hi⟩
  simpa using congrFun hi (fun _ ↦ true)

/-- On `Bool`, the polymorphism clone preserving `{false}` is strictly contained in the full clone
`⊤`. -/
theorem Clone.polRel_false_lt_top_bool :
    Clone.polRel {x : Fin 1 → Bool | x 0 = false} < (⊤ : Clone Bool) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : (fun x : Fin 1 → Bool ↦ !x 0) ∈ (⊤ : Clone Bool).ops 1 :=
    Clone.mem_top_ops_iff.mpr Nat.one_pos
  rw [← h] at hmem
  simp at hmem

/-- On `Bool`, the finitely related polymorphism clone preserving `{false}` is not constantive. -/
theorem Clone.not_isConstantive_polRel_false_bool :
    ¬ (Clone.polRel {x : Fin 1 → Bool | x 0 = false}).IsConstantive := by
  intro hC
  have htrue := Clone.isConstantive_iff.mp hC true
  simp at htrue

/-- Positive benchmark for `Clone.HasLexFork` on `Bool`: the projection clone `⊥` admits the binary
lexicographic fork `(![false, true], false, true)`. -/
theorem Clone.hasLexFork_bot_bool :
    (⊥ : Clone Bool).HasLexFork 2 ![false, true] false true := by
  refine ⟨fun x ↦ x 0, (⊥ : Clone Bool).proj_mem 0, fun x ↦ x 1, (⊥ : Clone Bool).proj_mem 1,
    ?_, rfl, rfl⟩
  rintro u ⟨i, hi_eq, hi_lt⟩
  fin_cases i
  · dsimp only [Pi.toLex_apply, Matrix.cons_val_zero] at hi_lt
    cases h0 : u 0 <;> exact False.elim (absurd (h0 ▸ hi_lt) (by decide))
  · have hu0 : u 0 = false := hi_eq 0 (by decide)
    dsimp only [Pi.toLex_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hi_lt
    have hu1 : u 1 = false := by
      cases h1 : u 1
      · rfl
      · exact False.elim (absurd (h1 ▸ hi_lt) (by decide))
    simp [hu0, hu1]

/-- Negative benchmark and constantivity-sharpness witness for `Clone.HasLexFork` on `Bool`:
although `![false]` embeds as a scattered subword into `![false, true]` and `⊥` admits
`HasLexFork 2 ![false, true] false true`, the non-constantive clone `⊥` does not admit
`HasLexFork 1 ![false] false true`. -/
theorem Clone.not_hasLexFork_bot_unary_bool :
    ¬ (⊥ : Clone Bool).HasLexFork 1 ![false] false true := by
  rintro ⟨f, hf, g, hg, -, hfv, hgv⟩
  rcases Clone.mem_bot_ops_iff.mp hf with ⟨i, rfl⟩
  rcases Clone.mem_bot_ops_iff.mp hg with ⟨j, rfl⟩
  fin_cases i
  fin_cases j
  exact Bool.false_ne_true (hfv.symm.trans hgv)

end Benchmarks

end PaperLib
