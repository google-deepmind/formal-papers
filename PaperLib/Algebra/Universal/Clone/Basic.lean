module

public import PaperLib.Algebra.Group.OmegaGroup.Malcev
public import Mathlib.Data.ZMod.Defs
public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Function Clones, Essential Arity, and Term/Polynomial Clones

This module develops the foundational universal-algebraic theory of function clones on arbitrary
types: the core carrier `PaperLib.Clone A` of positive-arity operations containing projections and
closed under superposition (`ops 0 = ∅`), its complete lattice structure and inductive closure
(`PaperLib.Clone.CloneGen`, `PaperLib.Clone.closure`), operation minors (`PaperLib.minorOp`) and
essential arity (`PaperLib.OpDependsOn`, `PaperLib.opEssentialArity`,
`PaperLib.IsEssentiallyUnaryOp`), constantive and Mal'cev clones (`PaperLib.Clone.IsConstantive`,
`PaperLib.Clone.IsMalcev`), carrier transport (`PaperLib.Clone.map`) and continuum cardinality
bounds (`PaperLib.Clone.card_le_continuum`), first-order term and polynomial clones
(`PaperLib.FirstOrder.Language.termClone`, `PaperLib.FirstOrder.Language.polyClone`,
`PaperLib.FirstOrder.Language.addMagmaLang`), and nontrivial benchmarks on `Bool` and `ZMod 2`.

## Main declarations

- `PaperLib.Clone`, `PaperLib.Clone.pos_of_mem`, `PaperLib.Clone.notMem_ops_zero`,
  `PaperLib.Clone.instCompleteLattice`, `PaperLib.Clone.CloneGen`, `PaperLib.Clone.closure`,
  `PaperLib.Clone.closure_le_iff`, `PaperLib.Clone.closure_ops_eq`.
- `PaperLib.minorOp`, `PaperLib.Clone.minorOp_mem`, `PaperLib.OpDependsOn`,
  `PaperLib.eq_of_forall_eq_of_opDependsOn`, `PaperLib.opDependsOn_minorOp_of_injective`,
  `PaperLib.opEssentialArity`, `PaperLib.opEssentialArity_le`,
  `PaperLib.opEssentialArity_eq_zero_iff`, `PaperLib.opEssentialArity_minorOp_of_injective`,
  `PaperLib.opEssentialArity_proj`, `PaperLib.IsEssentiallyUnaryOp`.
- `PaperLib.Clone.IsConstantive`, `PaperLib.Clone.IsMalcev`, `PaperLib.Clone.map`,
  `PaperLib.Clone.instUniqueOfSubsingleton`, `PaperLib.Clone.card_le_continuum`.
- `PaperLib.FirstOrder.Language.termClone`, `PaperLib.FirstOrder.Language.termClone_eq_closure`,
  `PaperLib.FirstOrder.Language.polyClone`, `PaperLib.FirstOrder.Language.polyClone_eq_closure`,
  `PaperLib.FirstOrder.Language.addMagmaLang`,
  `PaperLib.FirstOrder.Language.isMalcev_polyClone_addMagmaLang`, `PaperLib.Clone.bot_lt_top_bool`,
  `PaperLib.Clone.not_isConstantive_bot_bool`, `PaperLib.Clone.not_isMalcev_bot_bool`,
  `PaperLib.FirstOrder.Language.isMalcev_polyClone_addMagmaLang_zmod_two`.

## References

* Erhard Aichinger, Bernardo Rossi, *On the number of universal algebraic geometries*,
  arXiv:2107.11063 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

universe u v w

/-- A function clone on a carrier type `A` consists of a family of sets of positive-arity finitary
operations `(Fin n → A) → A` (with `ops 0 = ∅`) containing all coordinate projections and closed
under superposition. -/
@[ext]
structure Clone (A : Type u) where
  /-- For each arity `n : ℕ`, the set of `n`-ary operations `(Fin n → A) → A` in the clone.
  Clones consist of positive-arity operations (`ops 0 = ∅`), with constants represented by unary
  constant maps. -/
  ops : ∀ n : ℕ, Set ((Fin n → A) → A)
  /-- Clones contain no nullary (`0`-ary) operations (`ops 0 = ∅`). -/
  ops_zero : ops 0 = ∅
  /-- Every coordinate projection `(x₁, …, xₙ) ↦ xᵢ` (`i : Fin n`) belongs to the clone. -/
  proj_mem : ∀ {n : ℕ} (i : Fin n), (fun x : Fin n → A ↦ x i) ∈ ops n
  /-- Closure under superposition: composing an `n`-ary operation in the clone with `n` `k`-ary
  operations in the clone yields a `k`-ary operation in the clone. -/
  comp_mem : ∀ {n k : ℕ} {f : (Fin n → A) → A} {g : Fin n → (Fin k → A) → A},
    f ∈ ops n → (∀ i, g i ∈ ops k) → (fun x ↦ f (fun i ↦ g i x)) ∈ ops k

namespace Clone

section Basic

variable {A : Type u}

/-- Every operation in a clone has strictly positive arity. -/
theorem pos_of_mem {C : Clone A} {n : ℕ} {f : (Fin n → A) → A} (hf : f ∈ C.ops n) : 0 < n := by
  cases n with
  | zero => rw [C.ops_zero] at hf; exact False.elim hf
  | succ m => exact Nat.succ_pos m

/-- A clone contains no nullary operations. -/
@[simp, grind ←]
theorem notMem_ops_zero (C : Clone A) (f : (Fin 0 → A) → A) : f ∉ C.ops 0 := by
  rw [C.ops_zero]; exact Set.notMem_empty f

end Basic

section Lattice

variable {A : Type u}

/-- Partial order on `Clone A` given by pointwise inclusion at every arity. -/
instance instLE : LE (Clone A) where le C₁ C₂ := ∀ n, C₁.ops n ⊆ C₂.ops n

/-- Definitional unfolding of the order `≤` on `Clone A`. -/
lemma le_def (C₁ C₂ : Clone A) : (C₁ ≤ C₂) = ∀ n, C₁.ops n ⊆ C₂.ops n := rfl

/-- Characterization of `C₁ ≤ C₂` by inclusion of operations at every arity. -/
@[grind =]
lemma le_iff {C₁ C₂ : Clone A} : C₁ ≤ C₂ ↔ ∀ n, C₁.ops n ⊆ C₂.ops n := Iff.rfl

/-- `Clone A` is partially ordered by inclusion of operation sets at each arity. -/
instance instPartialOrder : PartialOrder (Clone A) where
  le := (· ≤ ·)
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := by ext n f; exact ⟨fun hf ↦ h₁ n hf, fun hf ↦ h₂ n hf⟩

/-- The projection clone $\mathcal{J}_A$, containing precisely the coordinate projections. -/
instance instBot : Bot (Clone A) where
  bot :=
    { ops := fun n ↦ {f | ∃ i : Fin n, f = fun x ↦ x i}
      ops_zero := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun i ↦ Fin.elim0 i
      proj_mem := fun i ↦ ⟨i, rfl⟩
      comp_mem := fun hf hg ↦ by
        rcases hf with ⟨i, rfl⟩; rcases hg i with ⟨j, hj⟩
        exact ⟨j, funext fun x ↦ by simpa using congrFun hj x⟩ }

/-- Membership in the bottom (projection) clone at arity `n`. -/
@[grind =]
lemma mem_bot_ops_iff {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (⊥ : Clone A).ops n ↔ ∃ i : Fin n, f = fun x ↦ x i := Iff.rfl

/-- The full clone of all positive-arity operations on `A`. -/
instance instTop : Top (Clone A) where
  top :=
    { ops := fun n ↦ if n = 0 then ∅ else Set.univ
      ops_zero := by simp
      proj_mem := fun i ↦ by simp [(Fin.pos i).ne']
      comp_mem := fun {n k _ g} hf hg ↦ by
        have hn : n ≠ 0 := fun h0 ↦ by subst h0; simp at hf
        have hgi := hg ⟨0, Nat.pos_of_ne_zero hn⟩
        have hk : k ≠ 0 := fun h0 ↦ by subst h0; simp at hgi
        simp [hk] }

/-- Membership in the top clone at arity `n`. -/
@[simp, grind =]
lemma mem_top_ops_iff {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (⊤ : Clone A).ops n ↔ 0 < n := by
  change f ∈ (if n = 0 then ∅ else Set.univ) ↔ 0 < n; cases n <;> simp

/-- Binary intersection (meet) of two clones on `A`. -/
instance instMin : Min (Clone A) where
  min C₁ C₂ :=
    { ops := fun n ↦ C₁.ops n ∩ C₂.ops n
      ops_zero := by simp [C₁.ops_zero, C₂.ops_zero]
      proj_mem := fun i ↦ ⟨C₁.proj_mem i, C₂.proj_mem i⟩
      comp_mem := fun hf hg ↦
        ⟨C₁.comp_mem hf.1 (fun i ↦ (hg i).1), C₂.comp_mem hf.2 (fun i ↦ (hg i).2)⟩ }

/-- Membership in the binary meet `C₁ ⊓ C₂` at arity `n`. -/
@[grind =]
lemma mem_inf_ops_iff {C₁ C₂ : Clone A} {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (C₁ ⊓ C₂).ops n ↔ f ∈ C₁.ops n ∧ f ∈ C₂.ops n := Iff.rfl

/-- Arbitrary intersection (infimum) of a set of clones on `A`. -/
instance instInfSet : InfSet (Clone A) where
  sInf S :=
    { ops := fun n ↦ if n = 0 then ∅ else ⋂ C ∈ S, C.ops n
      ops_zero := by simp
      proj_mem := fun i ↦ by
        simp only [(Fin.pos i).ne', ↓reduceIte, Set.mem_iInter]; exact fun C _ ↦ C.proj_mem i
      comp_mem := fun {n k _ g} hf hg ↦ by
        have hn : n ≠ 0 := fun h0 ↦ by subst h0; simp at hf
        have hgi := hg ⟨0, Nat.pos_of_ne_zero hn⟩
        have hk : k ≠ 0 := fun h0 ↦ by subst h0; simp at hgi
        simp only [hn, hk, ↓reduceIte, Set.mem_iInter] at hf hg ⊢
        exact fun C hC ↦ C.comp_mem (hf C hC) (fun i ↦ hg i C hC) }

/-- Membership in the infimum `sInf S` at arity `n`. -/
@[grind =]
lemma mem_sInf_ops_iff {S : Set (Clone A)} {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (sInf S).ops n ↔ 0 < n ∧ ∀ C ∈ S, f ∈ C.ops n := by
  change f ∈ (if n = 0 then ∅ else ⋂ C ∈ S, C.ops n) ↔ 0 < n ∧ ∀ C ∈ S, f ∈ C.ops n
  cases n <;> simp

/-- `Clone A` forms a complete lattice under pointwise inclusion of operation sets. -/
instance instCompleteLattice : CompleteLattice (Clone A) :=
  { completeLatticeOfInf (Clone A) (fun S ↦
      ⟨fun C hC n f hf ↦ ((mem_sInf_ops_iff (S := S)).mp hf).2 C hC,
        fun C hC n f hf ↦ (mem_sInf_ops_iff (S := S)).mpr
          ⟨C.pos_of_mem hf, fun D hD ↦ hC hD n hf⟩⟩) with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, top := ⊤, inf := (· ⊓ ·), sInf := sInf
    bot_le := fun C _ _ hf ↦ by rcases mem_bot_ops_iff.mp hf with ⟨i, rfl⟩; exact C.proj_mem i
    le_top := fun C _ _ hf ↦ mem_top_ops_iff.mpr (C.pos_of_mem hf)
    inf_le_left := fun _ _ _ _ hf ↦ hf.1
    inf_le_right := fun _ _ _ _ hf ↦ hf.2
    le_inf := fun _ _ _ h₁ h₂ n _ hf ↦ ⟨h₁ n hf, h₂ n hf⟩ }

/-- Membership in an indexed infimum `⨅ i, C i` at arity `n`. -/
@[grind =]
lemma mem_iInf_ops_iff {ι : Sort*} {C : ι → Clone A} {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (⨅ i, C i).ops n ↔ 0 < n ∧ ∀ i, f ∈ (C i).ops n := by
  rw [iInf, mem_sInf_ops_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Inductive membership predicate for the clone generated by a family of operations `G`. -/
inductive CloneGen (G : ∀ n : ℕ, Set ((Fin n → A) → A)) : ∀ {n : ℕ}, ((Fin n → A) → A) → Prop
  /-- Every coordinate projection is generated by `G`. -/
  | proj {n : ℕ} (i : Fin n) : CloneGen G (fun x : Fin n → A ↦ x i)
  /-- Composing a positive-arity generator in `G` with already generated `n`-ary operations yields a
  generated `n`-ary operation. -/
  | comp {m n : ℕ} (hm : 0 < m) {f : (Fin m → A) → A} (hf : f ∈ G m)
      {g : Fin m → (Fin n → A) → A} (hg : ∀ i, CloneGen G (g i)) :
      CloneGen G (fun x ↦ f (fun i ↦ g i x))

private lemma cloneGen_pos {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n : ℕ} {f : (Fin n → A) → A}
    (hf : CloneGen G f) : 0 < n := by
  induction hf with
  | proj i => exact Fin.pos i
  | comp hm _ _ ih => exact ih ⟨0, hm⟩

private lemma cloneGen_comp_mem {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {m k : ℕ}
    {f : (Fin m → A) → A} (hf : CloneGen G f) {g : Fin m → (Fin k → A) → A}
    (hg : ∀ i, CloneGen G (g i)) : CloneGen G (fun x ↦ f (fun i ↦ g i x)) := by
  induction hf with
  | proj i => exact hg i
  | comp hm hf' _ ih => exact CloneGen.comp hm hf' (fun i ↦ ih i hg)

/-- The clone generated by an operation family `G`, discarding nullary operations in `G 0`. -/
@[expose]
def closure (G : ∀ n : ℕ, Set ((Fin n → A) → A)) : Clone A where
  ops n := {f | CloneGen G f}
  ops_zero := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hf ↦ Nat.not_lt_zero 0 (cloneGen_pos hf)
  proj_mem i := CloneGen.proj i
  comp_mem hf hg := by exact cloneGen_comp_mem hf hg

/-- Definitional unfolding of `Clone.closure`. -/
lemma closure_def (G : ∀ n : ℕ, Set ((Fin n → A) → A)) (n : ℕ) :
    (closure G).ops n = {f | CloneGen G f} := rfl

/-- Membership in `Clone.closure G` at arity `n` is characterized by `Clone.CloneGen G`. -/
@[simp, grind =]
lemma mem_closure_ops_iff {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (closure G).ops n ↔ CloneGen G f := Iff.rfl

/-- Every positive-arity generator in `G` belongs to `Clone.closure G`. -/
theorem subset_closure_ops (G : ∀ n : ℕ, Set ((Fin n → A) → A)) {n : ℕ} (hn : 0 < n) :
    G n ⊆ (closure G).ops n :=
  fun _ hf ↦ CloneGen.comp hn hf (fun i ↦ CloneGen.proj i)

/-- Universal property of `Clone.closure G`: it is the least clone containing all positive-arity
operations in `G`. -/
theorem closure_le_iff {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {C : Clone A} :
    closure G ≤ C ↔ ∀ n, 0 < n → G n ⊆ C.ops n := by
  refine ⟨fun h n hn _ hf ↦ h n (subset_closure_ops G hn hf), fun h _ _ hf ↦ ?_⟩
  induction hf with
  | proj i => exact C.proj_mem i
  | comp hm hf' _ ih => exact C.comp_mem (h _ hm hf') ih

/-- Monotonicity of `Clone.closure` with respect to pointwise inclusion on positive arities. -/
theorem closure_mono {G₁ G₂ : ∀ n : ℕ, Set ((Fin n → A) → A)}
    (h : ∀ n, 0 < n → G₁ n ⊆ G₂ n) : closure G₁ ≤ closure G₂ :=
  closure_le_iff.mpr fun n hn ↦ (h n hn).trans (subset_closure_ops G₂ hn)

/-- Every clone is equal to the closure of its own operation family. -/
@[simp]
theorem closure_ops_eq (C : Clone A) : closure C.ops = C :=
  le_antisymm
    (closure_le_iff.mpr fun _ _ ↦ Set.Subset.rfl)
    (fun _ _ hf ↦ subset_closure_ops C.ops (C.pos_of_mem hf) hf)

end Lattice

end Clone

section MinorsAndEssential

variable {A : Type u}

/-- The minor (variable identification / permutation / dummy-variable addition) of an operation
`f : (Fin k → A) → A` along an index map `σ : Fin k → Fin n`. -/
@[expose]
def minorOp {k n : ℕ} (f : (Fin k → A) → A) (σ : Fin k → Fin n) : (Fin n → A) → A :=
  fun x ↦ f (x ∘ σ)

/-- Definitional unfolding of `minorOp`. -/
lemma minorOp_def {k n : ℕ} (f : (Fin k → A) → A) (σ : Fin k → Fin n) :
    minorOp f σ = fun x ↦ f (x ∘ σ) := rfl

/-- Evaluation rule for `minorOp`. -/
@[simp, grind =]
lemma minorOp_apply {k n : ℕ} (f : (Fin k → A) → A) (σ : Fin k → Fin n) (x : Fin n → A) :
    minorOp f σ x = f (x ∘ σ) := rfl

/-- Taking the minor along `id` leaves an operation unchanged. -/
@[simp, grind =]
lemma minorOp_id {k : ℕ} (f : (Fin k → A) → A) : minorOp f id = f := rfl

/-- Composition law for minors: taking minors along `τ` then `σ` equals taking the minor along
`σ ∘ τ`. -/
@[simp, grind =]
lemma minorOp_comp {k l n : ℕ} (f : (Fin k → A) → A) (τ : Fin k → Fin l) (σ : Fin l → Fin n) :
    minorOp (minorOp f τ) σ = minorOp f (σ ∘ τ) := rfl

/-- Every clone is closed under taking arbitrary minors. -/
theorem Clone.minorOp_mem {C : Clone A} {k n : ℕ} {f : (Fin k → A) → A}
    (hf : f ∈ C.ops k) (σ : Fin k → Fin n) : minorOp f σ ∈ C.ops n :=
  C.comp_mem (n := k) (k := n) hf (fun i ↦ C.proj_mem (σ i))

/-- Coordinate `i : Fin n` is an essential (dependent) variable of `f : (Fin n → A) → A` if
changing the `i`-th input can change the output of `f`. -/
@[expose]
def OpDependsOn {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) : Prop :=
  ∃ (a : Fin n → A) (b : A), f a ≠ f (Function.update a i b)

/-- Definitional unfolding of `OpDependsOn`. -/
lemma opDependsOn_def {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) :
    OpDependsOn f i = ∃ (a : Fin n → A) (b : A), f a ≠ f (Function.update a i b) := rfl

/-- Characterization of `OpDependsOn f i`. -/
@[grind =]
lemma opDependsOn_iff {n : ℕ} {f : (Fin n → A) → A} {i : Fin n} :
    OpDependsOn f i ↔ ∃ (a : Fin n → A) (b : A), f a ≠ f (Function.update a i b) := Iff.rfl

/-- An operation does not depend on coordinate `i` iff updating coordinate `i` leaves its value
unchanged everywhere. -/
lemma not_opDependsOn_iff {n : ℕ} {f : (Fin n → A) → A} {i : Fin n} :
    ¬ OpDependsOn f i ↔ ∀ (a : Fin n → A) (b : A), f (Function.update a i b) = f a := by
  simp only [opDependsOn_iff, not_exists, Classical.not_not, eq_comm]

/-- If two input tuples agree on all essential coordinates of `f`, then `f` takes the same value on
both tuples. -/
theorem eq_of_forall_eq_of_opDependsOn {n : ℕ} {f : (Fin n → A) → A} {x y : Fin n → A}
    (h : ∀ i, OpDependsOn f i → x i = y i) : f x = f y := by
  classical
  let blend : ℕ → Fin n → A := fun m i ↦ if i.val < m then y i else x i
  have hstep : ∀ m : ℕ, f (blend m) = f x := by
    intro m
    induction m with
    | zero => exact congrArg f (funext fun i ↦ by simp [blend])
    | succ m ih =>
      by_cases hm : m < n
      · let j : Fin n := ⟨m, hm⟩
        have hupd : blend (m + 1) = Function.update (blend m) j (y j) := funext fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [blend, j]
          · have hne : i.val ≠ m := fun hval ↦ hij (Fin.ext hval)
            have hlt : (i.val < m + 1) ↔ (i.val < m) := by omega
            simp [blend, hij, hlt]
        rw [hupd]
        by_cases hdep : OpDependsOn f j
        · have heq : y j = blend m j := by simp [blend, j, h j hdep]
          rw [heq, Function.update_eq_self, ih]
        · rw [(not_opDependsOn_iff.mp hdep) (blend m) (y j), ih]
      · have hsame : blend (m + 1) = blend m := funext fun i ↦ by
          have hi : i.val < m := lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hm)
          simp [blend, hi, Nat.lt_succ_of_lt hi]
        rw [hsame, ih]
  have hn : blend n = y := funext fun i ↦ by simp [blend, i.isLt]
  rw [← hn]
  exact (hstep n).symm

/-- Along an injective index map `τ : Fin l → Fin n`, `minorOp f τ` depends on `j` iff `j = τ i`
for an essential coordinate `i` of `f`. -/
theorem opDependsOn_minorOp_of_injective {l n : ℕ} {f : (Fin l → A) → A} {τ : Fin l → Fin n}
    (hτ : Function.Injective τ) (j : Fin n) :
    OpDependsOn (minorOp f τ) j ↔ ∃ i, τ i = j ∧ OpDependsOn f i := by
  classical
  constructor
  · rintro ⟨a, b, hab⟩
    by_cases hj : ∃ i, τ i = j
    · rcases hj with ⟨i, rfl⟩
      have hcomp : Function.update a (τ i) b ∘ τ = Function.update (a ∘ τ) i b := funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.comp_apply, hki, show τ k ≠ τ i from fun h ↦ hki (hτ h)]
      exact ⟨i, rfl, a ∘ τ, b, by simpa [minorOp_apply, hcomp] using hab⟩
    · refine False.elim (hab ?_)
      have hcomp : Function.update a j b ∘ τ = a ∘ τ := funext fun k ↦ by
        simp [Function.comp_apply, show τ k ≠ j from fun h ↦ hj ⟨k, h⟩]
      simp [minorOp_apply, hcomp]
  · rintro ⟨i, rfl, a, b, hab⟩
    let a' : Fin n → A := fun k ↦ if hk : ∃ r, τ r = k then a (Classical.choose hk) else a i
    have ha' : a' ∘ τ = a := funext fun k ↦ by
      have hk : ∃ r, τ r = τ k := ⟨k, rfl⟩; simp [a', hk, hτ (Classical.choose_spec hk)]
    have hcomp : Function.update a' (τ i) b ∘ τ = Function.update a i b := funext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.comp_apply, hki, show τ k ≠ τ i from fun h ↦ hki (hτ h),
          show a' (τ k) = a k from congrFun ha' k]
    exact ⟨a', b, by simpa [minorOp_apply, ha', hcomp] using hab⟩

/-- The essential arity of an operation `f : (Fin n → A) → A`: the number of coordinates on which
`f` depends. -/
@[expose]
noncomputable def opEssentialArity {n : ℕ} (f : (Fin n → A) → A) : ℕ :=
  Nat.card {i : Fin n // OpDependsOn f i}

/-- Definitional unfolding of `opEssentialArity`. -/
lemma opEssentialArity_def {n : ℕ} (f : (Fin n → A) → A) :
    opEssentialArity f = Nat.card {i : Fin n // OpDependsOn f i} := rfl

/-- The essential arity of an `n`-ary operation is at most `n`. -/
theorem opEssentialArity_le {n : ℕ} (f : (Fin n → A) → A) : opEssentialArity f ≤ n :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (Nat.card_fin n)

/-- An operation has essential arity `0` iff it is constant. -/
theorem opEssentialArity_eq_zero_iff {n : ℕ} {f : (Fin n → A) → A} :
    opEssentialArity f = 0 ↔ ∀ x y : Fin n → A, f x = f y := by
  constructor
  · intro h x y
    have hempty : IsEmpty {i : Fin n // OpDependsOn f i} :=
      (Nat.card_eq_zero.mp h).resolve_right (not_infinite_iff_finite.mpr inferInstance)
    exact eq_of_forall_eq_of_opDependsOn fun i hi ↦ False.elim (hempty.false ⟨i, hi⟩)
  · intro h
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨i, a, b, hab⟩ ↦ hab (h a (Function.update a i b))⟩)

/-- Taking a minor along an injective index map preserves essential arity. -/
theorem opEssentialArity_minorOp_of_injective {l n : ℕ} {f : (Fin l → A) → A} {τ : Fin l → Fin n}
    (hτ : Function.Injective τ) : opEssentialArity (minorOp f τ) = opEssentialArity f := by
  classical
  let e : {i : Fin l // OpDependsOn f i} ≃ {j : Fin n // OpDependsOn (minorOp f τ) j} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨τ i, (opDependsOn_minorOp_of_injective hτ (τ i)).mpr ⟨i, rfl, hi⟩⟩
      invFun := fun ⟨j, hj⟩ ↦
        let h := (opDependsOn_minorOp_of_injective hτ j).mp hj
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| hτ (Classical.choose_spec
        ((opDependsOn_minorOp_of_injective hτ (τ i)).mp
          ((opDependsOn_minorOp_of_injective hτ (τ i)).mpr ⟨i, rfl, hi⟩))).1
      right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext <|
        (Classical.choose_spec ((opDependsOn_minorOp_of_injective hτ j).mp hj)).1 }
  exact (Nat.card_congr e).symm

/-- On a nontrivial carrier, the `i`-th projection depends precisely on coordinate `i`. -/
theorem opDependsOn_proj_iff [Nontrivial A] {n : ℕ} (i j : Fin n) :
    OpDependsOn (fun x : Fin n → A ↦ x i) j ↔ j = i := by
  constructor
  · rintro ⟨a, b, hab⟩
    by_contra hne; exact hab (by simp [Ne.symm hne])
  · rintro rfl
    rcases exists_pair_ne A with ⟨a, b, hab⟩
    exact ⟨fun _ ↦ a, b, by simpa using hab⟩

/-- On a nontrivial carrier, every coordinate projection has essential arity `1`. -/
theorem opEssentialArity_proj [Nontrivial A] {n : ℕ} (i : Fin n) :
    opEssentialArity (fun x : Fin n → A ↦ x i) = 1 := by
  let e : {j : Fin n // OpDependsOn (fun x : Fin n → A ↦ x i) j} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨i, (opDependsOn_proj_iff (A := A) i i).mpr rfl⟩
      left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext ((opDependsOn_proj_iff (A := A) i j).mp hj).symm
      right_inv := fun _ ↦ rfl }
  rw [opEssentialArity_def, Nat.card_congr e]
  exact Nat.card_unique

/-- An operation `f : (Fin n → A) → A` is essentially unary if its essential arity equals `1`. -/
@[expose]
def IsEssentiallyUnaryOp {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  opEssentialArity f = 1

/-- Definitional unfolding of `IsEssentiallyUnaryOp`. -/
lemma isEssentiallyUnaryOp_def {n : ℕ} (f : (Fin n → A) → A) :
    IsEssentiallyUnaryOp f = (opEssentialArity f = 1) := rfl

/-- Characterization of `IsEssentiallyUnaryOp f`. -/
@[simp, grind =]
lemma isEssentiallyUnaryOp_iff {n : ℕ} {f : (Fin n → A) → A} :
    IsEssentiallyUnaryOp f ↔ opEssentialArity f = 1 := Iff.rfl

end MinorsAndEssential

namespace Clone

section PropertiesAndMap

variable {A : Type u} {B : Type v} {C_t : Type w}

/-- A clone is constantive (contains all constant operations) if every unary constant operation
belongs to `C.ops 1`. -/
@[expose]
def IsConstantive (C : Clone A) : Prop :=
  ∀ a : A, (fun _ : Fin 1 → A ↦ a) ∈ C.ops 1

/-- Definitional unfolding of `Clone.IsConstantive`. -/
lemma isConstantive_def (C : Clone A) :
    C.IsConstantive = ∀ a : A, (fun _ : Fin 1 → A ↦ a) ∈ C.ops 1 := rfl

/-- Characterization of `Clone.IsConstantive`. -/
@[grind =]
lemma isConstantive_iff {C : Clone A} :
    C.IsConstantive ↔ ∀ a : A, (fun _ : Fin 1 → A ↦ a) ∈ C.ops 1 := Iff.rfl

/-- A constantive clone contains every positive-arity constant operation. -/
theorem IsConstantive.const_mem {C : Clone A} (hC : C.IsConstantive) {n : ℕ} (hn : 0 < n)
    (a : A) : (fun _ : Fin n → A ↦ a) ∈ C.ops n :=
  C.minorOp_mem (hC a) (fun _ : Fin 1 ↦ ⟨0, hn⟩)

/-- Being constantive is upward closed in the clone lattice. -/
theorem IsConstantive.mono {C₁ C₂ : Clone A} (hC₁ : C₁.IsConstantive) (hle : C₁ ≤ C₂) :
    C₂.IsConstantive :=
  fun a ↦ hle 1 (hC₁ a)

/-- A clone is a Mal'cev clone if it contains a ternary operation satisfying the Mal'cev
identities. -/
@[expose]
def IsMalcev (C : Clone A) : Prop :=
  ∃ d ∈ C.ops 3, IsMalcevOperation (fun a b c ↦ d ![a, b, c])

/-- Definitional unfolding of `Clone.IsMalcev`. -/
lemma isMalcev_def (C : Clone A) :
    C.IsMalcev = ∃ d ∈ C.ops 3, IsMalcevOperation (fun a b c ↦ d ![a, b, c]) := rfl

/-- Characterization of `Clone.IsMalcev`. -/
@[grind =]
lemma isMalcev_iff {C : Clone A} :
    C.IsMalcev ↔ ∃ d ∈ C.ops 3, IsMalcevOperation (fun a b c ↦ d ![a, b, c]) := Iff.rfl

/-- Being a Mal'cev clone is upward closed in the clone lattice. -/
theorem IsMalcev.mono {C₁ C₂ : Clone A} (hC₁ : C₁.IsMalcev) (hle : C₁ ≤ C₂) : C₂.IsMalcev := by
  rcases hC₁ with ⟨d, hd, hmal⟩; exact ⟨d, hle 3 hd, hmal⟩

private lemma conj_comp_cancel {X : Type*} {Y : Type*} (e : X ≃ Y) {n : ℕ}
    (f : (Fin n → X) → X) : (fun x : Fin n → X ↦ e.symm (e (f (e.symm ∘ e ∘ x)))) = f :=
  funext fun x ↦ by
    have hx : e.symm ∘ e ∘ x = x := funext fun i ↦ by simp
    simp [hx]

/-- Order isomorphism `Clone A ≃o Clone B` induced by a bijection `e : A ≃ B` of carriers. -/
@[expose]
def map (e : A ≃ B) : Clone A ≃o Clone B where
  toFun C :=
    { ops := fun n ↦ {f | (fun x ↦ e.symm (f (e ∘ x))) ∈ C.ops n}
      ops_zero := by ext f; simp [C.ops_zero]
      proj_mem := fun i ↦ by
        have h : (fun x : Fin _ → A ↦ e.symm ((e ∘ x) i)) = fun x ↦ x i := funext fun x ↦ by simp
        simpa [Set.mem_ofPred_eq, h] using C.proj_mem i
      comp_mem := fun {n k f g} hf hg ↦ by
        have heq :
            (fun x : Fin k → A ↦ e.symm (f (fun i ↦ g i (e ∘ x)))) =
              fun x ↦ e.symm (f (e ∘ fun i ↦ e.symm (g i (e ∘ x)))) :=
          funext fun x ↦ congrArg e.symm <| congrArg f <| funext fun i ↦ by simp
        simpa [Set.mem_ofPred_eq, heq] using C.comp_mem hf hg }
  invFun C :=
    { ops := fun n ↦ {f | (fun x ↦ e (f (e.symm ∘ x))) ∈ C.ops n}
      ops_zero := by ext f; simp [C.ops_zero]
      proj_mem := fun i ↦ by
        have h : (fun x : Fin _ → B ↦ e ((e.symm ∘ x) i)) = fun x ↦ x i := funext fun x ↦ by simp
        simpa [Set.mem_ofPred_eq, h] using C.proj_mem i
      comp_mem := fun {n k f g} hf hg ↦ by
        have heq :
            (fun x : Fin k → B ↦ e (f (fun i ↦ g i (e.symm ∘ x)))) =
              fun x ↦ e (f (e.symm ∘ fun i ↦ e (g i (e.symm ∘ x)))) :=
          funext fun x ↦ congrArg e <| congrArg f <| funext fun i ↦ by simp
        simpa [Set.mem_ofPred_eq, heq] using C.comp_mem hf hg }
  left_inv C := by
    ext n f
    change (fun x ↦ e.symm (e (f (e.symm ∘ e ∘ x)))) ∈ C.ops n ↔ f ∈ C.ops n
    rw [conj_comp_cancel e f]
  right_inv C := by
    ext n f
    change (fun x ↦ e (e.symm (f (e ∘ e.symm ∘ x)))) ∈ C.ops n ↔ f ∈ C.ops n
    rw [show (fun x ↦ e (e.symm (f (e ∘ e.symm ∘ x)))) = f from conj_comp_cancel e.symm f]
  map_rel_iff' {C₁ C₂} := by
    refine ⟨fun h n f hf ↦ ?_, fun h n _ hf ↦ h n hf⟩
    have hf' : (fun x ↦ e.symm (e (f (e.symm ∘ e ∘ x)))) ∈ C₁.ops n := by
      rwa [conj_comp_cancel e f]
    have h2 := h n (a := fun y : Fin n → B ↦ e (f (e.symm ∘ y))) hf'
    change (fun x ↦ e.symm (e (f (e.symm ∘ e ∘ x)))) ∈ C₂.ops n at h2
    rwa [conj_comp_cancel e f] at h2

/-- Membership characterization of transported clones `Clone.map e C`. -/
@[simp, grind =]
lemma mem_map_ops_iff (e : A ≃ B) (C : Clone A) {n : ℕ} {f : (Fin n → B) → B} :
    f ∈ (map e C).ops n ↔ (fun x ↦ e.symm (f (e ∘ x))) ∈ C.ops n := Iff.rfl

/-- Transport along the identity equivalence is the identity on `Clone A`. -/
@[simp]
theorem map_refl (C : Clone A) : map (Equiv.refl A) C = C := by ext n f; simp

/-- Transport along a composite equivalence equals the composition of transports. -/
@[simp]
theorem map_trans (e₁ : A ≃ B) (e₂ : B ≃ C_t) (C : Clone A) :
    map (e₁.trans e₂) C = map e₂ (map e₁ C) := by
  ext n f; simp [mem_map_ops_iff, Function.comp_assoc]

/-- The inverse of `Clone.map e` is `Clone.map e.symm`. -/
@[simp]
theorem map_symm (e : A ≃ B) : (map e).symm = map e.symm := by ext C n f; rfl

/-- Constantivity is invariant under carrier equivalence transport. -/
@[simp, grind =]
theorem isConstantive_map_iff (e : A ≃ B) (C : Clone A) :
    (map e C).IsConstantive ↔ C.IsConstantive :=
  ⟨fun h a ↦ by simpa [isConstantive_iff, mem_map_ops_iff] using h (e a),
    fun h b ↦ by simpa [isConstantive_iff, mem_map_ops_iff] using h (e.symm b)⟩

private lemma isMalcev_of_map_isMalcev {X : Type*} {Y : Type*} (e : X ≃ Y) {C : Clone X}
    (h : (map e C).IsMalcev) : C.IsMalcev := by
  rcases h with ⟨d, hd, hmal⟩
  refine ⟨fun x ↦ e.symm (d (e ∘ x)), (mem_map_ops_iff e C).mp hd, fun a b ↦ ?_⟩
  have h1 : e ∘ ![a, b, b] = ![e a, e b, e b] := funext fun i ↦ by fin_cases i <;> rfl
  have h2 : e ∘ ![a, a, b] = ![e a, e a, e b] := funext fun i ↦ by fin_cases i <;> rfl
  refine ⟨?_, ?_⟩ <;> dsimp only
  · rw [h1, show d ![e a, e b, e b] = e a from hmal.apply_self_right (e a) (e b),
      e.symm_apply_apply]
  · rw [h2, show d ![e a, e a, e b] = e b from hmal.apply_self_left (e a) (e b),
      e.symm_apply_apply]

/-- The Mal'cev property is invariant under carrier equivalence transport. -/
@[simp, grind =]
theorem isMalcev_map_iff (e : A ≃ B) (C : Clone A) :
    (map e C).IsMalcev ↔ C.IsMalcev :=
  ⟨isMalcev_of_map_isMalcev e, fun h ↦ by
    have h' : (map e.symm (map e C)).IsMalcev := by
      rwa [← map_trans, Equiv.self_trans_symm, map_refl]
    exact isMalcev_of_map_isMalcev e.symm h'⟩

/-- On a subsingleton carrier, there is a unique clone (equal to `⊤`). -/
instance instUniqueOfSubsingleton [Subsingleton A] : Unique (Clone A) where
  default := ⊤
  uniq C := by
    ext n f
    refine ⟨fun hf ↦ mem_top_ops_iff.mpr (C.pos_of_mem hf), fun hf ↦ ?_⟩
    have hn : 0 < n := mem_top_ops_iff.mp hf
    rw [show f = fun x : Fin n → A ↦ x ⟨0, hn⟩ from funext fun _ ↦ Subsingleton.elim _ _]
    exact C.proj_mem ⟨0, hn⟩

/-- On a finite carrier `A`, the cardinality of `Clone A` is at most the continuum `𝔠`. -/
theorem card_le_continuum (A : Type u) [Finite A] :
    Cardinal.mk (Clone A) ≤ Cardinal.continuum := by
  let emb : Clone A → Set (Σ n : ℕ, (Fin n → A) → A) := fun C ↦ {p | p.2 ∈ C.ops p.1}
  have hinj : Function.Injective emb := fun _ _ h ↦ by
    ext n f; simpa [emb] using Set.ext_iff.mp h ⟨n, f⟩
  calc
    Cardinal.mk (Clone A) ≤ Cardinal.mk (Set (Σ n : ℕ, (Fin n → A) → A)) :=
      Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk (Σ n : ℕ, (Fin n → A) → A) := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

end PropertiesAndMap

end Clone

namespace FirstOrder.Language

section TermAndPolyClone

open _root_.FirstOrder

variable (L : _root_.FirstOrder.Language.{v, w}) (A : Type u) [L.Structure A]

/-- The term clone of an `L`-structure `A`, consisting of all positive-arity operations realized by
`L`-terms in `Fin n` variables. -/
@[expose]
def termClone : Clone A where
  ops n := {f | 0 < n ∧ ∃ t : L.Term (Fin n), f = fun x ↦ t.realize x}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, _root_.FirstOrder.Language.Term.var i, rfl⟩
  comp_mem hf hg := by
    rcases hf with ⟨hn, tf, rfl⟩
    choose tg htg using fun i ↦ (hg i).2
    refine ⟨(hg ⟨0, hn⟩).1, tf.subst tg, funext fun x ↦ ?_⟩
    simp only [_root_.FirstOrder.Language.Term.realize_subst]
    exact congrArg (fun v ↦ tf.realize v) (funext fun i ↦ congrFun (htg i) x)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.termClone`. -/
lemma termClone_def (n : ℕ) :
    (termClone L A).ops n = {f | 0 < n ∧ ∃ t : L.Term (Fin n), f = fun x ↦ t.realize x} := rfl

variable {L A}

/-- Membership characterization for `PaperLib.FirstOrder.Language.termClone`. -/
@[grind =]
lemma mem_termClone_ops_iff {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (termClone L A).ops n ↔ 0 < n ∧ ∃ t : L.Term (Fin n), f = fun x ↦ t.realize x :=
  Iff.rfl

/-- Every positive-arity fundamental operation `Structure.funMap f` belongs to `termClone L A`. -/
theorem funMap_mem_termClone_ops {n : ℕ} (hn : 0 < n) (f : L.Functions n) :
    _root_.FirstOrder.Language.Structure.funMap f ∈ (termClone L A).ops n :=
  ⟨hn, f.term, rfl⟩

/-- Every constant symbol in `L` induces a constant operation at every positive arity in
`termClone L A`. -/
theorem constMap_mem_termClone_ops {n : ℕ} (hn : 0 < n) (c : L.Constants) :
    (fun _ : Fin n → A ↦ (c : A)) ∈ (termClone L A).ops n :=
  ⟨hn, c.term,
    funext fun x ↦ (_root_.FirstOrder.Language.Term.realize_constants (c := c) (v := x)).symm⟩

variable (L A)

/-- When `L` has no constant symbols, `termClone L A` is the clone generated by the positive-arity
fundamental operations of `A`. -/
theorem termClone_eq_closure [IsEmpty L.Constants] :
    termClone L A =
      Clone.closure fun n ↦
        if n = 0 then ∅
        else Set.range (_root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := n)) :=
  by
  apply le_antisymm
  · intro n f hf
    rcases mem_termClone_ops_iff.mp hf with ⟨_, t, rfl⟩; clear hf
    induction t with
    | var i => exact Clone.CloneGen.proj i
    | @func l g _ ih =>
      cases l with
      | zero => exact isEmptyElim g
      | succ m =>
        exact Clone.CloneGen.comp (Nat.succ_pos m) (by simp) ih
  · rw [Clone.closure_le_iff]
    intro n hn _ hf
    simp only [hn.ne', ↓reduceIte, Set.mem_range] at hf
    rcases hf with ⟨g, rfl⟩
    exact funMap_mem_termClone_ops hn g

/-- The polynomial clone of an `L`-structure `A`, defined as the term clone of the expansion of `A`
by constant symbols for all elements of `A`. -/
@[expose]
def polyClone : Clone A := termClone (L[[A]]) A

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.polyClone`. -/
lemma polyClone_def : polyClone L A = termClone (L[[A]]) A := rfl

/-- The term clone of `A` is contained in the polynomial clone of `A`. -/
theorem termClone_le_polyClone : termClone L A ≤ polyClone L A := by
  intro n f hf
  rcases mem_termClone_ops_iff.mp hf with ⟨hn, t, rfl⟩
  exact ⟨hn, (L.lhomWithConstants A).onTerm t,
    funext fun x ↦ (_root_.FirstOrder.Language.LHom.realize_onTerm
      (L.lhomWithConstants A) t x).symm⟩

/-- Every polynomial clone is constantive. -/
theorem isConstantive_polyClone : (polyClone L A).IsConstantive :=
  fun a ↦ constMap_mem_termClone_ops (L := L[[A]]) (A := A) Nat.one_pos (L.con a)

/-- The polynomial clone `polyClone L A` is generated by the unary constant operations together
with all positive-arity fundamental operations of `A`. -/
theorem polyClone_eq_closure :
    polyClone L A =
      Clone.closure fun n ↦ match n with
        | 0 => ∅
        | 1 => {f | ∃ a : A, f = fun _ ↦ a} ∪
            Set.range (_root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := 1))
        | k + 2 =>
            Set.range
              (_root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := k + 2)) :=
  by
  let G : ∀ n : ℕ, Set ((Fin n → A) → A) := fun n ↦ match n with
    | 0 => ∅
    | 1 => {f | ∃ a : A, f = fun _ ↦ a} ∪
        Set.range (_root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := 1))
    | k + 2 =>
        Set.range (_root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := k + 2))
  apply le_antisymm
  · intro n f hf
    rcases mem_termClone_ops_iff.mp hf with ⟨hn, t, rfl⟩; clear hf
    induction t with
    | var i => exact Clone.CloneGen.proj i
    | @func l g ts ih =>
      cases l with
      | zero =>
        let cA : A := _root_.FirstOrder.Language.Structure.funMap (L := L[[A]]) (M := A) g default
        have hconst : (fun _ : Fin 1 → A ↦ cA) ∈ G 1 := Or.inl ⟨cA, rfl⟩
        have hgen : Clone.CloneGen G
            (fun x : Fin n → A ↦ (fun _ : Fin 1 → A ↦ cA) (fun _ ↦ x ⟨0, hn⟩)) :=
          Clone.CloneGen.comp Nat.one_pos hconst (fun _ ↦ Clone.CloneGen.proj ⟨0, hn⟩)
        have heq :
            (fun x : Fin n → A ↦ (fun _ : Fin 1 → A ↦ cA) (fun _ ↦ x ⟨0, hn⟩)) =
              fun x ↦ _root_.FirstOrder.Language.Structure.funMap
                (L := L[[A]]) (M := A) g fun i ↦ (ts i).realize x :=
          funext fun _ ↦
            congrArg (_root_.FirstOrder.Language.Structure.funMap (L := L[[A]]) (M := A) g)
              (Subsingleton.elim _ _)
        rwa [heq] at hgen
      | succ m =>
        cases g with
        | inl gL =>
          have hmem :
              _root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) gL ∈ G (m + 1) := by
            cases m with | zero => exact Or.inr ⟨gL, rfl⟩ | succ _ => exact ⟨gL, rfl⟩
          have hgen := Clone.CloneGen.comp (Nat.succ_pos m) hmem ih
          have heq :
              (fun x : Fin n → A ↦
                _root_.FirstOrder.Language.Structure.funMap (L := L) (M := A) gL fun i ↦
                  (ts i).realize x) =
                fun x ↦
                  _root_.FirstOrder.Language.Structure.funMap
                    (L := L[[A]]) (M := A) (Sum.inl gL) fun i ↦
                    (ts i).realize x :=
            funext fun _ ↦
              (_root_.FirstOrder.Language.withConstants_funMap_sumInl
                (L := L) (α := A) (M := A)).symm
          rwa [heq] at hgen
        | inr gC => exact isEmptyElim gC
  · rw [Clone.closure_le_iff]
    intro n hn _ hf
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 hn)
    | succ m =>
      cases m with
      | zero =>
        rcases hf with ⟨a, rfl⟩ | ⟨g, rfl⟩
        · exact isConstantive_polyClone L A a
        · exact termClone_le_polyClone L A 1 (funMap_mem_termClone_ops Nat.one_pos g)
      | succ k =>
        rcases hf with ⟨g, rfl⟩
        exact termClone_le_polyClone L A (k + 2) (funMap_mem_termClone_ops (Nat.succ_pos _) g)

end TermAndPolyClone

section AddMagma

/-- The algebraic first-order language with a single binary function symbol. -/
@[expose]
def addMagmaLang : _root_.FirstOrder.Language.{0, 0} where
  Functions | 2 => Unit | _ => PEmpty
  Relations _ := PEmpty

/-- `addMagmaLang` is an algebraic language (it has no relation symbols). -/
instance isAlgebraic_addMagmaLang : addMagmaLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Any type with binary addition `(· + ·)` carries a canonical `addMagmaLang`-structure. -/
instance addMagmaStructure (A : Type u) [Add A] : addMagmaLang.Structure A where
  funMap {n} f x := match n, f with
    | 2, () => x 0 + x 1 | 0, f => PEmpty.elim f | 1, f => PEmpty.elim f | _ + 3, f => PEmpty.elim f
  RelMap {_} r _ := PEmpty.elim r

section FiniteAddGroup

variable {G : Type u} [AddGroup G]

/-- Binary addition belongs to the polynomial clone of `(G, +)`. -/
theorem add_mem_polyClone_addMagmaLang :
    (fun x : Fin 2 → G ↦ x 0 + x 1) ∈ (polyClone addMagmaLang G).ops 2 :=
  termClone_le_polyClone addMagmaLang G 2
    (funMap_mem_termClone_ops (L := addMagmaLang) (A := G) (n := 2) (by decide) ())

private lemma add_comp_mem_polyClone {k : ℕ} {g₁ g₂ : (Fin k → G) → G}
    (hg₁ : g₁ ∈ (polyClone addMagmaLang G).ops k)
    (hg₂ : g₂ ∈ (polyClone addMagmaLang G).ops k) :
    (fun x ↦ g₁ x + g₂ x) ∈ (polyClone addMagmaLang G).ops k := by
  have hcomp := (polyClone addMagmaLang G).comp_mem (add_mem_polyClone_addMagmaLang (G := G))
    (g := ![g₁, g₂]) (fun i ↦ by fin_cases i <;> assumption)
  have heq :
      (fun x : Fin k → G ↦
        (fun y : Fin 2 → G ↦ y 0 + y 1) (fun i ↦ (![g₁, g₂] : Fin 2 → (Fin k → G) → G) i x)) =
        fun x ↦ g₁ x + g₂ x := funext fun x ↦ by simp
  rwa [heq] at hcomp

private lemma nsmul_mem_polyClone_addMagmaLang [Finite G] :
    ∀ k : ℕ, 0 < k → (fun x : Fin 1 → G ↦ k • x 0) ∈ (polyClone addMagmaLang G).ops 1
  | 0, hk => False.elim (Nat.lt_irrefl 0 hk)
  | 1, _ => by
    have h : (fun x : Fin 1 → G ↦ (1 : ℕ) • x 0) = fun x ↦ x 0 := funext fun x ↦ by simp
    rw [h]
    exact (polyClone addMagmaLang G).proj_mem (0 : Fin 1)
  | k + 2, _ => by
    have h := add_comp_mem_polyClone (nsmul_mem_polyClone_addMagmaLang (k + 1) (Nat.succ_pos k))
      ((polyClone addMagmaLang G).proj_mem (0 : Fin 1))
    have heq : (fun x : Fin 1 → G ↦ (k + 1) • x 0 + x 0) = fun x ↦ (k + 2) • x 0 :=
      funext fun x ↦ (succ_nsmul (x 0) (k + 1)).symm
    rwa [heq] at h

/-- Unary negation belongs to the polynomial clone of any finite additive group `(G, +)`. -/
theorem neg_mem_polyClone_addMagmaLang [Finite G] :
    (fun x : Fin 1 → G ↦ -x 0) ∈ (polyClone addMagmaLang G).ops 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  by_cases h1 : Fintype.card G = 1
  · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    have heq : (fun x : Fin 1 → G ↦ -x 0) = fun x ↦ x 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [heq]
    exact (polyClone addMagmaLang G).proj_mem (0 : Fin 1)
  · have hnsmul := nsmul_mem_polyClone_addMagmaLang (G := G) (Fintype.card G - 1) (by omega)
    have heq : (fun x : Fin 1 → G ↦ (Fintype.card G - 1) • x 0) = fun x : Fin 1 → G ↦ -x 0 :=
      funext fun x ↦ eq_neg_of_add_eq_zero_left <| by
        rw [← succ_nsmul, Nat.sub_add_cancel hcard, card_nsmul_eq_zero]
    rwa [heq] at hnsmul

/-- Binary subtraction belongs to the polynomial clone of any finite additive group `(G, +)`. -/
theorem sub_mem_polyClone_addMagmaLang [Finite G] :
    (fun x : Fin 2 → G ↦ x 0 - x 1) ∈ (polyClone addMagmaLang G).ops 2 := by
  have h := add_comp_mem_polyClone ((polyClone addMagmaLang G).proj_mem (0 : Fin 2))
    ((polyClone addMagmaLang G).minorOp_mem
      (neg_mem_polyClone_addMagmaLang (G := G)) (fun _ ↦ (1 : Fin 2)))
  simpa [minorOp_apply, sub_eq_add_neg] using h

/-- The Mal'cev operation `(x₀, x₁, x₂) ↦ x₀ - x₁ + x₂` belongs to the polynomial clone of any
finite additive group `(G, +)`. -/
theorem malcev_mem_polyClone_addMagmaLang [Finite G] :
    (fun x : Fin 3 → G ↦ x 0 - x 1 + x 2) ∈ (polyClone addMagmaLang G).ops 3 := by
  have h := add_comp_mem_polyClone
    ((polyClone addMagmaLang G).minorOp_mem (sub_mem_polyClone_addMagmaLang (G := G)) ![0, 1])
    ((polyClone addMagmaLang G).proj_mem (2 : Fin 3))
  simpa [minorOp_apply] using h

/-- Every finite additive group `(G, +)` has a Mal'cev polynomial clone. -/
theorem isMalcev_polyClone_addMagmaLang [Finite G] :
    (polyClone addMagmaLang G).IsMalcev :=
  ⟨fun x : Fin 3 → G ↦ x 0 - x 1 + x 2, malcev_mem_polyClone_addMagmaLang,
    isMalcevOperation_addGroupMalcevOp⟩

end FiniteAddGroup

end AddMagma

end FirstOrder.Language

section Benchmarks

/-- On `Bool`, the projection clone `⊥` is strictly smaller than the full clone `⊤`. -/
theorem Clone.bot_lt_top_bool : (⊥ : Clone Bool) < (⊤ : Clone Bool) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (fun _ : Fin 1 → Bool ↦ true) ∈ (⊥ : Clone Bool).ops 1 := by
    rw [h]; exact Clone.mem_top_ops_iff.mpr Nat.one_pos
  rcases Clone.mem_bot_ops_iff.mp hmem with ⟨i, hi⟩
  simpa using congrFun hi (fun _ ↦ false)

/-- On `Bool`, the projection clone `⊥` is not constantive. -/
theorem Clone.not_isConstantive_bot_bool : ¬ (⊥ : Clone Bool).IsConstantive := fun h ↦ by
  rcases Clone.mem_bot_ops_iff.mp (h true) with ⟨i, hi⟩
  simpa using congrFun hi (fun _ ↦ false)

/-- On `Bool`, the projection clone `⊥` is not a Mal'cev clone. -/
theorem Clone.not_isMalcev_bot_bool : ¬ (⊥ : Clone Bool).IsMalcev := by
  rintro ⟨_, hd, hmal⟩
  rcases Clone.mem_bot_ops_iff.mp hd with ⟨i, rfl⟩
  fin_cases i
  · simpa using (hmal false true).2
  · simpa using (hmal false true).1
  · simpa using (hmal false true).1

/-- On the nontrivial finite additive group `ZMod 2`, the additive-magma polynomial clone is a
Mal'cev clone. -/
theorem FirstOrder.Language.isMalcev_polyClone_addMagmaLang_zmod_two :
    (FirstOrder.Language.polyClone FirstOrder.Language.addMagmaLang (ZMod 2)).IsMalcev :=
  FirstOrder.Language.isMalcev_polyClone_addMagmaLang

end Benchmarks

end PaperLib
