module

public import Mathlib.ModelTheory.Syntax
public import TauCeti.ModelTheory.Term.Substitution

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Arity-Graded First-Order Terms, Structural Invariants, and Bounded Enumerations

This module develops arity-graded open and ground first-order terms directly on Mathlib's
canonical `FirstOrder.Language.Term`, unified structural depth, size, variable-support, subterm,
relabelling, and substitution invariants for arbitrary first-order languages, and bounded finite
ground-term enumerations with elementary cardinality bounds:

1. **Arity-graded signatures (`FirstOrder.Language.ofArity`) and canonical term carriers
   (`FirstOrderTerm`, `GroundTerm`)**:
   canonical induced algebraic signature `FirstOrder.Language.ofArity F ar`, open terms
   `FirstOrderTerm F ar V := (FirstOrder.Language.ofArity F ar).Term V`, and ground terms
   `GroundTerm F ar := (FirstOrder.Language.ofArity F ar).Term Empty`, with smart constructors
   `FirstOrder.Language.ofArityFunc`, `FirstOrderTerm.func`, and `GroundTerm.func`, inheriting
   Mathlib's `FirstOrder.Language.Term.instDecidableEq`, `Term.relabel`, `Term.subst`, and
   `Term.varFinset`.
2. **Polymorphic term invariants (`FirstOrder.Language.Term.depth`, `size`, `vars`, `IsSubterm`)**:
   unified structural depth, symbol-count size (`depth < size`), variable support bridged to
   Mathlib's `varFinset`, subterms, and relabelling/substitution invariants (`depth_subst_le`,
   `vars_eq_empty_iff_exists_relabel`).
3. **Bounded finite ground-term enumerations (`maxArity`, `groundTermsBoundedDepth`,
   `groundTermsBoundedSize`)**:
   recursive finite enumerations of bounded-depth and bounded-size ground terms over `[Fintype F]`,
   exact membership characterizations, and the elementary cardinality bound
   `|𝒯_{≤ d}(F)| ≤ (1 + |F|)^{(2 + A_max)^d}` (`card_groundTermsBoundedDepth_le`).

## Main declarations

- `FirstOrder.Language.ofArity`, `FirstOrder.Language.ofArityFunc`, `FirstOrderTerm`,
  `GroundTerm`, `FirstOrderTerm.func`, `GroundTerm.func`:
  canonical algebraic signature and open/ground first-order term carriers on Mathlib's
  `FirstOrder.Language.Term`.
- `FirstOrder.Language.Term.depth`, `FirstOrder.Language.Term.size`,
  `FirstOrder.Language.Term.vars`, `FirstOrder.Language.Term.mem_vars_iff_mem_varFinset`,
  `FirstOrder.Language.Term.IsSubterm`, `FirstOrder.Language.Term.depth_relabel`,
  `FirstOrder.Language.Term.size_relabel`, `FirstOrder.Language.Term.vars_relabel`,
  `FirstOrder.Language.Term.vars_eq_empty_iff_exists_relabel`,
  `FirstOrder.Language.Term.depth_subst_le`:
  polymorphic structural depth, size, variable support, subterms, relabelling, and substitution
  invariants for arbitrary `FirstOrder.Language.Term`.
- `maxArity`, `groundTermsBoundedDepth`, `mem_groundTermsBoundedDepth_iff`,
  `card_groundTermsBoundedDepth_le`, `groundTermsBoundedSize`, `mem_groundTermsBoundedSize_iff`:
  bounded-depth and bounded-size ground term enumerations and elementary cardinality bound.

## References

* Baader, F. & Nipkow, T. (1998), Term Rewriting and All That, Cambridge University Press —
  standard textbook treatment of ranked signatures, first-order terms, depth/size invariants,
  subterms, and substitution.
* Grätzer, G. (1968/2008), Universal Algebra, Springer — standard classical reference for
  arity-graded algebraic signatures and term algebras.
* Burris, S. & Sankappanavar, H. P. (1981), A Course in Universal Algebra, Springer — standard
  reference for terms over similarity types and structural induction.
* Manfred Droste, Zoltán Fülöp, *Free polynomial strong bimonoids*, arXiv:2511.00992 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

section LanguageOfArity

namespace FirstOrder.Language

/-- The canonical algebraic `FirstOrder.Language` induced by a function-symbol type `F` and arity
map `ar : F → ℕ`, whose `n`-ary function symbols are `{f : F // ar f = n}` and whose relation
signature is empty. -/
@[reducible]
def ofArity (F : Type*) (ar : F → ℕ) : FirstOrder.Language where
  Functions n := {f : F // ar f = n}
  Relations _ := Empty

/-- Definitional expansion of `FirstOrder.Language.ofArity`. -/
theorem ofArity_def (F : Type*) (ar : F → ℕ) :
    ofArity F ar =
      { Functions := fun n ↦ {f : F // ar f = n}, Relations := fun _ ↦ Empty } := rfl

/-- The `n`-ary function symbols of `FirstOrder.Language.ofArity F ar` are `{f : F // ar f = n}`. -/
@[simp]
theorem ofArity_functions (F : Type*) (ar : F → ℕ) (n : ℕ) :
    (ofArity F ar).Functions n = {f : F // ar f = n} := rfl

/-- The `n`-ary relation symbols of `FirstOrder.Language.ofArity F ar` are `Empty`. -/
@[simp]
theorem ofArity_relations (F : Type*) (ar : F → ℕ) (n : ℕ) :
    (ofArity F ar).Relations n = Empty := rfl

/-- `FirstOrder.Language.ofArity F ar` is an algebraic first-order language (it has no relation
symbols). -/
instance instIsAlgebraicOfArity (F : Type*) (ar : F → ℕ) :
    (ofArity F ar).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `(FirstOrder.Language.ofArity F ar).Functions (ar f)` function symbol associated to
`f : F`. -/
abbrev ofArityFunc {F : Type*} {ar : F → ℕ} (f : F) :
    (ofArity F ar).Functions (ar f) :=
  ⟨f, rfl⟩

end FirstOrder.Language

/-- Polymorphic open first-order terms over a function-symbol type `F` with arity map
`ar : F → ℕ` and a variable type `V`, realized directly on Mathlib's
`FirstOrder.Language.Term`. -/
abbrev FirstOrderTerm (F : Type*) (ar : F → ℕ) (V : Type*) :=
  (FirstOrder.Language.ofArity F ar).Term V

/-- Variable-free ground first-order terms over a function-symbol type `F` equipped with an arity
map `ar : F → ℕ`, realized directly on Mathlib's `FirstOrder.Language.Term`. -/
abbrev GroundTerm (F : Type*) (ar : F → ℕ) :=
  (FirstOrder.Language.ofArity F ar).Term Empty

/-- Smart constructor applying a function symbol `f : F` to an argument tuple of open terms
`a : Fin (ar f) → FirstOrderTerm F ar V`. -/
abbrev FirstOrderTerm.func {F : Type*} {ar : F → ℕ} {V : Type*} (f : F)
    (a : Fin (ar f) → FirstOrderTerm F ar V) : FirstOrderTerm F ar V :=
  FirstOrder.Language.Term.func ⟨f, rfl⟩ a

/-- Smart constructor applying a function symbol `f : F` to an argument tuple of ground terms
`a : Fin (ar f) → GroundTerm F ar`. -/
abbrev GroundTerm.func {F : Type*} {ar : F → ℕ} (f : F)
    (a : Fin (ar f) → GroundTerm F ar) : GroundTerm F ar :=
  FirstOrderTerm.func f a

end LanguageOfArity

namespace FirstOrder.Language.Term

variable {L : FirstOrder.Language} {V : Type*}

/-- Structural depth (height) of a first-order term: `0` on variables and constants, and
`sup_{i < n} (depth (ts i) + 1)` on `func f ts`. -/
def depth : L.Term V → ℕ
  | .var _ => 0
  | .func _ ts => (Finset.univ : Finset (Fin _)).sup fun i ↦ (ts i).depth + 1

/-- Definitional expansion of `FirstOrder.Language.Term.depth` by structural cases. -/
theorem depth_def (t : L.Term V) :
    t.depth = match t with
      | .var _ => 0
      | .func _ ts => Finset.univ.sup fun i ↦ (ts i).depth + 1 := by
  cases t <;> rfl

/-- Structural depth of a variable term is `0`. -/
@[simp, grind =]
theorem depth_var (x : V) : (var x : L.Term V).depth = 0 := rfl

/-- Structural depth of a function application `func f ts`. -/
@[simp, grind =]
theorem depth_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    (func f ts).depth = (Finset.univ : Finset (Fin n)).sup fun i ↦ (ts i).depth + 1 := rfl

/-- Structural symbol-count size of a first-order term: `1` on variables and
`1 + ∑ i : Fin n, size (ts i)` on `func f ts`. -/
def size : L.Term V → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, (ts i).size

/-- Definitional expansion of `FirstOrder.Language.Term.size` by structural cases. -/
theorem size_def (t : L.Term V) :
    t.size = match t with
      | .var _ => 1
      | .func _ ts => 1 + ∑ i, (ts i).size := by
  cases t <;> rfl

/-- Structural size of a variable term is `1`. -/
@[simp, grind =]
theorem size_var (x : V) : (var x : L.Term V).size = 1 := rfl

/-- Structural size of a function application `func f ts`. -/
@[simp, grind =]
theorem size_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    (func f ts).size = 1 + ∑ i : Fin n, (ts i).size := rfl

/-- Every first-order term has strictly positive size. -/
theorem size_pos : ∀ t : L.Term V, 0 < t.size
  | .var _ => Nat.zero_lt_one
  | .func _ _ => by simp only [size_func]; omega

/-- Each immediate argument of `func f ts` has strictly smaller depth than `func f ts`. -/
theorem depth_lt_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    (ts i).depth < (func f ts).depth := by
  simp only [depth_func]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun j : Fin n ↦ (ts j).depth + 1) (Finset.mem_univ i))

/-- Each immediate argument of `func f ts` has strictly smaller size than `func f ts`. -/
theorem size_lt_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    (ts i).size < (func f ts).size := by
  simp only [size_func]
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (ts j).size) (Finset.mem_univ i)
  omega

/-- Every first-order term `t` satisfies `t.depth < t.size`. -/
theorem depth_lt_size : ∀ t : L.Term V, t.depth < t.size
  | .var _ => Nat.zero_lt_one
  | .func _ ts => by
    have ih : ∀ i, (ts i).depth < (ts i).size := fun i ↦ depth_lt_size (ts i)
    have hsup : (Finset.univ.sup fun i ↦ (ts i).depth + 1) ≤ ∑ i, (ts i).size := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hi := ih i
      have hsum := Finset.add_sum_erase Finset.univ (fun j ↦ (ts j).size) (Finset.mem_univ i)
      omega
    simp only [depth_func, size_func]
    omega

/-- Every first-order term `t` satisfies `t.depth ≤ t.size`. -/
theorem depth_le_size (t : L.Term V) : t.depth ≤ t.size :=
  (depth_lt_size t).le

/-- Variable support `t.vars : Set V` of a first-order term `t`. -/
def vars : L.Term V → Set V
  | .var x => {x}
  | .func _ ts => ⋃ i, (ts i).vars

/-- Definitional expansion of `FirstOrder.Language.Term.vars` by structural cases. -/
theorem vars_def (t : L.Term V) :
    t.vars = match t with
      | .var x => {x}
      | .func _ ts => ⋃ i, (ts i).vars := by
  cases t <;> rfl

/-- Variable support of a variable term `var x` is `{x}`. -/
@[simp, grind =]
theorem vars_var (x : V) : (var x : L.Term V).vars = {x} := rfl

/-- Variable support of a function application `func f ts` is the indexed union over arguments. -/
@[simp, grind =]
theorem vars_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    (func f ts).vars = ⋃ i : Fin n, (ts i).vars := rfl

/-- When `V` has decidable equality, membership in the set-valued variable support `t.vars` agrees
with membership in Mathlib's finite variable support `t.varFinset`. -/
theorem mem_vars_iff_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V} :
    x ∈ t.vars ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp only [vars_var, varFinset, Set.mem_singleton_iff, Finset.mem_singleton]
  | func _ ts ih =>
    simp only [vars_func, varFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact exists_congr fun i ↦ ih i

/-- Reflexive-transitive subterm relation `IsSubterm s t` on first-order terms. -/
def IsSubterm : L.Term V → L.Term V → Prop
  | s, .var x => s = .var x
  | s, .func f ts => s = .func f ts ∨ ∃ i, IsSubterm s (ts i)

/-- Definitional expansion of `FirstOrder.Language.Term.IsSubterm` by structural cases. -/
theorem isSubterm_def (s t : L.Term V) :
    IsSubterm s t = match t with
      | .var x => s = .var x
      | .func f ts => s = .func f ts ∨ ∃ i, IsSubterm s (ts i) := by
  cases t <;> rfl

/-- The only subterm of a variable `var x` is `var x` itself. -/
@[simp, grind =]
theorem isSubterm_var_iff (s : L.Term V) (x : V) :
    IsSubterm s (var x) ↔ s = var x := by
  rw [IsSubterm]

/-- A term `s` is a subterm of `func f ts` iff `s = func f ts` or `s` is a subterm of some `ts i`.
-/
@[simp, grind =]
theorem isSubterm_func_iff {n : ℕ} (s : L.Term V) (f : L.Functions n) (ts : Fin n → L.Term V) :
    IsSubterm s (func f ts) ↔ s = func f ts ∨ ∃ i : Fin n, IsSubterm s (ts i) := by
  rw [IsSubterm]

/-- Every first-order term is a subterm of itself. -/
theorem isSubterm_refl (t : L.Term V) : IsSubterm t t := by
  cases t with
  | var _ => exact (isSubterm_var_iff _ _).mpr rfl
  | func _ _ => exact (isSubterm_func_iff _ _ _).mpr (Or.inl rfl)

/-- Subterms of a first-order term have depth at most the depth of the ambient term. -/
theorem depth_le_of_isSubterm {s t : L.Term V} (h : IsSubterm s t) :
    s.depth ≤ t.depth := by
  induction t with
  | var _ =>
    rw [isSubterm_var_iff] at h
    subst h
    exact le_rfl
  | func f ts ih =>
    rw [isSubterm_func_iff] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact le_rfl
    · exact (ih i hi).trans (depth_lt_func f ts i).le

/-- Variable relabelling preserves structural term depth. -/
@[simp, grind =]
theorem depth_relabel {W : Type*} (g : V → W) (t : L.Term V) :
    (t.relabel g).depth = t.depth := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [relabel, depth_func, ih]

/-- Variable relabelling preserves structural term size. -/
@[simp, grind =]
theorem size_relabel {W : Type*} (g : V → W) (t : L.Term V) :
    (t.relabel g).size = t.size := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [relabel, size_func, ih]

/-- Variable relabelling maps the variable support `t.vars` onto its image `g '' t.vars`. -/
@[simp, grind =]
theorem vars_relabel {W : Type*} (g : V → W) (t : L.Term V) :
    (t.relabel g).vars = g '' t.vars := by
  induction t with
  | var _ => simp only [relabel, vars_var, Set.image_singleton]
  | func _ _ ih => simp only [relabel, vars_func, ih, Set.image_iUnion]

/-- Relabelling a closed term `t : L.Term Empty` into any variable type `V` yields a term with
empty variable support. -/
theorem vars_relabel_empty (t : L.Term Empty) :
    (t.relabel Empty.elim : L.Term V).vars = ∅ := by
  rw [vars_relabel, Set.eq_empty_of_isEmpty t.vars, Set.image_empty]

/-- Relabelling closed terms `L.Term Empty` into `L.Term V` via `Empty.elim` is injective. -/
theorem relabel_empty_injective :
    Function.Injective (relabel (L := L) (Empty.elim : Empty → V)) :=
  relabel_injective (Function.injective_of_subsingleton Empty.elim)

/-- Substitution leaves any closed term `t.relabel Empty.elim` unchanged (up to relabelling into
the target variable type). -/
@[simp, grind =]
theorem subst_relabel_empty {W : Type*} (σ : V → L.Term W) (t : L.Term Empty) :
    (t.relabel Empty.elim).subst σ = t.relabel Empty.elim := by
  induction t with
  | var x => exact Empty.elim x
  | func _ _ ih => simp only [relabel, subst, ih]

/-- Substituting into a closed term `t.relabel Empty.elim` with a ground valuation
`σ : V → L.Term Empty` recovers `t`. -/
theorem subst_relabel_empty_ground (σ : V → L.Term Empty) (t : L.Term Empty) :
    (t.relabel Empty.elim).subst σ = t := by
  induction t with
  | var x => exact Empty.elim x
  | func _ _ ih => simp only [relabel, subst, ih]

/-- Exact characterization of closed terms: `t : L.Term V` has empty variable support `t.vars = ∅`
if and only if `t` lies in the image of `Term.relabel Empty.elim : L.Term Empty → L.Term V`. -/
theorem vars_eq_empty_iff_exists_relabel (t : L.Term V) :
    t.vars = ∅ ↔ ∃ g : L.Term Empty, g.relabel Empty.elim = t := by
  constructor
  · induction t with
    | var x =>
      intro h
      exact False.elim ((Set.singleton_nonempty x).ne_empty h)
    | func f ts ih =>
      intro h
      rw [vars_func, Set.iUnion_eq_empty] at h
      choose g hg using fun i ↦ ih i (h i)
      exact ⟨.func f g, by simp only [relabel, hg]⟩
  · rintro ⟨g, rfl⟩
    exact vars_relabel_empty g

/-- If `x ∈ t.vars`, then `σ x` occurs as a subterm of the substituted term `t.subst σ`. -/
theorem isSubterm_subst_of_mem_vars {W : Type*} {σ : V → L.Term W} {t : L.Term V} {x : V}
    (hx : x ∈ t.vars) : IsSubterm (σ x) (t.subst σ) := by
  induction t with
  | var _ =>
    simp only [vars_var, Set.mem_singleton_iff] at hx
    subst hx
    exact isSubterm_refl (σ x)
  | func _ _ ih =>
    simp only [vars_func, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    exact (isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, ih i hi⟩)

/-- If `x ∈ t.vars`, then `(σ x).depth ≤ (t.subst σ).depth`. -/
theorem depth_apply_le_depth_subst {W : Type*} {σ : V → L.Term W} {t : L.Term V} {x : V}
    (hx : x ∈ t.vars) : (σ x).depth ≤ (t.subst σ).depth :=
  depth_le_of_isSubterm (isSubterm_subst_of_mem_vars hx)

/-- Depth bound for simultaneous term substitution: if `(σ x).depth ≤ D` for every variable
`x ∈ t.vars`, then `(t.subst σ).depth ≤ D + t.depth`. -/
theorem depth_subst_le {W : Type*} {σ : V → L.Term W} {t : L.Term V} {D : ℕ}
    (hD : ∀ x ∈ t.vars, (σ x).depth ≤ D) :
    (t.subst σ).depth ≤ D + t.depth := by
  induction t with
  | var x =>
    simpa only [subst, depth_var, add_zero] using hD x (by simp only [vars_var]; rfl)
  | func f ts ih =>
    simp only [subst, depth_func]
    refine Finset.sup_le fun i _ ↦ ?_
    have hi : (ts i).vars ⊆ (func f ts).vars := fun x hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩
    have hsub := ih i fun x hx ↦ hD x (hi hx)
    have hle := Finset.le_sup (f := fun j ↦ (ts j).depth + 1) (Finset.mem_univ i)
    omega

end FirstOrder.Language.Term

section MaxArity

/-- Maximal arity `sup_{f ∈ F} ar f` of a finite function signature `F` (equal to `0` when `F` is
empty). -/
def maxArity (F : Type*) [Fintype F] (ar : F → ℕ) : ℕ :=
  (Finset.univ : Finset F).sup ar

variable {F : Type*} {ar : F → ℕ} [Fintype F]

/-- Definitional expansion of `maxArity`. -/
theorem maxArity_def : maxArity F ar = (Finset.univ : Finset F).sup ar := rfl

/-- Every symbol `f : F` in a finite signature has arity at most `maxArity F ar`. -/
theorem le_maxArity (f : F) : ar f ≤ maxArity F ar :=
  Finset.le_sup (f := ar) (Finset.mem_univ f)

end MaxArity

section FiniteEnumeration

variable {F : Type*} {ar : F → ℕ} [Fintype F] [DecidableEq F]

/-- Finite set of all ground terms over `(F, ar)` of structural depth at most `d`. -/
def groundTermsBoundedDepth : ℕ → Finset (GroundTerm F ar)
  | 0 => (Finset.univ : Finset F).biUnion fun f ↦
      if h : ar f = 0 then
        {GroundTerm.func f (fun i ↦ absurd i.isLt (by omega))}
      else ∅
  | d + 1 => (Finset.univ : Finset F).biUnion fun f ↦
      (Fintype.piFinset fun _ : Fin (ar f) ↦ groundTermsBoundedDepth d).image (GroundTerm.func f)

/-- Definitional expansion of `groundTermsBoundedDepth` by recursion on the depth bound. -/
theorem groundTermsBoundedDepth_def (d : ℕ) :
    groundTermsBoundedDepth (F := F) (ar := ar) d =
      match d with
      | 0 => (Finset.univ : Finset F).biUnion fun f ↦
          if h : ar f = 0 then
            {GroundTerm.func f (fun i ↦ absurd i.isLt (by omega))}
          else ∅
      | d' + 1 => (Finset.univ : Finset F).biUnion fun f ↦
          (Fintype.piFinset fun _ : Fin (ar f) ↦ groundTermsBoundedDepth d').image
            (GroundTerm.func f) := by
  cases d <;> rfl

/-- Depth-`0` ground terms are precisely nullary constant applications over `(F, ar)`. -/
@[simp, grind =]
theorem groundTermsBoundedDepth_zero :
    groundTermsBoundedDepth (F := F) (ar := ar) 0 =
      (Finset.univ : Finset F).biUnion fun f ↦
        if h : ar f = 0 then
          {GroundTerm.func f (fun i ↦ absurd i.isLt (by omega))}
        else ∅ := rfl

/-- Recursive step for `groundTermsBoundedDepth (d + 1)` via function applications to depth-`≤ d`
argument tuples. -/
@[simp, grind =]
theorem groundTermsBoundedDepth_succ (d : ℕ) :
    groundTermsBoundedDepth (F := F) (ar := ar) (d + 1) =
      (Finset.univ : Finset F).biUnion fun f ↦
        (Fintype.piFinset fun _ : Fin (ar f) ↦ groundTermsBoundedDepth d).image
          (GroundTerm.func f) := rfl

/-- Exact membership characterization of `groundTermsBoundedDepth`: a ground term belongs to
`groundTermsBoundedDepth d` if and only if its structural depth is at most `d`. -/
@[simp, grind =]
theorem mem_groundTermsBoundedDepth_iff {d : ℕ} {t : GroundTerm F ar} :
    t ∈ groundTermsBoundedDepth (F := F) (ar := ar) d ↔ t.depth ≤ d := by
  induction d generalizing t with
  | zero =>
    constructor
    · simp only [groundTermsBoundedDepth_zero, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rintro ⟨g, hg⟩
      split_ifs at hg with h0
      · simp only [Finset.mem_singleton] at hg
        subst hg
        simp only [FirstOrder.Language.Term.depth_func]
        exact Finset.sup_le fun i _ ↦ absurd i.isLt (by omega)
      · simp only [Finset.notMem_empty] at hg
    · cases t with
      | var x => exact Empty.elim x
      | func f a =>
        rcases f with ⟨f, rfl⟩
        simp only [groundTermsBoundedDepth_zero, Finset.mem_biUnion, Finset.mem_univ, true_and,
          FirstOrder.Language.Term.depth_func]
        intro hsup
        have har : ar f = 0 := by
          by_contra hne
          have h0 : 0 < ar f := Nat.pos_of_ne_zero hne
          have hle := Finset.le_sup (f := fun j : Fin (ar f) ↦ (a j).depth + 1)
            (Finset.mem_univ ⟨0, h0⟩)
          omega
        refine ⟨f, ?_⟩
        simp only [har, ↓reduceDIte, Finset.mem_singleton]
        exact congrArg (GroundTerm.func f) (funext fun i ↦ absurd i.isLt (by omega))
  | succ d ih =>
    constructor
    · simp only [groundTermsBoundedDepth_succ, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Fintype.mem_piFinset]
      rintro ⟨g, b, hb, rfl⟩
      simp only [FirstOrder.Language.Term.depth_func]
      refine Finset.sup_le fun i _ ↦ ?_
      have hi := (ih (t := b i)).mp (hb i)
      omega
    · cases t with
      | var x => exact Empty.elim x
      | func f a =>
        rcases f with ⟨f, rfl⟩
        simp only [groundTermsBoundedDepth_succ, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Fintype.mem_piFinset, FirstOrder.Language.Term.depth_func]
        intro hle
        refine ⟨f, a, fun i ↦ (ih (t := a i)).mpr ?_, rfl⟩
        have hi := Finset.le_sup (f := fun j : Fin (ar f) ↦ (a j).depth + 1) (Finset.mem_univ i)
        omega

/-- Monotonicity of `groundTermsBoundedDepth` with respect to the depth bound. -/
theorem groundTermsBoundedDepth_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    groundTermsBoundedDepth (F := F) (ar := ar) d₁ ⊆ groundTermsBoundedDepth d₂ := by
  intro t ht
  rw [mem_groundTermsBoundedDepth_iff] at ht ⊢
  exact ht.trans h

private def recDepthCardBound (c A : ℕ) : ℕ → ℕ
  | 0 => c
  | d + 1 => c * recDepthCardBound c A d ^ A

private lemma card_groundTermsBoundedDepth_le_rec (d : ℕ) :
    (groundTermsBoundedDepth (F := F) (ar := ar) d).card ≤
      recDepthCardBound (Fintype.card F) (maxArity F ar) d := by
  induction d with
  | zero =>
    rw [groundTermsBoundedDepth_zero, recDepthCardBound]
    calc
      ((Finset.univ : Finset F).biUnion _).card
        ≤ ∑ f : F, (if h : ar f = 0 then
            ({GroundTerm.func f (fun i ↦ absurd i.isLt (by omega))} : Finset (GroundTerm F ar))
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _f : F, 1 := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        split_ifs <;> simp
      _ = Fintype.card F := by simp
  | succ d ih =>
    rw [groundTermsBoundedDepth_succ, recDepthCardBound]
    calc
      ((Finset.univ : Finset F).biUnion _).card
        ≤ ∑ f : F, ((Fintype.piFinset fun _ : Fin (ar f) ↦
            groundTermsBoundedDepth (F := F) (ar := ar) d).image (GroundTerm.func f)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ f : F, (Fintype.piFinset fun _ : Fin (ar f) ↦
            groundTermsBoundedDepth (F := F) (ar := ar) d).card :=
        Finset.sum_le_sum fun f _ ↦ Finset.card_image_le
      _ = ∑ f : F, (groundTermsBoundedDepth (F := F) (ar := ar) d).card ^ ar f := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        exact Fintype.card_piFinset_const _ _
      _ ≤ ∑ f : F, recDepthCardBound (Fintype.card F) (maxArity F ar) d ^ ar f :=
        Finset.sum_le_sum fun f _ ↦ Nat.pow_le_pow_left ih (ar f)
      _ ≤ Fintype.card F *
          recDepthCardBound (Fintype.card F) (maxArity F ar) d ^ maxArity F ar := by
        by_cases hc : Fintype.card F = 0
        · have hempty : IsEmpty F := Fintype.card_eq_zero_iff.mp hc
          simp
        · have hBpos : 0 < recDepthCardBound (Fintype.card F) (maxArity F ar) d := by
            have hcpos : 0 < Fintype.card F := Nat.pos_of_ne_zero hc
            clear ih
            induction d with
            | zero => exact hcpos
            | succ d' ih' => exact Nat.mul_pos hcpos (Nat.pow_pos ih')
          calc
            ∑ f : F, recDepthCardBound (Fintype.card F) (maxArity F ar) d ^ ar f
              ≤ ∑ _f : F,
                  recDepthCardBound (Fintype.card F) (maxArity F ar) d ^ maxArity F ar :=
              Finset.sum_le_sum fun f _ ↦ Nat.pow_le_pow_right hBpos (le_maxArity f)
            _ = Fintype.card F *
                recDepthCardBound (Fintype.card F) (maxArity F ar) d ^ maxArity F ar := by
              simp

private lemma recDepthCardBound_le_tower (c A d : ℕ) :
    recDepthCardBound c A d ≤ (1 + c) ^ ((2 + A) ^ d) := by
  induction d with
  | zero =>
    simp only [recDepthCardBound, pow_zero, pow_one]
    omega
  | succ d ih =>
    rw [recDepthCardBound]
    have h1 : 1 ≤ 1 + c := by omega
    have h2 : 1 ≤ (2 + A) ^ d := Nat.one_le_pow d (2 + A) (by omega)
    have hexp : 1 + (2 + A) ^ d * A ≤ (2 + A) ^ (d + 1) := by
      rw [pow_succ]
      calc
        1 + (2 + A) ^ d * A
          ≤ (2 + A) ^ d * 2 + (2 + A) ^ d * A := by omega
        _ = (2 + A) ^ d * (2 + A) := by rw [← Nat.mul_add]
    calc
      c * recDepthCardBound c A d ^ A
        ≤ (1 + c) ^ 1 * ((1 + c) ^ ((2 + A) ^ d)) ^ A := by
        rw [pow_one]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ih A)
      _ = (1 + c) ^ (1 + (2 + A) ^ d * A) := by
        rw [← pow_mul, ← pow_add]
      _ ≤ (1 + c) ^ ((2 + A) ^ (d + 1)) := Nat.pow_le_pow_right h1 hexp

/-- Elementary closed-form cardinality upper bound on `groundTermsBoundedDepth`: there are at most
`(1 + Fintype.card F) ^ ((2 + maxArity F ar) ^ d)` ground terms of depth at most `d`. -/
theorem card_groundTermsBoundedDepth_le (d : ℕ) :
    (groundTermsBoundedDepth (F := F) (ar := ar) d).card ≤
      (1 + Fintype.card F) ^ ((2 + maxArity F ar) ^ d) :=
  (card_groundTermsBoundedDepth_le_rec d).trans
    (recDepthCardBound_le_tower (Fintype.card F) (maxArity F ar) d)

/-- Finite set of all ground terms over `(F, ar)` of structural size at most `n`. -/
def groundTermsBoundedSize (n : ℕ) : Finset (GroundTerm F ar) :=
  (groundTermsBoundedDepth (F := F) (ar := ar) n).filter fun t ↦ t.size ≤ n

/-- Definitional expansion of `groundTermsBoundedSize`. -/
theorem groundTermsBoundedSize_def (n : ℕ) :
    groundTermsBoundedSize (F := F) (ar := ar) n =
      (groundTermsBoundedDepth (F := F) (ar := ar) n).filter fun t ↦ t.size ≤ n := rfl

/-- Exact membership characterization of `groundTermsBoundedSize`: a ground term belongs to
`groundTermsBoundedSize n` if and only if its structural size is at most `n`. -/
@[simp, grind =]
theorem mem_groundTermsBoundedSize_iff {n : ℕ} {t : GroundTerm F ar} :
    t ∈ groundTermsBoundedSize (F := F) (ar := ar) n ↔ t.size ≤ n := by
  simp only [groundTermsBoundedSize, Finset.mem_filter, mem_groundTermsBoundedDepth_iff,
    and_iff_right_iff_imp]
  exact fun h ↦ t.depth_le_size.trans h

/-- Monotonicity of `groundTermsBoundedSize` with respect to the size bound. -/
theorem groundTermsBoundedSize_mono {m n : ℕ} (h : m ≤ n) :
    groundTermsBoundedSize (F := F) (ar := ar) m ⊆ groundTermsBoundedSize n := by
  intro t ht
  rw [mem_groundTermsBoundedSize_iff] at ht ⊢
  exact ht.trans h

end FiniteEnumeration

section NonVacuityWitnesses

private def boolAr : Bool → ℕ
  | false => 0
  | true => 1

private def boolConst : GroundTerm Bool boolAr :=
  GroundTerm.func false finZeroElim

private def boolSucc (t : GroundTerm Bool boolAr) : GroundTerm Bool boolAr :=
  GroundTerm.func true fun _ ↦ t

private lemma boolConst_ne_boolSucc (t : GroundTerm Bool boolAr) :
    boolConst ≠ boolSucc t := by
  intro h
  have hdepth : boolConst.depth = (boolSucc t).depth :=
    congrArg FirstOrder.Language.Term.depth h
  have h0 : boolConst.depth = 0 := rfl
  have h1 : t.depth < (boolSucc t).depth :=
    FirstOrder.Language.Term.depth_lt_func (L := FirstOrder.Language.ofArity Bool boolAr)
      ⟨true, rfl⟩ (fun _ ↦ t) ⟨0, Nat.zero_lt_one⟩
  omega

private instance instNontrivialGroundTermBoolAr : Nontrivial (GroundTerm Bool boolAr) :=
  ⟨⟨boolConst, boolSucc boolConst, boolConst_ne_boolSucc boolConst⟩⟩

/-- Positive non-vacuity witness on `[Nontrivial]` carriers: distinct ground terms related by
`FirstOrder.Language.Term.IsSubterm`. -/
theorem exists_nontrivial_isSubterm :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (s t : GroundTerm F ar), s ≠ t ∧ s.IsSubterm t :=
  ⟨Bool, inferInstance, boolAr, inferInstance, boolConst, boolSucc boolConst,
    boolConst_ne_boolSucc boolConst,
    (FirstOrder.Language.Term.isSubterm_func_iff _ _ _).mpr
      (Or.inr ⟨⟨0, Nat.zero_lt_one⟩, FirstOrder.Language.Term.isSubterm_refl _⟩)⟩

/-- Negative non-tautology witness on `[Nontrivial]` carriers: ground terms not related by
`FirstOrder.Language.Term.IsSubterm`. -/
theorem exists_not_isSubterm :
    ∃ (F : Type) (_ : Nontrivial F) (ar : F → ℕ) (_ : Nontrivial (GroundTerm F ar))
      (s t : GroundTerm F ar), ¬ s.IsSubterm t := by
  refine ⟨Bool, inferInstance, boolAr, inferInstance, boolSucc boolConst, boolConst, fun h ↦ ?_⟩
  rcases (FirstOrder.Language.Term.isSubterm_func_iff _ _ _).mp h with heq | ⟨i, _⟩
  · exact boolConst_ne_boolSucc boolConst heq.symm
  · exact Fin.elim0 i

end NonVacuityWitnesses

end
