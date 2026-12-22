module

public import PaperLib.SetTheory.CumulativeHierarchy.TransitiveClosure
public import Mathlib.ModelTheory.Complexity

/-!
# Transitive Closures, Transitive Classes, and Lévy Bounded Absoluteness
Foundational set-theoretic syntax and bounded-quantifier absoluteness over `ZFSet.{u}` and
`ZFClass.{u}`:
1. **Transitive closures (`ZFSet.transitiveClosure`) and `ZFSet.omega`**: minimality, recursive
   unfolding, `ZFSet.Hereditarily`, and concrete transitivity witnesses, building on
   `PaperLib.SetTheory.CumulativeHierarchy.TransitiveClosure`.
2. **Transitive classes and end-extensions (`ZFClass.IsTransitiveClass`,
   `ZFClass.IsEndExtension`)**: downward `∈`-closure, transitive-closure criteria, lattice closures,
   and end-extensions.
3. **First-order language of set theory (`FirstOrder.Language.set`)**: $\mathcal{L}_{\in}$ of
   cardinality `1`, relational/set/class structures, `Term.bdMem`, `BoundedFormula.bdAll` / `bdEx`,
   and inclusion embeddings.
4. **Lévy $\Delta_0 / \Sigma_1 / \Pi_1$ hierarchy and absoluteness**: `IsDelta0`, `IsSigma1`,
   `IsPi1`, syntactic closures, end-extension and transitive-class absoluteness, and sharpness
   counterexamples.

## Main declarations
* `ZFSet.exists_nonempty_isTransitive`, `ZFSet.exists_nonempty_not_isTransitive`
  (`ZFSet.transitiveClosure` and its calculus, including `ZFSet.transitiveClosure_subset`, are
  re-exported from `PaperLib.SetTheory.CumulativeHierarchy.TransitiveClosure`).
* `ZFClass.IsTransitiveClass`, `ZFClass.isTransitiveClass_iff_forall_subset`,
  `ZFClass.isTransitiveClass_iff_forall_transitiveClosure_subset`, `ZFClass.IsEndExtension`,
  `ZFClass.IsTransitiveClass.isEndExtension`, `ZFClass.IsTransitiveClass.isEndExtension_univ`.
* `FirstOrder.Language.setRel`, `FirstOrder.Language.set`, `FirstOrder.Language.memSymb`,
  `FirstOrder.Language.set.card_eq_one`, `FirstOrder.Language.setStructureOfRel`,
  `FirstOrder.Language.Term.bdMem`, `FirstOrder.Language.Term.realize_liftAt_one_self`,
  `FirstOrder.Language.BoundedFormula.bdAll`, `FirstOrder.Language.BoundedFormula.bdEx`,
  `ZFClass.inclusionEmbedding`, `ZFClass.subtypeEmbedding`, `ZFClass.realize_term_inclusion`,
  `ZFClass.isUpairFormula`, `ZFClass.realize_isUpairFormula`.
* `FirstOrder.Language.BoundedFormula.IsDelta0`, `FirstOrder.Language.BoundedFormula.IsSigma1`,
  `FirstOrder.Language.BoundedFormula.IsPi1`, `ZFClass.IsUpwardAbsolute`,
  `ZFClass.IsDownwardAbsolute`, `ZFClass.IsAbsolute`,
  `FirstOrder.Language.BoundedFormula.IsQF.isDelta0`,
  `FirstOrder.Language.BoundedFormula.IsDelta0.isAbsolute_of_isEndExtension`,
  `FirstOrder.Language.BoundedFormula.IsDelta0.realize_subtype_iff`,
  `FirstOrder.Language.BoundedFormula.IsSigma1.isUpwardAbsolute_of_isEndExtension`,
  `FirstOrder.Language.BoundedFormula.IsPi1.isDownwardAbsolute_of_isEndExtension`,
  `ZFClass.exists_delta0_not_isAbsolute`,
  `ZFClass.exists_sigma1_not_isDownwardAbsolute_of_isTransitive`.
-/

@[expose] public section

universe u v w u' v'

/-! ### Transitive-closure consequences on `ZFSet` -/

namespace ZFSet

/-- Non-vacuity witness: there exists a nonempty transitive ZFC set. -/
theorem exists_nonempty_isTransitive : ∃ x : ZFSet.{u}, x.Nonempty ∧ x.IsTransitive :=
  ⟨{∅}, singleton_nonempty ∅, isTransitive_singleton_empty⟩

/-- Non-tautology witness: there exists a nonempty ZFC set that is not transitive. -/
theorem exists_nonempty_not_isTransitive : ∃ x : ZFSet.{u}, x.Nonempty ∧ ¬ x.IsTransitive :=
  ⟨{{∅}}, singleton_nonempty {∅}, not_isTransitive_singleton_singleton_empty⟩

end ZFSet

/-! ### Transitive classes and end-extensions -/

namespace ZFClass

/-- A class `M : ZFClass.{u}` is a *transitive class* if `x ∈ M` and `y ∈ x` imply `y ∈ M`. -/
def IsTransitiveClass (M : ZFClass.{u}) : Prop :=
  ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → y ∈ M

theorem isTransitiveClass_def (M : ZFClass.{u}) :
    IsTransitiveClass M = ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → y ∈ M := rfl

/-- Downward `∈`-closure projection of `ZFClass.IsTransitiveClass`: `x ∈ M` and `y ∈ x` imply
`y ∈ M`. -/
theorem IsTransitiveClass.mem_of_mem {M : ZFClass.{u}} (hM : IsTransitiveClass M)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hyx : y ∈ x) : y ∈ M := hM hx hyx

/-- Subset characterization of `ZFClass.IsTransitiveClass`. -/
theorem isTransitiveClass_iff_forall_subset {M : ZFClass.{u}} :
    IsTransitiveClass M ↔ ∀ x ∈ M, (x : ZFClass.{u}) ⊆ M :=
  ⟨fun hM _ hx _ hyx ↦ hM hx hyx, fun h _ hx _ hyx ↦ h _ hx hyx⟩

private lemma iterate_sUnion_subset_of_isTransitiveClass {M : ZFClass.{u}}
    (hM : IsTransitiveClass M) {x : ZFSet.{u}} (hx : x ∈ M) :
    ∀ n : ℕ, (ZFSet.sUnion^[n] x : ZFClass.{u}) ⊆ M
  | 0 => fun _ hz ↦ hM hx hz
  | n + 1 => fun _ hz ↦ by
      rw [Function.iterate_succ_apply'] at hz; obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.mp hz
      exact hM (iterate_sUnion_subset_of_isTransitiveClass hM hx n hw) hzw

/-- Transitive-closure characterization of `ZFClass.IsTransitiveClass`: `M` is transitive if and
only if `(x.transitiveClosure : ZFClass.{u}) ⊆ M` for every `x ∈ M`. -/
theorem isTransitiveClass_iff_forall_transitiveClosure_subset {M : ZFClass.{u}} :
    IsTransitiveClass M ↔ ∀ x ∈ M, (x.transitiveClosure : ZFClass.{u}) ⊆ M :=
  ⟨fun hM _ hx _ hz ↦
    let ⟨n, hn⟩ := ZFSet.mem_transitiveClosure_iff.mp hz
    iterate_sUnion_subset_of_isTransitiveClass hM hx n (ZFSet.iteratedSUnion_def n _ ▸ hn),
   fun h _ hx _ hyx ↦ h _ hx (ZFSet.subset_transitiveClosure _ hyx)⟩

@[simp] theorem isTransitiveClass_univ : IsTransitiveClass (Set.univ : ZFClass.{u}) :=
  fun _ _ _ _ ↦ trivial

@[simp] theorem isTransitiveClass_empty : IsTransitiveClass (∅ : ZFClass.{u}) :=
  fun _ hx ↦ False.elim hx

@[simp] theorem isTransitiveClass_coe_iff {x : ZFSet.{u}} :
    IsTransitiveClass (x : ZFClass.{u}) ↔ x.IsTransitive :=
  ⟨fun h _ hy _ hz ↦ h hy hz, fun h _ hy _ hz ↦ h.mem_trans hz hy⟩

/-- Binary intersections of transitive classes are transitive. -/
theorem IsTransitiveClass.inter {M N : ZFClass.{u}}
    (hM : IsTransitiveClass M) (hN : IsTransitiveClass N) : IsTransitiveClass (M ∩ N) :=
  fun _ hx _ hyx ↦ ⟨hM hx.1 hyx, hN hx.2 hyx⟩

/-- Binary unions of transitive classes are transitive. -/
theorem IsTransitiveClass.union {M N : ZFClass.{u}}
    (hM : IsTransitiveClass M) (hN : IsTransitiveClass N) : IsTransitiveClass (M ∪ N) :=
  fun _ hx _ hyx ↦ hx.elim (fun h ↦ Or.inl (hM h hyx)) (fun h ↦ Or.inr (hN h hyx))

/-- Arbitrary indexed unions of transitive classes are transitive. -/
theorem isTransitiveClass_iUnion {ι : Sort*} {F : ι → ZFClass.{u}}
    (hF : ∀ i, IsTransitiveClass (F i)) : IsTransitiveClass (⋃ i, F i) := fun _ hx _ hyx ↦
  let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨i, hF i hxi hyx⟩

/-- Arbitrary indexed intersections of transitive classes are transitive. -/
theorem isTransitiveClass_iInter {ι : Sort*} {F : ι → ZFClass.{u}}
    (hF : ∀ i, IsTransitiveClass (F i)) : IsTransitiveClass (⋂ i, F i) := fun _ hx _ hyx ↦
  Set.mem_iInter.mpr fun i ↦ hF i (Set.mem_iInter.mp hx i) hyx

/-- Non-vacuity witness: there exists a nonempty transitive class. -/
theorem exists_nonempty_isTransitiveClass :
    ∃ M : ZFClass.{u}, M.Nonempty ∧ IsTransitiveClass M :=
  ⟨Set.univ, ⟨∅, trivial⟩, isTransitiveClass_univ⟩

/-- Non-tautology witness: there exists a nonempty class that is not transitive. -/
theorem exists_nonempty_not_isTransitiveClass :
    ∃ M : ZFClass.{u}, M.Nonempty ∧ ¬ IsTransitiveClass M :=
  ⟨({({∅} : ZFSet.{u})} : Set ZFSet.{u}), ⟨{∅}, rfl⟩, fun h ↦
    ZFSet.not_nonempty_empty (Set.mem_singleton_iff.mp
      (h rfl (ZFSet.mem_singleton.mpr rfl)) ▸ ZFSet.singleton_nonempty ∅)⟩

/-- `IsEndExtension M N` means that `N` is an *end-extension* of `M`: `M ⊆ N`, and for all
`x ∈ M` and `y ∈ N`, `y ∈ x` implies `y ∈ M`. -/
def IsEndExtension (M N : ZFClass.{u}) : Prop :=
  M ⊆ N ∧ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ N → y ∈ x → y ∈ M

theorem isEndExtension_def (M N : ZFClass.{u}) :
    IsEndExtension M N =
      (M ⊆ N ∧ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ N → y ∈ x → y ∈ M) := rfl

@[grind =] theorem isEndExtension_iff {M N : ZFClass.{u}} :
    IsEndExtension M N ↔
      M ⊆ N ∧ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ N → y ∈ x → y ∈ M := Iff.rfl

/-- Subclass inclusion projection `M ⊆ N` of `ZFClass.IsEndExtension M N`. -/
theorem IsEndExtension.subset {M N : ZFClass.{u}} (h : IsEndExtension M N) : M ⊆ N := h.1

/-- End-extension closure projection: if `N` is an end-extension of `M`, then `x ∈ M`, `y ∈ N`,
and `y ∈ x` imply `y ∈ M`. -/
theorem IsEndExtension.mem_of_mem {M N : ZFClass.{u}} (h : IsEndExtension M N)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hyN : y ∈ N) (hyx : y ∈ x) : y ∈ M := h.2 hx hyN hyx

/-- Every transitive subclass `M ⊆ N` has `N` as an end-extension. -/
theorem IsTransitiveClass.isEndExtension {M N : ZFClass.{u}}
    (hM : IsTransitiveClass M) (hMN : M ⊆ N) : IsEndExtension M N :=
  ⟨hMN, fun _ hx _ _ hyx ↦ hM hx hyx⟩

/-- `Set.univ` is an end-extension of `M` if and only if `M` is a transitive class. -/
theorem isEndExtension_univ_iff {M : ZFClass.{u}} :
    IsEndExtension M Set.univ ↔ IsTransitiveClass M :=
  ⟨fun h _ hx _ hyx ↦ h.mem_of_mem hx trivial hyx,
    fun hM ↦ hM.isEndExtension (Set.subset_univ M)⟩

/-- For any transitive class `M`, `Set.univ` is an end-extension of `M`. -/
theorem IsTransitiveClass.isEndExtension_univ {M : ZFClass.{u}} (hM : IsTransitiveClass M) :
    IsEndExtension M Set.univ := isEndExtension_univ_iff.mpr hM

@[simp] theorem isEndExtension_refl (M : ZFClass.{u}) : IsEndExtension M M :=
  ⟨Set.Subset.rfl, fun _ _ _ hyM _ ↦ hyM⟩

/-- Transitivity of `ZFClass.IsEndExtension`. -/
theorem IsEndExtension.trans {M N P : ZFClass.{u}}
    (hMN : IsEndExtension M N) (hNP : IsEndExtension N P) : IsEndExtension M P :=
  ⟨hMN.subset.trans hNP.subset,
    fun _ hxM _ hyP hyx ↦ hMN.mem_of_mem hxM (hNP.mem_of_mem (hMN.subset hxM) hyP hyx) hyx⟩

end ZFClass

/-! ### The first-order language of set theory $\mathcal{L}_{\in}$ -/

namespace FirstOrder.Language

open FirstOrder Structure

/-- Relation symbols for the language of set theory, consisting of a single binary symbol `mem`. -/
inductive setRel : ℕ → Type
  | mem : setRel 2
  deriving DecidableEq

/-- The relational first-order language $\mathcal{L}_{\in}$ of set theory. -/
protected def set : Language.{0, 0} := ⟨fun _ ↦ Empty, setRel⟩ deriving IsRelational

/-- The binary membership relation symbol $\dot{\in}$ in `FirstOrder.Language.set`. -/
abbrev memSymb : Language.set.Relations 2 := .mem

namespace set

@[simp] theorem forall_relations {P : ∀ (n) (_ : Language.set.Relations n), Prop} :
    (∀ {n} (R), P n R) ↔ P 2 .mem :=
  ⟨fun h ↦ h _, fun h n R ↦ match n, R with | 2, .mem => h⟩

/-- Every arity in `Language.set` has at most one relation symbol. -/
instance instSubsingletonRelations (n : ℕ) : Subsingleton (Language.set.Relations n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

/-- `Language.set` has no nullary relation symbols. -/
instance instIsEmptyRelationsZero : IsEmpty (Language.set.Relations 0) := ⟨fun x ↦ by cases x⟩

/-- `Language.set` has no unary relation symbols. -/
instance instIsEmptyRelationsOne : IsEmpty (Language.set.Relations 1) := ⟨fun x ↦ by cases x⟩

/-- `memSymb` is the unique relation symbol of `Language.set` across all arities. -/
instance instUniqueSigmaRelations : Unique (Σ n, Language.set.Relations n) :=
  ⟨⟨⟨2, .mem⟩⟩, fun ⟨n, R⟩ ↦ match n, R with | 2, .mem => rfl⟩

/-- `Language.set` has a unique symbol. -/
instance instUniqueSymbols : Unique Language.set.Symbols :=
  ⟨⟨Sum.inr default⟩, by
    simp only [Symbols, Sum.forall, reduceCtorEq, Sum.inr.injEq, IsEmpty.forall_iff, true_and]
    exact Unique.eq_default⟩

/-- The cardinality of `FirstOrder.Language.set` is `1`. -/
@[simp] theorem card_eq_one : Language.set.card = 1 := by simp [card]

/-- Every binary relation symbol in `Language.set` equals `memSymb`. -/
theorem relation_eq_memSymb : (R : Language.set.Relations 2) → R = memSymb | .mem => rfl

end set

/-- Equips `α` with a `Language.set.Structure` interpreting `memSymb` as `r`. -/
@[instance_reducible]
def setStructureOfRel {α : Type w} (r : α → α → Prop) : Language.set.Structure α where
  RelMap | .mem => fun xs ↦ r (xs 0) (xs 1)

@[simp] theorem relMap_memSymb_setStructureOfRel {α : Type w} (r : α → α → Prop) (xs : Fin 2 → α) :
    @Structure.RelMap Language.set α (setStructureOfRel r) 2 memSymb xs ↔ r (xs 0) (xs 1) :=
  Iff.rfl

/-- Canonical $\mathcal{L}_{\in}$-structure on `ZFSet.{u}` via `(· ∈ ·)`. -/
instance _root_.ZFSet.instSetStructure : Language.set.Structure ZFSet.{u} :=
  setStructureOfRel (· ∈ ·)

/-- Canonical $\mathcal{L}_{\in}$-structure on `M : ZFClass.{u}` via `Subrel (· ∈ ·) (· ∈ M)`. -/
instance _root_.ZFClass.instSetStructure (M : ZFClass.{u}) : Language.set.Structure M :=
  setStructureOfRel (Subrel (· ∈ ·) (· ∈ M))

/-- Canonical $\mathcal{L}_{\in}$-structure on `↥x` for `x : ZFSet.{u}`, definitionally equal to
`ZFClass.instSetStructure (x : ZFClass.{u})`. -/
instance _root_.ZFSet.instSetStructureCoe (x : ZFSet.{u}) : Language.set.Structure x :=
  ZFClass.instSetStructure (x : ZFClass.{u})

/-- In `ZFSet.{u}`, `memSymb` evaluates to ambient set membership. -/
theorem _root_.ZFSet.relMap_memSymb (xs : Fin 2 → ZFSet.{u}) :
    RelMap (L := Language.set) memSymb xs ↔ xs 0 ∈ xs 1 := Iff.rfl

/-- In `(M, ∈)` for `M : ZFClass.{u}`, `memSymb` evaluates to ambient set membership. -/
theorem _root_.ZFClass.relMap_memSymb {M : ZFClass.{u}} (xs : Fin 2 → M) :
    RelMap (L := Language.set) memSymb xs ↔ (xs 0).val ∈ (xs 1).val := Iff.rfl

/-- In `(x, ∈)` for `x : ZFSet.{u}`, `memSymb` evaluates to ambient set membership. -/
theorem _root_.ZFSet.relMap_memSymb_coe {x : ZFSet.{u}} (xs : Fin 2 → x) :
    RelMap (L := Language.set) memSymb xs ↔ (xs 0).val ∈ (xs 1).val := Iff.rfl

/-- Atomic membership formula `t₁.bdMem t₂` ($t_1 \dot{\in} t_2$) in `Language.set`. -/
def Term.bdMem {α : Type u'} {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n := memSymb.boundedFormula₂ t₁ t₂

theorem Term.bdMem_def {α : Type u'} {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    t₁.bdMem t₂ = memSymb.boundedFormula₂ t₁ t₂ := rfl

@[simp] theorem Term.realize_bdMem {α : Type u'} {n : ℕ} {M : Type w} [Language.set.Structure M]
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t₁.bdMem t₂).Realize v xs ↔
      RelMap (L := Language.set) memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by simp [Term.bdMem]

/-- Realizing a term `t : L.Term (α ⊕ Fin n)` lifted by `1` at `n` under `Fin.snoc xs a` agrees
with realizing `t` under `xs`, for any first-order language `L` and `L`-structure `M`. -/
theorem Term.realize_liftAt_one_self {L : Language} {α : Type u'} {n : ℕ} {M : Type w}
    [L.Structure M] (t : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (a : M) :
    (t.liftAt 1 n).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt]; refine congrArg (fun f ↦ t.realize f) (funext fun x ↦ ?_)
  rcases x with _ | i
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, i.is_lt, ↓reduceIte]
    exact @Fin.snoc_castSucc n (fun _ ↦ M) a xs i

namespace BoundedFormula

/-- Bounded universal quantification `bdAll b ψ` ($\forall v_n \dot{\in} b,\, \psi$). -/
def bdAll {α : Type u'} {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  (((&(Fin.last n) : Language.set.Term (α ⊕ Fin (n + 1))).bdMem (b.liftAt 1 n)).imp ψ).all

theorem bdAll_def {α : Type u'} {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) :
    bdAll b ψ =
      (((&(Fin.last n) : Language.set.Term (α ⊕ Fin (n + 1))).bdMem (b.liftAt 1 n)).imp ψ).all :=
  rfl

/-- Bounded existential quantification `bdEx b ψ` ($\exists v_n \dot{\in} b,\, \psi$). -/
def bdEx {α : Type u'} {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  (((&(Fin.last n) : Language.set.Term (α ⊕ Fin (n + 1))).bdMem (b.liftAt 1 n)) ⊓ ψ).ex

theorem bdEx_def {α : Type u'} {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) :
    bdEx b ψ =
      (((&(Fin.last n) : Language.set.Term (α ⊕ Fin (n + 1))).bdMem (b.liftAt 1 n)) ⊓ ψ).ex :=
  rfl

@[simp] theorem realize_bdAll {α : Type u'} {n : ℕ} {M : Type w} [Language.set.Structure M]
    (b : Language.set.Term (α ⊕ Fin n)) (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (bdAll b ψ).Realize v xs ↔
      ∀ a : M, RelMap (L := Language.set) memSymb ![a, b.realize (Sum.elim v xs)] →
        ψ.Realize v (Fin.snoc xs a) := by simp [bdAll, Term.realize_liftAt_one_self]

@[simp] theorem realize_bdEx {α : Type u'} {n : ℕ} {M : Type w} [Language.set.Structure M]
    (b : Language.set.Term (α ⊕ Fin n)) (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (bdEx b ψ).Realize v xs ↔
      ∃ a : M, RelMap (L := Language.set) memSymb ![a, b.realize (Sum.elim v xs)] ∧
        ψ.Realize v (Fin.snoc xs a) := by simp [bdEx, Term.realize_liftAt_one_self]

/-! ### The Lévy $\Delta_0 / \Sigma_1 / \Pi_1$ syntactic hierarchy -/

/-- The class of *$\Delta_0$* (bounded-quantifier) formulas of `Language.set`. -/
inductive IsDelta0 {α : Type u'} : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop
  | falsum {n} : IsDelta0 (falsum : Language.set.BoundedFormula α n)
  | equal {n} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) : IsDelta0 (t₁.bdEqual t₂)
  | mem {n} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) : IsDelta0 (t₁.bdMem t₂)
  | imp {n} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsDelta0 φ₁ → IsDelta0 φ₂ → IsDelta0 (φ₁.imp φ₂)
  | bdAll {n} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsDelta0 ψ → IsDelta0 (bdAll b ψ)
  | bdEx {n} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsDelta0 ψ → IsDelta0 (bdEx b ψ)

/-- The class of *$\Sigma_1$* bounded formulas of `Language.set`. -/
inductive IsSigma1 {α : Type u'} : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop
  | of_isDelta0 {n} {φ : Language.set.BoundedFormula α n} : IsDelta0 φ → IsSigma1 φ
  | inf {n} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsSigma1 φ₁ → IsSigma1 φ₂ → IsSigma1 (φ₁ ⊓ φ₂)
  | sup {n} {φ₁ φ₂ : Language.set.BoundedFormula α n} :
      IsSigma1 φ₁ → IsSigma1 φ₂ → IsSigma1 (φ₁ ⊔ φ₂)
  | bdAll {n} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsSigma1 ψ → IsSigma1 (bdAll b ψ)
  | bdEx {n} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsSigma1 ψ → IsSigma1 (bdEx b ψ)
  | ex {n} {ψ : Language.set.BoundedFormula α (n + 1)} : IsSigma1 ψ → IsSigma1 ψ.ex

/-- The class of *$\Pi_1$* bounded formulas of `Language.set`. -/
inductive IsPi1 {α : Type u'} : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop
  | of_isDelta0 {n} {φ : Language.set.BoundedFormula α n} : IsDelta0 φ → IsPi1 φ
  | inf {n} {φ₁ φ₂ : Language.set.BoundedFormula α n} : IsPi1 φ₁ → IsPi1 φ₂ → IsPi1 (φ₁ ⊓ φ₂)
  | sup {n} {φ₁ φ₂ : Language.set.BoundedFormula α n} : IsPi1 φ₁ → IsPi1 φ₂ → IsPi1 (φ₁ ⊔ φ₂)
  | bdAll {n} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsPi1 ψ → IsPi1 (bdAll b ψ)
  | bdEx {n} (b : Language.set.Term (α ⊕ Fin n)) {ψ : Language.set.BoundedFormula α (n + 1)} :
      IsPi1 ψ → IsPi1 (bdEx b ψ)
  | all {n} {ψ : Language.set.BoundedFormula α (n + 1)} : IsPi1 ψ → IsPi1 ψ.all

section SyntacticClosure

variable {α : Type u'} {β : Type v'} {n m k : ℕ}

@[simp] theorem isDelta0_bot : (⊥ : Language.set.BoundedFormula α n).IsDelta0 := IsDelta0.falsum

/-- Every atomic $\mathcal{L}_{\in}$-formula is $\Delta_0$. -/
theorem IsAtomic.isDelta0 {φ : Language.set.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsDelta0 := by
  rcases h with ⟨t₁, t₂⟩ | ⟨R, ts⟩
  · exact IsDelta0.equal t₁ t₂
  · cases R; have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    change (Relations.boundedFormula memSymb ts).IsDelta0; exact hts ▸ IsDelta0.mem (ts 0) (ts 1)

/-- Every quantifier-free $\mathcal{L}_{\in}$-formula is $\Delta_0$. -/
theorem IsQF.isDelta0 {φ : Language.set.BoundedFormula α n} (h : φ.IsQF) : φ.IsDelta0 := by
  induction h with
  | falsum => exact IsDelta0.falsum
  | of_isAtomic ha => exact ha.isDelta0
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Every $\Delta_0$ formula is $\Sigma_1$. -/
theorem IsDelta0.isSigma1 {φ : Language.set.BoundedFormula α n} (h : φ.IsDelta0) : φ.IsSigma1 :=
  IsSigma1.of_isDelta0 h

/-- Every $\Delta_0$ formula is $\Pi_1$. -/
theorem IsDelta0.isPi1 {φ : Language.set.BoundedFormula α n} (h : φ.IsDelta0) : φ.IsPi1 :=
  IsPi1.of_isDelta0 h

/-- $\Delta_0$ formulas are closed under negation. -/
theorem IsDelta0.not {φ : Language.set.BoundedFormula α n} (h : φ.IsDelta0) : φ.not.IsDelta0 :=
  h.imp IsDelta0.falsum

@[simp] theorem isDelta0_top : (⊤ : Language.set.BoundedFormula α n).IsDelta0 := isDelta0_bot.not

/-- $\Delta_0$ formulas are closed under disjunction `⊔`. -/
theorem IsDelta0.sup {φ ψ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (hψ : ψ.IsDelta0) : (φ ⊔ ψ).IsDelta0 := hφ.not.imp hψ

/-- $\Delta_0$ formulas are closed under conjunction `⊓`. -/
theorem IsDelta0.inf {φ ψ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (hψ : ψ.IsDelta0) : (φ ⊓ ψ).IsDelta0 := (hφ.imp hψ.not).not

/-- $\Delta_0$ formulas are closed under bi-implication `BoundedFormula.iff`. -/
theorem IsDelta0.iff {φ ψ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (hψ : ψ.IsDelta0) : (φ.iff ψ).IsDelta0 := (hφ.imp hψ).inf (hψ.imp hφ)

@[simp] theorem isSigma1_bot : (⊥ : Language.set.BoundedFormula α n).IsSigma1 :=
  isDelta0_bot.isSigma1

@[simp] theorem isSigma1_top : (⊤ : Language.set.BoundedFormula α n).IsSigma1 :=
  isDelta0_top.isSigma1

@[simp] theorem isPi1_bot : (⊥ : Language.set.BoundedFormula α n).IsPi1 := isDelta0_bot.isPi1

@[simp] theorem isPi1_top : (⊤ : Language.set.BoundedFormula α n).IsPi1 := isDelta0_top.isPi1

private lemma mapTermRel_id_bdMem {g : ℕ → ℕ}
    (ft : ∀ n, Language.set.Term (α ⊕ Fin n) → Language.set.Term (β ⊕ Fin (g n)))
    (h : ∀ n, Language.set.BoundedFormula β (g (n + 1)) → Language.set.BoundedFormula β (g n + 1))
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    (t₁.bdMem t₂).mapTermRel ft (fun _ ↦ id) h = (ft n t₁).bdMem (ft n t₂) := by
  simp only [Term.bdMem, Relations.boundedFormula₂, Relations.boundedFormula, mapTermRel, id_eq]
  exact congrArg (BoundedFormula.rel memSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma castLE_bdMem (h : m ≤ n) (t₁ t₂ : Language.set.Term (α ⊕ Fin m)) :
    (t₁.bdMem t₂).castLE h = (t₁.relabel (Sum.map id (Fin.castLE h))).bdMem
      (t₂.relabel (Sum.map id (Fin.castLE h))) := by
  simp only [Term.bdMem, Relations.boundedFormula₂, Relations.boundedFormula, castLE]
  exact congrArg (BoundedFormula.rel memSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma relabel_bdMem (g : α → β ⊕ Fin m) (t₁ t₂ : Language.set.Term (α ⊕ Fin k)) :
    (t₁.bdMem t₂).relabel g =
      (t₁.relabel (relabelAux g k)).bdMem (t₂.relabel (relabelAux g k)) :=
  mapTermRel_id_bdMem _ _ t₁ t₂

private lemma relabel_liftAt_one_self (g : α → β ⊕ Fin m) (b : Language.set.Term (α ⊕ Fin k)) :
    (b.liftAt 1 k).relabel (relabelAux g (k + 1)) =
      (b.relabel (relabelAux g k)).liftAt 1 (m + k) := by
  simp only [Term.liftAt, Term.relabel_relabel]
  refine congrArg (fun f ↦ b.relabel f) (funext fun x ↦ ?_)
  rcases x with x | _
  · simp only [Function.comp_apply, Sum.map_inl, id_eq, relabelAux]
    cases g x <;> simp [Fin.ext_iff]
  · simp [relabelAux, Fin.ext_iff]

private lemma relabel_last_var (g : α → β ⊕ Fin m) :
    ((&(Fin.last k) : Language.set.Term (α ⊕ Fin (k + 1))).relabel (relabelAux g (k + 1))) =
      &(Fin.last (m + k)) := by simp [relabelAux, finSumFinEquiv]

private lemma relabel_bdAll (g : α → β ⊕ Fin m) (b : Language.set.Term (α ⊕ Fin k))
    (ψ : Language.set.BoundedFormula α (k + 1)) :
    (bdAll b ψ).relabel g = bdAll (b.relabel (relabelAux g k)) (ψ.relabel g) := by
  simp only [bdAll, relabel_all, relabel_imp, relabel_bdMem, relabel_liftAt_one_self,
    relabel_last_var]

private lemma relabel_bdEx (g : α → β ⊕ Fin m) (b : Language.set.Term (α ⊕ Fin k))
    (ψ : Language.set.BoundedFormula α (k + 1)) :
    (bdEx b ψ).relabel g = bdEx (b.relabel (relabelAux g k)) (ψ.relabel g) := by
  simp only [bdEx, relabel_ex, Min.min, relabel_not, relabel_imp, relabel_bdMem,
    relabel_liftAt_one_self, relabel_last_var]

/-- $\Delta_0$ formulas are closed under `BoundedFormula.relabel`. -/
theorem IsDelta0.relabel {φ : Language.set.BoundedFormula α k} (hφ : φ.IsDelta0)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsDelta0 := by
  induction hφ with
  | falsum => exact IsDelta0.falsum
  | equal t₁ t₂ => exact IsDelta0.equal _ _
  | mem t₁ t₂ => rw [relabel_bdMem]; exact IsDelta0.mem _ _
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | bdAll _ _ ih => rw [relabel_bdAll]; exact IsDelta0.bdAll _ ih
  | bdEx _ _ ih => rw [relabel_bdEx]; exact IsDelta0.bdEx _ ih

/-- $\Sigma_1$ formulas are closed under `BoundedFormula.relabel`. -/
theorem IsSigma1.relabel {φ : Language.set.BoundedFormula α k} (hφ : φ.IsSigma1)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsSigma1 := by
  induction hφ with
  | of_isDelta0 h => exact (h.relabel g).isSigma1
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | bdAll _ _ ih => rw [relabel_bdAll]; exact IsSigma1.bdAll _ ih
  | bdEx _ _ ih => rw [relabel_bdEx]; exact IsSigma1.bdEx _ ih
  | ex _ ih => rw [relabel_ex]; exact ih.ex

/-- $\Pi_1$ formulas are closed under `BoundedFormula.relabel`. -/
theorem IsPi1.relabel {φ : Language.set.BoundedFormula α k} (hφ : φ.IsPi1)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsPi1 := by
  induction hφ with
  | of_isDelta0 h => exact (h.relabel g).isPi1
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | bdAll _ _ ih => rw [relabel_bdAll]; exact IsPi1.bdAll _ ih
  | bdEx _ _ ih => rw [relabel_bdEx]; exact IsPi1.bdEx _ ih
  | all _ ih => rw [relabel_all]; exact ih.all

/-- $\Delta_0$ formulas are preserved under `BoundedFormula.castLE` along equal arities. -/
theorem IsDelta0.castLE_of_eq {φ : Language.set.BoundedFormula α m} (hφ : φ.IsDelta0)
    (h : m = n) (h' : m ≤ n) : (φ.castLE h').IsDelta0 := by
  subst h; simpa only [castLE_rfl] using hφ

/-- $\Sigma_1$ formulas are preserved under `BoundedFormula.castLE` along equal arities. -/
theorem IsSigma1.castLE_of_eq {φ : Language.set.BoundedFormula α m} (hφ : φ.IsSigma1)
    (h : m = n) (h' : m ≤ n) : (φ.castLE h').IsSigma1 := by
  subst h; simpa only [castLE_rfl] using hφ

/-- $\Pi_1$ formulas are preserved under `BoundedFormula.castLE` along equal arities. -/
theorem IsPi1.castLE_of_eq {φ : Language.set.BoundedFormula α m} (hφ : φ.IsPi1)
    (h : m = n) (h' : m ≤ n) : (φ.castLE h').IsPi1 := by
  subst h; simpa only [castLE_rfl] using hφ

private lemma liftAt_one_liftAt_of_le {n' : ℕ} (b : Language.set.Term (α ⊕ Fin n)) (m : ℕ)
    (heq : n + 1 + n' ≤ n + n' + 1) :
    (((b.liftAt 1 n).liftAt n' m).relabel (Sum.map id (Fin.castLE heq))) =
      (b.liftAt n' m).liftAt 1 (n + n') := by
  simp only [Term.liftAt, Term.relabel_relabel]
  refine congrArg (fun f ↦ b.relabel f) (funext fun x ↦ ?_)
  rcases x with _ | j
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, j.is_lt, ↓reduceIte, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_castLE, Fin.val_castAdd]
    by_cases hjm : (j : ℕ) < m <;> simp [hjm, j.is_lt.trans_le (Nat.le_add_right n n')]

private lemma liftAt_last_var {n' : ℕ} (hm : m ≤ n) (heq : n + 1 + n' ≤ n + n' + 1) :
    (((&(Fin.last n) : Language.set.Term (α ⊕ Fin (n + 1))).liftAt n' m).relabel
      (Sum.map id (Fin.castLE heq))) = &(Fin.last (n + n')) := by
  simp [Term.liftAt, Nat.not_lt.mpr hm, Fin.ext_iff]

private lemma liftAt_bdAll_of_le {n' : ℕ} (hm : m ≤ n) (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) :
    (bdAll b ψ).liftAt n' m =
      bdAll (b.liftAt n' m)
        ((ψ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])) := by
  have heq : n + 1 + n' ≤ n + n' + 1 := by omega
  simp only [bdAll, liftAt, mapTermRel, mapTermRel_id_bdMem, castLE, castLE_bdMem,
    liftAt_one_liftAt_of_le b m heq, liftAt_last_var hm heq]

private lemma liftAt_bdEx_of_le {n' : ℕ} (hm : m ≤ n) (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) :
    (bdEx b ψ).liftAt n' m =
      bdEx (b.liftAt n' m)
        ((ψ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])) := by
  have heq : n + 1 + n' ≤ n + n' + 1 := by omega
  simp only [bdEx, BoundedFormula.ex, BoundedFormula.not, Min.min, Bot.bot, liftAt, mapTermRel,
    mapTermRel_id_bdMem, castLE, castLE_bdMem, liftAt_one_liftAt_of_le b m heq,
    liftAt_last_var hm heq]

/-- $\Delta_0$ formulas are closed under variable weakening `liftAt n' m` whenever `m ≤ n`. -/
theorem IsDelta0.liftAt_of_le {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0) :
    ∀ {n' m : ℕ}, m ≤ n → (φ.liftAt n' m).IsDelta0 := by
  induction hφ with
  | falsum => intro _ _ _; exact IsDelta0.falsum
  | equal t₁ t₂ => intro _ _ _; exact IsDelta0.equal _ _
  | mem t₁ t₂ => intro _ _ _; simp only [liftAt, mapTermRel_id_bdMem]; exact IsDelta0.mem _ _
  | imp _ _ ih₁ ih₂ => intro _ _ hm; exact (ih₁ hm).imp (ih₂ hm)
  | @bdAll k _ _ _ ih =>
    intro _ _ hm; rw [liftAt_bdAll_of_le hm]
    exact IsDelta0.bdAll _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @bdEx k _ _ _ ih =>
    intro _ _ hm; rw [liftAt_bdEx_of_le hm]
    exact IsDelta0.bdEx _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)

/-- $\Sigma_1$ formulas are closed under variable weakening `liftAt n' m` whenever `m ≤ n`. -/
theorem IsSigma1.liftAt_of_le {φ : Language.set.BoundedFormula α n} (hφ : φ.IsSigma1) :
    ∀ {n' m : ℕ}, m ≤ n → (φ.liftAt n' m).IsSigma1 := by
  induction hφ with
  | of_isDelta0 h => intro _ _ hm; exact (h.liftAt_of_le hm).isSigma1
  | inf _ _ ih₁ ih₂ => intro _ _ hm; exact (ih₁ hm).inf (ih₂ hm)
  | sup _ _ ih₁ ih₂ => intro _ _ hm; exact (ih₁ hm).sup (ih₂ hm)
  | @bdAll k _ _ _ ih =>
    intro _ _ hm; rw [liftAt_bdAll_of_le hm]
    exact IsSigma1.bdAll _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @bdEx k _ _ _ ih =>
    intro _ _ hm; rw [liftAt_bdEx_of_le hm]
    exact IsSigma1.bdEx _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @ex k ψ _ ih =>
    intro n' m hm; have heq : k + 1 + n' = k + n' + 1 := by rw [add_assoc, add_comm 1, add_assoc]
    change ((ψ.liftAt n' m).castLE heq.le).ex.IsSigma1
    exact ((ih (hm.trans k.le_succ)).castLE_of_eq heq heq.le).ex

/-- $\Pi_1$ formulas are closed under variable weakening `liftAt n' m` whenever `m ≤ n`. -/
theorem IsPi1.liftAt_of_le {φ : Language.set.BoundedFormula α n} (hφ : φ.IsPi1) :
    ∀ {n' m : ℕ}, m ≤ n → (φ.liftAt n' m).IsPi1 := by
  induction hφ with
  | of_isDelta0 h => intro _ _ hm; exact (h.liftAt_of_le hm).isPi1
  | inf _ _ ih₁ ih₂ => intro _ _ hm; exact (ih₁ hm).inf (ih₂ hm)
  | sup _ _ ih₁ ih₂ => intro _ _ hm; exact (ih₁ hm).sup (ih₂ hm)
  | @bdAll k _ _ _ ih =>
    intro _ _ hm; rw [liftAt_bdAll_of_le hm]
    exact IsPi1.bdAll _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @bdEx k _ _ _ ih =>
    intro _ _ hm; rw [liftAt_bdEx_of_le hm]
    exact IsPi1.bdEx _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @all k ψ _ ih =>
    intro n' m hm; have heq : k + 1 + n' = k + n' + 1 := by rw [add_assoc, add_comm 1, add_assoc]
    change ((ψ.liftAt n' m).castLE heq.le).all.IsPi1
    exact ((ih (hm.trans k.le_succ)).castLE_of_eq heq heq.le).all

/-- `∀ v_n, ⊥` is $\Pi_1$ but not $\Delta_0$. -/
theorem not_isDelta0_all_bot : ¬ ((⊥ : Language.set.BoundedFormula α (n + 1)).all).IsDelta0 :=
  fun h ↦ by cases h

/-- `∀ v_n, ⊥` is $\Pi_1$ but not $\Sigma_1$. -/
theorem not_isSigma1_all_bot : ¬ ((⊥ : Language.set.BoundedFormula α (n + 1)).all).IsSigma1 := by
  rintro (h0 | _); exact not_isDelta0_all_bot h0

/-- `∃ v_n, ⊤` is $\Sigma_1$ but not $\Delta_0$. -/
theorem not_isDelta0_ex_top : ¬ ((⊤ : Language.set.BoundedFormula α (n + 1)).ex).IsDelta0 := by
  rintro (_ | _ | _ | ⟨h1, _⟩ | _); cases h1

/-- `∃ v_n, ⊤` is $\Sigma_1$ but not $\Pi_1$. -/
theorem not_isPi1_ex_top : ¬ ((⊤ : Language.set.BoundedFormula α (n + 1)).ex).IsPi1 := by
  rintro (h0 | _); exact not_isDelta0_ex_top h0

end SyntacticClosure
end BoundedFormula
end FirstOrder.Language

/-! ### First-order inclusion embeddings and Lévy absoluteness -/

namespace ZFClass

open FirstOrder FirstOrder.Language

/-- Canonical $\mathcal{L}_{\in}$-embedding of a subclass `M ⊆ N` into `N`. -/
def inclusionEmbedding {M N : ZFClass.{u}} (hMN : M ⊆ N) : M ↪[Language.set] N where
  toFun := Set.inclusion hMN
  inj' := Set.inclusion_injective hMN
  map_rel' := @fun _ R _ ↦ by cases R; rfl

@[simp] theorem inclusionEmbedding_apply {M N : ZFClass.{u}} (hMN : M ⊆ N) (x : M) :
    inclusionEmbedding hMN x = Set.inclusion hMN x := rfl

@[simp] theorem coe_inclusionEmbedding_apply {M N : ZFClass.{u}} (hMN : M ⊆ N) (x : M) :
    (inclusionEmbedding hMN x).val = x.val := rfl

/-- Canonical $\mathcal{L}_{\in}$-embedding of `M : ZFClass.{u}` into `ZFSet.{u}`. -/
def subtypeEmbedding (M : ZFClass.{u}) : M ↪[Language.set] ZFSet.{u} where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel' := @fun _ R _ ↦ by cases R; rfl

@[simp] theorem subtypeEmbedding_apply (M : ZFClass.{u}) (x : M) : subtypeEmbedding M x =
    x.val := rfl

/-- A bounded $\mathcal{L}_{\in}$-formula `φ` is *upward absolute* along `hMN : M ⊆ N`. -/
def IsUpwardAbsolute {α : Type v} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {M N : ZFClass.{u}} (hMN : M ⊆ N) : Prop :=
  ∀ (v : α → M) (xs : Fin n → M),
    φ.Realize v xs → φ.Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs)

theorem isUpwardAbsolute_def {α : Type v} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {M N : ZFClass.{u}} (hMN : M ⊆ N) :
    IsUpwardAbsolute φ hMN =
      ∀ (v : α → M) (xs : Fin n → M),
        φ.Realize v xs → φ.Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs) := rfl

/-- A bounded $\mathcal{L}_{\in}$-formula `φ` is *downward absolute* along `hMN : M ⊆ N`. -/
def IsDownwardAbsolute {α : Type v} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {M N : ZFClass.{u}} (hMN : M ⊆ N) : Prop :=
  ∀ (v : α → M) (xs : Fin n → M),
    φ.Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs) → φ.Realize v xs

theorem isDownwardAbsolute_def {α : Type v} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {M N : ZFClass.{u}} (hMN : M ⊆ N) :
    IsDownwardAbsolute φ hMN =
      ∀ (v : α → M) (xs : Fin n → M),
        φ.Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs) → φ.Realize v xs := rfl

/-- A bounded $\mathcal{L}_{\in}$-formula `φ` is *absolute* between `M` and `N` along `hMN`. -/
def IsAbsolute {α : Type v} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {M N : ZFClass.{u}} (hMN : M ⊆ N) : Prop :=
  ∀ (v : α → M) (xs : Fin n → M),
    φ.Realize v xs ↔ φ.Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs)

theorem isAbsolute_def {α : Type v} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {M N : ZFClass.{u}} (hMN : M ⊆ N) :
    IsAbsolute φ hMN =
      ∀ (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔ φ.Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs) := rfl

/-- `IsAbsolute` is the conjunction of `IsUpwardAbsolute` and `IsDownwardAbsolute`. -/
theorem isAbsolute_iff_isUpwardAbsolute_and_isDownwardAbsolute
    {α : Type v} {n : ℕ} {φ : Language.set.BoundedFormula α n}
    {M N : ZFClass.{u}} {hMN : M ⊆ N} :
    IsAbsolute φ hMN ↔ IsUpwardAbsolute φ hMN ∧ IsDownwardAbsolute φ hMN :=
  ⟨fun h ↦ ⟨fun v xs hv ↦ (h v xs).mp hv, fun v xs hv ↦ (h v xs).mpr hv⟩,
    fun ⟨hu, hd⟩ v xs ↦ ⟨hu v xs, hd v xs⟩⟩

/-- Canonical $\mathcal{L}_{\in}$-isomorphism between `(Set.univ : ZFClass.{u})` and `ZFSet.{u}`. -/
def univLanguageEquiv : (Set.univ : ZFClass.{u}) ≃[Language.set] ZFSet.{u} where
  toEquiv := Equiv.Set.univ ZFSet.{u}
  map_rel' := @fun _ R _ ↦ by cases R; rfl

@[simp] theorem univLanguageEquiv_apply (x : (Set.univ : ZFClass.{u})) :
    univLanguageEquiv x = x.val := rfl

@[simp] theorem univLanguageEquiv_symm_apply (x : ZFSet.{u}) :
    univLanguageEquiv.symm x = ⟨x, trivial⟩ := rfl

/-- Realization of bounded $\mathcal{L}_{\in}$-formulas in `Set.univ` agrees with `ZFSet.{u}`. -/
theorem realize_boundedFormula_univ_iff {α : Type v} {n : ℕ}
    (φ : Language.set.BoundedFormula α n)
    (v : α → (Set.univ : ZFClass.{u})) (xs : Fin n → (Set.univ : ZFClass.{u})) :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs :=
  StrongHomClass.realize_boundedFormula univLanguageEquiv φ

/-- Realizing a `Language.set` term commutes with subclass inclusion `Set.inclusion hMN`. -/
theorem realize_term_inclusion {α : Type v} {M N : ZFClass.{u}} (hMN : M ⊆ N)
    (t : Language.set.Term α) (v : α → M) :
    t.realize (Set.inclusion hMN ∘ v) = Set.inclusion hMN (t.realize v) := by
  cases t with
  | var _ => rfl
  | func f _ => exact isEmptyElim f

/-- First-order $\mathcal{L}_{\in}$-formula asserting that term `p` denotes the unordered pair
`{u, v}` in a transitive class. -/
def isUpairFormula {M : ZFClass.{u}} {n : ℕ} (u v p : Language.set.Term (M ⊕ Fin n)) :
    Language.set.BoundedFormula M n :=
  (((Term.var (Sum.inr (Fin.last n))).bdMem (p.liftAt 1 n)).iff
    (((Term.var (Sum.inr (Fin.last n))).bdEqual (u.liftAt 1 n)) ⊔
      ((Term.var (Sum.inr (Fin.last n))).bdEqual (v.liftAt 1 n)))).all

theorem isUpairFormula_def {M : ZFClass.{u}} {n : ℕ} (u v p : Language.set.Term (M ⊕ Fin n)) :
    isUpairFormula u v p =
      (((Term.var (Sum.inr (Fin.last n))).bdMem (p.liftAt 1 n)).iff
        (((Term.var (Sum.inr (Fin.last n))).bdEqual (u.liftAt 1 n)) ⊔
          ((Term.var (Sum.inr (Fin.last n))).bdEqual (v.liftAt 1 n)))).all := rfl

/-- Realization of `ZFClass.isUpairFormula` in a transitive class `M`: `isUpairFormula u v p`
holds iff `p` evaluates to `{u, v}`. -/
theorem realize_isUpairFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (u v p : Language.set.Term (M ⊕ Fin n)) (xs : Fin n → M) :
    (isUpairFormula u v p).Realize id xs ↔
      (p.realize (Sum.elim id xs)).val =
        ({(u.realize (Sum.elim id xs)).val, (v.realize (Sum.elim id xs)).val} : ZFSet.{u}) := by
  simp only [isUpairFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
    relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_liftAt_one_self,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Subtype.ext_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by simp [h]⟩
  ext z; simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  refine ⟨fun hzp ↦ (h ⟨z, hM.mem_of_mem (p.realize (Sum.elim id xs)).property hzp⟩).mp hzp, ?_⟩
  rintro (rfl | rfl)
  exacts [(h (u.realize (Sum.elim id xs))).mpr (Or.inl rfl),
    (h (v.realize (Sum.elim id xs))).mpr (Or.inr rfl)]

end ZFClass

namespace FirstOrder.Language.BoundedFormula

open FirstOrder Structure

section LevyAbsoluteness

variable {α : Type v} {n : ℕ} {M N : ZFClass.{u}}

private lemma realize_bdAll_inclusion_iff {b : Language.set.Term (α ⊕ Fin n)}
    {ψ : Language.set.BoundedFormula α (n + 1)} (hMN : M ⊆ N)
    (v : α → M) (xs : Fin n → M) :
    (bdAll b ψ).Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs) ↔
      ∀ d : N, d.val ∈ (b.realize (Sum.elim v xs)).val →
        ψ.Realize (Set.inclusion hMN ∘ v) (Fin.snoc (Set.inclusion hMN ∘ xs) d) := by
  simp only [realize_bdAll, ← Sum.comp_elim, ZFClass.realize_term_inclusion,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma realize_bdEx_inclusion_iff {b : Language.set.Term (α ⊕ Fin n)}
    {ψ : Language.set.BoundedFormula α (n + 1)} (hMN : M ⊆ N)
    (v : α → M) (xs : Fin n → M) :
    (bdEx b ψ).Realize (Set.inclusion hMN ∘ v) (Set.inclusion hMN ∘ xs) ↔
      ∃ d : N, d.val ∈ (b.realize (Sum.elim v xs)).val ∧
        ψ.Realize (Set.inclusion hMN ∘ v) (Fin.snoc (Set.inclusion hMN ∘ xs) d) := by
  simp only [realize_bdEx, ← Sum.comp_elim, ZFClass.realize_term_inclusion,
    ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Lévy $\Delta_0$ absoluteness**: every $\Delta_0$ bounded formula of `Language.set` is
absolute between `(M, ∈)` and `(N, ∈)` whenever `N` is an end-extension of `M`. -/
theorem IsDelta0.realize_inclusion_iff {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0)
    (hend : ZFClass.IsEndExtension M N) (v : α → M) (xs : Fin n → M) :
    φ.Realize (Set.inclusion hend.subset ∘ v) (Set.inclusion hend.subset ∘ xs) ↔
      φ.Realize v xs := by
  induction hφ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [realize_bdEqual, ← Sum.comp_elim, ZFClass.realize_term_inclusion,
      (Set.inclusion_injective hend.subset).eq_iff]
  | mem t₁ t₂ =>
    simp only [Term.realize_bdMem, ← Sum.comp_elim, ZFClass.realize_term_inclusion,
      ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
  | imp _ _ ih₁ ih₂ => simp only [realize_imp, ih₁, ih₂]
  | bdAll b _ ih =>
    rw [realize_bdAll_inclusion_iff hend.subset, realize_bdAll]
    simp only [ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun h a ha ↦ ?_, fun h d hd ↦ ?_⟩
    · have h' := h (Set.inclusion hend.subset a) ha; rwa [← Fin.comp_snoc, ih] at h'
    · let dM : M := ⟨d.val, hend.mem_of_mem (b.realize (Sum.elim v xs)).property d.property hd⟩
      rw [show d = Set.inclusion hend.subset dM from rfl, ← Fin.comp_snoc, ih]; exact h dM hd
  | bdEx b _ ih =>
    rw [realize_bdEx_inclusion_iff hend.subset, realize_bdEx]
    simp only [ZFClass.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, hd, hψ⟩
      let dM : M := ⟨d.val, hend.mem_of_mem (b.realize (Sum.elim v xs)).property d.property hd⟩
      rw [show d = Set.inclusion hend.subset dM from rfl, ← Fin.comp_snoc, ih] at hψ
      exact ⟨dM, hd, hψ⟩
    · rintro ⟨a, ha, hψ⟩; refine ⟨Set.inclusion hend.subset a, ha, ?_⟩; rwa [← Fin.comp_snoc, ih]

/-- Every $\Delta_0$ formula satisfies `ZFClass.IsAbsolute` along any end-extension `hend`. -/
theorem IsDelta0.isAbsolute_of_isEndExtension {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (hend : ZFClass.IsEndExtension M N) : ZFClass.IsAbsolute φ hend.subset :=
  fun v xs ↦ (hφ.realize_inclusion_iff hend v xs).symm

/-- Every $\Delta_0$ formula is absolute from any transitive subclass `M ⊆ N` to `N`. -/
theorem IsDelta0.isAbsolute_of_isTransitiveClass {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (hM : ZFClass.IsTransitiveClass M) (hMN : M ⊆ N) : ZFClass.IsAbsolute φ hMN :=
  hφ.isAbsolute_of_isEndExtension (hM.isEndExtension hMN)

/-- **Lévy $\Delta_0$ absoluteness relative to `ZFSet.{u}`**: for any transitive class `M`, a
$\Delta_0$ bounded formula holds in `ZFSet.{u}` if and only if it holds in `(M, ∈)`. -/
theorem IsDelta0.realize_subtype_iff {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0)
    (hM : ZFClass.IsTransitiveClass M) (v : α → M) (xs : Fin n → M) :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs :=
  (ZFClass.realize_boundedFormula_univ_iff φ (Set.inclusion hM.isEndExtension_univ.subset ∘ v)
    (Set.inclusion hM.isEndExtension_univ.subset ∘ xs)).trans
    (hφ.realize_inclusion_iff hM.isEndExtension_univ v xs)

/-- **Lévy $\Sigma_1$ upward absoluteness** along any end-extension `hend`. -/
theorem IsSigma1.isUpwardAbsolute_of_isEndExtension {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsSigma1) (hend : ZFClass.IsEndExtension M N) :
    ZFClass.IsUpwardAbsolute φ hend.subset := by
  induction hφ with
  | of_isDelta0 h => exact fun v xs hv ↦ (h.realize_inclusion_iff hend v xs).mpr hv
  | inf _ _ ih₁ ih₂ =>
    exact fun v xs h ↦ realize_inf.mpr ⟨ih₁ v xs (realize_inf.mp h).1,
      ih₂ v xs (realize_inf.mp h).2⟩
  | sup _ _ ih₁ ih₂ =>
    exact fun v xs h ↦ (realize_sup.mp h).elim
      (fun h₁ ↦ realize_sup.mpr (Or.inl (ih₁ v xs h₁)))
      (fun h₂ ↦ realize_sup.mpr (Or.inr (ih₂ v xs h₂)))
  | bdAll b _ ih =>
    intro v xs h
    rw [realize_bdAll] at h; rw [realize_bdAll_inclusion_iff hend.subset]
    intro d hd
    let dM : M := ⟨d.val, hend.mem_of_mem (b.realize (Sum.elim v xs)).property d.property hd⟩
    rw [show d = Set.inclusion hend.subset dM from rfl, ← Fin.comp_snoc]
    exact ih v (Fin.snoc xs dM) (h dM hd)
  | bdEx b _ ih =>
    intro v xs h; rw [realize_bdEx] at h; obtain ⟨a, ha, hψ⟩ := h
    refine (realize_bdEx_inclusion_iff hend.subset v xs).mpr ⟨Set.inclusion hend.subset a, ha, ?_⟩
    rw [← Fin.comp_snoc]; exact ih v (Fin.snoc xs a) hψ
  | ex _ ih =>
    intro v xs h; obtain ⟨a, hψ⟩ := realize_ex.mp h
    refine realize_ex.mpr ⟨Set.inclusion hend.subset a, ?_⟩
    rw [← Fin.comp_snoc]; exact ih v (Fin.snoc xs a) hψ

/-- Every $\Sigma_1$ bounded formula is upward absolute from any transitive subclass `M ⊆ N` to
`N`. -/
theorem IsSigma1.isUpwardAbsolute_of_isTransitiveClass {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsSigma1) (hM : ZFClass.IsTransitiveClass M) (hMN : M ⊆ N) :
    ZFClass.IsUpwardAbsolute φ hMN :=
  hφ.isUpwardAbsolute_of_isEndExtension (hM.isEndExtension hMN)

/-- $\Sigma_1$ upward absoluteness from a transitive class `M` into `ZFSet.{u}`. -/
theorem IsSigma1.realize_subtype_of_realize {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsSigma1) (hM : ZFClass.IsTransitiveClass M) {v : α → M} {xs : Fin n → M}
    (h : φ.Realize v xs) : φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) :=
  (ZFClass.realize_boundedFormula_univ_iff φ (Set.inclusion hM.isEndExtension_univ.subset ∘ v)
    (Set.inclusion hM.isEndExtension_univ.subset ∘ xs)).mpr
    (hφ.isUpwardAbsolute_of_isEndExtension hM.isEndExtension_univ v xs h)

/-- **Lévy $\Pi_1$ downward absoluteness** along any end-extension `hend`. -/
theorem IsPi1.isDownwardAbsolute_of_isEndExtension {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsPi1) (hend : ZFClass.IsEndExtension M N) :
    ZFClass.IsDownwardAbsolute φ hend.subset := by
  induction hφ with
  | of_isDelta0 h => exact fun v xs hv ↦ (h.realize_inclusion_iff hend v xs).mp hv
  | inf _ _ ih₁ ih₂ =>
    exact fun v xs h ↦ realize_inf.mpr ⟨ih₁ v xs (realize_inf.mp h).1,
      ih₂ v xs (realize_inf.mp h).2⟩
  | sup _ _ ih₁ ih₂ =>
    exact fun v xs h ↦ (realize_sup.mp h).elim
      (fun h₁ ↦ realize_sup.mpr (Or.inl (ih₁ v xs h₁)))
      (fun h₂ ↦ realize_sup.mpr (Or.inr (ih₂ v xs h₂)))
  | bdAll b _ ih =>
    intro v xs h; rw [realize_bdAll]; intro a ha
    have h' := (realize_bdAll_inclusion_iff hend.subset v xs).mp h (Set.inclusion hend.subset a) ha
    rw [← Fin.comp_snoc] at h'; exact ih v (Fin.snoc xs a) h'
  | bdEx b _ ih =>
    intro v xs h; obtain ⟨d, hd, hψ⟩ := (realize_bdEx_inclusion_iff hend.subset v xs).mp h
    let dM : M := ⟨d.val, hend.mem_of_mem (b.realize (Sum.elim v xs)).property d.property hd⟩
    rw [show d = Set.inclusion hend.subset dM from rfl, ← Fin.comp_snoc] at hψ
    rw [realize_bdEx]; exact ⟨dM, hd, ih v (Fin.snoc xs dM) hψ⟩
  | all _ ih =>
    intro v xs h a; have h' := h (Set.inclusion hend.subset a)
    rw [← Fin.comp_snoc] at h'; exact ih v (Fin.snoc xs a) h'

/-- Every $\Pi_1$ bounded formula is downward absolute from `N` to any transitive subclass `M ⊆ N`.
-/
theorem IsPi1.isDownwardAbsolute_of_isTransitiveClass {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsPi1) (hM : ZFClass.IsTransitiveClass M) (hMN : M ⊆ N) :
    ZFClass.IsDownwardAbsolute φ hMN :=
  hφ.isDownwardAbsolute_of_isEndExtension (hM.isEndExtension hMN)

/-- $\Pi_1$ downward absoluteness from `ZFSet.{u}` into any transitive class `M`. -/
theorem IsPi1.realize_of_realize_subtype {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsPi1) (hM : ZFClass.IsTransitiveClass M) {v : α → M} {xs : Fin n → M}
    (h : φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs)) : φ.Realize v xs :=
  hφ.isDownwardAbsolute_of_isEndExtension hM.isEndExtension_univ v xs
    ((ZFClass.realize_boundedFormula_univ_iff φ (Set.inclusion hM.isEndExtension_univ.subset ∘ v)
      (Set.inclusion hM.isEndExtension_univ.subset ∘ xs)).mp h)

end LevyAbsoluteness
end FirstOrder.Language.BoundedFormula

namespace ZFClass

open FirstOrder FirstOrder.Language

/-- **Sharpness of end-extension for $\Delta_0$ absoluteness**: for $M = \{\{\emptyset\}\} \subseteq
N = \{\emptyset, \{\emptyset\}\}$ and $a = \{\emptyset\} \in M$, the $\Delta_0$ formula
$\forall y \dot{\in} a,\, \bot$ holds in $(M, \in)$ and fails in $(N, \in)$. -/
theorem exists_delta0_not_isAbsolute :
    let M : ZFClass.{u} := ({({∅} : ZFSet.{u})} : Set ZFSet.{u})
    let N : ZFClass.{u} := ({∅, ({∅} : ZFSet.{u})} : Set ZFSet.{u})
    let φ : Language.set.Formula Unit := BoundedFormula.bdAll (Term.var (Sum.inl ())) ⊥
    ∃ (hMN : M ⊆ N) (a : M),
      ¬ IsEndExtension M N ∧ φ.IsDelta0 ∧
        Formula.Realize φ (fun _ ↦ a) ∧ ¬ Formula.Realize φ (fun _ ↦ Set.inclusion hMN a) ∧
        ¬ IsAbsolute φ hMN := by
  let hMN : ({({∅} : ZFSet.{u})} : ZFClass.{u}) ⊆ ({∅, ({∅} : ZFSet.{u})} : ZFClass.{u}) :=
    fun _ hz ↦ Set.mem_insert_of_mem _ hz
  let a : ({({∅} : ZFSet.{u})} : ZFClass.{u}) := ⟨{∅}, rfl⟩
  let φ : Language.set.Formula Unit := BoundedFormula.bdAll (Term.var (Sum.inl ())) ⊥
  have hM : Formula.Realize φ (fun _ ↦ a) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_bdAll, relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl,
      BoundedFormula.realize_bot, imp_false]
    rintro ⟨y, hy⟩ hy_mem; rw [Set.mem_singleton_iff] at hy
    subst hy; exact ZFSet.mem_irrefl _ hy_mem
  have hN : ¬ Formula.Realize φ (fun _ ↦ Set.inclusion hMN a) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_bdAll, relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl,
      BoundedFormula.realize_bot, imp_false, not_forall, Classical.not_not]
    exact ⟨⟨∅, Set.mem_insert ∅ _⟩, ZFSet.mem_singleton.mpr rfl⟩
  refine ⟨hMN, a, fun hend ↦ ZFSet.not_nonempty_empty (Set.mem_singleton_iff.mp
    (hend.mem_of_mem rfl (Set.mem_insert ∅ _) (ZFSet.mem_singleton.mpr rfl)) ▸
    ZFSet.singleton_nonempty ∅), BoundedFormula.IsDelta0.bdAll _ BoundedFormula.IsDelta0.falsum,
    hM, hN, fun habs ↦ hN ?_⟩
  rw [← Formula.boundedFormula_realize_eq_realize φ (fun _ ↦ Set.inclusion hMN a)
    (Set.inclusion hMN ∘ default)]
  exact (habs (fun _ ↦ a) default).mp hM

/-- **Failure of $\Sigma_1$ downward absoluteness between transitive sets**: for the transitive sets
$M' = \{\emptyset\} \subseteq N' = \{\emptyset, \{\emptyset\}\}$ and $a = \emptyset \in M'$, the
$\Sigma_1$ formula $\exists y,\, a \dot{\in} y$ holds in $(N', \in)$ and fails in $(M', \in)$. -/
theorem exists_sigma1_not_isDownwardAbsolute_of_isTransitive :
    let M' : ZFSet.{u} := {∅}
    let N' : ZFSet.{u} := {∅, {∅}}
    let ψ : Language.set.Formula Unit := ((Term.var (Sum.inl ())).bdMem (&0)).ex
    ∃ (hMN : (M' : ZFClass.{u}) ⊆ N') (a : (M' : ZFClass.{u})),
      M'.IsTransitive ∧ N'.IsTransitive ∧ ψ.IsSigma1 ∧
        Formula.Realize ψ (fun _ ↦ Set.inclusion hMN a) ∧ ¬ Formula.Realize ψ (fun _ ↦ a) ∧
        ¬ IsDownwardAbsolute ψ hMN := by
  let M' : ZFSet.{u} := {∅}
  let N' : ZFSet.{u} := {∅, {∅}}
  let ψ : Language.set.Formula Unit := ((Term.var (Sum.inl ())).bdMem (&0)).ex
  have hMN : (M' : ZFClass.{u}) ⊆ N' := fun z hz ↦ by
    simp only [M', N', SetLike.mem_coe, ZFSet.mem_singleton, ZFSet.mem_insert_iff] at hz ⊢
    exact Or.inl hz
  let a : (M' : ZFClass.{u}) := ⟨∅, ZFSet.mem_singleton.mpr rfl⟩
  have hNtrans : N'.IsTransitive := by
    change ({∅, {∅}} : ZFSet.{u}).IsTransitive
    rw [← ZFSet.transitiveClosure_singleton_singleton_empty]
    exact ZFSet.isTransitive_transitiveClosure _
  have hψN : Formula.Realize ψ (fun _ ↦ Set.inclusion hMN a) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_ex, Term.realize_bdMem, relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl]
    exact ⟨⟨{∅}, ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩,
      ZFSet.mem_singleton.mpr rfl⟩
  have hψM : ¬ Formula.Realize ψ (fun _ ↦ a) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_ex, Term.realize_bdMem, relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl, not_exists]
    rintro ⟨y, hy⟩ hy_mem
    have hy0 : y = ∅ := ZFSet.mem_singleton.mp hy; subst hy0; exact ZFSet.notMem_empty _ hy_mem
  refine ⟨hMN, a, ZFSet.isTransitive_singleton_empty, hNtrans,
    (BoundedFormula.IsDelta0.mem _ _).isSigma1.ex, hψN, hψM, fun hdown ↦ hψM ?_⟩
  refine hdown (fun _ ↦ a) default ?_; rwa [Formula.boundedFormula_realize_eq_realize]

end ZFClass
