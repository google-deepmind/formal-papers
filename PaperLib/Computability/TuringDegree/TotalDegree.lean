module

public import PaperLib.Computability.TuringDegree.PostHierarchy
public import PaperLib.Logic.ReverseMathematics.ArithmeticalComprehension
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Order.Ideal

/-!
# The Upper Semilattice of Total Turing Degrees, Jump Operators, and Turing Ideals

This module isolates the classical **total (or set) Turing degrees** as an autonomous first-class
carrier `TuringDegree.Total := {d : TuringDegree // d.IsTotal}`, develops its bounded-below upper
semilattice structure, global Turing jump operator, finite jump iterates, uniform countable joins,
and relative arithmetical degree ideal, and establishes the canonical order isomorphism between
order ideals `Order.Ideal TuringDegree.Total` and Turing-ideal $\omega$-models
`{M : Set (Set ℕ) // IsTuringIdeal M}` of second-order arithmetic:

- **Carrier, order embedding, and cardinality bounds**: `TuringDegree.Total`, the canonical order
  embedding `TuringDegree.Total.toTuringDegreeOrderEmbedding` into `TuringDegree` preserving `⊥`
  and `⊔`, `SemilatticeSup`, `OrderBot`, `Nontrivial`, `NoMaxOrder`, and `Uncountable` instances,
  and countability of lower cones `Set.Iic a` and `Set.Iio a`.
- **Set and total-function constructors**: surjective constructors `TuringDegree.Total.ofSet` and
  `TuringDegree.Total.ofFun`, elimination principle `TuringDegree.Total.ind`, paired-graph identity
  `ofSet (Set.funGraph g) = ofFun g`, Boolean and parity-join identities, and computability
  characterizations of `⊥`.
- **Global Turing jump, finite iterates, and the $\omega$-jump**: monotone, fixed-point-free jump
  endomorphism `TuringDegree.Total.jump` (`TuringDegree.Total.jumpOrderHom`), strict monotonicity
  and comparison characterizations of `jump^[n]`, uniform countable join bounds, and `omegaJumpZero`
  strictly bounding every finite iterate `jump^[n] ⊥`.
- **Arithmetical total degrees**: relative and unrelativized arithmetical degree predicates
  `TuringDegree.Total.IsArithmeticalIn` and `TuringDegree.Total.IsArithmetical`, characterization
  via `jump^[n] (ofSet Z)` and `jump^[n] ⊥`, downward, join, and jump closure packaged in
  `TuringDegree.Total.arithmeticalIdeal`, and non-arithmeticality of `ofSet Z.omegaJump` and
  `omegaJumpZero`.
- **Order isomorphism between degree ideals and Turing-ideal $\omega$-models**: mutually inverse
  maps `TuringDegree.Total.toOmegaModel` and `TuringDegree.Total.ofOmegaModel`, the order
  isomorphism
  `TuringDegree.Total.idealOrderIso : Order.Ideal TuringDegree.Total ≃o {M // IsTuringIdeal M}`,
  equivalence between ideal jump closure and $\omega$-model jump closure, and jump closure of
  `ofOmegaModel M hM.isTuringIdeal` for every $\mathsf{ACA}_0$ $\omega$-model `M`.

## Main declarations

- `TuringDegree.Total`, `TuringDegree.Total.toTuringDegree`, `TuringDegree.Total.ofIsTotal`,
  `TuringDegree.Total.toTuringDegreeOrderEmbedding`, `TuringDegree.Total.countable_Iic`,
  `TuringDegree.Total.countable_Iio`.
- `TuringDegree.Total.ofSet`, `TuringDegree.Total.ofFun`, `TuringDegree.Total.surjective_ofSet`,
  `TuringDegree.Total.ind`.
- `TuringDegree.Total.jump`, `TuringDegree.Total.jumpOrderHom`, `TuringDegree.Total.lt_jump`,
  `TuringDegree.Total.fixedPoints_jump_eq_empty`, `TuringDegree.Total.strictMono_iterate_jump`,
  `TuringDegree.Total.omegaJumpZero`, `TuringDegree.Total.iterate_jump_bot_lt_omegaJumpZero`.
- `TuringDegree.Total.IsArithmeticalIn`, `TuringDegree.Total.IsArithmetical`,
  `TuringDegree.Total.isArithmeticalIn_iff_exists_le_iterate_jump`,
  `TuringDegree.Total.isArithmetical_iff_exists_le_iterate_jump_bot`,
  `TuringDegree.Total.arithmeticalIdeal`, `TuringDegree.Total.not_isArithmetical_omegaJumpZero`.
- `TuringDegree.Total.toOmegaModel`, `TuringDegree.Total.ofOmegaModel`,
  `TuringDegree.Total.idealOrderIso`, `TuringDegree.Total.forall_jump_mem_iff_toOmegaModel`,
  `TuringDegree.Total.jump_mem_ofOmegaModel_of_isACA0Model`.
-/

@[expose] public section

open scoped Computability

namespace TuringDegree

/-- The poset of **total (or set) Turing degrees**: equivalence classes in `TuringDegree`
represented by characteristic oracles of subsets of `ℕ` (equivalently, by total functions
`ℕ → ℕ`). -/
def Total : Type := {d : TuringDegree // d.IsTotal}

namespace Total

/-! ### Coercion and embedding into `TuringDegree` -/

/-- Underlying partial-function `TuringDegree` of a total Turing degree. -/
@[coe] def toTuringDegree (a : Total) : TuringDegree := Subtype.val a

/-- Coercion from `TuringDegree.Total` to the ambient poset `TuringDegree`. -/
instance instCoeOutTuringDegree : CoeOut Total TuringDegree := ⟨toTuringDegree⟩

/-- Definitional unfolding of `TuringDegree.Total.toTuringDegree`. -/
theorem toTuringDegree_def (a : Total) : a.toTuringDegree = Subtype.val a := rfl

/-- The underlying `TuringDegree` of any `a : TuringDegree.Total` satisfies `IsTotal`. -/
theorem isTotal_toTuringDegree (a : Total) : a.toTuringDegree.IsTotal := a.property

/-- The inclusion `TuringDegree.Total.toTuringDegree` is injective. -/
theorem toTuringDegree_injective : Function.Injective toTuringDegree := Subtype.val_injective

/-- Injectivity equivalence for `TuringDegree.Total.toTuringDegree`. -/
@[simp, grind =] theorem toTuringDegree_inj {a b : Total} :
    a.toTuringDegree = b.toTuringDegree ↔ a = b := toTuringDegree_injective.eq_iff

/-- Two total Turing degrees are equal when their underlying `TuringDegree`s coincide. -/
@[ext] theorem ext {a b : Total} (h : a.toTuringDegree = b.toTuringDegree) : a = b :=
  toTuringDegree_injective h

/-- Constructs a `TuringDegree.Total` from a `d : TuringDegree` together with a proof `hd` that `d`
is total. -/
def ofIsTotal (d : TuringDegree) (hd : d.IsTotal) : Total := ⟨d, hd⟩

/-- Definitional unfolding of `TuringDegree.Total.ofIsTotal`. -/
theorem ofIsTotal_def (d : TuringDegree) (hd : d.IsTotal) : ofIsTotal d hd = ⟨d, hd⟩ := rfl

/-- Projecting `ofIsTotal d hd` back to `TuringDegree` recovers `d`. -/
@[simp, grind =] theorem toTuringDegree_ofIsTotal (d : TuringDegree) (hd : d.IsTotal) :
    (ofIsTotal d hd).toTuringDegree = d := rfl

/-- Reconstructing a `TuringDegree.Total` from `a.toTuringDegree` recovers `a`. -/
@[simp, grind =] theorem ofIsTotal_toTuringDegree (a : Total) (h : a.toTuringDegree.IsTotal) :
    ofIsTotal a.toTuringDegree h = a := rfl

/-- The range of `toTuringDegree` is the set of total Turing degrees in `TuringDegree`. -/
theorem range_toTuringDegree : Set.range toTuringDegree = {d : TuringDegree | d.IsTotal} := by
  ext d
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isTotal_toTuringDegree, fun hd ↦ ⟨ofIsTotal d hd, rfl⟩⟩

/-! ### Bounded-below upper semilattice structure and cardinality -/

/-- Partial order on `TuringDegree.Total` induced from `TuringDegree`. -/
instance instPartialOrder : PartialOrder Total :=
  PartialOrder.lift toTuringDegree toTuringDegree_injective

/-- Binary join on `TuringDegree.Total` inherited from `TuringDegree`. -/
instance instMax : Max Total where
  max a b := ofIsTotal (a.toTuringDegree ⊔ b.toTuringDegree)
    (a.isTotal_toTuringDegree.sup b.isTotal_toTuringDegree)

/-- Upper semilattice structure on `TuringDegree.Total` with join inherited from `TuringDegree`. -/
instance instSemilatticeSup : SemilatticeSup Total :=
  toTuringDegree_injective.semilatticeSup toTuringDegree .rfl .rfl fun _ _ ↦ rfl

/-- Computable bottom element `⊥` on `TuringDegree.Total`. -/
noncomputable instance instBot : Bot Total := ⟨ofIsTotal ⊥ TuringDegree.isTotal_bot⟩

/-- Least element `⊥` on `TuringDegree.Total`, corresponding to the computable degree `⊥`. -/
noncomputable instance instOrderBot : OrderBot Total where
  bot_le a := bot_le (a := a.toTuringDegree)

/-- Default inhabitant `⊥` of `TuringDegree.Total`. -/
noncomputable instance instInhabited : Inhabited Total := ⟨⊥⟩

/-- Canonical order embedding of `TuringDegree.Total` into `TuringDegree`. -/
def toTuringDegreeOrderEmbedding : Total ↪o TuringDegree where
  toFun := toTuringDegree
  inj' := toTuringDegree_injective
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `TuringDegree.Total.toTuringDegreeOrderEmbedding`. -/
theorem toTuringDegreeOrderEmbedding_def :
    toTuringDegreeOrderEmbedding = ⟨⟨toTuringDegree, toTuringDegree_injective⟩, Iff.rfl⟩ := rfl

/-- Evaluation of `toTuringDegreeOrderEmbedding` agrees with `toTuringDegree`. -/
@[simp] theorem toTuringDegreeOrderEmbedding_apply (a : Total) :
    toTuringDegreeOrderEmbedding a = a.toTuringDegree := rfl

/-- `toTuringDegree` reflects and preserves `≤`. -/
@[simp, grind =] theorem toTuringDegree_le_toTuringDegree_iff {a b : Total} :
    a.toTuringDegree ≤ b.toTuringDegree ↔ a ≤ b := Iff.rfl

/-- `toTuringDegree` reflects and preserves `<`. -/
@[simp, grind =] theorem toTuringDegree_lt_toTuringDegree_iff {a b : Total} :
    a.toTuringDegree < b.toTuringDegree ↔ a < b := Iff.rfl

/-- `toTuringDegree` preserves the least element `⊥`. -/
@[simp, grind =] theorem toTuringDegree_bot : (⊥ : Total).toTuringDegree = ⊥ := rfl

/-- `a.toTuringDegree = ⊥` holds if and only if `a = ⊥`. -/
@[simp, grind =] theorem toTuringDegree_eq_bot_iff {a : Total} :
    a.toTuringDegree = ⊥ ↔ a = ⊥ := toTuringDegree_inj (a := a) (b := ⊥)

/-- `toTuringDegree` preserves binary suprema `⊔`. -/
@[simp, grind =] theorem toTuringDegree_sup (a b : Total) :
    (a ⊔ b).toTuringDegree = a.toTuringDegree ⊔ b.toTuringDegree := rfl

/-- `TuringDegree.Total` is nontrivial, witnessed by `⊥` and the halting degree `∅'`. -/
instance instNontrivial : Nontrivial Total :=
  ⟨⟨⊥, ofIsTotal (TuringDegree.ofSet (∅ : Set ℕ).jump) (TuringDegree.isTotal_ofSet _),
    fun h ↦ (TuringDegree.bot_lt_ofSet_jump ∅).ne (congrArg toTuringDegree h)⟩⟩

/-- There is no maximal total Turing degree. -/
instance instNoMaxOrder : NoMaxOrder Total :=
  ⟨fun a ↦
    let ⟨A, _, hlt⟩ := TuringDegree.exists_set_not_le_and_lt_sup a.toTuringDegree
    ⟨ofIsTotal (a.toTuringDegree ⊔ TuringDegree.ofSet A)
      (a.isTotal_toTuringDegree.sup (TuringDegree.isTotal_ofSet A)), hlt⟩⟩

/-- The type `TuringDegree.Total` is uncountable. -/
instance instUncountable : Uncountable Total :=
  not_countable_iff.mp fun _ ↦
    TuringDegree.not_countable_isTotal
      (range_toTuringDegree ▸ Set.countable_range toTuringDegree)

/-- Every principal lower cone `Set.Iic a` in `TuringDegree.Total` is countable. -/
theorem countable_Iic (a : Total) : (Set.Iic a : Set Total).Countable :=
  (TuringDegree.countable_Iic a.toTuringDegree).preimage toTuringDegree_injective

/-- Every strict lower cone `Set.Iio a` in `TuringDegree.Total` is countable. -/
theorem countable_Iio (a : Total) : (Set.Iio a : Set Total).Countable :=
  (countable_Iic a).mono Set.Iio_subset_Iic_self

/-! ### Set and total-function constructors -/

/-- The total Turing degree of a subset `A : Set ℕ`. -/
noncomputable def ofSet (A : Set ℕ) : Total :=
  ofIsTotal (TuringDegree.ofSet A) (TuringDegree.isTotal_ofSet A)

/-- Definitional unfolding of `TuringDegree.Total.ofSet`. -/
theorem ofSet_def (A : Set ℕ) :
    ofSet A = ofIsTotal (TuringDegree.ofSet A) (TuringDegree.isTotal_ofSet A) := rfl

/-- The total Turing degree of a total function `g : ℕ → ℕ`. -/
def ofFun (g : ℕ → ℕ) : Total :=
  ofIsTotal (TuringDegree.ofFun g) (TuringDegree.isTotal_ofFun g)

/-- Definitional unfolding of `TuringDegree.Total.ofFun`. -/
theorem ofFun_def (g : ℕ → ℕ) :
    ofFun g = ofIsTotal (TuringDegree.ofFun g) (TuringDegree.isTotal_ofFun g) := rfl

/-- Every total Turing degree is represented by some subset `A : Set ℕ`. -/
theorem surjective_ofSet : Function.Surjective ofSet := fun a ↦
  let ⟨A, hA⟩ := TuringDegree.isTotal_iff.mp a.isTotal_toTuringDegree
  ⟨A, ext hA⟩

/-- Every total Turing degree is represented by some total function `g : ℕ → ℕ`. -/
theorem surjective_ofFun : Function.Surjective ofFun := fun a ↦
  let ⟨g, hg⟩ := TuringDegree.isTotal_iff_exists_ofFun.mp a.isTotal_toTuringDegree
  ⟨g, ext hg⟩

/-- Elimination principle for `TuringDegree.Total` in terms of `TuringDegree.Total.ofSet`. -/
protected theorem ind {motive : Total → Prop} (h : ∀ A : Set ℕ, motive (ofSet A)) (a : Total) :
    motive a := by
  obtain ⟨A, rfl⟩ := surjective_ofSet a
  exact h A

/-- `toTuringDegree` maps `TuringDegree.Total.ofSet A` to `TuringDegree.ofSet A`. -/
@[simp, grind =] theorem toTuringDegree_ofSet (A : Set ℕ) :
    (ofSet A).toTuringDegree = TuringDegree.ofSet A := rfl

/-- `toTuringDegree` maps `TuringDegree.Total.ofFun g` to `TuringDegree.ofFun g`. -/
@[simp, grind =] theorem toTuringDegree_ofFun (g : ℕ → ℕ) :
    (ofFun g).toTuringDegree = TuringDegree.ofFun g := rfl

/-- The total Turing degree of the paired graph `Set.funGraph g` equals `ofFun g`. -/
@[simp, grind =] theorem ofSet_funGraph (g : ℕ → ℕ) : ofSet (Set.funGraph g) = ofFun g :=
  ext (TuringDegree.ofSet_funGraph g)

/-- Order comparison on set degrees reduces to `TuringReducible` on characteristic oracles. -/
@[simp, grind =] theorem ofSet_le_ofSet_iff {A B : Set ℕ} :
    ofSet A ≤ ofSet B ↔ A.oracle ≤ᵀ B.oracle := TuringDegree.ofSet_le_ofSet_iff

/-- Strict inequality on set degrees in terms of `TuringReducible` on characteristic oracles. -/
theorem ofSet_lt_ofSet_iff {A B : Set ℕ} :
    ofSet A < ofSet B ↔ A.oracle ≤ᵀ B.oracle ∧ ¬ B.oracle ≤ᵀ A.oracle :=
  lt_iff_le_not_ge.trans (and_congr ofSet_le_ofSet_iff ofSet_le_ofSet_iff.not)

/-- Equality on set degrees reduces to `TuringEquivalent` on characteristic oracles. -/
@[simp, grind =] theorem ofSet_eq_ofSet_iff {A B : Set ℕ} :
    ofSet A = ofSet B ↔ A.oracle ≡ᵀ B.oracle :=
  toTuringDegree_inj.symm.trans TuringDegree.ofSet_eq_ofSet_iff

/-- Order comparison on total-function degrees reduces to `TuringReducible`. -/
@[simp, grind =] theorem ofFun_le_ofFun_iff {g₁ g₂ : ℕ → ℕ} :
    ofFun g₁ ≤ ofFun g₂ ↔ (g₁ : ℕ →. ℕ) ≤ᵀ (g₂ : ℕ →. ℕ) := TuringDegree.ofFun_le_ofFun_iff

/-- Equality on total-function degrees reduces to `TuringEquivalent`. -/
@[simp, grind =] theorem ofFun_eq_ofFun_iff {g₁ g₂ : ℕ → ℕ} :
    ofFun g₁ = ofFun g₂ ↔ (g₁ : ℕ →. ℕ) ≡ᵀ (g₂ : ℕ →. ℕ) :=
  toTuringDegree_inj.symm.trans TuringDegree.ofFun_eq_ofFun_iff

/-- The empty set `∅` has computable total Turing degree `⊥`. -/
@[simp, grind =] theorem ofSet_empty : ofSet ∅ = ⊥ := ext TuringDegree.ofSet_empty

/-- The universal set `Set.univ` has computable total Turing degree `⊥`. -/
@[simp] theorem ofSet_univ : ofSet Set.univ = ⊥ := ext TuringDegree.ofSet_univ

/-- Complementation preserves the total Turing degree of every subset of `ℕ`. -/
@[simp, grind =] theorem ofSet_compl (A : Set ℕ) : ofSet Aᶜ = ofSet A :=
  ext (TuringDegree.ofSet_compl A)

/-- A set `A : Set ℕ` has total Turing degree `⊥` iff membership in `A` is computable. -/
@[simp, grind =] theorem ofSet_eq_bot_iff {A : Set ℕ} :
    ofSet A = ⊥ ↔ ComputablePred (· ∈ A) :=
  toTuringDegree_inj.symm.trans TuringDegree.ofSet_eq_bot_iff

/-- A total function `g : ℕ → ℕ` has total Turing degree `⊥` iff `g` is computable. -/
@[simp, grind =] theorem ofFun_eq_bot_iff {g : ℕ → ℕ} : ofFun g = ⊥ ↔ Computable g :=
  toTuringDegree_inj.symm.trans TuringDegree.ofFun_eq_bot_iff

/-- The join of two set degrees in `TuringDegree.Total` is represented by `Set.turingJoin`. -/
@[simp, grind =] theorem ofSet_sup_ofSet (A B : Set ℕ) :
    ofSet A ⊔ ofSet B = ofSet (A.turingJoin B) := ext (TuringDegree.ofSet_sup_ofSet A B)

/-- The total degree of `A.turingJoin B` equals `ofSet A ⊔ ofSet B`. -/
theorem ofSet_turingJoin (A B : Set ℕ) : ofSet (A.turingJoin B) = ofSet A ⊔ ofSet B :=
  (ofSet_sup_ofSet A B).symm

/-- The total degree of `A.join B` equals `ofSet A ⊔ ofSet B`. -/
theorem ofSet_join (A B : Set ℕ) : ofSet (A.join B) = ofSet A ⊔ ofSet B :=
  ext (TuringDegree.ofSet_join A B)

/-- Modifying a set on finitely many elements preserves its total Turing degree. -/
theorem ofSet_eq_ofSet_of_symmDiff_finite {A B : Set ℕ} (h : (symmDiff A B).Finite) :
    ofSet A = ofSet B := ext (TuringDegree.ofSet_eq_ofSet_of_symmDiff_finite h)

/-! ### Global Turing jump operator and finite jump iterates -/

/-- The **Turing jump operator** `a ↦ a'` on `TuringDegree.Total`, mapping `ofSet A` to
`ofSet A.jump`. -/
noncomputable def jump (a : Total) : Total :=
  ofIsTotal a.isTotal_toTuringDegree.jump a.isTotal_toTuringDegree.isTotal_jump

/-- Definitional unfolding of `TuringDegree.Total.jump`. -/
theorem jump_def (a : Total) :
    a.jump = ofIsTotal a.isTotal_toTuringDegree.jump a.isTotal_toTuringDegree.isTotal_jump := rfl

/-- `toTuringDegree` intertwines `TuringDegree.Total.jump` with `TuringDegree.IsTotal.jump`. -/
@[simp, grind =] theorem toTuringDegree_jump (a : Total) :
    a.jump.toTuringDegree = a.isTotal_toTuringDegree.jump := rfl

/-- On set degrees, `TuringDegree.Total.jump` commutes with `Set.jump`. -/
@[simp, grind =] theorem jump_ofSet (A : Set ℕ) : (ofSet A).jump = ofSet A.jump :=
  ext (TuringDegree.isTotal_ofSet_jump A)

/-- The Turing jump operator on `TuringDegree.Total` is monotone. -/
theorem jump_mono : Monotone jump := fun a b hab ↦
  a.isTotal_toTuringDegree.jump_mono b.isTotal_toTuringDegree hab

/-- The Turing jump bundled as an order homomorphism `TuringDegree.Total →o TuringDegree.Total`. -/
noncomputable def jumpOrderHom : Total →o Total where
  toFun := jump
  monotone' := jump_mono

/-- Definitional unfolding of `TuringDegree.Total.jumpOrderHom`. -/
theorem jumpOrderHom_def : jumpOrderHom = ⟨jump, jump_mono⟩ := rfl

/-- Evaluation of `jumpOrderHom` agrees with `TuringDegree.Total.jump`. -/
@[simp] theorem jumpOrderHom_apply (a : Total) : jumpOrderHom a = a.jump := rfl

/-- Every total Turing degree lies strictly below its Turing jump. -/
theorem lt_jump (a : Total) : a < a.jump := a.isTotal_toTuringDegree.lt_jump

/-- Every total Turing degree lies at or below its Turing jump. -/
theorem le_jump (a : Total) : a ≤ a.jump := (lt_jump a).le

/-- No total Turing degree equals its Turing jump (`a ≠ a.jump`). -/
theorem ne_jump (a : Total) : a ≠ a.jump := (lt_jump a).ne

/-- The Turing jump of `a` is never equal to `a` (`a.jump ≠ a`). -/
theorem jump_ne_self (a : Total) : a.jump ≠ a := (lt_jump a).ne'

/-- No total Turing degree is a fixed point of `TuringDegree.Total.jump`. -/
theorem not_isFixedPt_jump (a : Total) : ¬ Function.IsFixedPt jump a := jump_ne_self a

/-- The fixed-point set of `TuringDegree.Total.jump` is empty. -/
theorem fixedPoints_jump_eq_empty : Function.fixedPoints jump = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_jump

/-- Finite iterates of `TuringDegree.Total.jump` commute with `Set.jump^[n]`. -/
@[simp, grind =] theorem iterate_jump_ofSet (n : ℕ) (A : Set ℕ) :
    jump^[n] (ofSet A) = ofSet (Set.jump^[n] A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, jump_ofSet]

/-- Every finite iterate `jump^[n]` is monotone on `TuringDegree.Total`. -/
theorem iterate_jump_mono (n : ℕ) : Monotone (jump^[n]) := jump_mono.iterate n

/-- For every total Turing degree `a`, the sequence `n ↦ jump^[n] a` is strictly increasing. -/
theorem strictMono_iterate_jump (a : Total) : StrictMono fun n : ℕ ↦ jump^[n] a :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact lt_jump _

/-- Order comparison on finite iterates `jump^[m] a ≤ jump^[n] a` reduces to `m ≤ n`. -/
@[simp, grind =] theorem iterate_jump_le_iff {a : Total} {m n : ℕ} :
    jump^[m] a ≤ jump^[n] a ↔ m ≤ n := (strictMono_iterate_jump a).le_iff_le

/-- Strict comparison on finite iterates `jump^[m] a < jump^[n] a` reduces to `m < n`. -/
@[simp, grind =] theorem iterate_jump_lt_iff {a : Total} {m n : ℕ} :
    jump^[m] a < jump^[n] a ↔ m < n := (strictMono_iterate_jump a).lt_iff_lt

/-- Equality on finite iterates `jump^[m] a = jump^[n] a` reduces to `m = n`. -/
@[simp, grind =] theorem iterate_jump_eq_iff {a : Total} {m n : ℕ} :
    jump^[m] a = jump^[n] a ↔ m = n := (strictMono_iterate_jump a).injective.eq_iff

/-! ### Uniform countable joins and the $\omega$-jump -/

/-- Every slice `F i` has total Turing degree at most `ofSet (Set.uniformJoin F)`. -/
theorem ofSet_le_ofSet_uniformJoin (F : ℕ → Set ℕ) (i : ℕ) :
    ofSet (F i) ≤ ofSet (Set.uniformJoin F) := TuringDegree.ofSet_le_ofSet_uniformJoin F i

/-- Every finite jump iterate `jump^[n] (ofSet Z)` lies strictly below `ofSet Z.omegaJump`. -/
theorem ofSet_iterate_jump_lt_ofSet_omegaJump (Z : Set ℕ) (n : ℕ) :
    jump^[n] (ofSet Z) < ofSet Z.omegaJump :=
  iterate_jump_ofSet n Z ▸ TuringDegree.ofSet_iterate_jump_lt_ofSet_omegaJump Z n

/-- Every finite jump iterate `jump^[n] (ofSet Z)` lies at or below `ofSet Z.omegaJump`. -/
theorem ofSet_iterate_jump_le_ofSet_omegaJump (Z : Set ℕ) (n : ℕ) :
    jump^[n] (ofSet Z) ≤ ofSet Z.omegaJump := (ofSet_iterate_jump_lt_ofSet_omegaJump Z n).le

/-- The unrelativized $\omega$-jump degree `0⁽ω⁾ := ofSet (∅ : Set ℕ).omegaJump`. -/
noncomputable def omegaJumpZero : Total := ofSet (∅ : Set ℕ).omegaJump

/-- Definitional unfolding of `TuringDegree.Total.omegaJumpZero`. -/
theorem omegaJumpZero_def : omegaJumpZero = ofSet (∅ : Set ℕ).omegaJump := rfl

/-- Every finite jump iterate `jump^[n] ⊥` lies strictly below `omegaJumpZero`. -/
theorem iterate_jump_bot_lt_omegaJumpZero (n : ℕ) : jump^[n] ⊥ < omegaJumpZero := by
  rw [← ofSet_empty, omegaJumpZero_def]
  exact ofSet_iterate_jump_lt_ofSet_omegaJump ∅ n

/-- Every finite jump iterate `jump^[n] ⊥` lies at or below `omegaJumpZero`. -/
theorem iterate_jump_bot_le_omegaJumpZero (n : ℕ) : jump^[n] ⊥ ≤ omegaJumpZero :=
  (iterate_jump_bot_lt_omegaJumpZero n).le

/-! ### Arithmetical total degrees and Post's Hierarchy Theorem bridge -/

/-- A total Turing degree `d` is **arithmetical in `Z`** if it is represented by a subset
`A : Set ℕ` whose membership predicate is arithmetical relative to `Z`. -/
def IsArithmeticalIn (Z : Set ℕ) (d : Total) : Prop :=
  ∃ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsArithmeticalIn Z (· ∈ A) ∧ ofSet A = d

/-- Definitional unfolding of `TuringDegree.Total.IsArithmeticalIn`. -/
theorem isArithmeticalIn_def (Z : Set ℕ) (d : Total) :
    d.IsArithmeticalIn Z =
      ∃ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsArithmeticalIn Z (· ∈ A) ∧ ofSet A = d := rfl

/-- A total Turing degree `d` is **arithmetical** if it is arithmetical relative to `∅`. -/
def IsArithmetical (d : Total) : Prop := d.IsArithmeticalIn ∅

/-- Definitional unfolding of `TuringDegree.Total.IsArithmetical`. -/
theorem isArithmetical_def (d : Total) : d.IsArithmetical = d.IsArithmeticalIn ∅ := rfl

/-- Equivalence characterization of `TuringDegree.Total.IsArithmeticalIn`. -/
@[grind =] theorem isArithmeticalIn_iff {Z : Set ℕ} {d : Total} :
    d.IsArithmeticalIn Z ↔
      ∃ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsArithmeticalIn Z (· ∈ A) ∧ ofSet A = d :=
  Iff.rfl

/-- Equivalence characterization of `TuringDegree.Total.IsArithmetical`. -/
@[grind =] theorem isArithmetical_iff {d : Total} :
    d.IsArithmetical ↔ d.IsArithmeticalIn ∅ := Iff.rfl

/-- A set degree `ofSet A` is arithmetical in `Z` iff membership in `A` is arithmetical in `Z`. -/
@[simp, grind =] theorem isArithmeticalIn_ofSet_iff {Z A : Set ℕ} :
    (ofSet A).IsArithmeticalIn Z ↔ TauCeti.ArithmeticalHierarchy.IsArithmeticalIn Z (· ∈ A) :=
  ⟨fun ⟨_, hB, hBA⟩ ↦ hB.of_turingReducible (ofSet_eq_ofSet_iff.mp hBA).2,
    fun hA ↦ ⟨A, hA, rfl⟩⟩

/-- A set degree `ofSet A` is arithmetical iff membership in `A` is arithmetical in `∅`. -/
@[simp, grind =] theorem isArithmetical_ofSet_iff {A : Set ℕ} :
    (ofSet A).IsArithmetical ↔ TauCeti.ArithmeticalHierarchy.IsArithmeticalIn ∅ (· ∈ A) :=
  isArithmeticalIn_ofSet_iff

/-- **Jump-iterate characterization of relative arithmetical degrees**: `d` is arithmetical in `Z`
if and only if `d ≤ jump^[n] (ofSet Z)` for some `n : ℕ`. -/
theorem isArithmeticalIn_iff_exists_le_iterate_jump {Z : Set ℕ} {d : Total} :
    d.IsArithmeticalIn Z ↔ ∃ n : ℕ, d ≤ jump^[n] (ofSet Z) := by
  induction d using Total.ind with | _ A =>
  rw [isArithmeticalIn_ofSet_iff,
    TauCeti.ArithmeticalHierarchy.isArithmeticalIn_mem_iff_exists_turingReducible_iterate_jump]
  simp only [iterate_jump_ofSet, ofSet_le_ofSet_iff]

/-- **Jump-iterate characterization of arithmetical degrees**: `d` is arithmetical if and only if
`d ≤ jump^[n] ⊥` for some `n : ℕ`. -/
theorem isArithmetical_iff_exists_le_iterate_jump_bot {d : Total} :
    d.IsArithmetical ↔ ∃ n : ℕ, d ≤ jump^[n] ⊥ := by
  rw [isArithmetical_def, isArithmeticalIn_iff_exists_le_iterate_jump, ofSet_empty]

/-- For every set `Z`, `ofSet Z` is arithmetical in `Z`. -/
theorem isArithmeticalIn_self (Z : Set ℕ) : (ofSet Z).IsArithmeticalIn Z :=
  isArithmeticalIn_iff_exists_le_iterate_jump.mpr ⟨0, le_rfl⟩

/-- The computable degree `⊥` is arithmetical in every oracle set `Z`. -/
theorem isArithmeticalIn_bot (Z : Set ℕ) : (⊥ : Total).IsArithmeticalIn Z :=
  isArithmeticalIn_iff_exists_le_iterate_jump.mpr ⟨0, bot_le⟩

/-- The computable degree `⊥` is arithmetical. -/
theorem isArithmetical_bot : (⊥ : Total).IsArithmetical := isArithmeticalIn_bot ∅

/-- Downward closure of relative arithmetical total degrees: if `d₁ ≤ d₂` and `d₂` is arithmetical
in `Z`, then `d₁` is arithmetical in `Z`. -/
theorem IsArithmeticalIn.mono_left {Z : Set ℕ} {d₁ d₂ : Total} (hle : d₁ ≤ d₂)
    (hd₂ : d₂.IsArithmeticalIn Z) : d₁.IsArithmeticalIn Z := by
  obtain ⟨n, hn⟩ := isArithmeticalIn_iff_exists_le_iterate_jump.mp hd₂
  exact isArithmeticalIn_iff_exists_le_iterate_jump.mpr ⟨n, hle.trans hn⟩

/-- Relative arithmetical total degrees are closed under binary supremum `⊔`. -/
theorem IsArithmeticalIn.sup {Z : Set ℕ} {d₁ d₂ : Total}
    (hd₁ : d₁.IsArithmeticalIn Z) (hd₂ : d₂.IsArithmeticalIn Z) :
    (d₁ ⊔ d₂).IsArithmeticalIn Z := by
  obtain ⟨m, hm⟩ := isArithmeticalIn_iff_exists_le_iterate_jump.mp hd₁
  obtain ⟨n, hn⟩ := isArithmeticalIn_iff_exists_le_iterate_jump.mp hd₂
  refine isArithmeticalIn_iff_exists_le_iterate_jump.mpr ⟨max m n, sup_le ?_ ?_⟩
  · exact hm.trans (iterate_jump_le_iff.mpr (le_max_left m n))
  · exact hn.trans (iterate_jump_le_iff.mpr (le_max_right m n))

/-- Relative arithmetical total degrees are closed under `TuringDegree.Total.jump`. -/
theorem IsArithmeticalIn.jump {Z : Set ℕ} {d : Total} (hd : d.IsArithmeticalIn Z) :
    d.jump.IsArithmeticalIn Z := by
  obtain ⟨n, hn⟩ := isArithmeticalIn_iff_exists_le_iterate_jump.mp hd
  refine isArithmeticalIn_iff_exists_le_iterate_jump.mpr ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact jump_mono hn

/-- Downward closure of unrelativized arithmetical total degrees. -/
theorem IsArithmetical.mono {d₁ d₂ : Total} (hle : d₁ ≤ d₂)
    (hd₂ : d₂.IsArithmetical) : d₁.IsArithmetical := hd₂.mono_left hle

/-- Unrelativized arithmetical total degrees are closed under binary supremum `⊔`. -/
theorem IsArithmetical.sup {d₁ d₂ : Total} (hd₁ : d₁.IsArithmetical)
    (hd₂ : d₂.IsArithmetical) : (d₁ ⊔ d₂).IsArithmetical := IsArithmeticalIn.sup hd₁ hd₂

/-- Unrelativized arithmetical total degrees are closed under `TuringDegree.Total.jump`. -/
theorem IsArithmetical.jump {d : Total} (hd : d.IsArithmetical) :
    d.jump.IsArithmetical := IsArithmeticalIn.jump hd

/-- The order ideal of total Turing degrees arithmetical in `Z`. -/
def arithmeticalIdeal (Z : Set ℕ) : Order.Ideal Total where
  carrier := {d : Total | d.IsArithmeticalIn Z}
  lower' _ _ hle hd := hd.mono_left hle
  nonempty' := ⟨⊥, isArithmeticalIn_bot Z⟩
  directed' a ha b hb := ⟨a ⊔ b, ha.sup hb, le_sup_left, le_sup_right⟩

/-- Unfolding of the carrier set of `TuringDegree.Total.arithmeticalIdeal`. -/
theorem coe_arithmeticalIdeal (Z : Set ℕ) :
    (arithmeticalIdeal Z : Set Total) = {d | d.IsArithmeticalIn Z} :=
  (Order.Ideal.carrier_eq_coe _).symm

/-- Membership characterization of `TuringDegree.Total.arithmeticalIdeal`. -/
@[simp, grind =] theorem mem_arithmeticalIdeal_iff {Z : Set ℕ} {d : Total} :
    d ∈ arithmeticalIdeal Z ↔ d.IsArithmeticalIn Z := by
  rw [← SetLike.mem_coe, coe_arithmeticalIdeal]
  rfl

/-- The order ideal `arithmeticalIdeal Z` is closed under `TuringDegree.Total.jump`. -/
theorem jump_mem_arithmeticalIdeal {Z : Set ℕ} {d : Total}
    (hd : d ∈ arithmeticalIdeal Z) : d.jump ∈ arithmeticalIdeal Z :=
  mem_arithmeticalIdeal_iff.mpr (IsArithmeticalIn.jump (mem_arithmeticalIdeal_iff.mp hd))

/-- The $\omega$-jump degree `ofSet Z.omegaJump` is not arithmetical in `Z`. -/
theorem not_isArithmeticalIn_ofSet_omegaJump (Z : Set ℕ) :
    ¬ (ofSet Z.omegaJump).IsArithmeticalIn Z := by
  rw [isArithmeticalIn_ofSet_iff]
  exact TauCeti.ArithmeticalHierarchy.not_isArithmeticalIn_omegaJump Z

/-- The unrelativized $\omega$-jump degree `omegaJumpZero` is not arithmetical. -/
theorem not_isArithmetical_omegaJumpZero : ¬ omegaJumpZero.IsArithmetical :=
  not_isArithmeticalIn_ofSet_omegaJump ∅

/-! ### Order isomorphism between degree ideals and Turing-ideal $\omega$-models -/

/-- Maps an order ideal `I` of `TuringDegree.Total` to its associated $\omega$-model
`{A : Set ℕ | ofSet A ∈ I}`. -/
def toOmegaModel (I : Order.Ideal Total) : Set (Set ℕ) :=
  {A : Set ℕ | ofSet A ∈ I}

/-- Definitional unfolding of `TuringDegree.Total.toOmegaModel`. -/
theorem toOmegaModel_def (I : Order.Ideal Total) :
    toOmegaModel I = {A : Set ℕ | ofSet A ∈ I} := rfl

/-- Membership characterization of `TuringDegree.Total.toOmegaModel`. -/
@[simp, grind =] theorem mem_toOmegaModel_iff {I : Order.Ideal Total} {A : Set ℕ} :
    A ∈ toOmegaModel I ↔ ofSet A ∈ I := Iff.rfl

/-- For every order ideal `I` of `TuringDegree.Total`, `toOmegaModel I` is a Turing ideal. -/
theorem isTuringIdeal_toOmegaModel (I : Order.Ideal Total) :
    IsTuringIdeal (toOmegaModel I) :=
  isTuringIdeal_iff.mpr ⟨⟨∅, by simp⟩,
    fun _ _ hB hAB ↦ I.lower (ofSet_le_ofSet_iff.mpr hAB) hB,
    fun A B hA hB ↦ by
      rw [mem_toOmegaModel_iff, ofSet_turingJoin]
      exact Order.Ideal.sup_mem hA hB⟩

/-- Maps a Turing ideal `M : Set (Set ℕ)` (`hM : IsTuringIdeal M`) to the order ideal
`{a : TuringDegree.Total | ∃ A ∈ M, ofSet A = a}` of `TuringDegree.Total`. -/
noncomputable def ofOmegaModel (M : Set (Set ℕ)) (hM : IsTuringIdeal M) :
    Order.Ideal Total where
  carrier := {a : Total | ∃ A ∈ M, ofSet A = a}
  lower' := by
    rintro _ a hab ⟨B, hB, rfl⟩
    induction a using Total.ind with
    | _ A => exact ⟨A, hM.mem_of_turingReducible hB (ofSet_le_ofSet_iff.mp hab), rfl⟩
  nonempty' := ⟨⊥, ∅, hM.empty_mem, ofSet_empty⟩
  directed' := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨ofSet A ⊔ ofSet B, ⟨A.turingJoin B, hM.turingJoin_mem hA hB, ofSet_turingJoin A B⟩,
      le_sup_left, le_sup_right⟩

/-- Unfolding of `TuringDegree.Total.ofOmegaModel` on underlying sets. -/
theorem ofOmegaModel_def (M : Set (Set ℕ)) (hM : IsTuringIdeal M) :
    (ofOmegaModel M hM : Set Total) = {a : Total | ∃ A ∈ M, ofSet A = a} :=
  (Order.Ideal.carrier_eq_coe _).symm

/-- Membership characterization of `TuringDegree.Total.ofOmegaModel`. -/
@[grind =] theorem mem_ofOmegaModel_iff {M : Set (Set ℕ)} {hM : IsTuringIdeal M} {a : Total} :
    a ∈ ofOmegaModel M hM ↔ ∃ A ∈ M, ofSet A = a := by
  rw [← SetLike.mem_coe, ofOmegaModel_def]
  rfl

/-- A set degree `ofSet A` belongs to `ofOmegaModel M hM` if and only if `A ∈ M`. -/
@[simp, grind =] theorem ofSet_mem_ofOmegaModel_iff {M : Set (Set ℕ)} {hM : IsTuringIdeal M}
    {A : Set ℕ} : ofSet A ∈ ofOmegaModel M hM ↔ A ∈ M :=
  ⟨fun ⟨_, hB, hBA⟩ ↦ hM.mem_of_turingReducible hB (ofSet_eq_ofSet_iff.mp hBA).2,
    fun hA ↦ ⟨A, hA, rfl⟩⟩

/-- `toOmegaModel` is a left inverse to `ofOmegaModel`. -/
@[simp, grind =] theorem toOmegaModel_ofOmegaModel (M : Set (Set ℕ)) (hM : IsTuringIdeal M) :
    toOmegaModel (ofOmegaModel M hM) = M := by
  ext A
  rw [mem_toOmegaModel_iff, ofSet_mem_ofOmegaModel_iff]

/-- `ofOmegaModel` is a left inverse to `toOmegaModel`. -/
@[simp, grind =] theorem ofOmegaModel_toOmegaModel (I : Order.Ideal Total) :
    ofOmegaModel (toOmegaModel I) (isTuringIdeal_toOmegaModel I) = I :=
  SetLike.ext fun a ↦ by
    induction a using Total.ind with
    | _ A => rw [ofSet_mem_ofOmegaModel_iff, mem_toOmegaModel_iff]

/-- `toOmegaModel` reflects and preserves order-ideal inclusion. -/
@[simp] theorem toOmegaModel_subset_toOmegaModel_iff {I J : Order.Ideal Total} :
    toOmegaModel I ⊆ toOmegaModel J ↔ I ≤ J := by
  refine ⟨fun h a ha ↦ ?_, fun h _ hA ↦ h hA⟩
  induction a using Total.ind with
  | _ A => exact h ha

/-- `toOmegaModel` maps the principal ideal `Order.Ideal.principal (ofSet A)` to
`principalTuringIdeal A`. -/
@[simp] theorem toOmegaModel_principal_ofSet (A : Set ℕ) :
    toOmegaModel (Order.Ideal.principal (ofSet A)) = principalTuringIdeal A := by
  ext B
  simp

/-- `toOmegaModel` maps the least ideal `⊥` to `computableOmegaModel` ($\mathsf{REC}$). -/
@[simp] theorem toOmegaModel_bot : toOmegaModel ⊥ = computableOmegaModel := by
  ext A
  rw [mem_toOmegaModel_iff, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
    le_bot_iff, ofSet_eq_bot_iff, mem_computableOmegaModel_iff]

/-- `toOmegaModel` maps the top ideal `⊤` to `Set.univ`. -/
@[simp] theorem toOmegaModel_top : toOmegaModel ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun A ↦ by
    rw [mem_toOmegaModel_iff, ← SetLike.mem_coe, Order.Ideal.coe_top]
    trivial

/-- **Order isomorphism between total-degree order ideals and Turing-ideal $\omega$-models**:
`Order.Ideal TuringDegree.Total` ordered by inclusion is order-isomorphic to
`{M : Set (Set ℕ) // IsTuringIdeal M}` ordered by subset inclusion. -/
noncomputable def idealOrderIso :
    Order.Ideal Total ≃o {M : Set (Set ℕ) // IsTuringIdeal M} where
  toFun I := ⟨toOmegaModel I, isTuringIdeal_toOmegaModel I⟩
  invFun M := ofOmegaModel M.val M.property
  left_inv := ofOmegaModel_toOmegaModel
  right_inv M := Subtype.ext (toOmegaModel_ofOmegaModel M.val M.property)
  map_rel_iff' := toOmegaModel_subset_toOmegaModel_iff

/-- Definitional unfolding of `TuringDegree.Total.idealOrderIso` on elements. -/
@[simp] theorem idealOrderIso_apply (I : Order.Ideal Total) :
    idealOrderIso I = ⟨toOmegaModel I, isTuringIdeal_toOmegaModel I⟩ := rfl

/-- Definitional unfolding of `TuringDegree.Total.idealOrderIso.symm` on elements. -/
@[simp] theorem idealOrderIso_symm_apply (M : {M : Set (Set ℕ) // IsTuringIdeal M}) :
    idealOrderIso.symm M = ofOmegaModel M.val M.property := rfl

/-- An order ideal `I` of `TuringDegree.Total` is closed under `TuringDegree.Total.jump` if and
only if its associated $\omega$-model `toOmegaModel I` is closed under `Set.jump`. -/
theorem forall_jump_mem_iff_toOmegaModel {I : Order.Ideal Total} :
    (∀ a ∈ I, a.jump ∈ I) ↔ ∀ A ∈ toOmegaModel I, A.jump ∈ toOmegaModel I := by
  refine ⟨fun h A hA ↦ ?_, fun h a ha ↦ ?_⟩
  · simpa only [mem_toOmegaModel_iff, ← jump_ofSet] using h (ofSet A) hA
  · induction a using Total.ind with
    | _ A => simpa only [jump_ofSet, mem_toOmegaModel_iff] using h A ha

/-- For any Turing ideal `M`, `ofOmegaModel M hM` is closed under `TuringDegree.Total.jump` if and
only if `M` is closed under `Set.jump`. -/
theorem forall_jump_mem_ofOmegaModel_iff {M : Set (Set ℕ)} {hM : IsTuringIdeal M} :
    (∀ a ∈ ofOmegaModel M hM, a.jump ∈ ofOmegaModel M hM) ↔ ∀ A ∈ M, A.jump ∈ M := by
  rw [forall_jump_mem_iff_toOmegaModel, toOmegaModel_ofOmegaModel]

/-- For any $\mathsf{ACA}_0$ $\omega$-model `M`, its associated total-degree order ideal
`TuringDegree.Total.ofOmegaModel M hM.isTuringIdeal` is closed under `TuringDegree.Total.jump`. -/
theorem jump_mem_ofOmegaModel_of_isACA0Model {M : Set (Set ℕ)} (hM : IsACA0Model M)
    {a : Total} (ha : a ∈ ofOmegaModel M hM.isTuringIdeal) :
    a.jump ∈ ofOmegaModel M hM.isTuringIdeal :=
  (forall_jump_mem_ofOmegaModel_iff.mpr fun _ hA ↦ hM.jump_mem hA) a ha

end Total

end TuringDegree
