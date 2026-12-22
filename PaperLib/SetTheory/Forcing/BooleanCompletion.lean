module

public import PaperLib.Order.BooleanAlgebra.Sikorski
public import PaperLib.Order.UpperLower.Functoriality
public import PaperLib.SetTheory.Forcing.Basic

/-!
# Regular Elements in Frames and Boolean Completions of Forcing Preorders

Every forcing preorder `(P, ≤)` embeds densely (up to separative quotient) into a complete Boolean
algebra via its regular open algebra `Forcing.RegularOpenAlgebra P = Heyting.Regular (LowerSet P)`.
Building on the Glivenko–Tarski complete Boolean algebra structure on `Heyting.Regular α` for
arbitrary frames (`[Order.Frame α]`) from `PaperLib.Order.BooleanAlgebra.Sikorski` (re-exported
via `public import`), we supply the complementary `toRegular` preservation and doubly indexed
infimum/supremum API and specialize it to the frame `LowerSet P` of downward-closed (open) subsets
of `P`.

1. **Glivenko–Tarski theorem for frames (`Heyting`, `Heyting.Regular`)**:
   `PaperLib.Order.BooleanAlgebra.Sikorski` (re-exported via `public import`) establishes
   closure of regular elements under arbitrary infima (`Heyting.isRegular_sInf`), equips
   `Heyting.Regular α` with regularized suprema and underlying
   infima (`Heyting.Regular.instInfSet`, `Heyting.Regular.instSupSet`,
   `Heyting.Regular.instCompleteLattice`, `Heyting.Regular.instCompleteBooleanAlgebra`), and proves
   the coercion formulas `Heyting.Regular.coe_sSup`, `Heyting.Regular.coe_sInf`,
   `Heyting.Regular.coe_iSup`, and `Heyting.Regular.coe_iInf`. This module adds doubly indexed
   infimum regularity (`Heyting.IsRegular.biInf`), doubly indexed supremum coercion
   (`Heyting.Regular.coe_iSup₂`), and preservation laws for `Heyting.Regular.toRegular`
   (`toRegular_bot`, `toRegular_top`, `toRegular_inf`, `toRegular_sup`, `toRegular_compl`,
   `toRegular_sSup`, `toRegular_iSup`, `toRegular_iSup₂`).
2. **Heyting complement and double-complement calculus on `LowerSet P`**:
   building on `LowerSet.mem_himp_iff` and `LowerSet.mem_compl_iff_forall` from
   `PaperLib.Order.UpperLower.Functoriality` (re-exported via `public import`), we prove
   `p ∈ (Uᶜᶜ : LowerSet P) ↔ Forcing.IsDenseBelow p (U : Set P)` (`LowerSet.mem_compl_compl_iff`),
   characterizing regular open sets as open sets containing every condition below which they are
   dense (`LowerSet.isRegular_iff`).
3. **Boolean completion of a forcing preorder (`Forcing.RegularOpenAlgebra`)**:
   the canonical monotone map `Forcing.toRegularOpen : P →o RegularOpenAlgebra P` sending `p` to
   `toRegular (LowerSet.Iic p)` maps into `Forcing.NonzeroRegularOpen P`
   (`Forcing.toNonzeroRegularOpen`), characterizes order and compatibility via
   `Forcing.toRegularOpen_le_iff`, `Forcing.disjoint_toRegularOpen_iff`,
   `Forcing.toRegularOpen_inf_ne_bot_iff`, and `Forcing.compat_toNonzeroRegularOpen_iff`, has dense
   image (`Forcing.exists_toRegularOpen_le`, `Forcing.eq_biSup_toRegularOpen`), embeds separative
   partial orders (`Forcing.forall_toRegularOpen_le_imp_iff_isSeparative`,
   `Forcing.toRegularOpenOrderEmbedding`), and translates predense sets and maximal forcing
   antichains into suprema equal to `⊤` and partitions of unity
   (`Forcing.biSup_toRegularOpen_eq_top_iff_isPredense`,
   `Forcing.isMaxAntichain_compat_iff_partition_of_unity`).
4. **Concrete `[Nontrivial]` witnesses**:
   explicit regular and non-regular open lower sets and Boolean partitions of unity on
   `Forcing.BinaryTreeCond`, together with non-injectivity of `Forcing.toRegularOpen` on `ℕ`.

## Main declarations

- `Heyting.IsRegular.biInf`, `Heyting.Regular.coe_iSup₂`: doubly indexed infimum regularity and
  doubly indexed supremum coercion in `Heyting.Regular α` (extending `Heyting.isRegular_sInf`,
  `Heyting.Regular.instInfSet`, `Heyting.Regular.instSupSet`,
  `Heyting.Regular.instCompleteLattice`, `Heyting.Regular.instCompleteBooleanAlgebra`,
  `Heyting.Regular.coe_sSup`, `Heyting.Regular.coe_sInf`, `Heyting.Regular.coe_iSup`, and
  `Heyting.Regular.coe_iInf` from `PaperLib.Order.BooleanAlgebra.Sikorski`, re-exported via
  `public import`).
- `Heyting.Regular.toRegular_bot`, `Heyting.Regular.toRegular_top`,
  `Heyting.Regular.toRegular_inf`, `Heyting.Regular.toRegular_sup`,
  `Heyting.Regular.toRegular_compl`, `Heyting.Regular.toRegular_sSup`,
  `Heyting.Regular.toRegular_iSup`, `Heyting.Regular.toRegular_iSup₂`: preservation laws for
  `Heyting.Regular.toRegular`.
- `LowerSet.mem_compl_compl_iff`, `LowerSet.mem_compl_compl_iff_forall`,
  `LowerSet.isRegular_iff`: double-complement density and regularity formulas on `LowerSet P`
  (building on `LowerSet.mem_himp_iff` and `LowerSet.mem_compl_iff_forall` from
  `PaperLib.Order.UpperLower.Functoriality`, re-exported via `public import`, together with the
  explicit-binder compatibility lemma `LowerSet.mem_compl`).
- `Forcing.RegularOpenAlgebra`, `Forcing.NonzeroRegularOpen`, `Forcing.toRegularOpen`,
  `Forcing.toNonzeroRegularOpen`: the regular open complete Boolean algebra `RO(P)`, its poset
  `RO(P)⁺` of nonzero elements, and the canonical monotone map `e_P`.
- `Forcing.exists_toRegularOpen_le`, `Forcing.exists_toNonzeroRegularOpen_le`,
  `Forcing.eq_biSup_toRegularOpen`: dense embedding and canonical join representation in `RO(P)`.
- `Forcing.forall_toRegularOpen_le_imp_iff_isSeparative`, `Forcing.toRegularOpenOrderEmbedding`,
  `Forcing.toNonzeroRegularOpenOrderEmbedding`: separativity and order-embedding characterizations.
- `Forcing.biSup_toRegularOpen_eq_top_iff_isPredense`,
  `Forcing.biSup_toRegularOpen_eq_top_of_isDense`,
  `Forcing.isMaxAntichain_compat_iff_partition_of_unity`: predensity and maximal antichain
  partition-of-unity characterizations in `RO(P)`.
- `Forcing.properBranchesLowerSet`, `Forcing.not_isRegular_properBranchesLowerSet`,
  `Forcing.isRegular_falseBranch_binaryTreeCond`,
  `Forcing.bot_lt_and_lt_top_toRegularOpen_false_binaryTreeCond`,
  `Forcing.not_injective_toRegularOpen_nat`: nontrivial separating witnesses on `BinaryTreeCond`
  and `ℕ`.
-/

@[expose] public section

open Function

/-! ### Glivenko–Tarski complete Boolean algebra structure on regular elements of a frame -/

namespace Heyting

section Frame

variable {α : Type*} [Order.Frame α]

/-- In any frame, a doubly indexed infimum of Heyting-regular elements is regular. -/
theorem IsRegular.biInf {ι : Sort*} {p : ι → Prop} {f : (i : ι) → p i → α}
    (hf : ∀ i (hi : p i), IsRegular (f i hi)) :
    IsRegular (⨅ i, ⨅ (hi : p i), f i hi) :=
  isRegular_sInf <| by
    rintro _ ⟨i, rfl⟩
    exact isRegular_sInf <| by rintro _ ⟨hi, rfl⟩; exact hf i hi

end Frame

namespace Regular

section HeytingAlgebra

variable {α : Type*} [HeytingAlgebra α]

/-- The Boolean algebra `Heyting.Regular α` of regular elements of any nontrivial Heyting algebra is
nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nontrivial α] : Nontrivial (Regular α) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg val h)⟩

/-- Double-negation regularization maps `⊥` to `⊥`. -/
@[simp]
theorem toRegular_bot : toRegular (⊥ : α) = ⊥ := coe_injective isRegular_bot.eq

/-- Double-negation regularization maps `⊤` to `⊤`. -/
@[simp]
theorem toRegular_top : toRegular (⊤ : α) = ⊤ := coe_injective isRegular_top.eq

/-- Double-negation regularization preserves binary meets. -/
@[simp]
theorem toRegular_inf (a b : α) : toRegular (a ⊓ b) = toRegular a ⊓ toRegular b :=
  coe_injective (compl_compl_inf_distrib a b)

/-- Double-negation regularization preserves binary joins. -/
@[simp]
theorem toRegular_sup (a b : α) : toRegular (a ⊔ b) = toRegular a ⊔ toRegular b :=
  gi.gc.l_sup

/-- Double-negation regularization commutes with pseudocomplementation. -/
@[simp]
theorem toRegular_compl (a : α) : toRegular aᶜ = (toRegular a)ᶜ := by
  rw [← coe_inj, coe_toRegular, coe_compl, coe_toRegular, compl_compl_compl]

/-- The regularization `toRegular a` vanishes if and only if `a = ⊥`. -/
@[simp]
theorem toRegular_eq_bot_iff {a : α} : toRegular a = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp (le_compl_compl.trans_eq (congrArg val h)),
    fun h ↦ h ▸ toRegular_bot⟩

/-- The regularization `toRegular a` equals `⊤` if and only if `aᶜ = ⊥`. -/
theorem toRegular_eq_top_iff_compl_eq_bot {a : α} : toRegular a = ⊤ ↔ aᶜ = ⊥ :=
  ⟨fun h ↦ by
      have hc : aᶜᶜ = ⊤ := congrArg val h
      simpa [compl_compl_compl] using congrArg Compl.compl hc,
    fun h ↦ coe_injective (by simp [coe_toRegular, h])⟩

end HeytingAlgebra

section Frame

variable {α : Type*} [Order.Frame α]

/-- Regularization `toRegular : α →o Regular α` preserves arbitrary subset suprema. -/
theorem toRegular_sSup (s : Set α) : toRegular (sSup s) = ⨆ x ∈ s, toRegular x := gi.gc.l_sSup

/-- Regularization `toRegular : α →o Regular α` preserves arbitrary indexed suprema. -/
theorem toRegular_iSup {ι : Sort*} (x : ι → α) : toRegular (⨆ i, x i) = ⨆ i, toRegular (x i) :=
  gi.gc.l_iSup

/-- Regularization `toRegular : α →o Regular α` preserves doubly indexed suprema. -/
theorem toRegular_iSup₂ {ι : Sort*} {κ : ι → Sort*} (f : ∀ i, κ i → α) :
    toRegular (⨆ (i) (j), f i j) = ⨆ (i) (j), toRegular (f i j) :=
  gi.gc.l_iSup₂

/-- Coercion of a doubly indexed supremum in `Heyting.Regular α` to `α`. -/
theorem coe_iSup₂ {ι : Sort*} {κ : ι → Sort*} (f : ∀ i, κ i → Regular α) :
    (↑(⨆ (i) (j), f i j) : α) = (⨆ (i) (j), (f i j : α))ᶜᶜ := by
  have h : (⨆ (i) (j), f i j) = toRegular (⨆ (i) (j), (f i j : α)) := by
    rw [toRegular_iSup₂]
    simp only [toRegular_coe]
  rw [h, coe_toRegular]

end Frame

end Regular

end Heyting

/-! ### Heyting complement, double complement, and regularity on `LowerSet P` -/

namespace LowerSet

section LE

variable {P : Type*} [LE P]

/-- For any nonempty type `P` equipped with `≤`, the frame `LowerSet P` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty P] : Nontrivial (LowerSet P) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    obtain ⟨p⟩ := ‹Nonempty P›
    have hp : p ∈ (⊤ : LowerSet P) := mem_top
    rw [← h] at hp
    exact notMem_bot hp⟩

end LE

section Preorder

variable {P : Type*} [Preorder P]

/-- Explicit-binder compatibility form of `LowerSet.mem_compl_iff_forall` (re-exported from
`PaperLib.Order.UpperLower.Functoriality`), retained for downstream reverse-cone callers such as
`PaperLib.SetTheory.IteratedProperForcing.CompleteEmbedding` that pass `q` explicitly. -/
theorem mem_compl {U : LowerSet P} {p : P} :
    p ∈ (Uᶜ : LowerSet P) ↔ ∀ q ≤ p, q ∉ U :=
  mem_compl_iff_forall

/-- Quantifier characterization of the double pseudocomplement `Uᶜᶜ` in `LowerSet P`:
`p ∈ (Uᶜᶜ : LowerSet P)` holds if and only if every `q ≤ p` admits `r ≤ q` in `U`. -/
theorem mem_compl_compl_iff_forall {U : LowerSet P} {p : P} :
    p ∈ (Uᶜᶜ : LowerSet P) ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ U := by
  simp_rw [mem_compl_iff_forall]
  refine ⟨fun h q hqp ↦ ?_, fun h q hqp hq ↦ ?_⟩
  · by_contra! hno
    exact h hqp fun r hrq ↦ hno r hrq
  · obtain ⟨r, hrq, hrU⟩ := h q hqp
    exact hq hrq hrU

/-- Forcing characterization of the double pseudocomplement `Uᶜᶜ` in `LowerSet P`:
`p ∈ (Uᶜᶜ : LowerSet P)` holds if and only if `(U : Set P)` is dense below `p`. -/
@[grind =]
theorem mem_compl_compl_iff {U : LowerSet P} {p : P} :
    p ∈ (Uᶜᶜ : LowerSet P) ↔ Forcing.IsDenseBelow p (U : Set P) := by
  rw [mem_compl_compl_iff_forall, Forcing.isDenseBelow_iff]
  rfl

/-- An open lower set `U : LowerSet P` has trivial pseudocomplement `Uᶜ = ⊥` if and only if `U` is
dense in `P`. -/
theorem compl_eq_bot_iff {U : LowerSet P} :
    Uᶜ = ⊥ ↔ Forcing.IsDense (U : Set P) := by
  rw [← Heyting.Regular.toRegular_eq_top_iff_compl_eq_bot, ← Heyting.Regular.coe_inj,
    Heyting.Regular.coe_toRegular, Heyting.Regular.coe_top, SetLike.ext_iff,
    Forcing.isDense_iff_forall_isDenseBelow]
  simp only [mem_compl_compl_iff, mem_top, iff_true]

/-- The double pseudocomplement `Uᶜᶜ` of `U : LowerSet P` equals `⊤` if and only if `U` is dense in
`P`. -/
theorem compl_compl_eq_top_iff {U : LowerSet P} :
    Uᶜᶜ = ⊤ ↔ Forcing.IsDense (U : Set P) := by
  rw [← compl_eq_bot_iff, ← Heyting.Regular.toRegular_eq_top_iff_compl_eq_bot,
    ← Heyting.Regular.coe_inj, Heyting.Regular.coe_toRegular, Heyting.Regular.coe_top]

/-- An open lower set `U : LowerSet P` is Heyting-regular (`Uᶜᶜ = U`) if and only if every condition
`p : P` below which `(U : Set P)` is dense already belongs to `U`. -/
theorem isRegular_iff {U : LowerSet P} :
    Heyting.IsRegular U ↔ ∀ p : P, Forcing.IsDenseBelow p (U : Set P) → p ∈ U := by
  change Uᶜᶜ = U ↔ _
  rw [le_antisymm_iff, and_iff_left le_compl_compl, ← coe_subset_coe, Set.subset_def]
  simp only [SetLike.mem_coe, mem_compl_compl_iff]

/-- Raw quantifier form of `LowerSet.isRegular_iff`. -/
theorem isRegular_iff_forall {U : LowerSet P} :
    Heyting.IsRegular U ↔ ∀ p : P, (∀ q ≤ p, ∃ r ≤ q, r ∈ U) → p ∈ U := by
  simp_rw [isRegular_iff, Forcing.isDenseBelow_iff, SetLike.mem_coe]

end Preorder

end LowerSet

/-! ### The regular open Boolean completion `RO(P)` of a forcing preorder -/

namespace Forcing

/-- The **regular open algebra** (Boolean completion) `RO(P)` of a forcing preorder `P`, defined as
the complete Boolean algebra `Heyting.Regular (LowerSet P)` of regular open downward-closed subsets
of `P`. -/
abbrev RegularOpenAlgebra (P : Type*) [Preorder P] : Type _ :=
  Heyting.Regular (LowerSet P)

/-- The poset `RO(P)⁺ = {u : RegularOpenAlgebra P // u ≠ ⊥}` of nonzero elements of the regular open
algebra under the induced partial order. -/
abbrev NonzeroRegularOpen (P : Type*) [Preorder P] : Type _ :=
  {u : RegularOpenAlgebra P // u ≠ ⊥}

section RegularOpenAlgebra

variable {P : Type*} [Preorder P]

/-- Two nonzero regular open elements `u, v : NonzeroRegularOpen P` are compatible as forcing
conditions if and only if their meet `u.1 ⊓ v.1` in `RegularOpenAlgebra P` is nonzero. -/
theorem compat_nonzeroRegularOpen_iff_inf_ne_bot {u v : NonzeroRegularOpen P} :
    Compat u v ↔ u.val ⊓ v.val ≠ ⊥ := by
  rw [compat_iff]
  refine ⟨fun ⟨w, hwu, hwv⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · exact w.property (le_bot_iff.mp ((le_inf (Subtype.coe_le_coe.mpr hwu)
      (Subtype.coe_le_coe.mpr hwv)).trans_eq hbot))
  · exact ⟨⟨u.val ⊓ v.val, hne⟩, Subtype.coe_le_coe.mp inf_le_left,
      Subtype.coe_le_coe.mp inf_le_right⟩

/-- Two nonzero regular open elements `u, v : NonzeroRegularOpen P` are compatible as forcing
conditions if and only if `u.1` and `v.1` are not disjoint in `RegularOpenAlgebra P`. -/
theorem compat_nonzeroRegularOpen_iff {u v : NonzeroRegularOpen P} :
    Compat u v ↔ ¬ Disjoint u.val v.val := by
  rw [compat_nonzeroRegularOpen_iff_inf_ne_bot, disjoint_iff]

/-- A subset `U ⊆ NonzeroRegularOpen P` is a forcing antichain if and only if its underlying
elements in `RegularOpenAlgebra P` are pairwise disjoint. -/
theorem isAntichain_compat_nonzeroRegularOpen_iff {U : Set (NonzeroRegularOpen P)} :
    IsAntichain (Compat (P := NonzeroRegularOpen P)) U ↔
      U.Pairwise (Disjoint on (Subtype.val : NonzeroRegularOpen P → RegularOpenAlgebra P)) := by
  rw [isAntichain_compat_iff]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun _ ↦ ?_
  rw [compat_nonzeroRegularOpen_iff, Classical.not_not]

/-- The canonical monotone map `e_P : P →o RegularOpenAlgebra P` sending each condition `p : P` to
the regularization `(LowerSet.Iic p)ᶜᶜ` of its principal open lower set. -/
def toRegularOpen : P →o RegularOpenAlgebra P :=
  Heyting.Regular.toRegular.comp ⟨LowerSet.Iic, fun _ _ h _ hq ↦ hq.trans h⟩

theorem toRegularOpen_def :
    toRegularOpen (P := P) =
      Heyting.Regular.toRegular.comp ⟨LowerSet.Iic, fun _ _ h _ hq ↦ hq.trans h⟩ :=
  rfl

/-- Evaluation of `toRegularOpen` as the regularization of `LowerSet.Iic p`. -/
theorem toRegularOpen_apply (p : P) :
    toRegularOpen p = Heyting.Regular.toRegular (LowerSet.Iic p) := rfl

/-- Underlying open lower set of `toRegularOpen p`. -/
theorem coe_toRegularOpen (p : P) :
    ((toRegularOpen p : RegularOpenAlgebra P) : LowerSet P) = (LowerSet.Iic p)ᶜᶜ := rfl

/-- A condition `q : P` belongs to the regular open set `toRegularOpen p` if and only if every
strengthening `r ≤ q` is compatible with `p`. -/
@[simp, grind =]
theorem mem_toRegularOpen_iff {p q : P} :
    q ∈ ((toRegularOpen p : RegularOpenAlgebra P) : LowerSet P) ↔ ∀ r ≤ q, Compat r p := by
  rw [coe_toRegularOpen, LowerSet.mem_compl_compl_iff, isDenseBelow_iff]
  refine ⟨fun h r hrq ↦ ?_, fun h r hrq ↦ ?_⟩
  · obtain ⟨s, hsr, hsp⟩ := h r hrq
    exact compat_iff.mpr ⟨s, hsr, LowerSet.mem_Iic_iff.mp hsp⟩
  · obtain ⟨s, hsr, hsp⟩ := compat_iff.mp (h r hrq)
    exact ⟨s, hsr, LowerSet.mem_Iic_iff.mpr hsp⟩

/-- Every condition `p : P` belongs to its own canonical regular open neighborhood
`toRegularOpen p`. -/
theorem self_mem_toRegularOpen (p : P) :
    p ∈ ((toRegularOpen p : RegularOpenAlgebra P) : LowerSet P) :=
  mem_toRegularOpen_iff.mpr fun _ hrp ↦ compat_of_le_right hrp

/-- For every condition `p : P`, `toRegularOpen p` is nonzero in `RegularOpenAlgebra P`. -/
@[simp]
theorem toRegularOpen_ne_bot (p : P) : toRegularOpen p ≠ ⊥ := by
  intro h
  have hp := self_mem_toRegularOpen p
  rw [h, Heyting.Regular.coe_bot] at hp
  exact LowerSet.notMem_bot hp

/-- When `P` has a greatest element `⊤`, `toRegularOpen ⊤ = ⊤`. -/
@[simp]
theorem toRegularOpen_top [OrderTop P] : toRegularOpen (⊤ : P) = ⊤ := by
  rw [toRegularOpen_apply, LowerSet.Iic_top, Heyting.Regular.toRegular_top]

/-- The canonical map from `P` into the poset `NonzeroRegularOpen P` of nonzero regular open
elements. -/
def toNonzeroRegularOpen (p : P) : NonzeroRegularOpen P := ⟨toRegularOpen p, toRegularOpen_ne_bot p⟩

theorem toNonzeroRegularOpen_def (p : P) :
    toNonzeroRegularOpen p = ⟨toRegularOpen p, toRegularOpen_ne_bot p⟩ := rfl

@[simp]
theorem coe_toNonzeroRegularOpen (p : P) :
    (toNonzeroRegularOpen p : RegularOpenAlgebra P) = toRegularOpen p := rfl

/-- `toNonzeroRegularOpen` is monotone. -/
theorem toNonzeroRegularOpen_mono : Monotone (toNonzeroRegularOpen (P := P)) :=
  fun _ _ h ↦ toRegularOpen.monotone h

/-- Whenever `P` is nonempty, `NonzeroRegularOpen P` is nonempty. -/
instance instNonemptyNonzeroRegularOpen [Nonempty P] : Nonempty (NonzeroRegularOpen P) :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨toNonzeroRegularOpen p⟩

/-- Galois adjunction characterization: `toRegularOpen p ≤ u` in `RegularOpenAlgebra P` if and only
if `p` belongs to `u`. -/
theorem toRegularOpen_le_iff_mem {p : P} {u : RegularOpenAlgebra P} :
    toRegularOpen p ≤ u ↔ p ∈ (u : LowerSet P) :=
  (Heyting.Regular.gi.gc (LowerSet.Iic p) u).trans LowerSet.Iic_le

/-- Order characterization of `toRegularOpen`: `toRegularOpen q ≤ toRegularOpen p` holds if and only
if every strengthening `r ≤ q` is compatible with `p`. -/
theorem toRegularOpen_le_iff {p q : P} :
    toRegularOpen q ≤ toRegularOpen p ↔ ∀ r ≤ q, Compat r p :=
  toRegularOpen_le_iff_mem.trans mem_toRegularOpen_iff

/-- Order characterization on `NonzeroRegularOpen P`. -/
theorem toNonzeroRegularOpen_le_iff {p q : P} :
    toNonzeroRegularOpen q ≤ toNonzeroRegularOpen p ↔ ∀ r ≤ q, Compat r p :=
  toRegularOpen_le_iff

/-- `toRegularOpen` induces the exact same preorder relation on `P` as the separative quotient
projection `toSeparativeQuotient`. -/
theorem toRegularOpen_le_iff_toSeparativeQuotient_le {p q : P} :
    toRegularOpen q ≤ toRegularOpen p ↔ toSeparativeQuotient q ≤ toSeparativeQuotient p := by
  rw [toRegularOpen_le_iff, toSeparativeQuotient_le_iff]

/-- Two conditions `p, q : P` have the same image in `RegularOpenAlgebra P` if and only if they are
compatibility-equivalent (`separativeSetoid P`). -/
theorem toRegularOpen_eq_iff_separativeSetoid {p q : P} :
    toRegularOpen p = toRegularOpen q ↔ (separativeSetoid P).r p q := by
  rw [le_antisymm_iff, toRegularOpen_le_iff, toRegularOpen_le_iff, separativeSetoid_rel_iff]
  refine ⟨fun ⟨hpq, hqp⟩ x ↦ ⟨fun hxp ↦ ?_, fun hxq ↦ ?_⟩,
    fun h ↦ ⟨fun r hrp ↦ (h r).mp (compat_of_le_right hrp),
      fun r hrq ↦ (h r).mpr (compat_of_le_right hrq)⟩⟩
  · obtain ⟨r, hrx, hrp⟩ := compat_iff.mp hxp
    exact (hpq r hrp).of_le_left hrx
  · obtain ⟨r, hrx, hrq⟩ := compat_iff.mp hxq
    exact (hqp r hrq).of_le_left hrx

/-- `toRegularOpen p` and `toRegularOpen q` are disjoint in `RegularOpenAlgebra P` if and only if
`p` and `q` are incompatible in `P`. -/
theorem disjoint_toRegularOpen_iff {p q : P} :
    Disjoint (toRegularOpen p) (toRegularOpen q) ↔ ¬ Compat p q := by
  rw [disjoint_iff, toRegularOpen_apply, toRegularOpen_apply, ← Heyting.Regular.toRegular_inf,
    Heyting.Regular.toRegular_eq_bot_iff, SetLike.ext_iff, compat_iff]
  simp only [LowerSet.mem_inf_iff, LowerSet.mem_Iic_iff, LowerSet.notMem_bot, iff_false, not_exists]

/-- Binary meet vanishing characterization: `toRegularOpen p ⊓ toRegularOpen q = ⊥` if and only if
`p` and `q` are incompatible. -/
theorem toRegularOpen_inf_eq_bot_iff {p q : P} :
    toRegularOpen p ⊓ toRegularOpen q = ⊥ ↔ ¬ Compat p q := by
  rw [← disjoint_iff, disjoint_toRegularOpen_iff]

/-- Compatibility reflection and preservation via Boolean meets:
`toRegularOpen p ⊓ toRegularOpen q ≠ ⊥` if and only if `Compat p q`. -/
theorem toRegularOpen_inf_ne_bot_iff {p q : P} :
    toRegularOpen p ⊓ toRegularOpen q ≠ ⊥ ↔ Compat p q := by
  rw [Ne, toRegularOpen_inf_eq_bot_iff, Classical.not_not]

/-- `toNonzeroRegularOpen` preserves and reflects compatibility of forcing conditions. -/
@[simp]
theorem compat_toNonzeroRegularOpen_iff {p q : P} :
    Compat (toNonzeroRegularOpen p) (toNonzeroRegularOpen q) ↔ Compat p q := by
  rw [compat_nonzeroRegularOpen_iff_inf_ne_bot, coe_toNonzeroRegularOpen, coe_toNonzeroRegularOpen,
    toRegularOpen_inf_ne_bot_iff]

/-! ### Dense embedding and canonical supremum representation -/

/-- **Dense Embedding Property**: every nonzero element `u ≠ ⊥` of `RegularOpenAlgebra P` lies above
`toRegularOpen p` for some condition `p : P`. -/
theorem exists_toRegularOpen_le {u : RegularOpenAlgebra P} (hu : u ≠ ⊥) :
    ∃ p : P, toRegularOpen p ≤ u := by
  have hne : ((u : LowerSet P) : Set P).Nonempty := by
    rw [LowerSet.coe_nonempty]
    exact fun h ↦ hu (Heyting.Regular.coe_injective h)
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, toRegularOpen_le_iff_mem.mpr hp⟩

/-- Every element of `NonzeroRegularOpen P` admits a strengthening in the image of
`toNonzeroRegularOpen` (`Set.range toNonzeroRegularOpen` is dense in `NonzeroRegularOpen P`). -/
theorem exists_toNonzeroRegularOpen_le (u : NonzeroRegularOpen P) :
    ∃ p : P, toNonzeroRegularOpen p ≤ u :=
  exists_toRegularOpen_le u.property

/-- Every element `u : RegularOpenAlgebra P` is the supremum in `RegularOpenAlgebra P` of
`toRegularOpen p` over all conditions `p ∈ u`. -/
theorem eq_biSup_toRegularOpen (u : RegularOpenAlgebra P) :
    u = ⨆ p ∈ ((u : LowerSet P) : Set P), toRegularOpen p := by
  have hU : (u : LowerSet P) = ⨆ p ∈ ((u : LowerSet P) : Set P), LowerSet.Iic p :=
    le_antisymm (fun p hp ↦ LowerSet.mem_iSup₂_iff.mpr ⟨p, hp, le_rfl⟩)
      (iSup₂_le fun p hp ↦ LowerSet.Iic_le.mpr hp)
  calc
    u = Heyting.Regular.toRegular (u : LowerSet P) := (Heyting.Regular.toRegular_coe u).symm
    _ = Heyting.Regular.toRegular (⨆ p ∈ ((u : LowerSet P) : Set P), LowerSet.Iic p) := by
      rw [← hU]
    _ = ⨆ p ∈ ((u : LowerSet P) : Set P), toRegularOpen p := by
      rw [Heyting.Regular.toRegular_iSup₂]
      rfl

/-! ### Separativity, predensity, and maximal antichains in `RegularOpenAlgebra P` -/

/-- Every principal open lower set `LowerSet.Iic p` in `P` is Heyting-regular if and only if `P` is
separative. -/
theorem forall_isRegular_Iic_iff_isSeparative :
    (∀ p : P, Heyting.IsRegular (LowerSet.Iic p)) ↔ IsSeparative P := by
  rw [isSeparative_iff]
  refine ⟨fun h p q hnot ↦ ?_, fun h p ↦ ?_⟩
  · have hq : q ∉ ((toRegularOpen p : RegularOpenAlgebra P) : LowerSet P) := by
      rw [coe_toRegularOpen, (h p).eq, LowerSet.mem_Iic_iff]
      exact hnot
    rw [mem_toRegularOpen_iff] at hq
    push Not at hq
    exact hq
  · rw [LowerSet.isRegular_iff]
    intro q hdense
    rw [LowerSet.mem_Iic_iff]
    by_contra hnot
    obtain ⟨r, hrq, hrp⟩ := h hnot
    obtain ⟨s, hsr, hsp⟩ := isDenseBelow_iff.mp hdense r hrq
    exact hrp (compat_iff.mpr ⟨s, hsr, LowerSet.mem_Iic_iff.mp hsp⟩)

/-- In a separative forcing preorder, every principal open lower set `LowerSet.Iic p` is already
regular. -/
theorem isRegular_Iic [IsSeparative P] (p : P) : Heyting.IsRegular (LowerSet.Iic p) :=
  forall_isRegular_Iic_iff_isSeparative.mpr ‹IsSeparative P› p

/-- In a separative forcing preorder, the underlying open lower set of `toRegularOpen p` is
`LowerSet.Iic p` itself. -/
theorem coe_toRegularOpen_of_isSeparative [IsSeparative P] (p : P) :
    ((toRegularOpen p : RegularOpenAlgebra P) : LowerSet P) = LowerSet.Iic p :=
  (isRegular_Iic p).eq

/-- The canonical map `toRegularOpen` reflects order (`toRegularOpen q ≤ toRegularOpen p → q ≤ p`
for all `p, q : P`) if and only if `P` is separative. -/
theorem forall_toRegularOpen_le_imp_iff_isSeparative :
    (∀ p q : P, toRegularOpen q ≤ toRegularOpen p → q ≤ p) ↔ IsSeparative P := by
  rw [isSeparative_iff]
  refine ⟨fun h p q hnot ↦ ?_, fun h p q hle ↦ ?_⟩
  · have hnle : ¬ toRegularOpen q ≤ toRegularOpen p := mt (h p q) hnot
    rw [toRegularOpen_le_iff] at hnle
    push Not at hnle
    exact hnle
  · have : IsSeparative P := ⟨h⟩
    exact le_iff_forall_compat.mpr (toRegularOpen_le_iff.mp hle)

/-- In a separative forcing preorder, `toRegularOpen` both preserves and reflects `≤`. -/
theorem toRegularOpen_le_toRegularOpen_iff [IsSeparative P] {p q : P} :
    toRegularOpen q ≤ toRegularOpen p ↔ q ≤ p :=
  toRegularOpen_le_iff.trans le_iff_forall_compat.symm

end RegularOpenAlgebra

section OrderEmbedding

/-- When `P` is a separative partial order, `toRegularOpen` is an order embedding of `P` into its
regular open complete Boolean algebra `RegularOpenAlgebra P`. -/
def toRegularOpenOrderEmbedding (P : Type*) [PartialOrder P] [IsSeparative P] :
    P ↪o RegularOpenAlgebra P :=
  OrderEmbedding.ofMapLEIff (toRegularOpen (P := P)) fun _ _ ↦ toRegularOpen_le_toRegularOpen_iff

theorem toRegularOpenOrderEmbedding_def (P : Type*) [PartialOrder P] [IsSeparative P] :
    toRegularOpenOrderEmbedding P =
      OrderEmbedding.ofMapLEIff (toRegularOpen (P := P))
        fun _ _ ↦ toRegularOpen_le_toRegularOpen_iff :=
  rfl

@[simp]
theorem toRegularOpenOrderEmbedding_apply {P : Type*} [PartialOrder P] [IsSeparative P] (p : P) :
    toRegularOpenOrderEmbedding P p = toRegularOpen p := rfl

@[simp]
theorem coe_toRegularOpenOrderEmbedding {P : Type*} [PartialOrder P] [IsSeparative P] :
    (toRegularOpenOrderEmbedding P : P → RegularOpenAlgebra P) = toRegularOpen := rfl

/-- When `P` is a separative partial order, `toNonzeroRegularOpen` is a dense order embedding of
`P` into `NonzeroRegularOpen P = RO(P) \ {⊥}`. -/
def toNonzeroRegularOpenOrderEmbedding (P : Type*) [PartialOrder P] [IsSeparative P] :
    P ↪o NonzeroRegularOpen P :=
  OrderEmbedding.ofMapLEIff (toNonzeroRegularOpen (P := P))
    fun _ _ ↦ toRegularOpen_le_toRegularOpen_iff

theorem toNonzeroRegularOpenOrderEmbedding_def (P : Type*) [PartialOrder P] [IsSeparative P] :
    toNonzeroRegularOpenOrderEmbedding P =
      OrderEmbedding.ofMapLEIff (toNonzeroRegularOpen (P := P))
        fun _ _ ↦ toRegularOpen_le_toRegularOpen_iff :=
  rfl

@[simp]
theorem toNonzeroRegularOpenOrderEmbedding_apply {P : Type*} [PartialOrder P] [IsSeparative P]
    (p : P) : toNonzeroRegularOpenOrderEmbedding P p = toNonzeroRegularOpen p := rfl

@[simp]
theorem coe_toNonzeroRegularOpenOrderEmbedding {P : Type*} [PartialOrder P] [IsSeparative P] :
    (toNonzeroRegularOpenOrderEmbedding P : P → NonzeroRegularOpen P) = toNonzeroRegularOpen := rfl

end OrderEmbedding

section PredenseAndMaxAntichain

variable {P : Type*} [Preorder P]

/-- For any subset `S ⊆ P`, the supremum `⨆ s ∈ S, toRegularOpen s` in `RegularOpenAlgebra P`
equals the regularization of `lowerClosure S`. -/
theorem biSup_toRegularOpen_eq_toRegular_lowerClosure (S : Set P) :
    (⨆ s ∈ S, toRegularOpen s) = Heyting.Regular.toRegular (lowerClosure S) := by
  rw [← LowerSet.iSup_Iic, Heyting.Regular.toRegular_iSup₂]
  rfl

/-- A subset `S ⊆ P` has Boolean supremum `(⨆ s ∈ S, toRegularOpen s) = ⊤` in
`RegularOpenAlgebra P` if and only if `S` is predense in `P`. -/
theorem biSup_toRegularOpen_eq_top_iff_isPredense {S : Set P} :
    (⨆ s ∈ S, toRegularOpen s) = ⊤ ↔ IsPredense S := by
  rw [biSup_toRegularOpen_eq_toRegular_lowerClosure, ← Heyting.Regular.coe_inj,
    Heyting.Regular.coe_toRegular, Heyting.Regular.coe_top, LowerSet.compl_compl_eq_top_iff,
    isPredense_iff_isDense_lowerClosure]

/-- Every dense subset `D ⊆ P` has supremum `(⨆ d ∈ D, toRegularOpen d) = ⊤` in
`RegularOpenAlgebra P`. -/
theorem biSup_toRegularOpen_eq_top_of_isDense {D : Set P} (hD : IsDense D) :
    (⨆ d ∈ D, toRegularOpen d) = ⊤ :=
  biSup_toRegularOpen_eq_top_iff_isPredense.mpr hD.isPredense

/-- A subset `A ⊆ P` is a forcing antichain if and only if `toRegularOpen` maps distinct elements of
`A` to disjoint elements of `RegularOpenAlgebra P`. -/
theorem isAntichain_compat_iff_pairwise_disjoint_toRegularOpen {A : Set P} :
    IsAntichain (Compat (P := P)) A ↔ A.Pairwise (Disjoint on toRegularOpen) := by
  rw [isAntichain_compat_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ forall_congr' fun _ ↦ ?_
  exact disjoint_toRegularOpen_iff.symm

/-- On any forcing antichain `A ⊆ P`, the canonical map `toRegularOpen` is injective. -/
theorem _root_.IsAntichain.injOn_toRegularOpen {A : Set P}
    (hA : IsAntichain (Compat (P := P)) A) :
    A.InjOn toRegularOpen := by
  intro a ha b hb heq
  by_contra hab
  have hdisj : Disjoint (toRegularOpen a) (toRegularOpen b) :=
    isAntichain_compat_iff_pairwise_disjoint_toRegularOpen.mp hA ha hb hab
  rw [← heq, disjoint_self] at hdisj
  exact toRegularOpen_ne_bot a hdisj

/-- **Partition-of-Unity Characterization of Maximal Antichains**: a subset `A ⊆ P` is a maximal
forcing antichain in `P` if and only if `toRegularOpen` is injective on `A` and
`(toRegularOpen a)_{a ∈ A}` is a pairwise disjoint family in `RegularOpenAlgebra P` with supremum
`⊤`. -/
theorem isMaxAntichain_compat_iff_partition_of_unity {A : Set P} :
    IsMaxAntichain (Compat (P := P)) A ↔
      A.InjOn toRegularOpen ∧
        A.Pairwise (Disjoint on toRegularOpen) ∧
        (⨆ a ∈ A, toRegularOpen a) = ⊤ := by
  rw [isMaxAntichain_compat_iff, biSup_toRegularOpen_eq_top_iff_isPredense]
  refine ⟨fun ⟨hA, hpre⟩ ↦
      ⟨hA.injOn_toRegularOpen,
        isAntichain_compat_iff_pairwise_disjoint_toRegularOpen.mp hA, hpre⟩,
    fun ⟨_, hdisj, hpre⟩ ↦
      ⟨isAntichain_compat_iff_pairwise_disjoint_toRegularOpen.mpr hdisj, hpre⟩⟩

/-- Set-image form of `isMaxAntichain_compat_iff_partition_of_unity`: `A ⊆ P` is a maximal forcing
antichain if and only if `toRegularOpen` is injective on `A` and the image `toRegularOpen '' A` is a
pairwise disjoint set of elements of `RegularOpenAlgebra P` with supremum `⊤`. -/
theorem isMaxAntichain_compat_iff_image_partition_of_unity {A : Set P} :
    IsMaxAntichain (Compat (P := P)) A ↔
      A.InjOn toRegularOpen ∧
        (toRegularOpen '' A).Pairwise Disjoint ∧
        sSup (toRegularOpen '' A) = ⊤ := by
  rw [isMaxAntichain_compat_iff_partition_of_unity, sSup_image]
  refine ⟨fun ⟨hinj, hdisj, hsup⟩ ↦ ⟨hinj, ?_, hsup⟩, fun ⟨hinj, hdisj, hsup⟩ ↦ ⟨hinj, ?_, hsup⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hdisj ha hb fun hab ↦ hne (congrArg toRegularOpen hab)
  · intro a ha b hb hab
    exact hdisj (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
      fun heq ↦ hab (hinj ha hb heq)

end PredenseAndMaxAntichain

/-! ### Concrete `[Nontrivial]` witnesses on `BinaryTreeCond` and `ℕ` -/

section Witnesses

/-- Nontriviality of the regular open Boolean completion `RegularOpenAlgebra BinaryTreeCond`. -/
theorem nontrivial_regularOpenAlgebra_binaryTreeCond :
    Nontrivial (RegularOpenAlgebra BinaryTreeCond) := inferInstance

/-- Nontriviality of `NonzeroRegularOpen BinaryTreeCond`, witnessed by the two incompatible bit-one
extensions `⟨[false]⟩` and `⟨[true]⟩`. -/
instance instNontrivialNonzeroRegularOpenBinaryTreeCond :
    Nontrivial (NonzeroRegularOpen BinaryTreeCond) where
  exists_pair_ne := ⟨toNonzeroRegularOpen ⟨[false]⟩, toNonzeroRegularOpen ⟨[true]⟩, fun h ↦ by
    have hinj := (toNonzeroRegularOpenOrderEmbedding BinaryTreeCond).injective h
    simp at hinj⟩

/-- The open lower set `{u : BinaryTreeCond | [false] <+: u.val ∨ [true] <+: u.val}` of nonempty
binary words, formed as the join `LowerSet.Iic ⟨[false]⟩ ⊔ LowerSet.Iic ⟨[true]⟩` in
`LowerSet BinaryTreeCond`. -/
def properBranchesLowerSet : LowerSet BinaryTreeCond :=
  LowerSet.Iic ⟨[false]⟩ ⊔ LowerSet.Iic ⟨[true]⟩

theorem properBranchesLowerSet_def :
    properBranchesLowerSet = LowerSet.Iic ⟨[false]⟩ ⊔ LowerSet.Iic ⟨[true]⟩ := rfl

@[simp]
theorem mem_properBranchesLowerSet_iff {u : BinaryTreeCond} :
    u ∈ properBranchesLowerSet ↔ [false] <+: u.val ∨ [true] <+: u.val := by
  rw [properBranchesLowerSet_def, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iic_iff,
    binaryTreeCond_le_iff, binaryTreeCond_le_iff]

/-- The root condition `⊤ = ⟨[]⟩` does not belong to `properBranchesLowerSet`. -/
theorem top_notMem_properBranchesLowerSet : (⊤ : BinaryTreeCond) ∉ properBranchesLowerSet := by
  simp

/-- `properBranchesLowerSet` is dense in `BinaryTreeCond`. -/
theorem isDense_properBranchesLowerSet :
    IsDense (properBranchesLowerSet : Set BinaryTreeCond) := by
  refine isDense_nonemptyWords_binaryTreeCond.mono fun u hu ↦ ?_
  rw [SetLike.mem_coe, mem_properBranchesLowerSet_iff]
  cases h : u.val with
  | nil => exact False.elim (hu h)
  | cons b xs =>
    cases b
    · exact Or.inl ⟨xs, rfl⟩
    · exact Or.inr ⟨xs, rfl⟩

/-- The double pseudocomplement of `properBranchesLowerSet` in `LowerSet BinaryTreeCond` is `⊤`
(hence regular), even though `properBranchesLowerSet` omits `⊤`. -/
theorem compl_compl_properBranchesLowerSet :
    properBranchesLowerSetᶜᶜ = ⊤ :=
  LowerSet.compl_compl_eq_top_iff.mpr isDense_properBranchesLowerSet

/-- Negative regularity witness on `LowerSet BinaryTreeCond`: `properBranchesLowerSet` is an open
lower set (indeed the unregularized join of two regular open lower sets) that is not
Heyting-regular. -/
theorem not_isRegular_properBranchesLowerSet :
    ¬ Heyting.IsRegular properBranchesLowerSet := by
  rw [LowerSet.isRegular_iff]
  intro h
  exact top_notMem_properBranchesLowerSet (h ⊤ (isDense_properBranchesLowerSet.isDenseBelow ⊤))

/-- Positive nontrivial regularity witness on `LowerSet BinaryTreeCond`: the principal open branch
`LowerSet.Iic ⟨[false]⟩` is Heyting-regular. -/
theorem isRegular_falseBranch_binaryTreeCond :
    Heyting.IsRegular (LowerSet.Iic (⟨[false]⟩ : BinaryTreeCond)) :=
  isRegular_Iic (⟨[false]⟩ : BinaryTreeCond)

/-- `toRegularOpen ⟨[false]⟩` lies strictly between `⊥` and `⊤` in
`RegularOpenAlgebra BinaryTreeCond`. -/
theorem bot_lt_and_lt_top_toRegularOpen_false_binaryTreeCond :
    ⊥ < toRegularOpen (⟨[false]⟩ : BinaryTreeCond) ∧
      toRegularOpen (⟨[false]⟩ : BinaryTreeCond) < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr (toRegularOpen_ne_bot _), lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  have hmem : (⊤ : BinaryTreeCond) ∈
      ((toRegularOpen (⟨[false]⟩ : BinaryTreeCond) : RegularOpenAlgebra BinaryTreeCond) :
        LowerSet BinaryTreeCond) := by
    rw [htop, Heyting.Regular.coe_top]
    exact LowerSet.mem_top
  rw [coe_toRegularOpen_of_isSeparative, LowerSet.mem_Iic_iff, binaryTreeCond_le_iff] at hmem
  simp at hmem

/-- In `RegularOpenAlgebra BinaryTreeCond`, the regularized Boolean join of the disjoint branches
`toRegularOpen ⟨[false]⟩` and `toRegularOpen ⟨[true]⟩` equals `⊤`. -/
theorem sup_toRegularOpen_false_true_binaryTreeCond :
    toRegularOpen (⟨[false]⟩ : BinaryTreeCond) ⊔ toRegularOpen ⟨[true]⟩ = ⊤ := by
  have hmax := (isMaxAntichain_compat_iff_partition_of_unity.mp
    isMaxAntichain_lengthOne_binaryTreeCond).2.2
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, iSup_or, iSup_sup_eq,
    iSup_iSup_eq_left] using hmax

/-- Negative injectivity witness on `ℕ`: because `(ℕ, ≤)` is not separative, `toRegularOpen` sends
every natural number to `⊤` and is therefore not injective. -/
theorem not_injective_toRegularOpen_nat :
    ¬ Function.Injective (toRegularOpen (P := ℕ)) := by
  intro hinj
  have h01 : toRegularOpen (0 : ℕ) = toRegularOpen (1 : ℕ) := by
    rw [toRegularOpen_eq_iff_separativeSetoid, separativeSetoid_rel_iff]
    exact fun x ↦ ⟨fun _ ↦ compat_iff.mpr ⟨0, Nat.zero_le x, Nat.zero_le 1⟩,
      fun _ ↦ compat_iff.mpr ⟨0, Nat.zero_le x, le_rfl⟩⟩
  exact Nat.zero_ne_one (hinj h01)

end Witnesses

end Forcing
