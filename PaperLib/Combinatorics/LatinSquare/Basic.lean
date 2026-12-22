module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Card

/-!
# Latin Squares, Quasigroup Divisions, Isotopisms, and Parastrophy

Foundational algebra and combinatorics of Latin rectangles, partial Latin squares, and bundled
Latin squares on arbitrary and finite carriers: unbundled array predicates (`IsLatinRectangle`,
`IsLatinSquare`, `IsPartialLatinSquare`, `PartialRefines`, `PartialExtends`), bundled
`LatinSquare α` with quasigroup divisions (`ldiv`, `rdiv`) and normalization (`IsReducedAt`),
finite criteria, group and product squares (`mul`, `add`, `sub`, `prod`), isotopisms and explicit
reduction (`Isotopism`, `Isotopic`, `reduceAt`, `divReduceAt`), strength-`2` orthogonal arrays
(`tripleSet`, `IsOrthogonalArray3`, `equivOrthogonalArray3`), and the `Equiv.Perm (Fin 3)`
parastrophy action (`parastrophy`, `instMulActionPermFinThree`).

## Main declarations

- `IsLatinRectangle`, `IsLatinSquare`, `IsPartialLatinSquare`, `PartialRefines`, `PartialExtends`,
  `isLatinSquare_iff_of_equiv`: unbundled Latin rectangles, squares, and partial extensions.
- `LatinSquare`, `LatinSquare.rowEquiv`, `LatinSquare.colEquiv`, `LatinSquare.ldiv`,
  `LatinSquare.rdiv`, `LatinSquare.IsReducedAt`, `LatinSquare.isLatinSquare_iff_isLatinRectangle`,
  `LatinSquare.isLatinSquare_iff_surjective`, `LatinSquare.ofIsLatinRectangle`.
- `LatinSquare.mul`, `LatinSquare.add`, `LatinSquare.sub`, `LatinSquare.prod`,
  `LatinSquare.ldiv_mul`, `LatinSquare.rdiv_mul`, `LatinSquare.isReducedAt_prod_iff`,
  `LatinSquare.transpose_add`: group and product constructions with division and reduction laws.
- `LatinSquare.Isotopism`, `LatinSquare.Isotopic`, `LatinSquare.isotopic_equivalence`,
  `LatinSquare.isotopicMap`, `LatinSquare.reduceAt`, `LatinSquare.divReduceAt`,
  `LatinSquare.exists_isotopic_isReducedAt`, `LatinSquare.transpose`.
- `LatinSquare.tripleSet`, `LatinSquare.IsOrthogonalArray3`, `LatinSquare.ofOrthogonalArray3`,
  `LatinSquare.equivOrthogonalArray3`, `LatinSquare.isLatinSquare_iff_isOrthogonalArray3`,
  `LatinSquare.parastrophy`, `LatinSquare.instMulActionPermFinThree`.

## References

* Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin, *A Combinatorial Model of Interference in
  Frequency Hopping Schemes*, arXiv:1508.02570 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Top-level array predicates -/

section ArrayPredicates

/-- An array `R : ι → α → β` is a Latin rectangle when every row `R i` is injective and every
column `fun i ↦ R i a` is injective. -/
def IsLatinRectangle {ι α β : Type*} (R : ι → α → β) : Prop :=
  (∀ i, Function.Injective (R i)) ∧ ∀ a, Function.Injective (fun i ↦ R i a)

/-- Characterization of `IsLatinRectangle` by injectivity of every row and every column. -/
@[simp, grind =]
lemma isLatinRectangle_iff {ι α β : Type*} {R : ι → α → β} :
    IsLatinRectangle R ↔
      (∀ i, Function.Injective (R i)) ∧ ∀ a, Function.Injective (fun i ↦ R i a) :=
  Iff.rfl

/-- Every row of a Latin rectangle is injective. -/
theorem IsLatinRectangle.row_injective {ι α β : Type*} {R : ι → α → β}
    (hR : IsLatinRectangle R) (i : ι) : Function.Injective (R i) :=
  hR.1 i

/-- Every column of a Latin rectangle is injective. -/
theorem IsLatinRectangle.col_injective {ι α β : Type*} {R : ι → α → β}
    (hR : IsLatinRectangle R) (a : α) : Function.Injective (fun i ↦ R i a) :=
  hR.2 a

/-- Reindexing or restricting the rows of a Latin rectangle along an injective map preserves the
Latin rectangle property. -/
theorem IsLatinRectangle.comp_injective {ι' ι α β : Type*} {R : ι → α → β}
    (hR : IsLatinRectangle R) {f : ι' → ι} (hf : Function.Injective f) :
    IsLatinRectangle (R ∘ f) :=
  ⟨fun i ↦ hR.1 (f i), fun a ↦ (hR.2 a).comp hf⟩

/-- A binary table `L : α → α → α` is a Latin square when every row `L i` and every column
`fun i ↦ L i j` is a bijection on `α`. -/
def IsLatinSquare {α : Type*} (L : α → α → α) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i ↦ L i j)

/-- Characterization of `IsLatinSquare` by bijectivity of every row and every column. -/
@[simp, grind =]
lemma isLatinSquare_iff {α : Type*} {L : α → α → α} :
    IsLatinSquare L ↔
      (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i ↦ L i j) :=
  Iff.rfl

/-- Every Latin square is a Latin rectangle. -/
theorem IsLatinSquare.isLatinRectangle {α : Type*} {L : α → α → α} (hL : IsLatinSquare L) :
    IsLatinRectangle L :=
  ⟨fun i ↦ (hL.1 i).injective, fun j ↦ (hL.2 j).injective⟩

/-- A partial table `P : α → β → Option γ` is a partial Latin square when no filled symbol occurs
twice in the same row or twice in the same column. -/
def IsPartialLatinSquare {α β γ : Type*} (P : α → β → Option γ) : Prop :=
  (∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂) ∧
    ∀ c r₁ r₂ s, P r₁ c = some s → P r₂ c = some s → r₁ = r₂

/-- Characterization of `IsPartialLatinSquare` by row and column uniqueness of filled entries. -/
@[simp, grind =]
lemma isPartialLatinSquare_iff {α β γ : Type*} {P : α → β → Option γ} :
    IsPartialLatinSquare P ↔
      (∀ r c₁ c₂ s, P r c₁ = some s → P r c₂ = some s → c₁ = c₂) ∧
        ∀ c r₁ r₂ s, P r₁ c = some s → P r₂ c = some s → r₁ = r₂ :=
  Iff.rfl

/-- A partial table `P'` extends (refines) `P` when every filled cell of `P` has the same value in
`P'`. -/
def PartialRefines {α β γ : Type*} (P P' : α → β → Option γ) : Prop :=
  ∀ r c s, P r c = some s → P' r c = some s

/-- Characterization of `PartialRefines P P'` by agreement on every filled cell of `P`. -/
@[simp, grind =] lemma partialRefines_iff {α β γ : Type*} {P P' : α → β → Option γ} :
    PartialRefines P P' ↔ ∀ r c s, P r c = some s → P' r c = some s := Iff.rfl

/-- Partial-to-partial extension `PartialRefines` is reflexive. -/
theorem PartialRefines.refl {α β γ : Type*} (P : α → β → Option γ) : PartialRefines P P :=
  fun _ _ _ h ↦ h

/-- Partial-to-partial extension `PartialRefines` is transitive. -/
theorem PartialRefines.trans {α β γ : Type*} {P₁ P₂ P₃ : α → β → Option γ}
    (h₁₂ : PartialRefines P₁ P₂) (h₂₃ : PartialRefines P₂ P₃) : PartialRefines P₁ P₃ :=
  fun r c s h ↦ h₂₃ r c s (h₁₂ r c s h)

/-- A total array `L : α → β → γ` extends a partial table `P : α → β → Option γ` when `L` agrees
with `P` on every filled cell. -/
def PartialExtends {α β γ : Type*} (P : α → β → Option γ) (L : α → β → γ) : Prop :=
  ∀ r c s, P r c = some s → L r c = s

/-- Characterization of `PartialExtends P L` by agreement on every filled cell of `P`. -/
@[simp, grind =] lemma partialExtends_iff {α β γ : Type*} {P : α → β → Option γ} {L : α → β → γ} :
    PartialExtends P L ↔ ∀ r c s, P r c = some s → L r c = s := Iff.rfl

/-- If `P'` extends `P` and a total array `L` extends `P'`, then `L` extends `P`. -/
theorem PartialRefines.partialExtends {α β γ : Type*} {P P' : α → β → Option γ} {L : α → β → γ}
    (hPP' : PartialRefines P P') (hL : PartialExtends P' L) : PartialExtends P L :=
  fun r c s h ↦ hL r c s (hPP' r c s h)

/-- The empty `Option`-valued table with no filled cells is a partial Latin square. -/
theorem isPartialLatinSquare_none {α β γ : Type*} :
    IsPartialLatinSquare (fun (_ : α) (_ : β) ↦ (none : Option γ)) :=
  ⟨fun _ _ _ _ h _ ↦ (nomatch h), fun _ _ _ _ h _ ↦ (nomatch h)⟩

/-- Any single-cell partial array supported on `{(a₀, b₀)}` is a partial Latin square. -/
theorem isPartialLatinSquare_single {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) (s₀ : γ) :
    IsPartialLatinSquare (fun a b ↦ if a = a₀ ∧ b = b₀ then some s₀ else none) := by
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩ <;> dsimp only at h₁ h₂ <;>
    split_ifs at h₁ h₂ with hc₁ hc₂
  exacts [hc₁.2.trans hc₂.2.symm, hc₁.1.trans hc₂.1.symm]

/-- Every total array extends the empty `Option`-valued table. -/
theorem partialExtends_none {α β γ : Type*} (L : α → β → γ) :
    PartialExtends (fun _ _ ↦ none) L := fun _ _ _ h ↦ nomatch h

/-- Viewing a Latin rectangle as a completely filled `Option`-valued table yields a partial Latin
square. -/
theorem IsLatinRectangle.isPartialLatinSquare_some {ι α β : Type*} {R : ι → α → β}
    (hR : IsLatinRectangle R) : IsPartialLatinSquare (fun i a ↦ some (R i a)) :=
  ⟨fun r _ _ _ h₁ h₂ ↦ hR.1 r ((Option.some.inj h₁).trans (Option.some.inj h₂).symm),
    fun c _ _ _ h₁ h₂ ↦ hR.2 c ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)⟩

private theorem IsLatinSquare.of_equiv {α β : Type*} {L₁ : α → α → α} {L₂ : β → β → β}
    (σR σC σS : α ≃ β) (hmap : ∀ i j, σS (L₁ i j) = L₂ (σR i) (σC j)) (hL : IsLatinSquare L₁) :
    IsLatinSquare L₂ := by
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hcomp : L₂ u = σS ∘ L₁ (σR.symm u) ∘ σC.symm := by
      ext v; simpa using (hmap (σR.symm u) (σC.symm v)).symm
    rw [hcomp]; exact σS.bijective.comp ((hL.1 _).comp σC.symm.bijective)
  · have hcomp : (fun u ↦ L₂ u v) = σS ∘ (fun i ↦ L₁ i (σC.symm v)) ∘ σR.symm := by
      ext u; simpa using (hmap (σR.symm u) (σC.symm v)).symm
    rw [hcomp]; exact σS.bijective.comp ((hL.2 _).comp σR.symm.bijective)

/-- If two binary arrays `L₁ : α → α → α` and `L₂ : β → β → β` are intertwined by a triple of
bijections `(σR, σC, σS)`, then `L₁` is a Latin square if and only if `L₂` is a Latin square. -/
theorem isLatinSquare_iff_of_equiv {α β : Type*} {L₁ : α → α → α} {L₂ : β → β → β}
    (σR σC σS : α ≃ β) (hmap : ∀ i j, σS (L₁ i j) = L₂ (σR i) (σC j)) :
    IsLatinSquare L₁ ↔ IsLatinSquare L₂ :=
  ⟨IsLatinSquare.of_equiv σR σC σS hmap, IsLatinSquare.of_equiv σR.symm σC.symm σS.symm fun u v ↦ by
    rw [Equiv.symm_apply_eq, hmap, σR.apply_symm_apply, σC.apply_symm_apply]⟩

end ArrayPredicates

/-! ### Bundled `LatinSquare` -/

/-- A bundled Latin square on a carrier `α`, equivalently a quasigroup multiplication table on `α`
whose rows and columns are all bijections. -/
structure LatinSquare (α : Type*) where
  /-- The underlying binary table `α → α → α`. -/
  toFun : α → α → α
  /-- Every row `j ↦ toFun i j` is a bijection on `α`. -/
  row_bijective : ∀ i : α, Function.Bijective (toFun i)
  /-- Every column `i ↦ toFun i j` is a bijection on `α`. -/
  col_bijective : ∀ j : α, Function.Bijective (fun i ↦ toFun i j)

namespace LatinSquare

section Basic

variable {α : Type*}

/-- Coercion of a bundled `LatinSquare α` to its underlying binary function `α → α → α`. -/
instance instCoeFun : CoeFun (LatinSquare α) (fun _ ↦ α → α → α) := ⟨LatinSquare.toFun⟩

/-- Two Latin squares are equal if and only if they agree at every row and column entry. -/
@[ext] lemma ext {L₁ L₂ : LatinSquare α} (h : ∀ i j, L₁ i j = L₂ i j) : L₁ = L₂ := by
  cases L₁; cases L₂; congr; ext i j; exact h i j

/-- Evaluating a bundled `LatinSquare` built from `f` returns `f i j`. -/
@[simp] lemma mk_apply (f : α → α → α) (hrow : ∀ i, Function.Bijective (f i))
    (hcol : ∀ j, Function.Bijective (fun i ↦ f i j)) (i j : α) :
    (⟨f, hrow, hcol⟩ : LatinSquare α) i j = f i j := rfl

/-- The underlying function of a bundled `LatinSquare` satisfies `IsLatinSquare`. -/
theorem isLatinSquare (L : LatinSquare α) : IsLatinSquare L :=
  ⟨L.row_bijective, L.col_bijective⟩

/-- The underlying function of a bundled `LatinSquare` satisfies `IsLatinRectangle`. -/
theorem isLatinRectangle (L : LatinSquare α) : IsLatinRectangle L :=
  L.isLatinSquare.isLatinRectangle

/-- Every row of a bundled `LatinSquare` is injective. -/
theorem row_injective (L : LatinSquare α) (i : α) : Function.Injective (L i) :=
  (L.row_bijective i).injective

/-- Every row of a bundled `LatinSquare` is surjective. -/
theorem row_surjective (L : LatinSquare α) (i : α) : Function.Surjective (L i) :=
  (L.row_bijective i).surjective

/-- Every column of a bundled `LatinSquare` is injective. -/
theorem col_injective (L : LatinSquare α) (j : α) : Function.Injective (fun i ↦ L i j) :=
  (L.col_bijective j).injective

/-- Every column of a bundled `LatinSquare` is surjective. -/
theorem col_surjective (L : LatinSquare α) (j : α) : Function.Surjective (fun i ↦ L i j) :=
  (L.col_bijective j).surjective

/-! ### Row and column permutations and quasigroup divisions -/

/-- The `i`-th row of `L` packaged as a permutation of `α`. -/
noncomputable def rowEquiv (L : LatinSquare α) (i : α) : Equiv.Perm α :=
  Equiv.ofBijective (L i) (L.row_bijective i)

/-- Definitional unfolding of `LatinSquare.rowEquiv`. -/
lemma rowEquiv_def (L : LatinSquare α) (i : α) :
    L.rowEquiv i = Equiv.ofBijective (L i) (L.row_bijective i) := rfl

/-- Evaluating `L.rowEquiv i` at `j` returns the entry `L i j`. -/
@[simp, grind =] lemma rowEquiv_apply (L : LatinSquare α) (i j : α) : L.rowEquiv i j = L i j := rfl

/-- The `j`-th column of `L` packaged as a permutation of `α`. -/
noncomputable def colEquiv (L : LatinSquare α) (j : α) : Equiv.Perm α :=
  Equiv.ofBijective (fun i ↦ L i j) (L.col_bijective j)

/-- Definitional unfolding of `LatinSquare.colEquiv`. -/
lemma colEquiv_def (L : LatinSquare α) (j : α) :
    L.colEquiv j = Equiv.ofBijective (fun i ↦ L i j) (L.col_bijective j) := rfl

/-- Evaluating `L.colEquiv j` at `i` returns the entry `L i j`. -/
@[simp, grind =] lemma colEquiv_apply (L : LatinSquare α) (j i : α) : L.colEquiv j i = L i j := rfl

/-- Left quasigroup division `i \ z`: the unique column `j` satisfying `L i j = z`. -/
noncomputable def ldiv (L : LatinSquare α) (i z : α) : α :=
  (L.rowEquiv i).symm z

/-- Definitional unfolding of `LatinSquare.ldiv`. -/
lemma ldiv_def (L : LatinSquare α) (i z : α) : L.ldiv i z = (L.rowEquiv i).symm z := rfl

/-- Right-inverse quasigroup cancellation law `L i (L.ldiv i z) = z` for left division. -/
@[simp, grind =] lemma apply_ldiv (L : LatinSquare α) (i z : α) : L i (L.ldiv i z) = z :=
  (L.rowEquiv i).apply_symm_apply z

/-- Left-inverse quasigroup cancellation law `L.ldiv i (L i j) = j` for left division. -/
@[simp, grind =] lemma ldiv_apply (L : LatinSquare α) (i j : α) : L.ldiv i (L i j) = j :=
  (L.rowEquiv i).symm_apply_apply j

/-- Left division `L.ldiv i z = j` holds if and only if `L i j = z`. -/
lemma ldiv_eq_iff {L : LatinSquare α} {i z j : α} : L.ldiv i z = j ↔ L i j = z :=
  ⟨fun h ↦ h ▸ L.apply_ldiv i z, fun h ↦ h ▸ L.ldiv_apply i j⟩

/-- Left division in a fixed row `i` is a bijection on `α`. -/
theorem ldiv_bijective (L : LatinSquare α) (i : α) : Function.Bijective (L.ldiv i) :=
  (L.rowEquiv i).symm.bijective

/-- Right quasigroup division `z / j`: the unique row `i` satisfying `L i j = z`. -/
noncomputable def rdiv (L : LatinSquare α) (z j : α) : α :=
  (L.colEquiv j).symm z

/-- Definitional unfolding of `LatinSquare.rdiv`. -/
lemma rdiv_def (L : LatinSquare α) (z j : α) : L.rdiv z j = (L.colEquiv j).symm z := rfl

/-- Right-inverse quasigroup cancellation law `L (L.rdiv z j) j = z` for right division. -/
@[simp, grind =] lemma apply_rdiv (L : LatinSquare α) (z j : α) : L (L.rdiv z j) j = z :=
  (L.colEquiv j).apply_symm_apply z

/-- Left-inverse quasigroup cancellation law `L.rdiv (L i j) j = i` for right division. -/
@[simp, grind =] lemma rdiv_apply (L : LatinSquare α) (i j : α) : L.rdiv (L i j) j = i :=
  (L.colEquiv j).symm_apply_apply i

/-- Right division `L.rdiv z j = i` holds if and only if `L i j = z`. -/
lemma rdiv_eq_iff {L : LatinSquare α} {z j i : α} : L.rdiv z j = i ↔ L i j = z :=
  ⟨fun h ↦ h ▸ L.apply_rdiv z j, fun h ↦ h ▸ L.rdiv_apply i j⟩

/-- Right division in a fixed column `j` is a bijection on `α`. -/
theorem rdiv_bijective (L : LatinSquare α) (j : α) : Function.Bijective (fun z ↦ L.rdiv z j) :=
  (L.colEquiv j).symm.bijective

/-! ### Reduced (normalized) Latin squares -/

/-- A Latin square `L` is reduced (or normalized) at `e : α` when `e` acts as a two-sided identity
for the table `L`, i.e., row `e` and column `e` are both the identity map on `α`. -/
def IsReducedAt (L : LatinSquare α) (e : α) : Prop :=
  (∀ j, L e j = j) ∧ ∀ i, L i e = i

/-- Characterization of `L.IsReducedAt e` by identity laws on row `e` and column `e`. -/
@[simp, grind =] lemma isReducedAt_iff {L : LatinSquare α} {e : α} :
    L.IsReducedAt e ↔ (∀ j, L e j = j) ∧ ∀ i, L i e = i := Iff.rfl

/-! ### Finite injectivity and surjectivity criteria -/

/-- On a finite carrier `α`, a square table `L : α → α → α` is a Latin square if and only if its
rows and columns are injective (`IsLatinRectangle L`). -/
theorem isLatinSquare_iff_isLatinRectangle [Finite α] {L : α → α → α} :
    IsLatinSquare L ↔ IsLatinRectangle L := by
  simp [Finite.injective_iff_bijective]

/-- On a finite carrier `α`, a square table `L : α → α → α` is a Latin square if and only if every
row and every column is surjective. -/
theorem isLatinSquare_iff_surjective [Finite α] {L : α → α → α} :
    IsLatinSquare L ↔
      (∀ i, Function.Surjective (L i)) ∧ ∀ j, Function.Surjective (fun i ↦ L i j) := by
  simp [Finite.surjective_iff_bijective]

/-- Bundle a square `IsLatinRectangle` on a finite carrier `α` as a `LatinSquare α`. -/
def ofIsLatinRectangle [Finite α] {L : α → α → α} (h : IsLatinRectangle L) : LatinSquare α :=
  ⟨L, (isLatinSquare_iff_isLatinRectangle.mpr h).1, (isLatinSquare_iff_isLatinRectangle.mpr h).2⟩

/-- Definitional unfolding of `LatinSquare.ofIsLatinRectangle`. -/
lemma ofIsLatinRectangle_def [Finite α] {L : α → α → α} (h : IsLatinRectangle L) :
    ofIsLatinRectangle h = ⟨L, (isLatinSquare_iff_isLatinRectangle.mpr h).1,
      (isLatinSquare_iff_isLatinRectangle.mpr h).2⟩ := rfl

/-- Evaluating `ofIsLatinRectangle h` at `(i, j)` returns `L i j`. -/
@[simp, grind =] lemma ofIsLatinRectangle_apply [Finite α] {L : α → α → α} (h : IsLatinRectangle L)
    (i j : α) : ofIsLatinRectangle h i j = L i j := rfl

end Basic

/-! ### Algebraic and direct-product constructions -/

section Constructions

/-- The Cayley multiplication table of a group `G` as a Latin square on `G`. -/
def mul (G : Type*) [Group G] : LatinSquare G :=
  ⟨(· * ·), fun x ↦ (Equiv.mulLeft x).bijective, fun y ↦ (Equiv.mulRight y).bijective⟩

/-- Definitional unfolding of `LatinSquare.mul`. -/
lemma mul_def (G : Type*) [Group G] : LatinSquare.mul G =
    ⟨(· * ·), fun x ↦ (Equiv.mulLeft x).bijective, fun y ↦ (Equiv.mulRight y).bijective⟩ := rfl

/-- Evaluating `LatinSquare.mul G` at `(x, y)` returns `x * y`. -/
@[simp, grind =] lemma mul_apply {G : Type*} [Group G] (x y : G) :
    LatinSquare.mul G x y = x * y := rfl

/-- The group multiplication Latin square `LatinSquare.mul G` is reduced at `1`. -/
theorem isReducedAt_one_mul {G : Type*} [Group G] : (LatinSquare.mul G).IsReducedAt 1 :=
  ⟨one_mul, mul_one⟩

/-- Left quasigroup division in `LatinSquare.mul G` equals `x⁻¹ * z`. -/
@[simp, grind =] theorem ldiv_mul {G : Type*} [Group G] (x z : G) :
    (LatinSquare.mul G).ldiv x z = x⁻¹ * z := ldiv_eq_iff.mpr (mul_inv_cancel_left x z)

/-- Right quasigroup division in `LatinSquare.mul G` equals `z * y⁻¹`. -/
@[simp, grind =] theorem rdiv_mul {G : Type*} [Group G] (z y : G) :
    (LatinSquare.mul G).rdiv z y = z * y⁻¹ := rdiv_eq_iff.mpr (inv_mul_cancel_right z y)

/-- The addition table of an additive group `A` as a Latin square on `A`. -/
def add (A : Type*) [AddGroup A] : LatinSquare A :=
  ⟨(· + ·), fun x ↦ (Equiv.addLeft x).bijective, fun y ↦ (Equiv.addRight y).bijective⟩

/-- Definitional unfolding of `LatinSquare.add`. -/
lemma add_def (A : Type*) [AddGroup A] : LatinSquare.add A =
    ⟨(· + ·), fun x ↦ (Equiv.addLeft x).bijective, fun y ↦ (Equiv.addRight y).bijective⟩ := rfl

/-- Evaluating `LatinSquare.add A` at `(x, y)` returns `x + y`. -/
@[simp, grind =] lemma add_apply {A : Type*} [AddGroup A] (x y : A) :
    LatinSquare.add A x y = x + y := rfl

/-- The group addition Latin square `LatinSquare.add A` is reduced at `0`. -/
theorem isReducedAt_zero_add {A : Type*} [AddGroup A] : (LatinSquare.add A).IsReducedAt 0 :=
  ⟨zero_add, add_zero⟩

/-- Left quasigroup division in `LatinSquare.add A` equals `-x + z`. -/
@[simp, grind =] theorem ldiv_add {A : Type*} [AddGroup A] (x z : A) :
    (LatinSquare.add A).ldiv x z = -x + z := ldiv_eq_iff.mpr (add_neg_cancel_left x z)

/-- Right quasigroup division in `LatinSquare.add A` equals `z - y`. -/
@[simp, grind =] theorem rdiv_add {A : Type*} [AddGroup A] (z y : A) :
    (LatinSquare.add A).rdiv z y = z - y := rdiv_eq_iff.mpr (sub_add_cancel z y)

/-- The subtraction table `(x, y) ↦ x - y` of an additive group `A` as a Latin square on `A`. -/
def sub (A : Type*) [AddGroup A] : LatinSquare A :=
  ⟨(· - ·), fun x ↦ (Equiv.subLeft x).bijective, fun y ↦ (Equiv.subRight y).bijective⟩

/-- Definitional unfolding of `LatinSquare.sub`. -/
lemma sub_def (A : Type*) [AddGroup A] : LatinSquare.sub A =
    ⟨(· - ·), fun x ↦ (Equiv.subLeft x).bijective, fun y ↦ (Equiv.subRight y).bijective⟩ := rfl

/-- Evaluating `LatinSquare.sub A` at `(x, y)` returns `x - y`. -/
@[simp, grind =] lemma sub_apply {A : Type*} [AddGroup A] (x y : A) :
    LatinSquare.sub A x y = x - y := rfl

/-- Direct (Kronecker) product of two Latin squares `L₁` on `α` and `L₂` on `β`. -/
def prod {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) : LatinSquare (α × β) :=
  ⟨fun p q ↦ (L₁ p.1 q.1, L₂ p.2 q.2),
    fun p ↦ (L₁.row_bijective p.1).prodMap (L₂.row_bijective p.2),
    fun q ↦ (L₁.col_bijective q.1).prodMap (L₂.col_bijective q.2)⟩

/-- Definitional unfolding of `LatinSquare.prod`. -/
lemma prod_def {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) :
    L₁.prod L₂ =
      ⟨fun p q ↦ (L₁ p.1 q.1, L₂ p.2 q.2),
        fun p ↦ (L₁.row_bijective p.1).prodMap (L₂.row_bijective p.2),
        fun q ↦ (L₁.col_bijective q.1).prodMap (L₂.col_bijective q.2)⟩ := rfl

/-- Evaluating `L₁.prod L₂` at `(p, q)` returns `(L₁ p.1 q.1, L₂ p.2 q.2)`. -/
@[simp, grind =] lemma prod_apply {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β)
    (p q : α × β) : (L₁.prod L₂) p q = (L₁ p.1 q.1, L₂ p.2 q.2) := rfl

/-- If `L₁` is reduced at `e₁` and `L₂` is reduced at `e₂`, then `L₁.prod L₂` is reduced at
`(e₁, e₂)`. -/
theorem IsReducedAt.prod {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β} {e₁ : α} {e₂ : β}
    (h₁ : L₁.IsReducedAt e₁) (h₂ : L₂.IsReducedAt e₂) : (L₁.prod L₂).IsReducedAt (e₁, e₂) :=
  ⟨fun ⟨j₁, j₂⟩ ↦ Prod.ext (h₁.1 j₁) (h₂.1 j₂), fun ⟨i₁, i₂⟩ ↦ Prod.ext (h₁.2 i₁) (h₂.2 i₂)⟩

/-- `L₁.prod L₂` is reduced at `(e₁, e₂)` iff `L₁` is reduced at `e₁` and `L₂` at `e₂`. -/
theorem isReducedAt_prod_iff {α β : Type*} {L₁ : LatinSquare α}
    {L₂ : LatinSquare β} {e₁ : α} {e₂ : β} :
    (L₁.prod L₂).IsReducedAt (e₁, e₂) ↔ L₁.IsReducedAt e₁ ∧ L₂.IsReducedAt e₂ :=
  ⟨fun h ↦ ⟨⟨fun j ↦ congrArg Prod.fst (h.1 (j, e₂)), fun i ↦ congrArg Prod.fst (h.2 (i, e₂))⟩,
    ⟨fun j ↦ congrArg Prod.snd (h.1 (e₁, j)), fun i ↦ congrArg Prod.snd (h.2 (e₁, i))⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩

end Constructions

/-! ### Isotopisms, isotopic normalization, and transpose -/

section Isotopism

/-- An isotopism from `L₁ : LatinSquare α` to `L₂ : LatinSquare β` is a triple of bijections on
rows, columns, and symbols intertwining `L₁` and `L₂`. -/
@[ext]
structure Isotopism {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) where
  /-- Bijection between row indices. -/
  rowEquiv : α ≃ β
  /-- Bijection between column indices. -/
  colEquiv : α ≃ β
  /-- Bijection between symbol alphabets. -/
  symEquiv : α ≃ β
  /-- Compatibility of the symbol bijection with the row and column bijections. -/
  map_apply : ∀ i j : α, symEquiv (L₁ i j) = L₂ (rowEquiv i) (colEquiv j)

namespace Isotopism

/-- The identity isotopism of a Latin square `L`. -/
def refl {α : Type*} (L : LatinSquare α) : Isotopism L L :=
  ⟨Equiv.refl α, Equiv.refl α, Equiv.refl α, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `Isotopism.refl`. -/
lemma refl_def {α : Type*} (L : LatinSquare α) :
    Isotopism.refl L = ⟨Equiv.refl α, Equiv.refl α, Equiv.refl α, fun _ _ ↦ rfl⟩ := rfl

/-- The row bijection of `Isotopism.refl L` is the identity equivalence. -/
@[simp] lemma refl_rowEquiv {α : Type*} (L : LatinSquare α) :
    (Isotopism.refl L).rowEquiv = Equiv.refl α := rfl

/-- The column bijection of `Isotopism.refl L` is the identity equivalence. -/
@[simp] lemma refl_colEquiv {α : Type*} (L : LatinSquare α) :
    (Isotopism.refl L).colEquiv = Equiv.refl α := rfl

/-- The symbol bijection of `Isotopism.refl L` is the identity equivalence. -/
@[simp] lemma refl_symEquiv {α : Type*} (L : LatinSquare α) :
    (Isotopism.refl L).symEquiv = Equiv.refl α := rfl

/-- Inverse of an isotopism between Latin squares. -/
def symm {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : Isotopism L₂ L₁ where
  rowEquiv := φ.rowEquiv.symm
  colEquiv := φ.colEquiv.symm
  symEquiv := φ.symEquiv.symm
  map_apply i j := by
    rw [Equiv.symm_apply_eq, φ.map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Definitional unfolding of `Isotopism.symm`. -/
lemma symm_def {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) :
    φ.symm = ⟨φ.rowEquiv.symm, φ.colEquiv.symm, φ.symEquiv.symm, φ.symm.map_apply⟩ := rfl

/-- The row bijection of `φ.symm` is `φ.rowEquiv.symm`. -/
@[simp] lemma symm_rowEquiv {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : φ.symm.rowEquiv = φ.rowEquiv.symm := rfl

/-- The column bijection of `φ.symm` is `φ.colEquiv.symm`. -/
@[simp] lemma symm_colEquiv {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : φ.symm.colEquiv = φ.colEquiv.symm := rfl

/-- The symbol bijection of `φ.symm` is `φ.symEquiv.symm`. -/
@[simp] lemma symm_symEquiv {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : φ.symm.symEquiv = φ.symEquiv.symm := rfl

/-- Taking the inverse of an isotopism twice recovers the original isotopism. -/
@[simp] lemma symm_symm {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : φ.symm.symm = φ := rfl

/-- Composition of isotopisms in diagram order. -/
def trans {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β} {L₃ : LatinSquare γ}
    (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) : Isotopism L₁ L₃ :=
  ⟨φ.rowEquiv.trans ψ.rowEquiv, φ.colEquiv.trans ψ.colEquiv, φ.symEquiv.trans ψ.symEquiv,
    fun i j ↦ by simp [φ.map_apply, ψ.map_apply]⟩

/-- Definitional unfolding of `Isotopism.trans`. -/
lemma trans_def {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β} {L₃ : LatinSquare γ}
    (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) :
    φ.trans ψ =
      ⟨φ.rowEquiv.trans ψ.rowEquiv, φ.colEquiv.trans ψ.colEquiv, φ.symEquiv.trans ψ.symEquiv,
        (φ.trans ψ).map_apply⟩ := rfl

/-- The row bijection of `φ.trans ψ` is `φ.rowEquiv.trans ψ.rowEquiv`. -/
@[simp] lemma trans_rowEquiv {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    {L₃ : LatinSquare γ} (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) :
    (φ.trans ψ).rowEquiv = φ.rowEquiv.trans ψ.rowEquiv := rfl

/-- The column bijection of `φ.trans ψ` is `φ.colEquiv.trans ψ.colEquiv`. -/
@[simp] lemma trans_colEquiv {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    {L₃ : LatinSquare γ} (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) :
    (φ.trans ψ).colEquiv = φ.colEquiv.trans ψ.colEquiv := rfl

/-- The symbol bijection of `φ.trans ψ` is `φ.symEquiv.trans ψ.symEquiv`. -/
@[simp] lemma trans_symEquiv {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    {L₃ : LatinSquare γ} (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) :
    (φ.trans ψ).symEquiv = φ.symEquiv.trans ψ.symEquiv := rfl

end Isotopism

/-- Two Latin squares `L₁` and `L₂` are isotopic when there exists an isotopism between them. -/
def Isotopic {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) : Prop :=
  Nonempty (Isotopism L₁ L₂)

/-- Characterization of `L₁.Isotopic L₂` as nonemptiness of `Isotopism L₁ L₂`. -/
@[simp, grind =]
lemma isotopic_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β} :
    L₁.Isotopic L₂ ↔ Nonempty (Isotopism L₁ L₂) := Iff.rfl

/-- Isotopy of Latin squares is reflexive. -/
theorem Isotopic.refl {α : Type*} (L : LatinSquare α) : L.Isotopic L :=
  ⟨Isotopism.refl L⟩

/-- Isotopy of Latin squares is symmetric. -/
theorem Isotopic.symm {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (h : L₁.Isotopic L₂) : L₂.Isotopic L₁ :=
  h.map Isotopism.symm

/-- Isotopy of Latin squares is transitive. -/
theorem Isotopic.trans {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    {L₃ : LatinSquare γ} (h₁₂ : L₁.Isotopic L₂) (h₂₃ : L₂.Isotopic L₃) : L₁.Isotopic L₃ :=
  Nonempty.map2 Isotopism.trans h₁₂ h₂₃

/-- Isotopy is an equivalence relation on `LatinSquare α`. -/
theorem isotopic_equivalence (α : Type*) : Equivalence (Isotopic (α := α)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Pushforward of a Latin square `L` on `α` along row, column, and symbol permutations
`(σR, σC, σS)` of `α`, with `(i, j)`-entry `σS (L (σR.symm i) (σC.symm j))`. -/
def isotopicMap {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) : LatinSquare α where
  toFun i j := σS (L (σR.symm i) (σC.symm j))
  row_bijective i := σS.bijective.comp ((L.row_bijective (σR.symm i)).comp σC.symm.bijective)
  col_bijective j := σS.bijective.comp ((L.col_bijective (σC.symm j)).comp σR.symm.bijective)

/-- Definitional unfolding of `LatinSquare.isotopicMap`. -/
lemma isotopicMap_def {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    L.isotopicMap σR σC σS =
      ⟨fun i j ↦ σS (L (σR.symm i) (σC.symm j)),
        fun i ↦ σS.bijective.comp ((L.row_bijective (σR.symm i)).comp σC.symm.bijective),
        fun j ↦ σS.bijective.comp ((L.col_bijective (σC.symm j)).comp σR.symm.bijective)⟩ := rfl

/-- Evaluating `L.isotopicMap σR σC σS` at `(i, j)` returns `σS (L (σR.symm i) (σC.symm j))`. -/
@[simp, grind =] lemma isotopicMap_apply {α : Type*} (L : LatinSquare α)
    (σR σC σS : Equiv.Perm α) (i j : α) :
    (L.isotopicMap σR σC σS) i j = σS (L (σR.symm i) (σC.symm j)) := rfl

/-- Canonical isotopism `(σR, σC, σS)` from `L` to `L.isotopicMap σR σC σS`. -/
def isotopismIsotopicMap {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    Isotopism L (L.isotopicMap σR σC σS) := ⟨σR, σC, σS, fun _ _ ↦ by simp⟩

/-- Definitional unfolding of `LatinSquare.isotopismIsotopicMap`. -/
lemma isotopismIsotopicMap_def {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    L.isotopismIsotopicMap σR σC σS = ⟨σR, σC, σS, (L.isotopismIsotopicMap σR σC σS).map_apply⟩ :=
  rfl

/-- Every Latin square `L` is isotopic to `L.isotopicMap σR σC σS`. -/
theorem isotopic_isotopicMap {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    L.Isotopic (L.isotopicMap σR σC σS) := ⟨L.isotopismIsotopicMap σR σC σS⟩

/-- Explicit isotopic reduction $R_e(x, y) = e \backslash_L L((L(e, x)) /_L e, y)$ of `L` at `e`. -/
noncomputable def reduceAt {α : Type*} (L : LatinSquare α) (e : α) : LatinSquare α :=
  L.isotopicMap ((L.colEquiv e).trans (L.rowEquiv e).symm) (Equiv.refl α) (L.rowEquiv e).symm

/-- Definitional unfolding of `LatinSquare.reduceAt`. -/
lemma reduceAt_def {α : Type*} (L : LatinSquare α) (e : α) :
    L.reduceAt e = L.isotopicMap ((L.colEquiv e).trans (L.rowEquiv e).symm) (Equiv.refl α)
      (L.rowEquiv e).symm := rfl

/-- Evaluating `L.reduceAt e` at `(x, y)` returns `L.ldiv e (L (L.rdiv (L e x) e) y)`. -/
@[simp, grind =] lemma reduceAt_apply {α : Type*} (L : LatinSquare α) (e x y : α) :
    L.reduceAt e x y = L.ldiv e (L (L.rdiv (L e x) e) y) := rfl

/-- Canonical isotopism $(\rho_e^{-1} \circ \kappa_e, \mathrm{id}, \rho_e^{-1})$ from `L` to
`L.reduceAt e`. -/
noncomputable def isotopismReduceAt {α : Type*} (L : LatinSquare α) (e : α) :
    Isotopism L (L.reduceAt e) :=
  L.isotopismIsotopicMap ((L.colEquiv e).trans (L.rowEquiv e).symm) (Equiv.refl α)
    (L.rowEquiv e).symm

/-- `L.reduceAt e` is reduced at `e`. -/
theorem isReducedAt_reduceAt {α : Type*} (L : LatinSquare α) (e : α) :
    (L.reduceAt e).IsReducedAt e :=
  ⟨fun y ↦ by rw [reduceAt_apply, L.rdiv_apply, L.ldiv_apply],
    fun x ↦ by rw [reduceAt_apply, L.apply_rdiv, L.ldiv_apply]⟩

/-- Companion division-normalized square $L_e(x, y) = L(x /_L e, e \backslash_L y)$ isotopic to `L`
via $(\kappa_e, \rho_e, \mathrm{id})$ (and reduced at $L(e, e)$). -/
noncomputable def divReduceAt {α : Type*} (L : LatinSquare α) (e : α) : LatinSquare α :=
  L.isotopicMap (L.colEquiv e) (L.rowEquiv e) (Equiv.refl α)

/-- Definitional unfolding of `LatinSquare.divReduceAt`. -/
lemma divReduceAt_def {α : Type*} (L : LatinSquare α) (e : α) :
    L.divReduceAt e = L.isotopicMap (L.colEquiv e) (L.rowEquiv e) (Equiv.refl α) := rfl

/-- Evaluating `L.divReduceAt e` at `(x, y)` returns `L (L.rdiv x e) (L.ldiv e y)`. -/
@[simp, grind =] lemma divReduceAt_apply {α : Type*} (L : LatinSquare α) (e x y : α) :
    L.divReduceAt e x y = L (L.rdiv x e) (L.ldiv e y) := rfl

/-- Canonical isotopism $(\kappa_e, \rho_e, \mathrm{id})$ from `L` to `L.divReduceAt e`. -/
noncomputable def isotopismDivReduceAt {α : Type*} (L : LatinSquare α) (e : α) :
    Isotopism L (L.divReduceAt e) :=
  L.isotopismIsotopicMap (L.colEquiv e) (L.rowEquiv e) (Equiv.refl α)

/-- `L.divReduceAt e` is reduced at `L e e`. -/
theorem isReducedAt_divReduceAt {α : Type*} (L : LatinSquare α) (e : α) :
    (L.divReduceAt e).IsReducedAt (L e e) :=
  ⟨fun y ↦ by rw [divReduceAt_apply, L.rdiv_apply, L.apply_ldiv],
    fun x ↦ by rw [divReduceAt_apply, L.ldiv_apply, L.apply_rdiv]⟩

/-- Every Latin square `L` on `α` is isotopic to a Latin square on `α` reduced at `e : α`. -/
theorem exists_isotopic_isReducedAt {α : Type*} (L : LatinSquare α) (e : α) :
    ∃ L' : LatinSquare α, L.Isotopic L' ∧ L'.IsReducedAt e :=
  ⟨L.reduceAt e, ⟨L.isotopismReduceAt e⟩, L.isReducedAt_reduceAt e⟩

/-- The transpose (conjugate) of a Latin square `L`, exchanging row and column indices. -/
def transpose {α : Type*} (L : LatinSquare α) : LatinSquare α :=
  ⟨fun i j ↦ L j i, L.col_bijective, L.row_bijective⟩

/-- Definitional unfolding of `LatinSquare.transpose`. -/
lemma transpose_def {α : Type*} (L : LatinSquare α) :
    L.transpose = ⟨fun i j ↦ L j i, L.col_bijective, L.row_bijective⟩ := rfl

/-- Evaluating `L.transpose` at `(i, j)` returns `L j i`. -/
@[simp, grind =] lemma transpose_apply {α : Type*} (L : LatinSquare α) (i j : α) :
    L.transpose i j = L j i := rfl

/-- Transposing a Latin square twice recovers the original Latin square. -/
@[simp] lemma transpose_transpose {α : Type*} (L : LatinSquare α) : L.transpose.transpose = L := rfl

/-- Transposition of Latin squares is an involution. -/
theorem transpose_involutive {α : Type*} : Function.Involutive (transpose (α := α)) :=
  transpose_transpose

/-- The addition Latin square of an abelian group `A` is symmetric (`transpose = self`). -/
@[simp] theorem transpose_add {A : Type*} [AddCommGroup A] :
    (LatinSquare.add A).transpose = LatinSquare.add A := by
  ext x y; exact add_comm y x

end Isotopism

/-! ### Orthogonal-array triple set and `S_3`-parastrophy action -/

section Parastrophy

variable {α : Type*}

private lemma finThree_eq_iff {t s : Fin 3 → α} :
    t = s ↔ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext ⟨k, hk⟩; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private lemma vec_self_finThree (t : Fin 3 → α) : ![t 0, t 1, t 2] = t :=
  finThree_eq_iff.mpr ⟨rfl, rfl, rfl⟩

/-- The set of `(row, column, symbol)` triples `{t : Fin 3 → α | L (t 0) (t 1) = t 2}` of a Latin
square `L`. -/
def tripleSet (L : LatinSquare α) : Set (Fin 3 → α) :=
  {t | L (t 0) (t 1) = t 2}

/-- Definitional unfolding of `LatinSquare.tripleSet`. -/
lemma tripleSet_def (L : LatinSquare α) : L.tripleSet = {t | L (t 0) (t 1) = t 2} := rfl

/-- Membership of a triple `t` in `L.tripleSet` holds if and only if `L (t 0) (t 1) = t 2`. -/
@[grind =]
lemma mem_tripleSet_iff {L : LatinSquare α} {t : Fin 3 → α} :
    t ∈ L.tripleSet ↔ L (t 0) (t 1) = t 2 := Iff.rfl

/-- Two Latin squares have the same triple set if and only if they are equal. -/
theorem tripleSet_injective : Function.Injective (tripleSet (α := α)) := fun L₁ L₂ h ↦ by
  ext i j; have hm : ![i, j, L₁ i j] ∈ L₁.tripleSet := rfl; rw [h] at hm; exact hm.symm

/-- Equality of triple sets `L₁.tripleSet = L₂.tripleSet` is equivalent to `L₁ = L₂`. -/
@[simp] lemma tripleSet_inj {L₁ L₂ : LatinSquare α} : L₁.tripleSet = L₂.tripleSet ↔ L₁ = L₂ :=
  tripleSet_injective.eq_iff

/-- A subset `T ⊆ Fin 3 → α` is an orthogonal array of strength `2` on `3` coordinates when every
ordered pair of distinct coordinates `(i, j)` and every pair `(a, b) : α × α` determine a unique
triple `t ∈ T` with `t i = a` and `t j = b`. -/
def IsOrthogonalArray3 (T : Set (Fin 3 → α)) : Prop :=
  ∀ (i j : Fin 3), i ≠ j → ∀ a b : α, ∃! t : Fin 3 → α, t ∈ T ∧ t i = a ∧ t j = b

/-- Characterization of `IsOrthogonalArray3 T` by unique completion from any two distinct
coordinates. -/
@[simp, grind =]
lemma isOrthogonalArray3_iff {T : Set (Fin 3 → α)} :
    IsOrthogonalArray3 T ↔
      ∀ (i j : Fin 3), i ≠ j → ∀ a b : α, ∃! t : Fin 3 → α, t ∈ T ∧ t i = a ∧ t j = b :=
  Iff.rfl

private lemma existsUnique_eq_vec (v : Fin 3 → α) {P : (Fin 3 → α) → Prop}
    (h : ∀ t, P t ↔ t = v) : ∃! t, P t := by
  simp_rw [h]
  exact ⟨v, rfl, fun _ ht ↦ ht⟩

private lemma finThree_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, _⟩ => by omega

/-- The `(row, column, symbol)` triple set of any Latin square is an orthogonal array of strength
`2`. -/
theorem isOrthogonalArray3_tripleSet (L : LatinSquare α) : IsOrthogonalArray3 L.tripleSet := by
  refine finThree_forall ?_ ?_ ?_ <;> refine finThree_forall ?_ ?_ ?_ <;> intro hij a b
  · exact (hij rfl).elim
  · refine existsUnique_eq_vec ![a, b, L a b] fun t ↦ ?_
    rw [mem_tripleSet_iff, finThree_eq_iff]
    exact ⟨fun ⟨ht, h0, h1⟩ ↦ ⟨h0, h1, (h0 ▸ h1 ▸ ht).symm⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by simp [h0, h1, h2], h0, h1⟩⟩
  · refine existsUnique_eq_vec ![a, L.ldiv a b, b] fun t ↦ ?_
    rw [mem_tripleSet_iff, finThree_eq_iff]
    exact ⟨fun ⟨ht, h0, h2⟩ ↦ ⟨h0, (L.ldiv_eq_iff.mpr (h0 ▸ h2 ▸ ht)).symm, h2⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by simp [h0, h1, h2], h0, h2⟩⟩
  · refine existsUnique_eq_vec ![b, a, L b a] fun t ↦ ?_
    rw [mem_tripleSet_iff, finThree_eq_iff]
    exact ⟨fun ⟨ht, h1, h0⟩ ↦ ⟨h0, h1, (h0 ▸ h1 ▸ ht).symm⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by simp [h0, h1, h2], h1, h0⟩⟩
  · exact (hij rfl).elim
  · refine existsUnique_eq_vec ![L.rdiv b a, a, b] fun t ↦ ?_
    rw [mem_tripleSet_iff, finThree_eq_iff]
    exact ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨(L.rdiv_eq_iff.mpr (h1 ▸ h2 ▸ ht)).symm, h1, h2⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by simp [h0, h1, h2], h1, h2⟩⟩
  · refine existsUnique_eq_vec ![b, L.ldiv b a, a] fun t ↦ ?_
    rw [mem_tripleSet_iff, finThree_eq_iff]
    exact ⟨fun ⟨ht, h2, h0⟩ ↦ ⟨h0, (L.ldiv_eq_iff.mpr (h0 ▸ h2 ▸ ht)).symm, h2⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by simp [h0, h1, h2], h2, h0⟩⟩
  · refine existsUnique_eq_vec ![L.rdiv a b, b, a] fun t ↦ ?_
    rw [mem_tripleSet_iff, finThree_eq_iff]
    exact ⟨fun ⟨ht, h2, h1⟩ ↦ ⟨(L.rdiv_eq_iff.mpr (h1 ▸ h2 ▸ ht)).symm, h1, h2⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by simp [h0, h1, h2], h2, h1⟩⟩
  · exact (hij rfl).elim

private lemma choose_two_eq_iff {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T) (x y z : α) :
    (Classical.choose (hT 0 1 (by decide) x y).exists) 2 = z ↔ ![x, y, z] ∈ T := by
  have hex := (hT 0 1 (by decide) x y).exists
  have hspec : Classical.choose hex ∈ T ∧ Classical.choose hex 0 = x ∧
      Classical.choose hex 1 = y := Classical.choose_spec hex
  exact ⟨fun hz ↦ (finThree_eq_iff.mpr ⟨hspec.2.1.symm, hspec.2.2.symm, hz.symm⟩ :
      ![x, y, z] = Classical.choose hex) ▸ hspec.1,
    fun hm ↦ (congrFun ((hT 0 1 (by decide) x y).unique ⟨hm, rfl, rfl⟩ hspec) 2).symm⟩

/-- For an orthogonal array `T` of strength `2`, the induced row map
`y ↦ (Classical.choose (hT 0 1 _ x y).exists) 2` is bijective for every `x : α`. -/
theorem IsOrthogonalArray3.row_bijective {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T)
    (x : α) :
    Function.Bijective (fun y ↦ (Classical.choose (hT 0 1 (by decide) x y).exists) 2) := by
  rw [Function.bijective_iff_existsUnique]
  intro z
  obtain ⟨t, ⟨htT, ht0, ht2⟩, huniq⟩ := hT 0 2 (by decide) x z
  refine ⟨t 1, ?_, fun y hy ↦ ?_⟩
  · exact (choose_two_eq_iff hT x (t 1) z).mpr
      ((finThree_eq_iff.mpr ⟨ht0.symm, rfl, ht2.symm⟩ : ![x, t 1, z] = t) ▸ htT)
  · have hmem : ![x, y, z] ∈ T := (choose_two_eq_iff hT x y z).mp hy
    exact congrFun (huniq ![x, y, z] ⟨hmem, rfl, rfl⟩) 1

/-- For an orthogonal array `T` of strength `2`, the induced column map
`x ↦ (Classical.choose (hT 0 1 _ x y).exists) 2` is bijective for every `y : α`. -/
theorem IsOrthogonalArray3.col_bijective {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T)
    (y : α) :
    Function.Bijective (fun x ↦ (Classical.choose (hT 0 1 (by decide) x y).exists) 2) := by
  rw [Function.bijective_iff_existsUnique]
  intro z
  obtain ⟨t, ⟨htT, ht1, ht2⟩, huniq⟩ := hT 1 2 (by decide) y z
  refine ⟨t 0, ?_, fun x hx ↦ ?_⟩
  · exact (choose_two_eq_iff hT (t 0) y z).mpr
      ((finThree_eq_iff.mpr ⟨rfl, ht1.symm, ht2.symm⟩ : ![t 0, y, z] = t) ▸ htT)
  · have hmem : ![x, y, z] ∈ T := (choose_two_eq_iff hT x y z).mp hx
    exact congrFun (huniq ![x, y, z] ⟨hmem, rfl, rfl⟩) 0

/-- Construct a `LatinSquare α` from an orthogonal array `T : Set (Fin 3 → α)` of strength `2` by
sending `(x, y)` to the third coordinate of the unique triple `t ∈ T` with `t 0 = x` and
`t 1 = y`. -/
noncomputable def ofOrthogonalArray3 {T : Set (Fin 3 → α)}
    (hT : IsOrthogonalArray3 T) : LatinSquare α where
  toFun x y := (Classical.choose (hT 0 1 (by decide) x y).exists) 2
  row_bijective := hT.row_bijective
  col_bijective := hT.col_bijective

/-- Definitional unfolding of `LatinSquare.ofOrthogonalArray3`. -/
lemma ofOrthogonalArray3_def {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T) :
    ofOrthogonalArray3 hT =
      ⟨fun x y ↦ (Classical.choose (hT 0 1 (by decide) x y).exists) 2,
        hT.row_bijective, hT.col_bijective⟩ := rfl

/-- An entry `ofOrthogonalArray3 hT x y` equals `z` if and only if `![x, y, z] ∈ T`. -/
theorem ofOrthogonalArray3_apply_eq_iff {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T)
    (x y z : α) : ofOrthogonalArray3 hT x y = z ↔ ![x, y, z] ∈ T :=
  choose_two_eq_iff hT x y z

/-- `tripleSet` is a right inverse to `ofOrthogonalArray3`. -/
@[simp] theorem tripleSet_ofOrthogonalArray3 {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T) :
    (ofOrthogonalArray3 hT).tripleSet = T := by
  ext t; rw [mem_tripleSet_iff, ofOrthogonalArray3_apply_eq_iff, vec_self_finThree]

/-- `ofOrthogonalArray3` is a left inverse to `tripleSet`. -/
@[simp] theorem ofOrthogonalArray3_tripleSet (L : LatinSquare α) :
    ofOrthogonalArray3 L.isOrthogonalArray3_tripleSet = L := by
  rw [← tripleSet_inj, tripleSet_ofOrthogonalArray3]

/-- Canonical bijection `L ↦ L.tripleSet` between `LatinSquare α` and strength-`2` orthogonal
arrays `{T : Set (Fin 3 → α) // IsOrthogonalArray3 T}`. -/
noncomputable def equivOrthogonalArray3 :
    LatinSquare α ≃ {T : Set (Fin 3 → α) // IsOrthogonalArray3 T} where
  toFun L := ⟨L.tripleSet, L.isOrthogonalArray3_tripleSet⟩
  invFun T := ofOrthogonalArray3 T.property
  left_inv L := ofOrthogonalArray3_tripleSet L
  right_inv T := Subtype.ext (tripleSet_ofOrthogonalArray3 T.property)

/-- Definitional unfolding of `LatinSquare.equivOrthogonalArray3`. -/
lemma equivOrthogonalArray3_def :
    equivOrthogonalArray3 (α := α) =
      ⟨fun L ↦ ⟨L.tripleSet, L.isOrthogonalArray3_tripleSet⟩, fun T ↦ ofOrthogonalArray3 T.property,
        ofOrthogonalArray3_tripleSet,
          fun T ↦ Subtype.ext (tripleSet_ofOrthogonalArray3 T.property)⟩ := rfl

/-- Evaluating `equivOrthogonalArray3` on `L` returns its underlying `L.tripleSet`. -/
@[simp, grind =] lemma equivOrthogonalArray3_apply (L : LatinSquare α) :
    (equivOrthogonalArray3 L : Set (Fin 3 → α)) = L.tripleSet := rfl

/-- Evaluating `equivOrthogonalArray3.symm` on `T` returns `ofOrthogonalArray3 T.2`. -/
@[simp, grind =] lemma equivOrthogonalArray3_symm_apply
    (T : {T : Set (Fin 3 → α) // IsOrthogonalArray3 T}) :
    equivOrthogonalArray3.symm T = ofOrthogonalArray3 T.property := rfl

/-- Unbundled orthogonal-array characterization: `L : α → α → α` is a Latin square if and only if
`{t : Fin 3 → α | L (t 0) (t 1) = t 2}` satisfies `IsOrthogonalArray3`. -/
theorem isLatinSquare_iff_isOrthogonalArray3 {L : α → α → α} :
    IsLatinSquare L ↔ IsOrthogonalArray3 {t : Fin 3 → α | L (t 0) (t 1) = t 2} := by
  refine ⟨fun hL ↦ (⟨L, hL.1, hL.2⟩ : LatinSquare α).isOrthogonalArray3_tripleSet, fun hOA ↦ ?_⟩
  have heq : (ofOrthogonalArray3 hOA : α → α → α) = L := by
    ext x y; exact (ofOrthogonalArray3_apply_eq_iff hOA x y (L x y)).mpr rfl
  exact heq ▸ (ofOrthogonalArray3 hOA).isLatinSquare

/-- Permuting coordinates of a strength-`2` orthogonal array `T` by `π : Equiv.Perm (Fin 3)` via
`{t | (t ∘ π) ∈ T}` preserves `IsOrthogonalArray3`. -/
theorem IsOrthogonalArray3.preimage_comp_perm {T : Set (Fin 3 → α)} (hT : IsOrthogonalArray3 T)
    (π : Equiv.Perm (Fin 3)) : IsOrthogonalArray3 {t : Fin 3 → α | (t ∘ π) ∈ T} := by
  intro i j hij a b
  obtain ⟨s, ⟨hsT, hsi, hsj⟩, huniq⟩ :=
    hT (π.symm i) (π.symm j) (π.symm.injective.ne hij) a b
  refine ⟨s ∘ π.symm, ⟨?_, by simp [hsi], by simp [hsj]⟩, fun t ⟨htT, hti, htj⟩ ↦ ?_⟩
  · change ((s ∘ π.symm) ∘ π) ∈ T; simpa [Function.comp_def] using hsT
  · have hst : t ∘ π = s :=
      huniq (t ∘ π) ⟨htT, by simpa [Function.comp_def] using hti,
        by simpa [Function.comp_def] using htj⟩
    ext k; simpa [Function.comp_def] using congrFun hst (π.symm k)

/-- The `π`-parastrophic (conjugate) Latin square of `L` for `π : Equiv.Perm (Fin 3)`, constructed
as the Latin square whose triple set is `{t : Fin 3 → α | (t ∘ π) ∈ L.tripleSet}`. -/
noncomputable def parastrophy (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) : LatinSquare α :=
  ofOrthogonalArray3 (L.isOrthogonalArray3_tripleSet.preimage_comp_perm π)

/-- Definitional unfolding of `LatinSquare.parastrophy`. -/
lemma parastrophy_def (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) :
    parastrophy π L = ofOrthogonalArray3 (L.isOrthogonalArray3_tripleSet.preimage_comp_perm π) :=
  rfl

/-- The triple set of `parastrophy π L` is `{t | (t ∘ π) ∈ L.tripleSet}`. -/
theorem tripleSet_parastrophy (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) :
    (parastrophy π L).tripleSet = {t : Fin 3 → α | (t ∘ π) ∈ L.tripleSet} := by
  rw [parastrophy_def, tripleSet_ofOrthogonalArray3]

/-- Membership in `(parastrophy π L).tripleSet` holds iff `t ∘ π ∈ L.tripleSet`. -/
@[simp, grind =] lemma mem_tripleSet_parastrophy_iff {π : Equiv.Perm (Fin 3)}
    {L : LatinSquare α} {t : Fin 3 → α} :
    t ∈ (parastrophy π L).tripleSet ↔ (t ∘ π) ∈ L.tripleSet := by
  rw [tripleSet_parastrophy]; rfl

/-- An entry `parastrophy π L x y = z` holds if and only if `L` maps the `π 0` and `π 1`
coordinates of `![x, y, z]` to its `π 2` coordinate. -/
theorem parastrophy_apply_eq_iff (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) (x y z : α) :
    parastrophy π L x y = z ↔ L (![x, y, z] (π 0)) (![x, y, z] (π 1)) = ![x, y, z] (π 2) := by
  have hmem : parastrophy π L x y = z ↔ ![x, y, z] ∈ (parastrophy π L).tripleSet := Iff.rfl
  rw [hmem, mem_tripleSet_parastrophy_iff, mem_tripleSet_iff]; rfl

/-- The identity permutation in `Equiv.Perm (Fin 3)` acts trivially by parastrophy. -/
@[simp] theorem parastrophy_one (L : LatinSquare α) : parastrophy 1 L = L := by
  rw [← tripleSet_inj, tripleSet_parastrophy]; ext t; simp

/-- Parastrophy respects multiplication in `Equiv.Perm (Fin 3)`. -/
theorem parastrophy_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (L : LatinSquare α) :
    parastrophy (π₁ * π₂) L = parastrophy π₁ (parastrophy π₂ L) := by
  rw [← tripleSet_inj]; ext t
  rw [mem_tripleSet_parastrophy_iff, mem_tripleSet_parastrophy_iff, mem_tripleSet_parastrophy_iff]
  rfl

/-- Symmetric-group parastrophy action of `Equiv.Perm (Fin 3)` on `LatinSquare α`. -/
noncomputable instance instMulActionPermFinThree :
    MulAction (Equiv.Perm (Fin 3)) (LatinSquare α) where
  smul := parastrophy
  one_smul := parastrophy_one
  mul_smul := parastrophy_mul

/-- Definitional unfolding of the `Equiv.Perm (Fin 3)` scalar action on `LatinSquare α`. -/
lemma smul_def (π : Equiv.Perm (Fin 3)) (L : LatinSquare α) : π • L = parastrophy π L := rfl

/-- The transposition `(0 1)` acts on `LatinSquare α` as `transpose`. -/
@[simp] theorem parastrophy_swap_zero_one (L : LatinSquare α) :
    parastrophy (Equiv.swap 0 1) L = L.transpose := by
  ext x y; rw [parastrophy_apply_eq_iff]
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp [h2]

/-- The transposition `(1 2)` acts on `LatinSquare α` as left quasigroup division `ldiv`. -/
@[simp] theorem parastrophy_swap_one_two_apply (L : LatinSquare α) (i z : α) :
    parastrophy (Equiv.swap 1 2) L i z = L.ldiv i z := by
  rw [parastrophy_apply_eq_iff]
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp [h0]

/-- The transposition `(0 2)` acts on `LatinSquare α` as right quasigroup division `rdiv`. -/
@[simp] theorem parastrophy_swap_zero_two_apply (L : LatinSquare α) (z j : α) :
    parastrophy (Equiv.swap 0 2) L z j = L.rdiv z j := by
  rw [parastrophy_apply_eq_iff]
  have h1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp [h1]

end Parastrophy

/-! ### Non-vacuity and separation witnesses on `Fin 3` -/

section Witnesses

/-- The subtraction Latin square on `Fin 3` is non-symmetric: its transpose differs from itself at
`(0, 1)`. -/
theorem transpose_sub_finThree_ne :
    (LatinSquare.sub (Fin 3)).transpose ≠ LatinSquare.sub (Fin 3) := fun h ↦ by
  have h01 := congrFun (congrFun (congrArg LatinSquare.toFun h) 0) 1; revert h01; decide

/-- The type of Latin squares on `Fin 3` has at least two distinct elements. -/
instance instNontrivialFinThree : Nontrivial (LatinSquare (Fin 3)) :=
  ⟨⟨(LatinSquare.sub (Fin 3)).transpose, LatinSquare.sub (Fin 3), transpose_sub_finThree_ne⟩⟩

/-- Positive and negative witnesses for `IsLatinSquare` on `Fin 3`. -/
theorem exists_isLatinSquare_and_not_finThree :
    (∃ L : Fin 3 → Fin 3 → Fin 3, IsLatinSquare L) ∧
      ∃ L : Fin 3 → Fin 3 → Fin 3, ¬ IsLatinSquare L := by
  refine ⟨⟨LatinSquare.add (Fin 3), (LatinSquare.add (Fin 3)).isLatinSquare⟩,
    ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  exact Fin.zero_ne_one ((h.1 0).injective rfl)

/-- Positive and negative witnesses for `IsLatinRectangle` on `Fin 2 → Fin 3 → Fin 3`. -/
theorem exists_isLatinRectangle_and_not_finThree :
    (∃ R : Fin 2 → Fin 3 → Fin 3, IsLatinRectangle R) ∧
      ∃ R : Fin 2 → Fin 3 → Fin 3, ¬ IsLatinRectangle R := by
  refine ⟨⟨(LatinSquare.add (Fin 3) : Fin 3 → Fin 3 → Fin 3) ∘ Fin.castSucc,
      (LatinSquare.add (Fin 3)).isLatinRectangle.comp_injective (Fin.castSucc_injective 2)⟩,
    ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  exact Fin.zero_ne_one ((h.1 0) rfl)

/-- Positive (non-empty and non-total) and negative witnesses for `IsPartialLatinSquare` on
`Fin 3`. -/
theorem exists_isPartialLatinSquare_and_not_finThree :
    (∃ P : Fin 3 → Fin 3 → Option (Fin 3),
        P 0 0 = some 0 ∧ P 0 1 = none ∧ IsPartialLatinSquare P) ∧
      ∃ P : Fin 3 → Fin 3 → Option (Fin 3), ¬ IsPartialLatinSquare P :=
  ⟨⟨fun r c ↦ if r = 0 ∧ c = 0 then some 0 else none, by simp, by decide,
      isPartialLatinSquare_single 0 0 0⟩,
    ⟨fun _ _ ↦ some 0, fun h ↦ Fin.zero_ne_one (h.1 0 0 1 0 rfl rfl)⟩⟩

/-- Positive and negative witnesses for `IsReducedAt` at `0 : Fin 3`. -/
theorem exists_isReducedAt_and_not_finThree :
    (∃ L : LatinSquare (Fin 3), L.IsReducedAt 0) ∧
      ∃ L : LatinSquare (Fin 3), ¬ L.IsReducedAt 0 :=
  ⟨⟨LatinSquare.add (Fin 3), isReducedAt_zero_add⟩,
    ⟨LatinSquare.sub (Fin 3), fun h ↦ by have h1 := h.1 1; revert h1; decide⟩⟩

/-- Positive and negative witnesses for `IsOrthogonalArray3` on `Fin 3`. -/
theorem exists_isOrthogonalArray3_and_not_finThree :
    (∃ T : Set (Fin 3 → Fin 3), IsOrthogonalArray3 T) ∧
      ∃ T : Set (Fin 3 → Fin 3), ¬ IsOrthogonalArray3 T :=
  ⟨⟨(LatinSquare.add (Fin 3)).tripleSet, (LatinSquare.add (Fin 3)).isOrthogonalArray3_tripleSet⟩,
    ⟨∅, fun h ↦ let ⟨_, ⟨ht, _, _⟩, _⟩ := h 0 1 (by decide) 0 0; ht⟩⟩

end Witnesses

end LatinSquare
