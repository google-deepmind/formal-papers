module

public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.Minion
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Order.Ring.Rat

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Standard Polymorphism Minions, Horn-3-SAT, and Level-1 Relaxations

Fiberwise coordinate pushforwards (`PaperLib.FirstOrder.Language.vecPushforward`), the four
standard abstract minions $\mathscr{Q}_{\mathrm{conv}}$, $\mathscr{Z}_{\mathrm{aff}}$,
$\mathscr{M}_{\mathrm{BA}}$, and $\mathscr{M}_{\mathrm{Horn}}$
(`PaperLib.FirstOrder.Language.qconvMinion`, `PaperLib.FirstOrder.Language.zaffMinion`,
`PaperLib.FirstOrder.Language.baMinion`, `PaperLib.FirstOrder.Language.hornMinion`), the
isomorphism $\mathscr{M}_{\mathrm{Horn}} \cong \mathrm{Pol}(\mathbf{H}_3, \mathbf{H}_3)$ for
Boolean Horn-3-SAT (`PaperLib.FirstOrder.Language.hornMinionEquivPolymorphism`), and equivalences
between level-1 constraint satisfaction relaxations and minion tests over relational languages,
under standard Lean axioms.

## Main declarations

- `PaperLib.FirstOrder.Language.vecPushforward`,
  `PaperLib.FirstOrder.Language.vecPushforward_comp`,
  `PaperLib.FirstOrder.Language.sum_vecPushforward`,
  `PaperLib.FirstOrder.Language.vecPushforward_eq_zero_iff`.
- `PaperLib.FirstOrder.Language.QConvElem`, `PaperLib.FirstOrder.Language.qconvMinion`,
  `PaperLib.FirstOrder.Language.ZAffElem`, `PaperLib.FirstOrder.Language.zaffMinion`,
  `PaperLib.FirstOrder.Language.BAElem`, `PaperLib.FirstOrder.Language.baMinion`,
  `PaperLib.FirstOrder.Language.HornElem`, `PaperLib.FirstOrder.Language.hornMinion`.
- `PaperLib.FirstOrder.Language.Horn3SatRel`, `PaperLib.FirstOrder.Language.horn3SatLanguage`,
  `PaperLib.FirstOrder.Language.instStructureHorn3SatBool`,
  `PaperLib.FirstOrder.Language.isPCSPTemplate_horn3Sat`,
  `PaperLib.FirstOrder.Language.hornMinionEquivPolymorphism`.
- `PaperLib.FirstOrder.Language.ACSolution`, `PaperLib.FirstOrder.Language.AcceptsAC`,
  `PaperLib.FirstOrder.Language.BasicLinearSolution`, `PaperLib.FirstOrder.Language.AcceptsBLP`,
  `PaperLib.FirstOrder.Language.AcceptsBasicAIP`, `PaperLib.FirstOrder.Language.AcceptsBasicBA`,
  `PaperLib.FirstOrder.Language.acceptsAC_iff_minionTest_hornMinion`,
  `PaperLib.FirstOrder.Language.acceptsBLP_iff_minionTest_qconvMinion`,
  `PaperLib.FirstOrder.Language.acceptsBasicAIP_iff_minionTest_zaffMinion`,
  `PaperLib.FirstOrder.Language.acceptsBasicBA_iff_minionTest_baMinion`.

## References

* Lorenzo Ciardo, Stanislav Živný, *Hierarchies of Minion Tests for PCSPs through Tensors*,
  arXiv:2207.02277 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure

/-! ### 1. Coordinate Pushforward Along Finite Index Maps -/

section VecPushforward

/-- Coordinate pushforward of `v : Fin L → S` along `π : Fin L → Fin L'` by fiberwise summation. -/
def vecPushforward {S : Type*} [AddCommMonoid S] {L L' : ℕ}
    (π : Fin L → Fin L') (v : Fin L → S) : Fin L' → S :=
  fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), v j

/-- Definitional unfolding of `vecPushforward`. -/
theorem vecPushforward_def {S : Type*} [AddCommMonoid S] {L L' : ℕ}
    (π : Fin L → Fin L') (v : Fin L → S) :
    vecPushforward π v = fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), v j := by rfl

@[simp, grind =] theorem vecPushforward_apply {S : Type*} [AddCommMonoid S] {L L' : ℕ}
    (π : Fin L → Fin L') (v : Fin L → S) (i : Fin L') :
    vecPushforward π v i = ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), v j := by rfl

/-- Pushing forward along `_root_.id` leaves every tuple unchanged. -/
@[simp] theorem vecPushforward_id {S : Type*} [AddCommMonoid S] {L : ℕ} (v : Fin L → S) :
    vecPushforward (_root_.id : Fin L → Fin L) v = v := by
  funext i; rw [vecPushforward_apply, Finset.sum_filter]; simp

/-- Covariant functoriality: pushing forward along `σ ∘ π` factors through `π`. -/
theorem vecPushforward_comp {S : Type*} [AddCommMonoid S] {L L' L'' : ℕ}
    (σ : Fin L' → Fin L'') (π : Fin L → Fin L') (v : Fin L → S) :
    vecPushforward (σ ∘ π) v = vecPushforward σ (vecPushforward π v) := by
  funext k; simp only [vecPushforward_apply, Function.comp_apply]
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦ σ (π j) = k),
      π j ∈ Finset.univ.filter (fun i : Fin L' ↦ σ i = k) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  rw [← Finset.sum_fiberwise_of_maps_to hmaps v]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hπ; rw [hπ, hi]

/-- Coordinate pushforward preserves the total sum of entries. -/
theorem sum_vecPushforward {S : Type*} [AddCommMonoid S] {L L' : ℕ}
    (π : Fin L → Fin L') (v : Fin L → S) :
    ∑ i : Fin L', vecPushforward π v i = ∑ j : Fin L, v j :=
  Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (π j)) v

/-- Coordinate pushforward preserves entrywise nonnegativity. -/
theorem vecPushforward_nonneg {S : Type*} [AddCommMonoid S] [Preorder S] [IsOrderedAddMonoid S]
    {L L' : ℕ} {π : Fin L → Fin L'} {v : Fin L → S} (hv : ∀ j, 0 ≤ v j) (i : Fin L') :
    0 ≤ vecPushforward π v i := Finset.sum_nonneg fun j _ ↦ hv j

/-- For nonnegative `v`, `vecPushforward π v i = 0` iff `v` vanishes on `{j | π j = i}`. -/
theorem vecPushforward_eq_zero_iff {S : Type*} [AddCommMonoid S] [PartialOrder S]
    [IsOrderedAddMonoid S] {L L' : ℕ} {π : Fin L → Fin L'} {v : Fin L → S}
    (hv : ∀ j, 0 ≤ v j) (i : Fin L') :
    vecPushforward π v i = 0 ↔ ∀ j, π j = i → v j = 0 := by
  rw [vecPushforward_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hv j)]; simp

end VecPushforward

/-! ### 2. Standard Abstract Minions -/

section StandardMinions

/-- Rational probability tuples `q : Fin L → ℚ` with nonnegative entries summing to `1`. -/
abbrev QConvElem (L : ℕ) := { q : Fin L → ℚ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 }

/-- No rational probability distribution exists on `Fin 0`, since the empty sum is `0 ≠ 1`. -/
theorem isEmpty_qconvElem_zero : IsEmpty (QConvElem 0) :=
  ⟨fun q ↦ by have h := q.property.2; simp at h⟩

/-- The rational convex-combination minion $\mathscr{Q}_{\mathrm{conv}}$ on `QConvElem`. -/
@[expose] def qconvMinion : Minion.{0} where
  carrier := QConvElem
  nonempty hL := ⟨⟨fun i ↦ if i = ⟨0, hL⟩ then 1 else 0,
    fun _ ↦ by dsimp only; split_ifs; exacts [zero_le_one, le_rfl], by simp⟩⟩
  minor π q := ⟨vecPushforward π q.val, vecPushforward_nonneg q.property.1,
    (sum_vecPushforward π q.val).trans q.property.2⟩
  minor_id q := Subtype.ext (vecPushforward_id q.val)
  minor_comp σ π q := Subtype.ext (vecPushforward_comp σ π q.val)

/-- Definitional unfolding of `qconvMinion` on minors. -/
theorem qconvMinion_def {L L' : ℕ} (π : Fin L → Fin L') (q : QConvElem L) :
    (qconvMinion.minor π q).val = vecPushforward π q.val := by rfl

/-- The `L`-ary carrier of `qconvMinion` is `QConvElem L`. -/
theorem qconvMinion_carrier (L : ℕ) : qconvMinion.carrier L = QConvElem L := by rfl

@[simp, grind =] theorem qconvMinion_minor_coe {L L' : ℕ} (π : Fin L → Fin L') (q : QConvElem L) :
    (qconvMinion.minor π q).val = vecPushforward π q.val := by rfl

/-- Integer affine weight tuples `z : Fin L → ℤ` whose entries sum to `1`. -/
abbrev ZAffElem (L : ℕ) := { z : Fin L → ℤ // ∑ i, z i = 1 }

/-- No integer affine weight tuple exists on `Fin 0`, since the empty sum is `0 ≠ 1`. -/
theorem isEmpty_zaffElem_zero : IsEmpty (ZAffElem 0) :=
  ⟨fun z ↦ by have h := z.property; simp at h⟩

/-- The integer affine minion $\mathscr{Z}_{\mathrm{aff}}$ on `ZAffElem`. -/
@[expose] def zaffMinion : Minion.{0} where
  carrier := ZAffElem
  nonempty hL := ⟨⟨fun i ↦ if i = ⟨0, hL⟩ then 1 else 0, by simp⟩⟩
  minor π z := ⟨vecPushforward π z.val, (sum_vecPushforward π z.val).trans z.property⟩
  minor_id z := Subtype.ext (vecPushforward_id z.val)
  minor_comp σ π z := Subtype.ext (vecPushforward_comp σ π z.val)

/-- Definitional unfolding of `zaffMinion` on minors. -/
theorem zaffMinion_def {L L' : ℕ} (π : Fin L → Fin L') (z : ZAffElem L) :
    (zaffMinion.minor π z).val = vecPushforward π z.val := by rfl

/-- The `L`-ary carrier of `zaffMinion` is `ZAffElem L`. -/
theorem zaffMinion_carrier (L : ℕ) : zaffMinion.carrier L = ZAffElem L := by rfl

@[simp, grind =] theorem zaffMinion_minor_coe {L L' : ℕ} (π : Fin L → Fin L') (z : ZAffElem L) :
    (zaffMinion.minor π z).val = vecPushforward π z.val := by rfl

/-- Support-compatible pairs `(q, z)` of rational probability and integer affine weight tuples,
forming the `L`-ary carrier of `baMinion`. -/
@[ext]
structure BAElem (L : ℕ) where
  /-- Rational probability weight vector. -/
  q : Fin L → ℚ
  /-- Integer affine weight vector. -/
  z : Fin L → ℤ
  /-- Nonnegativity of the rational weights. -/
  q_nonneg : ∀ i, 0 ≤ q i
  /-- Normalization of the rational weights. -/
  sum_q : ∑ i, q i = 1
  /-- Normalization of the integer affine weights. -/
  sum_z : ∑ i, z i = 1
  /-- Support compatibility: vanishing rational weight forces vanishing integer weight. -/
  support : ∀ i, q i = 0 → z i = 0

/-- No `BAElem` exists at arity `0`, since the empty sum is `0 ≠ 1`. -/
theorem isEmpty_baElem_zero : IsEmpty (BAElem 0) := ⟨fun pq ↦ by have h := pq.sum_q; simp at h⟩

/-- The combined rational-integer minion $\mathscr{M}_{\mathrm{BA}}$ on `BAElem`. -/
@[expose] def baMinion : Minion.{0} where
  carrier := BAElem
  nonempty hL := ⟨{
    q := fun i ↦ if i = ⟨0, hL⟩ then 1 else 0
    z := fun i ↦ if i = ⟨0, hL⟩ then 1 else 0
    q_nonneg := fun _ ↦ by split_ifs; exacts [zero_le_one, le_rfl]
    sum_q := by simp
    sum_z := by simp
    support := fun _ h ↦ by split_ifs at h ⊢; exacts [absurd h one_ne_zero, rfl]
  }⟩
  minor π pq := {
    q := vecPushforward π pq.q
    z := vecPushforward π pq.z
    q_nonneg := vecPushforward_nonneg pq.q_nonneg
    sum_q := (sum_vecPushforward π pq.q).trans pq.sum_q
    sum_z := (sum_vecPushforward π pq.z).trans pq.sum_z
    support := fun i hi ↦ by
      have hfib := (vecPushforward_eq_zero_iff pq.q_nonneg i).mp hi
      change vecPushforward π pq.z i = 0; rw [vecPushforward_apply]
      exact Finset.sum_eq_zero fun j hj ↦ pq.support j (hfib j (Finset.mem_filter.mp hj).2)
  }
  minor_id pq := BAElem.ext (vecPushforward_id pq.q) (vecPushforward_id pq.z)
  minor_comp σ π pq := BAElem.ext (vecPushforward_comp σ π pq.q) (vecPushforward_comp σ π pq.z)

/-- Definitional unfolding of `baMinion` on minors. -/
theorem baMinion_def {L L' : ℕ} (π : Fin L → Fin L') (pq : BAElem L) :
    ((baMinion.minor π pq).q, (baMinion.minor π pq).z) =
      (vecPushforward π pq.q, vecPushforward π pq.z) := by rfl

/-- The `L`-ary carrier of `baMinion` is `BAElem L`. -/
theorem baMinion_carrier (L : ℕ) : baMinion.carrier L = BAElem L := by rfl

/-- Coordinate pushforward of the rational weight component under `baMinion.minor`. -/
@[simp, grind =] theorem baMinion_minor_q {L L' : ℕ} (π : Fin L → Fin L') (pq : BAElem L) :
    (baMinion.minor π pq).q = vecPushforward π pq.q := by rfl

/-- Coordinate pushforward of the integer weight component under `baMinion.minor`. -/
@[simp, grind =] theorem baMinion_minor_z {L L' : ℕ} (π : Fin L → Fin L') (pq : BAElem L) :
    (baMinion.minor π pq).z = vecPushforward π pq.z := by rfl

/-- Nonempty finite subsets `Z ⊆ Fin L`, forming the `L`-ary carrier of `hornMinion`. -/
abbrev HornElem (L : ℕ) := { Z : Finset (Fin L) // Z.Nonempty }

/-- No nonempty subset of `Fin 0` exists. -/
theorem isEmpty_hornElem_zero : IsEmpty (HornElem 0) := ⟨fun ⟨_, j, _⟩ ↦ Fin.elim0 j⟩

/-- The Horn minion $\mathscr{M}_{\mathrm{Horn}}$ of nonempty subsets `Z ⊆ Fin L`. -/
@[expose] def hornMinion : Minion.{0} where
  carrier := HornElem
  nonempty hL := ⟨⟨{⟨0, hL⟩}, Finset.singleton_nonempty _⟩⟩
  minor π Z := ⟨Z.val.image π, Z.property.image π⟩
  minor_id _ := Subtype.ext Finset.image_id
  minor_comp _ _ _ := Subtype.ext Finset.image_image.symm

/-- Definitional unfolding of `hornMinion` on minors. -/
theorem hornMinion_def {L L' : ℕ} (π : Fin L → Fin L') (Z : HornElem L) :
    (hornMinion.minor π Z).val = Z.val.image π := by rfl

/-- The `L`-ary carrier of `hornMinion` is `HornElem L`. -/
theorem hornMinion_carrier (L : ℕ) : hornMinion.carrier L = HornElem L := by rfl

@[simp, grind =] theorem hornMinion_minor_coe {L L' : ℕ} (π : Fin L → Fin L') (Z : HornElem L) :
    (hornMinion.minor π Z).val = Z.val.image π := by rfl

end StandardMinions

/-! ### 3. Horn-3-SAT Polymorphism Minion Isomorphism -/

section Horn3Sat

/-- Relation symbols of the Horn-3-SAT signature: unary `{false}`, unary `{true}`, ternary Horn
implication `(x ∧ y) → z`, and ternary negative clause `¬(x ∧ y ∧ z)`. -/
inductive Horn3SatRel : ℕ → Type
  /-- Unary relation `{false}`. -/
  | zeroUnary : Horn3SatRel 1
  /-- Unary relation `{true}`. -/
  | oneUnary : Horn3SatRel 1
  /-- Ternary Horn implication `(x 0 = true ∧ x 1 = true) → x 2 = true`. -/
  | hornImp : Horn3SatRel 3
  /-- Ternary purely negative clause `¬(x 0 = true ∧ x 1 = true ∧ x 2 = true)`. -/
  | hornNeg : Horn3SatRel 3

/-- The relational first-order language of Horn-3-SAT with unit clauses. -/
@[expose] def horn3SatLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations := Horn3SatRel

/-- Definitional unfolding of `horn3SatLanguage`. -/
theorem horn3SatLanguage_def : horn3SatLanguage = ⟨fun _ ↦ Empty, Horn3SatRel⟩ := by rfl

/-- `horn3SatLanguage` has no function symbols and is therefore relational. -/
instance instIsRelationalHorn3SatLanguage : horn3SatLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Standard Boolean `horn3SatLanguage`-structure on `Bool`. -/
instance instStructureHorn3SatBool : horn3SatLanguage.Structure Bool where
  funMap {_} := isEmptyElim
  RelMap {r} R x :=
    match r, R with
    | 1, Horn3SatRel.zeroUnary => x 0 = false
    | 1, Horn3SatRel.oneUnary => x 0 = true
    | 3, Horn3SatRel.hornImp => (x 0 = true ∧ x 1 = true) → x 2 = true
    | 3, Horn3SatRel.hornNeg => ¬ (x 0 = true ∧ x 1 = true ∧ x 2 = true)

@[simp] theorem horn3SatBool_relMap_zeroUnary (x : Fin 1 → Bool) :
    Structure.RelMap (L := horn3SatLanguage) Horn3SatRel.zeroUnary x ↔ x 0 = false := Iff.rfl

@[simp] theorem horn3SatBool_relMap_oneUnary (x : Fin 1 → Bool) :
    Structure.RelMap (L := horn3SatLanguage) Horn3SatRel.oneUnary x ↔ x 0 = true := Iff.rfl

@[simp] theorem horn3SatBool_relMap_hornImp (x : Fin 3 → Bool) :
    Structure.RelMap (L := horn3SatLanguage) Horn3SatRel.hornImp x ↔
      ((x 0 = true ∧ x 1 = true) → x 2 = true) := Iff.rfl

@[simp] theorem horn3SatBool_relMap_hornNeg (x : Fin 3 → Bool) :
    Structure.RelMap (L := horn3SatLanguage) Horn3SatRel.hornNeg x ↔
      ¬ (x 0 = true ∧ x 1 = true ∧ x 2 = true) := Iff.rfl

/-- Reflexive promise template `(Bool, Bool)` for Horn-3-SAT over `horn3SatLanguage`. -/
theorem isPCSPTemplate_horn3Sat : IsPCSPTemplate horn3SatLanguage Bool Bool :=
  IsPCSPTemplate.refl horn3SatLanguage Bool

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α | 0 => a | 1 => b | 2 => c

private def hornToPoly {L : ℕ} (Z : HornElem L) : Polymorphism horn3SatLanguage Bool Bool L where
  toFun x := decide (∀ i ∈ Z.val, x i = true)
  map_fun' {_} := isEmptyElim
  map_rel' {r} R x hx := by
    have hcol := (pi_relMap R x).mp hx; obtain ⟨j₀, hj₀⟩ := Z.property
    cases R with
    | zeroUnary =>
      rw [horn3SatBool_relMap_zeroUnary]; change decide (∀ i ∈ Z.val, x 0 i = true) = false
      exact decide_eq_false_iff_not.mpr fun hall ↦
        Bool.false_ne_true ((hcol j₀).symm.trans (hall j₀ hj₀))
    | oneUnary =>
      rw [horn3SatBool_relMap_oneUnary]; exact decide_eq_true_eq.mpr fun i _ ↦ hcol i
    | hornImp =>
      rw [horn3SatBool_relMap_hornImp]
      change (decide (∀ i ∈ Z.val, x 0 i = true) = true ∧
        decide (∀ i ∈ Z.val, x 1 i = true) = true) →
        decide (∀ i ∈ Z.val, x 2 i = true) = true
      simp only [decide_eq_true_eq]; exact fun ⟨h0, h1⟩ i hi ↦ hcol i ⟨h0 i hi, h1 i hi⟩
    | hornNeg =>
      rw [horn3SatBool_relMap_hornNeg]
      change ¬ (decide (∀ i ∈ Z.val, x 0 i = true) = true ∧
        decide (∀ i ∈ Z.val, x 1 i = true) = true ∧
        decide (∀ i ∈ Z.val, x 2 i = true) = true)
      simp only [decide_eq_true_eq]
      exact fun ⟨h0, h1, h2⟩ ↦ hcol j₀ ⟨h0 j₀ hj₀, h1 j₀ hj₀, h2 j₀ hj₀⟩

private def hornCharFalse {L : ℕ} (S : Finset (Fin L)) : Fin L → Bool := fun j ↦ decide (j ∉ S)

private lemma hornPoly_false {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L) :
    f (fun _ ↦ false) = false :=
  f.map_rel Horn3SatRel.zeroUnary (fun _ _ ↦ false) ((pi_relMap _ _).mpr fun _ ↦ rfl)

private lemma hornPoly_true {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L) :
    f (fun _ ↦ true) = true :=
  f.map_rel Horn3SatRel.oneUnary (fun _ _ ↦ true) ((pi_relMap _ _).mpr fun _ ↦ rfl)

private lemma hornPoly_and {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L)
    (x y : Fin L → Bool) : f (fun j ↦ x j && y j) = (f x && f y) := by
  have h1 : (f x = true ∧ f y = true) → f (fun j ↦ x j && y j) = true :=
    f.map_rel Horn3SatRel.hornImp (vec3 x y (fun j ↦ x j && y j))
      ((pi_relMap _ _).mpr fun _ ⟨hx, hy⟩ ↦ (Bool.and_eq_true _ _).mpr ⟨hx, hy⟩)
  have h2 : (f (fun j ↦ x j && y j) = true ∧ f (fun _ ↦ true) = true) → f x = true :=
    f.map_rel Horn3SatRel.hornImp (vec3 (fun j ↦ x j && y j) (fun _ ↦ true) x)
      ((pi_relMap _ _).mpr fun _ ⟨hxy, _⟩ ↦ ((Bool.and_eq_true _ _).mp hxy).1)
  have h3 : (f (fun j ↦ x j && y j) = true ∧ f (fun _ ↦ true) = true) → f y = true :=
    f.map_rel Horn3SatRel.hornImp (vec3 (fun j ↦ x j && y j) (fun _ ↦ true) y)
      ((pi_relMap _ _).mpr fun _ ⟨hxy, _⟩ ↦ ((Bool.and_eq_true _ _).mp hxy).2)
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  exact ⟨fun hxy ↦ ⟨h2 ⟨hxy, hornPoly_true f⟩, h3 ⟨hxy, hornPoly_true f⟩⟩, h1⟩

private def polySupportSet {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L) :
    Finset (Fin L) := Finset.univ.filter fun i ↦ f (hornCharFalse {i}) = false

private lemma hornPoly_charFalse {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L)
    (S : Finset (Fin L)) : f (hornCharFalse S) = decide (∀ i ∈ S, i ∉ polySupportSet f) := by
  induction S using Finset.induction_on with
  | empty =>
    have hemp : hornCharFalse (∅ : Finset (Fin L)) = fun _ ↦ true := by
      funext j; simp [hornCharFalse]
    rw [hemp, hornPoly_true]; simp
  | insert a S _ ih =>
    have hins : hornCharFalse (insert a S) = fun j ↦ hornCharFalse {a} j && hornCharFalse S j := by
      funext j; simp [hornCharFalse, Finset.mem_insert, not_or]
    rw [hins, hornPoly_and, ih, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, Finset.forall_mem_insert]; simp [polySupportSet]

private lemma hornPoly_eq_decide {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L)
    (x : Fin L → Bool) : f x = decide (∀ i ∈ polySupportSet f, x i = true) := by
  let Sx : Finset (Fin L) := Finset.univ.filter fun j ↦ x j = false
  have hx : x = hornCharFalse Sx := by
    funext j; simp only [Sx, hornCharFalse, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x j <;> simp
  conv_lhs => rw [hx]
  rw [hornPoly_charFalse, decide_eq_decide]
  exact ⟨fun h i hi ↦ by
      by_contra hxi
      exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_false_iff.mpr hxi⟩) hi,
    fun h i hi hmem ↦ Bool.false_ne_true (((Finset.mem_filter.mp hi).2).symm.trans (h i hmem))⟩

private def polyToHorn {L : ℕ} (f : Polymorphism horn3SatLanguage Bool Bool L) : HornElem L :=
  ⟨polySupportSet f, by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h := hornPoly_eq_decide f (fun _ ↦ false); rw [hornPoly_false f, hemp] at h; simp at h⟩

/-- Canonical minion isomorphism $\mathscr{M}_{\mathrm{Horn}} \xrightarrow{\sim}
\mathrm{Pol}(\mathbf{H}_3, \mathbf{H}_3)$ via conjunction over `Z ⊆ Fin L`. -/
def hornMinionEquivPolymorphism : Minion.Equiv hornMinion
    (polymorphismMinion horn3SatLanguage Bool Bool isPCSPTemplate_horn3Sat) where
  toEquiv _ :=
    { toFun := hornToPoly, invFun := polyToHorn
      left_inv := fun Z ↦ Subtype.ext <| Finset.ext fun i ↦ by
        change i ∈ Finset.univ.filter (fun k ↦ hornToPoly Z (hornCharFalse {k}) = false) ↔
          i ∈ Z.val
        rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
        change decide (∀ k ∈ Z.val, hornCharFalse {i} k = true) = false ↔ i ∈ Z.val
        rw [decide_eq_false_iff_not]
        exact ⟨fun hnot ↦ by
            by_contra hi; refine hnot fun k hk ↦ ?_
            have hki : k ≠ i := fun h ↦ hi (h ▸ hk); simp [hornCharFalse, hki],
          fun hi hall ↦ by have h := hall i hi; simp [hornCharFalse] at h⟩
      right_inv := fun f ↦
        _root_.FirstOrder.Language.Hom.ext fun x ↦ (hornPoly_eq_decide f x).symm }
  map_minor _ _ π Z := _root_.FirstOrder.Language.Hom.ext fun x ↦ by
    change decide (∀ j ∈ Z.val.image π, x j = true) = decide (∀ i ∈ Z.val, x (π i) = true)
    exact decide_eq_decide.mpr Finset.forall_mem_image

@[simp, grind =] theorem hornMinionEquivPolymorphism_apply {L : ℕ} (hL : 0 < L)
    (Z : HornElem L) (x : Fin L → Bool) :
    hornMinionEquivPolymorphism.toEquiv hL Z x = decide (∀ i ∈ Z.val, x i = true) := by
  change decide (∀ i ∈ Z.val, x i = true) = decide (∀ i ∈ Z.val, x i = true); rfl

end Horn3Sat

/-! ### 4. Level-1 Relaxations and Minion-Test Equivalences -/

section Level1Relaxations
universe u v w w'

/-- An arc-consistency (`AC`) solution for `(X, A)`: nonempty candidate sets `varSet x ⊆ A` and
nonempty satisfying-tuple sets `relSet R x ⊆ RelTuple L A R` with matching coordinate marginals. -/
structure ACSolution (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] where
  /-- Nonempty candidate domain subset assigned to each variable `x : X`. -/
  varSet : X → Finset A
  /-- Every variable receives a nonempty candidate set. -/
  varSet_nonempty : ∀ x : X, (varSet x).Nonempty
  /-- Nonempty set of satisfying tuples in `A` assigned to each constraint tuple `(R, x)` in `X`. -/
  relSet : ∀ {r : ℕ} (R : L.Relations r), RelTuple L X R → Finset (RelTuple L A R)
  /-- Every constraint tuple receives a nonempty set of satisfying target tuples. -/
  relSet_nonempty : ∀ {r : ℕ} (R : L.Relations r) (x : RelTuple L X R), (relSet R x).Nonempty
  /-- Coordinate-projection marginal consistency between `relSet R x` and `varSet (x.val i)`. -/
  marginal : ∀ {r : ℕ} (R : L.Relations r) (x : RelTuple L X R) (i : Fin r),
    @Finset.image _ _ (Classical.decEq A) (fun a ↦ a.val i) (relSet R x) = varSet (x.val i)

/-- Under `[DecidableEq A]`, `ACSolution.marginal` rewrites
`(sol.relSet R x).image (fun a ↦ a.val i)` directly to `sol.varSet (x.val i)`. -/
theorem ACSolution.marginal_image {L : Language.{u, v}} {X : Type w} {A : Type w'}
    [L.Structure X] [L.Structure A] [DecidableEq A] (sol : ACSolution L X A)
    {r : ℕ} (R : L.Relations r) (x : RelTuple L X R) (i : Fin r) :
    (sol.relSet R x).image (fun a ↦ a.val i) = sol.varSet (x.val i) := by
  convert sol.marginal R x i

/-- Decidability-free membership form of `ACSolution.marginal`. -/
theorem ACSolution.mem_varSet_iff {L : Language.{u, v}} {X : Type w} {A : Type w'}
    [L.Structure X] [L.Structure A] (sol : ACSolution L X A)
    {r : ℕ} (R : L.Relations r) (x : RelTuple L X R) (i : Fin r) (a : A) :
    a ∈ sol.varSet (x.val i) ↔ ∃ b ∈ sol.relSet R x, b.val i = a := by
  rw [← sol.marginal R x i]
  exact @Finset.mem_image _ _ (Classical.decEq A)
    (fun b : RelTuple L A R ↦ b.val i) (sol.relSet R x) a

/-- Arc-consistency acceptance predicate `AcceptsAC L X A`: existence of an `ACSolution L X A`. -/
def AcceptsAC (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] : Prop := Nonempty (ACSolution L X A)

/-- Definitional unfolding of `AcceptsAC`. -/
theorem acceptsAC_def (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] : AcceptsAC L X A = Nonempty (ACSolution L X A) := by rfl

@[simp, grind =] theorem acceptsAC_iff {L : Language.{u, v}} {X : Type w} {A : Type w'}
    [L.Structure X] [L.Structure A] : AcceptsAC L X A ↔ Nonempty (ACSolution L X A) := by rfl

/-- A semiring-valued solution to the level-1 basic linear relaxation system for `(X, A)`,
assigning normalized variable and constraint weights with matching coordinate marginals. -/
structure BasicLinearSolution (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] (S : Type*) [Semiring S] where
  /-- Weight assigned to variable `x : X` taking value `a : A`. -/
  varVal : X → A → S
  /-- Weight assigned to constraint `(R, x)` taking satisfying tuple `a : RelTuple L A R`. -/
  relVal : ∀ {r : ℕ} (R : L.Relations r), RelTuple L X R → RelTuple L A R → S
  /-- Variable weights at each `x : X` sum to `1`. -/
  var_sum_eq_one : ∀ x : X, ∑ a : A, varVal x a = 1
  /-- Constraint weights at each `(R, x)` sum to `1`. -/
  rel_sum_eq_one : ∀ {r : ℕ} (R : L.Relations r) (x : RelTuple L X R),
    ∑ᶠ a : RelTuple L A R, relVal R x a = 1
  /-- Coordinate marginal consistency between `relVal R x` and `varVal (x.val i)`. -/
  marginal : ∀ {r : ℕ} (R : L.Relations r) (x : RelTuple L X R) (i : Fin r) (a : A),
    ∑ᶠ b : RelTuple L A R, Set.indicator { b | b.val i = a } (relVal R x) b = varVal (x.val i) a

/-- Acceptance predicate of the basic linear programming relaxation (`BLP`). -/
def AcceptsBLP (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] : Prop :=
  ∃ sol : BasicLinearSolution L X A ℚ,
    (∀ x a, 0 ≤ sol.varVal x a) ∧ ∀ {r} (R : L.Relations r) x a, 0 ≤ sol.relVal R x a

/-- Definitional unfolding of `AcceptsBLP`. -/
theorem acceptsBLP_def (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] :
    AcceptsBLP L X A = (∃ sol : BasicLinearSolution L X A ℚ,
      (∀ x a, 0 ≤ sol.varVal x a) ∧ ∀ {r} (R : L.Relations r) x a, 0 ≤ sol.relVal R x a) := by rfl

@[grind =] theorem acceptsBLP_iff {L : Language.{u, v}} {X : Type w} {A : Type w'}
    [L.Structure X] [L.Structure A] [Fintype A] :
    AcceptsBLP L X A ↔ ∃ sol : BasicLinearSolution L X A ℚ,
      (∀ x a, 0 ≤ sol.varVal x a) ∧ ∀ {r} (R : L.Relations r) x a, 0 ≤ sol.relVal R x a := by rfl

/-- Acceptance predicate of the basic affine integer programming relaxation (`AIP`). -/
def AcceptsBasicAIP (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] : Prop := Nonempty (BasicLinearSolution L X A ℤ)

/-- Definitional unfolding of `AcceptsBasicAIP`. -/
theorem acceptsBasicAIP_def (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] :
    AcceptsBasicAIP L X A = Nonempty (BasicLinearSolution L X A ℤ) := by rfl

@[simp, grind =] theorem acceptsBasicAIP_iff {L : Language.{u, v}} {X : Type w} {A : Type w'}
    [L.Structure X] [L.Structure A] [Fintype A] :
    AcceptsBasicAIP L X A ↔ Nonempty (BasicLinearSolution L X A ℤ) := by rfl

/-- Acceptance predicate of the combined basic `BLP + AIP` relaxation (`BA`). -/
def AcceptsBasicBA (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] : Prop :=
  ∃ (solB : BasicLinearSolution L X A ℚ) (solA : BasicLinearSolution L X A ℤ),
    ((∀ x a, 0 ≤ solB.varVal x a) ∧ ∀ {r} (R : L.Relations r) x a, 0 ≤ solB.relVal R x a) ∧
    (∀ x a, solB.varVal x a = 0 → solA.varVal x a = 0) ∧
    ∀ {r} (R : L.Relations r) x a, solB.relVal R x a = 0 → solA.relVal R x a = 0

/-- Definitional unfolding of `AcceptsBasicBA`. -/
theorem acceptsBasicBA_def (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] [Fintype A] :
    AcceptsBasicBA L X A =
      (∃ (solB : BasicLinearSolution L X A ℚ) (solA : BasicLinearSolution L X A ℤ),
        ((∀ x a, 0 ≤ solB.varVal x a) ∧ ∀ {r} (R : L.Relations r) x a, 0 ≤ solB.relVal R x a) ∧
        (∀ x a, solB.varVal x a = 0 → solA.varVal x a = 0) ∧
        ∀ {r} (R : L.Relations r) x a, solB.relVal R x a = 0 → solA.relVal R x a = 0) := by rfl

@[grind =] theorem acceptsBasicBA_iff {L : Language.{u, v}} {X : Type w} {A : Type w'}
    [L.Structure X] [L.Structure A] [Fintype A] :
    AcceptsBasicBA L X A ↔
      ∃ (solB : BasicLinearSolution L X A ℚ) (solA : BasicLinearSolution L X A ℤ),
        ((∀ x a, 0 ≤ solB.varVal x a) ∧ ∀ {r} (R : L.Relations r) x a, 0 ≤ solB.relVal R x a) ∧
        (∀ x a, solB.varVal x a = 0 → solA.varVal x a = 0) ∧
        ∀ {r} (R : L.Relations r) x a, solB.relVal R x a = 0 → solA.relVal R x a = 0 := by rfl

section ReindexHelpers
variable {L : Language.{u, v}} {X : Type w} {A : Type w'}
  [L.Structure X] [L.Structure A] [Fintype A]

private lemma finsum_relTuple_comp_symm {S : Type*} [AddCommMonoid S]
    {r : ℕ} (R : L.Relations r) (g : RelTuple L A R → S) :
    (∑ᶠ b : RelTuple L A R, g b) =
      ∑ j : Fin (relTupleCard L A R), g ((relTupleEquivFin L A R).symm j) := by
  rw [← finsum_comp_equiv (relTupleEquivFin L A R).symm, finsum_eq_sum_of_fintype]

private lemma finsum_indicator_relTuple_eq_vecPushforward {S : Type*} [AddCommMonoid S]
    {r : ℕ} (R : L.Relations r) (g : RelTuple L A R → S) (i : Fin r) (a : A) :
    (∑ᶠ b : RelTuple L A R, Set.indicator { b | b.val i = a } g b) =
      vecPushforward (freeCoordMap L A R i)
        (g ∘ (relTupleEquivFin L A R).symm) (elemEquivFin A a) := by
  rw [finsum_relTuple_comp_symm (L := L) (A := A) R, vecPushforward_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : freeCoordMap L A R i j = elemEquivFin A a
  · have hja : ((relTupleEquivFin L A R).symm j) ∈ { b : RelTuple L A R | b.val i = a } :=
      (elemEquivFin A).injective (by simpa [freeCoordMap_apply] using hj)
    simp only [hj, ↓reduceIte, Set.indicator_of_mem hja, Function.comp_apply]
  · have hja : ((relTupleEquivFin L A R).symm j) ∉ { b : RelTuple L A R | b.val i = a } := fun h ↦
      hj (by simp [freeCoordMap_apply, Set.mem_ofPred_eq.mp h])
    simp only [hj, ↓reduceIte, Set.indicator_of_notMem hja]

private lemma basicLinear_var_reindexed_sum {S : Type*} [Semiring S]
    (sol : BasicLinearSolution L X A S) (x : X) :
    ∑ k : Fin (Fintype.card A), sol.varVal x ((elemEquivFin A).symm k) = 1 :=
  (Equiv.sum_comp (elemEquivFin A).symm (sol.varVal x)).trans (sol.var_sum_eq_one x)

private lemma basicLinear_rel_reindexed_sum {S : Type*} [Semiring S]
    (sol : BasicLinearSolution L X A S) {r : ℕ} (R : L.Relations r) (tx : RelTuple L X R) :
    ∑ j : Fin (relTupleCard L A R), sol.relVal R tx ((relTupleEquivFin L A R).symm j) = 1 := by
  rw [← finsum_relTuple_comp_symm (L := L) (A := A) R]; exact sol.rel_sum_eq_one R tx

private lemma basicLinear_rel_nonempty {S : Type*} [Semiring S] [Nontrivial S]
    (sol : BasicLinearSolution L X A S) {r : ℕ} (R : L.Relations r) (tx : RelTuple L X R) :
    Nonempty (RelTuple L A R) := by
  rw [← relTupleCard_pos_iff, Nat.pos_iff_ne_zero]; intro h0
  have hsum := basicLinear_rel_reindexed_sum sol R tx
  have hemp : Finset.univ (α := Fin (relTupleCard L A R)) = ∅ :=
    Finset.univ_eq_empty_iff.mpr (h0 ▸ inferInstanceAs (IsEmpty (Fin 0)))
  rw [hemp, Finset.sum_empty] at hsum; exact zero_ne_one hsum

private lemma basicLinear_reindexed_marginal {S : Type*} [Semiring S]
    (sol : BasicLinearSolution L X A S) {r : ℕ} (R : L.Relations r)
    (tx : RelTuple L X R) (i : Fin r) :
    sol.varVal (tx.val i) ∘ (elemEquivFin A).symm =
      vecPushforward (freeCoordMap L A R i) (sol.relVal R tx ∘ (relTupleEquivFin L A R).symm) := by
  funext k; have hm := sol.marginal R tx i ((elemEquivFin A).symm k)
  rw [finsum_indicator_relTuple_eq_vecPushforward, (elemEquivFin A).apply_symm_apply k] at hm
  exact hm.symm

private noncomputable def basicLinearSolutionOfRaw {S : Type*} [Semiring S]
    (v : X → Fin (Fintype.card A) → S)
    (w : ∀ {r : ℕ} (R : L.Relations r), RelTuple L X R → Fin (relTupleCard L A R) → S)
    (hv : ∀ x, ∑ k, v x k = 1)
    (hw : ∀ {r : ℕ} (R : L.Relations r) (tx : RelTuple L X R), ∑ j, w R tx j = 1)
    (hm : ∀ {r : ℕ} (R : L.Relations r) (tx : RelTuple L X R) (i : Fin r),
      v (tx.val i) = vecPushforward (freeCoordMap L A R i) (w R tx)) :
    BasicLinearSolution L X A S where
  varVal x a := v x (elemEquivFin A a)
  relVal R tx b := w R tx (relTupleEquivFin L A R b)
  var_sum_eq_one x := (Equiv.sum_comp (elemEquivFin A) (v x)).trans (hv x)
  rel_sum_eq_one R tx := by rw [finsum_relTuple_comp_symm (L := L) (A := A) R]; simpa using hw R tx
  marginal R tx i a := by
    rw [finsum_indicator_relTuple_eq_vecPushforward (L := L) (A := A) R]
    have hcomp : ((fun b ↦ w R tx (relTupleEquivFin L A R b)) ∘
        (relTupleEquivFin L A R).symm) = w R tx := by funext j; simp
    rw [hcomp, ← hm R tx i]

end ReindexHelpers

section MinionTestEquivalences
variable {L : Language.{u, v}} [L.IsRelational] {X : Type w} {A : Type w'}
  [L.Structure X] [L.Structure A] [Fintype A]

private lemma exists_minor_of_hom {M : Minion.{0}} (φ : X →[L] FreeStructure L M A)
    {r : ℕ} (R : L.Relations r) (tx : RelTuple L X R) :
    ∃ Q : M.carrier (relTupleCard L A R),
      ∀ i : Fin r, (φ (tx.val i)).val = M.minor (freeCoordMap L A R i) Q :=
  let ⟨_, Q, h⟩ := (freeStructure_relMap_iff R (φ ∘ tx.val)).mp (φ.map_rel R tx.val tx.property)
  ⟨Q, h⟩

/-- Arc consistency `AcceptsAC L X A` is equivalent to `MinionTest L hornMinion X A`. -/
theorem acceptsAC_iff_minionTest_hornMinion : AcceptsAC L X A ↔ MinionTest L hornMinion X A := by
  rw [acceptsAC_iff, minionTest_iff]; let α := elemEquivFin A; constructor
  · rintro ⟨sol⟩
    refine ⟨⟨fun x ↦ ⟨⟨(sol.varSet x).map α.toEmbedding, (sol.varSet_nonempty x).map⟩⟩,
      fun {_} ↦ isEmptyElim, fun {r} R x hx ↦ ?_⟩⟩
    let tx : RelTuple L X R := ⟨x, hx⟩; let βR := relTupleEquivFin L A R
    obtain ⟨t₀, ht₀⟩ := sol.relSet_nonempty R tx
    refine ⟨⟨t₀⟩, ⟨(sol.relSet R tx).map βR.toEmbedding, ⟨βR t₀, Finset.mem_map_of_mem _ ht₀⟩⟩,
      fun i ↦ Subtype.ext <| Finset.ext fun k ↦ ?_⟩
    change k ∈ (sol.varSet (x i)).map α.toEmbedding ↔
      k ∈ ((sol.relSet R tx).map βR.toEmbedding).image (freeCoordMap L A R i)
    simp only [Finset.mem_map, Finset.mem_image, _root_.Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, hka⟩ ↦ let ⟨b, hb, hba⟩ := (sol.mem_varSet_iff R tx i a).mp ha
        ⟨βR b, ⟨b, hb, rfl⟩, (freeCoordMap_relTupleEquivFin R i b).trans (hba ▸ hka)⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hbk⟩ ↦
        ⟨b.val i, (sol.mem_varSet_iff R tx i (b.val i)).mpr ⟨b, hb, rfl⟩,
          (freeCoordMap_relTupleEquivFin R i b).symm.trans hbk⟩⟩
  · rintro ⟨φ⟩
    refine ⟨{
      varSet := fun x ↦ ((φ x).val.val).map α.symm.toEmbedding
      varSet_nonempty := fun x ↦ ((φ x).val.property).map
      relSet := fun R tx ↦
        ((exists_minor_of_hom φ R tx).choose.val).map (relTupleEquivFin L A R).symm.toEmbedding
      relSet_nonempty := fun R tx ↦ ((exists_minor_of_hom φ R tx).choose.property).map
      marginal := fun R tx i ↦ Finset.ext fun a ↦ by
        rw [@Finset.mem_image _ _ (Classical.decEq A)]
        have hQ : (φ (tx.val i)).val.val =
            ((exists_minor_of_hom φ R tx).choose.val).image (freeCoordMap L A R i) :=
          congrArg Subtype.val ((exists_minor_of_hom φ R tx).choose_spec i)
        rw [Finset.mem_map, hQ]
        simp only [Finset.mem_map, Finset.mem_image, _root_.Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨b, ⟨j, hj, rfl⟩, rfl⟩
          refine ⟨freeCoordMap L A R i j, ⟨j, hj, rfl⟩, ?_⟩
          rw [freeCoordMap_apply]; exact α.symm_apply_apply _
        · rintro ⟨_, ⟨j, hj, rfl⟩, hja⟩
          refine ⟨(relTupleEquivFin L A R).symm j, ⟨j, hj, rfl⟩, ?_⟩
          rw [freeCoordMap_apply, α.symm_apply_apply] at hja; exact hja }⟩

/-- Acceptance by `AcceptsBLP L X A` is equivalent to `MinionTest L qconvMinion X A`. -/
theorem acceptsBLP_iff_minionTest_qconvMinion :
    AcceptsBLP L X A ↔ MinionTest L qconvMinion X A := by
  rw [acceptsBLP_iff, minionTest_iff]; constructor
  · rintro ⟨sol, hvar, hrel⟩
    exact ⟨⟨fun x ↦ ⟨⟨sol.varVal x ∘ (elemEquivFin A).symm,
        fun _ ↦ hvar x _, basicLinear_var_reindexed_sum sol x⟩⟩,
      fun {_} ↦ isEmptyElim, fun {r} R x hx ↦ let tx : RelTuple L X R := ⟨x, hx⟩
        ⟨basicLinear_rel_nonempty sol R tx, ⟨sol.relVal R tx ∘ (relTupleEquivFin L A R).symm,
          fun _ ↦ hrel R tx _, basicLinear_rel_reindexed_sum sol R tx⟩,
          fun i ↦ Subtype.ext (basicLinear_reindexed_marginal sol R tx i)⟩⟩⟩
  · rintro ⟨φ⟩
    let Q := fun {r} (R : L.Relations r) tx ↦ (exists_minor_of_hom φ R tx).choose
    exact ⟨basicLinearSolutionOfRaw (fun x ↦ (φ x).val.val) (fun R tx ↦ (Q R tx).val)
        (fun x ↦ (φ x).val.property.2) (fun R tx ↦ (Q R tx).property.2)
        (fun R tx i ↦ congrArg Subtype.val ((exists_minor_of_hom φ R tx).choose_spec i)),
      fun x a ↦ (φ x).val.property.1 (elemEquivFin A a),
      fun R tx b ↦ (Q R tx).property.1 (relTupleEquivFin L A R b)⟩

/-- Acceptance by `AcceptsBasicAIP L X A` is equivalent to `MinionTest L zaffMinion X A`. -/
theorem acceptsBasicAIP_iff_minionTest_zaffMinion :
    AcceptsBasicAIP L X A ↔ MinionTest L zaffMinion X A := by
  rw [acceptsBasicAIP_iff, minionTest_iff]; constructor
  · rintro ⟨sol⟩
    exact ⟨⟨fun x ↦ ⟨⟨sol.varVal x ∘ (elemEquivFin A).symm,
        basicLinear_var_reindexed_sum sol x⟩⟩,
      fun {_} ↦ isEmptyElim, fun {r} R x hx ↦ let tx : RelTuple L X R := ⟨x, hx⟩
        ⟨basicLinear_rel_nonempty sol R tx, ⟨sol.relVal R tx ∘ (relTupleEquivFin L A R).symm,
          basicLinear_rel_reindexed_sum sol R tx⟩,
          fun i ↦ Subtype.ext (basicLinear_reindexed_marginal sol R tx i)⟩⟩⟩
  · rintro ⟨φ⟩
    exact ⟨basicLinearSolutionOfRaw (fun x ↦ (φ x).val.val)
      (fun R tx ↦ (exists_minor_of_hom φ R tx).choose.val) (fun x ↦ (φ x).val.property)
      (fun R tx ↦ (exists_minor_of_hom φ R tx).choose.property)
      (fun R tx i ↦ congrArg Subtype.val ((exists_minor_of_hom φ R tx).choose_spec i))⟩

/-- Acceptance by `AcceptsBasicBA L X A` is equivalent to `MinionTest L baMinion X A`. -/
theorem acceptsBasicBA_iff_minionTest_baMinion :
    AcceptsBasicBA L X A ↔ MinionTest L baMinion X A := by
  rw [acceptsBasicBA_iff, minionTest_iff]; constructor
  · rintro ⟨solB, solA, ⟨hvarB, hrelB⟩, hsuppV, hsuppR⟩
    exact ⟨⟨fun x ↦ ⟨{
          q := solB.varVal x ∘ (elemEquivFin A).symm
          z := solA.varVal x ∘ (elemEquivFin A).symm
          q_nonneg := fun _ ↦ hvarB x _
          sum_q := basicLinear_var_reindexed_sum solB x
          sum_z := basicLinear_var_reindexed_sum solA x
          support := fun _ ↦ hsuppV x _ }⟩,
      fun {_} ↦ isEmptyElim, fun {r} R x hx ↦ let tx : RelTuple L X R := ⟨x, hx⟩
        ⟨basicLinear_rel_nonempty solB R tx,
          { q := solB.relVal R tx ∘ (relTupleEquivFin L A R).symm
            z := solA.relVal R tx ∘ (relTupleEquivFin L A R).symm
            q_nonneg := fun _ ↦ hrelB R tx _
            sum_q := basicLinear_rel_reindexed_sum solB R tx
            sum_z := basicLinear_rel_reindexed_sum solA R tx
            support := fun _ ↦ hsuppR R tx _ },
          fun i ↦ BAElem.ext (basicLinear_reindexed_marginal solB R tx i)
            (basicLinear_reindexed_marginal solA R tx i)⟩⟩⟩
  · rintro ⟨φ⟩
    let Q := fun {r} (R : L.Relations r) tx ↦ (exists_minor_of_hom φ R tx).choose
    have hQ := fun {r} (R : L.Relations r) tx i ↦ (exists_minor_of_hom φ R tx).choose_spec i
    exact ⟨basicLinearSolutionOfRaw (fun x ↦ (φ x).val.q) (fun R tx ↦ (Q R tx).q)
        (fun x ↦ (φ x).val.sum_q) (fun R tx ↦ (Q R tx).sum_q)
        (fun R tx i ↦ congrArg BAElem.q (hQ R tx i)),
      basicLinearSolutionOfRaw (fun x ↦ (φ x).val.z) (fun R tx ↦ (Q R tx).z)
        (fun x ↦ (φ x).val.sum_z) (fun R tx ↦ (Q R tx).sum_z)
        (fun R tx i ↦ congrArg BAElem.z (hQ R tx i)),
      ⟨fun x a ↦ (φ x).val.q_nonneg (elemEquivFin A a),
        fun R tx b ↦ (Q R tx).q_nonneg (relTupleEquivFin L A R b)⟩,
      fun x a ↦ (φ x).val.support (elemEquivFin A a),
      fun R tx b ↦ (Q R tx).support (relTupleEquivFin L A R b)⟩

end MinionTestEquivalences
end Level1Relaxations

end PaperLib.FirstOrder.Language
