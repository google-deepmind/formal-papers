module

public import PaperLib.GroupTheory.Semigroup.AdjanMakanin
public import PaperLib.GroupTheory.Semigroup.SpecialMonoid
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.Semigroup.AdjanMinimalPieces

/-!
# Computable Adjan–Lallement Decomposition and One-Relator Unit Presentation

Formalizes unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the computable greedy factorization and one-relator unit-group presentation output by Adjan's
algorithm (via Lallement's overlap saturation `FreeMonoid.lallementCode`) for any one-relator
special monoid `SpecialMonoid {r}` over an alphabet `α` with `[DecidableEq α]`:

* `PaperLib.GroupTheory.Semigroup.adjanDecomposeSubtype`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose`: computable decomposition of `r` into factors
  belonging to `FreeMonoid.lallementCode [r]`.
* `PaperLib.GroupTheory.Semigroup.adjanDecompose_eq_minInvertiblePieces`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_prod`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_mem`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_isMinimalInvertible`,
  `PaperLib.GroupTheory.Semigroup.mem_adjanDecompose_iff`: exact coincidence with
  `FreeMonoid.minInvertiblePieces (SpecialMonoid.mk {r}) r`.
* `PaperLib.GroupTheory.Semigroup.AdjanComputableAlphabet`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableRelator`,
  `PaperLib.GroupTheory.Semigroup.AdjanComputableGroup`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableHom`,
  `PaperLib.GroupTheory.Semigroup.bijective_adjanComputableHom`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableEquiv`: computable one-relator presentation for
  the group of units `(SpecialMonoid {r})ˣ` and its canonical isomorphism.

## Main definitions

* `PaperLib.GroupTheory.Semigroup.adjanDecomposeSubtype`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose`,
  `PaperLib.GroupTheory.Semigroup.AdjanComputableAlphabet`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableRelator`,
  `PaperLib.GroupTheory.Semigroup.AdjanComputableGroup`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableHom`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableEquiv`.

## Main results

* `PaperLib.GroupTheory.Semigroup.adjanDecomposeSubtype_map_val`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_def`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_eq_minInvertiblePieces`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_prod`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_mem`,
  `PaperLib.GroupTheory.Semigroup.adjanDecompose_isMinimalInvertible`,
  `PaperLib.GroupTheory.Semigroup.mem_adjanDecompose_iff`.
* `PaperLib.GroupTheory.Semigroup.adjanComputableRelator_def`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableHom_of`,
  `PaperLib.GroupTheory.Semigroup.bijective_adjanComputableHom`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableEquiv_apply`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableEquiv_of`,
  `PaperLib.GroupTheory.Semigroup.adjanComputableEquiv_symm_of`.

## References

* S. I. Adjan (1966), *Defining relations and algorithmic problems for groups and semigroups*,
  Trudy Mat. Inst. Steklov. 85, Chapter III, Theorem 7.
* G. Lallement (1974), *On monoids presented by a single relation*, J. Algebra 32, 370–388.
-/

public section

universe u

namespace PaperLib.GroupTheory.Semigroup

section AdjanDecomposition

open _root_.FreeMonoid

/-- Local decidable equality on `FreeMonoid α` via `toListEquiv` for computable piece lookup. -/
local instance instDecidableEqFreeMonoidAdjanComputable {α : Type*} [DecidableEq α] :
    DecidableEq (FreeMonoid α) :=
  toListEquiv.decidableEq

private lemma eq_one_of_toList_length_zero_comp {α : Type u} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 :=
  FreeMonoid.ext (by simpa using List.length_eq_zero_iff.mp h)

private lemma eq_of_isPrefixCode_mul {α : Type u} {C : Set (FreeMonoid α)}
    (hC : IsPrefixCode C) {u₁ v₁ u₂ v₂ : FreeMonoid α}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (heq : u₁ * v₁ = u₂ * v₂) : u₁ = u₂ := by
  rcases PaperLib.FreeMonoid.levi_prefix_or heq with ⟨m, hm, _⟩ | ⟨m, hm, _⟩
  · by_cases hm1 : m = 1
    · rw [hm, hm1, mul_one]
    · exact False.elim (hC.2 u₁ hu₁ m hm1 (hm ▸ hu₂))
  · by_cases hm1 : m = 1
    · rw [hm, hm1, mul_one]
    · exact False.elim (hC.2 u₂ hu₂ m hm1 (hm ▸ hu₁))

private def findPrefixInFinset {α : Type u} [DecidableEq α]
    (C : Finset (FreeMonoid α)) (w : List α) : Option (ℕ × { u : FreeMonoid α // u ∈ C }) :=
  (List.range' 1 w.length).findSome? fun k ↦
    if h : ofList (w.take k) ∈ C then some (k, ⟨ofList (w.take k), h⟩) else none

private lemma findPrefixInFinset_some {α : Type u} [DecidableEq α]
    {C : Finset (FreeMonoid α)} {w : List α} {k : ℕ} {u : { u : FreeMonoid α // u ∈ C }}
    (h : findPrefixInFinset C w = some (k, u)) :
    0 < k ∧ k ≤ w.length ∧ u.val = ofList (w.take k) := by
  rw [findPrefixInFinset, List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, k', _, hmem, hsome, _⟩
  have hkmem : k' ∈ List.range' 1 w.length := by rw [hmem]; simp
  rcases List.mem_range'.mp hkmem with ⟨i, hi, rfl⟩
  by_cases hc : ofList (w.take (1 + 1 * i)) ∈ C
  · rw [dite_eq_left_of_eq_true (eq_true hc), Option.some.injEq] at hsome
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsome
    exact ⟨by omega, by omega, rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false hc)] at hsome; cases hsome

private lemma findPrefixInFinset_none {α : Type u} [DecidableEq α]
    {C : Finset (FreeMonoid α)} {w : List α} (h : findPrefixInFinset C w = none)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length) : ofList (w.take k) ∉ C := by
  rw [findPrefixInFinset, List.findSome?_eq_none_iff] at h
  have hnone := h k (List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩)
  intro hc
  rw [dite_eq_left_of_eq_true (eq_true hc)] at hnone
  cases hnone

private def adjanDecomposePieces {α : Type u} [DecidableEq α]
    (C : Finset (FreeMonoid α)) (w : List α) : List { u : FreeMonoid α // u ∈ C } :=
  match findPrefixInFinset C w with
  | none => []
  | some (k, u) =>
    if _hk : 0 < k ∧ k ≤ w.length then u :: adjanDecomposePieces C (w.drop k) else []
termination_by w.length
decreasing_by
  rw [List.length_drop]
  omega

private lemma adjanDecomposePieces_eq_of_isPrefixCode {α : Type u} [DecidableEq α]
    {C : Finset (FreeMonoid α)} (hC : IsPrefixCode (C : Set (FreeMonoid α)))
    (L : List (FreeMonoid α)) (hL : ∀ u ∈ L, u ∈ C) :
    (adjanDecomposePieces C L.prod.toList).map Subtype.val = L := by
  induction L with
  | nil =>
    have hnone : findPrefixInFinset C ([] : List α) = none := by rw [findPrefixInFinset]; rfl
    rw [List.prod_nil, toList_one]
    unfold adjanDecomposePieces
    rw [hnone]
    rfl
  | cons u us ih =>
    have huC : u ∈ C := hL u List.mem_cons_self
    have husC : ∀ x ∈ us, x ∈ C := fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    have hu1 : u ≠ 1 := fun h ↦ hC.1 (h ▸ huC)
    have hulen : 1 ≤ u.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hu1 (eq_one_of_toList_length_zero_comp h0)
    let w := (u :: us).prod.toList
    have hw_eq : w = u.toList ++ us.prod.toList := by simp only [w, List.prod_cons, toList_mul]
    have hule : u.toList.length ≤ w.length := by rw [hw_eq, List.length_append]; omega
    cases hfind : findPrefixInFinset C w with
    | none =>
      exfalso
      apply findPrefixInFinset_none hfind hulen hule
      rw [hw_eq, List.take_left, ofList_toList]; exact huC
    | some p =>
      rcases p with ⟨k, v⟩
      obtain ⟨hk1, hk2, hv_eq⟩ := findPrefixInFinset_some hfind
      have hprod : v.val * ofList (w.drop k) = u * us.prod := by
        rw [hv_eq, ← ofList_append, List.take_append_drop, ← List.prod_cons]
      have hvu : v.val = u := eq_of_isPrefixCode_mul hC v.property huC hprod
      have hk_eq : k = u.toList.length := by
        have h1 := congrArg toList (hv_eq.symm.trans hvu)
        rw [toList_ofList] at h1
        have hlen := congrArg List.length h1
        rwa [List.length_take, min_eq_left hk2] at hlen
      have hdrop : w.drop k = us.prod.toList := by rw [hk_eq, hw_eq, List.drop_left]
      change (adjanDecomposePieces C w).map Subtype.val = u :: us
      unfold adjanDecomposePieces
      rw [hfind]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk1, hk2⟩), List.map_cons, hvu, hdrop, ih husC]

/-- Computable Adjan–Lallement decomposition of `r` as a list of pieces typed in the computable
code subtype `{ u : FreeMonoid α // u ∈ lallementCode [r] }`. -/
def adjanDecomposeSubtype {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    List { u : FreeMonoid α // u ∈ lallementCode [r] } :=
  adjanDecomposePieces (lallementCode [r]) r.toList

/-- Computable Adjan–Lallement decomposition of a single relator `r` into its minimal invertible
pieces from `lallementCode [r]`. -/
def adjanDecompose {α : Type u} [DecidableEq α] (r : FreeMonoid α) : List (FreeMonoid α) :=
  (adjanDecomposeSubtype r).map Subtype.val

/-- Definitional unfolding of `FreeMonoid.adjanDecompose` in terms of
`FreeMonoid.adjanDecomposeSubtype`. -/
theorem adjanDecompose_def {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    adjanDecompose r = (adjanDecomposeSubtype r).map Subtype.val := by
  unfold adjanDecompose; rfl

/-- Mapping `Subtype.val` across `adjanDecomposeSubtype r` yields `adjanDecompose r`. -/
theorem adjanDecomposeSubtype_map_val {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    (adjanDecomposeSubtype r).map Subtype.val = adjanDecompose r := by
  unfold adjanDecompose; rfl

/-- **Correctness of the computable Adjan–Lallement decomposition**: `FreeMonoid.adjanDecompose r`
equals the exact list `FreeMonoid.minInvertiblePieces (SpecialMonoid.mk {r}) r _` of minimal
invertible pieces of `r`. -/
theorem adjanDecompose_eq_minInvertiblePieces {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    adjanDecompose r =
      minInvertiblePieces (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) r
        (by rw [SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one) := by
  have hset : ({w : FreeMonoid α | w ∈ ([r] : List (FreeMonoid α))} : Set (FreeMonoid α)) =
      {r} := by ext w; simp
  have hlal : (lallementCode [r] : Set (FreeMonoid α)) = adjanCode ({r} : Set (FreeMonoid α)) := by
    simpa only [hset] using lallementCode_eq_adjanCode [r]
  have hpc : IsPrefixCode (lallementCode [r] : Set (FreeMonoid α)) := by
    rw [hlal]; exact (isBiprefixCode_adjanCode {r}).1
  let hw : IsUnit (SpecialMonoid.mk ({r} : Set (FreeMonoid α)) r) := by
    rw [SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one
  let L := minInvertiblePieces (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) r hw
  have hL : ∀ u ∈ L, u ∈ lallementCode [r] := fun u hu ↦ by
    rw [← Finset.mem_coe, hlal, SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces]
    exact ⟨r, Set.mem_singleton r, hu⟩
  have hr_eq : r.toList = L.prod.toList := congrArg toList (minInvertiblePieces_prod hw).symm
  rw [adjanDecompose_def, adjanDecomposeSubtype, hr_eq]
  exact adjanDecomposePieces_eq_of_isPrefixCode hpc L hL

/-- The computable decomposition `adjanDecompose r` multiplies to `r`. -/
@[simp] theorem adjanDecompose_prod {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    (adjanDecompose r).prod = r := by
  rw [adjanDecompose_eq_minInvertiblePieces r, minInvertiblePieces_prod]

/-- Every factor in `adjanDecompose r` belongs to `lallementCode [r]`. -/
theorem adjanDecompose_mem {α : Type u} [DecidableEq α] (r : FreeMonoid α) {u : FreeMonoid α}
    (hu : u ∈ adjanDecompose r) : u ∈ lallementCode [r] := by
  rw [adjanDecompose_def] at hu
  rcases List.mem_map.mp hu with ⟨v, _, rfl⟩; exact v.property

/-- Every factor in `adjanDecompose r` is minimal invertible in `SpecialMonoid {r}`. -/
theorem adjanDecompose_isMinimalInvertible {α : Type u} [DecidableEq α] (r : FreeMonoid α)
    {u : FreeMonoid α} (hu : u ∈ adjanDecompose r) :
    IsMinimalInvertible (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) u := by
  rw [adjanDecompose_eq_minInvertiblePieces r] at hu
  exact isMinimalInvertible_of_mem_minInvertiblePieces _ hu

/-- A word belongs to `adjanDecompose r` if and only if it belongs to `lallementCode [r]`. -/
theorem mem_adjanDecompose_iff {α : Type u} [DecidableEq α] {r u : FreeMonoid α} :
    u ∈ adjanDecompose r ↔ u ∈ lallementCode [r] := by
  refine ⟨adjanDecompose_mem r, fun hu ↦ ?_⟩
  have hset : ({w : FreeMonoid α | w ∈ ([r] : List (FreeMonoid α))} : Set (FreeMonoid α)) =
      {r} := by ext w; simp
  have hu_code : u ∈ adjanCode ({r} : Set (FreeMonoid α)) := by
    rw [← hset, ← lallementCode_eq_adjanCode [r]]; exact hu
  let Lc : List (adjanCode ({r} : Set (FreeMonoid α))) :=
    (adjanDecomposeSubtype r).map fun v ↦
      ⟨v.val, by rw [← hset, ← lallementCode_eq_adjanCode [r]]; exact v.property⟩
  have hLc_prod : (Lc.map Subtype.val).prod = r := by
    have hmap : Lc.map Subtype.val = (adjanDecomposeSubtype r).map Subtype.val := by
      dsimp only [Lc]; rw [List.map_map]; rfl
    rw [hmap, adjanDecomposeSubtype_map_val, adjanDecompose_prod]
  have hmem := mem_adjanCode_factorization r hLc_prod ⟨u, hu_code⟩
  rw [adjanDecompose_def]
  dsimp only [Lc] at hmem
  rcases List.mem_map.mp hmem with ⟨v, hv, hveq⟩
  exact List.mem_map.mpr ⟨v, hv, congrArg Subtype.val hveq⟩

end AdjanDecomposition

section ComputableOneRelator

open SpecialMonoid

/-- Computable generator alphabet `{ u : FreeMonoid α // u ∈ lallementCode [r] }` output by
Adjan–Lallement's algorithm on a one-relator special monoid `SpecialMonoid {r}`. -/
abbrev AdjanComputableAlphabet {α : Type u} [DecidableEq α] (r : FreeMonoid α) : Type u :=
  { u : FreeMonoid α // u ∈ FreeMonoid.lallementCode [r] }

/-- Computable one-relator word in `FreeGroup (AdjanComputableAlphabet r)` obtained from
`PaperLib.GroupTheory.Semigroup.adjanDecomposeSubtype r`. -/
def adjanComputableRelator {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    FreeGroup (AdjanComputableAlphabet r) :=
  ((adjanDecomposeSubtype r).map FreeGroup.of).prod

/-- Definitional unfolding of `PaperLib.GroupTheory.Semigroup.adjanComputableRelator`. -/
theorem adjanComputableRelator_def {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    adjanComputableRelator r = ((adjanDecomposeSubtype r).map FreeGroup.of).prod := by
  unfold adjanComputableRelator; rfl

/-- Computable one-relator presented group output by Adjan's algorithm for `SpecialMonoid {r}`. -/
abbrev AdjanComputableGroup {α : Type u} [DecidableEq α] (r : FreeMonoid α) : Type u :=
  PresentedGroup ({adjanComputableRelator r} : Set (FreeGroup (AdjanComputableAlphabet r)))

private lemma freeGroup_lift_prod_map_of_comp {β : Type u} {G : Type*} [Group G]
    (f : β → G) (L : List β) :
    FreeGroup.lift f (L.map FreeGroup.of).prod = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, FreeGroup.lift_apply_of, ih,
      List.map_cons, List.prod_cons]

private lemma presentedGroup_mk_map_of_comp {β : Type u} {S : Set (FreeGroup β)} (L : List β) :
    (L.map fun b ↦ PresentedGroup.of (rels := S) b).prod =
      PresentedGroup.mk S (L.map FreeGroup.of).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul]; rfl

private lemma presentedGroup_hom_ext_comp {β : Type u} {S : Set (FreeGroup β)}
    {G : Type*} [Group G] {φ ψ : PresentedGroup S →* G}
    (h : ∀ b : β, φ (PresentedGroup.of b) = ψ (PresentedGroup.of b)) : φ = ψ := by
  apply MonoidHom.ext; intro x
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective S x
  induction w using FreeGroup.induction_on with
  | one => simp
  | of b => exact h b
  | inv_of b => simp only [map_inv]; exact congrArg Inv.inv (h b)
  | mul a b iha ihb => simp only [map_mul]; rw [iha, ihb]

private lemma mem_relatorMinimalPieces_of_mem_lallementCode {α : Type u} [DecidableEq α]
    {r u : FreeMonoid α} (hu : u ∈ FreeMonoid.lallementCode [r]) :
    u ∈ relatorMinimalPieces ({r} : Set (FreeMonoid α)) := by
  have hset : ({w : FreeMonoid α | w ∈ ([r] : List (FreeMonoid α))} : Set (FreeMonoid α)) =
      {r} := by ext w; simp
  rw [← adjan_adjanCode_eq_relatorMinimalPieces r, ← hset, ← FreeMonoid.lallementCode_eq_adjanCode]
  exact hu

private lemma isUnit_of_mem_lallementCode {α : Type u} [DecidableEq α]
    {r u : FreeMonoid α} (hu : u ∈ FreeMonoid.lallementCode [r]) :
    IsUnit (mk ({r} : Set (FreeMonoid α)) u) := by
  rcases mem_relatorMinimalPieces_of_mem_lallementCode hu with ⟨_, hr, hu'⟩
  exact (FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hu').2.1

private noncomputable def adjanComputableGenMap {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    AdjanComputableAlphabet r → (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  fun u ↦ (isUnit_of_mem_lallementCode u.property).unit

/-- Canonical homomorphism `AdjanComputableGroup r →* (SpecialMonoid {r})ˣ` sending each
computed piece `u ∈ lallementCode [r]` to `mk {r} u.1`. -/
noncomputable def adjanComputableHom {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    AdjanComputableGroup r →* (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  PresentedGroup.toGroup (f := adjanComputableGenMap r) fun w hw ↦ by
    rcases hw with rfl
    apply Units.ext
    have hprod : ∀ K : List (AdjanComputableAlphabet r),
        ((K.map (adjanComputableGenMap r)).prod : SpecialMonoid ({r} : Set (FreeMonoid α))) =
          mk ({r} : Set (FreeMonoid α)) (K.map Subtype.val).prod := by
      intro K; induction K with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons,
          map_mul]
        rfl
    rw [adjanComputableRelator_def, freeGroup_lift_prod_map_of_comp, hprod,
      adjanDecomposeSubtype_map_val, adjanDecompose_prod,
      mk_eq_one_of_mem (Set.mem_singleton r), Units.val_one]

@[simp] theorem adjanComputableHom_of {α : Type u} [DecidableEq α] (r : FreeMonoid α)
    (u : AdjanComputableAlphabet r) :
    ((adjanComputableHom r (PresentedGroup.of u) :
        (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ) :
      SpecialMonoid ({r} : Set (FreeMonoid α))) =
      mk ({r} : Set (FreeMonoid α)) u.val := by
  dsimp only [adjanComputableHom]; rw [PresentedGroup.toGroup.of]; rfl

/-- Unconditional bijectivity of `adjanComputableHom r` (Adjan 1966; proved under standard Lean
axioms): the computable one-relator presentation `AdjanComputableGroup r` is canonically
isomorphic to `(SpecialMonoid {r})ˣ`. -/
theorem bijective_adjanComputableHom {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    Function.Bijective (adjanComputableHom r) := by
  let R₁ : Set (FreeMonoid α) := {r}
  let hw : IsUnit (mk R₁ r) := by rw [mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one
  let L := FreeMonoid.minInvertiblePieces (mk R₁) r hw
  let Ls : List (relatorMinimalPieces R₁) :=
    L.attach.map fun u ↦ ⟨u.val, ⟨r, Set.mem_singleton r, u.property⟩⟩
  have hset : ({w : FreeMonoid α | w ∈ ([r] : List (FreeMonoid α))} : Set (FreeMonoid α)) =
      {r} := by ext w; simp
  have hlal_eq : (FreeMonoid.lallementCode [r] : Set (FreeMonoid α)) =
      relatorMinimalPieces ({r} : Set (FreeMonoid α)) := by
    rw [← adjan_adjanCode_eq_relatorMinimalPieces r, ← hset,
      ← FreeMonoid.lallementCode_eq_adjanCode]
  let eAlpha : AdjanComputableAlphabet r ≃ relatorMinimalPieces R₁ :=
    { toFun := fun u ↦ ⟨u.val, by change u.val ∈ relatorMinimalPieces {r}; rw [← hlal_eq]; exact
        u.property⟩
      invFun := fun v ↦
        ⟨v.val, by change v.val ∈
            (FreeMonoid.lallementCode [r] : Set _); rw [hlal_eq]; exact v.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hlist_eq : (adjanDecomposeSubtype r).map eAlpha = Ls := by
    apply (List.map_injective_iff.mpr Subtype.val_injective)
    rw [List.map_map, show Subtype.val ∘ eAlpha = Subtype.val from rfl,
      adjanDecomposeSubtype_map_val, adjanDecompose_eq_minInvertiblePieces]
    dsimp only [Ls]; rw [List.map_map]
    simpa only [id_eq, Function.comp_def, List.map_id] using
      (List.attach_map_val (l := L) (f := id)).symm
  have hword : adjanOneRelatorWord r = (Ls.map FreeGroup.of).prod := by
    simp only [adjanOneRelatorWord_def, Ls, List.map_map]; rfl
  let toOne : AdjanComputableGroup r →* AdjanOneRelatorGroup r :=
    PresentedGroup.toGroup (f := fun u ↦ PresentedGroup.of (eAlpha u)) fun w hw' ↦ by
      rcases hw' with rfl
      rw [adjanComputableRelator_def, freeGroup_lift_prod_map_of_comp]
      have hmap : ((adjanDecomposeSubtype r).map
            fun u ↦ PresentedGroup.of (rels := {adjanOneRelatorWord r}) (eAlpha u)).prod =
          (Ls.map fun v ↦ PresentedGroup.of (rels := {adjanOneRelatorWord r}) v).prod := by
        rw [← hlist_eq, List.map_map]; rfl
      rw [hmap, presentedGroup_mk_map_of_comp, ← hword]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  let fromOne : AdjanOneRelatorGroup r →* AdjanComputableGroup r :=
    PresentedGroup.toGroup (f := fun v ↦ PresentedGroup.of (eAlpha.symm v)) fun w hw' ↦ by
      rcases hw' with rfl
      have hmap : Ls.map eAlpha.symm = adjanDecomposeSubtype r := by
        rw [← hlist_eq, List.map_map]
        simpa only [Function.comp_def, Equiv.symm_apply_apply] using
          List.map_id' (adjanDecomposeSubtype r)
      rw [hword, freeGroup_lift_prod_map_of_comp]
      have hmap2 : (Ls.map fun v ↦ PresentedGroup.of (rels := {adjanComputableRelator r})
            (eAlpha.symm v)).prod =
          ((adjanDecomposeSubtype r).map
            fun u ↦ PresentedGroup.of (rels := {adjanComputableRelator r}) u).prod := by
        rw [← hmap]; dsimp only [Ls]; simp only [List.map_map, Function.comp_def]
      rw [hmap2, presentedGroup_mk_map_of_comp, ← adjanComputableRelator_def]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hL : fromOne.comp toOne = MonoidHom.id _ := presentedGroup_hom_ext_comp fun u ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have h1 : toOne (PresentedGroup.of u) = PresentedGroup.of (eAlpha u) := by
      dsimp only [toOne]; rw [PresentedGroup.toGroup.of]
    have h2 : fromOne (PresentedGroup.of (eAlpha u)) = PresentedGroup.of u := by
      dsimp only [fromOne]; rw [PresentedGroup.toGroup.of, Equiv.symm_apply_apply]
    rw [h1, h2]
  have hR : toOne.comp fromOne = MonoidHom.id _ := presentedGroup_hom_ext_comp fun v ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have h1 : fromOne (PresentedGroup.of v) = PresentedGroup.of (eAlpha.symm v) := by
      dsimp only [fromOne]; rw [PresentedGroup.toGroup.of]
    have h2 : toOne (PresentedGroup.of (eAlpha.symm v)) = PresentedGroup.of v := by
      dsimp only [toOne]; rw [PresentedGroup.toGroup.of, Equiv.apply_symm_apply]
    rw [h1, h2]
  have hbij_toOne : Function.Bijective toOne :=
    Function.bijective_iff_has_inverse.mpr ⟨fromOne, DFunLike.congr_fun hL, DFunLike.congr_fun hR⟩
  have hcomp : (adjanOneRelatorHom r).comp toOne = adjanComputableHom r :=
    presentedGroup_hom_ext_comp fun u ↦ Units.ext <| by
      have hto : toOne (PresentedGroup.of u) = PresentedGroup.of (eAlpha u) := by
        dsimp only [toOne]; rw [PresentedGroup.toGroup.of]
      rw [MonoidHom.comp_apply, hto, adjanOneRelatorHom_of, adjanComputableHom_of]; rfl
  rw [← hcomp]
  exact (bijective_adjanOneRelatorHom r).comp hbij_toOne

/-- Canonical group isomorphism `AdjanComputableGroup r ≃* (SpecialMonoid {r})ˣ` from the
computable one-relator presentation produced by Adjan's algorithm. -/
noncomputable def adjanComputableEquiv {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    AdjanComputableGroup r ≃* (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  MulEquiv.ofBijective (adjanComputableHom r) (bijective_adjanComputableHom r)

/-- Evaluation of `adjanComputableEquiv r` as `adjanComputableHom r`. -/
@[simp] theorem adjanComputableEquiv_apply {α : Type u} [DecidableEq α] (r : FreeMonoid α)
    (g : AdjanComputableGroup r) :
    adjanComputableEquiv r g = adjanComputableHom r g := by
  unfold adjanComputableEquiv; rfl

/-- Evaluation of `adjanComputableEquiv r` on a computable piece generator `u`. -/
theorem adjanComputableEquiv_of {α : Type u} [DecidableEq α] (r : FreeMonoid α)
    (u : AdjanComputableAlphabet r) :
    ((adjanComputableEquiv r (PresentedGroup.of u) :
        (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ) :
      SpecialMonoid ({r} : Set (FreeMonoid α))) =
      mk ({r} : Set (FreeMonoid α)) u.val := by
  rw [adjanComputableEquiv_apply, adjanComputableHom_of]

/-- Inverse evaluation of `(adjanComputableEquiv r).symm` on a unit representing `mk {r} u.1`. -/
theorem adjanComputableEquiv_symm_of {α : Type u} [DecidableEq α] (r : FreeMonoid α)
    (u : AdjanComputableAlphabet r)
    {x : (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ}
    (hx : (x : SpecialMonoid ({r} : Set (FreeMonoid α))) =
      mk ({r} : Set (FreeMonoid α)) u.val) :
    (adjanComputableEquiv r).symm x = PresentedGroup.of u := by
  rw [(adjanComputableEquiv r).symm_apply_eq]
  apply Units.ext
  rw [hx, adjanComputableEquiv_apply, adjanComputableHom_of]

end ComputableOneRelator

end PaperLib.GroupTheory.Semigroup

end
