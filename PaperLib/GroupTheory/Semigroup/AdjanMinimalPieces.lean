module

public import PaperLib.GroupTheory.Semigroup.SpecialMonoid

import PaperLib.GroupTheory.OneRelator.Magnus
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Adjan's Overlap Code Theorem for One-Relator Special Monoids

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) Adjan's theorem identifying the overlap code `FreeMonoid.adjanCode {r}` of a
one-relator special monoid `SpecialMonoid {r}` with its minimal invertible pieces
`SpecialMonoid.relatorMinimalPieces {r}` (via Zhang's 1992 proof combining Magnus's Freiheitssatz
with a convergent modulo-$G$ string rewriting system).

## Main results

* `PaperLib.GroupTheory.Semigroup.hasPropertyA_closure_adjanCode_factorization`: every list of
  elements of `FreeMonoid.adjanCode {r}` generates a submonoid satisfying property $(\mathcal{A})$.
* `PaperLib.GroupTheory.Semigroup.mem_adjanCode_factorization`: every element of
  `FreeMonoid.adjanCode {r}` occurs in every factorization `L` of `r` in `FreeMonoid.adjanCode {r}`.
* `PaperLib.GroupTheory.Semigroup.isMinimalInvertible_of_mem_adjanCode_singleton`,
  `PaperLib.GroupTheory.Semigroup.injOn_mk_adjanCode_singleton`,
  `PaperLib.GroupTheory.Semigroup.injOn_mk_relatorMinimalPieces_singleton`:
  every word in `FreeMonoid.adjanCode {r}` is minimal invertible in `SpecialMonoid {r}`, and
  distinct code words represent distinct units.
* `PaperLib.GroupTheory.Semigroup.adjanCode_singleton_eq_relatorMinimalPieces`:
  `FreeMonoid.adjanCode {r} = SpecialMonoid.relatorMinimalPieces {r}`.

## References

* S. I. Adjan (1966), *Defining relations and algorithmic problems for groups and semigroups*,
  Trudy Mat. Inst. Steklov. 85, Chapter III, Theorem 7.
* L. Zhang (1992), *A short proof of a theorem of Adjan*, Proc. Amer. Math. Soc. 116, 1–3.
-/

public section

universe u

namespace PaperLib.GroupTheory.Semigroup

section FreeMonoidSide

open _root_.FreeMonoid
open PaperLib.FreeMonoid

/-! ### 1. Factorizations in `adjanCode {r}` and the Base Case `r = 1` -/

private lemma eq_one_of_toList_length_zero {α : Type u} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp h)

private lemma toList_length_pos_of_ne_one {α : Type u} {w : FreeMonoid α} (hw : w ≠ 1) :
    0 < w.toList.length := Nat.pos_of_ne_zero fun h0 ↦ hw (eq_one_of_toList_length_zero h0)

private lemma eq_one_of_mul_eq_one {α : Type u} {u v : FreeMonoid α} (h : u * v = 1) :
    u = 1 ∧ v = 1 := by
  have hlen : u.toList.length + v.toList.length = 0 := by
    simpa only [toList_mul, List.length_append, toList_one, List.length_nil] using
      congrArg (fun w : FreeMonoid α ↦ w.toList.length) h
  exact ⟨eq_one_of_toList_length_zero (by omega), eq_one_of_toList_length_zero (by omega)⟩

private lemma hasPropertyA_bot (α : Type u) : HasPropertyA (⊥ : Submonoid (FreeMonoid α)) := by
  intro a b c hab hbc; rw [Submonoid.mem_bot] at hab hbc ⊢
  obtain ⟨rfl, rfl⟩ := eq_one_of_mul_eq_one hab; obtain ⟨_, rfl⟩ := eq_one_of_mul_eq_one hbc
  exact ⟨rfl, rfl, rfl⟩

private lemma adjanClosure_singleton_one (α : Type u) :
    adjanClosure ({(1 : FreeMonoid α)} : Set (FreeMonoid α)) = ⊥ :=
  le_antisymm
    ((adjanClosure_le_iff (hasPropertyA_bot α)).mpr (Set.singleton_subset_iff.mpr rfl)) bot_le

private lemma adjanCode_singleton_one (α : Type u) :
    adjanCode ({(1 : FreeMonoid α)} : Set (FreeMonoid α)) = ∅ := by
  rw [adjanCode_def, adjanClosure_singleton_one]; ext u
  simp only [mem_irreducibleBase_iff, Submonoid.mem_bot, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl, hne, _⟩; exact hne rfl

private lemma val_freeMonoidEquivAdjanClosure {α : Type u} (R : Set (FreeMonoid α))
    (w : FreeMonoid (adjanCode R)) :
    ((freeMonoidEquivAdjanClosure R w : adjanClosure R) : FreeMonoid α) =
      (w.toList.map Subtype.val).prod := by
  suffices ∀ L : List (adjanCode R),
      ((freeMonoidEquivAdjanClosure R (ofList L) : adjanClosure R) : FreeMonoid α) =
        (L.map Subtype.val).prod by simpa only [ofList_toList] using this w.toList
  intro L; induction L with
  | nil => simp [ofList_nil]
  | cons c cs ih =>
    rw [ofList_cons, map_mul, Submonoid.coe_mul, freeMonoidEquivAdjanClosure_of, ih,
      List.map_cons, List.prod_cons]

private lemma prod_map_mem_closure_of_forall {α : Type u} {R : Set (FreeMonoid α)}
    {T : Submonoid (FreeMonoid α)} (L : List (adjanCode R)) (hL : ∀ d ∈ L, d.val ∈ T) :
    (L.map Subtype.val).prod ∈ T := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil]; exact T.one_mem
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons]
    exact T.mul_mem (hL d (List.mem_cons_self ..)) (ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))

private lemma mem_closure_adjanCode_factorization_iff {α : Type u} (r : FreeMonoid α)
    (L : List (adjanCode ({r} : Set (FreeMonoid α)))) :
    let C := adjanCode ({r} : Set (FreeMonoid α))
    let C₀ : Set (FreeMonoid α) := {c : FreeMonoid α | ∃ hc : c ∈ C, (⟨c, hc⟩ : C) ∈ L}
    ∀ (x : FreeMonoid α) (hx : x ∈ adjanClosure ({r} : Set (FreeMonoid α))),
      x ∈ Submonoid.closure C₀ ↔
        ∀ d ∈ ((freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))).symm ⟨x, hx⟩).toList,
          d ∈ L := by
  intro C C₀; let e := freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))
  have hCU : C₀ ⊆ (adjanClosure {r} : Set (FreeMonoid α)) := fun _ ⟨hc, _⟩ ↦ hc.1
  have hfwd : ∀ x ∈ Submonoid.closure C₀, ∀ hx : x ∈ adjanClosure {r},
      ∀ d ∈ (e.symm ⟨x, hx⟩).toList, d ∈ L := by
    intro x hxT; induction hxT using Submonoid.closure_induction with
    | mem z hz =>
      intro hzU; rcases hz with ⟨hc, hcL⟩
      have heq : e (of ⟨z, hc⟩) = ⟨z, hzU⟩ := Subtype.ext (freeMonoidEquivAdjanClosure_of _ _)
      have hsymm : e.symm ⟨z, hzU⟩ = of ⟨z, hc⟩ := by rw [← heq, e.symm_apply_apply]
      rw [hsymm, toList_of]; intro d hd; rw [List.mem_singleton] at hd; rwa [hd]
    | one =>
      intro h1U d hd; have h1 : (⟨1, h1U⟩ : adjanClosure {r}) = 1 := rfl
      rw [h1, map_one, toList_one] at hd; exact False.elim (List.not_mem_nil hd)
    | mul a b haT hbT iha ihb =>
      intro habU
      have haU : a ∈ adjanClosure {r} := Submonoid.closure_le.mpr hCU haT
      have hbU : b ∈ adjanClosure {r} := Submonoid.closure_le.mpr hCU hbT
      have hmul : (⟨a * b, habU⟩ : adjanClosure {r}) = ⟨a, haU⟩ * ⟨b, hbU⟩ := rfl
      rw [hmul, map_mul, toList_mul]; intro d hd
      exact (List.mem_append.mp hd).elim (iha haU d) (ihb hbU d)
  intro x hx; refine ⟨fun hxT ↦ hfwd x hxT hx, fun hall ↦ ?_⟩
  have hprod : x = ((e.symm ⟨x, hx⟩).toList.map Subtype.val).prod := by
    rw [← val_freeMonoidEquivAdjanClosure, e.apply_symm_apply]
  rw [hprod]
  exact prod_map_mem_closure_of_forall _ fun d hd ↦ Submonoid.subset_closure ⟨d.property, hall d hd⟩

/-- Every list `L` of words in `FreeMonoid.adjanCode {r}` generates a submonoid satisfying
property $(\mathcal{A})$. -/
theorem hasPropertyA_closure_adjanCode_factorization {α : Type u} (r : FreeMonoid α)
    (L : List (adjanCode ({r} : Set (FreeMonoid α)))) :
    HasPropertyA (Submonoid.closure
      {c : FreeMonoid α | ∃ hc : c ∈ adjanCode ({r} : Set (FreeMonoid α)),
        (⟨c, hc⟩ : _) ∈ L}) := by
  let C := adjanCode ({r} : Set (FreeMonoid α))
  let C₀ : Set (FreeMonoid α) := {c : FreeMonoid α | ∃ hc : c ∈ C, (⟨c, hc⟩ : C) ∈ L}
  have hle : Submonoid.closure C₀ ≤ adjanClosure ({r} : Set (FreeMonoid α)) :=
    Submonoid.closure_le.mpr fun _ ⟨hc, _⟩ ↦ hc.1
  intro a b c hab hbc
  obtain ⟨haU, hbU, hcU⟩ := hasPropertyA_adjanClosure {r} a b c (hle hab) (hle hbc)
  have hab_list := (mem_closure_adjanCode_factorization_iff r L (a * b) (hle hab)).mp hab
  have hbc_list := (mem_closure_adjanCode_factorization_iff r L (b * c) (hle hbc)).mp hbc
  have hab_eq : (⟨a * b, hle hab⟩ : adjanClosure {r}) = ⟨a, haU⟩ * ⟨b, hbU⟩ := rfl
  have hbc_eq : (⟨b * c, hle hbc⟩ : adjanClosure {r}) = ⟨b, hbU⟩ * ⟨c, hcU⟩ := rfl
  rw [hab_eq, map_mul, toList_mul] at hab_list; rw [hbc_eq, map_mul, toList_mul] at hbc_list
  exact ⟨(mem_closure_adjanCode_factorization_iff r L a haU).mpr fun d hd ↦
      hab_list d (List.mem_append_left _ hd),
    (mem_closure_adjanCode_factorization_iff r L b hbU).mpr fun d hd ↦
      hab_list d (List.mem_append_right _ hd),
    (mem_closure_adjanCode_factorization_iff r L c hcU).mpr fun d hd ↦
      hbc_list d (List.mem_append_right _ hd)⟩

/-- Every element of `FreeMonoid.adjanCode {r}` occurs in every factorization `L` of `r` in
`FreeMonoid.adjanCode {r}`. -/
theorem mem_adjanCode_factorization {α : Type u} (r : FreeMonoid α)
    {L : List (adjanCode ({r} : Set (FreeMonoid α)))} (hL : (L.map Subtype.val).prod = r)
    (c : adjanCode ({r} : Set (FreeMonoid α))) : c ∈ L := by
  let C := adjanCode ({r} : Set (FreeMonoid α))
  let C₀ : Set (FreeMonoid α) := {x : FreeMonoid α | ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ L}
  let e := freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))
  have hrT : r ∈ Submonoid.closure C₀ := by
    rw [← hL]; exact prod_map_mem_closure_of_forall L fun d hd ↦ Submonoid.subset_closure
        ⟨d.property, hd⟩
  have hUT : adjanClosure ({r} : Set (FreeMonoid α)) ≤ Submonoid.closure C₀ :=
    (adjanClosure_le_iff (hasPropertyA_closure_adjanCode_factorization r L)).mpr
      (Set.singleton_subset_iff.mpr hrT)
  have hlist := (mem_closure_adjanCode_factorization_iff r L c.val c.property.1).mp
      (hUT c.property.1)
  have heq : e (of c) = ⟨c.val, c.property.1⟩ := Subtype.ext (freeMonoidEquivAdjanClosure_of _ _)
  have hsymm : e.symm ⟨c.val, c.property.1⟩ = of c := by rw [← heq, e.symm_apply_apply]
  rw [hsymm, toList_of] at hlist; exact hlist c (List.mem_singleton_self c)

private lemma exists_adjanCode_factorization {α : Type u} (r : FreeMonoid α) :
    ∃ L : List (adjanCode ({r} : Set (FreeMonoid α))), (L.map Subtype.val).prod = r := by
  let w := (freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))).symm
    ⟨r, subset_adjanClosure {r} rfl⟩
  exact ⟨w.toList, by rw [← val_freeMonoidEquivAdjanClosure]; simp [w]⟩

/-! ### 2. Overlap-Freeness of Irreducible Bases and Freiheitssatz Injectivity -/

private lemma isOverlapFree_irreducibleBase {α : Type u} {T : Submonoid (FreeMonoid α)}
    (hT : HasPropertyA T) : IsOverlapFree (irreducibleBase T) := by
  intro w₁ hw₁ w₂ hw₂ a b c h1 h2 hb
  obtain ⟨haT, hbT, hcT⟩ := hT a b c (h1 ▸ hw₁.1) (h2 ▸ hw₂.1)
  exact ⟨(hw₁.2.2 a b h1 haT hbT).resolve_right hb,
    (hw₂.2.2 b c h2 hbT hcT).resolve_left hb⟩

private lemma exists_max_length_mem {α : Type u} {C : Set (FreeMonoid α)}
    (L : List C) (hL : L ≠ []) :
    ∃ cmax ∈ L, ∀ c ∈ L, c.val.toList.length ≤ cmax.val.toList.length := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self .., fun c hc ↦ by rw [List.mem_singleton.mp hc]⟩
    | cons y ys =>
      obtain ⟨m, hmL, hm⟩ := ih (List.cons_ne_nil y ys)
      by_cases hle : x.val.toList.length ≤ m.val.toList.length
      · refine ⟨m, List.mem_cons_of_mem _ hmL, fun c hc ↦ ?_⟩
        exact (List.mem_cons.mp hc).elim (fun h ↦ h ▸ hle) (hm c)
      · refine ⟨x, List.mem_cons_self .., fun c hc ↦ ?_⟩
        exact (List.mem_cons.mp hc).elim (fun h ↦ h ▸ le_rfl)
          (fun hc' ↦ (hm c hc').trans (le_of_not_ge hle))

private lemma length_le_prod_map_subtype_val {α : Type u} {C : Set (FreeMonoid α)}
    {L : List C} {c : C} (hc : c ∈ L) :
    c.val.toList.length ≤ (L.map Subtype.val).prod.toList.length := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hc)
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, toList_mul, List.length_append]
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · exact (ih hc').trans (Nat.le_add_left _ _)

private lemma freeGroup_prod_map_of {β : Type u} (L : List β) :
    (L.map FreeGroup.of).prod = FreeGroup.mk (L.map (·, true)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    change FreeGroup.mk [(x, true)] * FreeGroup.mk (xs.map (·, true)) = _
    rw [FreeGroup.mul_mk]; rfl

private lemma freeGroup_toWord_prod_map_of {β : Type u} [DecidableEq β] (L : List β) :
    (L.map FreeGroup.of).prod.toWord = L.map (·, true) := by
  rw [freeGroup_prod_map_of, FreeGroup.toWord_mk]
  exact (FreeGroup.isCyclicallyReduced_of_forall_snd_eq (fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)).isReduced.reduce_eq

private lemma freeMonoid_lift_of_freeGroup_injective {β : Type u} :
    Function.Injective (FreeMonoid.lift (FreeGroup.of : β → FreeGroup β)) := by
  classical
  intro x y hxy
  have hlift : ∀ z : FreeMonoid β,
      (FreeMonoid.lift (FreeGroup.of : β → FreeGroup β) z).toWord = z.toList.map (·, true) := by
    intro z
    have hz : FreeMonoid.lift (FreeGroup.of : β → FreeGroup β) z =
        (z.toList.map FreeGroup.of).prod := by
      simpa only [ofList_toList] using FreeMonoid.lift_ofList (FreeGroup.of : β → FreeGroup β) _
    rw [hz, freeGroup_toWord_prod_map_of]
  have hw := congrArg FreeGroup.toWord hxy; rw [hlift x, hlift y] at hw
  have hlist : x.toList = y.toList := by
    simpa only [List.map_map, Function.comp_def, List.map_id'] using congrArg (List.map Prod.fst) hw
  exact FreeMonoid.ext hlist

private def adjanRelatorWord {α : Type u} {r : FreeMonoid α}
    (L_r : List (adjanCode ({r} : Set (FreeMonoid α)))) :
    FreeGroup (adjanCode ({r} : Set (FreeMonoid α))) :=
  (L_r.map FreeGroup.of).prod

private abbrev AdjanGroup {α : Type u} (r : FreeMonoid α)
    (L_r : List (adjanCode ({r} : Set (FreeMonoid α)))) : Type u :=
  PresentedGroup ({adjanRelatorWord L_r} : Set (FreeGroup (adjanCode ({r} : Set (FreeMonoid α)))))

private noncomputable def evalInG {α : Type u} (r : FreeMonoid α)
    (L_r : List (adjanCode ({r} : Set (FreeMonoid α)))) :
    adjanClosure ({r} : Set (FreeMonoid α)) →* AdjanGroup r L_r :=
  let eqv := (freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))).symm.toMonoidHom
  (PresentedGroup.mk ({adjanRelatorWord L_r} : Set _)).comp
    ((FreeMonoid.lift FreeGroup.of).comp eqv)

private lemma evalInG_apply_adjanCode {α : Type u} (r : FreeMonoid α)
    (L_r : List (adjanCode ({r} : Set (FreeMonoid α))))
    (c : adjanCode ({r} : Set (FreeMonoid α))) :
    evalInG r L_r ⟨c.val, c.property.1⟩ = PresentedGroup.of c := by
  have heq : freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α)) (of c) =
      ⟨c.val, c.property.1⟩ :=
    Subtype.ext (freeMonoidEquivAdjanClosure_of _ _)
  have hsymm :
      (freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))).symm ⟨c.val, c.property.1⟩ =
          of c := by
    rw [← heq, MulEquiv.symm_apply_apply]
  change PresentedGroup.mk _ (FreeMonoid.lift FreeGroup.of ((freeMonoidEquivAdjanClosure _).symm
    ⟨c.val, c.property.1⟩)) = _
  rw [hsymm, FreeMonoid.lift_eval_of]; rfl

private lemma evalInG_injective_of_length_lt {α : Type u} (r : FreeMonoid α)
    {L_r : List (adjanCode ({r} : Set (FreeMonoid α)))}
    {cmax : adjanCode ({r} : Set (FreeMonoid α))} (hcmax : cmax ∈ L_r)
    {u₁ u₂ : adjanClosure ({r} : Set (FreeMonoid α))}
    (hu₁ : u₁.val.toList.length < cmax.val.toList.length)
    (hu₂ : u₂.val.toList.length < cmax.val.toList.length)
    (heq : evalInG r L_r u₁ = evalInG r L_r u₂) : u₁ = u₂ := by
  classical
  let C := adjanCode ({r} : Set (FreeMonoid α))
  have hcr : FreeGroup.IsCyclicallyReduced (adjanRelatorWord L_r).toWord := by
    rw [adjanRelatorWord, freeGroup_toWord_prod_map_of]
    exact FreeGroup.isCyclicallyReduced_of_forall_snd_eq fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  have hmem : cmax ∈ (adjanRelatorWord L_r).toWord.map Prod.fst := by
    rw [adjanRelatorWord, freeGroup_toWord_prod_map_of]
    simpa only [List.map_map, Function.comp_def, List.map_id'] using hcmax
  have hfrei := PresentedGroup.magnus_freiheitssatz hcr hmem
  let liftAvoid : ∀ (u : adjanClosure ({r} : Set (FreeMonoid α))),
      u.val.toList.length < cmax.val.toList.length →
      {w : FreeMonoid {c : C // c ≠ cmax} //
        FreeMonoid.map Subtype.val w = (freeMonoidEquivAdjanClosure {r}).symm u} := by
    intro u hu; let wu := (freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))).symm u
    have hnot : ∀ c ∈ wu.toList, c ≠ cmax := by
      intro c hc hceq; subst hceq; have hlen := length_le_prod_map_subtype_val hc
      rw [← val_freeMonoidEquivAdjanClosure, MulEquiv.apply_symm_apply] at hlen; omega
    refine ⟨ofList (wu.toList.attach.map fun ⟨c, hc⟩ ↦ ⟨c, hnot c hc⟩), ?_⟩
    rw [← ofList_map, List.map_map]
    have hmap : List.map (Subtype.val ∘ fun x : {c : C // c ∈ wu.toList} ↦
        (⟨x.val, hnot x.val x.property⟩ : {c : C // c ≠ cmax})) wu.toList.attach = wu.toList := by
      change List.map (fun x : {c : C // c ∈ wu.toList} ↦ id (x : C)) wu.toList.attach = wu.toList
      rw [List.attach_map_val, List.map_id]
    rw [hmap, ofList_toList]
  obtain ⟨w₁, hw₁⟩ := liftAvoid u₁ hu₁; obtain ⟨w₂, hw₂⟩ := liftAvoid u₂ hu₂
  have hdiag : ∀ w : FreeMonoid {c : C // c ≠ cmax},
      FreeGroup.lift (fun x : {c : C // c ≠ cmax} ↦ (PresentedGroup.of x.val : AdjanGroup r L_r))
        (FreeMonoid.lift FreeGroup.of w) =
      PresentedGroup.mk {adjanRelatorWord L_r}
        (FreeMonoid.lift FreeGroup.of (FreeMonoid.map Subtype.val w)) := by
    intro w; induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul x xs ih =>
      simp only [map_mul, FreeMonoid.lift_eval_of, FreeGroup.lift_apply_of, map_of]; rw [ih]; rfl
  have hfg : FreeMonoid.lift (FreeGroup.of : {c : C // c ≠ cmax} → _) w₁ =
      FreeMonoid.lift (FreeGroup.of : {c : C // c ≠ cmax} → _) w₂ := by
    apply hfrei; rw [hdiag w₁, hdiag w₂, hw₁, hw₂]; exact heq
  exact (freeMonoidEquivAdjanClosure {r}).symm.injective
    (by rw [← hw₁, ← hw₂, freeMonoid_lift_of_freeGroup_injective hfg])

/-! ### 3. Compression and Expansion Modulo $G$ -/

private lemma dite_classical_true {γ : Sort*} {P : Prop} {t : P → γ} {e : ¬ P → γ} (hp : P) :
    @dite γ P (Classical.propDecidable P) t e = t hp :=
  dite_eq_left_of_eq_true (eq_true hp)

private lemma dite_classical_false {γ : Sort*} {P : Prop} {t : P → γ} {e : ¬ P → γ} (hp : ¬ P) :
    @dite γ P (Classical.propDecidable P) t e = e hp :=
  dite_eq_right_of_eq_false (eq_false hp)

private lemma exists_longest_prefix {α : Type u} (P : List α → Prop) (s : List α)
    (hbnd : ∀ u, P u → u.length ≤ s.length) (hex : ∃ u, P u) :
    ∃ u₀, P u₀ ∧ ∀ u, P u → u.length ≤ u₀.length := by
  classical
  have hexn : ∃ n : ℕ, ∀ u, P u → u.length ≤ n := ⟨s.length, hbnd⟩
  let m := Nat.find hexn
  have hm : ∀ u, P u → u.length ≤ m := Nat.find_spec hexn
  by_cases hm0 : m = 0
  · rcases hex with ⟨u₁, hu₁⟩
    exact ⟨u₁, hu₁, fun u hu ↦ by have := hm u hu; omega⟩
  · have hlt : ¬ ∀ u, P u → u.length ≤ m - 1 :=
      Nat.find_min hexn (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
    push Not at hlt
    rcases hlt with ⟨u₀, hu₀, _⟩
    exact ⟨u₀, hu₀, fun u hu ↦ (hm u hu).trans (by omega)⟩

private def compressPred {α : Type u} (U : Submonoid (FreeMonoid α))
    (k : ℕ) (l u : List α) : Prop :=
  u ≠ [] ∧ u.length < k ∧ u <+: l ∧ ofList u ∈ U

private noncomputable def longestCompressPrefix {α : Type u}
    (U : Submonoid (FreeMonoid α)) (k : ℕ) (l : List α)
    (h : ∃ u, compressPred U k l u) : List α :=
  (exists_longest_prefix (compressPred U k l) l
    (fun _ hu ↦ by rcases hu.2.2.1 with ⟨t, rfl⟩; simp) h).choose

private lemma longestCompressPrefix_spec {α : Type u}
    (U : Submonoid (FreeMonoid α)) (k : ℕ) (l : List α)
    (h : ∃ u, compressPred U k l u) :
    compressPred U k l (longestCompressPrefix U k l h) ∧
      ∀ u, compressPred U k l u → u.length ≤ (longestCompressPrefix U k l h).length :=
  (exists_longest_prefix (compressPred U k l) l
    (fun _ hu ↦ by rcases hu.2.2.1 with ⟨t, rfl⟩; simp) h).choose_spec

private noncomputable def compressU {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (k : ℕ) (l : List α) :
    FreeMonoid (G ⊕ α) :=
  @dite _ (l = []) (Classical.propDecidable _) (fun _ ↦ 1) fun hl ↦
    @dite _ (∃ u, compressPred U k l u) (Classical.propDecidable _)
      (fun h ↦
        let u₀ := longestCompressPrefix U k l h
        have hu₀ := (longestCompressPrefix_spec U k l h).1
        of (Sum.inl (valG ⟨ofList u₀, hu₀.2.2.2⟩)) * compressU U valG k (l.drop u₀.length))
      (fun _ ↦ of (Sum.inr (l.head hl)) * compressU U valG k l.tail)
termination_by l.length
decreasing_by
  · have hu₀ := (longestCompressPrefix_spec U k l h).1
    rcases hu₀.2.2.1 with ⟨t, ht⟩
    have hpos : 0 < (longestCompressPrefix U k l h).length := List.length_pos_of_ne_nil hu₀.1
    have hlen : l.length = (longestCompressPrefix U k l h).length + t.length := by
      simpa only [List.length_append] using congrArg List.length ht.symm
    rw [List.length_drop]; omega
  · cases l with
    | nil => exact False.elim (hl rfl)
    | cons _ _ => simp

private lemma compressU_nil {α G : Type u} (U : Submonoid (FreeMonoid α))
    (valG : U → G) (k : ℕ) : compressU U valG k [] = 1 := by
  rw [compressU, dite_classical_true rfl]

private lemma compressU_pos {α G : Type u} (U : Submonoid (FreeMonoid α))
    (valG : U → G) (k : ℕ) {l : List α} (hl : l ≠ [])
    (h : ∃ u, compressPred U k l u) :
    ∃ u₀ t : List α, u₀ ≠ [] ∧ u₀.length < k ∧ u₀ ++ t = l ∧
      (∀ u, compressPred U k l u → u.length ≤ u₀.length) ∧
      ∃ hu₀ : ofList u₀ ∈ U,
        compressU U valG k l = of (Sum.inl (valG ⟨ofList u₀, hu₀⟩)) * compressU U valG k t := by
  let u₀ := longestCompressPrefix U k l h
  have hsp := longestCompressPrefix_spec U k l h
  rcases hsp.1.2.2.1 with ⟨t, ht⟩
  refine ⟨u₀, t, hsp.1.1, hsp.1.2.1, ht, hsp.2, hsp.1.2.2.2, ?_⟩
  have hdrop : l.drop u₀.length = t := by rw [← ht, List.drop_left]
  rw [compressU, dite_classical_false hl, dite_classical_true h]
  change of (Sum.inl (valG ⟨ofList u₀, hsp.1.2.2.2⟩)) * compressU U valG k (l.drop u₀.length) = _
  rw [hdrop]

private lemma compressU_neg {α G : Type u} (U : Submonoid (FreeMonoid α))
    (valG : U → G) (k : ℕ) {l : List α} (hl : l ≠ [])
    (h : ¬ ∃ u, compressPred U k l u) :
    compressU U valG k l = of (Sum.inr (l.head hl)) * compressU U valG k l.tail := by
  rw [compressU, dite_classical_false hl, dite_classical_false h]

private lemma compressU_rec {α G : Type u} (U : Submonoid (FreeMonoid α))
    (valG : U → G) (k : ℕ) (P : List α → FreeMonoid (G ⊕ α) → Prop)
    (h_nil : P [] 1)
    (h_pos : ∀ (l u₀ t : List α), u₀ ≠ [] → u₀.length < k → u₀ ++ t = l →
      (∀ u, compressPred U k l u → u.length ≤ u₀.length) →
      ∀ (hu₀ : ofList u₀ ∈ U), P t (compressU U valG k t) →
      P l (of (Sum.inl (valG ⟨ofList u₀, hu₀⟩)) * compressU U valG k t))
    (h_neg : ∀ (a : α) (tl : List α), (¬ ∃ u, compressPred U k (a :: tl) u) →
      P tl (compressU U valG k tl) → P (a :: tl) (of (Sum.inr a) * compressU U valG k tl))
    (l : List α) : P l (compressU U valG k l) := by
  suffices ∀ n : ℕ, ∀ l : List α, l.length ≤ n → P l (compressU U valG k l) from
    this l.length l le_rfl
  intro n; induction n with
  | zero =>
    intro l hlen
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen), compressU_nil]; exact h_nil
  | succ n ih =>
    intro l hlen
    by_cases hl : l = []
    · subst hl; rw [compressU_nil]; exact h_nil
    · by_cases h : ∃ u, compressPred U k l u
      · obtain ⟨u₀, t, hu₀_ne, hu₀_k, ht, hu₀_max, hu₀_U, hcomp⟩ := compressU_pos U valG k hl h
        have hpos : 0 < u₀.length := List.length_pos_of_ne_nil hu₀_ne
        have ht_len : t.length ≤ n := by
          have : u₀.length + t.length ≤ n + 1 := by rw [← List.length_append, ht]; exact hlen
          omega
        rw [hcomp]; exact h_pos l u₀ t hu₀_ne hu₀_k ht hu₀_max hu₀_U (ih t ht_len)
      · obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil hl
        rw [compressU_neg U valG k hl h, List.head_cons, List.tail_cons]
        have htl_len : tl.length ≤ n := by simp only [List.length_cons] at hlen; omega
        exact h_neg a tl h (ih tl htl_len)

private noncomputable def expandSym {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ) : G ⊕ α → FreeMonoid α
  | Sum.inl g =>
    @dite _ (∃ u : U, u.val ≠ 1 ∧ u.val.toList.length < B ∧ valG u = g)
      (Classical.propDecidable _) (fun h ↦ h.choose.val) (fun _ ↦ 1)
  | Sum.inr a => of a

private noncomputable def expand {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ) :
    FreeMonoid (G ⊕ α) →* FreeMonoid α :=
  FreeMonoid.lift (expandSym U valG B)

private lemma expandSym_inl_valG {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {u : U} (hne : u.val ≠ 1) (hlen : u.val.toList.length < B) :
    expandSym U valG B (Sum.inl (valG u)) = u.val := by
  have hex : ∃ v : U, v.val ≠ 1 ∧ v.val.toList.length < B ∧ valG v = valG u := ⟨u, hne, hlen, rfl⟩
  rw [expandSym, dite_classical_true hex]
  exact congrArg Subtype.val (hinj hex.choose u hex.choose_spec.2.1 hlen hex.choose_spec.2.2)

private lemma expand_compressU {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) (l : List α) :
    expand U valG B (compressU U valG k l) = ofList l := by
  refine compressU_rec U valG k (fun l w ↦ expand U valG B w = ofList l) (by simp [ofList_nil])
    (fun l u₀ t hu₀_ne hu₀_k ht _ hu₀_U ih ↦ ?_) (fun a tl _ ih ↦ ?_) l
  · have hu₀_ne1 : ofList u₀ ≠ 1 := fun h1 ↦
      hu₀_ne (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
    have hu₀_len : (ofList u₀).toList.length < B := by rw [toList_ofList]; exact hu₀_k.trans_le hk
    rw [map_mul, expand, FreeMonoid.lift_eval_of,
      expandSym_inl_valG U valG B hinj hu₀_ne1 hu₀_len, ← expand, ih, ← ofList_append, ht]
  · rw [map_mul, expand, FreeMonoid.lift_eval_of]; change of a * expand U valG B _ = _
    rw [ih, ofList_cons]

private lemma expandSym_ne_one_of_mem_compressU {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) (l : List α) {x : G ⊕ α}
    (hx : x ∈ (compressU U valG k l).toList) :
    expandSym U valG B x ≠ 1 := by
  refine compressU_rec U valG k (fun _ w ↦ ∀ x ∈ w.toList, expandSym U valG B x ≠ 1)
    (fun _ h ↦ False.elim (List.not_mem_nil h)) ?_ ?_ l x hx
  · intro l u₀ t hu₀_ne hu₀_k _ _ _ ih x hx'
    rw [toList_mul, toList_of, List.singleton_append, List.mem_cons] at hx'
    rcases hx' with rfl | hx_tl
    · have hu₀_ne1 : ofList u₀ ≠ 1 := fun h1 ↦
        hu₀_ne (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
      have hu₀_len : (ofList u₀).toList.length < B := by
        rw [toList_ofList]; exact hu₀_k.trans_le hk
      rw [expandSym_inl_valG U valG B hinj hu₀_ne1 hu₀_len]; exact hu₀_ne1
    · exact ih x hx_tl
  · intro a tl _ ih x hx'
    rw [toList_mul, toList_of, List.singleton_append, List.mem_cons] at hx'
    rcases hx' with rfl | hx_tl
    · exact FreeMonoid.of_ne_one _
    · exact ih x hx_tl

private lemma expand_ne_one_of_factor_compressU {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) {l : List α} {A M D : FreeMonoid (G ⊕ α)}
    (hfac : compressU U valG k l = A * M * D) (hM : M ≠ 1) : expand U valG B M ≠ 1 := by
  obtain ⟨hd, tl, hMeq⟩ := List.exists_cons_of_ne_nil (fun h0 ↦ hM (FreeMonoid.ext h0))
  have hhd_mem : hd ∈ (compressU U valG k l).toList := by
    rw [hfac, toList_mul, toList_mul, hMeq]; simp
  have hhd_ne := expandSym_ne_one_of_mem_compressU U valG B hinj hk l hhd_mem
  have hM_mul : M = of hd * ofList tl := by rw [← ofList_toList M, hMeq, ofList_cons]
  rw [hM_mul, map_mul, expand, FreeMonoid.lift_eval_of]
  exact fun h0 ↦ hhd_ne (eq_one_of_mul_eq_one h0).1

private lemma compressU_ne_inl_one {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ) [One G] (h1 : valG 1 = 1)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) (hB : 0 < B) (l : List α) :
    ∀ A D : FreeMonoid (G ⊕ α), compressU U valG k l ≠ A * of (Sum.inl (1 : G)) * D := by
  intro A D hfac
  have hexp : expand U valG B (of (Sum.inl (1 : G))) ≠ 1 := by
    have hmem : Sum.inl (1 : G) ∈ (compressU U valG k l).toList := by
      rw [hfac, toList_mul, toList_mul, toList_of]; simp
    simpa only [expand, FreeMonoid.lift_eval_of] using
      expandSym_ne_one_of_mem_compressU U valG B hinj hk l hmem
  have h1_eq : expand U valG B (of (Sum.inl (1 : G))) = 1 := by
    rw [expand, FreeMonoid.lift_eval_of, expandSym]
    exact dite_classical_false fun ⟨u, hune, hulen, hu1⟩ ↦
      hune (congrArg Subtype.val
        (hinj u 1 hulen (by simpa only [Submonoid.coe_one, toList_one, List.length_nil] using hB)
          (hu1.trans h1.symm)))
  exact hexp h1_eq

private lemma compressU_step_split {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B k : ℕ)
    {y : G ⊕ α} {u_y t : List α} {A Bw : FreeMonoid (G ⊕ α)}
    (hA : A ≠ 1) (hy : expand U valG B (of y) = ofList u_y)
    (hf : of y * compressU U valG k t = A * Bw)
    (ih : ∀ A' Bw', A' ≠ 1 → compressU U valG k t = A' * Bw' →
      ∃ p_l s_l, t = p_l ++ s_l ∧ expand U valG B A' = ofList p_l ∧
        Bw' = compressU U valG k s_l) :
    ∃ p_l s_l, u_y ++ t = p_l ++ s_l ∧ expand U valG B A = ofList p_l ∧
      Bw = compressU U valG k s_l := by
  obtain ⟨x, A_tl, hA_eq⟩ := List.exists_cons_of_ne_nil (fun h0 ↦ hA (FreeMonoid.ext h0))
  have hA_mul : A = of x * ofList A_tl := by rw [← ofList_toList A, hA_eq, ofList_cons]
  have hcons := congrArg toList hf
  simp only [toList_mul, toList_of, hA_mul, List.cons_append, List.cons.injEq] at hcons
  by_cases hAtl : A_tl = []
  · subst hAtl; rw [ofList_nil, mul_one] at hA_mul
    exact ⟨u_y, t, rfl, by rw [hA_mul, ← hcons.1, hy], FreeMonoid.ext (by
      simpa only [toList_ofList, List.nil_append] using hcons.2.symm)⟩
  · have hAtl_ne : ofList A_tl ≠ 1 := fun h1 ↦
      hAtl (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
    obtain ⟨p', s_l, ht_eq, hexpA', hBw⟩ := ih (ofList A_tl) Bw hAtl_ne (FreeMonoid.ext hcons.2)
    refine ⟨u_y ++ p', s_l, by rw [ht_eq, List.append_assoc], ?_, hBw⟩
    rw [hA_mul, map_mul, ← hcons.1, hy, hexpA', ofList_append]

private lemma compressU_eq_mul_split {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) (l : List α) (A Bw : FreeMonoid (G ⊕ α))
    (hfac : compressU U valG k l = A * Bw) :
    ∃ p_l s_l : List α, l = p_l ++ s_l ∧ expand U valG B A = ofList p_l ∧
      Bw = compressU U valG k s_l := by
  by_cases hA0 : A = 1
  · subst hA0; rw [one_mul] at hfac; exact ⟨[], l, rfl, by simp, hfac.symm⟩
  · refine compressU_rec U valG k
      (fun l w ↦ ∀ A Bw, A ≠ 1 → w = A * Bw →
        ∃ p_l s_l, l = p_l ++ s_l ∧ expand U valG B A = ofList p_l ∧
          Bw = compressU U valG k s_l)
      (fun A _ hA hf ↦ False.elim (hA (eq_one_of_mul_eq_one hf.symm).1)) ?_ ?_ l A Bw hA0 hfac
    · intro l u₀ t hu₀_ne hu₀_k ht _ hu₀_U ih A Bw hA hf
      have hu₀_ne1 : ofList u₀ ≠ 1 := fun h1 ↦
        hu₀_ne (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
      have hu₀_len : (ofList u₀).toList.length < B := by rw [toList_ofList]; exact hu₀_k.trans_le hk
      have hy : expand U valG B (of (Sum.inl (valG ⟨ofList u₀, hu₀_U⟩))) = ofList u₀ := by
        rw [expand, FreeMonoid.lift_eval_of, expandSym_inl_valG U valG B hinj hu₀_ne1 hu₀_len]
      obtain ⟨p_l, s_l, hp, hrest⟩ := compressU_step_split U valG B k hA hy hf ih
      exact ⟨p_l, s_l, ht.symm.trans hp, hrest⟩
    · intro a tl _ ih A Bw hA hf
      have hy : expand U valG B (of (Sum.inr a)) = ofList [a] := by
        rw [expand, FreeMonoid.lift_eval_of, expandSym, ofList_singleton]
      exact compressU_step_split U valG B k hA hy hf ih

private lemma compressU_ne_mul_of_mem_U_lt {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) {l : List α} {A M D : FreeMonoid (G ⊕ α)}
    (hfac : compressU U valG k l = A * M * D)
    (hM_exp : expand U valG B M ≠ 1) (hM_U : expand U valG B M ∈ U)
    (hM_lt : (expand U valG B M).toList.length < k)
    (hM_inr : ∃ a : α, ∃ t : FreeMonoid (G ⊕ α), M = of (Sum.inr a) * t) : False := by
  obtain ⟨_, s_l, _, _, hs_eq⟩ := compressU_eq_mul_split U valG B hinj hk l A (M * D)
    (by simpa only [mul_assoc] using hfac)
  have hs_list : s_l = (expand U valG B M).toList ++ (expand U valG B D).toList := by
    have hs_exp : expand U valG B (compressU U valG k s_l) = ofList s_l :=
      expand_compressU U valG B hinj hk s_l
    rw [← hs_eq, map_mul] at hs_exp
    simpa only [toList_mul, toList_ofList] using (congrArg toList hs_exp).symm
  have hM_ne_list : (expand U valG B M).toList ≠ [] := fun h0 ↦ hM_exp (FreeMonoid.ext h0)
  have hs_ne : s_l ≠ [] := by rw [hs_list]; exact List.append_ne_nil_of_left_ne_nil hM_ne_list _
  have hpred : compressPred U k s_l (expand U valG B M).toList :=
    ⟨hM_ne_list, hM_lt, ⟨(expand U valG B D).toList, hs_list.symm⟩,
      by rw [ofList_toList]; exact hM_U⟩
  obtain ⟨_, _, _, _, _, _, _, hcomp⟩ := compressU_pos U valG k hs_ne ⟨_, hpred⟩
  obtain ⟨a, t, ht⟩ := hM_inr
  have hcons := congrArg toList ((hs_eq.trans hcomp).symm.trans (by rw [ht, mul_assoc]))
  simp only [toList_mul, toList_of, List.singleton_append, List.cons.injEq] at hcons; cases hcons.1

private lemma compressU_no_adj_inl {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (B : ℕ)
    (hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂)
    {k : ℕ} (hk : k ≤ B) {l : List α} {A D : FreeMonoid (G ⊕ α)} {g₁ g₂ : G}
    (hfac : compressU U valG k l = A * (of (Sum.inl g₁) * of (Sum.inl g₂)) * D)
    (hbound : l.length < k ∨ (A ≠ 1 ∧ D ≠ 1 ∧ l.length ≤ k)) : False := by
  have hfac1 : compressU U valG k l = A * (of (Sum.inl g₁) * (of (Sum.inl g₂) * D)) := by
    simpa only [mul_assoc] using hfac
  obtain ⟨p_l, s_l, hl_eq, hexpA, hs_eq⟩ := compressU_eq_mul_split U valG B hinj hk l A _ hfac1
  have hs_ne : s_l ≠ [] := by
    rintro rfl; rw [compressU_nil] at hs_eq; have := congrArg toList hs_eq; simp at this
  have hpos₁ : ∃ u, compressPred U k s_l u := by
    by_contra hneg; rw [compressU_neg U valG k hs_ne hneg] at hs_eq
    have := congrArg toList hs_eq; simp at this
  obtain ⟨u₁, t₁, hu₁_ne, _, ht₁, hu₁_max, hu₁_U, hcomp₁⟩ := compressU_pos U valG k hs_ne hpos₁
  rw [hcomp₁] at hs_eq; have hcons₁ := congrArg toList hs_eq
  simp only [toList_mul, toList_of, List.singleton_append, List.cons.injEq] at hcons₁
  have hdrop_eq : compressU U valG k t₁ = of (Sum.inl g₂) * D := FreeMonoid.ext hcons₁.2.symm
  have ht₁_ne : t₁ ≠ [] := by
    rintro rfl; rw [compressU_nil] at hdrop_eq; have := congrArg toList hdrop_eq; simp at this
  have hpos₂ : ∃ u, compressPred U k t₁ u := by
    by_contra hneg; rw [compressU_neg U valG k ht₁_ne hneg] at hdrop_eq
    have := congrArg toList hdrop_eq; simp at this
  obtain ⟨u₂, t₂, hu₂_ne, _, ht₂, _, hu₂_U, hcomp₂⟩ := compressU_pos U valG k ht₁_ne hpos₂
  rw [hcomp₂] at hdrop_eq; have hcons₂ := congrArg toList hdrop_eq
  simp only [toList_mul, toList_of, List.singleton_append, List.cons.injEq] at hcons₂
  have hD_eq : compressU U valG k t₂ = D := FreeMonoid.ext hcons₂.2
  have hu₁u₂_pref : u₁ ++ u₂ <+: s_l := ⟨t₂, by rw [← ht₁, ← ht₂, List.append_assoc]⟩
  have hu₁u₂_U : ofList (u₁ ++ u₂) ∈ U := by rw [ofList_append]; exact U.mul_mem hu₁_U hu₂_U
  have hu₁u₂_ne : u₁ ++ u₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hu₁_ne u₂
  have hu₁u₂_lt : (u₁ ++ u₂).length < k := by
    rcases hbound with hlt | ⟨hA_ne, hD_ne, hle⟩
    · have : s_l.length ≤ l.length := by rw [hl_eq, List.length_append]; omega
      have := hu₁u₂_pref.length_le; omega
    · have hp_ne : p_l ≠ [] := by
        rintro rfl; rw [ofList_nil] at hexpA; apply hA_ne; by_contra hA1
        exact expand_ne_one_of_factor_compressU U valG B hinj hk
          (show compressU U valG k l = 1 * A * ((of (Sum.inl g₁) * of (Sum.inl g₂)) * D) by
            simpa only [one_mul, mul_assoc] using hfac) hA1 hexpA
      have ht₂_ne : t₂ ≠ [] := by
        rintro rfl; rw [compressU_nil] at hD_eq; exact hD_ne hD_eq.symm
      have hl_len : l.length = p_l.length + (u₁ ++ u₂).length + t₂.length := by
        rw [hl_eq, ← ht₁, ← ht₂]; simp only [List.length_append]; omega
      have hp_pos := List.length_pos_of_ne_nil hp_ne
      have ht₂_pos := List.length_pos_of_ne_nil ht₂_ne; omega
  have hle_max := hu₁_max (u₁ ++ u₂) ⟨hu₁u₂_ne, hu₁u₂_lt, hu₁u₂_pref, hu₁u₂_U⟩
  have hu₂_pos := List.length_pos_of_ne_nil hu₂_ne; rw [List.length_append] at hle_max; omega

private lemma compressU_endsWith_inr {α G : Type u}
    (U : Submonoid (FreeMonoid α)) (valG : U → G) (k : ℕ) (l : List α) (hl : l ≠ [])
    (hsuff : ∀ p s : List α, l = p ++ s → s ≠ [] → s.length < k → ofList s ∉ U) :
    ∃ pre : FreeMonoid (G ⊕ α), ∃ a : α, compressU U valG k l = pre * of (Sum.inr a) := by
  refine compressU_rec U valG k
    (fun l w ↦ l ≠ [] → (∀ p s, l = p ++ s → s ≠ [] → s.length < k → ofList s ∉ U) →
      ∃ pre a, w = pre * of (Sum.inr a)) (fun h0 _ ↦ False.elim (h0 rfl)) ?_ ?_ l hl hsuff
  · intro l u₀ t hu₀_ne hu₀_k ht _ hu₀_U ih _ hs0
    have ht_ne : t ≠ [] := by
      rintro rfl; rw [List.append_nil] at ht; subst ht; exact hs0 [] u₀ rfl hu₀_ne hu₀_k hu₀_U
    obtain ⟨pre', a, ha⟩ := ih ht_ne fun p s hps ↦
      hs0 (u₀ ++ p) s (by rw [← ht, hps, List.append_assoc])
    exact ⟨of (Sum.inl (valG ⟨ofList u₀, hu₀_U⟩)) * pre', a, by rw [ha, mul_assoc]⟩
  · intro b tl _ ih _ hs0
    by_cases htl : tl = []
    · subst htl; rw [compressU_nil]; exact ⟨1, b, by simp only [mul_one, one_mul]⟩
    · obtain ⟨pre', a, ha⟩ := ih htl fun p s hps ↦ hs0 (b :: p) s (by rw [hps]; rfl)
      exact ⟨of (Sum.inr b) * pre', a, by rw [ha, mul_assoc]⟩

/-! ### 4. Convergence of the Modulo-$G$ String Rewriting System -/

private def symWeight {α G : Type u} : G ⊕ α → ℕ | Sum.inl _ => 1 | Sum.inr _ => 2

private def wordWeight {α G : Type u} (w : FreeMonoid (G ⊕ α)) : ℕ :=
  (w.toList.map symWeight).sum

private def adjanSRS {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G)
    (l r : FreeMonoid (G ⊕ α)) : Prop :=
  (l = of (Sum.inl (1 : G)) ∧ r = 1) ∨
  (∃ g₁ g₂ : G, l = of (Sum.inl g₁) * of (Sum.inl g₂) ∧ r = of (Sum.inl (g₁ * g₂))) ∨
  (∃ c : C, l = compressedPiece c ∧ r = of (Sum.inl (pieceToG c)))

private lemma wordWeight_lt_of_adjanSRS {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G)
    (hstarts : ∀ c : C, ∃ a : α, ∃ t : FreeMonoid (G ⊕ α), compressedPiece c = of (Sum.inr a) * t)
    {l r : FreeMonoid (G ⊕ α)} (h : adjanSRS compressedPiece pieceToG l r) :
    wordWeight r < wordWeight l := by
  have hmul : ∀ u v : FreeMonoid (G ⊕ α), wordWeight (u * v) = wordWeight u + wordWeight v := by
    intro u v; simp only [wordWeight, toList_mul, List.map_append, List.sum_append]
  rcases h with ⟨rfl, rfl⟩ | ⟨g₁, g₂, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · simp [wordWeight, symWeight]
  · simp [wordWeight, symWeight]
  · obtain ⟨a, t, ht⟩ := hstarts c; rw [ht, hmul]
    simp only [wordWeight, toList_of, List.map_singleton, List.sum_singleton, symWeight]; omega

private lemma isTerminatingSystem_adjanSRS {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G)
    (hstarts : ∀ c : C, ∃ a : α, ∃ t : FreeMonoid (G ⊕ α), compressedPiece c = of (Sum.inr a) * t) :
    IsTerminatingSystem (adjanSRS compressedPiece pieceToG) := by
  refine Subrelation.wf (fun {v u} h ↦ ?_)
    (InvImage.wf (wordWeight : FreeMonoid (G ⊕ α) → ℕ) wellFounded_lt)
  rcases rewriteStep_iff.mp h with ⟨p, q, l, r, hlr, rfl, rfl⟩
  have hlt := wordWeight_lt_of_adjanSRS compressedPiece pieceToG hstarts hlr
  simp only [InvImage, wordWeight, toList_mul, List.map_append, List.sum_append] at hlt ⊢; omega

private lemma len_mul {β : Type u} (u v : FreeMonoid β) :
    (u * v).toList.length = u.toList.length + v.toList.length := by
  simp only [toList_mul, List.length_append]

private lemma len_of_inl {α G : Type u} (g : G) :
    (of (Sum.inl g) : FreeMonoid (G ⊕ α)).toList.length = 1 := by simp

private lemma eq_of_mul_eq_of_inl_left {α G : Type u} {g : G} {a b : FreeMonoid (G ⊕ α)}
    (h : of (Sum.inl g) = a * b) (hb : b ≠ 1) : a = 1 ∧ b = of (Sum.inl g) := by
  have hlen := congrArg (fun z ↦ z.toList.length) h; rw [len_of_inl, len_mul] at hlen
  have hbpos := toList_length_pos_of_ne_one hb
  obtain rfl : a = 1 := eq_one_of_toList_length_zero (by omega)
  exact ⟨rfl, by simpa only [one_mul] using h.symm⟩

private lemma eq_of_mul_eq_of_inl_right {α G : Type u} {g : G} {b c : FreeMonoid (G ⊕ α)}
    (h : of (Sum.inl g) = b * c) (hb : b ≠ 1) : b = of (Sum.inl g) ∧ c = 1 := by
  have hlen := congrArg (fun z ↦ z.toList.length) h; rw [len_of_inl, len_mul] at hlen
  have hbpos := toList_length_pos_of_ne_one hb
  obtain rfl : c = 1 := eq_one_of_toList_length_zero (by omega)
  exact ⟨by simpa only [mul_one] using h.symm, rfl⟩

private lemma eq_of_mul_eq_two_inl_mid {α G : Type u} {g₁ g₂ : G} {a b : FreeMonoid (G ⊕ α)}
    (h : of (Sum.inl g₁) * of (Sum.inl g₂) = a * b) (ha : a.toList.length = 1) :
    a = of (Sum.inl g₁) ∧ b = of (Sum.inl g₂) := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ha; have hl := congrArg toList h
  simp only [toList_mul, toList_of, hx, List.cons_append, List.nil_append, List.cons.injEq] at hl
  exact ⟨FreeMonoid.ext (by rw [hx, hl.1, toList_of]), FreeMonoid.ext (by rw [toList_of, hl.2])⟩

private lemma not_prefix_of_all_inl_of_starts_inr {α G : Type u}
    {w b d : FreeMonoid (G ⊕ α)} {a : α} {t : FreeMonoid (G ⊕ α)}
    (hw : ∀ x ∈ w.toList, ∃ g : G, x = Sum.inl g) (hb_ne : b ≠ 1) (hb_suf : ∃ p, w = p * b)
    (hb_pref : of (Sum.inr a) * t = b * d) : False := by
  obtain ⟨hd, _, hbeq⟩ := List.exists_cons_of_ne_nil (fun h0 ↦ hb_ne (FreeMonoid.ext h0))
  have hhd_inr : hd = Sum.inr a := by
    have := congrArg toList hb_pref
    simp only [toList_mul, toList_of, hbeq, List.cons_append, List.cons.injEq] at this
    exact this.1.symm
  rcases hb_suf with ⟨p, rfl⟩
  obtain ⟨g, hg⟩ := hw hd (by rw [toList_mul, hbeq]; simp); rw [hhd_inr] at hg; cases hg

private lemma not_suffix_of_all_inl_of_ends_inr {α G : Type u}
    {w b p : FreeMonoid (G ⊕ α)} {a : α} {pre : FreeMonoid (G ⊕ α)}
    (hw : ∀ x ∈ w.toList, ∃ g : G, x = Sum.inl g) (hb_ne : b ≠ 1) (hb_pref : ∃ d, w = b * d)
    (hb_suf : pre * of (Sum.inr a) = p * b) : False := by
  have hblist : b.toList ≠ [] := fun h0 ↦ hb_ne (FreeMonoid.ext h0)
  have hlast : b.toList.getLast hblist = Sum.inr a := by
    have h1 := congrArg (fun z : FreeMonoid (G ⊕ α) ↦ z.toList.reverse) hb_suf
    simp only [toList_mul, toList_of, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append] at h1
    cases hb_rev : b.toList.reverse with
    | nil => exact False.elim (hblist (List.reverse_eq_nil_iff.mp hb_rev))
    | cons lst r =>
      rw [hb_rev, List.cons_append, List.cons.injEq] at h1
      have hrev_ne : b.toList.reverse ≠ [] := by rw [hb_rev]; exact List.cons_ne_nil _ _
      have hget : b.toList.getLast hblist = lst := by
        rw [← List.head_reverse hrev_ne]; simp [hb_rev]
      exact hget.trans h1.1.symm
  rcases hb_pref with ⟨d, rfl⟩
  obtain ⟨g, hg⟩ :=
    hw _ (by rw [toList_mul]; exact List.mem_append_left _ (List.getLast_mem hblist))
  rw [hlast] at hg; cases hg

private lemma all_inl_rule1 {α G : Type u} (g : G) :
    ∀ x ∈ (of (Sum.inl g) : FreeMonoid (G ⊕ α)).toList, ∃ g' : G, x = Sum.inl g' := by
  intro x hx; rw [toList_of, List.mem_singleton] at hx; exact ⟨g, hx⟩

private lemma all_inl_rule2 {α G : Type u} (g₁ g₂ : G) :
    ∀ x ∈ (of (Sum.inl g₁) * of (Sum.inl g₂) : FreeMonoid (G ⊕ α)).toList,
      ∃ g' : G, x = Sum.inl g' := by
  intro x hx; rw [toList_mul, toList_of, toList_of, List.singleton_append, List.mem_cons,
    List.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩

private lemma adjanSRS_overlap_joinable {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G)
    (hstarts : ∀ c : C, ∃ a : α, ∃ t : FreeMonoid (G ⊕ α), compressedPiece c = of (Sum.inr a) * t)
    (hends : ∀ c : C, ∃ a : α, ∃ p : FreeMonoid (G ⊕ α), compressedPiece c = p * of (Sum.inr a))
    (hover : ∀ c₁ c₂ : C, ∀ A M D : FreeMonoid (G ⊕ α),
      M ≠ 1 → compressedPiece c₁ = A * M → compressedPiece c₂ = M * D → A = 1 ∧ D = 1)
    (hinj : ∀ c₁ c₂ : C, compressedPiece c₁ = compressedPiece c₂ → c₁ = c₂)
    {u v : FreeMonoid (G ⊕ α)}
    (hov : IsOverlapCriticalPair (adjanSRS compressedPiece pieceToG) u v) :
    RewriteJoinable (adjanSRS compressedPiece pieceToG) u v := by
  rcases hov with ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, hb, hl₁, hl₂, rfl, rfl⟩
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨g₁, g₂, rfl, rfl⟩ | ⟨c₁, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨g₁', g₂', rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_mul_eq_of_inl_left hl₁ hb
    obtain ⟨_, rfl⟩ := eq_of_mul_eq_of_inl_right hl₂ hb; exact RewriteJoinable.refl _
  · obtain ⟨rfl, rfl⟩ := eq_of_mul_eq_of_inl_left hl₁ hb
    obtain ⟨hg, rfl⟩ := eq_of_mul_eq_two_inl_mid hl₂ (by simp)
    obtain rfl : g₁' = 1 := (by simpa using of_injective hg : (1 : G) = g₁').symm
    simp only [one_mul]; exact RewriteJoinable.refl _
  · obtain ⟨_, _, ht⟩ := hstarts c₂
    exact False.elim (not_prefix_of_all_inl_of_starts_inr (all_inl_rule1 1) hb ⟨a, hl₁⟩ (ht ▸ hl₂))
  · obtain ⟨rfl, rfl⟩ := eq_of_mul_eq_of_inl_right hl₂ hb
    have hlen := congrArg (fun z ↦ z.toList.length) hl₁; simp only [len_mul, len_of_inl] at hlen
    obtain ⟨rfl, hbg⟩ := eq_of_mul_eq_two_inl_mid hl₁ (by omega : a.toList.length = 1)
    obtain rfl : g₂ = 1 := (by simpa using of_injective hbg : (1 : G) = g₂).symm
    simp only [mul_one]; exact RewriteJoinable.refl _
  · have hlen1 := congrArg (fun z ↦ z.toList.length) hl₁
    have hlen2 := congrArg (fun z ↦ z.toList.length) hl₂
    simp only [len_mul, len_of_inl] at hlen1 hlen2
    have hbpos := toList_length_pos_of_ne_one hb
    rcases (by omega : b.toList.length = 1 ∨ b.toList.length = 2) with hb1 | hb2
    · obtain ⟨rfl, hbg⟩ := eq_of_mul_eq_two_inl_mid hl₁ (by omega : a.toList.length = 1)
      obtain ⟨hbg', rfl⟩ := eq_of_mul_eq_two_inl_mid hl₂ hb1
      obtain rfl : g₂ = g₁' := by simpa using of_injective (hbg.symm.trans hbg')
      exact ⟨of (Sum.inl (g₁ * g₂ * g₂')),
        .single (.of_rule (Or.inr (Or.inl ⟨g₁ * g₂, g₂', rfl, rfl⟩))),
        .single (.of_rule (Or.inr (Or.inl ⟨g₁, g₂ * g₂', rfl, by rw [mul_assoc]⟩)))⟩
    · obtain rfl : a = 1 := eq_one_of_toList_length_zero (by omega)
      obtain rfl : c = 1 := eq_one_of_toList_length_zero (by omega)
      rw [one_mul] at hl₁; rw [mul_one] at hl₂
      have ⟨h1g, h2g⟩ := eq_of_mul_eq_two_inl_mid (hl₁.trans hl₂.symm) (by simp)
      obtain rfl : g₁ = g₁' := (by simpa using of_injective h1g : g₁' = g₁).symm
      obtain rfl : g₂ = g₂' := (by simpa using of_injective h2g : g₂' = g₂).symm
      exact RewriteJoinable.refl _
  · obtain ⟨_, _, ht⟩ := hstarts c₂; exact False.elim
      (not_prefix_of_all_inl_of_starts_inr (all_inl_rule2 g₁ g₂) hb ⟨a, hl₁⟩ (ht ▸ hl₂))
  · obtain ⟨_, _, hpre⟩ := hends c₁; exact False.elim
      (not_suffix_of_all_inl_of_ends_inr (all_inl_rule1 1) hb ⟨c, hl₂⟩ (hpre ▸ hl₁))
  · obtain ⟨_, _, hpre⟩ := hends c₁; exact False.elim
      (not_suffix_of_all_inl_of_ends_inr (all_inl_rule2 g₁' g₂') hb ⟨c, hl₂⟩ (hpre ▸ hl₁))
  · obtain ⟨rfl, rfl⟩ := hover c₁ c₂ a b c hb hl₁ hl₂; rw [one_mul] at hl₁; rw [mul_one] at hl₂
    obtain rfl : c₁ = c₂ := hinj c₁ c₂ (hl₁.trans hl₂.symm)
    simp only [one_mul, mul_one]; exact RewriteJoinable.refl _

private lemma adjanSRS_inclusion_joinable {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G)
    (hstarts : ∀ c : C, ∃ a : α, ∃ t : FreeMonoid (G ⊕ α), compressedPiece c = of (Sum.inr a) * t)
    (hno_one : ∀ c : C, ∀ A D : FreeMonoid (G ⊕ α),
      compressedPiece c ≠ A * of (Sum.inl (1 : G)) * D)
    (hno_adj : ∀ c : C, ∀ A D : FreeMonoid (G ⊕ α), ∀ g₁ g₂ : G,
      compressedPiece c ≠ A * (of (Sum.inl g₁) * of (Sum.inl g₂)) * D)
    (hinc : ∀ c₁ c₂ : C, ∀ A D : FreeMonoid (G ⊕ α),
      compressedPiece c₁ = A * compressedPiece c₂ * D → A = 1 ∧ D = 1)
    (hinj : ∀ c₁ c₂ : C, compressedPiece c₁ = compressedPiece c₂ → c₁ = c₂)
    {u v : FreeMonoid (G ⊕ α)}
    (hinc_cp : IsInclusionCriticalPair (adjanSRS compressedPiece pieceToG) u v) :
    RewriteJoinable (adjanSRS compressedPiece pieceToG) u v := by
  rcases hinc_cp with ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨g₁, g₂, rfl, rfl⟩ | ⟨c₁, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨g₁', g₂', rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
  · have hlen := congrArg (fun z ↦ z.toList.length) hl₁; simp only [len_mul, len_of_inl] at hlen
    obtain rfl : a = 1 := eq_one_of_toList_length_zero (by omega)
    obtain rfl : c = 1 := eq_one_of_toList_length_zero (by omega)
    simp only [mul_one]; exact RewriteJoinable.refl _
  · have hlen := congrArg (fun z ↦ z.toList.length) hl₁
    simp only [len_mul, len_of_inl] at hlen; omega
  · obtain ⟨ch, t, ht⟩ := hstarts c₂
    obtain ⟨_, hg⟩ := all_inl_rule1 (1 : G) (Sum.inr ch) (by rw [hl₁, ht]; simp); cases hg
  · have hlen := congrArg (fun z ↦ z.toList.length) hl₁; simp only [len_mul, len_of_inl] at hlen
    rcases (by omega : a.toList.length = 0 ∧ c.toList.length = 1 ∨
        a.toList.length = 1 ∧ c.toList.length = 0) with ⟨ha0, _⟩ | ⟨ha1, hc0⟩
    · obtain rfl : a = 1 := eq_one_of_toList_length_zero ha0; rw [one_mul] at hl₁
      have ⟨h1g, hc_eq⟩ := eq_of_mul_eq_two_inl_mid hl₁ (by simp)
      obtain rfl : g₁ = 1 := (by simpa using of_injective h1g : (1 : G) = g₁).symm
      subst hc_eq; simp only [one_mul]; exact RewriteJoinable.refl _
    · obtain rfl : c = 1 := eq_one_of_toList_length_zero hc0; rw [mul_one] at hl₁
      have ⟨ha_eq, h2g⟩ := eq_of_mul_eq_two_inl_mid hl₁ ha1
      obtain rfl : g₂ = 1 := by simpa using of_injective h2g.symm
      subst ha_eq; simp only [mul_one]; exact RewriteJoinable.refl _
  · have hlen := congrArg (fun z ↦ z.toList.length) hl₁; simp only [len_mul, len_of_inl] at hlen
    obtain rfl : a = 1 := eq_one_of_toList_length_zero (by omega)
    obtain rfl : c = 1 := eq_one_of_toList_length_zero (by omega)
    rw [one_mul, mul_one] at hl₁
    have ⟨h1g, h2g⟩ := eq_of_mul_eq_two_inl_mid hl₁ (by simp)
    obtain rfl : g₁ = g₁' := (by simpa using of_injective h1g : g₁' = g₁).symm
    obtain rfl : g₂ = g₂' := (by simpa using of_injective h2g : g₂' = g₂).symm
    simp only [one_mul, mul_one]; exact RewriteJoinable.refl _
  · obtain ⟨ch, t, ht⟩ := hstarts c₂
    obtain ⟨_, hg⟩ := all_inl_rule2 g₁ g₂ (Sum.inr ch) (by rw [hl₁, ht]; simp); cases hg
  · exact False.elim (hno_one c₁ a c hl₁)
  · exact False.elim (hno_adj c₁ a c g₁' g₂' hl₁)
  · obtain ⟨rfl, rfl⟩ := hinc c₁ c₂ a c hl₁; rw [one_mul, mul_one] at hl₁
    obtain rfl : c₁ = c₂ := hinj c₁ c₂ hl₁
    simp only [one_mul, mul_one]; exact RewriteJoinable.refl _

private lemma isConvergentSystem_adjanSRS {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G)
    (hstarts : ∀ c : C, ∃ a : α, ∃ t : FreeMonoid (G ⊕ α), compressedPiece c = of (Sum.inr a) * t)
    (hends : ∀ c : C, ∃ a : α, ∃ p : FreeMonoid (G ⊕ α), compressedPiece c = p * of (Sum.inr a))
    (hno_one : ∀ c : C, ∀ A D : FreeMonoid (G ⊕ α),
      compressedPiece c ≠ A * of (Sum.inl (1 : G)) * D)
    (hno_adj : ∀ c : C, ∀ A D : FreeMonoid (G ⊕ α), ∀ g₁ g₂ : G,
      compressedPiece c ≠ A * (of (Sum.inl g₁) * of (Sum.inl g₂)) * D)
    (hover : ∀ c₁ c₂ : C, ∀ A M D : FreeMonoid (G ⊕ α),
      M ≠ 1 → compressedPiece c₁ = A * M → compressedPiece c₂ = M * D → A = 1 ∧ D = 1)
    (hinc : ∀ c₁ c₂ : C, ∀ A D : FreeMonoid (G ⊕ α),
      compressedPiece c₁ = A * compressedPiece c₂ * D → A = 1 ∧ D = 1)
    (hinj : ∀ c₁ c₂ : C, compressedPiece c₁ = compressedPiece c₂ → c₁ = c₂) :
    IsConvergentSystem (adjanSRS compressedPiece pieceToG) := by
  have hterm := isTerminatingSystem_adjanSRS compressedPiece pieceToG hstarts
  rw [isConvergentSystem_iff_isCriticalPairJoinable hterm,
    isCriticalPairJoinable_iff_overlap_and_inclusion]
  exact ⟨fun _ _ hov ↦ adjanSRS_overlap_joinable compressedPiece pieceToG hstarts hends hover
      hinj hov,
    fun _ _ hinc_cp ↦ adjanSRS_inclusion_joinable compressedPiece pieceToG hstarts hno_one hno_adj
      hinc hinj hinc_cp⟩

/-! ### 5. Verification, Relator Reduction, and Proof of Adjan's Overlap Code Theorem -/

private lemma adjanCode_no_proper_prefix_in_closure {α : Type u} (R : Set (FreeMonoid α))
    {c : adjanCode R} {p q : FreeMonoid α} (hpq : c.val = p * q)
    (hpU : p ∈ adjanClosure R) (hp1 : p ≠ 1) : q = 1 :=
  (c.property.2.2 p q hpq hpU
    (hasPropertyA_adjanClosure R 1 p q (by rw [one_mul]; exact hpU)
        (hpq ▸ c.property.1)).2.2).resolve_left
    hp1

private lemma adjanCode_no_proper_suffix_in_closure {α : Type u} (R : Set (FreeMonoid α))
    {c : adjanCode R} {p q : FreeMonoid α} (hpq : c.val = p * q)
    (hqU : q ∈ adjanClosure R) (hq1 : q ≠ 1) : p = 1 :=
  (c.property.2.2 p q hpq
    (hasPropertyA_adjanClosure R p q 1 (hpq ▸ c.property.1) (by rw [mul_one]; exact hqU)).1
    hqU).resolve_right hq1

private lemma compressedPiece_startsWith_inr {α G : Type u}
    (r : FreeMonoid α) (valG : adjanClosure ({r} : Set (FreeMonoid α)) → G)
    (c : adjanCode ({r} : Set (FreeMonoid α))) :
    ∃ a : α, ∃ t : FreeMonoid (G ⊕ α),
      compressU (adjanClosure {r}) valG c.val.toList.length c.val.toList = of (Sum.inr a) * t := by
  have hcne_list : c.val.toList ≠ [] := fun h0 ↦ c.property.2.1 (FreeMonoid.ext h0)
  have hnopref : ¬ ∃ u, compressPred (adjanClosure {r}) c.val.toList.length c.val.toList u := by
    rintro ⟨u, hu_ne, hu_lt, ⟨t, ht⟩, hu_U⟩
    have hsplit : c.val = ofList u * ofList t := by rw [← ofList_toList c.val, ← ht, ofList_append]
    have hu_ne1 : ofList u ≠ 1 := fun h1 ↦
      hu_ne (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
    have ht1 : ofList t = 1 := adjanCode_no_proper_prefix_in_closure {r} hsplit hu_U hu_ne1
    have ht0 : t = [] := by simpa only [toList_ofList, toList_one] using congrArg toList ht1
    subst ht0; rw [List.append_nil] at ht; rw [ht] at hu_lt; omega
  exact ⟨c.val.toList.head hcne_list, _, compressU_neg _ valG c.val.toList.length hcne_list hnopref⟩

private lemma compressedPiece_endsWith_inr {α G : Type u}
    (r : FreeMonoid α) (valG : adjanClosure ({r} : Set (FreeMonoid α)) → G)
    (c : adjanCode ({r} : Set (FreeMonoid α))) :
    ∃ a : α, ∃ p : FreeMonoid (G ⊕ α),
      compressU (adjanClosure {r}) valG c.val.toList.length c.val.toList = p * of (Sum.inr a) := by
  have hcne_list : c.val.toList ≠ [] := fun h0 ↦ c.property.2.1 (FreeMonoid.ext h0)
  obtain ⟨pre, a, ha⟩ := compressU_endsWith_inr (adjanClosure {r}) valG c.val.toList.length
    c.val.toList hcne_list fun p s hps hs_ne hs_lt hs_U ↦ by
      have hp_ne : p ≠ [] := by rintro rfl; rw [List.nil_append] at hps; rw [hps] at hs_lt; omega
      have hsplit : c.val = ofList p * ofList s := by rw [← ofList_toList c.val, hps, ofList_append]
      have hs_ne1 : ofList s ≠ 1 := fun h1 ↦
        hs_ne (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
      have hp1 : ofList p = 1 := adjanCode_no_proper_suffix_in_closure {r} hsplit hs_U hs_ne1
      exact hp_ne (by simpa only [toList_ofList, toList_one] using congrArg toList hp1)
  exact ⟨a, pre, ha⟩

private lemma freeMonoid_map_inr_prod {α G : Type u} {C : Set (FreeMonoid α)} (L : List C) :
    FreeMonoid.map (Sum.inr : α → G ⊕ α) (L.map Subtype.val).prod =
      (L.map fun c ↦ ofList (c.val.toList.map (Sum.inr : α → G ⊕ α))).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.prod_cons,
      ofList_map, ofList_toList]

private lemma rewritesTo_prod_map_inl {α G : Type u} [Monoid G] {C : Type u}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G) (M : List G) (hM : M ≠ []) :
    RewritesTo (adjanSRS compressedPiece pieceToG)
      ((M.map (fun g ↦ of (Sum.inl g))).prod) (of (Sum.inl M.prod)) := by
  induction M with
  | nil => exact False.elim (hM rfl)
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact .refl _
    | cons g' gs' =>
      have ih' := ih (List.cons_ne_nil g' gs'); rw [List.map_cons, List.prod_cons, List.prod_cons]
      exact (ih'.mul_left (of (Sum.inl g))).tail
        (RewriteStep.of_rule (Or.inr (Or.inl ⟨g, (g' :: gs').prod, rfl, rfl⟩)))

private lemma rewritesTo_prod_map_inr {α G : Type u} [Monoid G] {C : Set (FreeMonoid α)}
    (compressedPiece : C → FreeMonoid (G ⊕ α)) (pieceToG : C → G) (L : List C)
    (hL : ∀ c ∈ L, RewritesTo (adjanSRS compressedPiece pieceToG)
      (ofList (c.val.toList.map (Sum.inr : α → G ⊕ α))) (of (Sum.inl (pieceToG c)))) :
    RewritesTo (adjanSRS compressedPiece pieceToG)
      (L.map fun c ↦ ofList (c.val.toList.map (Sum.inr : α → G ⊕ α))).prod
      (L.map fun c ↦ of (Sum.inl (pieceToG c))).prod := by
  induction L with
  | nil => exact RewritesTo.refl _
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact RewritesTo.mul (hL x (List.mem_cons_self ..))
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

private lemma rewritesTo_adjanSRS_pieces_and_lists {α : Type u} (r : FreeMonoid α)
    (L_r : List (adjanCode ({r} : Set (FreeMonoid α)))) (B : ℕ) :
    let U := adjanClosure ({r} : Set (FreeMonoid α)); let valG := evalInG r L_r
    let compressedPiece : adjanCode {r} → FreeMonoid (AdjanGroup r L_r ⊕ α) :=
      fun c ↦ compressU U valG c.val.toList.length c.val.toList
    let pieceToG : adjanCode {r} → AdjanGroup r L_r := fun c ↦ PresentedGroup.of c
    let R := adjanSRS compressedPiece pieceToG
    (∀ c : adjanCode {r},
      RewritesTo R (ofList (c.val.toList.map (Sum.inr : α → AdjanGroup r L_r ⊕ α)))
        (of (Sum.inl (pieceToG c)))) ∧
    (∀ l : List α, RewritesTo R (ofList (l.map (Sum.inr : α → AdjanGroup r L_r ⊕ α)))
      (compressU U valG B l)) := by
  intro U valG compressedPiece pieceToG R
  let e := freeMonoidEquivAdjanClosure ({r} : Set (FreeMonoid α))
  let inrG : α → AdjanGroup r L_r ⊕ α := Sum.inr
  have hstep_from_lt : ∀ k : ℕ, (∀ c : adjanCode {r}, c.val.toList.length < k →
        RewritesTo R (ofList (c.val.toList.map inrG)) (of (Sum.inl (pieceToG c)))) →
      ∀ l : List α, RewritesTo R (ofList (l.map inrG)) (compressU U valG k l) := by
    intro k hk_lt
    have hu_rew : ∀ u : List α, u ≠ [] → u.length < k → ofList u ∈ U →
        ∃ hu : ofList u ∈ U,
          RewritesTo R (ofList (u.map inrG)) (of (Sum.inl (valG ⟨ofList u, hu⟩))) := by
      intro u hu_ne hu_lt huU; refine ⟨huU, ?_⟩
      let L_u := (e.symm ⟨ofList u, huU⟩).toList
      have hLu_prod : (L_u.map Subtype.val).prod = ofList u := by
        rw [← val_freeMonoidEquivAdjanClosure, e.apply_symm_apply]
      have hLu_ne : L_u ≠ [] := by
        rintro h0; rw [h0, List.map_nil, List.prod_nil] at hLu_prod
        exact hu_ne (by simpa only [toList_ofList, toList_one] using congrArg toList hLu_prod.symm)
      have hmap_inr :
          ofList (u.map inrG) = (L_u.map fun c ↦ ofList (c.val.toList.map inrG)).prod := by
        rw [ofList_map, ← hLu_prod]; exact freeMonoid_map_inr_prod L_u
      have hpieces := rewritesTo_prod_map_inr compressedPiece pieceToG L_u fun c hc ↦ by
        have hlen := length_le_prod_map_subtype_val hc; rw [hLu_prod, toList_ofList] at hlen
        exact hk_lt c (hlen.trans_lt hu_lt)
      have hval_prod : valG ⟨ofList u, huU⟩ = (L_u.map pieceToG).prod := by
        have hw_eq : (⟨ofList u, huU⟩ : U) = e (ofList L_u) := by
          rw [← e.apply_symm_apply ⟨ofList u, huU⟩]
        rw [hw_eq]
        suffices ∀ M : List (adjanCode {r}),
            valG (e (ofList M)) = (M.map pieceToG).prod from this L_u
        intro M; induction M with
        | nil => simp [ofList_nil]
        | cons x xs ih =>
          rw [ofList_cons, map_mul, map_mul]
          have hx_eq : e (of x) = ⟨x.val, x.property.1⟩ :=
              Subtype.ext (freeMonoidEquivAdjanClosure_of _ _)
          change valG (e (of x)) * valG (e (ofList xs)) = _
          rw [ih, hx_eq]; dsimp only [valG]; rw [evalInG_apply_adjanCode r L_r x]; rfl
      have hfold : RewritesTo R (L_u.map fun c ↦ of (Sum.inl (pieceToG c))).prod
          (of (Sum.inl (valG ⟨ofList u, huU⟩))) := by
        rw [hval_prod]
        have hmap_ne : L_u.map pieceToG ≠ [] := fun h0 ↦ hLu_ne (List.map_eq_nil_iff.mp h0)
        simpa only [List.map_map, Function.comp_def] using
          rewritesTo_prod_map_inl compressedPiece pieceToG (L_u.map pieceToG) hmap_ne
      rw [hmap_inr]; exact hpieces.trans hfold
    refine compressU_rec U valG k (fun l w ↦ RewritesTo R (ofList (l.map inrG)) w)
      (by simp only [List.map_nil, ofList_nil]; exact RewritesTo.refl _)
      (fun l u₀ t hu₀_ne hu₀_k ht _ hu₀_U ih ↦ ?_) (fun a tl _ ih ↦ ?_)
    · obtain ⟨_, hrew_u₀⟩ := hu_rew u₀ hu₀_ne hu₀_k hu₀_U
      rw [show ofList (l.map inrG) = ofList (u₀.map inrG) * ofList (t.map inrG) by
        rw [← ht, List.map_append, ofList_append]]; exact RewritesTo.mul hrew_u₀ ih
    · rw [List.map_cons, ofList_cons]; exact ih.mul_left (of (Sum.inr a))
  have hpieces_all : ∀ k : ℕ, ∀ c : adjanCode {r}, c.val.toList.length ≤ k →
      RewritesTo R (ofList (c.val.toList.map inrG)) (of (Sum.inl (pieceToG c))) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c hck
      have hk_lt : ∀ c' : adjanCode {r}, c'.val.toList.length < c.val.toList.length →
          RewritesTo R (ofList (c'.val.toList.map inrG)) (of (Sum.inl (pieceToG c'))) :=
        fun c' hc' ↦ ih c'.val.toList.length (hc'.trans_le hck) c' le_rfl
      exact (hstep_from_lt c.val.toList.length hk_lt c.val.toList).tail
        (RewriteStep.of_rule (Or.inr (Or.inr ⟨c, rfl, rfl⟩)))
  have hpieces : ∀ c : adjanCode {r},
      RewritesTo R (ofList (c.val.toList.map inrG)) (of (Sum.inl (pieceToG c))) :=
    fun c ↦ hpieces_all c.val.toList.length c le_rfl
  exact ⟨hpieces, hstep_from_lt B fun c _ ↦ hpieces c⟩

private lemma rewritesTo_adjanSRS_relator_one {α : Type u} (r : FreeMonoid α) (hr : r ≠ 1)
    {L_r : List (adjanCode ({r} : Set (FreeMonoid α)))} (hL_r : (L_r.map Subtype.val).prod = r) :
    let U := adjanClosure ({r} : Set (FreeMonoid α)); let valG := evalInG r L_r
    let compressedPiece : adjanCode {r} → FreeMonoid (AdjanGroup r L_r ⊕ α) :=
      fun c ↦ compressU U valG c.val.toList.length c.val.toList
    let pieceToG : adjanCode {r} → AdjanGroup r L_r := fun c ↦ PresentedGroup.of c
    RewritesTo (adjanSRS compressedPiece pieceToG) (FreeMonoid.map Sum.inr r) 1 := by
  intro U valG compressedPiece pieceToG
  have hLr_ne : L_r ≠ [] := by
    rintro rfl; rw [List.map_nil, List.prod_nil] at hL_r; exact hr hL_r.symm
  have hpieces := (rewritesTo_adjanSRS_pieces_and_lists r L_r 0).1
  have hr_map : FreeMonoid.map (Sum.inr : α → AdjanGroup r L_r ⊕ α) r =
      (L_r.map fun c ↦ ofList (c.val.toList.map (Sum.inr : α → AdjanGroup r L_r ⊕ α))).prod :=
    (congrArg (FreeMonoid.map (Sum.inr : α → AdjanGroup r L_r ⊕ α)) hL_r.symm).trans
      (freeMonoid_map_inr_prod L_r)
  have h1 := rewritesTo_prod_map_inr compressedPiece pieceToG L_r fun c _ ↦ hpieces c
  have h2 : RewritesTo (adjanSRS compressedPiece pieceToG)
      (L_r.map fun c ↦ of (Sum.inl (pieceToG c))).prod (of (Sum.inl (L_r.map pieceToG).prod)) := by
    have hne : L_r.map pieceToG ≠ [] := fun h0 ↦ hLr_ne (List.map_eq_nil_iff.mp h0)
    simpa only [List.map_map, Function.comp_def] using
      rewritesTo_prod_map_inl compressedPiece pieceToG (L_r.map pieceToG) hne
  have hG1 : (L_r.map pieceToG).prod = (1 : AdjanGroup r L_r) := by
    have hp : (L_r.map pieceToG).prod =
        PresentedGroup.mk {adjanRelatorWord L_r} (adjanRelatorWord L_r) := by
      change _ = PresentedGroup.mk {adjanRelatorWord L_r} (L_r.map FreeGroup.of).prod
      rw [map_list_prod, List.map_map]; rfl
    rw [hp]; exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [hr_map]; refine (h1.trans h2).tail ?_; rw [hG1]; exact RewriteStep.of_rule (Or.inl ⟨rfl, rfl⟩)

private lemma adjanSRS_isConvergent_of_factorization {α : Type u} (r : FreeMonoid α)
    (L_r : List (adjanCode ({r} : Set (FreeMonoid α))))
    {cmax : adjanCode ({r} : Set (FreeMonoid α))} (hcmax_mem : cmax ∈ L_r)
    (hBmax : ∀ d : adjanCode ({r} : Set (FreeMonoid α)), d.val.toList.length ≤
        cmax.val.toList.length) :
    let U := adjanClosure ({r} : Set (FreeMonoid α)); let valG := evalInG r L_r
    let compressedPiece : adjanCode {r} → FreeMonoid (AdjanGroup r L_r ⊕ α) :=
      fun d ↦ compressU U valG d.val.toList.length d.val.toList
    let pieceToG : adjanCode {r} → AdjanGroup r L_r := fun d ↦ PresentedGroup.of d
    IsConvergentSystem (adjanSRS compressedPiece pieceToG) := by
  intro U valG compressedPiece pieceToG; let B := cmax.val.toList.length
  have hB_pos : 0 < B := toList_length_pos_of_ne_one cmax.property.2.1
  have hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂ :=
    fun _ _ h1 h2 heq ↦ evalInG_injective_of_length_lt r hcmax_mem h1 h2 heq
  have hstarts : ∀ d : adjanCode {r}, ∃ a t, compressedPiece d = of (Sum.inr a) * t :=
    fun d ↦ compressedPiece_startsWith_inr r valG d
  have hends : ∀ d : adjanCode {r}, ∃ a p, compressedPiece d = p * of (Sum.inr a) :=
    fun d ↦ compressedPiece_endsWith_inr r valG d
  have hno_adj : ∀ d : adjanCode {r}, ∀ A D : FreeMonoid (AdjanGroup r L_r ⊕ α),
      ∀ g₁ g₂ : AdjanGroup r L_r,
        compressedPiece d ≠ A * (of (Sum.inl g₁) * of (Sum.inl g₂)) * D := by
    intro d A D g₁ g₂ hfac
    have hA1 : A ≠ 1 := by
      rintro rfl; rw [one_mul] at hfac; obtain ⟨a, t, ht⟩ := hstarts d
      have := congrArg toList (ht.symm.trans hfac)
      simp only [toList_mul, toList_of, List.singleton_append] at this
      injection this with h_eq; cases h_eq
    have hD1 : D ≠ 1 := by
      rintro rfl; rw [mul_one] at hfac; obtain ⟨a, p, hp⟩ := hends d
      have := congrArg (fun z : FreeMonoid (AdjanGroup r L_r ⊕ α) ↦ z.toList.reverse)
        (hp.symm.trans hfac)
      simp only [toList_mul, toList_of, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append] at this
      injection this with h_eq; cases h_eq
    exact compressU_no_adj_inl U valG B hinj (hBmax d) hfac (Or.inr ⟨hA1, hD1, le_rfl⟩)
  have hexp_piece : ∀ d : adjanCode {r}, expand U valG B (compressedPiece d) = d.val := fun d ↦ by
    dsimp only [compressedPiece]; rw [expand_compressU U valG B hinj (hBmax d), ofList_toList]
  have hover : ∀ c₁ c₂ : adjanCode {r}, ∀ A M D : FreeMonoid (AdjanGroup r L_r ⊕ α),
      M ≠ 1 → compressedPiece c₁ = A * M → compressedPiece c₂ = M * D → A = 1 ∧ D = 1 := by
    intro c₁ c₂ A M D hM h1 h2
    have hM_exp := expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₁)
      (show compressedPiece c₁ = A * M * 1 by rw [mul_one, h1]) hM
    obtain ⟨hA_exp, hD_exp⟩ := isOverlapFree_irreducibleBase (hasPropertyA_adjanClosure {r})
      c₁.val c₁.property c₂.val c₂.property (expand U valG B A) (expand U valG B M)
          (expand U valG B D)
      (by rw [← hexp_piece c₁, h1, map_mul]) (by rw [← hexp_piece c₂, h2, map_mul]) hM_exp
    refine ⟨?_, ?_⟩
    · by_contra hA1; exact expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₁)
        (show compressedPiece c₁ = 1 * A * M by rw [one_mul, h1]) hA1 hA_exp
    · by_contra hD1; exact expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₂)
        (show compressedPiece c₂ = M * D * 1 by rw [mul_one, h2]) hD1 hD_exp
  have hinc : ∀ c₁ c₂ : adjanCode {r}, ∀ A D : FreeMonoid (AdjanGroup r L_r ⊕ α),
      compressedPiece c₁ = A * compressedPiece c₂ * D → A = 1 ∧ D = 1 := by
    intro c₁ c₂ A D hfac
    have hc12 : c₁.val = expand U valG B A * c₂.val * expand U valG B D := by
      rw [← hexp_piece c₁, hfac, map_mul, map_mul, hexp_piece c₂]
    by_cases hA1 : A = 1
    · subst hA1; rw [map_one, one_mul] at hc12; rw [one_mul] at hfac; refine ⟨rfl, ?_⟩
      by_contra hD1; have hD_exp := expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₁)
        (show compressedPiece c₁ = compressedPiece c₂ * D * 1 by rw [mul_one, hfac]) hD1
      exact (isBiprefixCode_adjanCode {r}).1.2 c₂.val c₂.property _ hD_exp (hc12 ▸ c₁.property)
    · by_cases hD1 : D = 1
      · subst hD1; rw [map_one, mul_one] at hc12; rw [mul_one] at hfac
        have hA_exp := expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₁)
          (show compressedPiece c₁ = 1 * A * compressedPiece c₂ by rw [one_mul, hfac]) hA1
        exact False.elim ((isBiprefixCode_adjanCode {r}).2.2 c₂.val c₂.property _ hA_exp
            (hc12 ▸ c₁.property))
      · have hA_exp := expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₁)
          (show compressedPiece c₁ = 1 * A * (compressedPiece c₂ * D) by
            rw [one_mul, ← mul_assoc, hfac]) hA1
        have hD_exp := expand_ne_one_of_factor_compressU U valG B hinj (hBmax c₁)
          (show compressedPiece c₁ = (A * compressedPiece c₂) * D * 1 by rw [mul_one, hfac]) hD1
        have hc_lt : c₂.val.toList.length < c₁.val.toList.length := by
          have h1 := congrArg (fun z : FreeMonoid α ↦ z.toList.length) hc12
          simp only [toList_mul, List.length_append] at h1
          have := toList_length_pos_of_ne_one hA_exp
          have := toList_length_pos_of_ne_one hD_exp; omega
        exact False.elim (compressU_ne_mul_of_mem_U_lt U valG B hinj (hBmax c₁) hfac
          (by rw [hexp_piece c₂]; exact c₂.property.2.1)
              (by rw [hexp_piece c₂]; exact c₂.property.1)
          (by rw [hexp_piece c₂]; exact hc_lt) (hstarts c₂))
  exact isConvergentSystem_adjanSRS compressedPiece pieceToG hstarts hends
    (fun d ↦ compressU_ne_inl_one U valG B (map_one valG) hinj (hBmax d) hB_pos d.val.toList)
    hno_adj hover hinc fun c₁ c₂ h ↦ Subtype.ext (by rw [← hexp_piece c₁, ← hexp_piece c₂, h])

private lemma adjanCode_singleton_min_and_inj {α : Type u} (r : FreeMonoid α) (hr : r ≠ 1) :
    (∀ c ∈ adjanCode ({r} : Set (FreeMonoid α)),
      IsMinimalInvertible (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) c) ∧
    (adjanCode ({r} : Set (FreeMonoid α))).InjOn
      (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) := by
  obtain ⟨L_r, hL_r⟩ := exists_adjanCode_factorization r
  have hLr_ne : L_r ≠ [] := by
    rintro rfl; rw [List.map_nil, List.prod_nil] at hL_r; exact hr hL_r.symm
  obtain ⟨cmax, hcmax_mem, hcmax_max⟩ := exists_max_length_mem L_r hLr_ne
  have hBmax : ∀ d : adjanCode {r}, d.val.toList.length ≤ cmax.val.toList.length :=
    fun d ↦ hcmax_max d (mem_adjanCode_factorization r hL_r d)
  let U := adjanClosure ({r} : Set (FreeMonoid α))
  let G := AdjanGroup r L_r; let valG := evalInG r L_r; let B := cmax.val.toList.length
  have hB_pos : 0 < B := toList_length_pos_of_ne_one cmax.property.2.1
  have hinj : ∀ u₁ u₂ : U, u₁.val.toList.length < B → u₂.val.toList.length < B →
      valG u₁ = valG u₂ → u₁ = u₂ :=
    fun _ _ h1 h2 heq ↦ evalInG_injective_of_length_lt r hcmax_mem h1 h2 heq
  let compressedPiece : adjanCode {r} → FreeMonoid (G ⊕ α) :=
    fun d ↦ compressU U valG d.val.toList.length d.val.toList
  let pieceToG : adjanCode {r} → G := fun d ↦ PresentedGroup.of d
  let R := adjanSRS compressedPiece pieceToG
  have hstarts : ∀ d : adjanCode {r}, ∃ a t, compressedPiece d = of (Sum.inr a) * t :=
    fun d ↦ compressedPiece_startsWith_inr r valG d
  have hexp_piece : ∀ d : adjanCode {r}, expand U valG B (compressedPiece d) = d.val := fun d ↦ by
    dsimp only [compressedPiece]; rw [expand_compressU U valG B hinj (hBmax d), ofList_toList]
  have hconv : IsConvergentSystem R :=
    adjanSRS_isConvergent_of_factorization r L_r hcmax_mem hBmax
  let instM : Monoid (NormalFormMonoid R) := hconv.instMonoidNormalFormMonoid
  let toNF : FreeMonoid α →* NormalFormMonoid R :=
    hconv.normalFormMulEquiv.symm.toMonoidHom.comp
      ((PresentedMonoid.mk R).comp (FreeMonoid.map (Sum.inr : α → G ⊕ α)))
  have hcomp : FreeMonoid.lift (fun a ↦ toNF (of a)) = toNF := by ext a; simp
  have htoNF_r : toNF r = 1 := by
    have hmk1 : PresentedMonoid.mk R (FreeMonoid.map (Sum.inr : α → G ⊕ α) r) = 1 :=
      (presentedMonoid_mk_eq_of_rewritesTo
        (rewritesTo_adjanSRS_relator_one r hr hL_r)).trans (map_one _)
    change hconv.normalFormMulEquiv.symm (PresentedMonoid.mk R (FreeMonoid.map _ r)) = 1
    rw [hmk1, map_one]
  let φ : SpecialMonoid ({r} : Set (FreeMonoid α)) →* NormalFormMonoid R :=
    SpecialMonoid.lift (fun a ↦ toNF (of a)) fun r' hr' ↦ by
      rw [Set.mem_singleton_iff.mp hr', hcomp, htoNF_r]
  have h1_irr : IsRewriteIrreducible R 1 := by
    rw [isRewriteIrreducible_one_iff]; intro r' hlr
    have hlt := wordWeight_lt_of_adjanSRS compressedPiece pieceToG hstarts hlr
    simp only [wordWeight, toList_one, List.map_nil, List.sum_nil] at hlt; omega
  refine ⟨fun c hc ↦ ?_, fun x₁ hx₁ x₂ hx₂ hmk ↦ ?_⟩
  · refine ⟨hc.2.1, isUnit_of_mem_adjanClosure (SpecialMonoid.mk {r}) (fun r' hr' ↦ by
      rw [Set.mem_singleton_iff.mp hr', SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton r)]
      exact isUnit_one) hc.1, fun p q hcpq hp1 hq1 hpu ↦ ?_⟩
    have hp_lt_B : p.toList.length < B := by
      have hc_le : c.toList.length ≤ B := hBmax ⟨c, hc⟩
      have hlen : c.toList.length = p.toList.length + q.toList.length := by
        simpa only [toList_mul, List.length_append] using congrArg (fun z ↦ z.toList.length) hcpq
      have := toList_length_pos_of_ne_one hq1; omega
    let w_p := compressU U valG B p.toList
    have hexp_p : expand U valG B w_p = p := by
      rw [← ofList_toList p]; exact expand_compressU U valG B hinj le_rfl p.toList
    have hp_list_ne : p.toList ≠ [] := fun h0 ↦ hp1 (FreeMonoid.ext h0)
    have hnopref_p : ¬ ∃ u, compressPred U B p.toList u := by
      rintro ⟨u, hu_ne, _, ⟨t, ht⟩, hu_U⟩
      have hp_split : p = ofList u * ofList t := by rw [← ofList_toList p, ← ht, ofList_append]
      have hu_ne1 : ofList u ≠ 1 := fun h1 ↦
        hu_ne (by simpa only [toList_ofList, toList_one] using congrArg toList h1)
      have hqt_ne : ofList t * q ≠ 1 := fun h0 ↦ hq1 (eq_one_of_mul_eq_one h0).2
      refine hqt_ne (adjanCode_no_proper_prefix_in_closure {r} (c := ⟨c, hc⟩) ?_ hu_U hu_ne1)
      change c = ofList u * (ofList t * q); rw [hcpq, hp_split, mul_assoc]
    have hw_p_starts : ∃ a tail, w_p = of (Sum.inr a) * tail :=
      ⟨p.toList.head hp_list_ne, _, compressU_neg U valG B hp_list_ne hnopref_p⟩
    have hw_p_irr : IsRewriteIrreducible R w_p := by
      rw [isRewriteIrreducible_iff_forall_ne_mul]; rintro A D l' r' hlr hfac
      rcases hlr with ⟨rfl, rfl⟩ | ⟨g₁, g₂, rfl, rfl⟩ | ⟨c', rfl, rfl⟩
      · exact compressU_ne_inl_one U valG B (map_one valG) hinj le_rfl hB_pos p.toList A D hfac
      · exact compressU_no_adj_inl U valG B hinj le_rfl hfac (Or.inl hp_lt_B)
      · have hp_fac : p = expand U valG B A * c'.val * expand U valG B D := by
          rw [← hexp_p, hfac, map_mul, map_mul, hexp_piece c']
        have hc'_lt_B : c'.val.toList.length < B := by
          have hlen := congrArg (fun z : FreeMonoid α ↦ z.toList.length) hp_fac
          simp only [toList_mul, List.length_append] at hlen; omega
        exact compressU_ne_mul_of_mem_U_lt U valG B hinj le_rfl hfac
          (by rw [hexp_piece c']; exact c'.property.2.1)
              (by rw [hexp_piece c']; exact c'.property.1)
          (by rw [hexp_piece c']; exact hc'_lt_B) (hstarts c')
    have hrew_p : RewritesTo R (FreeMonoid.map (Sum.inr : α → G ⊕ α) p) w_p := by
      rw [show FreeMonoid.map (Sum.inr : α → G ⊕ α) p =
        ofList (p.toList.map (Sum.inr : α → G ⊕ α)) from by rw [ofList_map, ofList_toList]]
      exact (rewritesTo_adjanSRS_pieces_and_lists r L_r B).2 p.toList
    have hnf_p : (φ (SpecialMonoid.mk ({r} : Set (FreeMonoid α)) p)).val = w_p := by
      rw [SpecialMonoid.lift_mk, hcomp]
      change (hconv.normalFormMulEquiv.symm (PresentedMonoid.mk R (FreeMonoid.map _ p))).val = w_p
      rw [IsConvergentSystem.normalFormMulEquiv_symm_apply_mk, NormalFormMonoid.val_mk]
      exact (hconv.eq_normalForm_of_rewritesTo_of_isRewriteIrreducible hrew_p hw_p_irr).symm
    let z : NormalFormMonoid R := ↑(hpu.map φ).unit⁻¹
    have hnf_zw : hconv.normalForm (z.val * w_p) = 1 := by
      have hval := congrArg NormalFormMonoid.val (hpu.map φ).unit.inv_mul
      change hconv.normalForm (z.val * (φ (SpecialMonoid.mk ({r} : Set (FreeMonoid α)) p)).val) =
        (@One.one (NormalFormMonoid R) instM.toOne).val at hval
      rwa [hnf_p, IsConvergentSystem.val_one_normalFormMonoid,
        hconv.normalForm_eq_self_of_isRewriteIrreducible h1_irr] at hval
    have hzw_ne : z.val * w_p ≠ 1 := by
      obtain ⟨_, _, htail⟩ := hw_p_starts; intro h0
      rw [(eq_one_of_mul_eq_one h0).2] at htail; have := congrArg toList htail; simp at this
    rcases RewritesTo.cases_head (hnf_zw ▸ hconv.rewritesTo_normalForm (z.val * w_p)) with
      h0 | ⟨_, hstep, _⟩
    · exact False.elim (hzw_ne h0)
    · rcases rewriteStep_iff.mp hstep with ⟨P, Q, L, R', hLR, hzw_eq, _⟩
      have hPz : P.toList.length < z.val.toList.length := by
        by_contra hle; push Not at hle
        obtain ⟨M', _, hwp_eq⟩ := levi_prefix_of_length_le
          (show z.val * w_p = P * (L * Q) by rw [hzw_eq, mul_assoc]) hle
        exact hw_p_irr _ ⟨M', Q, L, R', hLR, by rw [hwp_eq, mul_assoc], rfl⟩
      obtain ⟨A, hz_eq, hAQ⟩ := levi_prefix_of_length_le
        (show P * (L * Q) = z.val * w_p by rw [hzw_eq, mul_assoc]) hPz.le
      have hA_ne : A ≠ 1 := by rintro rfl; rw [mul_one] at hz_eq; subst hz_eq; omega
      have hAL : A.toList.length < L.toList.length := by
        by_contra hle; push Not at hle
        obtain ⟨M', hA_eq, _⟩ := levi_prefix_of_length_le hAQ hle
        exact z.isRewriteIrreducible _ ⟨P, M', L, R', hLR, by rw [hz_eq, hA_eq, mul_assoc], rfl⟩
      obtain ⟨M, hL_eq, hwp_eq⟩ := levi_prefix_of_length_le hAQ.symm hAL.le
      have hM_ne : M ≠ 1 := by rintro rfl; rw [mul_one] at hL_eq; subst hL_eq; omega
      rcases hLR with ⟨rfl, rfl⟩ | ⟨g₁, g₂, rfl, rfl⟩ | ⟨c', rfl, rfl⟩
      · have hlen := congrArg (fun z : FreeMonoid (G ⊕ α) ↦ z.toList.length) hL_eq
        simp only [len_mul, len_of_inl] at hlen
        have := toList_length_pos_of_ne_one hA_ne; have := toList_length_pos_of_ne_one hM_ne; omega
      · have hlen := congrArg (fun z : FreeMonoid (G ⊕ α) ↦ z.toList.length) hL_eq
        simp only [len_mul, len_of_inl] at hlen
        have := toList_length_pos_of_ne_one hA_ne; have := toList_length_pos_of_ne_one hM_ne
        have hA1len : A.toList.length = 1 := by omega
        obtain ⟨_, hMg⟩ := eq_of_mul_eq_two_inl_mid hL_eq hA1len
        obtain ⟨a, tail, htail⟩ := hw_p_starts
        have := congrArg toList (htail.symm.trans (by rw [hwp_eq, hMg]))
        simp only [toList_mul, toList_of, List.singleton_append] at this
        injection this with h_eq; cases h_eq
      · have hc'_split : c'.val = expand U valG B A * expand U valG B M := by
          rw [← hexp_piece c', hL_eq, map_mul]
        have hM_exp := expand_ne_one_of_factor_compressU U valG B hinj (hBmax c')
          (show compressedPiece c' = A * M * 1 by rw [mul_one, hL_eq]) hM_ne
        have hp_split : p = expand U valG B M * expand U valG B Q := by
          rw [← hexp_p, hwp_eq, map_mul]
        have hc_split : c = expand U valG B M * (expand U valG B Q * q) := by
          rw [hcpq, hp_split, mul_assoc]
        obtain ⟨_, hMU, hQqU⟩ := hasPropertyA_adjanClosure {r} (expand U valG B A)
          (expand U valG B M) (expand U valG B Q * q) (hc'_split ▸ c'.property.1) (hc_split ▸ hc.1)
        have hQq_ne : expand U valG B Q * q ≠ 1 := fun h0 ↦ hq1 (eq_one_of_mul_eq_one h0).2
        rcases hc.2.2 (expand U valG B M) (expand U valG B Q * q) hc_split hMU hQqU with h0 | h0
        · exact hM_exp h0
        · exact hQq_ne h0
  · by_cases heq : x₁ = x₂; · exact heq
    exfalso; classical
    let c₁ : adjanCode {r} := ⟨x₁, hx₁⟩; let c₂ : adjanCode {r} := ⟨x₂, hx₂⟩
    have hcne : c₁ ≠ c₂ := fun h ↦ heq (congrArg Subtype.val h)
    let n₁ : ℤ := (L_r.count c₁ : ℤ); let n₂ : ℤ := (L_r.count c₂ : ℤ)
    let fG : adjanCode ({r} : Set (FreeMonoid α)) → Multiplicative ℤ := fun c ↦
      Multiplicative.ofAdd (if c = c₁ then n₂ else if c = c₂ then -n₁ else 0)
    have hfG_rel : ∀ w ∈ ({adjanRelatorWord L_r} : Set _), FreeGroup.lift fG w = 1 := by
      rintro _ rfl
      have hfold : ∀ M : List (adjanCode {r}), FreeGroup.lift fG (M.map FreeGroup.of).prod =
          Multiplicative.ofAdd ((M.count c₁ : ℤ) * n₂ - (M.count c₂ : ℤ) * n₁) := by
        intro M; induction M with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.prod_cons, map_mul, FreeGroup.lift_apply_of, ih]
          dsimp only [fG]; rw [← ofAdd_add]; congr 1
          by_cases h1 : x = c₁
          · subst h1; rw [ite_eq_left rfl, List.count_cons_self, List.count_cons_of_ne hcne]
            push_cast; rw [Int.add_mul, Int.one_mul]; omega
          · by_cases h2 : x = c₂
            · subst h2
              rw [ite_eq_right h1, ite_eq_left rfl, List.count_cons_of_ne h1,
                List.count_cons_self]; push_cast; rw [Int.add_mul, Int.one_mul]; omega
            · rw [ite_eq_right h1, ite_eq_right h2, List.count_cons_of_ne h1,
                List.count_cons_of_ne h2]; omega
      have hzero : (L_r.count c₁ : ℤ) * n₂ - (L_r.count c₂ : ℤ) * n₁ = 0 := by
        dsimp only [n₁, n₂]; rw [Int.mul_comm, sub_self]
      rw [adjanRelatorWord, hfold L_r, hzero]; rfl
    let ψ : G →* Multiplicative ℤ := PresentedGroup.toGroup hfG_rel
    have hc_pos : 0 < L_r.count c₁ ∧ 0 < L_r.count c₂ :=
      ⟨List.count_pos_iff.mpr (mem_adjanCode_factorization r hL_r c₁),
        List.count_pos_iff.mpr (mem_adjanCode_factorization r hL_r c₂)⟩
    have hψ1 : ψ (PresentedGroup.of c₁) = Multiplicative.ofAdd n₂ := by
      dsimp only [ψ]; rw [PresentedGroup.toGroup.of]; simp [fG]
    have hψ2 : ψ (PresentedGroup.of c₂) = Multiplicative.ofAdd (-n₁) := by
      dsimp only [ψ]; rw [PresentedGroup.toGroup.of]; simp [fG, hcne.symm]
    have hne : ∀ {a b : G}, Multiplicative.toAdd (ψ a) ≠ Multiplicative.toAdd (ψ b) → a ≠ b :=
      fun h0 h ↦ h0 (congrArg (fun g ↦ Multiplicative.toAdd (ψ g)) h)
    have hc1_ne : (PresentedGroup.of c₁ : G) ≠ 1 :=
      hne (by rw [hψ1, map_one, toAdd_ofAdd, toAdd_one]; dsimp only [n₂]; omega)
    have hc2_ne : (PresentedGroup.of c₂ : G) ≠ 1 :=
      hne (by rw [hψ2, map_one, toAdd_ofAdd, toAdd_one]; dsimp only [n₁]; omega)
    have hc12_ne : (PresentedGroup.of c₁ : G) ≠ PresentedGroup.of c₂ :=
      hne (by rw [hψ1, hψ2, toAdd_ofAdd, toAdd_ofAdd]; dsimp only [n₁, n₂]; omega)
    have hirr_inl : ∀ g : G, g ≠ 1 → IsRewriteIrreducible R (of (Sum.inl g)) := by
      intro g hg; rw [isRewriteIrreducible_iff_forall_ne_mul]; rintro A D l' _ hlr hfac
      have hlen := congrArg (fun z : FreeMonoid (G ⊕ α) ↦ z.toList.length) hfac
      rcases hlr with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨c', rfl, rfl⟩
      · simp only [len_mul, len_of_inl] at hlen
        obtain rfl : A = 1 := eq_one_of_toList_length_zero (by omega)
        obtain rfl : D = 1 := eq_one_of_toList_length_zero (by omega)
        simp only [one_mul, mul_one] at hfac; exact hg (by simpa using of_injective hfac)
      · simp only [len_mul, len_of_inl] at hlen; omega
      · obtain ⟨a, _, ht⟩ := hstarts c'; rw [ht] at hfac
        have hm := congrArg (fun z : FreeMonoid _ ↦ Sum.inr a ∈ z.toList) hfac; simp at hm
    have hval_c : ∀ c : adjanCode {r}, (PresentedGroup.of c : G) ≠ 1 →
        (φ (SpecialMonoid.mk {r} c.val)).val = of (Sum.inl (PresentedGroup.of c)) := by
      intro c hc1; rw [SpecialMonoid.lift_mk, hcomp]
      change (hconv.normalFormMulEquiv.symm (PresentedMonoid.mk R (FreeMonoid.map _ c.val))).val = _
      rw [IsConvergentSystem.normalFormMulEquiv_symm_apply_mk, NormalFormMonoid.val_mk]
      refine (hconv.eq_normalForm_of_rewritesTo_of_isRewriteIrreducible ?_ (hirr_inl _ hc1)).symm
      rw [show FreeMonoid.map (Sum.inr : α → G ⊕ α) c.val =
        ofList (c.val.toList.map (Sum.inr : α → G ⊕ α)) from by rw [ofList_map, ofList_toList]]
      exact (rewritesTo_adjanSRS_pieces_and_lists r L_r B).1 c
    have hmk_nf := congrArg (fun m ↦ (φ m).val) hmk
    rw [hval_c c₁ hc1_ne, hval_c c₂ hc2_ne] at hmk_nf
    exact hc12_ne (by simpa using of_injective hmk_nf)

end FreeMonoidSide

/-- **Adjan's overlap code theorem (minimal invertibility)**: every word in
`FreeMonoid.adjanCode {r}` is minimal invertible in `SpecialMonoid {r}`. -/
theorem isMinimalInvertible_of_mem_adjanCode_singleton {α : Type u} (r : FreeMonoid α)
    {c : FreeMonoid α} (hc : c ∈ FreeMonoid.adjanCode ({r} : Set (FreeMonoid α))) :
    FreeMonoid.IsMinimalInvertible (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) c := by
  by_cases hr : r = 1
  · subst hr; rw [adjanCode_singleton_one] at hc; exact False.elim hc
  · exact (adjanCode_singleton_min_and_inj r hr).1 c hc

/-- **Adjan's overlap code injectivity**: distinct words in `FreeMonoid.adjanCode {r}` represent
distinct units in the one-relator special monoid `SpecialMonoid {r}`. -/
theorem injOn_mk_adjanCode_singleton {α : Type u} (r : FreeMonoid α) :
    (FreeMonoid.adjanCode ({r} : Set (FreeMonoid α))).InjOn
      (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) := by
  by_cases hr : r = 1
  · subst hr; rw [adjanCode_singleton_one]; exact Set.injOn_empty _
  · exact (adjanCode_singleton_min_and_inj r hr).2

section

open _root_.FreeMonoid

/-- **Adjan's overlap code theorem (code equality)**: for every one-relator special monoid
`SpecialMonoid {r}`, Adjan's overlap code `FreeMonoid.adjanCode {r}` coincides with the set of
minimal invertible pieces `SpecialMonoid.relatorMinimalPieces {r}`. -/
theorem adjanCode_singleton_eq_relatorMinimalPieces {α : Type u} (r : FreeMonoid α) :
    FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) =
      SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α)) := by
  obtain ⟨L_r, hL_r⟩ := exists_adjanCode_factorization r
  have hr_unit : IsUnit (SpecialMonoid.mk ({r} : Set (FreeMonoid α)) r) := by
    rw [SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one
  have huniq : L_r.map Subtype.val =
      minInvertiblePieces (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) r hr_unit := by
    refine minInvertiblePieces_unique hr_unit (fun u hu ↦ ?_) hL_r
    rcases List.mem_map.mp hu with ⟨c, _, rfl⟩
    exact isMinimalInvertible_of_mem_adjanCode_singleton r c.property
  ext u; rw [SpecialMonoid.mem_relatorMinimalPieces_iff]
  refine ⟨fun hu ↦ ⟨r, Set.mem_singleton r, ?_⟩, fun ⟨r', hr', hu⟩ ↦ ?_⟩
  · rw [← huniq]; exact List.mem_map.mpr ⟨⟨u, hu⟩, mem_adjanCode_factorization r hL_r ⟨u, hu⟩, rfl⟩
  · subst hr'; rw [← huniq] at hu; rcases List.mem_map.mp hu with ⟨c, _, rfl⟩; exact c.property

end

/-- Distinct minimal invertible pieces of a one-relator special monoid `SpecialMonoid {r}` map to
distinct units in `SpecialMonoid {r}`. -/
theorem injOn_mk_relatorMinimalPieces_singleton {α : Type u} (r : FreeMonoid α) :
    (SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α))).InjOn
      (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) := by
  rw [← adjanCode_singleton_eq_relatorMinimalPieces r]
  exact injOn_mk_adjanCode_singleton r

end PaperLib.GroupTheory.Semigroup

end
