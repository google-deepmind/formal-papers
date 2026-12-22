module

public import PaperLib.GroupTheory.Semigroup.SpecialMonoid

/-!
# Makanin's Unit-Group Presentation via Shortlex Unit Knuth–Bendix Completion

This module proves **Makanin's presentation theorem (1966)** unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary special monoids
`SpecialMonoid R` (`R : Set (FreeMonoid α)`), following Zhang's (1992) rewriting approach via
shortlex Knuth–Bendix completion of unit rules:

1. **Unit Knuth–Bendix closure (`PaperLib.GroupTheory.Semigroup.unitKB`)**: given a well-founded
   linear order on `α`, `unitKB R` is the smallest shortlex-decreasing rewriting relation closed
   under `R \ {1} → 1` and joinability of overlap and inclusion critical pairs.
2. **Convergence and invertibility invariance**: `unitKB R` is terminating, critical-pair joinable
   (hence convergent), presents `SpecialMonoid R`, and every rule `(l, r)` in `unitKB R` has
   invertible sides `IsUnit (mk R l)` and `IsUnit (mk R r)` whose minimal invertible factors are
   `mk R`-equivalent to pieces in `SpecialMonoid.relatorMinimalPieces R`.
3. **Makanin injectivity (`PaperLib.GroupTheory.Semigroup.eq_one_of_mk_prod_eq_one`)**: for any
   `R : Set (FreeMonoid α)` over any universe `u`, if a product of minimal invertible pieces of
   relators in `R` evaluates to `1` in `SpecialMonoid R`, then its image is `1` in every group
   `G` satisfying the Makanin equivalence identifications (`mk R u = mk R v → f u = f v`) and
   relator equations.

## Main definitions

* `PaperLib.GroupTheory.Semigroup.IsUnitKBClosed`, `PaperLib.GroupTheory.Semigroup.unitKB`.

## Main results

* `PaperLib.GroupTheory.Semigroup.isUnitKBClosed_unitKB`,
  `PaperLib.GroupTheory.Semigroup.unitKB_le_of_isUnitKBClosed`.
* `PaperLib.GroupTheory.Semigroup.shortlexLT_of_unitKB`,
  `PaperLib.GroupTheory.Semigroup.isTerminatingSystem_unitKB`,
  `PaperLib.GroupTheory.Semigroup.isCriticalPairJoinable_unitKB`,
  `PaperLib.GroupTheory.Semigroup.isConvergentSystem_unitKB`.
* `PaperLib.GroupTheory.Semigroup.mk_eq_of_unitKB`,
  `PaperLib.GroupTheory.Semigroup.rewritesTo_unitKB_one_of_mk_eq_one`,
  `PaperLib.GroupTheory.Semigroup.isUnit_of_unitKB`.
* `PaperLib.GroupTheory.Semigroup.eq_one_of_mk_prod_eq_one`.

## References

* G. S. Makanin (1966), *On the identity problem for finitely defined semigroups*,
  Dokl. Akad. Nauk SSSR 171, 285–287.
* L. Zhang (1992), *Applying rewriting methods to special monoids*, Math. Proc. Cambridge Philos.
  Soc. 112, 495–505, Theorem 3.4.
-/

public section

universe u v

namespace PaperLib.GroupTheory.Semigroup

open SpecialMonoid

/-! ### 1. Shortlex Trichotomy and the Unit Knuth–Bendix Closure `unitKB` -/

section UnitKB

private lemma list_lex_trichotomous {α : Type u} [LinearOrder α] :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁
  | [], [], _ => Or.inr (Or.inl rfl)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (.rel hab)
    · rcases list_lex_trichotomous as bs (Nat.succ.inj h) with hlt | rfl | hgt
      · exact Or.inl (.cons hlt)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons hgt))
    · exact Or.inr (Or.inr (.rel hba))

private lemma shortlexLT_trichotomous {α : Type u} [LinearOrder α] (u v : FreeMonoid α) :
    PaperLib.FreeMonoid.ShortlexLT u v ∨ u = v ∨ PaperLib.FreeMonoid.ShortlexLT v u := by
  rcases lt_trichotomy u.toList.length v.toList.length with hlt | heq | hgt
  · exact Or.inl (List.Shortlex.of_length_lt hlt)
  · rcases list_lex_trichotomous u.toList v.toList heq with hl | hl | hr
    · exact Or.inl (List.Shortlex.of_lex heq hl)
    · exact Or.inr (Or.inl (FreeMonoid.ext hl))
    · exact Or.inr (Or.inr (List.Shortlex.of_lex heq.symm hr))
  · exact Or.inr (Or.inr (List.Shortlex.of_length_lt hgt))

private lemma shortlexLT_one_of_ne_one {α : Type u} [LinearOrder α] {r : FreeMonoid α}
    (hr : r ≠ 1) : PaperLib.FreeMonoid.ShortlexLT 1 r := by
  refine List.Shortlex.of_length_lt ?_
  rw [FreeMonoid.toList_one, List.length_nil]
  exact Nat.pos_of_ne_zero fun h0 ↦ hr (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))

private lemma rewriteStep_mono {α : Type u} {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (h : ∀ l r, R₁ l r → R₂ l r) {u v : FreeMonoid α}
    (hs : PaperLib.FreeMonoid.RewriteStep R₁ u v) :
    PaperLib.FreeMonoid.RewriteStep R₂ u v := by
  rcases hs with ⟨p, q, l, r, hlr, rfl, rfl⟩
  exact ⟨p, q, l, r, h l r hlr, rfl, rfl⟩

private lemma rewritesTo_mono {α : Type u} {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (h : ∀ l r, R₁ l r → R₂ l r) {u v : FreeMonoid α}
    (hs : PaperLib.FreeMonoid.RewritesTo R₁ u v) :
    PaperLib.FreeMonoid.RewritesTo R₂ u v := by
  induction hs with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (rewriteStep_mono h hstep)

private lemma isCriticalPair_mono {α : Type u} {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (h : ∀ l r, R₁ l r → R₂ l r) {u v : FreeMonoid α}
    (hcp : PaperLib.FreeMonoid.IsCriticalPair R₁ u v) :
    PaperLib.FreeMonoid.IsCriticalPair R₂ u v := by
  rcases hcp with ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, hb, hl₁, hl₂, hu, hv⟩ |
      ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, hu, hv⟩
  · exact Or.inl ⟨l₁, r₁, l₂, r₂, a, b, c, h _ _ h₁, h _ _ h₂, hb, hl₁, hl₂, hu, hv⟩
  · exact Or.inr ⟨l₁, r₁, l₂, r₂, a, c, h _ _ h₁, h _ _ h₂, hl₁, hu, hv⟩

/-- Closure predicate for shortlex Knuth–Bendix completion of a special monoid relator set `R`:
`T` contains `(r, 1)` for every `r ∈ R \ {1}` and adds oriented minimal critical-pair normal forms
whenever two normal forms `u'` and `v'` of a critical pair `(u, v)` of `T` differ. -/
@[expose] def IsUnitKBClosed {α : Type u} [LinearOrder α] (R : Set (FreeMonoid α))
    (T : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  (∀ r ∈ R, r ≠ 1 → T r 1) ∧
    (∀ u v u' v' : FreeMonoid α,
      PaperLib.FreeMonoid.IsCriticalPair T u v →
      PaperLib.FreeMonoid.RewritesTo T u u' →
      PaperLib.FreeMonoid.RewritesTo T v v' →
      (PaperLib.FreeMonoid.ShortlexLT v' u' → T u' v') ∧
        (PaperLib.FreeMonoid.ShortlexLT u' v' → T v' u'))

/-- Definitional unfolding of `PaperLib.GroupTheory.Semigroup.IsUnitKBClosed`. -/
theorem isUnitKBClosed_def {α : Type u} [LinearOrder α] (R : Set (FreeMonoid α))
    (T : FreeMonoid α → FreeMonoid α → Prop) :
    IsUnitKBClosed R T =
      ((∀ r ∈ R, r ≠ 1 → T r 1) ∧
        (∀ u v u' v' : FreeMonoid α,
          PaperLib.FreeMonoid.IsCriticalPair T u v →
          PaperLib.FreeMonoid.RewritesTo T u u' →
          PaperLib.FreeMonoid.RewritesTo T v v' →
          (PaperLib.FreeMonoid.ShortlexLT v' u' → T u' v') ∧
            (PaperLib.FreeMonoid.ShortlexLT u' v' → T v' u'))) := rfl

/-- Characterization of `PaperLib.GroupTheory.Semigroup.IsUnitKBClosed`. -/
theorem isUnitKBClosed_iff {α : Type u} [LinearOrder α]
    {R : Set (FreeMonoid α)} {T : FreeMonoid α → FreeMonoid α → Prop} :
    IsUnitKBClosed R T ↔
      (∀ r ∈ R, r ≠ 1 → T r 1) ∧
        (∀ u v u' v' : FreeMonoid α,
          PaperLib.FreeMonoid.IsCriticalPair T u v →
          PaperLib.FreeMonoid.RewritesTo T u u' →
          PaperLib.FreeMonoid.RewritesTo T v v' →
          (PaperLib.FreeMonoid.ShortlexLT v' u' → T u' v') ∧
            (PaperLib.FreeMonoid.ShortlexLT u' v' → T v' u')) := Iff.rfl

/-- The **unit Knuth–Bendix rewriting system** `unitKB R` with respect to a linear order on `α`:
the least `IsUnitKBClosed R` relation on `FreeMonoid α`. -/
@[expose] def unitKB {α : Type u} [LinearOrder α] (R : Set (FreeMonoid α))
    (l r : FreeMonoid α) : Prop :=
  ∀ T : FreeMonoid α → FreeMonoid α → Prop, IsUnitKBClosed R T → T l r

/-- Definitional unfolding of `PaperLib.GroupTheory.Semigroup.unitKB`. -/
theorem unitKB_def {α : Type u} [LinearOrder α] (R : Set (FreeMonoid α)) (l r : FreeMonoid α) :
    unitKB R l r = ∀ T : FreeMonoid α → FreeMonoid α → Prop, IsUnitKBClosed R T → T l r := rfl

/-- Minimality principle for `PaperLib.GroupTheory.Semigroup.unitKB`: any `IsUnitKBClosed R`
relation `T` contains `unitKB R`. -/
theorem unitKB_le_of_isUnitKBClosed {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {T : FreeMonoid α → FreeMonoid α → Prop} (hT : IsUnitKBClosed R T)
    {l r : FreeMonoid α} (h : unitKB R l r) : T l r :=
  h T hT

/-- `unitKB R` itself satisfies `IsUnitKBClosed R`. -/
theorem isUnitKBClosed_unitKB {α : Type u} [LinearOrder α] (R : Set (FreeMonoid α)) :
    IsUnitKBClosed R (unitKB R) := by
  refine ⟨fun r hr hr1 T hT ↦ hT.1 r hr hr1, fun u v u' v' hcp hu hv ↦ ⟨fun hlt T hT ↦ ?_,
      fun hlt T hT ↦ ?_⟩⟩
  · have hle : ∀ a b, unitKB R a b → T a b := fun _ _ h ↦ h T hT
    exact (hT.2 u v u' v' (isCriticalPair_mono hle hcp) (rewritesTo_mono hle hu)
      (rewritesTo_mono hle hv)).1 hlt
  · have hle : ∀ a b, unitKB R a b → T a b := fun _ _ h ↦ h T hT
    exact (hT.2 u v u' v' (isCriticalPair_mono hle hcp) (rewritesTo_mono hle hu)
      (rewritesTo_mono hle hv)).2 hlt

/-- Every non-identity relator `r ∈ R` gives a rule `unitKB R r 1`. -/
theorem unitKB_of_mem {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {r : FreeMonoid α} (hr : r ∈ R) (hr1 : r ≠ 1) : unitKB R r 1 :=
  (isUnitKBClosed_unitKB R).1 r hr hr1

/-- Critical-pair completion rule (forward orientation) for `PaperLib.GroupTheory.Semigroup.unitKB`.
-/
theorem unitKB_of_criticalPair_left {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {u v u' v' : FreeMonoid α} (hcp : PaperLib.FreeMonoid.IsCriticalPair (unitKB R) u v)
    (hu : PaperLib.FreeMonoid.RewritesTo (unitKB R) u u')
    (hv : PaperLib.FreeMonoid.RewritesTo (unitKB R) v v')
    (hlt : PaperLib.FreeMonoid.ShortlexLT v' u') : unitKB R u' v' :=
  ((isUnitKBClosed_unitKB R).2 u v u' v' hcp hu hv).1 hlt

/-- Critical-pair completion rule (reverse orientation) for `PaperLib.GroupTheory.Semigroup.unitKB`.
-/
theorem unitKB_of_criticalPair_right {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {u v u' v' : FreeMonoid α} (hcp : PaperLib.FreeMonoid.IsCriticalPair (unitKB R) u v)
    (hu : PaperLib.FreeMonoid.RewritesTo (unitKB R) u u')
    (hv : PaperLib.FreeMonoid.RewritesTo (unitKB R) v v')
    (hlt : PaperLib.FreeMonoid.ShortlexLT u' v') : unitKB R v' u' :=
  ((isUnitKBClosed_unitKB R).2 u v u' v' hcp hu hv).2 hlt

/-- Every rule `(l, r)` in `unitKB R` strictly decreases in `PaperLib.FreeMonoid.ShortlexLT`. -/
theorem shortlexLT_of_unitKB {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {l r : FreeMonoid α} (h : unitKB R l r) : PaperLib.FreeMonoid.ShortlexLT r l :=
  unitKB_le_of_isUnitKBClosed (T := fun a b ↦ PaperLib.FreeMonoid.ShortlexLT b a)
    ⟨fun _ _ hr1 ↦ shortlexLT_one_of_ne_one hr1,
      fun _ _ _ _ _ _ _ ↦ ⟨fun hlt ↦ hlt, fun hlt ↦ hlt⟩⟩ h

/-- Every rule `(l, r)` in `unitKB R` has nonempty left-hand side `l ≠ 1`. -/
theorem ne_one_of_unitKB {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {l r : FreeMonoid α} (h : unitKB R l r) : l ≠ 1 := by
  intro h1
  subst h1
  have hlt := shortlexLT_of_unitKB h
  rw [PaperLib.FreeMonoid.shortlexLT_iff, List.shortlex_def, FreeMonoid.toList_one,
    List.length_nil] at hlt
  rcases hlt with h0 | ⟨hlen, hlex⟩
  · omega
  · have hnil : r.toList = [] := List.length_eq_zero_iff.mp hlen
    rw [hnil] at hlex
    cases hlex

/-- When `α` has well-founded order `[WellFoundedLT α]`, `unitKB R` is terminating. -/
theorem isTerminatingSystem_unitKB {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (R : Set (FreeMonoid α)) : PaperLib.FreeMonoid.IsTerminatingSystem (unitKB R) :=
  PaperLib.FreeMonoid.isTerminatingSystem_of_forall_shortlexLT fun _ _ h ↦ shortlexLT_of_unitKB h

/-- Every critical pair of `unitKB R` is joinable under `[WellFoundedLT α]`. -/
theorem isCriticalPairJoinable_unitKB {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (R : Set (FreeMonoid α)) : PaperLib.FreeMonoid.IsCriticalPairJoinable (unitKB R) := by
  intro u v hcp
  have hterm := isTerminatingSystem_unitKB R
  obtain ⟨u', hu'⟩ := Relation.exists_hasNormalForm_of_isTerminating hterm u
  obtain ⟨v', hv'⟩ := Relation.exists_hasNormalForm_of_isTerminating hterm v
  rcases shortlexLT_trichotomous u' v' with huv | rfl | hvu
  · exact ⟨u', hu'.1, hv'.1.tail (.of_rule (unitKB_of_criticalPair_right hcp hu'.1 hv'.1 huv))⟩
  · exact ⟨u', hu'.1, hv'.1⟩
  · exact ⟨v', hu'.1.tail (.of_rule (unitKB_of_criticalPair_left hcp hu'.1 hv'.1 hvu)), hv'.1⟩

/-- **Convergence of `unitKB R`**: over any well-founded linear order on `α`, `unitKB R` is both
terminating and confluent. -/
theorem isConvergentSystem_unitKB {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (R : Set (FreeMonoid α)) : PaperLib.FreeMonoid.IsConvergentSystem (unitKB R) :=
  (PaperLib.FreeMonoid.isConvergentSystem_iff_isCriticalPairJoinable
    (isTerminatingSystem_unitKB R)).mpr (isCriticalPairJoinable_unitKB R)

end UnitKB

/-! ### 2. Soundness for `SpecialMonoid R` and Invertibility of Rules -/

section SoundnessAndUnits

private lemma mk_eq_of_rewriteStep {α : Type u} {R : Set (FreeMonoid α)}
    {T : FreeMonoid α → FreeMonoid α → Prop} (hT : ∀ l r, T l r → mk R l = mk R r)
    {u v : FreeMonoid α} (hs : PaperLib.FreeMonoid.RewriteStep T u v) : mk R u = mk R v := by
  rcases hs with ⟨p, q, l, r, hlr, rfl, rfl⟩
  simp only [map_mul, hT l r hlr]

private lemma mk_eq_of_rewritesTo {α : Type u} {R : Set (FreeMonoid α)}
    {T : FreeMonoid α → FreeMonoid α → Prop} (hT : ∀ l r, T l r → mk R l = mk R r)
    {u v : FreeMonoid α} (hs : PaperLib.FreeMonoid.RewritesTo T u v) : mk R u = mk R v := by
  induction hs with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (mk_eq_of_rewriteStep hT hstep)

/-- Every rule `(l, r)` in `unitKB R` evaluates to equal elements in `SpecialMonoid R`. -/
theorem mk_eq_of_unitKB {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {l r : FreeMonoid α} (h : unitKB R l r) : mk R l = mk R r :=
  unitKB_le_of_isUnitKBClosed (T := fun a b ↦ mk R a = mk R b)
    ⟨fun r hr _ ↦ mk_eq_one_of_mem hr, fun u v u' v' hcp hu hv ↦ by
      have huv : mk R u = mk R v := by
        rcases hcp with ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, _, hl₁, hl₂, rfl, rfl⟩ |
            ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩
        · have h1 : mk R (a * b) = mk R r₁ := hl₁ ▸ h₁
          have h2 : mk R (b * c) = mk R r₂ := hl₂ ▸ h₂
          calc mk R (r₁ * c) = mk R (a * b) * mk R c := by rw [map_mul, h1]
            _ = mk R a * mk R (b * c) := by simp only [map_mul, mul_assoc]
            _ = mk R (a * r₂) := by rw [h2, map_mul]
        · have h1 : mk R (a * l₂ * c) = mk R u := hl₁ ▸ h₁
          calc mk R u = mk R a * mk R l₂ * mk R c := by rw [← h1, map_mul, map_mul]
            _ = mk R (a * r₂ * c) := by rw [map_mul, map_mul, h₂]
      have hu' : mk R u = mk R u' := mk_eq_of_rewritesTo (fun _ _ h ↦ h) hu
      have hv' : mk R v = mk R v' := mk_eq_of_rewritesTo (fun _ _ h ↦ h) hv
      have huv' : mk R u' = mk R v' := hu'.symm.trans (huv.trans hv')
      exact ⟨fun _ ↦ huv', fun _ ↦ huv'.symm⟩⟩ h

/-- In `SpecialMonoid R`, `mk R w = 1` implies `w` rewrites to `1` under `unitKB R`. -/
theorem rewritesTo_unitKB_one_of_mk_eq_one {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {R : Set (FreeMonoid α)} {w : FreeMonoid α} (hw : mk R w = 1) :
    PaperLib.FreeMonoid.RewritesTo (unitKB R) w 1 := by
  have hthue_rel : PaperLib.FreeMonoid.ThueEquiv (SpecialMonoidRel R) w 1 :=
    (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv (R := SpecialMonoidRel R)).mp hw
  have hthue_kb : PaperLib.FreeMonoid.ThueEquiv (unitKB R) w 1 := by
    have hgen : ∀ {x y : FreeMonoid α},
        PaperLib.FreeMonoid.ThueEquiv (SpecialMonoidRel R) x y →
          PaperLib.FreeMonoid.ThueEquiv (unitKB R) x y := by
      intro x y hxy
      induction hxy with
      | rel _ _ hstep =>
        rcases hstep with ⟨p, q, l, r, ⟨hlR, rfl⟩, rfl, rfl⟩
        by_cases hl1 : l = 1
        · subst hl1; exact .refl _
        · exact .of_rewriteStep ⟨p, q, l, 1, unitKB_of_mem hlR hl1, rfl, rfl⟩
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hgen hthue_rel
  obtain ⟨z, hwz, h1z⟩ := (isConvergentSystem_unitKB R).isChurchRosserSystem w 1 hthue_kb
  have h1_irr : PaperLib.FreeMonoid.IsRewriteIrreducible (unitKB R) 1 := by
    rw [PaperLib.FreeMonoid.isRewriteIrreducible_one_iff]
    intro r hr
    exact ne_one_of_unitKB hr rfl
  rwa [← h1_irr.eq_of_rewritesTo h1z] at hwz

/-- Every rule `(l, r)` in `unitKB R` has two-sided invertible sides in `SpecialMonoid R`. -/
theorem isUnit_of_unitKB {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {l r : FreeMonoid α} (h : unitKB R l r) : IsUnit (mk R l) ∧ IsUnit (mk R r) := by
  refine unitKB_le_of_isUnitKBClosed
    (T := fun a b ↦ mk R a = mk R b ∧ IsUnit (mk R a) ∧ IsUnit (mk R b))
    ⟨fun r hr _ ↦ ⟨mk_eq_one_of_mem hr, by rw [mk_eq_one_of_mem hr]; exact isUnit_one, isUnit_one⟩,
      fun u v u' v' hcp hu hv ↦ ?_⟩ h |>.2
  · have hmk : ∀ {x y : FreeMonoid α},
        PaperLib.FreeMonoid.RewritesTo
          (fun a b ↦ mk R a = mk R b ∧ IsUnit (mk R a) ∧ IsUnit (mk R b))
          x y → mk R x = mk R y :=
      fun hxy ↦ mk_eq_of_rewritesTo (fun _ _ h ↦ h.1) hxy
    have hu_unit : IsUnit (mk R u) ∧ mk R u = mk R v := by
      rcases hcp with ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, _, hl₁, hl₂, rfl, rfl⟩ |
          ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩
      · have hA := FreeMonoid.hasPropertyA_comap_isUnit (mk R) a b c
          (by change IsUnit (mk R (a * b)); rw [← hl₁]; exact h₁.2.1)
          (by change IsUnit (mk R (b * c)); rw [← hl₂]; exact h₂.2.1)
        have huc : IsUnit (mk R (r₁ * c)) := by
          rw [map_mul]; exact h₁.2.2.mul hA.2.2
        have hmk_uv : mk R (r₁ * c) = mk R (a * r₂) := by
          calc mk R (r₁ * c) = mk R l₁ * mk R c := by rw [map_mul, h₁.1]
            _ = mk R a * mk R l₂ := by rw [hl₁, hl₂]; simp only [map_mul, mul_assoc]
            _ = mk R (a * r₂) := by rw [map_mul, h₂.1]
        exact ⟨huc, hmk_uv⟩
      · have hmk_uv : mk R u = mk R (a * r₂ * c) := by
          calc mk R u = mk R l₁ := h₁.1.symm
            _ = mk R a * mk R l₂ * mk R c := by rw [hl₁, map_mul, map_mul]
            _ = mk R (a * r₂ * c) := by rw [h₂.1, map_mul, map_mul]
        exact ⟨h₁.2.2, hmk_uv⟩
    have hu_eq : mk R u = mk R u' := hmk hu
    have hv_eq : mk R v = mk R v' := hmk hv
    have huv' : mk R u' = mk R v' := hu_eq.symm.trans (hu_unit.2.trans hv_eq)
    have hu'_unit : IsUnit (mk R u') := hu_eq ▸ hu_unit.1
    have hv'_unit : IsUnit (mk R v') := huv' ▸ hu'_unit
    exact ⟨fun _ ↦ ⟨huv', hu'_unit, hv'_unit⟩, fun _ ↦ ⟨huv'.symm, hv'_unit, hu'_unit⟩⟩

end SoundnessAndUnits

/-! ### 3. Piece-Backing Invariance and Makanin Injectivity -/

section MakaninInjectivity

private def PieceBacked {α : Type u} (R : Set (FreeMonoid α)) (w : FreeMonoid α) : Prop :=
  ∃ hw : IsUnit (mk R w),
    ∀ p ∈ FreeMonoid.minInvertiblePieces (mk R) w hw,
      ∃ p₀ : relatorMinimalPieces R, mk R p = mk R p₀.val

private lemma pieceBacked_iff_exists_list {α : Type u} {R : Set (FreeMonoid α)}
    {w : FreeMonoid α} :
    PieceBacked R w ↔
      ∃ L : List (FreeMonoid α),
        (∀ p ∈ L, FreeMonoid.IsMinimalInvertible (mk R) p) ∧
        L.prod = w ∧
        (∀ p ∈ L, ∃ p₀ : relatorMinimalPieces R, mk R p = mk R p₀.val) := by
  constructor
  · rintro ⟨hw, hL⟩
    exact ⟨FreeMonoid.minInvertiblePieces (mk R) w hw,
      fun p hp ↦ FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hw hp,
      FreeMonoid.minInvertiblePieces_prod hw, hL⟩
  · rintro ⟨L, hmin, hprod, hback⟩
    have hw : IsUnit (mk R w) := by
      rw [← hprod]
      clear hprod hback
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.prod_cons, map_mul]
        exact (hmin x List.mem_cons_self).2.1.mul
          (ih (fun y hy ↦ hmin y (List.mem_cons_of_mem _ hy)))
    refine ⟨hw, ?_⟩
    rw [← FreeMonoid.minInvertiblePieces_unique hw hmin hprod]
    exact hback

private noncomputable def pieceImg {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] (f : relatorMinimalPieces R → G) (p : FreeMonoid α) : G :=
  @dite _ (∃ p₀ : relatorMinimalPieces R, mk R p = mk R p₀.val) (Classical.propDecidable _)
    (fun h ↦ f h.choose) (fun _ ↦ 1)

private lemma pieceImg_eq_of_mk_eq {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    {p : FreeMonoid α} {p₀ : relatorMinimalPieces R} (hp : mk R p = mk R p₀.val) :
    pieceImg f p = f p₀ := by
  have hex : ∃ q₀ : relatorMinimalPieces R, mk R p = mk R q₀.val := ⟨p₀, hp⟩
  rw [pieceImg, dite_eq_left hex]
  exact hf_eq _ _ (hex.choose_spec.symm.trans hp)

private lemma pieceImg_eq_of_mk_eq' {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    {p q : FreeMonoid α} (hpq : mk R p = mk R q)
    (hp : ∃ p₀ : relatorMinimalPieces R, mk R p = mk R p₀.val) :
    pieceImg f p = pieceImg f q := by
  rcases hp with ⟨p₀, hp₀⟩
  rw [pieceImg_eq_of_mk_eq hf_eq hp₀, pieceImg_eq_of_mk_eq hf_eq (hpq.symm.trans hp₀)]

private noncomputable def pieceEval {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] (f : relatorMinimalPieces R → G)
    {w : FreeMonoid α} (hw : IsUnit (mk R w)) : G :=
  ((FreeMonoid.minInvertiblePieces (mk R) w hw).map (pieceImg f)).prod

private lemma pieceEval_eq_list_prod {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] (f : relatorMinimalPieces R → G)
    {w : FreeMonoid α} (hw : IsUnit (mk R w))
    {L : List (FreeMonoid α)} (hmin : ∀ p ∈ L, FreeMonoid.IsMinimalInvertible (mk R) p)
    (hprod : L.prod = w) :
    pieceEval f hw = (L.map (pieceImg f)).prod := by
  rw [pieceEval, ← FreeMonoid.minInvertiblePieces_unique hw hmin hprod]

private lemma pieceBacked_one {α : Type u} (R : Set (FreeMonoid α)) :
    PieceBacked R 1 :=
  pieceBacked_iff_exists_list.mpr ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl,
    fun _ h ↦ False.elim (List.not_mem_nil h)⟩

private lemma pieceEval_one {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] (f : relatorMinimalPieces R → G)
    (hw : IsUnit (mk R 1)) : pieceEval f hw = 1 := by
  rw [pieceEval, FreeMonoid.minInvertiblePieces_one, List.map_nil, List.prod_nil]

private lemma pieceBacked_mul {α : Type u} {R : Set (FreeMonoid α)}
    {w₁ w₂ : FreeMonoid α} (hw₁ : PieceBacked R w₁) (hw₂ : PieceBacked R w₂) :
    PieceBacked R (w₁ * w₂) := by
  refine ⟨by rw [map_mul]; exact hw₁.1.mul hw₂.1, fun p hp ↦ ?_⟩
  rw [FreeMonoid.minInvertiblePieces_mul hw₁.1 hw₂.1, List.mem_append] at hp
  exact hp.elim (hw₁.2 p) (hw₂.2 p)

private lemma pieceEval_mul {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] (f : relatorMinimalPieces R → G)
    {w₁ w₂ : FreeMonoid α} (hw₁ : IsUnit (mk R w₁)) (hw₂ : IsUnit (mk R w₂))
    (hw₁₂ : IsUnit (mk R (w₁ * w₂))) :
    pieceEval f hw₁₂ = pieceEval f hw₁ * pieceEval f hw₂ := by
  rw [pieceEval, FreeMonoid.minInvertiblePieces_mul hw₁ hw₂, List.map_append, List.prod_append]
  rfl

private lemma pieceBacked_of_mem_rel {α : Type u} {R : Set (FreeMonoid α)}
    {r : FreeMonoid α} (hr : r ∈ R) : PieceBacked R r :=
  ⟨by rw [mk_eq_one_of_mem hr]; exact isUnit_one,
    fun p hp ↦ ⟨⟨p, ⟨r, hr, hp⟩⟩, rfl⟩⟩

private lemma list_map_attach_pieceImg {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    (r : FreeMonoid α) (hr : r ∈ R)
    (L : List (FreeMonoid α))
    (hL : ∀ u ∈ L, u ∈ FreeMonoid.minInvertiblePieces (mk R) r
      (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)) :
    (L.map (pieceImg f)).prod =
      (L.attach.map fun u ↦ f ⟨u.val, ⟨r, hr, hL u.val u.property⟩⟩).prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, List.attach_cons, List.map_cons, List.prod_cons,
      List.map_map]
    congr 1
    · exact pieceImg_eq_of_mk_eq hf_eq (p₀ := ⟨a, ⟨r, hr, hL a List.mem_cons_self⟩⟩) rfl
    · exact ih fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)

private lemma pieceEval_of_mem_rel {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    (hf_rel : ∀ (r : FreeMonoid α) (hr : r ∈ R),
      ((FreeMonoid.minInvertiblePieces (mk R) r
        (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)).attach.map
        fun u ↦ f ⟨u.val, ⟨r, hr, u.property⟩⟩).prod = 1)
    {r : FreeMonoid α} (hr : r ∈ R) (hr_unit : IsUnit (mk R r)) :
    pieceEval f hr_unit = 1 := by
  rw [pieceEval, list_map_attach_pieceImg hf_eq r hr _ (fun _ hu ↦ hu)]
  exact hf_rel r hr

private lemma split_list_at_cut {α : Type u} (L : List (FreeMonoid α))
    {p s : FreeMonoid α} (hps : p * s = L.prod) :
    (∃ L₁ L₂ : List (FreeMonoid α), L = L₁ ++ L₂ ∧ L₁.prod = p ∧ L₂.prod = s) ∨
      (∃ (L₁ : List (FreeMonoid α)) (w : FreeMonoid α) (L₂ : List (FreeMonoid α))
        (a t : FreeMonoid α),
        L = L₁ ++ [w] ++ L₂ ∧ p = L₁.prod * a ∧ w = a * t ∧ a ≠ 1 ∧ t ≠ 1 ∧ t * L₂.prod = s) := by
  induction L generalizing p with
  | nil =>
    rw [List.prod_nil] at hps
    have hlen : p.toList.length + s.toList.length = 0 := by
      have := congrArg (fun x : FreeMonoid α ↦ x.toList.length) hps
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.length_append,
        List.length_nil] using this
    have hp1 : p = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    have hs1 : s = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    exact Or.inl ⟨[], [], rfl, hp1.symm, hs1.symm⟩
  | cons w ws ih =>
    rw [List.prod_cons] at hps
    rcases PaperLib.FreeMonoid.levi_prefix_or hps with ⟨t, hw, hs⟩ | ⟨m, hp, hm⟩
    · by_cases hp1 : p = 1
      · subst hp1; rw [one_mul] at hps
        exact Or.inl ⟨[], w :: ws, rfl, rfl, hps.symm⟩
      · by_cases ht1 : t = 1
        · subst ht1; rw [mul_one] at hw; rw [one_mul] at hs
          exact Or.inl ⟨[w], ws, rfl, by simp [hw], hs.symm⟩
        · exact Or.inr ⟨[], w, ws, p, t, rfl, by simp, hw, hp1, ht1, hs.symm⟩
    · rcases ih hm.symm with ⟨L₁, L₂, rfl, rfl, hL₂⟩ |
          ⟨L₁, u, L₂, a, t, hws, hm1, hu, ha, ht, htL⟩
      · exact Or.inl ⟨w :: L₁, L₂, rfl, by rw [List.prod_cons, hp], hL₂⟩
      · exact Or.inr ⟨w :: L₁, u, L₂, a, t, by rw [hws]; rfl,
          by rw [List.prod_cons, hp, hm1, mul_assoc], hu, ha, ht, htL⟩

private lemma isMinimalInvertible_subst_mid {α : Type u} {R : Set (FreeMonoid α)}
    {w a l r m : FreeMonoid α} (hw : FreeMonoid.IsMinimalInvertible (mk R) w)
    (hw_eq : w = a * l * m) (ha : a ≠ 1) (hm : m ≠ 1)
    (hl_unit : IsUnit (mk R l)) (hmklr : mk R l = mk R r) :
    FreeMonoid.IsMinimalInvertible (mk R) (a * r * m) := by
  have hr_unit : IsUnit (mk R r) := hmklr ▸ hl_unit
  have har_ne : a * r * m ≠ 1 := fun h0 ↦ by
    have hlen := congrArg (fun z : FreeMonoid α ↦ z.toList.length) h0
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.length_append,
      List.length_nil] at hlen
    have ha_pos : 0 < a.toList.length :=
      Nat.pos_of_ne_zero fun h ↦ ha (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
    omega
  have harm_unit : IsUnit (mk R (a * r * m)) := by
    have heq : mk R (a * r * m) = mk R w := by
      rw [hw_eq, map_mul, map_mul, map_mul, map_mul, hmklr]
    exact heq ▸ hw.2.1
  refine ⟨har_ne, harm_unit, fun p q hpq hp1 hq1 hpu ↦ ?_⟩
  rcases le_or_gt p.toList.length a.toList.length with hpa | hap
  · obtain ⟨t, ha_eq, _⟩ := PaperLib.FreeMonoid.levi_prefix_of_length_le
      (show p * q = a * (r * m) by rw [← hpq, mul_assoc]) hpa
    have hqt : a * l * m = p * (t * l * m) := by rw [ha_eq]; simp only [mul_assoc]
    have htlm_ne : t * l * m ≠ 1 := fun h0 ↦ by
      have hl := congrArg (fun z : FreeMonoid α ↦ z.toList.length) h0
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.length_append,
        List.length_nil] at hl
      have hm_pos : 0 < m.toList.length :=
        Nat.pos_of_ne_zero fun h ↦ hm (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
      omega
    exact hw.2.2 p (t * l * m) (hw_eq.trans hqt) hp1 htlm_ne hpu
  · rcases lt_or_ge p.toList.length (a * r).toList.length with hpar | har_p
    · obtain ⟨r₁, hp_eq, hq_eq⟩ := PaperLib.FreeMonoid.levi_prefix_of_length_le
        (show a * (r * m) = p * q by rw [← mul_assoc, hpq]) hap.le
      obtain ⟨r₂, hr_eq, _⟩ := PaperLib.FreeMonoid.levi_prefix_of_length_le
        (show r₁ * q = r * m by rw [← hq_eq])
        (by
          have hp_len : p.toList.length = a.toList.length + r₁.toList.length := by
            rw [hp_eq, FreeMonoid.toList_mul, List.length_append]
          have har_len : (a * r).toList.length = a.toList.length + r.toList.length := by
            rw [FreeMonoid.toList_mul, List.length_append]
          omega)
      have hr₁_ne : r₁ ≠ 1 := by
        rintro rfl; rw [mul_one] at hp_eq; subst hp_eq; exact hap.ne rfl
      have hr₂_ne : r₂ ≠ 1 := by
        rintro rfl; rw [mul_one] at hr_eq; subst hr_eq
        rw [hp_eq] at hpar; exact hpar.ne rfl
      have hA := FreeMonoid.hasPropertyA_comap_isUnit (mk R) a r₁ r₂
        (by change IsUnit (mk R (a * r₁)); rw [← hp_eq]; exact hpu)
        (by change IsUnit (mk R (r₁ * r₂)); rw [← hr_eq]; exact hr_unit)
      have hlm_ne : l * m ≠ 1 := fun h0 ↦ by
        have hl := congrArg (fun z : FreeMonoid α ↦ z.toList.length) h0
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.length_append,
          List.length_nil] at hl
        have hm_pos : 0 < m.toList.length :=
          Nat.pos_of_ne_zero fun h ↦ hm (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
        omega
      exact hw.2.2 a (l * m) (by rw [hw_eq, mul_assoc]) ha hlm_ne hA.1
    · obtain ⟨m₁, hp_eq, hq_eq⟩ := PaperLib.FreeMonoid.levi_prefix_of_length_le
        (show (a * r) * m = p * q by exact hpq) har_p
      have hm_split : m = m₁ * q := hq_eq
      have hpref_eq : mk R (a * l * m₁) = mk R p := by
        rw [hp_eq, map_mul, map_mul, map_mul, map_mul, hmklr]
      exact hw.2.2 (a * l * m₁) q (by rw [hw_eq, hm_split]; simp only [mul_assoc])
        (fun h0 ↦ by
          have hl := congrArg (fun z : FreeMonoid α ↦ z.toList.length) h0
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.length_append,
            List.length_nil] at hl
          have ha_pos : 0 < a.toList.length :=
            Nat.pos_of_ne_zero fun h ↦ ha (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
          omega)
        hq1 (hpref_eq ▸ hpu)

private lemma pieceEval_rewriteStep {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    {p l r q : FreeMonoid α} (hl1 : l ≠ 1) (hmklr : mk R l = mk R r)
    (hl_ok : PieceBacked R l) (hr_ok : PieceBacked R r)
    (heval : pieceEval f hl_ok.1 = pieceEval f hr_ok.1)
    (hx_ok : PieceBacked R (p * l * q)) :
    ∃ hy_ok : PieceBacked R (p * r * q), pieceEval f hy_ok.1 = pieceEval f hx_ok.1 := by
  let L := FreeMonoid.minInvertiblePieces (mk R) (p * l * q) hx_ok.1
  have hL_prod : p * (l * q) = L.prod := by
    rw [FreeMonoid.minInvertiblePieces_prod, mul_assoc]
  rcases split_list_at_cut L hL_prod with ⟨L₁, L₂, hL, hpL₁, hlqL₂⟩ |
      ⟨L₁, w, L₂, a, t, hL, hpL₁, hw_eq, ha1, ht1, htL₂⟩
  · change FreeMonoid.minInvertiblePieces (mk R) (p * l * q) hx_ok.1 = L₁ ++ L₂ at hL
    have hL₁_min : ∀ u ∈ L₁, FreeMonoid.IsMinimalInvertible (mk R) u := fun u hu ↦
      FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1
        (hL ▸ List.mem_append_left L₂ hu)
    have hL₁_back : ∀ u ∈ L₁, ∃ p₀ : relatorMinimalPieces R, mk R u = mk R p₀.val := fun u hu ↦
      hx_ok.2 u (hL ▸ List.mem_append_left L₂ hu)
    have hp_ok : PieceBacked R p := pieceBacked_iff_exists_list.mpr ⟨L₁, hL₁_min, hpL₁, hL₁_back⟩
    have hlq_unit : IsUnit (mk R (l * q)) := by
      rw [← hlqL₂]
      have hL₂_min : ∀ u ∈ L₂, FreeMonoid.IsMinimalInvertible (mk R) u := fun u hu ↦
        FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1
          (hL ▸ List.mem_append_right L₁ hu)
      have hprod_unit : ∀ K : List (FreeMonoid α),
          (∀ u ∈ K, FreeMonoid.IsMinimalInvertible (mk R) u) → IsUnit (mk R K.prod) := by
        intro K hK
        induction K with
        | nil => simp
        | cons x xs ih =>
          rw [List.prod_cons, map_mul]
          exact (hK x List.mem_cons_self).2.1.mul
            (ih fun y hy ↦ hK y (List.mem_cons_of_mem _ hy))
      exact hprod_unit L₂ hL₂_min
    obtain ⟨L₂₁, L₂₂, hL₂, _, hL₂₂⟩ :=
      (FreeMonoid.minInvertiblePieces_prefix_isUnit_iff hlq_unit rfl).mp hl_ok.1
    have hL₂₂_min : ∀ u ∈ L₂₂, FreeMonoid.IsMinimalInvertible (mk R) u := fun u hu ↦
      FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hlq_unit
        (hL₂ ▸ List.mem_append_right L₂₁ hu)
    have hL₂₂_back : ∀ u ∈ L₂₂, ∃ p₀ : relatorMinimalPieces R, mk R u = mk R p₀.val := fun u hu ↦ by
      have huL : u ∈ FreeMonoid.minInvertiblePieces (mk R) (p * l * q) hx_ok.1 := by
        have h1 : u ∈ FreeMonoid.minInvertiblePieces (mk R) (l * q) hlq_unit :=
          hL₂ ▸ List.mem_append_right L₂₁ hu
        have hcat : FreeMonoid.minInvertiblePieces (mk R) (l * q) hlq_unit = L₂ :=
          (FreeMonoid.minInvertiblePieces_unique hlq_unit
            (fun y hy ↦ FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1
              (hL ▸ List.mem_append_right L₁ hy)) hlqL₂).symm
        rw [hcat] at h1
        exact hL ▸ List.mem_append_right L₁ h1
      exact hx_ok.2 u huL
    have hq_ok : PieceBacked R q := pieceBacked_iff_exists_list.mpr ⟨L₂₂, hL₂₂_min, hL₂₂, hL₂₂_back⟩
    have hlq_ok : PieceBacked R (l * q) := pieceBacked_mul hl_ok hq_ok
    have hplq_ok : PieceBacked R (p * (l * q)) := pieceBacked_mul hp_ok hlq_ok
    have hy_ok : PieceBacked R (p * r * q) := pieceBacked_mul (pieceBacked_mul hp_ok hr_ok) hq_ok
    refine ⟨hy_ok, ?_⟩
    rw [pieceEval_mul f (pieceBacked_mul hp_ok hr_ok).1 hq_ok.1 hy_ok.1,
      pieceEval_mul f hp_ok.1 hr_ok.1 (pieceBacked_mul hp_ok hr_ok).1]
    have hx_eq : pieceEval f hx_ok.1 = pieceEval f hplq_ok.1 := by
      simp only [pieceEval, mul_assoc]
    rw [hx_eq, pieceEval_mul f hp_ok.1 hlq_ok.1 hplq_ok.1,
      pieceEval_mul f hl_ok.1 hq_ok.1 hlq_ok.1, mul_assoc, heval]
  · change FreeMonoid.minInvertiblePieces (mk R) (p * l * q) hx_ok.1 = L₁ ++ [w] ++ L₂ at hL
    have hw_min : FreeMonoid.IsMinimalInvertible (mk R) w :=
      FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1
        (hL ▸ List.mem_append_left L₂ (List.mem_append_right L₁ (List.mem_singleton_self w)))
    rcases PaperLib.FreeMonoid.levi_prefix_or htL₂ with ⟨m, hl_eq, _⟩ | ⟨m, ht_eq, hq_eq⟩
    · exfalso
      by_cases hm1 : m = 1
      · rw [hm1, mul_one] at hl_eq
        exact (FreeMonoid.isMinimalInvertible_iff_suffix.mp hw_min).2.2 a t hw_eq ha1
          (hl_eq ▸ hl1) (hl_eq ▸ hl_ok.1)
      · have hA := FreeMonoid.hasPropertyA_comap_isUnit (mk R) a t m
          (by change IsUnit (mk R (a * t)); rw [← hw_eq]; exact hw_min.2.1)
          (by change IsUnit (mk R (t * m)); rw [← hl_eq]; exact hl_ok.1)
        exact hw_min.2.2 a t hw_eq ha1 ht1 hA.1
    · have hm1 : m ≠ 1 := by
        rintro rfl; rw [mul_one] at ht_eq
        exact (FreeMonoid.isMinimalInvertible_iff_suffix.mp hw_min).2.2 a t hw_eq ha1
          (ht_eq ▸ hl1) (ht_eq ▸ hl_ok.1)
      have hw_split : w = a * l * m := by rw [hw_eq, ht_eq, mul_assoc]
      have hw'_min := isMinimalInvertible_subst_mid hw_min hw_split ha1 hm1 hl_ok.1 hmklr
      have hw_mem : w ∈ FreeMonoid.minInvertiblePieces (mk R) (p * l * q) hx_ok.1 :=
        hL ▸ List.mem_append_left L₂ (List.mem_append_right L₁ (List.mem_singleton_self w))
      obtain ⟨p₀, hp₀⟩ := hx_ok.2 w hw_mem
      have hw'_back : ∃ q₀ : relatorMinimalPieces R, mk R (a * r * m) = mk R q₀.val :=
        ⟨p₀, by rw [map_mul, map_mul, ← hmklr, ← map_mul, ← map_mul, ← hw_split, hp₀]⟩
      let L' := L₁ ++ [a * r * m] ++ L₂
      have hL'_min : ∀ u ∈ L', FreeMonoid.IsMinimalInvertible (mk R) u := by
        intro u hu
        rcases List.mem_append.mp hu with hu1 | hu2
        · rcases List.mem_append.mp hu1 with hu11 | hu12
          · exact FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1
              (hL ▸ List.mem_append_left L₂ (List.mem_append_left [w] hu11))
          · rw [List.mem_singleton.mp hu12]; exact hw'_min
        · exact FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1
            (hL ▸ List.mem_append_right (L₁ ++ [w]) hu2)
      have hL'_back : ∀ u ∈ L', ∃ q₀ : relatorMinimalPieces R, mk R u = mk R q₀.val := by
        intro u hu
        rcases List.mem_append.mp hu with hu1 | hu2
        · rcases List.mem_append.mp hu1 with hu11 | hu12
          · exact hx_ok.2 u (hL ▸ List.mem_append_left L₂ (List.mem_append_left [w] hu11))
          · rw [List.mem_singleton.mp hu12]; exact hw'_back
        · exact hx_ok.2 u (hL ▸ List.mem_append_right (L₁ ++ [w]) hu2)
      have hL'_prod : L'.prod = p * r * q := by
        dsimp only [L']
        rw [List.prod_append, List.prod_append, List.prod_singleton, hpL₁, hq_eq]
        simp only [mul_assoc]
      have hy_ok : PieceBacked R (p * r * q) :=
        pieceBacked_iff_exists_list.mpr ⟨L', hL'_min, hL'_prod, hL'_back⟩
      refine ⟨hy_ok, ?_⟩
      rw [pieceEval_eq_list_prod f hy_ok.1 hL'_min hL'_prod,
        pieceEval_eq_list_prod f hx_ok.1
          (fun u hu ↦ FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hx_ok.1 hu)
          (FreeMonoid.minInvertiblePieces_prod hx_ok.1)]
      rw [hL]
      dsimp only [L']
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      have hw_img : pieceImg f (a * r * m) = pieceImg f w :=
        pieceImg_eq_of_mk_eq' hf_eq
          (by rw [hw_split, map_mul, map_mul, map_mul, map_mul, hmklr]) hw'_back
      rw [hw_img]

private lemma pieceEval_rewritesTo {α : Type u} {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    (T : FreeMonoid α → FreeMonoid α → Prop)
    (hT : ∀ l r, T l r →
      l ≠ 1 ∧ mk R l = mk R r ∧
        ∃ hl : PieceBacked R l, ∃ hr : PieceBacked R r, pieceEval f hl.1 = pieceEval f hr.1)
    {u v : FreeMonoid α} (huv : PaperLib.FreeMonoid.RewritesTo T u v) (hu : PieceBacked R u) :
    ∃ hv : PieceBacked R v, pieceEval f hv.1 = pieceEval f hu.1 := by
  induction huv with
  | refl => exact ⟨hu, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hbe⟩ := ih
    rcases hbc with ⟨p, q, l, r, hlr, rfl, rfl⟩
    obtain ⟨hl1, hmklr, hl_ok, hr_ok, heval⟩ := hT l r hlr
    obtain ⟨hc, hce⟩ := pieceEval_rewriteStep hf_eq hl1 hmklr hl_ok hr_ok heval hb
    exact ⟨hc, hce.trans hbe⟩

private lemma pieceEval_unitKB {α : Type u} [LinearOrder α] {R : Set (FreeMonoid α)}
    {G : Type v} [Group G] {f : relatorMinimalPieces R → G}
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    (hf_rel : ∀ (r : FreeMonoid α) (hr : r ∈ R),
      ((FreeMonoid.minInvertiblePieces (mk R) r
        (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)).attach.map
        fun u ↦ f ⟨u.val, ⟨r, hr, u.property⟩⟩).prod = 1) :
    ∀ l r, unitKB R l r →
      l ≠ 1 ∧ mk R l = mk R r ∧
        ∃ hl : PieceBacked R l, ∃ hr : PieceBacked R r, pieceEval f hl.1 = pieceEval f hr.1 := by
  let P : FreeMonoid α → FreeMonoid α → Prop := fun l r ↦
    l ≠ 1 ∧ mk R l = mk R r ∧
      ∃ hl : PieceBacked R l, ∃ hr : PieceBacked R r, pieceEval f hl.1 = pieceEval f hr.1
  have hclosed : IsUnitKBClosed R P := by
    refine ⟨fun r hr hr1 ↦ ⟨hr1, mk_eq_one_of_mem hr, pieceBacked_of_mem_rel hr,
        pieceBacked_one R, ?_⟩, fun u v u' v' hcp hu hv ↦ ?_⟩
    · rw [pieceEval_of_mem_rel hf_eq hf_rel hr, pieceEval_one f]
    · have huv : mk R u = mk R v ∧
          ∃ hu_ok : PieceBacked R u, ∃ hv_ok : PieceBacked R v,
            pieceEval f hu_ok.1 = pieceEval f hv_ok.1 := by
        rcases hcp with ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, _, hl₁, hl₂, hu_eq, hv_eq⟩ |
            ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, hu_eq, hv_eq⟩
        · subst hu_eq hv_eq
          obtain ⟨_, h1mk, hl₁_ok, hr₁_ok, heval1⟩ := h₁
          obtain ⟨_, h2mk, hl₂_ok, hr₂_ok, heval2⟩ := h₂
          have hab_unit : IsUnit (mk R (a * b)) := hl₁ ▸ hl₁_ok.1
          have hbc_unit : IsUnit (mk R (b * c)) := hl₂ ▸ hl₂_ok.1
          have hA := FreeMonoid.hasPropertyA_comap_isUnit (mk R) a b c hab_unit hbc_unit
          obtain ⟨La, Lbc, hL₁, haL, hbL⟩ :=
            (FreeMonoid.minInvertiblePieces_prefix_isUnit_iff hl₁_ok.1 hl₁).mp hA.1
          obtain ⟨Lb, Lc, hL₂, _, hcL⟩ :=
            (FreeMonoid.minInvertiblePieces_prefix_isUnit_iff hl₂_ok.1 hl₂).mp hA.2.1
          have ha_ok : PieceBacked R a := by
            refine pieceBacked_iff_exists_list.mpr ⟨La, fun x hx ↦ ?_, haL, fun x hx ↦ ?_⟩
            · exact FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hl₁_ok.1
                (hL₁ ▸ List.mem_append_left Lbc hx)
            · exact hl₁_ok.2 x (hL₁ ▸ List.mem_append_left Lbc hx)
          have hb_ok : PieceBacked R b := by
            refine pieceBacked_iff_exists_list.mpr ⟨Lbc, fun x hx ↦ ?_, hbL, fun x hx ↦ ?_⟩
            · exact FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hl₁_ok.1
                (hL₁ ▸ List.mem_append_right La hx)
            · exact hl₁_ok.2 x (hL₁ ▸ List.mem_append_right La hx)
          have hc_ok : PieceBacked R c := by
            refine pieceBacked_iff_exists_list.mpr ⟨Lc, fun x hx ↦ ?_, hcL, fun x hx ↦ ?_⟩
            · exact FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces hl₂_ok.1
                (hL₂ ▸ List.mem_append_right Lb hx)
            · exact hl₂_ok.2 x (hL₂ ▸ List.mem_append_right Lb hx)
          have hu_ok : PieceBacked R (r₁ * c) := pieceBacked_mul hr₁_ok hc_ok
          have hv_ok : PieceBacked R (a * r₂) := pieceBacked_mul ha_ok hr₂_ok
          have h1e : pieceEval f hl₁_ok.1 = pieceEval f ha_ok.1 * pieceEval f hb_ok.1 := by
            have hsame : pieceEval f hl₁_ok.1 = pieceEval f (pieceBacked_mul ha_ok hb_ok).1 := by
              simp only [pieceEval, hl₁]
            rw [hsame, pieceEval_mul f ha_ok.1 hb_ok.1]
          have h2e : pieceEval f hl₂_ok.1 = pieceEval f hb_ok.1 * pieceEval f hc_ok.1 := by
            have hsame : pieceEval f hl₂_ok.1 = pieceEval f (pieceBacked_mul hb_ok hc_ok).1 := by
              simp only [pieceEval, hl₂]
            rw [hsame, pieceEval_mul f hb_ok.1 hc_ok.1]
          have hmk_uv : mk R (r₁ * c) = mk R (a * r₂) := by
            calc mk R (r₁ * c) = mk R l₁ * mk R c := by rw [map_mul, h1mk]
              _ = mk R a * mk R l₂ := by rw [hl₁, hl₂]; simp only [map_mul, mul_assoc]
              _ = mk R (a * r₂) := by rw [map_mul, h2mk]
          refine ⟨hmk_uv, hu_ok, hv_ok, ?_⟩
          rw [pieceEval_mul f hr₁_ok.1 hc_ok.1 hu_ok.1, pieceEval_mul f ha_ok.1 hr₂_ok.1 hv_ok.1,
            ← heval1, ← heval2, h1e, h2e, mul_assoc]
        · subst hu_eq hv_eq
          obtain ⟨_, h1mk, hl₁_ok, hr₁_ok, heval1⟩ := h₁
          obtain ⟨hl₂1, h2mk, hl₂_ok, hr₂_ok, heval2⟩ := h₂
          have hl₁_eq_ok : PieceBacked R (a * l₂ * c) := hl₁ ▸ hl₁_ok
          obtain ⟨hv_ok, hv_eval⟩ :=
            pieceEval_rewriteStep hf_eq hl₂1 h2mk hl₂_ok hr₂_ok heval2 hl₁_eq_ok
          have hsame : pieceEval f hl₁_ok.1 = pieceEval f hl₁_eq_ok.1 := by
            simp only [pieceEval, hl₁]
          have hmk_uv : mk R u = mk R (a * r₂ * c) := by
            calc mk R u = mk R l₁ := h1mk.symm
              _ = mk R a * mk R l₂ * mk R c := by rw [hl₁, map_mul, map_mul]
              _ = mk R (a * r₂ * c) := by rw [h2mk, map_mul, map_mul]
          exact ⟨hmk_uv, hr₁_ok, hv_ok, heval1.symm.trans (hsame.trans hv_eval.symm)⟩
      rcases huv with ⟨hmk_uv, hu_ok, hv_ok, huv_eval⟩
      obtain ⟨hu'_ok, hu'_eval⟩ := pieceEval_rewritesTo hf_eq P (fun _ _ h ↦ h) hu hu_ok
      obtain ⟨hv'_ok, hv'_eval⟩ := pieceEval_rewritesTo hf_eq P (fun _ _ h ↦ h) hv hv_ok
      have hu_mk : mk R u = mk R u' :=
        mk_eq_of_rewritesTo (fun _ _ h ↦ h.2.1) hu
      have hv_mk : mk R v = mk R v' :=
        mk_eq_of_rewritesTo (fun _ _ h ↦ h.2.1) hv
      have huv'_mk : mk R u' = mk R v' := hu_mk.symm.trans (hmk_uv.trans hv_mk)
      have huv'_eval : pieceEval f hu'_ok.1 = pieceEval f hv'_ok.1 :=
        hu'_eval.trans (huv_eval.trans hv'_eval.symm)
      refine ⟨fun hlt ↦ ⟨?_, huv'_mk, hu'_ok, hv'_ok, huv'_eval⟩,
        fun hlt ↦ ⟨?_, huv'_mk.symm, hv'_ok, hu'_ok, huv'_eval.symm⟩⟩
      · intro h1; subst h1
        rw [PaperLib.FreeMonoid.shortlexLT_iff, List.shortlex_def, FreeMonoid.toList_one,
          List.length_nil] at hlt
        rcases hlt with h0 | ⟨hlen, hlex⟩
        · omega
        · rw [List.length_eq_zero_iff.mp hlen] at hlex; cases hlex
      · intro h1; subst h1
        rw [PaperLib.FreeMonoid.shortlexLT_iff, List.shortlex_def, FreeMonoid.toList_one,
          List.length_nil] at hlt
        rcases hlt with h0 | ⟨hlen, hlex⟩
        · omega
        · rw [List.length_eq_zero_iff.mp hlen] at hlex; cases hlex
  exact fun l r h ↦ unitKB_le_of_isUnitKBClosed hclosed h

/-- **Makanin's Theorem (Universal Injectivity Form)**: for any special monoid `SpecialMonoid R`
(`α : Type u`, `R : Set (FreeMonoid α)`), if a product of minimal invertible pieces of relators
in `R` maps to `1` in `SpecialMonoid R`, then its image in any group `G` satisfying the Makanin
identifications (`mk R u.1 = mk R v.1 → f u = f v`) and relator equations is `1`. -/
theorem eq_one_of_mk_prod_eq_one {α : Type u} (R : Set (FreeMonoid α))
    {G : Type v} [Group G] (f : relatorMinimalPieces R → G)
    (hf_eq : ∀ u v : relatorMinimalPieces R, mk R u.val = mk R v.val → f u = f v)
    (hf_rel : ∀ (r : FreeMonoid α) (hr : r ∈ R),
      ((FreeMonoid.minInvertiblePieces (mk R) r
        (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)).attach.map
        fun u ↦ f ⟨u.val, ⟨r, hr, u.property⟩⟩).prod = 1)
    (L : List (relatorMinimalPieces R))
    (hL : mk R (L.map Subtype.val).prod = 1) :
    (L.map f).prod = 1 := by
  classical
  have : IsWellOrder α WellOrderingRel := WellOrderingRel.isWellOrder
  let : LinearOrder α := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT α := WellOrderingRel.isWellOrder.wf
  have hrew : PaperLib.FreeMonoid.RewritesTo (unitKB R) (L.map Subtype.val).prod 1 :=
    rewritesTo_unitKB_one_of_mk_eq_one hL
  have hL_min : ∀ p ∈ L.map Subtype.val, FreeMonoid.IsMinimalInvertible (mk R) p := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
    rcases u.property with ⟨r, _, hu⟩
    exact FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hu
  have hL_back : ∀ p ∈ L.map Subtype.val, ∃ p₀ : relatorMinimalPieces R, mk R p = mk R p₀.val := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  have hL_ok : PieceBacked R (L.map Subtype.val).prod :=
    pieceBacked_iff_exists_list.mpr ⟨L.map Subtype.val, hL_min, rfl, hL_back⟩
  obtain ⟨h1_ok, h1_eval⟩ := pieceEval_rewritesTo hf_eq (unitKB R)
    (pieceEval_unitKB hf_eq hf_rel) hrew hL_ok
  rw [pieceEval_one f h1_ok.1, pieceEval_eq_list_prod f hL_ok.1 hL_min rfl] at h1_eval
  have hmap : ((L.map Subtype.val).map (pieceImg f)).prod = (L.map f).prod := by
    clear h1_eval hrew hL_ok hL hL_back hL_min
    induction L with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih]
      congr 1
      exact pieceImg_eq_of_mk_eq hf_eq (p₀ := u) rfl
  exact hmap.symm.trans h1_eval.symm

end MakaninInjectivity

/-! ### 4. Nontriviality and Derived Unit-Rule Example -/

section Witness

-- Concrete `[Nontrivial]` multi-relator example for `unitKB`: in
-- `R = {of 0 * of 1, of 2 * of 0 * of 1 * of 3}` (`ab = 1, cabd = 1` on `Fin 4`), `unitKB R`
-- derives the non-relator unit rule `cd → 1` (`unitKB R (of 2 * of 3) 1`) from the inclusion
-- critical pair of `ab` inside `cabd`, while `of 0` (`a`) and `of 2` (`c`) remain non-invertible.
example :
    let a : FreeMonoid (Fin 4) := FreeMonoid.of 0
    let b : FreeMonoid (Fin 4) := FreeMonoid.of 1
    let c : FreeMonoid (Fin 4) := FreeMonoid.of 2
    let d : FreeMonoid (Fin 4) := FreeMonoid.of 3
    let R : Set (FreeMonoid (Fin 4)) := {a * b, c * a * b * d}
    unitKB R (c * d) 1 ∧
      IsUnit (mk R (c * d)) ∧
      mk R (c * d) = 1 ∧
      ¬ IsUnit (of R 0) ∧
      ¬ IsUnit (of R 2) := by
  dsimp only
  let a : FreeMonoid (Fin 4) := FreeMonoid.of 0
  let b : FreeMonoid (Fin 4) := FreeMonoid.of 1
  let c : FreeMonoid (Fin 4) := FreeMonoid.of 2
  let d : FreeMonoid (Fin 4) := FreeMonoid.of 3
  let R : Set (FreeMonoid (Fin 4)) := {a * b, c * a * b * d}
  have hab : unitKB R (a * b) 1 :=
    unitKB_of_mem (Or.inl rfl) (fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp [a, b] at this)
  have hcabd : unitKB R (c * a * b * d) 1 :=
    unitKB_of_mem (Or.inr rfl) (fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp [a, b, c, d] at this)
  have hcp : PaperLib.FreeMonoid.IsCriticalPair (unitKB R) 1 (c * 1 * d) :=
    Or.inr ⟨c * a * b * d, 1, a * b, 1, c, d, hcabd, hab, by simp only [mul_assoc], rfl, rfl⟩
  have hlt : PaperLib.FreeMonoid.ShortlexLT 1 (c * d) :=
    shortlexLT_one_of_ne_one (fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp [c, d] at this)
  have hcd_kb : unitKB R (c * d) 1 :=
    unitKB_of_criticalPair_right hcp (.refl 1)
      (by simpa only [mul_one] using PaperLib.FreeMonoid.RewritesTo.refl (c * d)) hlt
  have hcd_mk : mk R (c * d) = 1 := mk_eq_of_unitKB hcd_kb
  let f0 : Fin 4 → Semigroup.BicyclicMonoid
    | 0 => Semigroup.BicyclicMonoid.p
    | 1 => Semigroup.BicyclicMonoid.q
    | 2 => 1
    | 3 => 1
  let f2 : Fin 4 → Semigroup.BicyclicMonoid
    | 0 => 1
    | 1 => 1
    | 2 => Semigroup.BicyclicMonoid.p
    | 3 => Semigroup.BicyclicMonoid.q
  have hf0 : ∀ r ∈ R, FreeMonoid.lift f0 r = 1 := by
    rintro r (rfl | rfl) <;> simp [a, b, c, d, f0, Semigroup.BicyclicMonoid.p_mul_q]
  have hf2 : ∀ r ∈ R, FreeMonoid.lift f2 r = 1 := by
    rintro r (rfl | rfl) <;> simp [a, b, c, d, f2, Semigroup.BicyclicMonoid.p_mul_q]
  have hnot_p : ¬ IsUnit Semigroup.BicyclicMonoid.p := by
    rintro ⟨u, hu⟩
    have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
      rw [← hu]; exact u.inv_mul
    have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
    have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
    simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
      Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
      Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
    omega
  refine ⟨hcd_kb, hcd_mk ▸ isUnit_one, hcd_mk,
    fun hu ↦ by have h := hu.map (lift f0 hf0); rw [lift_of] at h; exact hnot_p h,
    fun hu ↦ by have h := hu.map (lift f2 hf2); rw [lift_of] at h; exact hnot_p h⟩

end Witness

end PaperLib.GroupTheory.Semigroup

end

