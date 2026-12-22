module

public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import TauCeti.GroupTheory.PresentedGroup

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Signed Alphabets, Free-Group Cancellation Rewriting, and Monoid Presentations of Groups

Signed-word involutions, free-group cancellation string rewriting, convergence onto reduced signed
words, and canonical multiplicative equivalences between signed monoid presentations and group
presentations inside `namespace PaperLib.FreeMonoid`.

## Main declarations

* `PaperLib.FreeMonoid.signedInv`, `PaperLib.FreeMonoid.signedInvEquiv`: formal sign-flip
  involution on `α × Bool`.
* `PaperLib.FreeMonoid.wordInv`, `PaperLib.FreeMonoid.wordInvEquiv`: formal anti-involution on
  `FreeMonoid (α × Bool)`.
* `PaperLib.FreeMonoid.toFreeGroup`: canonical surjective monoid homomorphism
  `FreeMonoid (α × Bool) →* FreeGroup α`.
* `PaperLib.FreeMonoid.freeGroupCancelRel`, `PaperLib.FreeMonoid.signedGroupRel`: free-group
  cancellation rules and signed relator monoid presentation rules on `FreeMonoid (α × Bool)`.
* `PaperLib.FreeMonoid.isLengthReducing_freeGroupCancelRel`,
  `PaperLib.FreeMonoid.isConvergentSystem_freeGroupCancelRel`,
  `PaperLib.FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff`,
  `PaperLib.FreeMonoid.thueEquiv_freeGroupCancelRel_iff`,
  `PaperLib.FreeMonoid.presentedMonoidFreeGroupCancelEquiv`.
* `PaperLib.FreeMonoid.instGroupPresentedMonoidSignedGroupRel`,
  `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv`,
  `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquivOfNormalClosureEq`.
* `PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel`,
  `PaperLib.FreeMonoid.IsConvergentSystem.presentedGroup_mk_toFreeGroup_eq_iff_normalForm_eq`,
  `PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedGroup`.

## References

* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  ISBN 0-521-77920-0.
* T. Evans, *The Word Problem for Abstract Algebras*, Journal of the London Mathematical Society,
  1951, doi:10.1112/jlms/s1-26.1.64.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 89, Springer-Verlag, Berlin, 1977, ISBN 3-540-07642-5.
* F. Otto, M. Katsura, and Y. Kobayashi, *Infinite Convergent String-rewriting Systems and
  Cross-sections for Finitely Presented Monoids*, Journal of Symbolic Computation, 1998,
  doi:10.1006/jsco.1998.0230.
* C. C. Squier, *Word problems and a homological finiteness condition for monoids*, Journal of Pure
  and Applied Algebra, 1987, doi:10.1016/0022-4049(87)90129-0.
-/

public section

namespace PaperLib.FreeMonoid

open _root_.FreeMonoid

section SignedWords
variable {α : Type*}

/-- Formal sign-flip inverse `(x, ε) ↦ (x, !ε)` on the signed alphabet `α × Bool`. -/
@[expose] def signedInv (a : α × Bool) : α × Bool := (a.1, !a.2)

/-- Definitional unfolding of `PaperLib.FreeMonoid.signedInv`. -/
theorem signedInv_def (a : α × Bool) : signedInv a = (a.1, !a.2) := rfl

/-- Evaluating `PaperLib.FreeMonoid.signedInv` on a pair `(x, b)` flips the sign bit `b`. -/
@[simp, grind =] theorem signedInv_mk (x : α) (b : Bool) : signedInv (x, b) = (x, !b) := rfl

/-- `PaperLib.FreeMonoid.signedInv` preserves the underlying alphabet letter. -/
@[simp, grind =] theorem fst_signedInv (a : α × Bool) : (signedInv a).1 = a.1 := rfl

/-- `PaperLib.FreeMonoid.signedInv` negates the sign bit. -/
@[simp, grind =] theorem snd_signedInv (a : α × Bool) : (signedInv a).2 = !a.2 := rfl

/-- `PaperLib.FreeMonoid.signedInv` is an involution on `α × Bool`. -/
@[simp, grind =] theorem signedInv_signedInv (a : α × Bool) : signedInv (signedInv a) = a := by
  rcases a with ⟨x, b⟩; simp

/-- The formal letter inverse `signedInv` has no fixed points on `α × Bool`. -/
theorem signedInv_ne_self (a : α × Bool) : signedInv a ≠ a := by
  rcases a with ⟨x, b⟩; simp

/-- The formal letter inverse `signedInv` is injective on `α × Bool`. -/
theorem signedInv_injective : Function.Injective (signedInv (α := α)) :=
  Function.Involutive.injective signedInv_signedInv

/-- Bundled fixed-point-free involution `α × Bool ≃ α × Bool` induced by `signedInv`. -/
@[expose] def signedInvEquiv (α : Type*) : α × Bool ≃ α × Bool where
  toFun := signedInv
  invFun := signedInv
  left_inv := signedInv_signedInv
  right_inv := signedInv_signedInv

/-- Evaluating `PaperLib.FreeMonoid.signedInvEquiv` yields `PaperLib.FreeMonoid.signedInv`. -/
@[simp, grind =] theorem signedInvEquiv_apply (a : α × Bool) :
    signedInvEquiv α a = signedInv a := rfl

/-- `PaperLib.FreeMonoid.signedInvEquiv` is self-inverse. -/
@[simp, grind =] theorem signedInvEquiv_symm : (signedInvEquiv α).symm = signedInvEquiv α := rfl

/-- Formal word involution `w ↦ w̅` on `FreeMonoid (α × Bool)` reversing letter order and flipping
every sign via `FreeGroup.invRev`. -/
@[expose] def wordInv (w : FreeMonoid (α × Bool)) : FreeMonoid (α × Bool) :=
  ofList (FreeGroup.invRev w.toList)

/-- Definitional unfolding of `PaperLib.FreeMonoid.wordInv`. -/
theorem wordInv_def (w : FreeMonoid (α × Bool)) :
    wordInv w = ofList (FreeGroup.invRev w.toList) := rfl

/-- Underlying list of `PaperLib.FreeMonoid.wordInv w` is `FreeGroup.invRev w.toList`. -/
@[simp, grind =] theorem toList_wordInv (w : FreeMonoid (α × Bool)) :
    (wordInv w).toList = FreeGroup.invRev w.toList := rfl

/-- Action of `PaperLib.FreeMonoid.wordInv` on a word constructed via `FreeMonoid.ofList`. -/
@[simp, grind =] theorem wordInv_ofList (L : List (α × Bool)) :
    wordInv (ofList L) = ofList (FreeGroup.invRev L) := rfl

/-- `PaperLib.FreeMonoid.wordInv` sends the empty word `1` to `1`. -/
@[simp, grind =] theorem wordInv_one : wordInv (1 : FreeMonoid (α × Bool)) = 1 := rfl

/-- `PaperLib.FreeMonoid.wordInv` sends a single letter `of a` to `of (signedInv a)`. -/
@[simp, grind =] theorem wordInv_of (a : α × Bool) : wordInv (of a) = of (signedInv a) := rfl

/-- `PaperLib.FreeMonoid.wordInv` is a contravariant anti-homomorphism with respect to
multiplication. -/
@[simp, grind =] theorem wordInv_mul (u v : FreeMonoid (α × Bool)) :
    wordInv (u * v) = wordInv v * wordInv u :=
  FreeMonoid.ext (by simp)

/-- `PaperLib.FreeMonoid.wordInv` is an involution on `FreeMonoid (α × Bool)`. -/
@[simp, grind =] theorem wordInv_wordInv (w : FreeMonoid (α × Bool)) :
    wordInv (wordInv w) = w :=
  FreeMonoid.ext (by simp)

/-- Formal word inversion preserves signed-word length. -/
@[grind =] theorem length_toList_wordInv (w : FreeMonoid (α × Bool)) :
    (wordInv w).toList.length = w.toList.length := by simp

/-- A signed word's formal inverse is `1` if and only if the word itself is `1`. -/
@[simp, grind =] theorem wordInv_eq_one_iff {w : FreeMonoid (α × Bool)} :
    wordInv w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by simpa using congrArg wordInv h, fun h ↦ by simp [h]⟩

/-- Self-inverse bijection `FreeMonoid (α × Bool) ≃ FreeMonoid (α × Bool)` induced by `wordInv`. -/
@[expose] def wordInvEquiv (α : Type*) : FreeMonoid (α × Bool) ≃ FreeMonoid (α × Bool) where
  toFun := wordInv
  invFun := wordInv
  left_inv := wordInv_wordInv
  right_inv := wordInv_wordInv

/-- Evaluating `PaperLib.FreeMonoid.wordInvEquiv` yields `PaperLib.FreeMonoid.wordInv`. -/
@[simp, grind =] theorem wordInvEquiv_apply (w : FreeMonoid (α × Bool)) :
    wordInvEquiv α w = wordInv w := rfl

/-- `PaperLib.FreeMonoid.wordInvEquiv` is self-inverse. -/
@[simp, grind =] theorem wordInvEquiv_symm : (wordInvEquiv α).symm = wordInvEquiv α := rfl

/-- Canonical surjective monoid homomorphism `FreeMonoid (α × Bool) →* FreeGroup α` evaluating each
signed letter `(x, true)` as `FreeGroup.of x` and `(x, false)` as `(FreeGroup.of x)⁻¹`. -/
@[expose] def toFreeGroup : FreeMonoid (α × Bool) →* FreeGroup α :=
  lift fun a ↦ FreeGroup.mk [a]

/-- Definitional unfolding of `PaperLib.FreeMonoid.toFreeGroup`. -/
theorem toFreeGroup_def :
    (toFreeGroup (α := α)) = lift fun a ↦ FreeGroup.mk [a] := rfl

/-- Evaluating `PaperLib.FreeMonoid.toFreeGroup` on `ofList L` produces `FreeGroup.mk L`. -/
@[simp, grind =] theorem toFreeGroup_ofList (L : List (α × Bool)) :
    toFreeGroup (ofList L) = FreeGroup.mk L := by
  rw [toFreeGroup_def, lift_ofList]
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih, FreeGroup.mul_mk, List.singleton_append]

/-- Evaluating `PaperLib.FreeMonoid.toFreeGroup` on a single letter `of a` produces
`FreeGroup.mk [a]`. -/
@[simp, grind =] theorem toFreeGroup_of (a : α × Bool) :
    toFreeGroup (of a) = FreeGroup.mk [a] := rfl

/-- Evaluation of a positive signed generator `(x, true)` under `toFreeGroup`. -/
theorem toFreeGroup_of_true (x : α) : toFreeGroup (of (x, true)) = FreeGroup.of x := rfl

/-- Evaluation of a negative signed generator `(x, false)` under `toFreeGroup`. -/
theorem toFreeGroup_of_false (x : α) :
    toFreeGroup (of (x, false)) = (FreeGroup.of x)⁻¹ :=
  (FreeGroup.inv_mk_singleton (x, true)).symm

/-- `PaperLib.FreeMonoid.toFreeGroup` intertwines `PaperLib.FreeMonoid.wordInv` with group
inversion in `FreeGroup α`. -/
@[simp, grind =] theorem toFreeGroup_wordInv (w : FreeMonoid (α × Bool)) :
    toFreeGroup (wordInv w) = (toFreeGroup w)⁻¹ := by
  rw [← ofList_toList w, wordInv_ofList, toFreeGroup_ofList, toFreeGroup_ofList, FreeGroup.inv_mk]

/-- The evaluation homomorphism `toFreeGroup : FreeMonoid (α × Bool) →* FreeGroup α` is
surjective. -/
theorem toFreeGroup_surjective : Function.Surjective (toFreeGroup (α := α)) := by
  rintro ⟨L⟩
  exact ⟨ofList L, toFreeGroup_ofList L⟩

/-- Free-group cancellation rewriting rules `R_inv(α)` on `FreeMonoid (α × Bool)`, consisting of all
pairs `(of a * of (signedInv a), 1)` for `a : α × Bool`. -/
@[expose] def freeGroupCancelRel (α : Type*) (u v : FreeMonoid (α × Bool)) : Prop :=
  v = 1 ∧ ∃ a : α × Bool, u = of a * of (signedInv a)

/-- Definitional unfolding of `PaperLib.FreeMonoid.freeGroupCancelRel`. -/
theorem freeGroupCancelRel_def (α : Type*) (u v : FreeMonoid (α × Bool)) :
    freeGroupCancelRel α u v = (v = 1 ∧ ∃ a : α × Bool, u = of a * of (signedInv a)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.freeGroupCancelRel`. -/
@[grind =] theorem freeGroupCancelRel_iff {u v : FreeMonoid (α × Bool)} :
    freeGroupCancelRel α u v ↔ v = 1 ∧ ∃ a : α × Bool, u = of a * of (signedInv a) := Iff.rfl

/-- Every adjacent inverse letter pair `of a * of (signedInv a)` cancels to `1` in
`freeGroupCancelRel α`. -/
theorem freeGroupCancelRel_of (a : α × Bool) :
    freeGroupCancelRel α (of a * of (signedInv a)) 1 :=
  ⟨rfl, a, rfl⟩

/-- Combined signed monoid presentation relation `R_grp(W)` on `FreeMonoid (α × Bool)` adjoining
relator rules `(w, 1)` for `w ∈ W` to `freeGroupCancelRel α`. -/
@[expose] def signedGroupRel (W : Set (FreeMonoid (α × Bool))) (u v : FreeMonoid (α × Bool)) :
    Prop :=
  freeGroupCancelRel α u v ∨ (u ∈ W ∧ v = 1)

/-- Definitional unfolding of `PaperLib.FreeMonoid.signedGroupRel`. -/
theorem signedGroupRel_def (W : Set (FreeMonoid (α × Bool)))
    (u v : FreeMonoid (α × Bool)) :
    signedGroupRel W u v = (freeGroupCancelRel α u v ∨ (u ∈ W ∧ v = 1)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.signedGroupRel`. -/
@[simp, grind =] theorem signedGroupRel_iff {W : Set (FreeMonoid (α × Bool))}
    {u v : FreeMonoid (α × Bool)} :
    signedGroupRel W u v ↔ freeGroupCancelRel α u v ∨ (u ∈ W ∧ v = 1) := Iff.rfl

end SignedWords

section FreeGroupCancellation
variable {α : Type*}

/-- One-step rewriting under `freeGroupCancelRel α` coincides with `FreeGroup.Red.Step` on
underlying signed-letter lists. -/
theorem rewriteStep_freeGroupCancelRel_iff_redStep {u v : FreeMonoid (α × Bool)} :
    RewriteStep (freeGroupCancelRel α) u v ↔ FreeGroup.Red.Step u.toList v.toList := by
  rw [rewriteStep_iff]
  constructor
  · rintro ⟨p, q, l, r, hlr, rfl, rfl⟩
    rcases freeGroupCancelRel_iff.mp hlr with ⟨rfl, ⟨x, b⟩, rfl⟩
    simpa only [toList_mul, toList_of, toList_one, signedInv_mk, List.cons_append,
      List.nil_append, List.append_nil, List.append_assoc] using
      (@FreeGroup.Red.Step.not α p.toList q.toList x b)
  · generalize hL₁ : u.toList = L₁
    generalize hL₂ : v.toList = L₂
    intro h
    rcases h with @⟨p, q, x, b⟩
    refine ⟨ofList p, ofList q, of (x, b) * of (signedInv (x, b)), 1,
      freeGroupCancelRel_of (x, b), FreeMonoid.ext ?_, FreeMonoid.ext ?_⟩
    · simp [hL₁]
    · simp [hL₂]

private lemma rewritesTo_freeGroupCancelRel_of_red {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.Red L₁ L₂) :
    RewritesTo (freeGroupCancelRel α) (ofList L₁) (ofList L₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    exact ih.tail (rewriteStep_freeGroupCancelRel_iff_redStep.mpr (by simpa using hs))

/-- Multi-step derivation under `freeGroupCancelRel α` coincides with `FreeGroup.Red` on underlying
signed-letter lists. -/
theorem rewritesTo_freeGroupCancelRel_iff_red {u v : FreeMonoid (α × Bool)} :
    RewritesTo (freeGroupCancelRel α) u v ↔ FreeGroup.Red u.toList v.toList := by
  constructor
  · rw [rewritesTo_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact FreeGroup.Red.refl
    | tail _ hs ih => exact ih.tail (rewriteStep_freeGroupCancelRel_iff_redStep.mp hs)
  · intro h
    simpa only [ofList_toList] using rewritesTo_freeGroupCancelRel_of_red h

/-- The free-group cancellation rewriting system `freeGroupCancelRel α` is length-reducing. -/
theorem isLengthReducing_freeGroupCancelRel (α : Type*) :
    IsLengthReducing (freeGroupCancelRel α) := by
  rw [isLengthReducing_iff]
  rintro l r hlr
  rcases freeGroupCancelRel_iff.mp hlr with ⟨rfl, a, rfl⟩
  simp

/-- Each one-step reduction in `freeGroupCancelRel α` decreases signed-word length by `2`. -/
theorem length_add_two_of_rewriteStep_freeGroupCancelRel {u v : FreeMonoid (α × Bool)}
    (h : RewriteStep (freeGroupCancelRel α) u v) :
    v.toList.length + 2 = u.toList.length :=
  (rewriteStep_freeGroupCancelRel_iff_redStep.mp h).length

/-- The free-group cancellation rewriting system `freeGroupCancelRel α` is terminating. -/
theorem isTerminatingSystem_freeGroupCancelRel (α : Type*) :
    IsTerminatingSystem (freeGroupCancelRel α) :=
  (isLengthReducing_freeGroupCancelRel α).isTerminatingSystem

/-- The free-group cancellation rewriting system `freeGroupCancelRel α` is confluent. -/
theorem isConfluentSystem_freeGroupCancelRel (α : Type*) :
    IsConfluentSystem (freeGroupCancelRel α) := by
  rw [isConfluentSystem_iff]
  intro u v w huv huw
  rcases FreeGroup.Red.church_rosser (rewritesTo_freeGroupCancelRel_iff_red.mp huv)
      (rewritesTo_freeGroupCancelRel_iff_red.mp huw) with ⟨L, hvL, hwL⟩
  exact rewriteJoinable_iff.mpr ⟨ofList L,
    rewritesTo_freeGroupCancelRel_iff_red.mpr (by simpa using hvL),
    rewritesTo_freeGroupCancelRel_iff_red.mpr (by simpa using hwL)⟩

/-- The free-group cancellation rewriting system `freeGroupCancelRel α` is convergent. -/
theorem isConvergentSystem_freeGroupCancelRel (α : Type*) :
    IsConvergentSystem (freeGroupCancelRel α) :=
  isConvergentSystem_iff.mpr
    ⟨isTerminatingSystem_freeGroupCancelRel α, isConfluentSystem_freeGroupCancelRel α⟩

/-- A signed word `w` is irreducible under `freeGroupCancelRel α` if and only if `w.toList` is
freely reduced (`FreeGroup.IsReduced w.toList`). -/
@[grind =] theorem isRewriteIrreducible_freeGroupCancelRel_iff
    {w : FreeMonoid (α × Bool)} :
    IsRewriteIrreducible (freeGroupCancelRel α) w ↔ FreeGroup.IsReduced w.toList := by
  rw [isRewriteIrreducible_iff, FreeGroup.isReduced_iff_not_step]
  exact ⟨fun h L hstep ↦ h (ofList L) (rewriteStep_freeGroupCancelRel_iff_redStep.mpr
      (by simpa using hstep)),
    fun h v hstep ↦ h v.toList (rewriteStep_freeGroupCancelRel_iff_redStep.mp hstep)⟩

/-- Formal word inversion preserves irreducibility under `freeGroupCancelRel α`. -/
theorem isRewriteIrreducible_freeGroupCancelRel_wordInv_iff {w : FreeMonoid (α × Bool)} :
    IsRewriteIrreducible (freeGroupCancelRel α) (wordInv w) ↔
      IsRewriteIrreducible (freeGroupCancelRel α) w := by
  rw [isRewriteIrreducible_freeGroupCancelRel_iff, isRewriteIrreducible_freeGroupCancelRel_iff,
    toList_wordInv, FreeGroup.isReduced_invRev]

private lemma toFreeGroup_rule_freeGroupCancelRel {l r : FreeMonoid (α × Bool)}
    (hlr : freeGroupCancelRel α l r) : toFreeGroup l = toFreeGroup r := by
  rcases freeGroupCancelRel_iff.mp hlr with ⟨rfl, ⟨x, b⟩, rfl⟩
  cases b
  · rw [map_mul, map_one, signedInv_mk, Bool.not_false, toFreeGroup_of_false, toFreeGroup_of_true,
      inv_mul_cancel]
  · rw [map_mul, map_one, signedInv_mk, Bool.not_true, toFreeGroup_of_true, toFreeGroup_of_false,
      mul_inv_cancel]

/-- One-step free-group cancellation preserves evaluation in `FreeGroup α`. -/
theorem toFreeGroup_eq_of_rewriteStep_freeGroupCancelRel {u v : FreeMonoid (α × Bool)}
    (h : RewriteStep (freeGroupCancelRel α) u v) : toFreeGroup u = toFreeGroup v :=
  (forall_rewriteStep_apply_eq_iff (freeGroupCancelRel α) toFreeGroup).mpr
    (fun _ _ hlr ↦ toFreeGroup_rule_freeGroupCancelRel hlr) u v h

/-- Multi-step free-group cancellation preserves evaluation in `FreeGroup α`. -/
theorem toFreeGroup_eq_of_rewritesTo_freeGroupCancelRel {u v : FreeMonoid (α × Bool)}
    (h : RewritesTo (freeGroupCancelRel α) u v) : toFreeGroup u = toFreeGroup v :=
  (forall_rewritesTo_apply_eq_iff (freeGroupCancelRel α) toFreeGroup).mpr
    (fun _ _ hlr ↦ toFreeGroup_rule_freeGroupCancelRel hlr) u v h

/-- Thue equivalence under `freeGroupCancelRel α` coincides with equality in `FreeGroup α` under
`toFreeGroup`. -/
theorem thueEquiv_freeGroupCancelRel_iff {u v : FreeMonoid (α × Bool)} :
    ThueEquiv (freeGroupCancelRel α) u v ↔ toFreeGroup u = toFreeGroup v := by
  constructor
  · exact (forall_thueEquiv_apply_eq_iff (freeGroupCancelRel α) toFreeGroup).mpr
      (fun _ _ hlr ↦ toFreeGroup_rule_freeGroupCancelRel hlr) u v
  · intro huv
    rw [← ofList_toList u, ← ofList_toList v, toFreeGroup_ofList, toFreeGroup_ofList,
      FreeGroup.Red.exact] at huv
    rcases huv with ⟨L, huL, hvL⟩
    exact RewriteJoinable.thueEquiv (rewriteJoinable_iff.mpr
      ⟨ofList L, rewritesTo_freeGroupCancelRel_iff_red.mpr (by simpa using huL),
        rewritesTo_freeGroupCancelRel_iff_red.mpr (by simpa using hvL)⟩)

/-- Canonical multiplicative isomorphism `PresentedMonoid (freeGroupCancelRel α) ≃* FreeGroup α`
induced by `toFreeGroup`. -/
@[expose] def presentedMonoidFreeGroupCancelEquiv (α : Type*) :
    PresentedMonoid (freeGroupCancelRel α) ≃* FreeGroup α where
  toFun := PresentedMonoid.lift (rels := freeGroupCancelRel α) (fun a ↦ FreeGroup.mk [a])
    (fun _ _ hlr ↦ thueEquiv_freeGroupCancelRel_iff.mp (.of_rule hlr))
  invFun := (Units.coeHom (PresentedMonoid (freeGroupCancelRel α))).comp <|
    FreeGroup.lift fun x ↦
      { val := PresentedMonoid.of (freeGroupCancelRel α) (x, true)
        inv := PresentedMonoid.of (freeGroupCancelRel α) (x, false)
        val_inv := PresentedMonoid.mk_eq_mk_of_rel (freeGroupCancelRel_of (x, true))
        inv_val := PresentedMonoid.mk_eq_mk_of_rel (freeGroupCancelRel_of (x, false)) }
  left_inv q := by
    let φ : PresentedMonoid (freeGroupCancelRel α) →* FreeGroup α :=
      PresentedMonoid.lift (rels := freeGroupCancelRel α) (fun a ↦ FreeGroup.mk [a])
        (fun _ _ hlr ↦ thueEquiv_freeGroupCancelRel_iff.mp (.of_rule hlr))
    let ψ : FreeGroup α →* PresentedMonoid (freeGroupCancelRel α) :=
      (Units.coeHom (PresentedMonoid (freeGroupCancelRel α))).comp <|
        FreeGroup.lift fun x ↦
          { val := PresentedMonoid.of (freeGroupCancelRel α) (x, true)
            inv := PresentedMonoid.of (freeGroupCancelRel α) (x, false)
            val_inv := PresentedMonoid.mk_eq_mk_of_rel (freeGroupCancelRel_of (x, true))
            inv_val := PresentedMonoid.mk_eq_mk_of_rel (freeGroupCancelRel_of (x, false)) }
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      ext ⟨x, b⟩
      cases b
      · change ψ (FreeGroup.mk [(x, false)]) = _
        rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from
          (FreeGroup.inv_mk_singleton (x, true)).symm]
        simp only [ψ, MonoidHom.comp_apply, map_inv, FreeGroup.lift_apply_of]
        rfl
      · change ψ (FreeGroup.of x) = _
        simp [ψ]
    exact DFunLike.congr_fun hcomp q
  right_inv g := DFunLike.congr_fun (show
    (PresentedMonoid.lift (rels := freeGroupCancelRel α) (fun a ↦ FreeGroup.mk [a])
      (fun _ _ hlr ↦ thueEquiv_freeGroupCancelRel_iff.mp (.of_rule hlr))).comp
      ((Units.coeHom (PresentedMonoid (freeGroupCancelRel α))).comp <|
        FreeGroup.lift fun x ↦
          { val := PresentedMonoid.of (freeGroupCancelRel α) (x, true)
            inv := PresentedMonoid.of (freeGroupCancelRel α) (x, false)
            val_inv := PresentedMonoid.mk_eq_mk_of_rel (freeGroupCancelRel_of (x, true))
            inv_val := PresentedMonoid.mk_eq_mk_of_rel (freeGroupCancelRel_of (x, false)) }) =
      MonoidHom.id _ by ext x; rfl) g
  map_mul' := map_mul _

/-- Definitional unfolding of `PaperLib.FreeMonoid.presentedMonoidFreeGroupCancelEquiv`. -/
theorem presentedMonoidFreeGroupCancelEquiv_def (α : Type*) :
    (presentedMonoidFreeGroupCancelEquiv α :
      PresentedMonoid (freeGroupCancelRel α) → FreeGroup α) =
      PresentedMonoid.lift (rels := freeGroupCancelRel α) (fun a ↦ FreeGroup.mk [a])
        (fun _ _ hlr ↦ thueEquiv_freeGroupCancelRel_iff.mp (.of_rule hlr)) := rfl

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidFreeGroupCancelEquiv` on a generator `of a`. -/
@[simp, grind =] theorem presentedMonoidFreeGroupCancelEquiv_of (a : α × Bool) :
    presentedMonoidFreeGroupCancelEquiv α (PresentedMonoid.of (freeGroupCancelRel α) a) =
      FreeGroup.mk [a] := rfl

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidFreeGroupCancelEquiv` on `PresentedMonoid.mk w`
yields `toFreeGroup w`. -/
@[simp, grind =] theorem presentedMonoidFreeGroupCancelEquiv_mk (w : FreeMonoid (α × Bool)) :
    presentedMonoidFreeGroupCancelEquiv α (PresentedMonoid.mk (freeGroupCancelRel α) w) =
      toFreeGroup w := by
  have hhom : (presentedMonoidFreeGroupCancelEquiv α).toMonoidHom.comp
      (PresentedMonoid.mk (freeGroupCancelRel α)) = toFreeGroup := by
    ext a
    exact presentedMonoidFreeGroupCancelEquiv_of a
  exact DFunLike.congr_fun hhom w

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidFreeGroupCancelEquiv` on
`FreeGroup.mk L`. -/
@[simp, grind =] theorem presentedMonoidFreeGroupCancelEquiv_symm_mk (L : List (α × Bool)) :
    (presentedMonoidFreeGroupCancelEquiv α).symm (FreeGroup.mk L) =
      PresentedMonoid.mk (freeGroupCancelRel α) (ofList L) := by
  apply (presentedMonoidFreeGroupCancelEquiv α).injective
  rw [MulEquiv.apply_symm_apply, presentedMonoidFreeGroupCancelEquiv_mk, toFreeGroup_ofList]

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidFreeGroupCancelEquiv` on
`FreeGroup.of x`. -/
@[simp, grind =] theorem presentedMonoidFreeGroupCancelEquiv_symm_of (x : α) :
    (presentedMonoidFreeGroupCancelEquiv α).symm (FreeGroup.of x) =
      PresentedMonoid.of (freeGroupCancelRel α) (x, true) :=
  presentedMonoidFreeGroupCancelEquiv_symm_mk [(x, true)]

end FreeGroupCancellation

section SignedGroupPresentation
variable {α : Type*}

/-- Right formal-inverse cancellation `mk w * mk (wordInv w) = 1` in
`PresentedMonoid (signedGroupRel W)`. -/
theorem mk_signedGroupRel_mul_wordInv (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    PresentedMonoid.mk (signedGroupRel W) w *
      PresentedMonoid.mk (signedGroupRel W) (wordInv w) = 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a u ih =>
    rw [wordInv_mul, wordInv_of, map_mul, map_mul, mul_assoc,
      ← mul_assoc (PresentedMonoid.mk (signedGroupRel W) u), ih, one_mul, ← map_mul]
    exact PresentedMonoid.mk_eq_mk_of_rel (Or.inl (freeGroupCancelRel_of a))

/-- Left formal-inverse cancellation `mk (wordInv w) * mk w = 1` in
`PresentedMonoid (signedGroupRel W)`. -/
theorem mk_signedGroupRel_wordInv_mul (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    PresentedMonoid.mk (signedGroupRel W) (wordInv w) *
      PresentedMonoid.mk (signedGroupRel W) w = 1 := by
  simpa only [wordInv_wordInv] using mk_signedGroupRel_mul_wordInv W (wordInv w)

/-- Group structure on `PresentedMonoid (signedGroupRel W)` extending its canonical `Monoid`
instance, with inversion induced constructively by `wordInv`. -/
instance instGroupPresentedMonoidSignedGroupRel (W : Set (FreeMonoid (α × Bool))) :
    Group (PresentedMonoid (signedGroupRel W)) where
  inv := Quotient.lift (fun w ↦ PresentedMonoid.mk (signedGroupRel W) (wordInv w))
    (fun u v huv ↦ left_inv_eq_right_inv (mk_signedGroupRel_wordInv_mul W u)
      ((PresentedMonoid.mk_eq_mk_iff.mpr huv).symm ▸ mk_signedGroupRel_mul_wordInv W v))
  inv_mul_cancel q := PresentedMonoid.inductionOn q fun w ↦ mk_signedGroupRel_wordInv_mul W w

/-- Inversion in `PresentedMonoid (signedGroupRel W)` on a word representative `mk w` is given by
`mk (wordInv w)`. -/
@[simp] theorem inv_mk_signedGroupRel (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    (PresentedMonoid.mk (signedGroupRel W) w)⁻¹ =
      PresentedMonoid.mk (signedGroupRel W) (wordInv w) := rfl

/-- Soundness of `signedGroupRel W` under generator evaluation into
`PresentedGroup (toFreeGroup '' W)`. -/
theorem lift_presentedGroup_eq_of_signedGroupRel (W : Set (FreeMonoid (α × Bool))) :
    ∀ u v : FreeMonoid (α × Bool), signedGroupRel W u v →
      lift (fun a : α × Bool ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a])) u =
        lift (fun a : α × Bool ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a])) v := by
  have hl : lift (fun a : α × Bool ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a])) =
      (PresentedGroup.mk (toFreeGroup '' W)).comp toFreeGroup := by ext a; rfl
  intro u v huv
  rw [hl]
  rcases signedGroupRel_iff.mp huv with hinv | ⟨huW, rfl⟩
  · simp only [MonoidHom.comp_apply, thueEquiv_freeGroupCancelRel_iff.mp (.of_rule hinv)]
  · simp only [MonoidHom.comp_apply, map_one]
    exact PresentedGroup.one_of_mem ⟨u, huW, rfl⟩

/-- Lifting positive signed generators from `FreeGroup α` to `PresentedMonoid (signedGroupRel W)`
evaluates `toFreeGroup w` to `PresentedMonoid.mk (signedGroupRel W) w`. -/
theorem lift_of_true_toFreeGroup_signedGroupRel (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    FreeGroup.lift (fun x ↦ PresentedMonoid.of (signedGroupRel W) (x, true)) (toFreeGroup w) =
      PresentedMonoid.mk (signedGroupRel W) w := by
  have hhom : (FreeGroup.lift fun x ↦ PresentedMonoid.of (signedGroupRel W) (x, true)).comp
      toFreeGroup = PresentedMonoid.mk (signedGroupRel W) := by
    ext ⟨x, b⟩
    cases b
    · simp only [MonoidHom.comp_apply, toFreeGroup_of_false, map_inv, FreeGroup.lift_apply_of,
        PresentedMonoid.of, inv_mk_signedGroupRel, wordInv_of, signedInv_mk, Bool.not_true]
    · simp [PresentedMonoid.of]
  exact DFunLike.congr_fun hhom w

/-- Every relator in `toFreeGroup '' W` vanishes under the positive-generator lift into
`PresentedMonoid (signedGroupRel W)`. -/
theorem lift_of_true_eq_one_of_mem_image_toFreeGroup (W : Set (FreeMonoid (α × Bool))) :
    ∀ r ∈ toFreeGroup '' W,
      FreeGroup.lift (fun x ↦ PresentedMonoid.of (signedGroupRel W) (x, true)) r = 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [lift_of_true_toFreeGroup_signedGroupRel]
  exact PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨hw, rfl⟩)

/-- Canonical multiplicative isomorphism
`PresentedMonoid (signedGroupRel W) ≃* PresentedGroup (toFreeGroup '' W)` induced by
`PresentedGroup.mk (toFreeGroup '' W) ∘ toFreeGroup`. -/
@[expose] def presentedMonoidSignedGroupRelEquiv (W : Set (FreeMonoid (α × Bool))) :
    PresentedMonoid (signedGroupRel W) ≃* PresentedGroup (toFreeGroup '' W) where
  toFun := PresentedMonoid.lift (rels := signedGroupRel W)
    (fun a ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a]))
    (lift_presentedGroup_eq_of_signedGroupRel W)
  invFun := PresentedGroup.toGroup (lift_of_true_eq_one_of_mem_image_toFreeGroup W)
  left_inv q := by
    let φ : PresentedMonoid (signedGroupRel W) →* PresentedGroup (toFreeGroup '' W) :=
      PresentedMonoid.lift (rels := signedGroupRel W)
        (fun a ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a]))
        (lift_presentedGroup_eq_of_signedGroupRel W)
    let ψ : PresentedGroup (toFreeGroup '' W) →* PresentedMonoid (signedGroupRel W) :=
      PresentedGroup.toGroup (lift_of_true_eq_one_of_mem_image_toFreeGroup W)
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      ext ⟨x, b⟩
      change ψ (PresentedGroup.mk (toFreeGroup '' W) (toFreeGroup (of (x, b)))) = _
      rw [PresentedGroup.toGroup_mk, lift_of_true_toFreeGroup_signedGroupRel]
      rfl
    exact DFunLike.congr_fun hcomp q
  right_inv g := by
    let φ : PresentedMonoid (signedGroupRel W) →* PresentedGroup (toFreeGroup '' W) :=
      PresentedMonoid.lift (rels := signedGroupRel W)
        (fun a ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a]))
        (lift_presentedGroup_eq_of_signedGroupRel W)
    let ψ : PresentedGroup (toFreeGroup '' W) →* PresentedMonoid (signedGroupRel W) :=
      PresentedGroup.toGroup (lift_of_true_eq_one_of_mem_image_toFreeGroup W)
    have hcomp : φ.comp ψ = MonoidHom.id _ := by
      ext x
      simp [φ, ψ, PresentedGroup.of]
      rfl
    exact DFunLike.congr_fun hcomp g
  map_mul' := map_mul _

/-- Definitional unfolding of `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv`. -/
theorem presentedMonoidSignedGroupRelEquiv_def (W : Set (FreeMonoid (α × Bool))) :
    (presentedMonoidSignedGroupRelEquiv W :
      PresentedMonoid (signedGroupRel W) → PresentedGroup (toFreeGroup '' W)) =
      PresentedMonoid.lift (rels := signedGroupRel W)
        (fun a ↦ PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk [a]))
        (lift_presentedGroup_eq_of_signedGroupRel W) := rfl

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv` on a positive generator
`(x, true)`. -/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquiv_of_true
    (W : Set (FreeMonoid (α × Bool))) (x : α) :
    presentedMonoidSignedGroupRelEquiv W (PresentedMonoid.of (signedGroupRel W) (x, true)) =
      PresentedGroup.of x := rfl

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv` on a negative generator
`(x, false)`. -/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquiv_of_false
    (W : Set (FreeMonoid (α × Bool))) (x : α) :
    presentedMonoidSignedGroupRelEquiv W (PresentedMonoid.of (signedGroupRel W) (x, false)) =
      (PresentedGroup.of x)⁻¹ := by
  change PresentedGroup.mk (toFreeGroup '' W) (toFreeGroup (of (x, false))) = _
  rw [toFreeGroup_of_false, map_inv, PresentedGroup.of]

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv` on `PresentedMonoid.mk w`.
-/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquiv_mk (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    presentedMonoidSignedGroupRelEquiv W (PresentedMonoid.mk (signedGroupRel W) w) =
      PresentedGroup.mk (toFreeGroup '' W) (toFreeGroup w) := by
  have hhom : (presentedMonoidSignedGroupRelEquiv W).toMonoidHom.comp
      (PresentedMonoid.mk (signedGroupRel W)) =
      (PresentedGroup.mk (toFreeGroup '' W)).comp toFreeGroup := by ext a; rfl
  exact DFunLike.congr_fun hhom w

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv` on
`PresentedGroup.of x`. -/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquiv_symm_of
    (W : Set (FreeMonoid (α × Bool))) (x : α) :
    (presentedMonoidSignedGroupRelEquiv W).symm (PresentedGroup.of x) =
      PresentedMonoid.of (signedGroupRel W) (x, true) := by
  apply (presentedMonoidSignedGroupRelEquiv W).injective
  rw [MulEquiv.apply_symm_apply, presentedMonoidSignedGroupRelEquiv_of_true]

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquiv` on a
free-group word representative `PresentedGroup.mk _ (FreeGroup.mk L)`. -/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquiv_symm_mk
    (W : Set (FreeMonoid (α × Bool))) (L : List (α × Bool)) :
    (presentedMonoidSignedGroupRelEquiv W).symm
        (PresentedGroup.mk (toFreeGroup '' W) (FreeGroup.mk L)) =
      PresentedMonoid.mk (signedGroupRel W) (ofList L) := by
  apply (presentedMonoidSignedGroupRelEquiv W).injective
  rw [MulEquiv.apply_symm_apply, presentedMonoidSignedGroupRelEquiv_mk, toFreeGroup_ofList]

/-- Canonical multiplicative isomorphism
`PresentedMonoid (signedGroupRel W) ≃* PresentedGroup S` whenever `toFreeGroup '' W` and `S` have
the same normal closure in `FreeGroup α`. -/
@[expose] def presentedMonoidSignedGroupRelEquivOfNormalClosureEq {S : Set (FreeGroup α)}
    {W : Set (FreeMonoid (α × Bool))}
    (hSW : Subgroup.normalClosure (toFreeGroup '' W) = Subgroup.normalClosure S) :
    PresentedMonoid (signedGroupRel W) ≃* PresentedGroup S :=
  (presentedMonoidSignedGroupRelEquiv W).trans (PresentedGroup.equivOfNormalClosureEq hSW)

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquivOfNormalClosureEq` on
`PresentedMonoid.mk w`. -/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquivOfNormalClosureEq_mk
    {S : Set (FreeGroup α)} {W : Set (FreeMonoid (α × Bool))}
    (hSW : Subgroup.normalClosure (toFreeGroup '' W) = Subgroup.normalClosure S)
    (w : FreeMonoid (α × Bool)) :
    presentedMonoidSignedGroupRelEquivOfNormalClosureEq hSW
        (PresentedMonoid.mk (signedGroupRel W) w) =
      PresentedGroup.mk S (toFreeGroup w) := by
  simp [presentedMonoidSignedGroupRelEquivOfNormalClosureEq]

/-- Evaluating the inverse of
`PaperLib.FreeMonoid.presentedMonoidSignedGroupRelEquivOfNormalClosureEq` on
`PresentedGroup.mk S (FreeGroup.mk L)`. -/
@[simp, grind =] theorem presentedMonoidSignedGroupRelEquivOfNormalClosureEq_symm_mk
    {S : Set (FreeGroup α)} {W : Set (FreeMonoid (α × Bool))}
    (hSW : Subgroup.normalClosure (toFreeGroup '' W) = Subgroup.normalClosure S)
    (L : List (α × Bool)) :
    (presentedMonoidSignedGroupRelEquivOfNormalClosureEq hSW).symm
        (PresentedGroup.mk S (FreeGroup.mk L)) =
      PresentedMonoid.mk (signedGroupRel W) (ofList L) := by
  simp [presentedMonoidSignedGroupRelEquivOfNormalClosureEq]

end SignedGroupPresentation

section ConvergentGroupPresentation
variable {α : Type*}

/-- Soundness of `R` under generator evaluation into `PresentedGroup S`. -/
theorem lift_presentedGroup_eq_of_sound {S : Set (FreeGroup α)}
    {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r)) :
    ∀ u v : FreeMonoid (α × Bool), R u v →
      lift (fun a : α × Bool ↦ PresentedGroup.mk S (FreeGroup.mk [a])) u =
        lift (fun a : α × Bool ↦ PresentedGroup.mk S (FreeGroup.mk [a])) v := by
  have hl : lift (fun a : α × Bool ↦ PresentedGroup.mk S (FreeGroup.mk [a])) =
      (PresentedGroup.mk S).comp toFreeGroup := by ext a; rfl
  intro u v huv
  simpa [hl] using hsound huv

/-- Two-sided unit in `(PresentedMonoid R)ˣ` attached to a generator `x : α` when adjacent inverse
signed letters cancel modulo `ThueEquiv R`. -/
@[expose] def genUnitPresentedMonoid {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1) (x : α) :
    (PresentedMonoid R)ˣ where
  val := PresentedMonoid.of R (x, true)
  inv := PresentedMonoid.of R (x, false)
  val_inv := presentedMonoid_mk_eq_iff_thueEquiv.mpr (hinv (x, true))
  inv_val := presentedMonoid_mk_eq_iff_thueEquiv.mpr (hinv (x, false))

/-- Lifting `genUnitPresentedMonoid hinv` from `FreeGroup α` into `PresentedMonoid R` evaluates
`toFreeGroup w` to `PresentedMonoid.mk R w`. -/
theorem coe_lift_genUnitPresentedMonoid_toFreeGroup
    {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (w : FreeMonoid (α × Bool)) :
    ((Units.coeHom (PresentedMonoid R)).comp (FreeGroup.lift (genUnitPresentedMonoid hinv)))
        (toFreeGroup w) =
      PresentedMonoid.mk R w := by
  have hhom : ((Units.coeHom (PresentedMonoid R)).comp
      (FreeGroup.lift (genUnitPresentedMonoid hinv))).comp toFreeGroup =
      PresentedMonoid.mk R := by
    ext ⟨x, b⟩
    cases b
    · simp only [MonoidHom.comp_apply, toFreeGroup_of_false, map_inv, FreeGroup.lift_apply_of]
      rfl
    · simp only [MonoidHom.comp_apply, toFreeGroup_of_true, FreeGroup.lift_apply_of]
      rfl
  exact DFunLike.congr_fun hhom w

/-- Every relator `s ∈ S` maps to `1` under `FreeGroup.lift (genUnitPresentedMonoid hinv)` when `s`
admits a signed representative killed modulo `ThueEquiv R`. -/
theorem lift_genUnitPresentedMonoid_eq_one {S : Set (FreeGroup α)}
    {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1) :
    ∀ s ∈ S, FreeGroup.lift (genUnitPresentedMonoid hinv) s = 1 := by
  intro s hs
  rcases hrel s hs with ⟨w, rfl, hw⟩
  apply Units.ext
  change ((Units.coeHom (PresentedMonoid R)).comp (FreeGroup.lift (genUnitPresentedMonoid hinv)))
    (toFreeGroup w) = 1
  rw [coe_lift_genUnitPresentedMonoid_toFreeGroup]
  exact presentedMonoid_mk_eq_iff_thueEquiv.mpr hw

/-- Canonical multiplicative isomorphism `PresentedMonoid R ≃* PresentedGroup S` for any string
rewriting system `R` on `FreeMonoid (α × Bool)` that is sound in `PresentedGroup S`, cancels
adjacent signed inverse pairs up to `ThueEquiv R`, and kills a signed representative of every
relator in `S`. -/
@[expose] def presentedMonoidEquivPresentedGroupOfRel {S : Set (FreeGroup α)}
    {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1) :
    PresentedMonoid R ≃* PresentedGroup S where
  toFun := PresentedMonoid.lift (rels := R) (fun a ↦ PresentedGroup.mk S (FreeGroup.mk [a]))
    (lift_presentedGroup_eq_of_sound hsound)
  invFun := (Units.coeHom (PresentedMonoid R)).comp
    (PresentedGroup.toGroup (lift_genUnitPresentedMonoid_eq_one hinv hrel))
  left_inv q := by
    let φ : PresentedMonoid R →* PresentedGroup S :=
      PresentedMonoid.lift (rels := R) (fun a ↦ PresentedGroup.mk S (FreeGroup.mk [a]))
        (lift_presentedGroup_eq_of_sound hsound)
    let ψ : PresentedGroup S →* PresentedMonoid R :=
      (Units.coeHom (PresentedMonoid R)).comp
        (PresentedGroup.toGroup (lift_genUnitPresentedMonoid_eq_one hinv hrel))
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      ext a
      change ((Units.coeHom (PresentedMonoid R)).comp
        (FreeGroup.lift (genUnitPresentedMonoid hinv))) (toFreeGroup (of a)) =
        PresentedMonoid.of R a
      exact coe_lift_genUnitPresentedMonoid_toFreeGroup hinv (of a)
    exact DFunLike.congr_fun hcomp q
  right_inv g := DFunLike.congr_fun (show
    (PresentedMonoid.lift (rels := R) (fun a ↦ PresentedGroup.mk S (FreeGroup.mk [a]))
      (lift_presentedGroup_eq_of_sound hsound)).comp
      ((Units.coeHom (PresentedMonoid R)).comp
        (PresentedGroup.toGroup (lift_genUnitPresentedMonoid_eq_one hinv hrel))) =
      MonoidHom.id _ by ext x; rfl) g
  map_mul' := map_mul _

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel` on
`PresentedMonoid.mk R w`. -/
@[simp, grind =] theorem presentedMonoidEquivPresentedGroupOfRel_mk {S : Set (FreeGroup α)}
    {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1)
    (w : FreeMonoid (α × Bool)) :
    presentedMonoidEquivPresentedGroupOfRel hsound hinv hrel (PresentedMonoid.mk R w) =
      PresentedGroup.mk S (toFreeGroup w) := by
  have hhom : (presentedMonoidEquivPresentedGroupOfRel hsound hinv hrel).toMonoidHom.comp
      (PresentedMonoid.mk R) = (PresentedGroup.mk S).comp toFreeGroup := by ext a; rfl
  exact DFunLike.congr_fun hhom w

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel` on
`PresentedGroup.mk S (FreeGroup.mk L)`. -/
@[simp, grind =] theorem presentedMonoidEquivPresentedGroupOfRel_symm_mk {S : Set (FreeGroup α)}
    {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1)
    (L : List (α × Bool)) :
    (presentedMonoidEquivPresentedGroupOfRel hsound hinv hrel).symm
        (PresentedGroup.mk S (FreeGroup.mk L)) =
      PresentedMonoid.mk R (ofList L) := by
  apply (presentedMonoidEquivPresentedGroupOfRel hsound hinv hrel).injective
  rw [MulEquiv.apply_symm_apply, presentedMonoidEquivPresentedGroupOfRel_mk, toFreeGroup_ofList]

/-- Normal-form solution of the group word problem for a convergent signed string rewriting system
`R` presenting `PresentedGroup S`. -/
theorem IsConvergentSystem.presentedGroup_mk_toFreeGroup_eq_iff_normalForm_eq
    {S : Set (FreeGroup α)} {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hconv : IsConvergentSystem R)
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1)
    {u v : FreeMonoid (α × Bool)} :
    PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) ↔
      hconv.normalForm u = hconv.normalForm v := by
  rw [← presentedMonoidEquivPresentedGroupOfRel_mk hsound hinv hrel u,
    ← presentedMonoidEquivPresentedGroupOfRel_mk hsound hinv hrel v,
    (presentedMonoidEquivPresentedGroupOfRel hsound hinv hrel).injective.eq_iff,
    hconv.presentedMonoid_mk_eq_iff_normalForm_eq]

/-- Normal-form transversal bijection `↥(rewriteIrreducibles R) ≃ PresentedGroup S` induced by
`w ↦ PresentedGroup.mk S (toFreeGroup w.1)` for a convergent signed rewriting system presenting
`PresentedGroup S`. -/
@[expose] noncomputable def IsConvergentSystem.irreducibleEquivPresentedGroup
    {S : Set (FreeGroup α)} {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hconv : IsConvergentSystem R)
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1) :
    ↥(rewriteIrreducibles R) ≃ PresentedGroup S :=
  hconv.irreducibleEquivPresentedMonoid.trans
    (presentedMonoidEquivPresentedGroupOfRel hsound hinv hrel).toEquiv

/-- Evaluating `PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedGroup` on an
irreducible word `w`. -/
@[simp, grind =] theorem IsConvergentSystem.irreducibleEquivPresentedGroup_apply
    {S : Set (FreeGroup α)} {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hconv : IsConvergentSystem R)
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1)
    (w : ↥(rewriteIrreducibles R)) :
    hconv.irreducibleEquivPresentedGroup hsound hinv hrel w =
      PresentedGroup.mk S (toFreeGroup w.val) := by
  simp [IsConvergentSystem.irreducibleEquivPresentedGroup]

/-- Evaluating the inverse of
`PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedGroup` on
`PresentedGroup.mk S (toFreeGroup u)` yields the normal form of `u`. -/
@[simp, grind =] theorem IsConvergentSystem.irreducibleEquivPresentedGroup_symm_apply_mk_toFreeGroup
    {S : Set (FreeGroup α)} {R : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    (hconv : IsConvergentSystem R)
    (hsound : ∀ ⦃l r : FreeMonoid (α × Bool)⦄, R l r →
      PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r))
    (hinv : ∀ a : α × Bool, ThueEquiv R (of a * of (signedInv a)) 1)
    (hrel : ∀ s ∈ S, ∃ w : FreeMonoid (α × Bool), toFreeGroup w = s ∧ ThueEquiv R w 1)
    (u : FreeMonoid (α × Bool)) :
    (hconv.irreducibleEquivPresentedGroup hsound hinv hrel).symm
        (PresentedGroup.mk S (toFreeGroup u)) =
      ⟨hconv.normalForm u, hconv.mem_rewriteIrreducibles_normalForm u⟩ := by
  apply (hconv.irreducibleEquivPresentedGroup hsound hinv hrel).injective
  rw [Equiv.apply_symm_apply, IsConvergentSystem.irreducibleEquivPresentedGroup_apply,
    ← presentedMonoidEquivPresentedGroupOfRel_mk hsound hinv hrel,
    ← presentedMonoidEquivPresentedGroupOfRel_mk hsound hinv hrel,
    presentedMonoid_mk_eq_of_rewritesTo (hconv.rewritesTo_normalForm u)]

end ConvergentGroupPresentation

section Witnesses
variable {α : Type*}

/-- Every single signed letter `of a` is irreducible under `freeGroupCancelRel α`. -/
theorem isRewriteIrreducible_freeGroupCancelRel_of (a : α × Bool) :
    IsRewriteIrreducible (freeGroupCancelRel α) (of a) := by
  rw [isRewriteIrreducible_freeGroupCancelRel_iff]
  exact FreeGroup.IsReduced.singleton

/-- Every adjacent inverse letter pair `of a * of (signedInv a)` is reducible under
`freeGroupCancelRel α`. -/
theorem not_isRewriteIrreducible_freeGroupCancelRel_mul_signedInv (a : α × Bool) :
    ¬ IsRewriteIrreducible (freeGroupCancelRel α) (of a * of (signedInv a)) :=
  fun h ↦ isRewriteIrreducible_iff.mp h 1 (.of_rule (freeGroupCancelRel_of a))

/-- `PresentedMonoid (freeGroupCancelRel α)` is nontrivial whenever `[Nonempty α]`. -/
instance instNontrivialPresentedMonoidFreeGroupCancelRel [Nonempty α] :
    Nontrivial (PresentedMonoid (freeGroupCancelRel α)) :=
  (presentedMonoidFreeGroupCancelEquiv α).toEquiv.nontrivial

/-- Concrete `[Nontrivial]` witness on `Bool`: `PresentedMonoid (freeGroupCancelRel Bool)` is
nontrivial. -/
theorem nontrivial_presentedMonoid_freeGroupCancelRel_bool :
    Nontrivial (PresentedMonoid (freeGroupCancelRel Bool)) :=
  inferInstance

/-- Concrete `[Nontrivial]` witness on `Unit`: `PresentedMonoid (freeGroupCancelRel Unit)` is
nontrivial. -/
theorem nontrivial_presentedMonoid_freeGroupCancelRel_unit :
    Nontrivial (PresentedMonoid (freeGroupCancelRel Unit)) :=
  inferInstance

/-- Concrete `[Nontrivial]` witness for `signedGroupRel ∅` on `Bool`. -/
theorem nontrivial_presentedMonoid_signedGroupRel_empty_bool :
    Nontrivial (PresentedMonoid (signedGroupRel (∅ : Set (FreeMonoid (Bool × Bool))))) := by
  have hnc : Subgroup.normalClosure
      (toFreeGroup '' (∅ : Set (FreeMonoid (Bool × Bool)))) =
      (⊥ : Subgroup (FreeGroup Bool)) := by
    simp
  refine ⟨PresentedMonoid.mk _ 1, PresentedMonoid.mk _ (of (true, true)), fun h ↦ ?_⟩
  have himg := congrArg (presentedMonoidSignedGroupRelEquiv _) h
  simp only [map_one, presentedMonoidSignedGroupRelEquiv_mk, toFreeGroup_of_true] at himg
  have hmem : FreeGroup.of true ∈ Subgroup.normalClosure
      (toFreeGroup '' (∅ : Set (FreeMonoid (Bool × Bool)))) :=
    PresentedGroup.mk_eq_one_iff.mp himg.symm
  rw [hnc, Subgroup.mem_bot] at hmem
  exact FreeGroup.of_ne_one true hmem

end Witnesses

end PaperLib.FreeMonoid
