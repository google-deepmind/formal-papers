module

public import PaperLib.GroupTheory.Monoid.Rewriting.SignedMonoid
public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sigma.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.List.ReduceOption

/-!
# Benois' Theorem for Free Groups and Decidability of Finitely Generated Submonoids

Closure of sets of signed words under free-group cancellation reductions, finite-state ε-automaton
saturation, regularity of the cancellation closure of any regular language (in particular of any
finitely generated submonoid of `FreeMonoid (α × Bool)`), and computable decidability of membership
in finitely generated submonoids of `FreeGroup α`.

## Main declarations

* `FreeMonoid.cancelClosure`, `FreeMonoid.cancelClosure_def`, `FreeMonoid.mem_cancelClosure_iff`,
  `FreeMonoid.subset_cancelClosure`, `FreeMonoid.cancelClosure_idem`,
  `FreeMonoid.mem_image_toFreeGroup_iff_mem_cancelClosure_of_isReduced`,
  `FreeMonoid.toFreeGroup_mem_submonoid_iff_mem_cancelClosure`: free-group cancellation closure
  of signed word sets and its characterization of membership in image submonoids of `FreeGroup α`.
* `FreeMonoid.epsClosureFinset`, `FreeMonoid.cancelSatStep`, `FreeMonoid.cancelSatEps`: computable
  finite ε-closure and fixed-point saturation loop adding shortcut ε-transitions across matching
  inverse letter transitions.
* `FreeMonoid.FlowerState`, `FreeMonoid.flowerEps`, `FreeMonoid.flowerTrans`,
  `FreeMonoid.flowerEpsilonNFA`, `FreeMonoid.benoisSatEps`, `FreeMonoid.benoisEpsilonNFA`,
  `FreeMonoid.benoisDFA`: explicit finite flower ε-automaton for a finite word set, its saturated
  Benois ε-automaton, and its computable subset-construction `DFA`.
* `FreeMonoid.isRegular_cancelClosure`, `FreeMonoid.isRegular_submonoid_closure`,
  `FreeMonoid.isRegular_cancelClosure_submonoid_closure`: Benois' regularity theorem for arbitrary
  regular languages and finitely generated submonoids over any alphabet `α`.
* `FreeMonoid.decideMemCancelClosure`, `FreeGroup.decideMemSubmonoidClosure`,
  `FreeGroup.decidablePredMemSubmonoidClosure`,
  `FreeGroup.decidableMemSubmonoidClosureFinset`: computable `Bool`-valued decision procedures
  and `DecidablePred` instances for finitely generated submonoids of `FreeGroup α`, together with
  nontrivial positive and negative witnesses on `FreeGroup (Fin 2)`.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FreeMonoid

open PaperLib.FreeMonoid

/-! ### 1. Free-Group Cancellation Closure on Signed Words -/

section CancelClosure
variable {α : Type*}

/-- Closure of a set of signed words `L ⊆ FreeMonoid (α × Bool)` under free-group cancellation
reductions `freeGroupCancelRel α`. -/
def cancelClosure (L : Set (FreeMonoid (α × Bool))) : Set (FreeMonoid (α × Bool)) :=
  {w | ∃ u ∈ L, RewritesTo (freeGroupCancelRel α) u w}

/-- Definitional unfolding of `FreeMonoid.cancelClosure`. -/
theorem cancelClosure_def (L : Set (FreeMonoid (α × Bool))) :
    cancelClosure L = {w | ∃ u ∈ L, RewritesTo (freeGroupCancelRel α) u w} := rfl

/-- Membership characterization for `FreeMonoid.cancelClosure`. -/
@[simp, grind =] theorem mem_cancelClosure_iff {L : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} :
    w ∈ cancelClosure L ↔ ∃ u ∈ L, RewritesTo (freeGroupCancelRel α) u w := Iff.rfl

/-- Every set of signed words is contained in its cancellation closure. -/
theorem subset_cancelClosure (L : Set (FreeMonoid (α × Bool))) : L ⊆ cancelClosure L :=
  fun w hw ↦ ⟨w, hw, .refl w⟩

/-- Monotonicity of `FreeMonoid.cancelClosure`. -/
theorem cancelClosure_mono {L₁ L₂ : Set (FreeMonoid (α × Bool))} (h : L₁ ⊆ L₂) :
    cancelClosure L₁ ⊆ cancelClosure L₂ :=
  fun _ ⟨u, hu, huw⟩ ↦ ⟨u, h hu, huw⟩

/-- `FreeMonoid.cancelClosure L` is closed under further free-group cancellation reductions. -/
theorem mem_cancelClosure_of_rewritesTo {L : Set (FreeMonoid (α × Bool))}
    {u w : FreeMonoid (α × Bool)} (hu : u ∈ cancelClosure L)
    (huw : RewritesTo (freeGroupCancelRel α) u w) : w ∈ cancelClosure L :=
  let ⟨u₀, hu₀, hu₀u⟩ := hu
  ⟨u₀, hu₀, hu₀u.trans huw⟩

/-- `FreeMonoid.cancelClosure` is idempotent. -/
@[simp, grind =] theorem cancelClosure_idem (L : Set (FreeMonoid (α × Bool))) :
    cancelClosure (cancelClosure L) = cancelClosure L :=
  Set.Subset.antisymm
    (fun _ ⟨_, hu, huw⟩ ↦ mem_cancelClosure_of_rewritesTo hu huw)
    (subset_cancelClosure (cancelClosure L))

/-- The cancellation closure of the empty set is empty. -/
@[simp] theorem cancelClosure_empty :
    cancelClosure (∅ : Set (FreeMonoid (α × Bool))) = ∅ := by
  ext w; simp

/-- The cancellation closure of the universal set is universal. -/
@[simp] theorem cancelClosure_univ :
    cancelClosure (Set.univ : Set (FreeMonoid (α × Bool))) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_cancelClosure Set.univ)

/-- A freely reduced signed word `w` lies in `cancelClosure L` if and only if its free-group image
`toFreeGroup w` lies in `toFreeGroup '' L`. -/
theorem mem_image_toFreeGroup_iff_mem_cancelClosure_of_isReduced
    {L : Set (FreeMonoid (α × Bool))} {w : FreeMonoid (α × Bool)}
    (hw : FreeGroup.IsReduced w.toList) :
    toFreeGroup w ∈ toFreeGroup '' L ↔ w ∈ cancelClosure L := by
  constructor
  · rintro ⟨u, hu, huw⟩
    have hthue : ThueEquiv (freeGroupCancelRel α) u w := thueEquiv_freeGroupCancelRel_iff.mpr huw
    have hjoin : RewriteJoinable (freeGroupCancelRel α) u w :=
      (isConvergentSystem_freeGroupCancelRel α).isChurchRosserSystem u w hthue
    rcases rewriteJoinable_iff.mp hjoin with ⟨z, huz, hwz⟩
    have hirr : IsRewriteIrreducible (freeGroupCancelRel α) w :=
      isRewriteIrreducible_freeGroupCancelRel_iff.mpr hw
    have heq : w = z := hirr.eq_of_rewritesTo hwz
    exact ⟨u, hu, heq ▸ huz⟩
  · rintro ⟨u, hu, huw⟩
    exact ⟨u, hu, toFreeGroup_eq_of_rewritesTo_freeGroupCancelRel huw⟩

/-- Every signed word `u` reduces under `freeGroupCancelRel α` to the canonical reduced word
`ofList (toFreeGroup u).toWord`. -/
theorem rewritesTo_freeGroupCancelRel_toWord [DecidableEq α] (u : FreeMonoid (α × Bool)) :
    RewritesTo (freeGroupCancelRel α) u (ofList (toFreeGroup u).toWord) := by
  rw [rewritesTo_freeGroupCancelRel_iff_red, toList_ofList]
  have hmk : toFreeGroup u = FreeGroup.mk u.toList := by
    rw [← ofList_toList u, toFreeGroup_ofList]
  rw [hmk, FreeGroup.toWord_mk]
  exact FreeGroup.reduce.red

/-- Membership of `g : FreeGroup α` in `toFreeGroup '' L` is equivalent to membership of its
canonical freely reduced word `ofList g.toWord` in `cancelClosure L`. -/
theorem mem_image_toFreeGroup_iff_mem_cancelClosure [DecidableEq α]
    {L : Set (FreeMonoid (α × Bool))} {g : FreeGroup α} :
    g ∈ toFreeGroup '' L ↔ ofList g.toWord ∈ cancelClosure L := by
  have hred : FreeGroup.IsReduced (ofList g.toWord).toList := by
    rw [toList_ofList]
    exact FreeGroup.isReduced_toWord
  have hfg : toFreeGroup (ofList g.toWord) = g := by
    rw [toFreeGroup_ofList, FreeGroup.mk_toWord]
  simpa only [hfg] using mem_image_toFreeGroup_iff_mem_cancelClosure_of_isReduced (L := L) hred

/-- Membership of `g : FreeGroup α` in the submonoid generated by `toFreeGroup '' S` is equivalent
to membership of `ofList g.toWord` in the cancellation closure of `Submonoid.closure S`. -/
theorem toFreeGroup_mem_submonoid_iff_mem_cancelClosure [DecidableEq α]
    {S : Set (FreeMonoid (α × Bool))} {g : FreeGroup α} :
    g ∈ Submonoid.closure (toFreeGroup '' S) ↔
      ofList g.toWord ∈ cancelClosure (Submonoid.closure S : Set (FreeMonoid (α × Bool))) := by
  rw [← MonoidHom.map_mclosure toFreeGroup S]
  exact mem_image_toFreeGroup_iff_mem_cancelClosure

end CancelClosure

/-! ### 2. Finite Inflationary Fixed Points and Computable ε-Closure -/

section FiniteSaturation

private lemma subset_iterate_of_inflationary {β : Type*} {f : Finset β → Finset β}
    (hf : ∀ s, s ⊆ f s) (s₀ : Finset β) : ∀ k, s₀ ⊆ f^[k] s₀
  | 0 => Finset.Subset.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (subset_iterate_of_inflationary hf s₀ k).trans (hf _)

private lemma iterate_fixed_or_card_ge {β : Type*} {f : Finset β → Finset β}
    (hf : ∀ s, s ⊆ f s) (s₀ : Finset β) :
    ∀ k, f (f^[k] s₀) = f^[k] s₀ ∨ k ≤ (f^[k] s₀).card
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iterate_fixed_or_card_ge hf s₀ k with hfix | hcard
    · exact Or.inl (by rw [hfix, hfix])
    · by_cases hEq : f (f^[k] s₀) = f^[k] s₀
      · exact Or.inl (by rw [hEq, hEq])
      · right
        have hss : f^[k] s₀ ⊂ f (f^[k] s₀) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hEq⟩
        have hlt : (f^[k] s₀).card < (f (f^[k] s₀)).card := Finset.card_lt_card hss
        omega

private lemma iterate_card_fixed_of_inflationary {β : Type*} [Fintype β]
    {f : Finset β → Finset β} (hf : ∀ s, s ⊆ f s) (s₀ : Finset β) :
    f (f^[Fintype.card β] s₀) = f^[Fintype.card β] s₀ := by
  rcases iterate_fixed_or_card_ge hf s₀ (Fintype.card β) with hfix | hcard
  · exact hfix
  · exact (Finset.eq_of_subset_of_card_le (hf _)
      ((Finset.card_le_univ _).trans hcard)).symm

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Computable finite ε-closure of a state set `S : Finset Q` along a finite ε-transition
relation `eps : Finset (Q × Q)`, obtained by iterating single ε-expansion `Fintype.card Q`
times. -/
def epsClosureFinset (eps : Finset (Q × Q)) (S : Finset Q) : Finset Q :=
  (fun T ↦ T ∪ T.biUnion fun q ↦ (eps.filter fun e ↦ e.1 = q).image Prod.snd)^[Fintype.card Q] S

/-- Definitional unfolding of `FreeMonoid.epsClosureFinset`. -/
theorem epsClosureFinset_def (eps : Finset (Q × Q)) (S : Finset Q) :
    epsClosureFinset eps S =
      (fun T ↦ T ∪ T.biUnion fun q ↦ (eps.filter fun e ↦ e.1 = q).image Prod.snd)^[Fintype.card Q]
        S := rfl

/-- The initial state set `S` is contained in `epsClosureFinset eps S`. -/
theorem subset_epsClosureFinset (eps : Finset (Q × Q)) (S : Finset Q) :
    S ⊆ epsClosureFinset eps S :=
  subset_iterate_of_inflationary (fun _ ↦ Finset.subset_union_left) S (Fintype.card Q)

/-- `epsClosureFinset eps S` is closed under single ε-transitions in `eps`. -/
theorem mem_epsClosureFinset_of_step {eps : Finset (Q × Q)} {S : Finset Q} {q q' : Q}
    (hq : q ∈ epsClosureFinset eps S) (hstep : (q, q') ∈ eps) :
    q' ∈ epsClosureFinset eps S := by
  let step : Finset Q → Finset Q :=
    fun T ↦ T ∪ T.biUnion fun r ↦ (eps.filter fun e ↦ e.1 = r).image Prod.snd
  have hfix : step (epsClosureFinset eps S) = epsClosureFinset eps S :=
    iterate_card_fixed_of_inflationary (fun _ ↦ Finset.subset_union_left) S
  rw [← hfix]
  refine Finset.mem_union_right _ ?_
  rw [Finset.mem_biUnion]
  refine ⟨q, hq, Finset.mem_image.mpr ⟨(q, q'), Finset.mem_filter.mpr ⟨hstep, rfl⟩, rfl⟩⟩

/-- One Benois saturation step on a finite ε-transition relation `eps : Finset (Q × Q)` given a
finite set `quads` of matching inverse-transition quadruples `(q₁, q₂, q₃, q₄)` representing
`q₁ --a--> q₂` and `q₃ --a⁻¹--> q₄`. -/
def cancelSatStep (quads : Finset (Q × Q × Q × Q)) (eps : Finset (Q × Q)) : Finset (Q × Q) :=
  eps ∪ (quads.filter fun t ↦ t.2.2.1 ∈ epsClosureFinset eps {t.2.1}).image fun t ↦ (t.1, t.2.2.2)

/-- Definitional unfolding of `FreeMonoid.cancelSatStep`. -/
theorem cancelSatStep_def (quads : Finset (Q × Q × Q × Q)) (eps : Finset (Q × Q)) :
    cancelSatStep quads eps =
      eps ∪ (quads.filter fun t ↦ t.2.2.1 ∈ epsClosureFinset eps {t.2.1}).image
        fun t ↦ (t.1, t.2.2.2) := rfl

/-- Membership characterization for `FreeMonoid.cancelSatStep`. -/
@[simp, grind =] theorem mem_cancelSatStep_iff {quads : Finset (Q × Q × Q × Q)}
    {eps : Finset (Q × Q)} {q₁ q₄ : Q} :
    (q₁, q₄) ∈ cancelSatStep quads eps ↔
      (q₁, q₄) ∈ eps ∨
        ∃ q₂ q₃ : Q, (q₁, q₂, q₃, q₄) ∈ quads ∧ q₃ ∈ epsClosureFinset eps {q₂} := by
  simp only [cancelSatStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨a, b, c, d, ⟨hq, hc⟩, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, c, hq, hc⟩
  · rintro (h | ⟨q₂, q₃, hq, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q₁, q₂, q₃, q₄, ⟨hq, hc⟩, rfl, rfl⟩

/-- `cancelSatStep quads` is inflationary on `Finset (Q × Q)`. -/
theorem subset_cancelSatStep (quads : Finset (Q × Q × Q × Q)) (eps : Finset (Q × Q)) :
    eps ⊆ cancelSatStep quads eps :=
  Finset.subset_union_left

/-- Computable Benois ε-saturation fixed point `cancelSatEps quads eps₀`, obtained by iterating
`cancelSatStep quads` `Fintype.card (Q × Q)` times starting from `eps₀`. -/
def cancelSatEps (quads : Finset (Q × Q × Q × Q)) (eps₀ : Finset (Q × Q)) : Finset (Q × Q) :=
  (cancelSatStep quads)^[Fintype.card (Q × Q)] eps₀

/-- Definitional unfolding of `FreeMonoid.cancelSatEps`. -/
theorem cancelSatEps_def (quads : Finset (Q × Q × Q × Q)) (eps₀ : Finset (Q × Q)) :
    cancelSatEps quads eps₀ = (cancelSatStep quads)^[Fintype.card (Q × Q)] eps₀ := rfl

/-- The initial ε-transitions `eps₀` are contained in `cancelSatEps quads eps₀`. -/
theorem subset_cancelSatEps (quads : Finset (Q × Q × Q × Q)) (eps₀ : Finset (Q × Q)) :
    eps₀ ⊆ cancelSatEps quads eps₀ :=
  subset_iterate_of_inflationary (subset_cancelSatStep quads) eps₀ (Fintype.card (Q × Q))

/-- `cancelSatEps quads eps₀` is a fixed point of `cancelSatStep quads`. -/
@[simp, grind =] theorem cancelSatStep_cancelSatEps (quads : Finset (Q × Q × Q × Q))
    (eps₀ : Finset (Q × Q)) :
    cancelSatStep quads (cancelSatEps quads eps₀) = cancelSatEps quads eps₀ :=
  iterate_card_fixed_of_inflationary (subset_cancelSatStep quads) eps₀

end FiniteSaturation

/-! ### 3. Soundness and Completeness of Automaton Saturation -/

section SaturationCorrectness

private def withEps {α Q : Type*} (M₀ : εNFA (α × Bool) Q) (eps : Finset (Q × Q)) :
    εNFA (α × Bool) Q where
  step q oa := match oa with
    | none => {q' | (q, q') ∈ eps}
    | some a => M₀.step q (some a)
  start := M₀.start
  accept := M₀.accept

private lemma mem_evalFrom_append {β Q : Type*} {M : εNFA β Q} {s t u : Q} {x y : List β}
    (hx : t ∈ M.evalFrom {s} x) (hy : u ∈ M.evalFrom {t} y) :
    u ∈ M.evalFrom {s} (x ++ y) := by
  rw [εNFA.mem_evalFrom_iff_exists_path] at hx hy ⊢
  rcases hx with ⟨x', rfl, hx'⟩
  rcases hy with ⟨y', rfl, hy'⟩
  exact ⟨x' ++ y', List.reduceOption_append x' y', M.isPath_append.mpr ⟨t, hx', hy'⟩⟩

private lemma mem_evalFrom_singleton_of_step {β Q : Type*} {M : εNFA β Q} {s t : Q} {a : β}
    (h : t ∈ M.step s (some a)) : t ∈ M.evalFrom {s} [a] := by
  rw [εNFA.mem_evalFrom_iff_exists_path]
  exact ⟨[some a], rfl, εNFA.IsPath.singleton M h⟩

private lemma mem_evalFrom_nil_of_step {β Q : Type*} {M : εNFA β Q} {s t : Q}
    (h : t ∈ M.step s none) : t ∈ M.evalFrom {s} [] :=
  M.mem_εClosure_of_mem_step h (M.subset_εClosure {s} rfl)

private lemma coe_epsClosureFinset {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M₀ : εNFA (α × Bool) Q) (eps : Finset (Q × Q)) (S : Finset Q) :
    ((epsClosureFinset eps S : Finset Q) : Set Q) = (withEps M₀ eps).εClosure (S : Set Q) := by
  let M := withEps M₀ eps
  let step : Finset Q → Finset Q :=
    fun T ↦ T ∪ T.biUnion fun q ↦ (eps.filter fun e ↦ e.1 = q).image Prod.snd
  apply Set.Subset.antisymm
  · suffices h : ∀ k, ((step^[k] S : Finset Q) : Set Q) ⊆ M.εClosure (S : Set Q) from
      h (Fintype.card Q)
    intro k
    induction k with
    | zero => exact M.subset_εClosure _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro q' hq'
      rw [Finset.mem_coe, Finset.mem_union] at hq'
      rcases hq' with hq' | hq'
      · exact ih hq'
      · rw [Finset.mem_biUnion] at hq'
        rcases hq' with ⟨q, hq, hq'⟩
        rw [Finset.mem_image] at hq'
        rcases hq' with ⟨⟨r, s⟩, hrs, rfl⟩
        rw [Finset.mem_filter] at hrs
        rcases hrs with ⟨hrs, rfl⟩
        exact M.mem_εClosure_of_mem_step hrs (ih hq)
  · refine M.εClosure_min (by exact_mod_cast subset_epsClosureFinset eps S) ?_
    intro q hq q' hqq'
    exact mem_epsClosureFinset_of_step hq hqq'

private lemma mem_epsClosureFinset_iff_mem_εClosure {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M₀ : εNFA (α × Bool) Q) (eps : Finset (Q × Q)) (S : Finset Q) (q : Q) :
    q ∈ epsClosureFinset eps S ↔ q ∈ (withEps M₀ eps).εClosure (S : Set Q) := by
  rw [← Finset.mem_coe, coe_epsClosureFinset M₀ eps S]

private def IsSatSound {α Q : Type*} (M₀ : εNFA (α × Bool) Q) (eps : Finset (Q × Q)) : Prop :=
  ∀ q₁ q₂ : Q, (q₁, q₂) ∈ eps →
    ∃ w : List (α × Bool), q₂ ∈ M₀.evalFrom {q₁} w ∧ RewritesTo (freeGroupCancelRel α) (ofList w) 1

private lemma isSatSound_epsClosure {α Q : Type*} [Fintype Q] [DecidableEq Q]
    {M₀ : εNFA (α × Bool) Q} {eps : Finset (Q × Q)} (hsound : IsSatSound M₀ eps)
    {q₁ q₂ : Q} (h : q₂ ∈ epsClosureFinset eps {q₁}) :
    ∃ w : List (α × Bool), q₂ ∈ M₀.evalFrom {q₁} w ∧
      RewritesTo (freeGroupCancelRel α) (ofList w) 1 := by
  have hcl : q₂ ∈ (withEps M₀ eps).εClosure {q₁} := by
    simpa [Finset.coe_singleton] using
      (mem_epsClosureFinset_iff_mem_εClosure M₀ eps {q₁} q₂).mp h
  clear h
  induction hcl using εNFA.εClosure_induction with
  | base x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨[], M₀.subset_εClosure {x} rfl, .refl 1⟩
  | step x y hyx _ ih =>
    rcases ih with ⟨w₁, hw₁, hred₁⟩
    rcases hsound x y hyx with ⟨w₂, hw₂, hred₂⟩
    refine ⟨w₁ ++ w₂, mem_evalFrom_append hw₁ hw₂, ?_⟩
    rw [ofList_append]
    simpa only [mul_one] using RewritesTo.mul hred₁ hred₂

private lemma isSatSound_cancelSatStep {α Q : Type*} [Fintype Q] [DecidableEq Q]
    {M₀ : εNFA (α × Bool) Q} {quads : Finset (Q × Q × Q × Q)}
    (hquads : ∀ q₁ q₂ q₃ q₄, (q₁, q₂, q₃, q₄) ∈ quads ↔
      ∃ a : α × Bool, q₂ ∈ M₀.step q₁ (some a) ∧ q₄ ∈ M₀.step q₃ (some (signedInv a)))
    {eps : Finset (Q × Q)} (hsound : IsSatSound M₀ eps) :
    IsSatSound M₀ (cancelSatStep quads eps) := by
  intro q₁ q₄ hmem
  rcases mem_cancelSatStep_iff.mp hmem with hmem | ⟨q₂, q₃, hq, hcl⟩
  · exact hsound q₁ q₄ hmem
  · rcases (hquads q₁ q₂ q₃ q₄).mp hq with ⟨a, ha₁, ha₂⟩
    rcases isSatSound_epsClosure hsound hcl with ⟨w, hw, hred⟩
    refine ⟨[a] ++ w ++ [signedInv a],
      mem_evalFrom_append
        (mem_evalFrom_append (mem_evalFrom_singleton_of_step ha₁) hw)
        (mem_evalFrom_singleton_of_step ha₂), ?_⟩
    have hmul : ofList ([a] ++ w ++ [signedInv a]) = of a * ofList w * of (signedInv a) := by
      simp [ofList_append, mul_assoc]
    rw [hmul]
    have h1 : RewritesTo (freeGroupCancelRel α) (of a * ofList w * of (signedInv a))
        (of a * 1 * of (signedInv a)) :=
      hred.mul_context (of a) (of (signedInv a))
    rw [mul_one] at h1
    exact h1.trans (.single (RewriteStep.of_rule (freeGroupCancelRel_of a)))

private lemma isSatSound_cancelSatEps {α Q : Type*} [Fintype Q] [DecidableEq Q]
    {M₀ : εNFA (α × Bool) Q} {eps₀ : Finset (Q × Q)} {quads : Finset (Q × Q × Q × Q)}
    (heps₀ : ∀ q₁ q₂, (q₁, q₂) ∈ eps₀ → q₂ ∈ M₀.step q₁ none)
    (hquads : ∀ q₁ q₂ q₃ q₄, (q₁, q₂, q₃, q₄) ∈ quads ↔
      ∃ a : α × Bool, q₂ ∈ M₀.step q₁ (some a) ∧ q₄ ∈ M₀.step q₃ (some (signedInv a))) :
    IsSatSound M₀ (cancelSatEps quads eps₀) := by
  suffices h : ∀ k, IsSatSound M₀ ((cancelSatStep quads)^[k] eps₀) from h (Fintype.card (Q × Q))
  intro k
  induction k with
  | zero =>
    intro q₁ q₂ hq
    exact ⟨[], mem_evalFrom_nil_of_step (heps₀ q₁ q₂ hq), .refl 1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isSatSound_cancelSatStep hquads ih

private lemma exists_evalFrom_rewritesTo_of_isPath_withEps {α Q : Type*}
    {M₀ : εNFA (α × Bool) Q} {eps : Finset (Q × Q)} (hsound : IsSatSound M₀ eps)
    {s₁ s₂ : Q} {x' : List (Option (α × Bool))} (hp : (withEps M₀ eps).IsPath s₁ s₂ x') :
    ∃ u : List (α × Bool),
      s₂ ∈ M₀.evalFrom {s₁} u ∧
        RewritesTo (freeGroupCancelRel α) (ofList u) (ofList x'.reduceOption) := by
  induction hp with
  | nil s =>
    exact ⟨[], M₀.subset_εClosure {s} rfl, .refl 1⟩
  | cons t s u oa xs hstep _ ih =>
    rcases ih with ⟨u₂, hu₂, hred₂⟩
    cases oa with
    | none =>
      rcases hsound s t hstep with ⟨u₁, hu₁, hred₁⟩
      refine ⟨u₁ ++ u₂, mem_evalFrom_append hu₁ hu₂, ?_⟩
      rw [List.reduceOption_cons_of_none, ofList_append]
      simpa only [one_mul] using RewritesTo.mul hred₁ hred₂
    | some a =>
      have hstep₀ : t ∈ M₀.step s (some a) := hstep
      refine ⟨a :: u₂, mem_evalFrom_append (mem_evalFrom_singleton_of_step hstep₀) hu₂, ?_⟩
      rw [List.reduceOption_cons_of_some]
      have h1 : ofList (a :: u₂) = of a * ofList u₂ := by
        rw [← List.singleton_append, ofList_append, ofList_singleton]
      have h2 : ofList (a :: xs.reduceOption) = of a * ofList xs.reduceOption := by
        rw [← List.singleton_append, ofList_append, ofList_singleton]
      rw [h1, h2]
      exact hred₂.mul_left (of a)

private lemma isPath_withEps_of_isPath {α Q : Type*} {M₀ : εNFA (α × Bool) Q}
    {eps : Finset (Q × Q)} (hsub : ∀ q₁ q₂, q₂ ∈ M₀.step q₁ none → (q₁, q₂) ∈ eps)
    {s₁ s₂ : Q} {x' : List (Option (α × Bool))} (hp : M₀.IsPath s₁ s₂ x') :
    (withEps M₀ eps).IsPath s₁ s₂ x' := by
  induction hp with
  | nil s => exact .nil s
  | cons t s u oa xs hstep _ ih =>
    refine .cons t s u oa xs ?_ ih
    cases oa with
    | none => exact hsub s t hstep
    | some a => exact hstep

private lemma reduceOption_eq_append_pair {β : Type*} {x' : List (Option β)}
    {p q : List β} {a b : β} (h : x'.reduceOption = p ++ [a, b] ++ q) :
    ∃ (x₁ x₃ : List (Option β)) (n : ℕ),
      x' = x₁ ++ [some a] ++ List.replicate n none ++ [some b] ++ x₃ ∧
      x₁.reduceOption = p ∧ x₃.reduceOption = q := by
  have h1 : x'.reduceOption = p ++ ([a] ++ ([b] ++ q)) := by
    simpa [List.append_assoc] using h
  rcases (List.reduceOption_eq_append_iff x' p ([a] ++ ([b] ++ q))).mp h1 with
    ⟨l₁, r₁, rfl, hl₁, hr₁⟩
  rcases (List.reduceOption_eq_append_iff r₁ [a] ([b] ++ q)).mp hr₁ with
    ⟨la, r₂, rfl, hla, hr₂⟩
  rcases (List.reduceOption_eq_append_iff r₂ [b] q).mp hr₂ with
    ⟨lb, l₃, rfl, hlb, hl₃⟩
  rcases (List.reduceOption_eq_singleton_iff la a).mp hla with ⟨m₁, n₁, rfl⟩
  rcases (List.reduceOption_eq_singleton_iff lb b).mp hlb with ⟨m₂, n₂, rfl⟩
  refine ⟨l₁ ++ List.replicate m₁ none, List.replicate n₂ none ++ l₃, n₁ + m₂, ?_, ?_, ?_⟩
  · rw [List.replicate_add]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · simp [List.reduceOption_append, List.reduceOption_replicate_none, hl₁]
  · simp [List.reduceOption_append, List.reduceOption_replicate_none, hl₃]

private lemma mem_accepts_withEps_of_rewriteStep {α Q : Type*} [Fintype Q] [DecidableEq Q]
    {M₀ : εNFA (α × Bool) Q} {quads : Finset (Q × Q × Q × Q)} {eps : Finset (Q × Q)}
    (hquads : ∀ q₁ q₂ q₃ q₄, (q₁, q₂, q₃, q₄) ∈ quads ↔
      ∃ a : α × Bool, q₂ ∈ M₀.step q₁ (some a) ∧ q₄ ∈ M₀.step q₃ (some (signedInv a)))
    (hfix : cancelSatStep quads eps = eps)
    {u v : List (α × Bool)} (hu : u ∈ (withEps M₀ eps).accepts)
    (hstep : RewriteStep (freeGroupCancelRel α) (ofList u) (ofList v)) :
    v ∈ (withEps M₀ eps).accepts := by
  rcases rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, hpu, hpv⟩
  rcases freeGroupCancelRel_iff.mp hlr with ⟨rfl, a, rfl⟩
  have hu_eq : u = p.toList ++ [a, signedInv a] ++ q.toList := by
    have := congr_arg toList hpu
    simpa [List.append_assoc] using this
  have hv_eq : v = p.toList ++ q.toList := by
    have := congr_arg toList hpv
    simpa [List.append_assoc] using this
  rw [εNFA.mem_accepts_iff_exists_path] at hu ⊢
  rcases hu with ⟨s₁, s₂, x', hs₁, hs₂, hx', hpath⟩
  rw [hu_eq] at hx'
  rcases reduceOption_eq_append_pair hx' with ⟨x₁, x₃, n, rfl, hx₁, hx₃⟩
  let M := withEps M₀ eps
  have hp1 : M.IsPath s₁ s₂
      (x₁ ++ ([some a] ++ (List.replicate n none ++ ([some (signedInv a)] ++ x₃)))) := by
    simpa only [List.append_assoc] using hpath
  rcases M.isPath_append.mp hp1 with ⟨q₁, hpx₁, hp2⟩
  rcases M.isPath_append.mp hp2 with ⟨q₂, hpa, hp3⟩
  rcases M.isPath_append.mp hp3 with ⟨q₃, hpn, hp4⟩
  rcases M.isPath_append.mp hp4 with ⟨q₄, hpb, hpx₃⟩
  have ha₁ : q₂ ∈ M₀.step q₁ (some a) := (εNFA.isPath_singleton M).mp hpa
  have ha₂ : q₄ ∈ M₀.step q₃ (some (signedInv a)) := (εNFA.isPath_singleton M).mp hpb
  have hq3_cl : q₃ ∈ epsClosureFinset eps {q₂} := by
    rw [mem_epsClosureFinset_iff_mem_εClosure M₀ eps {q₂} q₃, Finset.coe_singleton,
      M.mem_εClosure_iff_exists_path]
    exact ⟨n, hpn⟩
  have h14 : (q₁, q₄) ∈ eps := by
    rw [← hfix, mem_cancelSatStep_iff]
    exact Or.inr ⟨q₂, q₃, (hquads q₁ q₂ q₃ q₄).mpr ⟨a, ha₁, ha₂⟩, hq3_cl⟩
  have hp_short : M.IsPath s₁ s₂ (x₁ ++ [none] ++ x₃) := by
    rw [List.append_assoc]
    refine M.isPath_append.mpr ⟨q₁, hpx₁, M.isPath_append.mpr ⟨q₄, ?_, hpx₃⟩⟩
    exact (εNFA.isPath_singleton M).mpr h14
  refine ⟨s₁, s₂, x₁ ++ [none] ++ x₃, hs₁, hs₂, ?_, hp_short⟩
  simp [List.reduceOption_append, List.reduceOption_cons_of_none, hx₁, hx₃, hv_eq]

private lemma withEps_cancelSatEps_accepts {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M₀ : εNFA (α × Bool) Q) (eps₀ : Finset (Q × Q)) (quads : Finset (Q × Q × Q × Q))
    (heps₀ : ∀ q₁ q₂, q₂ ∈ M₀.step q₁ none ↔ (q₁, q₂) ∈ eps₀)
    (hquads : ∀ q₁ q₂ q₃ q₄, (q₁, q₂, q₃, q₄) ∈ quads ↔
      ∃ a : α × Bool, q₂ ∈ M₀.step q₁ (some a) ∧ q₄ ∈ M₀.step q₃ (some (signedInv a))) :
    (withEps M₀ (cancelSatEps quads eps₀)).accepts =
      {l : List (α × Bool) | ofList l ∈ cancelClosure {w | w.toList ∈ M₀.accepts}} := by
  ext l
  constructor
  · intro hl
    rw [εNFA.mem_accepts_iff_exists_path] at hl
    rcases hl with ⟨s₁, s₂, x', hs₁, hs₂, rfl, hpath⟩
    have hsound : IsSatSound M₀ (cancelSatEps quads eps₀) :=
      isSatSound_cancelSatEps (fun q₁ q₂ h ↦ (heps₀ q₁ q₂).mpr h) hquads
    rcases exists_evalFrom_rewritesTo_of_isPath_withEps hsound hpath with ⟨u, hu, hred⟩
    refine ⟨ofList u, ?_, hred⟩
    exact ⟨s₂, hs₂, M₀.mem_evalFrom_iff_exists.mpr ⟨s₁, hs₁, hu⟩⟩
  · rintro ⟨u, hu, hul⟩
    have hu' : u.toList ∈ M₀.accepts := hu
    have hsub : ∀ q₁ q₂, q₂ ∈ M₀.step q₁ none → (q₁, q₂) ∈ cancelSatEps quads eps₀ :=
      fun q₁ q₂ h ↦ subset_cancelSatEps quads eps₀ ((heps₀ q₁ q₂).mp h)
    have hu_sat : u.toList ∈ (withEps M₀ (cancelSatEps quads eps₀)).accepts := by
      rw [εNFA.mem_accepts_iff_exists_path] at hu' ⊢
      rcases hu' with ⟨s₁, s₂, x', hs₁, hs₂, hx', hpath⟩
      exact ⟨s₁, s₂, x', hs₁, hs₂, hx', isPath_withEps_of_isPath hsub hpath⟩
    suffices ∀ v : FreeMonoid (α × Bool), RewritesTo (freeGroupCancelRel α) u v →
        v.toList ∈ (withEps M₀ (cancelSatEps quads eps₀)).accepts by
      simpa only [toList_ofList] using this (ofList l) hul
    intro v huv
    rw [rewritesTo_iff_reflTransGen] at huv
    induction huv with
    | refl => exact hu_sat
    | tail _ hstep ih =>
      exact mem_accepts_withEps_of_rewriteStep hquads (cancelSatStep_cancelSatEps quads eps₀) ih
        (by simpa only [ofList_toList] using hstep)

/-- **Benois' Theorem (general regular language form)**: over an arbitrary alphabet `α`, the
free-group cancellation closure of any regular language `L : Language (α × Bool)` is regular. -/
theorem isRegular_cancelClosure {α : Type*} {L : Language (α × Bool)} (hL : L.IsRegular) :
    Language.IsRegular
      ({l : List (α × Bool) | ofList l ∈ cancelClosure {w | w.toList ∈ L}} :
        Language (α × Bool)) := by
  classical
  rcases hL with ⟨σ, _, D, hD⟩
  let M₀ : εNFA (α × Bool) σ := D.toNFA.toεNFA
  let quads : Finset (σ × σ × σ × σ) :=
    Finset.univ.filter fun t ↦
      ∃ a : α × Bool, t.2.1 ∈ M₀.step t.1 (some a) ∧ t.2.2.2 ∈ M₀.step t.2.2.1 (some (signedInv a))
  have heps₀ : ∀ q₁ q₂ : σ, q₂ ∈ M₀.step q₁ none ↔ (q₁, q₂) ∈ (∅ : Finset (σ × σ)) := by
    intro q₁ q₂; simp [M₀, NFA.toεNFA]
  have hquads : ∀ q₁ q₂ q₃ q₄ : σ, (q₁, q₂, q₃, q₄) ∈ quads ↔
      ∃ a : α × Bool, q₂ ∈ M₀.step q₁ (some a) ∧ q₄ ∈ M₀.step q₃ (some (signedInv a)) := by
    intro q₁ q₂ q₃ q₄; simp [quads]
  have hM₀ : M₀.accepts = L := by
    simp [M₀, hD]
  let M := withEps M₀ (cancelSatEps quads ∅)
  refine ⟨Set σ, inferInstance, M.toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, withEps_cancelSatEps_accepts M₀ ∅ quads heps₀ hquads,
    hM₀]

end SaturationCorrectness

/-! ### 4. Flower Automaton and Computable Benois Automaton for Finitely Generated Submonoids -/

section FlowerBenois

variable {α : Type*}

/-- State type of the computable flower ε-automaton for a list of signed words
`W : List (List (α × Bool))`: the hub `none` together with petal positions
`some ⟨i, j⟩` (`i : Fin W.length`, `j : Fin (W[i].length + 1)`). -/
abbrev FlowerState (W : List (List (α × Bool))) :=
  Option (Σ i : Fin W.length, Fin (W[i].length + 1))

/-- Decidable equality on `FlowerState W`. -/
instance instDecidableEqFlowerState (W : List (List (α × Bool))) :
    DecidableEq (FlowerState W) := by
  let _ : DecidableEq (Σ i : Fin W.length, Fin (W[i].length + 1)) := Sigma.instDecidableEqSigma
  exact inferInstance

/-- Finiteness of `FlowerState W`. -/
instance instFintypeFlowerState (W : List (List (α × Bool))) :
    Fintype (FlowerState W) := by
  let _ : Fintype (Σ i : Fin W.length, Fin (W[i].length + 1)) := Sigma.instFintype
  exact inferInstance

/-- Initial ε-transitions of the flower ε-automaton for `W`, entering each petal `i` at position
`0` from the hub `none` and returning from `Fin.last W[i].length` to `none`. -/
def flowerEps (W : List (List (α × Bool))) :
    Finset (FlowerState W × FlowerState W) :=
  Finset.univ.biUnion fun i : Fin W.length ↦
    {(none, some ⟨i, 0⟩), (some ⟨i, Fin.last W[i].length⟩, none)}

/-- Definitional unfolding of `FreeMonoid.flowerEps`. -/
theorem flowerEps_def (W : List (List (α × Bool))) :
    flowerEps W =
      Finset.univ.biUnion fun i : Fin W.length ↦
        {(none, some ⟨i, 0⟩), (some ⟨i, Fin.last W[i].length⟩, none)} := rfl

/-- Membership characterization for `FreeMonoid.flowerEps`. -/
@[simp, grind =] theorem mem_flowerEps_iff {W : List (List (α × Bool))}
    {s t : FlowerState W} :
    (s, t) ∈ flowerEps W ↔
      ∃ i : Fin W.length,
        (s = none ∧ t = some ⟨i, 0⟩) ∨ (s = some ⟨i, Fin.last W[i].length⟩ ∧ t = none) := by
  simp [flowerEps]

/-- Labeled letter transitions of the flower ε-automaton for `W`: along each petal `i`,
reading `W[i][j]` advances from `j.castSucc` to `j.succ`. -/
def flowerTrans [DecidableEq α] (W : List (List (α × Bool))) :
    Finset (FlowerState W × (α × Bool) × FlowerState W) :=
  Finset.univ.biUnion fun i : Fin W.length ↦
    Finset.univ.image fun j : Fin W[i].length ↦
      (some ⟨i, j.castSucc⟩, W[i][j], some ⟨i, j.succ⟩)

/-- Definitional unfolding of `FreeMonoid.flowerTrans`. -/
theorem flowerTrans_def [DecidableEq α] (W : List (List (α × Bool))) :
    flowerTrans W =
      Finset.univ.biUnion fun i : Fin W.length ↦
        Finset.univ.image fun j : Fin W[i].length ↦
          (some ⟨i, j.castSucc⟩, W[i][j], some ⟨i, j.succ⟩) := rfl

/-- Membership characterization for `FreeMonoid.flowerTrans`. -/
@[simp, grind =] theorem mem_flowerTrans_iff [DecidableEq α] {W : List (List (α × Bool))}
    {s : FlowerState W} {a : α × Bool} {t : FlowerState W} :
    (s, a, t) ∈ flowerTrans W ↔
      ∃ (i : Fin W.length) (j : Fin W[i].length),
        s = some ⟨i, j.castSucc⟩ ∧ a = W[i][j] ∧ t = some ⟨i, j.succ⟩ := by
  simp only [flowerTrans, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  exact ⟨fun ⟨i, j, h1, h2, h3⟩ ↦ ⟨i, j, h1.symm, h2.symm, h3.symm⟩,
    fun ⟨i, j, h1, h2, h3⟩ ↦ ⟨i, j, h1.symm, h2.symm, h3.symm⟩⟩

/-- The finite flower `εNFA` over `α × Bool` recognizing the submonoid generated by `ofList '' W`.
-/
def flowerEpsilonNFA [DecidableEq α] (W : List (List (α × Bool))) :
    εNFA (α × Bool) (FlowerState W) where
  step q oa := match oa with
    | none => {q' | (q, q') ∈ flowerEps W}
    | some a => {q' | (q, a, q') ∈ flowerTrans W}
  start := {none}
  accept := {none}

/-- Definitional unfolding of `FreeMonoid.flowerEpsilonNFA`. -/
theorem flowerEpsilonNFA_def [DecidableEq α] (W : List (List (α × Bool))) :
    flowerEpsilonNFA W =
      { step := fun q oa ↦ match oa with
          | none => {q' | (q, q') ∈ flowerEps W}
          | some a => {q' | (q, a, q') ∈ flowerTrans W}
        start := {none}
        accept := {none} } := rfl

private def flowerPrefix {W : List (List (α × Bool))} :
    FlowerState W → FreeMonoid (α × Bool)
  | none => 1
  | some ⟨i, j⟩ => ofList (W[i].take j.val)

private lemma flowerPrefix_mul_mem_of_isPath [DecidableEq α] {W : List (List (α × Bool))}
    {s : FlowerState W} {x' : List (Option (α × Bool))}
    (hp : (flowerEpsilonNFA W).IsPath s none x') :
    flowerPrefix s * ofList x'.reduceOption ∈
      Submonoid.closure (ofList '' {w | w ∈ W}) := by
  generalize ht : (none : FlowerState W) = t at hp
  induction hp with
  | nil u =>
    subst ht
    simp [flowerPrefix]
  | cons v u z oa xs hstep _ ih =>
    have ih' := ih ht
    cases oa with
    | none =>
      rw [List.reduceOption_cons_of_none]
      rcases mem_flowerEps_iff.mp hstep with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · simpa [flowerPrefix] using ih'
      · simp only [flowerPrefix, Fin.val_last, List.take_length, one_mul] at ih' ⊢
        exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨W[i], List.getElem_mem _, rfl⟩) ih'
    | some a =>
      rw [List.reduceOption_cons_of_some]
      rcases mem_flowerTrans_iff.mp hstep with ⟨i, j, rfl, rfl, rfl⟩
      simp only [flowerPrefix, Fin.val_castSucc, Fin.val_succ] at ih' ⊢
      have htake : W[i].take (j.val + 1) = W[i].take j.val ++ [W[i][j.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some]
      have hmul : ofList (W[i].take j.val) * ofList (W[i][j] :: xs.reduceOption) =
          ofList (W[i].take (j.val + 1)) * ofList xs.reduceOption := by
        apply FreeMonoid.ext
        simp only [toList_mul, htake, List.append_assoc, List.singleton_append]
        rfl
      rw [hmul]
      exact ih'

private lemma evalFrom_petal_take [DecidableEq α] (W : List (List (α × Bool))) (i : Fin W.length) :
    ∀ (k : ℕ) (hk : k ≤ W[i].length),
      (some ⟨i, ⟨k, Nat.lt_succ_of_le hk⟩⟩ : FlowerState W) ∈
        (flowerEpsilonNFA W).evalFrom {some ⟨i, 0⟩} (W[i].take k)
  | 0, _ => by
    simpa using (flowerEpsilonNFA W).subset_εClosure {some ⟨i, 0⟩} rfl
  | k + 1, hk => by
    have hk' : k < W[i].length := Nat.lt_of_succ_le hk
    have hprev := evalFrom_petal_take W i k (Nat.le_of_lt hk')
    have htake : W[i].take (k + 1) = W[i].take k ++ [W[i][k]'hk'] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    rw [htake]
    have hstep : (some ⟨i, ⟨k + 1, Nat.lt_succ_of_le hk⟩⟩ : FlowerState W) ∈
        (flowerEpsilonNFA W).step (some ⟨i, ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩⟩)
          (some (W[i][k]'hk')) := by
      change (_, _, _) ∈ flowerTrans W
      exact mem_flowerTrans_iff.mpr ⟨i, ⟨k, hk'⟩, rfl, rfl, rfl⟩
    exact mem_evalFrom_append hprev (mem_evalFrom_singleton_of_step hstep)

/-- The flower ε-automaton `flowerEpsilonNFA W` recognizes precisely the lists belonging to the
submonoid of `FreeMonoid (α × Bool)` generated by `ofList '' {w | w ∈ W}`. -/
@[simp] theorem flowerEpsilonNFA_accepts [DecidableEq α] (W : List (List (α × Bool))) :
    (flowerEpsilonNFA W).accepts =
      {l : List (α × Bool) | ofList l ∈ Submonoid.closure (ofList '' {w | w ∈ W})} := by
  ext l
  constructor
  · intro hl
    rw [εNFA.mem_accepts_iff_exists_path] at hl
    rcases hl with ⟨s₁, s₂, x', hs₁, hs₂, rfl, hp⟩
    rw [flowerEpsilonNFA, Set.mem_singleton_iff] at hs₁ hs₂
    subst hs₁ hs₂
    have h := flowerPrefix_mul_mem_of_isPath hp
    simp only [flowerPrefix, one_mul] at h
    exact h
  · intro hl
    suffices ∀ u : FreeMonoid (α × Bool),
        u ∈ Submonoid.closure (ofList '' {w | w ∈ W}) →
        (none : FlowerState W) ∈ (flowerEpsilonNFA W).evalFrom {none} u.toList by
      exact ⟨none, rfl, this (ofList l) hl⟩
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨v, hv, rfl⟩
      rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
      let i : Fin W.length := ⟨k, hk⟩
      have h0 : (some ⟨i, 0⟩ : FlowerState W) ∈ (flowerEpsilonNFA W).evalFrom {none} [] :=
        mem_evalFrom_nil_of_step (mem_flowerEps_iff.mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
      have hmid : (some ⟨i, Fin.last W[i].length⟩ : FlowerState W) ∈
          (flowerEpsilonNFA W).evalFrom {some ⟨i, 0⟩} W[i] := by
        simpa [Fin.last, List.take_length] using evalFrom_petal_take W i W[i].length le_rfl
      have hend : (none : FlowerState W) ∈
          (flowerEpsilonNFA W).evalFrom {some ⟨i, Fin.last W[i].length⟩} [] :=
        mem_evalFrom_nil_of_step (mem_flowerEps_iff.mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
      simpa using mem_evalFrom_append (mem_evalFrom_append h0 hmid) hend
    | one =>
      exact (flowerEpsilonNFA W).subset_εClosure {none} rfl
    | mul x y _ _ ihx ihy =>
      exact mem_evalFrom_append ihx ihy

/-- Finite set of matching inverse-transition quadruples `(q₁, q₂, q₃, q₄)` in the flower
automaton `flowerEpsilonNFA W`, encoding `q₁ --a--> q₂` and `q₃ --signedInv a--> q₄`. -/
def flowerCancelQuads [DecidableEq α] (W : List (List (α × Bool))) :
    Finset (FlowerState W × FlowerState W × FlowerState W × FlowerState W) :=
  (flowerTrans W).biUnion fun t₁ ↦
    ((flowerTrans W).filter fun t₂ ↦ t₂.2.1 = signedInv t₁.2.1).image fun t₂ ↦
      (t₁.1, t₁.2.2, t₂.1, t₂.2.2)

/-- Definitional unfolding of `FreeMonoid.flowerCancelQuads`. -/
theorem flowerCancelQuads_def [DecidableEq α] (W : List (List (α × Bool))) :
    flowerCancelQuads W =
      (flowerTrans W).biUnion fun t₁ ↦
        ((flowerTrans W).filter fun t₂ ↦ t₂.2.1 = signedInv t₁.2.1).image fun t₂ ↦
          (t₁.1, t₁.2.2, t₂.1, t₂.2.2) := rfl

/-- Saturated ε-transition relation on `FlowerState W` computed by iterating Benois' cancellation
saturation loop to its fixed point. -/
def benoisSatEps [DecidableEq α] (W : List (List (α × Bool))) :
    Finset (FlowerState W × FlowerState W) :=
  cancelSatEps (flowerCancelQuads W) (flowerEps W)

/-- Definitional unfolding of `FreeMonoid.benoisSatEps`. -/
theorem benoisSatEps_def [DecidableEq α] (W : List (List (α × Bool))) :
    benoisSatEps W = cancelSatEps (flowerCancelQuads W) (flowerEps W) := rfl

/-- The Benois saturated finite `εNFA` on `FlowerState W`, obtained from `flowerEpsilonNFA W` by
replacing its ε-transitions with `benoisSatEps W`. -/
def benoisEpsilonNFA [DecidableEq α] (W : List (List (α × Bool))) :
    εNFA (α × Bool) (FlowerState W) where
  step q oa := match oa with
    | none => {q' | (q, q') ∈ benoisSatEps W}
    | some a => {q' | (q, a, q') ∈ flowerTrans W}
  start := {none}
  accept := {none}

/-- Definitional unfolding of `FreeMonoid.benoisEpsilonNFA`. -/
theorem benoisEpsilonNFA_def [DecidableEq α] (W : List (List (α × Bool))) :
    benoisEpsilonNFA W =
      { step := fun q oa ↦ match oa with
          | none => {q' | (q, q') ∈ benoisSatEps W}
          | some a => {q' | (q, a, q') ∈ flowerTrans W}
        start := {none}
        accept := {none} } := rfl

/-- The saturated Benois ε-automaton `benoisEpsilonNFA W` recognizes precisely the free-group
cancellation closure of the submonoid generated by `ofList '' {w | w ∈ W}`. -/
@[simp] theorem benoisEpsilonNFA_accepts [DecidableEq α] (W : List (List (α × Bool))) :
    (benoisEpsilonNFA W).accepts =
      {l : List (α × Bool) |
        ofList l ∈ cancelClosure (Submonoid.closure (ofList '' {w | w ∈ W}))} := by
  have hM : benoisEpsilonNFA W =
      withEps (flowerEpsilonNFA W) (cancelSatEps (flowerCancelQuads W) (flowerEps W)) := by
    have hstep : (fun q oa ↦ match oa with
          | none => {q' | (q, q') ∈ benoisSatEps W}
          | some a => {q' | (q, a, q') ∈ flowerTrans W}) =
        (withEps (flowerEpsilonNFA W) (cancelSatEps (flowerCancelQuads W) (flowerEps W))).step := by
      funext q oa
      cases oa <;> rfl
    change ({ step := _, start := {none}, accept := {none} } : εNFA _ _) =
      { step := _, start := {none}, accept := {none} }
    congr 1
  have heps₀ : ∀ q₁ q₂ : FlowerState W,
      q₂ ∈ (flowerEpsilonNFA W).step q₁ none ↔ (q₁, q₂) ∈ flowerEps W :=
    fun _ _ ↦ Iff.rfl
  have hquads : ∀ q₁ q₂ q₃ q₄ : FlowerState W,
      (q₁, q₂, q₃, q₄) ∈ flowerCancelQuads W ↔
        ∃ a : α × Bool, q₂ ∈ (flowerEpsilonNFA W).step q₁ (some a) ∧
          q₄ ∈ (flowerEpsilonNFA W).step q₃ (some (signedInv a)) := by
    intro q₁ q₂ q₃ q₄
    simp only [flowerCancelQuads, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨r₁, a₁, b₁, r₂, h1, r₃, a₂, b₂, r₄, ⟨h2, heq⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨a₁, b₁, h1, heq ▸ h2⟩
    · rintro ⟨a₁, b₁, h1, h2⟩
      exact ⟨q₁, a₁, b₁, q₂, h1, q₃, (signedInv (a₁, b₁)).1, (signedInv (a₁, b₁)).2, q₄,
        ⟨h2, rfl⟩, rfl, rfl, rfl, rfl⟩
  rw [hM, withEps_cancelSatEps_accepts (flowerEpsilonNFA W) (flowerEps W)
      (flowerCancelQuads W) heps₀ hquads,
    flowerEpsilonNFA_accepts]
  rfl

/-- Computable subset-construction `DFA` equivalent to `benoisEpsilonNFA W`, with finite state
type `Finset (FlowerState W)`. -/
def benoisDFA [DecidableEq α] (W : List (List (α × Bool))) :
    DFA (α × Bool) (Finset (FlowerState W)) where
  step S a :=
    epsClosureFinset (benoisSatEps W)
      (S.biUnion fun q ↦
        ((flowerTrans W).filter fun t ↦ t.1 = q ∧ t.2.1 = a).image fun t ↦ t.2.2)
  start := epsClosureFinset (benoisSatEps W) {none}
  accept := {S : Finset (FlowerState W) | none ∈ S}

/-- Definitional unfolding of `FreeMonoid.benoisDFA`. -/
theorem benoisDFA_def [DecidableEq α] (W : List (List (α × Bool))) :
    benoisDFA W =
      { step := fun S a ↦
          epsClosureFinset (benoisSatEps W)
            (S.biUnion fun q ↦
              ((flowerTrans W).filter fun t ↦ t.1 = q ∧ t.2.1 = a).image fun t ↦ t.2.2)
        start := epsClosureFinset (benoisSatEps W) {none}
        accept := {S : Finset (FlowerState W) | none ∈ S} } := rfl

private lemma coe_benoisDFA_step [DecidableEq α] (W : List (List (α × Bool)))
    (S : Finset (FlowerState W)) (a : α × Bool) :
    (((benoisDFA W).step S a : Finset (FlowerState W)) : Set (FlowerState W)) =
      (benoisEpsilonNFA W).stepSet (S : Set (FlowerState W)) a := by
  have hM : benoisEpsilonNFA W = withEps (flowerEpsilonNFA W) (benoisSatEps W) := rfl
  rw [hM]
  have hcoe : (((benoisDFA W).step S a : Finset (FlowerState W)) : Set (FlowerState W)) =
      ((epsClosureFinset (benoisSatEps W)
        (S.biUnion fun q ↦
          ((flowerTrans W).filter fun t ↦ t.1 = q ∧ t.2.1 = a).image fun t ↦ t.2.2) :
          Finset (FlowerState W)) : Set (FlowerState W)) := rfl
  rw [hcoe, coe_epsClosureFinset (flowerEpsilonNFA W) (benoisSatEps W)]
  ext q'
  rw [εNFA.mem_εClosure_iff_exists, εNFA.mem_stepSet_iff]
  constructor
  · rintro ⟨t, ht, hq'⟩
    rw [Finset.mem_coe, Finset.mem_biUnion] at ht
    rcases ht with ⟨q, hq, ht⟩
    rw [Finset.mem_image] at ht
    rcases ht with ⟨⟨r₁, b, r₂⟩, hr, rfl⟩
    rw [Finset.mem_filter] at hr
    rcases hr with ⟨hr, rfl, rfl⟩
    exact ⟨r₁, hq, (withEps (flowerEpsilonNFA W) (benoisSatEps W)).mem_εClosure_iff_exists.mpr
      ⟨r₂, hr, hq'⟩⟩
  · rintro ⟨q, hq, hq'⟩
    rw [εNFA.mem_εClosure_iff_exists] at hq'
    rcases hq' with ⟨t, ht, hq'⟩
    refine ⟨t, ?_, hq'⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨q, hq, Finset.mem_image.mpr ?_⟩
    exact ⟨(q, a, t), Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩, rfl⟩

private lemma coe_benoisDFA_eval [DecidableEq α] (W : List (List (α × Bool)))
    (l : List (α × Bool)) :
    (((benoisDFA W).eval l : Finset (FlowerState W)) : Set (FlowerState W)) =
      (benoisEpsilonNFA W).eval l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hM : benoisEpsilonNFA W = withEps (flowerEpsilonNFA W) (benoisSatEps W) := rfl
    rw [DFA.eval_nil, εNFA.eval_nil, hM]
    have hcoe : (((benoisDFA W).start : Finset (FlowerState W)) : Set (FlowerState W)) =
        ((epsClosureFinset (benoisSatEps W) ({none} : Finset (FlowerState W)) :
          Finset (FlowerState W)) : Set (FlowerState W)) := rfl
    rw [hcoe, coe_epsClosureFinset (flowerEpsilonNFA W) (benoisSatEps W)]
    simp [withEps, flowerEpsilonNFA]
  | append_singleton l a ih =>
    rw [DFA.eval_append_singleton, εNFA.eval_append_singleton, coe_benoisDFA_step, ih]

/-- The computable deterministic automaton `benoisDFA W` recognizes the same language as
`benoisEpsilonNFA W`, namely the cancellation closure of the submonoid generated by
`ofList '' {w | w ∈ W}`. -/
@[simp] theorem benoisDFA_accepts [DecidableEq α] (W : List (List (α × Bool))) :
    (benoisDFA W).accepts =
      {l : List (α × Bool) |
        ofList l ∈ cancelClosure (Submonoid.closure (ofList '' {w | w ∈ W}))} := by
  rw [← benoisEpsilonNFA_accepts W]
  ext l
  rw [DFA.mem_accepts]
  change none ∈ (benoisDFA W).eval l ↔ ∃ s ∈ ({none} : Set (FlowerState W)),
    s ∈ (benoisEpsilonNFA W).eval l
  rw [← Finset.mem_coe, coe_benoisDFA_eval W l]
  simp

private lemma image_ofList_setOf_mem (W : List (List (α × Bool)))
    (S : Set (FreeMonoid (α × Bool))) (hW : ∀ w, w ∈ W ↔ ofList w ∈ S) :
    ofList '' {w | w ∈ W} = S := by
  ext u
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hW w).mp hw
  · intro hu
    exact ⟨u.toList, (hW u.toList).mpr (by simpa only [ofList_toList] using hu), ofList_toList u⟩

/-- For any finite set `S : Finset (FreeMonoid (α × Bool))`, the language of signed words in the
submonoid `Submonoid.closure S` is regular. -/
theorem isRegular_submonoid_closure (S : Finset (FreeMonoid (α × Bool))) :
    Language.IsRegular
      ({l : List (α × Bool) | ofList l ∈ Submonoid.closure (S : Set (FreeMonoid (α × Bool)))} :
        Language (α × Bool)) := by
  classical
  let W : List (List (α × Bool)) := (S.image toList).toList
  have hW : ofList '' {w | w ∈ W} = (S : Set (FreeMonoid (α × Bool))) :=
    image_ofList_setOf_mem W (S : Set (FreeMonoid (α × Bool))) fun w ↦ by
      simp only [W, Finset.mem_toList, Finset.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ (ofList_toList u).symm ▸ hu,
        fun hw ↦ ⟨ofList w, hw, toList_ofList w⟩⟩
  refine Language.isRegular_iff.mpr
    ⟨Set (FlowerState W), inferInstance, (flowerEpsilonNFA W).toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, flowerEpsilonNFA_accepts, hW]

/-- **Benois' Theorem for finitely generated submonoids**: for any finite set
`S : Finset (FreeMonoid (α × Bool))` over an arbitrary alphabet `α`, the free-group cancellation
closure of `Submonoid.closure S` is a regular language. -/
theorem isRegular_cancelClosure_submonoid_closure (S : Finset (FreeMonoid (α × Bool))) :
    Language.IsRegular
      ({l : List (α × Bool) |
        ofList l ∈ cancelClosure (Submonoid.closure (S : Set (FreeMonoid (α × Bool))))} :
        Language (α × Bool)) := by
  classical
  let W : List (List (α × Bool)) := (S.image toList).toList
  have hW : ofList '' {w | w ∈ W} = (S : Set (FreeMonoid (α × Bool))) :=
    image_ofList_setOf_mem W (S : Set (FreeMonoid (α × Bool))) fun w ↦ by
      simp only [W, Finset.mem_toList, Finset.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ (ofList_toList u).symm ▸ hu,
        fun hw ↦ ⟨ofList w, hw, toList_ofList w⟩⟩
  refine Language.isRegular_iff.mpr ⟨Finset (FlowerState W), inferInstance, benoisDFA W, ?_⟩
  rw [benoisDFA_accepts W, hW]

/-- Computable `Bool`-valued decision procedure testing membership of a signed word `w` in
`cancelClosure (Submonoid.closure (ofList '' {u | u ∈ W}))` for a list of generators `W`. -/
def decideMemCancelClosureList [DecidableEq α] (W : List (List (α × Bool)))
    (w : FreeMonoid (α × Bool)) : Bool :=
  decide (none ∈ (benoisDFA W).eval w.toList)

/-- Definitional unfolding of `FreeMonoid.decideMemCancelClosureList`. -/
theorem decideMemCancelClosureList_def [DecidableEq α] (W : List (List (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosureList W w = decide (none ∈ (benoisDFA W).eval w.toList) := rfl

/-- Correctness of `FreeMonoid.decideMemCancelClosureList`. -/
@[simp] theorem decideMemCancelClosureList_eq_true_iff [DecidableEq α]
    (W : List (List (α × Bool))) (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosureList W w = true ↔
      w ∈ cancelClosure (Submonoid.closure (ofList '' {u | u ∈ W})) := by
  rw [decideMemCancelClosureList_def, decide_eq_true_eq]
  have hmem : w.toList ∈ (benoisDFA W).accepts ↔ none ∈ (benoisDFA W).eval w.toList := Iff.rfl
  rw [← hmem, benoisDFA_accepts]
  change w.toList ∈ {l : List (α × Bool) |
    ofList l ∈ cancelClosure (Submonoid.closure (ofList '' {u | u ∈ W}))} ↔ _
  simp only [Set.mem_ofPred_eq, ofList_toList]

/-- Negative characterization of `FreeMonoid.decideMemCancelClosureList`. -/
@[simp] theorem decideMemCancelClosureList_eq_false_iff [DecidableEq α]
    (W : List (List (α × Bool))) (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosureList W w = false ↔
      w ∉ cancelClosure (Submonoid.closure (ofList '' {u | u ∈ W})) := by
  rw [Bool.eq_false_iff, ne_eq, decideMemCancelClosureList_eq_true_iff]

/-- Permutation invariance of `FreeMonoid.decideMemCancelClosureList`. -/
theorem decideMemCancelClosureList_perm [DecidableEq α] {W₁ W₂ : List (List (α × Bool))}
    (hperm : W₁.Perm W₂) (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosureList W₁ w = decideMemCancelClosureList W₂ w := by
  apply Bool.eq_iff_iff.mpr
  rw [decideMemCancelClosureList_eq_true_iff, decideMemCancelClosureList_eq_true_iff]
  have hset : ({u | u ∈ W₁} : Set (List (α × Bool))) = {u | u ∈ W₂} := by
    ext u
    exact hperm.mem_iff
  rw [hset]

/-- Computable `Bool`-valued decision procedure testing membership of a signed word `w` in
`cancelClosure (Submonoid.closure S)` for `S : Finset (FreeMonoid (α × Bool))`. -/
def decideMemCancelClosure [DecidableEq α] (S : Finset (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) : Bool :=
  Quot.liftOn (S.image toList).val
    (fun W ↦ decideMemCancelClosureList W w)
    (fun _ _ hperm ↦ decideMemCancelClosureList_perm hperm w)

/-- Definitional unfolding of `FreeMonoid.decideMemCancelClosure`. -/
theorem decideMemCancelClosure_def [DecidableEq α] (S : Finset (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosure S w =
      Quot.liftOn (S.image toList).val
        (fun W ↦ decideMemCancelClosureList W w)
        (fun _ _ hperm ↦ decideMemCancelClosureList_perm hperm w) := rfl

/-- Correctness of `FreeMonoid.decideMemCancelClosure`. -/
@[simp] theorem decideMemCancelClosure_eq_true_iff [DecidableEq α]
    (S : Finset (FreeMonoid (α × Bool))) (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosure S w = true ↔
      w ∈ cancelClosure (Submonoid.closure (S : Set (FreeMonoid (α × Bool)))) := by
  rw [decideMemCancelClosure_def]
  rcases Quot.exists_rep (S.image toList).val with ⟨W, hW⟩
  rw [← hW]
  change decideMemCancelClosureList W w = true ↔ _
  rw [decideMemCancelClosureList_eq_true_iff]
  have hset : ofList '' {u | u ∈ W} = (S : Set (FreeMonoid (α × Bool))) :=
    image_ofList_setOf_mem W (S : Set (FreeMonoid (α × Bool))) fun u ↦ by
      have h1 : u ∈ W ↔ u ∈ (W : Multiset (List (α × Bool))) := Multiset.mem_coe.symm
      have h2 : u ∈ (S.image toList).val ↔ u ∈ S.image toList := Iff.rfl
      have hW' : (W : Multiset (List (α × Bool))) = (S.image toList).val :=
        (Multiset.quot_mk_to_coe' W).symm.trans hW
      rw [h1, hW', h2]
      simp only [Finset.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ (ofList_toList v).symm ▸ hv,
        fun hu ↦ ⟨ofList u, hu, toList_ofList u⟩⟩
  rw [hset]

/-- Negative characterization of `FreeMonoid.decideMemCancelClosure`. -/
@[simp] theorem decideMemCancelClosure_eq_false_iff [DecidableEq α]
    (S : Finset (FreeMonoid (α × Bool))) (w : FreeMonoid (α × Bool)) :
    decideMemCancelClosure S w = false ↔
      w ∉ cancelClosure (Submonoid.closure (S : Set (FreeMonoid (α × Bool)))) := by
  rw [Bool.eq_false_iff, ne_eq, decideMemCancelClosure_eq_true_iff]

/-- Computable `DecidablePred` for membership in `cancelClosure (Submonoid.closure S)`. -/
@[instance_reducible]
def decidablePredMemCancelClosure [DecidableEq α] (S : Finset (FreeMonoid (α × Bool))) :
    DecidablePred
      (· ∈ cancelClosure (Submonoid.closure (S : Set (FreeMonoid (α × Bool))) :
        Set (FreeMonoid (α × Bool)))) :=
  fun w ↦ decidable_of_iff (decideMemCancelClosure S w = true)
    (decideMemCancelClosure_eq_true_iff S w)

end FlowerBenois

end FreeMonoid

/-! ### 5. Decidability of Finitely Generated Submonoids of `FreeGroup α` and Witnesses -/

namespace FreeGroup

section DecidableSubmonoid
variable {α : Type*} [DecidableEq α]

/-- Computable `Bool`-valued decision procedure testing whether `g : FreeGroup α` belongs to the
submonoid `Submonoid.closure {x | x ∈ W}` generated by a finite list `W : List (FreeGroup α)`. -/
def decideMemSubmonoidClosureList (W : List (FreeGroup α)) (g : FreeGroup α) : Bool :=
  FreeMonoid.decideMemCancelClosureList (W.map FreeGroup.toWord) (FreeMonoid.ofList g.toWord)

/-- Definitional unfolding of `FreeGroup.decideMemSubmonoidClosureList`. -/
theorem decideMemSubmonoidClosureList_def (W : List (FreeGroup α)) (g : FreeGroup α) :
    decideMemSubmonoidClosureList W g =
      FreeMonoid.decideMemCancelClosureList (W.map FreeGroup.toWord)
        (FreeMonoid.ofList g.toWord) := rfl

private lemma image_toFreeGroup_ofList_map_toWord (W : List (FreeGroup α)) :
    PaperLib.FreeMonoid.toFreeGroup '' (FreeMonoid.ofList '' {u | u ∈ W.map FreeGroup.toWord}) =
      {x | x ∈ W} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    simpa [PaperLib.FreeMonoid.toFreeGroup_ofList, FreeGroup.mk_toWord] using hy
  · intro hx
    exact ⟨FreeMonoid.ofList x.toWord, ⟨x.toWord, ⟨x, hx, rfl⟩, rfl⟩, by
      rw [PaperLib.FreeMonoid.toFreeGroup_ofList, FreeGroup.mk_toWord]⟩

/-- Correctness of `FreeGroup.decideMemSubmonoidClosureList`. -/
@[simp] theorem decideMemSubmonoidClosureList_eq_true_iff (W : List (FreeGroup α))
    (g : FreeGroup α) :
    decideMemSubmonoidClosureList W g = true ↔ g ∈ Submonoid.closure {x | x ∈ W} := by
  rw [decideMemSubmonoidClosureList_def, FreeMonoid.decideMemCancelClosureList_eq_true_iff]
  have hsub := FreeMonoid.toFreeGroup_mem_submonoid_iff_mem_cancelClosure
    (S := FreeMonoid.ofList '' {u | u ∈ W.map FreeGroup.toWord}) (g := g)
  rw [image_toFreeGroup_ofList_map_toWord W] at hsub
  exact hsub.symm

/-- Negative characterization of `FreeGroup.decideMemSubmonoidClosureList`. -/
@[simp] theorem decideMemSubmonoidClosureList_eq_false_iff (W : List (FreeGroup α))
    (g : FreeGroup α) :
    decideMemSubmonoidClosureList W g = false ↔ g ∉ Submonoid.closure {x | x ∈ W} := by
  rw [Bool.eq_false_iff, ne_eq, decideMemSubmonoidClosureList_eq_true_iff]

/-- Permutation invariance of `FreeGroup.decideMemSubmonoidClosureList`. -/
theorem decideMemSubmonoidClosureList_perm {W₁ W₂ : List (FreeGroup α)}
    (hperm : W₁.Perm W₂) (g : FreeGroup α) :
    decideMemSubmonoidClosureList W₁ g = decideMemSubmonoidClosureList W₂ g := by
  apply Bool.eq_iff_iff.mpr
  rw [decideMemSubmonoidClosureList_eq_true_iff, decideMemSubmonoidClosureList_eq_true_iff]
  have hset : ({x | x ∈ W₁} : Set (FreeGroup α)) = {x | x ∈ W₂} := by
    ext x
    exact hperm.mem_iff
  rw [hset]

/-- Computable `Bool`-valued decision procedure testing whether `g : FreeGroup α` belongs to
`Submonoid.closure (S : Set (FreeGroup α))` for a finite subset `S : Finset (FreeGroup α)`. -/
def decideMemSubmonoidClosure (S : Finset (FreeGroup α)) (g : FreeGroup α) : Bool :=
  Quot.liftOn S.val
    (fun W ↦ decideMemSubmonoidClosureList W g)
    (fun _ _ hperm ↦ decideMemSubmonoidClosureList_perm hperm g)

/-- Definitional unfolding of `FreeGroup.decideMemSubmonoidClosure`. -/
theorem decideMemSubmonoidClosure_def (S : Finset (FreeGroup α)) (g : FreeGroup α) :
    decideMemSubmonoidClosure S g =
      Quot.liftOn S.val
        (fun W ↦ decideMemSubmonoidClosureList W g)
        (fun _ _ hperm ↦ decideMemSubmonoidClosureList_perm hperm g) := rfl

/-- Correctness of `FreeGroup.decideMemSubmonoidClosure`: it returns `true` if and only if
`g ∈ Submonoid.closure (S : Set (FreeGroup α))`. -/
@[simp] theorem decideMemSubmonoidClosure_eq_true_iff (S : Finset (FreeGroup α))
    (g : FreeGroup α) :
    decideMemSubmonoidClosure S g = true ↔ g ∈ Submonoid.closure (S : Set (FreeGroup α)) := by
  rw [decideMemSubmonoidClosure_def]
  rcases Quot.exists_rep S.val with ⟨W, hW⟩
  rw [← hW]
  change decideMemSubmonoidClosureList W g = true ↔ _
  rw [decideMemSubmonoidClosureList_eq_true_iff]
  have hset : ({x | x ∈ W} : Set (FreeGroup α)) = (S : Set (FreeGroup α)) := by
    ext x
    have h1 : x ∈ W ↔ x ∈ (W : Multiset (FreeGroup α)) := Multiset.mem_coe.symm
    have h2 : x ∈ S.val ↔ x ∈ S := Iff.rfl
    have hW' : (W : Multiset (FreeGroup α)) = S.val :=
      (Multiset.quot_mk_to_coe' W).symm.trans hW
    change x ∈ W ↔ x ∈ S
    rw [h1, hW', h2]
  rw [hset]

/-- Negative characterization of `FreeGroup.decideMemSubmonoidClosure`. -/
@[simp] theorem decideMemSubmonoidClosure_eq_false_iff (S : Finset (FreeGroup α))
    (g : FreeGroup α) :
    decideMemSubmonoidClosure S g = false ↔ g ∉ Submonoid.closure (S : Set (FreeGroup α)) := by
  rw [Bool.eq_false_iff, ne_eq, decideMemSubmonoidClosure_eq_true_iff]

/-- Computable `DecidablePred` for membership in the submonoid of `FreeGroup α` generated by
the free-group images of a finite set of signed words `S : Finset (FreeMonoid (α × Bool))`. -/
@[instance_reducible]
def decidablePredMemSubmonoidClosure (S : Finset (FreeMonoid (α × Bool))) :
    DecidablePred
      (· ∈ Submonoid.closure
        (PaperLib.FreeMonoid.toFreeGroup '' (S : Set (FreeMonoid (α × Bool))))) :=
  fun g ↦
    decidable_of_iff
      (FreeMonoid.decideMemCancelClosure S (FreeMonoid.ofList g.toWord) = true)
      (by rw [FreeMonoid.decideMemCancelClosure_eq_true_iff,
        ← FreeMonoid.toFreeGroup_mem_submonoid_iff_mem_cancelClosure])

/-- Computable `DecidablePred` for membership in the submonoid of `FreeGroup α` generated by
any finite subset `S : Finset (FreeGroup α)`. -/
@[instance_reducible]
def decidableMemSubmonoidClosureFinset (S : Finset (FreeGroup α)) :
    DecidablePred (· ∈ Submonoid.closure (S : Set (FreeGroup α))) :=
  fun g ↦ decidable_of_iff (decideMemSubmonoidClosure S g = true)
    (decideMemSubmonoidClosure_eq_true_iff S g)

end DecidableSubmonoid

section Witnesses

/-- Positive `[Nontrivial]` witness on `FreeGroup (Fin 2)`: for the finite generating set
`S = {a * b, b⁻¹ * a}` (where `a = of 0`, `b = of 1`), the cancelled product `a ^ 2` belongs to
`Submonoid.closure S` and `decideMemSubmonoidClosure S (a ^ 2) = true`. -/
theorem witness_pos_decideMemSubmonoidClosure_fin2 :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let S : Finset (FreeGroup (Fin 2)) := {a * b, b⁻¹ * a}
    a ^ 2 ∈ Submonoid.closure (S : Set (FreeGroup (Fin 2))) ∧
      decideMemSubmonoidClosure S (a ^ 2) = true := by
  intro a b S
  have hmem : a ^ 2 ∈ Submonoid.closure (S : Set (FreeGroup (Fin 2))) := by
    have h1 : a * b ∈ Submonoid.closure (S : Set (FreeGroup (Fin 2))) :=
      Submonoid.subset_closure (by simp [S])
    have h2 : b⁻¹ * a ∈ Submonoid.closure (S : Set (FreeGroup (Fin 2))) :=
      Submonoid.subset_closure (by simp [S])
    have hmul : (a * b) * (b⁻¹ * a) = a ^ 2 := by
      rw [pow_two, mul_assoc, ← mul_assoc b, mul_inv_cancel, one_mul]
    rw [← hmul]
    exact Submonoid.mul_mem _ h1 h2
  exact ⟨hmem, (decideMemSubmonoidClosure_eq_true_iff S (a ^ 2)).mpr hmem⟩

/-- Negative `[Nontrivial]` witness on `FreeGroup (Fin 2)`: for `S = {a * b, b⁻¹ * a}` (where
`a = of 0`, `b = of 1`), `a⁻¹` does not belong to `Submonoid.closure S` and
`decideMemSubmonoidClosure S a⁻¹ = false`. -/
theorem witness_neg_decideMemSubmonoidClosure_fin2 :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let S : Finset (FreeGroup (Fin 2)) := {a * b, b⁻¹ * a}
    a⁻¹ ∉ Submonoid.closure (S : Set (FreeGroup (Fin 2))) ∧
      decideMemSubmonoidClosure S a⁻¹ = false := by
  intro a b S
  have hnot : a⁻¹ ∉ Submonoid.closure (S : Set (FreeGroup (Fin 2))) := by
    intro hmem
    let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun i ↦ Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0)
    have hnonneg : ∀ g ∈ Submonoid.closure (S : Set (FreeGroup (Fin 2))),
        (0 : ℤ) ≤ Multiplicative.toAdd (φ g) := by
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem x hx =>
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [φ, a, b]
      | one => simp
      | mul x y _ _ ihx ihy =>
        rw [MonoidHom.map_mul, toAdd_mul]
        exact add_nonneg ihx ihy
    have hle := hnonneg a⁻¹ hmem
    simp [φ, a] at hle
  exact ⟨hnot, (decideMemSubmonoidClosure_eq_false_iff S a⁻¹).mpr hnot⟩

end Witnesses

end FreeGroup
