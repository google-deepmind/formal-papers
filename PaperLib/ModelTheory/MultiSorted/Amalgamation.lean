module

public import PaperLib.ModelTheory.MultiSorted.FlatStep

/-!
# Multi-Sorted Elementary Chain Colimits and Back-and-Forth Amalgamation

This module constructs directed colimits of `ℕ`-chains of multi-sorted elementary embeddings
(preserving full first-order satisfaction across all sorts, including empty sort carriers) and
iterates the diagram-compactness step from `PaperLib.ModelTheory.MultiSorted.FlatStep` to prove
the multi-sorted back-and-forth amalgamation lemma over sublanguage intersections
(`Sublanguage.exists_amalgamated_extensions_on_sortSupport`).

## Main declarations

- `FirstOrder.MSLanguage.Sublanguage.exists_amalgamated_extensions_on_sortSupport`: for models `M₁`
  of `L₁` and `M₂` of `L₂` that are `S₀`-flat elementarily equivalent on `L₁ ⊓ L₂`, constructs
  elementarily equivalent extensions `N₁` and `N₂` together with sort-wise bijections `N₁ s ≃ N₂ s`
  on `s ∈ S₀` preserving and reflecting all `(L₁ ⊓ L₂)`-symbols supported in `S₀`.

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section ElementaryChainAmalgamation

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Directed `ℕ`-chain of elementary embeddings of multi-sorted structures. -/
private structure ElemNatChain (L' : MSLanguage.{u, v, w} S) where
  obj : ℕ → S → Type (max u v w)
  str : ∀ n, L'.MSStructure (obj n)
  step : ∀ n, @ElementaryEmbedding S L' (obj n) (obj (n + 1)) (str n) (str (n + 1))

private abbrev ElemNatChain.stepFun {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L') (n : ℕ) :
    ∀ s, C.obj n s → C.obj (n + 1) s :=
  @ElementaryEmbedding.toFun S L' (C.obj n) (C.obj (n + 1)) (C.str n) (C.str (n + 1)) (C.step n)

private def ElemNatChain.transMap {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L') :
    ∀ {m n : ℕ}, m ≤ n → ∀ s, C.obj m s → C.obj n s
  | _, 0, h, _, x => Nat.eq_zero_of_le_zero h ▸ x
  | m, k + 1, h, s, x =>
    if heq : m = k + 1 then
      heq ▸ x
    else
      C.stepFun k s (C.transMap (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) s x)

private lemma ElemNatChain.transMap_refl {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    (n : ℕ) (s : S) (x : C.obj n s) :
    C.transMap (Nat.le_refl n) s x = x := by
  cases n with
  | zero => rfl
  | succ k => simp [ElemNatChain.transMap]

private lemma ElemNatChain.transMap_succ {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    {m k : ℕ} (hmk : m ≤ k) (s : S) (x : C.obj m s) :
    C.transMap (Nat.le_succ_of_le hmk) s x = C.stepFun k s (C.transMap hmk s x) := by
  have hne : m ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmk)
  dsimp [ElemNatChain.transMap]
  rw [dite_eq_right_of_eq_false (eq_false hne)]

private lemma ElemNatChain.transMap_trans {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (s : S) (x : C.obj k s) :
    C.transMap hmn s (C.transMap hkm s x) = C.transMap (Nat.le_trans hkm hmn) s x := by
  induction hmn with
  | refl => exact C.transMap_refl m s _
  | @step l hl ih =>
    rw [C.transMap_succ hl, ih, ← C.transMap_succ (Nat.le_trans hkm hl)]

private lemma ElemNatChain.transMap_elementary {L' : MSLanguage.{u, v, w} S}
    (C : ElemNatChain L') {m n : ℕ} (hmn : m ≤ n) :
    ∀ {α : S → Type*} {Γ : List S} (φ : L'.MSBoundedFormula α Γ)
      (v : ∀ s, α s → C.obj m s) (xs : ∀ ⦃s⦄, BVar Γ s → C.obj m s),
      @MSBoundedFormula.Realize S L' (C.obj n) (C.str n) α Γ φ
        (fun s a ↦ C.transMap hmn s (v s a)) (fun ⦃s⦄ u ↦ C.transMap hmn s (xs u)) ↔
      @MSBoundedFormula.Realize S L' (C.obj m) (C.str m) α Γ φ v xs := by
  induction hmn with
  | refl =>
    intro α Γ φ v xs
    let _ := C.str m
    exact Eq.to_iff (congrArg₂ φ.Realize
      (funext fun s ↦ funext fun a ↦ C.transMap_refl m s (v s a))
      (funext fun s ↦ funext fun u ↦ C.transMap_refl m s (xs u)))
  | @step l hl ih =>
    intro α Γ φ v xs
    let _ := C.str l; let _ := C.str (l + 1)
    have hstep := (C.step l).map_boundedFormula φ
      (fun s a ↦ C.transMap hl s (v s a)) (fun ⦃s⦄ u ↦ C.transMap hl s (xs u))
    have hsucc : @MSBoundedFormula.Realize S L' (C.obj (l + 1)) (C.str (l + 1)) α Γ φ
        (fun s a ↦ C.transMap (Nat.le_succ_of_le hl) s (v s a))
        (fun ⦃s⦄ u ↦ C.transMap (Nat.le_succ_of_le hl) s (xs u)) ↔
        @MSBoundedFormula.Realize S L' (C.obj (l + 1)) (C.str (l + 1)) α Γ φ
        (fun s a ↦ C.stepFun l s (C.transMap hl s (v s a)))
        (fun ⦃s⦄ u ↦ C.stepFun l s (C.transMap hl s (xs u))) :=
      Eq.to_iff (congrArg₂ (@MSBoundedFormula.Realize S L' (C.obj (l + 1)) (C.str (l + 1)) α Γ φ)
        (funext fun s ↦ funext fun a ↦ C.transMap_succ hl s (v s a))
        (funext fun s ↦ funext fun u ↦ C.transMap_succ hl s (xs u)))
    exact hsucc.trans (hstep.trans (ih φ v xs))

private def ElemNatChain.setoid {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L') (s : S) :
    Setoid (Σ n : ℕ, C.obj n s) where
  r p q := ∃ (k : ℕ) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k),
    C.transMap hpk s p.2 = C.transMap hqk s q.2
  iseqv :=
    ⟨fun p ↦ ⟨p.1, Nat.le_refl _, Nat.le_refl _, rfl⟩,
     fun ⟨k, hpk, hqk, heq⟩ ↦ ⟨k, hqk, hpk, heq.symm⟩,
     fun {p q r} ⟨k₁, hpk₁, hqk₁, heq₁⟩ ⟨k₂, hqk₂, hrk₂, heq₂⟩ ↦ by
       let k := max k₁ k₂
       have hk₁ : k₁ ≤ k := Nat.le_max_left _ _
       have hk₂ : k₂ ≤ k := Nat.le_max_right _ _
       refine ⟨k, Nat.le_trans hpk₁ hk₁, Nat.le_trans hrk₂ hk₂, ?_⟩
       rw [← C.transMap_trans hpk₁ hk₁, heq₁, C.transMap_trans hqk₁ hk₁,
         ← C.transMap_trans hqk₂ hk₂, heq₂, C.transMap_trans hrk₂ hk₂]⟩

private def ElemNatChain.Lim {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L') (s : S) :
    Type (max u v w) :=
  Quotient (C.setoid s)

private def ElemNatChain.ofStage {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    (n : ℕ) (s : S) (x : C.obj n s) : C.Lim s :=
  Quotient.mk (C.setoid s) ⟨n, x⟩

private lemma ElemNatChain.ofStage_transMap {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    {m n : ℕ} (hmn : m ≤ n) (s : S) (x : C.obj m s) :
    C.ofStage n s (C.transMap hmn s x) = C.ofStage m s x :=
  Quotient.sound ⟨n, Nat.le_refl n, hmn, C.transMap_refl n s _⟩

private lemma ElemNatChain.ofStage_eq_iff {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    {n : ℕ} {s : S} {x y : C.obj n s} :
    C.ofStage n s x = C.ofStage n s y ↔ x = y := by
  refine ⟨fun h ↦ ?_, congrArg (C.ofStage n s)⟩
  obtain ⟨k, hnk₁, hnk₂, heq⟩ := Quotient.exact h
  have hnk_eq : C.transMap hnk₁ s y = C.transMap hnk₂ s y := rfl
  rw [← hnk_eq] at heq
  let eq_form : L'.MSBoundedFormula (fun _ ↦ Empty) [s, s] :=
    .equal (.var (Sum.inr .zero)) (.var (Sum.inr (.succ .zero)))
  have hreal_k : @MSBoundedFormula.Realize S L' (C.obj k) (C.str k) _ [s, s] eq_form
      (fun _ ↦ Empty.elim) (BVar.cons (C.transMap hnk₁ s x)
        (BVar.cons (C.transMap hnk₁ s y) BVar.elimNil)) := heq
  have hcons : (fun ⦃r⦄ (u : BVar [s, s] r) ↦
      C.transMap hnk₁ r (BVar.cons x (BVar.cons y BVar.elimNil) u)) =
      BVar.cons (C.transMap hnk₁ s x) (BVar.cons (C.transMap hnk₁ s y) BVar.elimNil) := by
    funext r u
    cases u with
    | zero => rfl
    | succ w => cases w with
      | zero => rfl
      | succ z => cases z
  rw [← hcons] at hreal_k
  have hemp : (fun r (a : Empty) ↦ C.transMap hnk₁ r a.elim) = fun _ ↦ Empty.elim := by
    funext _ a; exact a.elim
  have hreal_k' : @MSBoundedFormula.Realize S L' (C.obj k) (C.str k) _ [s, s] eq_form
      (fun r a ↦ C.transMap hnk₁ r a.elim)
      (fun ⦃r⦄ u ↦ C.transMap hnk₁ r (BVar.cons x (BVar.cons y BVar.elimNil) u)) := by
    rwa [hemp]
  exact (C.transMap_elementary hnk₁ eq_form (fun _ ↦ Empty.elim) _).mp hreal_k'

private lemma ElemNatChain.exists_common_stage_fin {L' : MSLanguage.{u, v, w} S}
    (C : ElemNatChain L') :
    ∀ {k : ℕ} {σ : Fin k → S} (xs : ∀ i, C.Lim (σ i)),
      ∃ (n : ℕ) (ys : ∀ i, C.obj n (σ i)), ∀ i, C.ofStage n (σ i) (ys i) = xs i
  | 0, _, _ => ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | _ + 1, σ, xs => by
      obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (xs 0)
      obtain ⟨n₁, ys₁, hys₁⟩ := exists_common_stage_fin C (σ := fun i ↦ σ i.succ)
        (fun i ↦ xs i.succ)
      let n := max p₀.1 n₁
      refine ⟨n, Fin.cases (C.transMap (Nat.le_max_left _ _) _ p₀.2)
        (fun i ↦ C.transMap (Nat.le_max_right _ _) _ (ys₁ i)), Fin.cases ?_ fun i ↦ ?_⟩
      · simp only [Fin.cases_zero, C.ofStage_transMap]; exact hp₀
      · simp only [Fin.cases_succ, C.ofStage_transMap]; exact hys₁ i

@[instance_reducible]
private noncomputable def ElemNatChain.limStructure {L' : MSLanguage.{u, v, w} S}
    (C : ElemNatChain L') : L'.MSStructure C.Lim where
  funMap {k σ s} f xs := by
    classical
    let st := Classical.choose (C.exists_common_stage_fin xs)
    let ys := Classical.choose (Classical.choose_spec (C.exists_common_stage_fin xs))
    exact C.ofStage st s ((C.str st).funMap f ys)
  relMap {k σ} R :=
    { xs | ∃ (n : ℕ) (ys : ∀ i, C.obj n (σ i)),
        (∀ i, C.ofStage n (σ i) (ys i) = xs i) ∧ ys ∈ (C.str n).relMap R }

private lemma ElemNatChain.transMap_fun {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    {m n : ℕ} (hmn : m ≤ n) {k : ℕ} {σ : Fin k → S} {s : S} (f : L'.Functions k σ s)
    (ys : ∀ i, C.obj m (σ i)) :
    C.transMap hmn s ((C.str m).funMap f ys) =
      (C.str n).funMap f (fun i ↦ C.transMap hmn (σ i) (ys i)) := by
  induction hmn with
  | refl =>
    rw [C.transMap_refl]
    congr 1; funext i; exact (C.transMap_refl m (σ i) (ys i)).symm
  | @step l hl ih =>
    let _ := C.str l; let _ := C.str (l + 1)
    rw [C.transMap_succ hl, ih]
    have hmap := (C.step l).map_fun f (fun i ↦ C.transMap hl (σ i) (ys i))
    refine hmap.trans ?_
    congr 1; funext i; exact (C.transMap_succ hl (σ i) (ys i)).symm

private lemma ElemNatChain.transMap_rel {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    {m n : ℕ} (hmn : m ≤ n) {k : ℕ} {σ : Fin k → S} (R : L'.Relations k σ)
    (ys : ∀ i, C.obj m (σ i)) :
    (fun i ↦ C.transMap hmn (σ i) (ys i)) ∈ (C.str n).relMap R ↔
      ys ∈ (C.str m).relMap R := by
  induction hmn with
  | refl =>
    have heq : (fun i ↦ C.transMap (Nat.le_refl m) (σ i) (ys i)) = ys :=
      funext fun i ↦ C.transMap_refl m (σ i) (ys i)
    rw [heq]
  | @step l hl ih =>
    let _ := C.str l; let _ := C.str (l + 1)
    have heq : (fun i ↦ C.transMap (Nat.le_succ_of_le hl) (σ i) (ys i)) =
        (fun i ↦ C.stepFun l (σ i) (C.transMap hl (σ i) (ys i))) :=
      funext fun i ↦ C.transMap_succ hl (σ i) (ys i)
    rw [heq]
    exact ((C.step l).map_rel R (fun i ↦ C.transMap hl (σ i) (ys i))).trans ih

private lemma ElemNatChain.funMap_ofStage {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    (n : ℕ) {k : ℕ} {σ : Fin k → S} {s : S} (f : L'.Functions k σ s)
    (ys : ∀ i, C.obj n (σ i)) :
    C.limStructure.funMap f (fun i ↦ C.ofStage n (σ i) (ys i)) =
      C.ofStage n s ((C.str n).funMap f ys) := by
  classical
  let xs : ∀ i, C.Lim (σ i) := fun i ↦ C.ofStage n (σ i) (ys i)
  let st := Classical.choose (C.exists_common_stage_fin xs)
  let zs := Classical.choose (Classical.choose_spec (C.exists_common_stage_fin xs))
  have hzs : ∀ i, C.ofStage st (σ i) (zs i) = C.ofStage n (σ i) (ys i) :=
    Classical.choose_spec (Classical.choose_spec (C.exists_common_stage_fin xs))
  change C.ofStage st s ((C.str st).funMap f zs) = C.ofStage n s ((C.str n).funMap f ys)
  let m := max st n
  have h₁ : st ≤ m := Nat.le_max_left _ _
  have h₂ : n ≤ m := Nat.le_max_right _ _
  rw [← C.ofStage_transMap h₁, ← C.ofStage_transMap h₂, C.transMap_fun h₁, C.transMap_fun h₂]
  congr 1; congr 1
  funext i
  refine C.ofStage_eq_iff.mp ?_
  rw [C.ofStage_transMap, C.ofStage_transMap, hzs i]

private lemma ElemNatChain.relMap_ofStage_iff {L' : MSLanguage.{u, v, w} S} (C : ElemNatChain L')
    (n : ℕ) {k : ℕ} {σ : Fin k → S} (R : L'.Relations k σ) (ys : ∀ i, C.obj n (σ i)) :
    (fun i ↦ C.ofStage n (σ i) (ys i)) ∈ C.limStructure.relMap R ↔
      ys ∈ (C.str n).relMap R := by
  refine ⟨fun ⟨st, zs, hzs, hrm⟩ ↦ ?_, fun hrm ↦ ⟨n, ys, fun _ ↦ rfl, hrm⟩⟩
  let m := max st n
  have h₁ : st ≤ m := Nat.le_max_left _ _
  have h₂ : n ≤ m := Nat.le_max_right _ _
  have heq : (fun i ↦ C.transMap h₂ (σ i) (ys i)) = (fun i ↦ C.transMap h₁ (σ i) (zs i)) := by
    funext i
    refine C.ofStage_eq_iff.mp ?_
    rw [C.ofStage_transMap, C.ofStage_transMap, hzs i]
  rw [← C.transMap_rel h₂ R ys, heq, C.transMap_rel h₁ R zs]
  exact hrm

private lemma ElemNatChain.term_realize_ofStage {L' : MSLanguage.{u, v, w} S}
    (C : ElemNatChain L') (n : ℕ) {Γ : List S} (ys : ∀ ⦃r⦄, BVar Γ r → C.obj n r)
    {s : S} (t : L'.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) :
    @MSTerm.realize S L' C.Lim C.limStructure _
      (fun r ↦ Sum.elim Empty.elim (fun u ↦ C.ofStage n r (ys u))) s t =
    C.ofStage n s (@MSTerm.realize S L' (C.obj n) (C.str n) _
      (fun r ↦ Sum.elim Empty.elim (@ys r)) s t) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr _ => rfl
  | @func _ _ s₀ f ts ih =>
    change C.limStructure.funMap f _ = C.ofStage n s₀ ((C.str n).funMap f _)
    have hts : (fun i ↦ @MSTerm.realize S L' C.Lim C.limStructure _
        (fun r ↦ Sum.elim Empty.elim (fun u ↦ C.ofStage n r (ys u))) _ (ts i)) =
      fun i ↦ C.ofStage n _ (@MSTerm.realize S L' (C.obj n) (C.str n) _
        (fun r ↦ Sum.elim Empty.elim (@ys r)) _ (ts i)) := funext ih
    rw [hts]
    exact C.funMap_ofStage n f _

private lemma ElemNatChain.realize_boundedFormula_ofStage {L' : MSLanguage.{u, v, w} S}
    (C : ElemNatChain L') :
    ∀ {Γ : List S} (φ : L'.MSBoundedFormula (fun _ ↦ Empty) Γ) (n : ℕ)
      (ys : ∀ ⦃r⦄, BVar Γ r → C.obj n r),
      @MSBoundedFormula.Realize S L' C.Lim C.limStructure _ Γ φ (fun _ ↦ Empty.elim)
        (fun ⦃r⦄ u ↦ C.ofStage n r (ys u)) ↔
      @MSBoundedFormula.Realize S L' (C.obj n) (C.str n) _ Γ φ (fun _ ↦ Empty.elim) ys := by
  intro Γ φ
  induction φ with
  | falsum => intros; rfl
  | equal t₁ t₂ =>
    intro n ys
    let _ := C.limStructure; let _ := C.str n
    rw [MSBoundedFormula.realize_equal, MSBoundedFormula.realize_equal,
      C.term_realize_ofStage, C.term_realize_ofStage, C.ofStage_eq_iff]
  | rel R ts =>
    intro n ys
    let _ := C.limStructure; let _ := C.str n
    rw [MSBoundedFormula.realize_rel, MSBoundedFormula.realize_rel]
    have hts : (fun i ↦ @MSTerm.realize S L' C.Lim C.limStructure _
        (fun r ↦ Sum.elim Empty.elim (fun u ↦ C.ofStage n r (ys u))) _ (ts i)) =
      fun i ↦ C.ofStage n _ (@MSTerm.realize S L' (C.obj n) (C.str n) _
        (fun r ↦ Sum.elim Empty.elim (@ys r)) _ (ts i)) :=
      funext fun i ↦ C.term_realize_ofStage n ys (ts i)
    rw [hts]
    exact C.relMap_ofStage_iff n R _
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro n ys
    exact imp_congr (ih₁ n ys) (ih₂ n ys)
  | all s₀ θ ih =>
    intro n ys
    let _ := C.limStructure; let _ := C.str n
    rw [MSBoundedFormula.realize_all, MSBoundedFormula.realize_all]
    refine ⟨fun hall a ↦ ?_, fun hall z ↦ ?_⟩
    · have ha := hall (C.ofStage n s₀ a)
      have hcons : (BVar.cons (C.ofStage n s₀ a) fun ⦃r⦄ u ↦ C.ofStage n r (ys u)) =
          fun ⦃r⦄ u ↦ C.ofStage n r (BVar.cons a ys u) := by
        funext r u; cases u <;> rfl
      rw [hcons] at ha
      exact (ih n (BVar.cons a ys)).mp ha
    · obtain ⟨⟨m, b⟩, rfl⟩ := Quotient.exists_rep z
      let k := max n m
      have hnk : n ≤ k := Nat.le_max_left _ _
      have hmk : m ≤ k := Nat.le_max_right _ _
      have hemp : (fun r (a : Empty) ↦ C.transMap hnk r a.elim) = fun _ ↦ Empty.elim := by
        funext _ a; exact a.elim
      have hall_k : @MSBoundedFormula.Realize S L' (C.obj k) (C.str k) _ _ (θ.all s₀)
          (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ C.transMap hnk r (ys u)) := by
        rw [← hemp]
        exact (C.transMap_elementary hnk (θ.all s₀) (fun _ ↦ Empty.elim) ys).mpr hall
      have hθ_k := hall_k (C.transMap hmk s₀ b)
      have hθ_lim := (ih k (BVar.cons (C.transMap hmk s₀ b)
        fun ⦃r⦄ u ↦ C.transMap hnk r (ys u))).mpr hθ_k
      convert hθ_lim using 1
      funext r u
      cases u with
      | zero => exact (C.ofStage_transMap hmk s₀ b).symm
      | succ w => exact (C.ofStage_transMap hnk r (ys w)).symm

private lemma ElemNatChain.realize_sentence {L' : MSLanguage.{u, v, w} S}
    (C : ElemNatChain L') (n : ℕ) (φ : L'.MSSentence) :
    @MSSentence.Realize S L' C.Lim C.limStructure φ ↔
      @MSSentence.Realize S L' (C.obj n) (C.str n) φ := by
  have h := C.realize_boundedFormula_ofStage φ n BVar.elimNil
  have heq : (fun ⦃r : S⦄ (u : BVar [] r) ↦ C.ofStage n r (BVar.elimNil u)) = BVar.elimNil := by
    funext _ u; cases u
  rwa [heq] at h

private def finList : ∀ {k : ℕ}, (Fin k → S) → List S
  | 0, _ => []
  | _ + 1, σ => σ 0 :: finList (fun j ↦ σ j.succ)

private def finToBVar : ∀ {k : ℕ} {σ : Fin k → S} (i : Fin k), BVar (finList σ) (σ i)
  | 0, _, i => i.elim0
  | _ + 1, _, i => Fin.cases .zero (fun j ↦ .succ (finToBVar j)) i

private def finListVal : ∀ {k : ℕ} {σ : Fin k → S} {M₀ : S → Type*},
    (∀ i, M₀ (σ i)) → ∀ ⦃r⦄, BVar (finList σ) r → M₀ r
  | 0, _, _, _, _, u => by cases u
  | _ + 1, σ, _, ys, _, u =>
    BVar.cons (ys 0) (finListVal (σ := fun j ↦ σ j.succ) (fun j ↦ ys j.succ)) u

private lemma finListVal_finToBVar : ∀ {k : ℕ} {σ : Fin k → S} {M₀ : S → Type*}
    (ys : ∀ i, M₀ (σ i)) (i : Fin k), finListVal ys (finToBVar i) = ys i
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, _, ys, i => Fin.cases rfl (fun j ↦ finListVal_finToBVar (fun j' ↦ ys j'.succ) j) i

private lemma finList_mem : ∀ {k : ℕ} {σ : Fin k → S} {S₀ : Set S},
    (∀ i, σ i ∈ S₀) → ∀ (r : S), BVar (finList σ) r → r ∈ S₀
  | 0, _, _, _, _, u => by cases u
  | _ + 1, _, _, hσ, _, .zero => hσ 0
  | _ + 1, _, _, hσ, r, .succ w => finList_mem (fun j ↦ hσ j.succ) r w

private lemma realize_sublanguage_comm_iff {L' L'' L_sub : L.Sublanguage}
    {M : S → Type (max u v w)} (strM : L_sub.toLanguage.MSStructure M)
    (hle₁ : L' ⊓ L'' ≤ L_sub) (hle₂ : L'' ⊓ L' ≤ L_sub)
    {Δ : List S} (θ : (L'' ⊓ L').toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ)
    (xs : ∀ ⦃r⦄, BVar Δ r → M r) :
    @MSBoundedFormula.Realize S (L' ⊓ L'').toLanguage M
      (@LHom.reduct S _ _ (Sublanguage.inclusion hle₁) M strM) _ Δ
      ((Sublanguage.inclusion (inf_comm (a := L'') (b := L')).le).onBoundedFormula θ)
      (fun _ ↦ Empty.elim) xs ↔
    @MSBoundedFormula.Realize S (L'' ⊓ L').toLanguage M
      (@LHom.reduct S _ _ (Sublanguage.inclusion hle₂) M strM) _ Δ θ
      (fun _ ↦ Empty.elim) xs := by
  let _ := @LHom.reduct S _ _ (Sublanguage.inclusion hle₂) M strM
  let _ := @LHom.reduct S _ _ (Sublanguage.inclusion hle₁) M strM
  let swapHom : (L'' ⊓ L').toLanguage →ᴸ (L' ⊓ L'').toLanguage :=
    Sublanguage.inclusion (inf_comm (a := L'') (b := L')).le
  have _ : swapHom.IsExpansionOn M := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  exact swapHom.realize_onBoundedFormula θ _ _

/-- Stage type for alternating back-and-forth `(L₁ ⊓ L₂)`-flat elementary extensions. -/
private abbrev FlatAmalgStage (L₁ L₂ : L.Sublanguage) (S₀ : Set S) :
    Type (max u v w + 1) :=
  Σ (A B : S → Type (max u v w))
    (strA : L₁.toLanguage.MSStructure A)
    (strB : L₂.toLanguage.MSStructure B),
    { f : ∀ s, s ∈ S₀ → A s → B s //
      ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
        (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
        θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → A r),
        @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage A
          (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_left) A strA) _ Δ θ
          (fun _ ↦ Empty.elim) xs ↔
        @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage B
          (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_right) B strB) _ Δ θ
          (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ f r (hΔ r u) (xs u)) }

private lemma exists_next_flatAmalgStage {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (P : FlatAmalgStage L₁ L₂ S₀) :
    ∃ (Q : FlatAmalgStage L₁ L₂ S₀)
      (jA : @ElementaryEmbedding S L₁.toLanguage P.1 Q.1 P.2.2.1 Q.2.2.1)
      (jB : @ElementaryEmbedding S L₂.toLanguage P.2.1 Q.2.1 P.2.2.2.1 Q.2.2.2.1)
      (g : ∀ s, s ∈ S₀ → P.2.1 s → Q.1 s),
      (∀ s (hs : s ∈ S₀) (a : P.1 s),
        g s hs (P.2.2.2.2.val s hs a) =
          @ElementaryEmbedding.toFun S L₁.toLanguage P.1 Q.1 P.2.2.1 Q.2.2.1 jA s a) ∧
      (∀ s (hs : s ∈ S₀) (b : P.2.1 s),
        Q.2.2.2.2.val s hs (g s hs b) =
          @ElementaryEmbedding.toFun S L₂.toLanguage P.2.1 Q.2.1 P.2.2.2.1 Q.2.2.2.1 jB s b) := by
  let A := P.1; let B := P.2.1; let strA := P.2.2.1; let strB := P.2.2.2.1
  let f := P.2.2.2.2.val
  let swapHom : (L₂ ⊓ L₁).toLanguage →ᴸ (L₁ ⊓ L₂).toLanguage :=
    Sublanguage.inclusion (inf_comm (a := L₂) (b := L₁)).le
  let unswapHom : (L₁ ⊓ L₂).toLanguage →ᴸ (L₂ ⊓ L₁).toLanguage :=
    Sublanguage.inclusion (inf_comm (a := L₁) (b := L₂)).le
  have hf_swap : ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
      (θ : (L₂ ⊓ L₁).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
      θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → A r),
      @MSBoundedFormula.Realize S (L₂ ⊓ L₁).toLanguage A
        (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_right) A strA) _ Δ θ
        (fun _ ↦ Empty.elim) xs ↔
      @MSBoundedFormula.Realize S (L₂ ⊓ L₁).toLanguage B
        (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_left) B strB) _ Δ θ
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ f r (hΔ r u) (xs u)) := fun hΔ θ hθ xs ↦
    (realize_sublanguage_comm_iff strA inf_le_left inf_le_right θ xs).symm.trans
      ((P.2.2.2.2.property hΔ _ ((swapHom.isFlatFormula_onBoundedFormula_iff θ).mpr hθ) xs).trans
        (realize_sublanguage_comm_iff strB inf_le_right inf_le_left θ _))
  obtain ⟨A', strA', jA, g, hg_comm, hg⟩ :=
    @exists_flat_elementary_step S L L₂ L₁ S₀ A B strA strB f hf_swap
  have hg_unswap : ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
      (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
      θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → B r),
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage B
        (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_right) B strB) _ Δ θ
        (fun _ ↦ Empty.elim) xs ↔
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage A'
        (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_left) A' strA') _ Δ θ
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ g r (hΔ r u) (xs u)) := fun hΔ θ hθ xs ↦
    (realize_sublanguage_comm_iff strB inf_le_left inf_le_right θ xs).symm.trans
      ((hg hΔ _ ((unswapHom.isFlatFormula_onBoundedFormula_iff θ).mpr hθ) xs).trans
        (realize_sublanguage_comm_iff strA' inf_le_right inf_le_left θ _))
  obtain ⟨B', strB', jB, f', hf'_comm, hf'⟩ :=
    @exists_flat_elementary_step S L L₁ L₂ S₀ B A' strB strA' g hg_unswap
  exact ⟨⟨A', B', strA', strB', ⟨f', hf'⟩⟩, jA, jB, g, hg_comm, hf'_comm⟩

/-- Sort-wise colimit bijection `chainA.Lim s ≃ chainB.Lim s` on `s ∈ S₀` induced by intertwined
back-and-forth maps `fStage` and `gStage`. -/
private def ElemNatChain.intertwinedEquiv {L₁' L₂' : MSLanguage.{u, v, w} S} {S₀ : Set S}
    (chainA : ElemNatChain L₁') (chainB : ElemNatChain L₂')
    (fStage : ∀ n s, s ∈ S₀ → chainA.obj n s → chainB.obj n s)
    (gStage : ∀ n s, s ∈ S₀ → chainB.obj n s → chainA.obj (n + 1) s)
    (hgf : ∀ n s (hs : s ∈ S₀) (a : chainA.obj n s),
      gStage n s hs (fStage n s hs a) = chainA.stepFun n s a)
    (hfg : ∀ n s (hs : s ∈ S₀) (b : chainB.obj n s),
      fStage (n + 1) s hs (gStage n s hs b) = chainB.stepFun n s b)
    (s : S) (hs : s ∈ S₀) : chainA.Lim s ≃ chainB.Lim s := by
  have hf_trans : ∀ {m n : ℕ} (hmn : m ≤ n) (a : chainA.obj m s),
      fStage n s hs (chainA.transMap hmn s a) = chainB.transMap hmn s (fStage m s hs a) := by
    intro m n hmn a; induction hmn with
    | refl => rw [chainA.transMap_refl, chainB.transMap_refl]
    | @step l hl ih =>
      rw [chainA.transMap_succ hl, ← hgf l s hs _, hfg l s hs _, ih, ← chainB.transMap_succ hl]
  have hg_trans : ∀ {m n : ℕ} (hmn : m ≤ n) (b : chainB.obj m s),
      gStage n s hs (chainB.transMap hmn s b) =
        chainA.transMap (Nat.succ_le_succ hmn) s (gStage m s hs b) := by
    intro m n hmn b; induction hmn with
    | refl => rw [chainB.transMap_refl, chainA.transMap_refl]
    | @step l hl ih =>
      rw [chainB.transMap_succ hl, ← hfg l s hs _, hgf (l + 1) s hs _, ih,
        ← chainA.transMap_succ (Nat.succ_le_succ hl)]
  refine
    { toFun := Quotient.lift (fun p ↦ chainB.ofStage p.1 s (fStage p.1 s hs p.2))
        fun p q ⟨k, hpk, hqk, heq_k⟩ ↦ by
          rw [← chainB.ofStage_transMap hpk, ← chainB.ofStage_transMap hqk,
            ← hf_trans hpk, ← hf_trans hqk, heq_k]
      invFun := Quotient.lift (fun p ↦ chainA.ofStage (p.1 + 1) s (gStage p.1 s hs p.2))
        fun p q ⟨k, hpk, hqk, heq_k⟩ ↦ by
          rw [← chainA.ofStage_transMap (Nat.succ_le_succ hpk),
            ← chainA.ofStage_transMap (Nat.succ_le_succ hqk),
            ← hg_trans hpk, ← hg_trans hqk, heq_k]
      left_inv := fun z ↦ by
        obtain ⟨⟨n, a⟩, rfl⟩ := Quotient.exists_rep z
        change chainA.ofStage (n + 1) s (gStage n s hs (fStage n s hs a)) = chainA.ofStage n s a
        rw [hgf n s hs a, ← chainA.ofStage_transMap (Nat.le_succ n) s a,
          chainA.transMap_succ (Nat.le_refl n), chainA.transMap_refl]
      right_inv := fun z ↦ by
        obtain ⟨⟨n, b⟩, rfl⟩ := Quotient.exists_rep z
        change chainB.ofStage (n + 1) s (fStage (n + 1) s hs (gStage n s hs b)) =
          chainB.ofStage n s b
        rw [hfg n s hs b, ← chainB.ofStage_transMap (Nat.le_succ n) s b,
          chainB.transMap_succ (Nat.le_refl n), chainB.transMap_refl] }

/-- **Multi-Sorted Amalgamation Lemma on `S₀`**: if `M₁` (an `L₁`-structure) and `M₂` (an
`L₂`-structure) are `S₀`-flat elementarily equivalent on `L₁ ⊓ L₂`, then there exist an
`L₁`-structure `N₁` elementarily equivalent to `M₁`, an `L₂`-structure `N₂` elementarily equivalent
to `M₂`, and sort-wise equivalences `e s hs : N₁ s ≃ N₂ s` for `s ∈ S₀` that preserve and reflect
all `(L₁ ⊓ L₂)`-function and relation symbols whose argument/output sorts lie in `S₀`. -/
theorem Sublanguage.exists_amalgamated_extensions_on_sortSupport
    {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (M₁ M₂ : S → Type (max u v w))
    [instM₁ : L₁.toLanguage.MSStructure M₁] [instM₂ : L₂.toLanguage.MSStructure M₂]
    (heq : @FlatEquivalent S (L₁ ⊓ L₂).toLanguage S₀ M₁ M₂
      ((Sublanguage.inclusion inf_le_left).reduct M₁)
      ((Sublanguage.inclusion inf_le_right).reduct M₂)) :
    ∃ (N₁ N₂ : S → Type (max u v w))
      (instN₁ : L₁.toLanguage.MSStructure N₁) (instN₂ : L₂.toLanguage.MSStructure N₂)
      (e : ∀ s, s ∈ S₀ → N₁ s ≃ N₂ s),
      (∀ φ : L₁.toLanguage.MSSentence,
        @MSSentence.Realize S L₁.toLanguage M₁ instM₁ φ ↔
          @MSSentence.Realize S L₁.toLanguage N₁ instN₁ φ) ∧
      (∀ ψ : L₂.toLanguage.MSSentence,
        @MSSentence.Realize S L₂.toLanguage M₂ instM₂ ψ ↔
          @MSSentence.Realize S L₂.toLanguage N₂ instN₂ ψ) ∧
      (∀ {k : ℕ} {σ : Fin k → S} {s : S} (fn : (L₁ ⊓ L₂).toLanguage.Functions k σ s)
        (hs : s ∈ S₀) (hσ : ∀ i, σ i ∈ S₀) (xs : ∀ i, N₁ (σ i)),
        e s hs (@MSStructure.funMap S L₁.toLanguage N₁ instN₁ k σ s
          ((Sublanguage.inclusion inf_le_left).onFunction fn) xs) =
          @MSStructure.funMap S L₂.toLanguage N₂ instN₂ k σ s
            ((Sublanguage.inclusion inf_le_right).onFunction fn)
            (fun i ↦ e (σ i) (hσ i) (xs i))) ∧
      (∀ {k : ℕ} {σ : Fin k → S} (R : (L₁ ⊓ L₂).toLanguage.Relations k σ)
        (hσ : ∀ i, σ i ∈ S₀) (xs : ∀ i, N₁ (σ i)),
        xs ∈ @MSStructure.relMap S L₁.toLanguage N₁ instN₁ k σ
            ((Sublanguage.inclusion inf_le_left).onRelation R) ↔
          (fun i ↦ e (σ i) (hσ i) (xs i)) ∈
            @MSStructure.relMap S L₂.toLanguage N₂ instN₂ k σ
              ((Sublanguage.inclusion inf_le_right).onRelation R)) := by
  classical
  obtain ⟨B₀, instB₀, f₀, hB₀_equiv, hf₀⟩ :=
    exists_flat_elementary_map_into_extension M₁ M₂ heq
  choose nextPkg nextJA nextJB nextG hcommA hcommB using
    (exists_next_flatAmalgStage (L₁ := L₁) (L₂ := L₂) (S₀ := S₀))
  let Pseq : ℕ → FlatAmalgStage L₁ L₂ S₀ := fun n ↦
    Nat.rec ⟨M₁, B₀, instM₁, instB₀, ⟨f₀, hf₀⟩⟩ (fun _ P ↦ nextPkg P) n
  have hP_succ : ∀ n, Pseq (n + 1) = nextPkg (Pseq n) := fun _ ↦ rfl
  let chainA : ElemNatChain L₁.toLanguage :=
    { obj := fun n ↦ (Pseq n).1
      str := fun n ↦ (Pseq n).2.2.1
      step := fun n ↦ hP_succ n ▸ nextJA (Pseq n) }
  let chainB : ElemNatChain L₂.toLanguage :=
    { obj := fun n ↦ (Pseq n).2.1
      str := fun n ↦ (Pseq n).2.2.2.1
      step := fun n ↦ hP_succ n ▸ nextJB (Pseq n) }
  let fStage (n : ℕ) : ∀ s, s ∈ S₀ → chainA.obj n s → chainB.obj n s := (Pseq n).2.2.2.2.val
  let e := ElemNatChain.intertwinedEquiv chainA chainB fStage (fun n ↦ nextG (Pseq n))
    (fun n ↦ hcommA (Pseq n)) (fun n ↦ hcommB (Pseq n))
  refine ⟨chainA.Lim, chainB.Lim, chainA.limStructure, chainB.limStructure, e,
    fun φ ↦ (chainA.realize_sentence 0 φ).symm,
    fun ψ ↦ (hB₀_equiv ψ).trans (chainB.realize_sentence 0 ψ).symm,
    fun {k σ s} fn hs hσ xs ↦ ?_,
    fun {k σ} R hσ xs ↦ ?_⟩
  · obtain ⟨n, ys, hys⟩ := chainA.exists_common_stage_fin xs
    have hxs : xs = fun i ↦ chainA.ofStage n (σ i) (ys i) := funext fun i ↦ (hys i).symm
    subst hxs
    rw [chainA.funMap_ofStage n ((Sublanguage.inclusion inf_le_left).onFunction fn) ys]
    have he_ys : (fun i ↦ e (σ i) (hσ i) (chainA.ofStage n (σ i) (ys i))) =
        fun i ↦ chainB.ofStage n (σ i) (fStage n (σ i) (hσ i) (ys i)) := rfl
    rw [he_ys, chainB.funMap_ofStage n ((Sublanguage.inclusion inf_le_right).onFunction fn)]
    change chainB.ofStage n s (fStage n s hs _) = chainB.ofStage n s _
    congr 1
    let y₀ := (chainA.str n).funMap ((Sublanguage.inclusion inf_le_left).onFunction fn) ys
    let θ_fn : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) (s :: finList σ) :=
      .equal (.var (Sum.inr .zero)) (.func fn fun i ↦ .var (Sum.inr (.succ (finToBVar i))))
    have hΔ_fn : ∀ r, BVar (s :: finList σ) r → r ∈ S₀ := fun r u ↦ by
      cases u with | zero => exact hs | succ w => exact finList_mem hσ r w
    have hA_fn : @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage (chainA.obj n)
        (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_left) _ (chainA.str n))
        _ (s :: finList σ) θ_fn (fun _ ↦ Empty.elim) (BVar.cons y₀ (finListVal ys)) :=
      congrArg ((chainA.str n).funMap ((Sublanguage.inclusion inf_le_left).onFunction fn))
        (funext fun i ↦ (finListVal_finToBVar ys i).symm)
    have hB_fn := ((Pseq n).2.2.2.2.property hΔ_fn θ_fn
      (.equal (.var hs _) (.func hs fn fun i ↦ .var (hσ i) _))
      (BVar.cons y₀ (finListVal ys))).mp hA_fn
    change fStage n s hs y₀ = (chainB.str n).funMap
      ((Sublanguage.inclusion inf_le_right).onFunction fn)
      (fun i ↦ fStage n (σ i) (hσ i) (finListVal ys (finToBVar i))) at hB_fn
    exact hB_fn.trans
      (congrArg ((chainB.str n).funMap ((Sublanguage.inclusion inf_le_right).onFunction fn))
        (funext fun i ↦ congrArg (fStage n (σ i) (hσ i)) (finListVal_finToBVar ys i)))
  · obtain ⟨n, ys, hys⟩ := chainA.exists_common_stage_fin xs
    have hxs : xs = fun i ↦ chainA.ofStage n (σ i) (ys i) := funext fun i ↦ (hys i).symm
    subst hxs
    have he_ys : (fun i ↦ e (σ i) (hσ i) (chainA.ofStage n (σ i) (ys i))) =
        fun i ↦ chainB.ofStage n (σ i) (fStage n (σ i) (hσ i) (ys i)) := rfl
    rw [he_ys, chainA.relMap_ofStage_iff n ((Sublanguage.inclusion inf_le_left).onRelation R) ys,
      chainB.relMap_ofStage_iff n ((Sublanguage.inclusion inf_le_right).onRelation R)]
    let θ_R : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) (finList σ) :=
      .rel R fun i ↦ .var (Sum.inr (finToBVar i))
    have hiff := (Pseq n).2.2.2.2.property (finList_mem hσ) θ_R
      (.rel R fun i ↦ .var (hσ i) _) (finListVal ys)
    have hA_eq : (fun i ↦ finListVal ys (finToBVar i)) = ys :=
      funext fun i ↦ finListVal_finToBVar ys i
    have hB_eq : (fun i ↦ fStage n (σ i) (hσ i) (finListVal ys (finToBVar i))) =
        fun i ↦ fStage n (σ i) (hσ i) (ys i) :=
      funext fun i ↦ congrArg (fStage n (σ i) (hσ i)) (finListVal_finToBVar ys i)
    change (fun i ↦ finListVal ys (finToBVar i)) ∈
        (chainA.str n).relMap ((Sublanguage.inclusion inf_le_left).onRelation R) ↔
      (fun i ↦ fStage n (σ i) (hσ i) (finListVal ys (finToBVar i))) ∈
        (chainB.str n).relMap ((Sublanguage.inclusion inf_le_right).onRelation R) at hiff
    rwa [hA_eq, hB_eq] at hiff

end FirstOrder.MSLanguage

end ElementaryChainAmalgamation
