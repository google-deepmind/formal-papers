module

public import PaperLib.ModelTheory.ManySorted.Unification.Syntax

/-!
# Single-Sorted Unification of Sorts: Sort-Typing and Model Recovery

This module develops the semantic sort-typing characterization `IsSortTyped` for single-sorted
`L.unifySorts`-structures over an arbitrary (possibly infinite) sort type `S : Type w` and
arbitrary (possibly empty) carriers `W`, recovers multi-sorted `L`-structures on the sort fibers
`RecoverSort L W`, proves that every unified disjoint-union structure `MSStructure.unifySorts L M`
is sort-typed, constructs canonical round-trip isomorphisms `MSStructure.recoverUnifyEquiv` and
`IsSortTyped.recoverUnifyEquiv`, and establishes sentence satisfaction equivalence under model
recovery.

## Main declarations

- `FirstOrder.MSLanguage.IsSortTyped`, `FirstOrder.MSLanguage.RecoverSort`,
  `FirstOrder.MSLanguage.IsSortTyped.sortOf`,
  `FirstOrder.MSLanguage.IsSortTyped.recoverMSStructure`: semantic sort-typing predicate, sort-fiber
  carriers, unique sort projection, and recovered multi-sorted structure.
- `FirstOrder.MSLanguage.isSortTyped_unifySorts`,
  `FirstOrder.MSLanguage.MSStructure.recoverUnifyEquiv`,
  `FirstOrder.MSLanguage.IsSortTyped.recoverUnifyEquiv`,
  `FirstOrder.MSLanguage.IsSortTyped.realize_recover_iff`: sort-typing of unified structures,
  canonical model-recovery isomorphisms, and sentence truth transfer.
-/

@[expose] public section

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder FirstOrder.MSLanguage

variable {S : Type w}

/-- Semantic sort-typing predicate on an `L.unifySorts`-structure `W`:
(a) the unary sort predicates `sortPred s` partition `W` (`∀ w, ∃! s, U_s(w)`),
(b) every `k`-ary relation `rel R` holds only on sort-typed tuples `w i ∈ U_{σ i}`, and
(c) every `(n + 1)`-ary `funGraph f` holds only on sort-typed tuples `(w₀, …, w_{n-1}, y)` with
`w i ∈ U_{σ i}` and `y ∈ U_s`, and is total and single-valued on `∏ i, U_{σ i}`. -/
def IsSortTyped (L : MSLanguage.{u, v, w} S) (W : Type w₁) [L.unifySorts.Structure W] : Prop :=
  (∀ w : W, ∃! s : S, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w]) ∧
  (∀ {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ) (x : Fin k → W),
    FirstOrder.Language.Structure.RelMap (unifiedRel R) x →
      ∀ i : Fin k, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i]) ∧
  (∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s),
    (∀ x : Fin (n + 1) → W,
      FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) x →
        (∀ i : Fin n,
          FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i.castSucc]) ∧
        FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![x (Fin.last n)]) ∧
    (∀ x : Fin n → W,
      (∀ i : Fin n, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i]) →
        ∃! y : W, FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) (Fin.snoc x y)))

/-- Equivalence unfolding `IsSortTyped L W` into sort partitioning, relation typing, and
function-graph typing and totality/uniqueness. -/
@[grind =] lemma isSortTyped_iff {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] :
    IsSortTyped L W ↔
      (∀ w : W, ∃! s : S, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w]) ∧
      (∀ {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ) (x : Fin k → W),
        FirstOrder.Language.Structure.RelMap (unifiedRel R) x →
          ∀ i : Fin k, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i]) ∧
      (∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s),
        (∀ x : Fin (n + 1) → W,
          FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) x →
            (∀ i : Fin n,
              FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i.castSucc]) ∧
            FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![x (Fin.last n)]) ∧
        (∀ x : Fin n → W,
          (∀ i : Fin n, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i]) →
            ∃! y : W, FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) (Fin.snoc x y))) :=
  Iff.rfl

/-- Sort-`s` fiber `{ w : W // U_s(w) }` recovered from a single-sorted `L.unifySorts`-structure
`W`. -/
def RecoverSort (L : MSLanguage.{u, v, w} S) (W : Type w₁) [L.unifySorts.Structure W] (s : S) :
    Type w₁ :=
  { w : W // FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w] }

/-- Definitional unfolding of `RecoverSort L W s`. -/
lemma recoverSort_def (L : MSLanguage.{u, v, w} S) (W : Type w₁) [L.unifySorts.Structure W]
    (s : S) :
    RecoverSort L W s =
      { w : W // FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w] } := rfl

/-- Unique sort `s : S` containing `w : W` in a sort-typed `L.unifySorts`-structure `W`. -/
noncomputable def IsSortTyped.sortOf {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] (hW : IsSortTyped L W) (w : W) : S :=
  (hW.1 w).exists.choose

/-- Every element `w : W` satisfies the unary sort predicate for `hW.sortOf w`. -/
lemma IsSortTyped.sortOf_spec {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] (hW : IsSortTyped L W) (w : W) :
    FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (hW.sortOf w)) ![w] :=
  (hW.1 w).exists.choose_spec

/-- Any sort predicate holding on `w : W` equals `hW.sortOf w`. -/
lemma IsSortTyped.eq_sortOf {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] (hW : IsSortTyped L W) {w : W} {s : S}
    (hs : FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w]) :
    s = hW.sortOf w :=
  (hW.1 w).unique hs (hW.sortOf_spec w)

/-- Sort predicate membership on `w : W` is equivalent to `hW.sortOf w = s`. -/
@[grind =] lemma IsSortTyped.relMap_sortPred_iff {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] (hW : IsSortTyped L W) (s : S) (w : W) :
    FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w] ↔ hW.sortOf w = s :=
  ⟨fun hs ↦ (hW.eq_sortOf hs).symm, fun heq ↦ heq ▸ hW.sortOf_spec w⟩

/-- Recovered multi-sorted `L`-structure on `RecoverSort L W` from a sort-typed single-sorted
`L.unifySorts`-structure `W`. -/
@[instance_reducible] noncomputable def IsSortTyped.recoverMSStructure
    {L : MSLanguage.{u, v, w} S} {W : Type w₁} [L.unifySorts.Structure W]
    (hW : IsSortTyped L W) : L.MSStructure (RecoverSort L W) where
  funMap {n σ s} f a :=
    let hex := (hW.2.2 f).2 (fun i ↦ (a i).val) (fun i ↦ (a i).property)
    ⟨hex.exists.choose, by
      have hfg := hex.exists.choose_spec
      have htyp := ((hW.2.2 f).1 (Fin.snoc (fun i ↦ (a i).val) hex.exists.choose) hfg).2
      simpa [Fin.snoc_last] using htyp⟩
  relMap {_ _} R :=
    { a | FirstOrder.Language.Structure.RelMap (unifiedRel R) (fun i ↦ (a i).val) }

/-- Relation membership in `hW.recoverMSStructure` reduces to `unifiedRel R` in `W`. -/
@[grind =] lemma IsSortTyped.mem_recoverMSStructure_relMap
    {L : MSLanguage.{u, v, w} S} {W : Type w₁} [L.unifySorts.Structure W]
    (hW : IsSortTyped L W) {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ)
    (a : ∀ i : Fin k, RecoverSort L W (σ i)) :
    a ∈ @MSStructure.relMap S L (RecoverSort L W) hW.recoverMSStructure k σ R ↔
      FirstOrder.Language.Structure.RelMap (unifiedRel R) (fun i ↦ (a i).val) := Iff.rfl

/-- Function evaluation in `hW.recoverMSStructure` is characterized by `unifiedFunGraph f` in
`W`. -/
lemma IsSortTyped.recoverMSStructure_funMap_eq_iff
    {L : MSLanguage.{u, v, w} S} {W : Type w₁} [L.unifySorts.Structure W]
    (hW : IsSortTyped L W) {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (a : ∀ i : Fin n, RecoverSort L W (σ i)) (y : RecoverSort L W s) :
    @MSStructure.funMap S L (RecoverSort L W) hW.recoverMSStructure n σ s f a = y ↔
      FirstOrder.Language.Structure.RelMap (unifiedFunGraph f)
        (Fin.snoc (fun i ↦ (a i).val) y.val) := by
  let hex := (hW.2.2 f).2 (fun i ↦ (a i).val) (fun i ↦ (a i).property)
  have hspec : FirstOrder.Language.Structure.RelMap (unifiedFunGraph f)
      (Fin.snoc (fun i ↦ (a i).val)
        (@MSStructure.funMap S L (RecoverSort L W) hW.recoverMSStructure n σ s f a).val) :=
    hex.exists.choose_spec
  refine ⟨fun heq ↦ heq ▸ hspec, fun hy ↦ Subtype.ext ?_⟩
  exact hex.unique hspec hy

/-- Every unified disjoint-union structure `MSStructure.unifySorts L M` is sort-typed. -/
theorem isSortTyped_unifySorts (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] :
    @IsSortTyped S L (Σ s, M s) (MSStructure.unifySorts L M) := by
  refine ⟨fun ⟨s, a⟩ ↦ ⟨s, rfl, fun s' hs' ↦ hs'.symm⟩, ?_, ?_⟩
  · rintro k σ R x ⟨a, _, hax⟩ i
    rw [MSStructure.relMap_sortPred]
    simp [hax i]
  · intro n σ s f
    refine ⟨?_, ?_⟩
    · rintro x ⟨a, hax, hay⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [MSStructure.relMap_sortPred]; simp [hax i]
      · rw [MSStructure.relMap_sortPred]; simp [hay]
    · intro x hx
      have hex : ∀ i : Fin n, ∃ aᵢ : M (σ i), x i = ⟨σ i, aᵢ⟩ := by
        intro i
        rcases x_i : x i with ⟨r, m⟩
        have hr : r = σ i := by
          have hi := hx i
          rw [MSStructure.relMap_sortPred, Matrix.cons_val_zero, x_i] at hi
          exact hi
        subst hr
        exact ⟨m, rfl⟩
      choose a hxa using hex
      refine ⟨⟨s, MSStructure.funMap f a⟩, ?_, ?_⟩
      · change FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) _
        rw [MSStructure.relMap_funGraph]
        exact ⟨a, fun i ↦ by rw [Fin.snoc_castSucc, hxa i], by rw [Fin.snoc_last]⟩
      · rintro y hy
        rw [MSStructure.relMap_funGraph] at hy
        rcases hy with ⟨b, hbx, hby⟩
        have hab : b = a := funext fun i ↦ by
          have hi := hbx i
          rw [Fin.snoc_castSucc, hxa i] at hi
          exact (eq_of_heq (Sigma.mk.inj hi).2).symm
        rw [Fin.snoc_last, hab] at hby
        exact hby

/-- Canonical round-trip multi-sorted `L`-isomorphism `RecoverSort L (Σ s, M s) ≃[L] M` for any
multi-sorted `L`-structure `M`. -/
noncomputable def MSStructure.recoverUnifyEquiv (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    @Equiv S L (RecoverSort L (Σ s, M s)) M
      (isSortTyped_unifySorts L M).recoverMSStructure _ :=
  let _ : L.MSStructure (RecoverSort L (Σ s, M s)) :=
    (isSortTyped_unifySorts L M).recoverMSStructure
  { toEquiv := fun s ↦
      { toFun := fun w ↦ w.property ▸ w.val.2
        invFun := fun a ↦ ⟨⟨s, a⟩, rfl⟩
        left_inv := fun ⟨⟨r, a⟩, hr⟩ ↦ by
          have hrs : r = s := hr
          subst hrs
          rfl
        right_inv := fun _ ↦ rfl }
    map_fun' := fun {n σ s} f x ↦ by
      have hf : @MSStructure.funMap S L (RecoverSort L (Σ r, M r))
          (isSortTyped_unifySorts L M).recoverMSStructure n σ s f x =
          ⟨⟨s, MSStructure.funMap f (fun i ↦ (x i).property ▸ (x i).val.2)⟩, rfl⟩ := by
        refine ((isSortTyped_unifySorts L M).recoverMSStructure_funMap_eq_iff f x _).mpr ?_
        rw [MSStructure.relMap_funGraph]
        have hxi : ∀ i : Fin n, ((x i).val : Σ r, M r) = ⟨σ i, (x i).property ▸ (x i).val.2⟩ := by
          intro i
          rcases x i with ⟨⟨r, m⟩, hr⟩
          have hrs : r = σ i := hr
          subst hrs
          rfl
        exact ⟨fun i ↦ (x i).property ▸ (x i).val.2, fun i ↦ by rw [Fin.snoc_castSucc]; exact hxi i,
          by rw [Fin.snoc_last]⟩
      rw [hf]
      rfl
    map_rel' := fun {k σ} R x ↦ by
      change (fun i ↦ (x i).property ▸ (x i).val.2) ∈ MSStructure.relMap R ↔ _
      rw [(isSortTyped_unifySorts L M).mem_recoverMSStructure_relMap, MSStructure.relMap_rel]
      have hx : ∀ i : Fin k, ((x i).val : Σ r, M r) = ⟨σ i, (x i).property ▸ (x i).val.2⟩ := by
        intro i
        rcases x i with ⟨⟨r, m⟩, hr⟩
        have hrs : r = σ i := hr
        subst hrs
        rfl
      refine ⟨fun h ↦ ⟨_, h, hx⟩, fun ⟨a, ha, hax⟩ ↦ ?_⟩
      have heq : (fun i ↦ (x i).property ▸ (x i).val.2) = a := funext fun i ↦ by
        have hi := (hx i).symm.trans (hax i)
        exact eq_of_heq (Sigma.mk.inj hi).2
      rwa [heq] }

/-- Forward evaluation of `MSStructure.recoverUnifyEquiv L M` on a recovered fiber element. -/
@[simp, grind =] lemma MSStructure.recoverUnifyEquiv_toEquiv_apply {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (s : S) (w : RecoverSort L (Σ r, M r) s) :
    (@Equiv.toEquiv S L _ M (isSortTyped_unifySorts L M).recoverMSStructure _
      (MSStructure.recoverUnifyEquiv L M) s) w = w.property ▸ w.val.2 := rfl

/-- Inverse evaluation of `MSStructure.recoverUnifyEquiv L M` on an element `a : M s`. -/
@[simp, grind =] lemma MSStructure.recoverUnifyEquiv_toEquiv_symm_apply {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (s : S) (a : M s) :
    ((@Equiv.toEquiv S L _ M (isSortTyped_unifySorts L M).recoverMSStructure _
      (MSStructure.recoverUnifyEquiv L M) s).symm a).val = ⟨s, a⟩ := rfl

/-- Canonical single-sorted model-recovery isomorphism `(Σ s, RecoverSort L W s) ≃[L.unifySorts] W`
sending `⟨s, ⟨w, hw⟩⟩` to `w`, valid over arbitrary (possibly infinite) sort sets `S` and arbitrary
(possibly empty) carriers `W`. -/
noncomputable def IsSortTyped.recoverUnifyEquiv {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] (hW : IsSortTyped L W) :
    @FirstOrder.Language.Equiv L.unifySorts (Σ s, RecoverSort L W s) W
      (@MSStructure.unifySorts S L (RecoverSort L W) hW.recoverMSStructure) _ :=
  let _ : L.MSStructure (RecoverSort L W) := hW.recoverMSStructure
  { toEquiv :=
      { toFun := fun p ↦ p.2.val
        invFun := fun w ↦ ⟨hW.sortOf w, ⟨w, hW.sortOf_spec w⟩⟩
        left_inv := fun ⟨s, ⟨w, hw⟩⟩ ↦ by
          have hs : s = hW.sortOf w := hW.eq_sortOf hw
          subst hs
          rfl
        right_inv := fun _ ↦ rfl }
    map_fun' := fun {_} f _ ↦ PEmpty.elim f
    map_rel' := fun {m} sym x ↦ by
      cases sym with
      | sortPred s =>
        rw [MSStructure.relMap_sortPred]
        rcases x0 : x 0 with ⟨r, ⟨w, hw⟩⟩
        have hcomp : ((fun p : Σ t, RecoverSort L W t ↦ p.2.val) ∘ x) = ![w] := by
          funext i
          rcases i with ⟨_ | k, hk⟩
          · change (x 0).2.val = w; rw [x0]
          · omega
        change FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) _ ↔ r = s
        rw [hcomp, hW.relMap_sortPred_iff, (hW.eq_sortOf hw).symm]
      | @rel k σ R =>
        rw [MSStructure.relMap_rel]
        refine ⟨fun hrel ↦ ?_, fun ⟨a, ha, hax⟩ ↦ ?_⟩
        · have htyp : ∀ i : Fin m,
              FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![(x i).2.val] :=
            fun i ↦ hW.2.1 R _ hrel i
          refine ⟨fun i ↦ ⟨(x i).2.val, htyp i⟩, hrel, fun i ↦ ?_⟩
          have hi := htyp i
          rcases x_i : x i with ⟨r, ⟨w, hw⟩⟩
          have hval : (x i).2.val = w := by rw [x_i]
          rw [hval] at hi
          have hr : r = σ i := (hW.eq_sortOf hw).trans (hW.eq_sortOf hi).symm
          subst hr
          exact congrArg (Sigma.mk (σ i)) (Subtype.ext hval.symm)
        · rw [hW.mem_recoverMSStructure_relMap] at ha
          have hcomp : ((fun p : Σ t, RecoverSort L W t ↦ p.2.val) ∘ x) = fun i ↦ (a i).val :=
            funext fun i ↦ by rw [Function.comp_apply, hax i]
          rwa [hcomp]
      | @funGraph n σ s f =>
        rw [MSStructure.relMap_funGraph]
        refine ⟨fun hfg ↦ ?_, fun ⟨a, hax, hay⟩ ↦ ?_⟩
        · have htyp := (hW.2.2 f).1 _ hfg
          let a : ∀ i : Fin n, RecoverSort L W (σ i) :=
            fun i ↦ ⟨(x i.castSucc).2.val, htyp.1 i⟩
          let y : RecoverSort L W s := ⟨(x (Fin.last n)).2.val, htyp.2⟩
          have hsnoc : Fin.snoc (fun i ↦ (a i).val) y.val =
              ((fun p : Σ t, RecoverSort L W t ↦ p.2.val) ∘ x) := by
            funext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp [y, Fin.snoc_last]
            · simp [a, Fin.snoc_castSucc]
          have hfun : @MSStructure.funMap S L (RecoverSort L W) hW.recoverMSStructure n σ s f a =
              y := by
            rw [hW.recoverMSStructure_funMap_eq_iff, hsnoc]
            exact hfg
          refine ⟨a, fun i ↦ ?_, ?_⟩
          · have hi := htyp.1 i
            dsimp only [Function.comp_apply] at hi
            rcases x_i : x i.castSucc with ⟨r, ⟨w, hw⟩⟩
            have hval : (x i.castSucc).2.val = w := by rw [x_i]
            rw [hval] at hi
            have hr : r = σ i := (hW.eq_sortOf hw).trans (hW.eq_sortOf hi).symm
            subst hr
            exact congrArg (Sigma.mk _) (Subtype.ext hval.symm)
          · rw [hfun]
            have hl := htyp.2
            dsimp only [Function.comp_apply] at hl
            rcases x_l : x (Fin.last n) with ⟨r, ⟨w, hw⟩⟩
            have hval : (x (Fin.last n)).2.val = w := by rw [x_l]
            rw [hval] at hl
            have hr : r = s := (hW.eq_sortOf hw).trans (hW.eq_sortOf hl).symm
            subst hr
            exact congrArg (Sigma.mk _) (Subtype.ext hval.symm)
        · have hsnoc : ((fun p : Σ t, RecoverSort L W t ↦ p.2.val) ∘ x) =
              Fin.snoc (fun i ↦ (a i).val)
                (@MSStructure.funMap S L
                    (RecoverSort L W) hW.recoverMSStructure n σ s f a).val := by
            funext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · rw [Function.comp_apply, hay, Fin.snoc_last]
            · rw [Function.comp_apply, hax i, Fin.snoc_castSucc]
          change FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) _
          rw [hsnoc]
          exact (hW.recoverMSStructure_funMap_eq_iff f a _).mp rfl }

/-- Forward evaluation of `hW.recoverUnifyEquiv` projects a recovered fiber pair to `W`. -/
@[grind =] lemma IsSortTyped.recoverUnifyEquiv_toEquiv_apply {L : MSLanguage.{u, v, w} S}
    {W : Type w₁} [L.unifySorts.Structure W] (hW : IsSortTyped L W)
    (s : S) (w : RecoverSort L W s) :
    (@FirstOrder.Language.Equiv.toEquiv L.unifySorts (Σ r, RecoverSort L W r) W
      (@MSStructure.unifySorts S L (RecoverSort L W) hW.recoverMSStructure) _
      hW.recoverUnifyEquiv) ⟨s, w⟩ = w.val := rfl

/-- Inverse evaluation of `hW.recoverUnifyEquiv` places `w : W` into its unique sort fiber
`hW.sortOf w`. -/
@[grind =] lemma IsSortTyped.recoverUnifyEquiv_toEquiv_symm_apply
    {L : MSLanguage.{u, v, w} S} {W : Type w₁} [L.unifySorts.Structure W] (hW : IsSortTyped L W)
    (w : W) :
    (@FirstOrder.Language.Equiv.toEquiv L.unifySorts (Σ r, RecoverSort L W r) W
      (@MSStructure.unifySorts S L (RecoverSort L W) hW.recoverMSStructure) _
      hW.recoverUnifyEquiv).symm w = ⟨hW.sortOf w, ⟨w, hW.sortOf_spec w⟩⟩ := rfl

/-- Sentence satisfaction equivalence under model recovery: for any sort-typed
`L.unifySorts`-structure `W` and `L`-sentence `σ`, the recovered structure `RecoverSort L W`
satisfies `σ` if and only if `W` satisfies `σ.unifySorts`. -/
theorem IsSortTyped.realize_recover_iff {L : MSLanguage.{u, v, w} S} {W : Type w₁}
    [L.unifySorts.Structure W] (hW : IsSortTyped L W) (σ : L.MSSentence) :
    @MSSentence.Realize S L (RecoverSort L W) hW.recoverMSStructure σ ↔ W ⊨ σ.unifySorts := by
  let _ : L.MSStructure (RecoverSort L W) := hW.recoverMSStructure
  exact (MSSentence.realize_unifySorts_iff σ).symm.trans
    (FirstOrder.Language.StrongHomClass.realize_sentence hW.recoverUnifyEquiv σ.unifySorts)

end FirstOrder.MSLanguage
