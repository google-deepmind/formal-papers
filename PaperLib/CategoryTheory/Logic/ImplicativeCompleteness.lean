module

public import PaperLib.CategoryTheory.Logic.TriposToTopos

/-!
# Miquel's Implicative Completeness Theorem for Set-Based Triposes

This module proves Miquel's completeness theorem for set-based triposes under standard Lean
axioms: every set-based tripos `P : CategoryTheory.SetTripos.{w, u}` over `Type u` is naturally
isomorphic as a first-order hyperdoctrine over `Type u` to the implicative tripos
`CategoryTheory.SetTripos.implicativeTripos A` associated with a canonical implicative algebra
`A : CategoryTheory.ImplicativeAlgebra.{u}` constructed on `OrderDual (Set P.genericCarrier)`.

## Main declarations

- `CategoryTheory.SetTripos.implicativeAlgebraOfTripos`,
  `CategoryTheory.SetTripos.implicativeAlgebraOfTripos_carrier`: canonical implicative algebra on
  `OrderDual (Set P.genericCarrier)` induced by the universal evaluation predicate of a set-based
  tripos `P`.
- `CategoryTheory.SetTripos.triposIsoImplicativeAlgebra`: natural hyperdoctrine isomorphism from
  `P.toHyperdoctrine` to `(implicativeTripos (implicativeAlgebraOfTripos P)).toHyperdoctrine`.
- `CategoryTheory.SetTripos.exists_implicativeTripos_iso`: Miquel's completeness theorem asserting
  that every set-based tripos over `Type u` is isomorphic to an implicative tripos.
- `CategoryTheory.SetTripos.isClassical_implicativeAlgebraOfTripos_iff`,
  `CategoryTheory.SetTripos.isClassical_implicativeAlgebra_implicativeTripos`,
  `CategoryTheory.SetTripos.powerSetTripos_implicative_bot_ne_top`,
  `CategoryTheory.SetTripos.isClassical_implicativeAlgebra_powerSetTripos`,
  `CategoryTheory.SetTripos.not_isClassical_implicativeAlgebra_fin3`,
  `CategoryTheory.SetTripos.exists_sup_compl_ne_top_implicative_fin3`: characterization of
  classicality of `implicativeAlgebraOfTripos P` by fiberwise Peirce's law, invariance under
  `implicativeTripos`, Boolean nontriviality on `powerSetTripos`, and non-Boolean separation on
  the three-element Heyting frame `Fin 3`.

## References

- A. Miquel (2020), *Implicative algebras: a new foundation for realizability and forcing*,
  Mathematical Structures in Computer Science 30(5), 458–510.
- J. M. E. Hyland, P. T. Johnstone, and A. M. Pitts (1980), *Tripos theory*, Mathematical
  Proceedings of the Cambridge Philosophical Society 88(2), 205–231.
* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe w u

namespace CategoryTheory

namespace SetTripos

section UniversalEvaluation

private def univEval (P : SetTripos.{w, u}) : P.fiber (Set P.genericCarrier) :=
  P.fa (fun p : {p : Set P.genericCarrier × P.genericCarrier // p.2 ∈ p.1} ↦ p.val.1)
    (P.subst (fun p ↦ p.val.2) P.genericPred)

private lemma fa_id (P : SetTripos.{w, u}) {X : Type u} (φ : P.fiber X) :
    P.fa id φ = φ := by
  refine le_antisymm ?_ ((P.le_fa_iff id φ φ).mpr (by rw [P.subst_id]))
  have h := (P.le_fa_iff id (P.fa id φ) φ).mp le_rfl
  rwa [P.subst_id] at h

private lemma fa_comp (P : SetTripos.{w, u}) {X Y Z : Type u}
    (f : X → Y) (g : Y → Z) (φ : P.fiber X) :
    P.fa (g ∘ f) φ = P.fa g (P.fa f φ) := by
  refine le_antisymm ?_ ?_
  · rw [P.le_fa_iff, P.le_fa_iff, ← P.subst_comp f g]
    exact (P.le_fa_iff (g ∘ f) _ φ).mp le_rfl
  · rw [P.le_fa_iff, P.subst_comp f g, ← P.le_fa_iff, ← P.le_fa_iff]

private lemma fa_comp_surjective (P : SetTripos.{w, u}) {E₁ E₂ B : Type u}
    (σ : E₁ → E₂) (hσ : Function.Surjective σ) (π₂ : E₂ → B) (φ : P.fiber E₂) :
    P.fa (π₂ ∘ σ) (P.subst σ φ) = P.fa π₂ φ := by
  refine le_antisymm ?_ ?_
  · rw [P.le_fa_iff]
    let s : E₂ → E₁ := fun y ↦ (hσ y).choose
    have hs : σ ∘ s = id := funext fun y ↦ (hσ y).choose_spec
    have hπ : (π₂ ∘ σ) ∘ s = π₂ := funext fun y ↦ congrArg π₂ (hσ y).choose_spec
    have hcounit : P.subst (π₂ ∘ σ) (P.fa (π₂ ∘ σ) (P.subst σ φ)) ≤ P.subst σ φ :=
      (P.le_fa_iff (π₂ ∘ σ) _ _).mp le_rfl
    have hsub := (P.subst s).monotone hcounit
    rwa [← P.subst_comp s (π₂ ∘ σ), hπ, ← P.subst_comp s σ, hs, P.subst_id] at hsub
  · rw [P.le_fa_iff, P.subst_comp σ π₂]
    exact (P.subst σ).monotone ((P.le_fa_iff π₂ _ φ).mp le_rfl)

private lemma subst_univEval (P : SetTripos.{w, u}) {X : Type u}
    (Φ : X → Set P.genericCarrier) :
    P.subst Φ (univEval P) =
      P.fa (fun p : {p : X × P.genericCarrier // p.2 ∈ Φ p.1} ↦ p.val.1)
        (P.subst (fun p ↦ p.val.2) P.genericPred) := by
  dsimp only [univEval]
  rw [P.subst_fa_of_types
    (fun p : {p : X × P.genericCarrier // p.2 ∈ Φ p.1} ↦ ⟨(Φ p.val.1, p.val.2), p.property⟩)
    (fun p ↦ p.val.1)
    (fun p : {p : Set P.genericCarrier × P.genericCarrier // p.2 ∈ p.1} ↦ p.val.1)
    Φ
    (fun _ ↦ rfl)
    (fun hg hf ↦ Subtype.ext (Prod.ext hf (congrArg (fun p ↦ p.val.2) hg)))
    (fun ⟨⟨S, q⟩, hq⟩ x hx ↦ ⟨⟨(x, q), hx ▸ hq⟩, Subtype.ext (Prod.ext hx.symm rfl), rfl⟩),
    ← P.subst_comp
      (fun p : {p : X × P.genericCarrier // p.2 ∈ Φ p.1} ↦ ⟨(Φ p.val.1, p.val.2), p.property⟩)
      (fun p : {p : Set P.genericCarrier × P.genericCarrier // p.2 ∈ p.1} ↦ p.val.2)]

private lemma subst_univEval_antitone (P : SetTripos.{w, u}) {X : Type u}
    {Φ₁ Φ₂ : X → Set P.genericCarrier} (h : ∀ x, Φ₂ x ⊆ Φ₁ x) :
    P.subst Φ₁ (univEval P) ≤ P.subst Φ₂ (univEval P) := by
  rw [subst_univEval P Φ₁, subst_univEval P Φ₂, P.le_fa_iff]
  let E₁ := {p : X × P.genericCarrier // p.2 ∈ Φ₁ p.1}
  let E₂ := {p : X × P.genericCarrier // p.2 ∈ Φ₂ p.1}
  let ι : E₂ → E₁ := fun p ↦ ⟨p.val, h p.val.1 p.property⟩
  have h1 : (fun p : E₂ ↦ p.val.1) = (fun p : E₁ ↦ p.val.1) ∘ ι := rfl
  have h2 : (fun p : E₂ ↦ p.val.2) = (fun p : E₁ ↦ p.val.2) ∘ ι := rfl
  rw [h1, h2, P.subst_comp ι (fun p : E₁ ↦ p.val.1), P.subst_comp ι (fun p : E₁ ↦ p.val.2)]
  exact (P.subst ι).monotone
    ((P.le_fa_iff (fun p : E₁ ↦ p.val.1) _ (P.subst
        (fun p : E₁ ↦ p.val.2) P.genericPred)).mp le_rfl)

private lemma subst_singleton_univEval (P : SetTripos.{w, u}) :
    P.subst (fun q : P.genericCarrier ↦ ({q} : Set P.genericCarrier)) (univEval P) =
      P.genericPred := by
  rw [subst_univEval]
  let E₂ := {p : P.genericCarrier × P.genericCarrier // p.2 ∈ ({p.1} : Set P.genericCarrier)}
  let δ : P.genericCarrier → E₂ := fun q ↦ ⟨(q, q), Set.mem_singleton q⟩
  have hδ : Function.Surjective δ := fun p ↦
    ⟨p.val.1, Subtype.ext (Prod.ext rfl (Set.mem_singleton_iff.mp p.property).symm)⟩
  rw [← fa_comp_surjective P δ hδ (fun p : E₂ ↦ p.val.1)
    (P.subst (fun p : E₂ ↦ p.val.2) P.genericPred),
    ← P.subst_comp δ (fun p : E₂ ↦ p.val.2)]
  change P.fa id (P.subst id P.genericPred) = P.genericPred
  rw [P.subst_id, fa_id]

private lemma subst_iUnion_univEval (P : SetTripos.{w, u}) {X I : Type u}
    (Ψ : X → I → Set P.genericCarrier) :
    P.subst (fun x : X ↦ ⋃ i : I, Ψ x i) (univEval P) =
      P.fa (_root_.Prod.fst : X × I → X)
        (P.subst (fun p : X × I ↦ Ψ p.1 p.2) (univEval P)) := by
  let E₁ := {t : (X × I) × P.genericCarrier // t.2 ∈ Ψ t.1.1 t.1.2}
  let E₂ := {u : X × P.genericCarrier // u.2 ∈ ⋃ i : I, Ψ u.1 i}
  rw [subst_univEval P (fun x ↦ ⋃ i : I, Ψ x i),
    subst_univEval P (fun p : X × I ↦ Ψ p.1 p.2),
    ← fa_comp P (fun t : E₁ ↦ t.val.1) (_root_.Prod.fst : X × I → X)]
  let σ : E₁ → E₂ := fun t ↦ ⟨(t.val.1.1, t.val.2), Set.mem_iUnion.mpr ⟨t.val.1.2, t.property⟩⟩
  have hσ : Function.Surjective σ := fun u ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp u.property
    exact ⟨⟨((u.val.1, i), u.val.2), hi⟩, Subtype.ext rfl⟩
  have hval : (fun t : E₁ ↦ t.val.2) = (fun u : E₂ ↦ u.val.2) ∘ σ := rfl
  have hπ : (_root_.Prod.fst : X × I → X) ∘ (fun t : E₁ ↦ t.val.1) =
      (fun u : E₂ ↦ u.val.1) ∘ σ := rfl
  change P.fa (fun u : E₂ ↦ u.val.1) (P.subst (fun u : E₂ ↦ u.val.2) P.genericPred) =
    P.fa ((_root_.Prod.fst : X × I → X) ∘ (fun t : E₁ ↦ t.val.1))
      (P.subst (fun t : E₁ ↦ t.val.2) P.genericPred)
  rw [hval, hπ, P.subst_comp σ (fun u : E₂ ↦ u.val.2), fa_comp_surjective P σ hσ]

end UniversalEvaluation

section ImplicationConstruction

private def impPred (P : SetTripos.{w, u}) :
    P.fiber (Set P.genericCarrier × P.genericCarrier) :=
  P.subst _root_.Prod.fst (univEval P) ⇨ P.subst _root_.Prod.snd P.genericPred

private noncomputable def impClassifier (P : SetTripos.{w, u}) :
    Set P.genericCarrier × P.genericCarrier → P.genericCarrier :=
  (P.classifies (impPred P)).choose

private lemma subst_impClassifier (P : SetTripos.{w, u}) :
    P.subst (impClassifier P) P.genericPred = impPred P :=
  (P.classifies (impPred P)).choose_spec

private def impStep (P : SetTripos.{w, u}) (a : Set P.genericCarrier)
    (q : P.genericCarrier) : Set P.genericCarrier :=
  {r : P.genericCarrier | ∃ a' : Set P.genericCarrier, a ⊆ a' ∧ impClassifier P (a', q) = r}

private lemma impStep_antitone (P : SetTripos.{w, u}) {a₁ a₂ : Set P.genericCarrier}
    (h : a₂ ⊆ a₁) (q : P.genericCarrier) :
    impStep P a₁ q ⊆ impStep P a₂ q :=
  fun _ ⟨a', ha', hr⟩ ↦ ⟨a', h.trans ha', hr⟩

private lemma himp_antitone_left {H : Type*} [HeytingAlgebra H] {x₁ x₂ y : H}
    (h : x₂ ≤ x₁) : x₁ ⇨ y ≤ x₂ ⇨ y :=
  le_himp_iff.mpr ((inf_le_inf_left (x₁ ⇨ y) h).trans himp_inf_le)

private lemma subst_impStep_univEval (P : SetTripos.{w, u}) :
    P.subst (fun p : Set P.genericCarrier × P.genericCarrier ↦ impStep P p.1 p.2) (univEval P) =
      impPred P := by
  rw [subst_univEval]
  let B := Set P.genericCarrier × P.genericCarrier
  let E := {t : B × P.genericCarrier // t.2 ∈ impStep P t.1.1 t.1.2}
  let π₁ : E → B := fun t ↦ t.val.1
  let π₂ : E → P.genericCarrier := fun t ↦ t.val.2
  change P.fa π₁ (P.subst π₂ P.genericPred) = impPred P
  refine le_antisymm ?_ ?_
  · let s : B → E := fun p ↦ ⟨(p, impClassifier P p), ⟨p.1, Set.Subset.rfl, rfl⟩⟩
    have hcounit : P.subst π₁ (P.fa π₁ (P.subst π₂ P.genericPred)) ≤ P.subst π₂ P.genericPred :=
      (P.le_fa_iff π₁ _ _).mp le_rfl
    have hsub := (P.subst s).monotone hcounit
    have hπ₁ : π₁ ∘ s = id := rfl
    have hπ₂ : π₂ ∘ s = impClassifier P := rfl
    rwa [← P.subst_comp s π₁, hπ₁, P.subst_id, ← P.subst_comp s π₂, hπ₂,
      subst_impClassifier] at hsub
  · rw [P.le_fa_iff]
    let α' : E → Set P.genericCarrier := fun t ↦ t.property.choose
    have hsub : ∀ t : E, t.val.1.1 ⊆ α' t := fun t ↦ t.property.choose_spec.1
    let g : E → B := fun t ↦ (α' t, t.val.1.2)
    have hχ : π₂ = impClassifier P ∘ g := funext fun t ↦ t.property.choose_spec.2.symm
    rw [hχ, P.subst_comp g (impClassifier P), subst_impClassifier]
    dsimp only [impPred]
    rw [P.subst_himp, P.subst_himp,
      ← P.subst_comp π₁ _root_.Prod.fst, ← P.subst_comp π₁ _root_.Prod.snd,
      ← P.subst_comp g _root_.Prod.fst, ← P.subst_comp g _root_.Prod.snd]
    exact himp_antitone_left (subst_univEval_antitone P hsub)

private def impSet (P : SetTripos.{w, u}) (a b : Set P.genericCarrier) :
    Set P.genericCarrier :=
  ⋃ q ∈ b, impStep P a q

private lemma subst_impSet_univEval (P : SetTripos.{w, u}) :
    P.subst (fun p : Set P.genericCarrier × Set P.genericCarrier ↦ impSet P p.1 p.2)
        (univEval P) =
      P.subst _root_.Prod.fst (univEval P) ⇨ P.subst _root_.Prod.snd (univEval P) := by
  let B := Set P.genericCarrier × Set P.genericCarrier
  let EB := {t : B × P.genericCarrier // t.2 ∈ t.1.2}
  let πB : EB → B := fun t ↦ t.val.1
  let valB : EB → P.genericCarrier := fun t ↦ t.val.2
  let E₁ := {w : EB × P.genericCarrier // w.2 ∈ impStep P w.1.val.1.1 w.1.val.2}
  let π₁ : E₁ → EB := fun w ↦ w.val.1
  let val₁ : E₁ → P.genericCarrier := fun w ↦ w.val.2
  let E₂ := {u : B × P.genericCarrier // u.2 ∈ impSet P u.1.1 u.1.2}
  let π₂ : E₂ → B := fun u ↦ u.val.1
  let val₂ : E₂ → P.genericCarrier := fun u ↦ u.val.2
  have hiff : ∀ θ : P.fiber B,
      θ ≤ P.subst _root_.Prod.fst (univEval P) ⇨ P.subst _root_.Prod.snd (univEval P) ↔
        θ ≤ P.fa (πB ∘ π₁) (P.subst val₁ P.genericPred) := by
    intro θ
    rw [le_himp_iff, subst_univEval P (_root_.Prod.snd : B → Set P.genericCarrier)]
    change θ ⊓ P.subst _root_.Prod.fst (univEval P) ≤ P.fa πB (P.subst valB P.genericPred) ↔ _
    rw [P.le_fa_iff, P.subst_inf, ← P.subst_comp πB _root_.Prod.fst, ← le_himp_iff]
    let g : EB → Set P.genericCarrier × P.genericCarrier := fun t ↦ (t.val.1.1, t.val.2)
    have hg : P.subst (_root_.Prod.fst ∘ πB) (univEval P) ⇨ P.subst valB P.genericPred =
        P.subst g (impPred P) := by
      dsimp only [impPred]
      rw [P.subst_himp, ← P.subst_comp g _root_.Prod.fst, ← P.subst_comp g _root_.Prod.snd]
    rw [hg, ← subst_impStep_univEval,
      ← P.subst_comp g (fun p : Set P.genericCarrier × P.genericCarrier ↦ impStep P p.1 p.2),
      subst_univEval P (fun t : EB ↦ impStep P t.val.1.1 t.val.2)]
    change P.subst πB θ ≤ P.fa π₁ (P.subst val₁ P.genericPred) ↔ _
    rw [← P.le_fa_iff, fa_comp P π₁ πB]
  let σ : E₁ → E₂ := fun w ↦
    ⟨(w.val.1.val.1, w.val.2), Set.mem_iUnion₂.mpr ⟨w.val.1.val.2, w.val.1.property, w.property⟩⟩
  have hσ : Function.Surjective σ := fun u ↦ by
    obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp u.property
    exact ⟨⟨(⟨(u.val.1, q), hq⟩, u.val.2), hr⟩, Subtype.ext rfl⟩
  have hbridge : P.fa (πB ∘ π₁) (P.subst val₁ P.genericPred) =
      P.subst (fun p : B ↦ impSet P p.1 p.2) (univEval P) := by
    rw [subst_univEval P (fun p : B ↦ impSet P p.1 p.2)]
    change P.fa (πB ∘ π₁) (P.subst val₁ P.genericPred) = P.fa π₂ (P.subst val₂ P.genericPred)
    have hval : val₁ = val₂ ∘ σ := rfl
    have hπ : πB ∘ π₁ = π₂ ∘ σ := rfl
    rw [hval, hπ, P.subst_comp σ val₂, fa_comp_surjective P σ hσ]
  refine le_antisymm ?_ ?_
  · exact ((hiff _).mpr (by rw [hbridge])).trans le_rfl
  · rw [← hbridge]
    exact (hiff _).mp le_rfl

private noncomputable def impDual (P : SetTripos.{w, u})
    (a b : OrderDual (Set P.genericCarrier)) : OrderDual (Set P.genericCarrier) :=
  OrderDual.toDual (impSet P (OrderDual.ofDual a) (OrderDual.ofDual b))

private lemma ofDual_sInf_eq_biUnion {α : Type u} (S : Set (OrderDual (Set α))) :
    OrderDual.ofDual (sInf S) = ⋃ b ∈ S, OrderDual.ofDual b := by
  refine Set.Subset.antisymm ?_ ?_
  · have hle : OrderDual.toDual (⋃ b ∈ S, OrderDual.ofDual b) ≤ sInf S :=
      le_sInf fun b hb ↦ show OrderDual.ofDual b ⊆ ⋃ x ∈ S, OrderDual.ofDual x from
        Set.subset_biUnion_of_mem hb
    exact hle
  · refine Set.iUnion₂_subset fun b hb ↦ ?_
    exact sInf_le hb

private lemma ofDual_iInf_eq_iUnion {α : Type u} {ι : Sort*}
    (f : ι → OrderDual (Set α)) :
    OrderDual.ofDual (⨅ i, f i) = ⋃ i, OrderDual.ofDual (f i) := by
  refine Set.Subset.antisymm ?_ ?_
  · have hle : OrderDual.toDual (⋃ i, OrderDual.ofDual (f i)) ≤ ⨅ i, f i :=
      le_iInf fun i ↦ show OrderDual.ofDual (f i) ⊆ ⋃ j, OrderDual.ofDual (f j) from
        Set.subset_iUnion (fun j ↦ OrderDual.ofDual (f j)) i
    exact hle
  · refine Set.iUnion_subset fun i ↦ ?_
    exact iInf_le f i

private lemma subst_impDual_univEval (P : SetTripos.{w, u}) {X : Type u}
    (Φ Ψ : X → OrderDual (Set P.genericCarrier)) :
    P.subst (fun x : X ↦ OrderDual.ofDual (impDual P (Φ x) (Ψ x))) (univEval P) =
      P.subst (fun x ↦ OrderDual.ofDual (Φ x)) (univEval P) ⇨
        P.subst (fun x ↦ OrderDual.ofDual (Ψ x)) (univEval P) := by
  let g : X → Set P.genericCarrier × Set P.genericCarrier :=
    fun x ↦ (OrderDual.ofDual (Φ x), OrderDual.ofDual (Ψ x))
  have hcomp : (fun x : X ↦ OrderDual.ofDual (impDual P (Φ x) (Ψ x))) =
      (fun p : Set P.genericCarrier × Set P.genericCarrier ↦ impSet P p.1 p.2) ∘ g := rfl
  rw [hcomp,
    P.subst_comp g (fun p : Set P.genericCarrier × Set P.genericCarrier ↦ impSet P p.1 p.2),
    subst_impSet_univEval, P.subst_himp,
    ← P.subst_comp g _root_.Prod.fst, ← P.subst_comp g _root_.Prod.snd]

private lemma subst_iInf_univEval (P : SetTripos.{w, u}) {X I : Type u}
    (Ψ : X → I → OrderDual (Set P.genericCarrier)) :
    P.subst (fun x : X ↦ OrderDual.ofDual (⨅ i : I, Ψ x i)) (univEval P) =
      P.fa (_root_.Prod.fst : X × I → X)
        (P.subst (fun p : X × I ↦ OrderDual.ofDual (Ψ p.1 p.2)) (univEval P)) := by
  have hfun : (fun x : X ↦ OrderDual.ofDual (⨅ i : I, Ψ x i)) =
      (fun x : X ↦ ⋃ i : I, OrderDual.ofDual (Ψ x i)) :=
    funext fun x ↦ ofDual_iInf_eq_iUnion (Ψ x)
  rw [hfun, subst_iUnion_univEval]

private def separatorSet (P : SetTripos.{w, u}) : Set (OrderDual (Set P.genericCarrier)) :=
  {a | ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦ OrderDual.ofDual a) (univEval P)}

private lemma top_le_fa_iff (P : SetTripos.{w, u}) {X Y : Type u}
    (f : X → Y) (φ : P.fiber X) :
    ⊤ ≤ P.fa f φ ↔ ⊤ ≤ φ := by
  rw [P.le_fa_iff, P.subst_top]

private lemma top_le_sComb_heyting {H : Type*} [HeytingAlgebra H] (x y z : H) :
    ⊤ ≤ (x ⇨ y ⇨ z) ⇨ (x ⇨ y) ⇨ x ⇨ z := by
  rw [le_himp_iff, le_himp_iff, le_himp_iff]
  let w := ⊤ ⊓ (x ⇨ y ⇨ z) ⊓ (x ⇨ y) ⊓ x
  have hx : w ≤ x := inf_le_right
  have hxy : w ≤ x ⇨ y := inf_le_left.trans inf_le_right
  have hxyz : w ≤ x ⇨ y ⇨ z := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hy : w ≤ y := (le_inf le_rfl hx).trans (le_himp_iff.mp hxy)
  have hyz : w ≤ y ⇨ z := (le_inf le_rfl hx).trans (le_himp_iff.mp hxyz)
  exact (le_inf le_rfl hy).trans (le_himp_iff.mp hyz)

private noncomputable def rawImplicativeAlgebra (P : SetTripos.{w, u}) :
    ImplicativeAlgebra.{u} where
  carrier := OrderDual (Set P.genericCarrier)
  imp := impDual P
  imp_antitone_left {a₁ a₂ b} h :=
    Set.iUnion₂_mono fun q _ ↦ impStep_antitone P h q
  imp_monotone_right {a b₁ b₂} h :=
    Set.biUnion_subset_biUnion_left h
  imp_sInf a S := by
    apply OrderDual.ofDual.injective
    change impSet P (OrderDual.ofDual a) (OrderDual.ofDual (sInf S)) =
      OrderDual.ofDual (sInf (impDual P a '' S))
    rw [ofDual_sInf_eq_biUnion S, ofDual_sInf_eq_biUnion (impDual P a '' S)]
    ext r
    constructor
    · intro hr
      obtain ⟨q, hqS, hrq⟩ := Set.mem_iUnion₂.mp hr
      obtain ⟨b, hbS, hqb⟩ := Set.mem_iUnion₂.mp hqS
      exact Set.mem_iUnion₂.mpr
        ⟨impDual P a b, ⟨b, hbS, rfl⟩, Set.mem_iUnion₂.mpr ⟨q, hqb, hrq⟩⟩
    · intro hr
      obtain ⟨_, ⟨b, hbS, rfl⟩, hrb⟩ := Set.mem_iUnion₂.mp hr
      obtain ⟨q, hqb, hrq⟩ := Set.mem_iUnion₂.mp hrb
      exact Set.mem_iUnion₂.mpr ⟨q, Set.mem_iUnion₂.mpr ⟨b, hbS, hqb⟩, hrq⟩
  separator := separatorSet P
  separator_upper {a b} ha hab :=
    ha.trans (subst_univEval_antitone P fun _ ↦ hab)
  separator_mp {a b} ha himp := by
    change ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦ OrderDual.ofDual a) (univEval P) at ha
    change ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦ OrderDual.ofDual (impDual P a b))
      (univEval P) at himp
    change ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦ OrderDual.ofDual b) (univEval P)
    rw [subst_impDual_univEval P (fun _ ↦ a) (fun _ ↦ b), le_himp_iff, top_inf_eq] at himp
    exact ha.trans himp
  kComb_mem := by
    let D := OrderDual (Set P.genericCarrier)
    change ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦
      OrderDual.ofDual (⨅ a : D, ⨅ b : D, impDual P a (impDual P b a))) (univEval P)
    rw [subst_iInf_univEval P (fun _ : PUnit.{u + 1} ↦ fun a : D ↦
        ⨅ b : D, impDual P a (impDual P b a)),
      top_le_fa_iff,
      subst_iInf_univEval P (fun p : PUnit.{u + 1} × D ↦ fun b : D ↦
        impDual P p.2 (impDual P b p.2)),
      top_le_fa_iff,
      subst_impDual_univEval P
        (fun p : (PUnit.{u + 1} × D) × D ↦ p.1.2)
        (fun p : (PUnit.{u + 1} × D) × D ↦ impDual P p.2 p.1.2),
      subst_impDual_univEval P
        (fun p : (PUnit.{u + 1} × D) × D ↦ p.2)
        (fun p : (PUnit.{u + 1} × D) × D ↦ p.1.2),
      le_himp_iff, le_himp_iff]
    exact inf_le_left.trans inf_le_right
  sComb_mem := by
    let D := OrderDual (Set P.genericCarrier)
    change ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦ OrderDual.ofDual
      (⨅ a : D, ⨅ b : D, ⨅ c : D,
        impDual P (impDual P a (impDual P b c)) (impDual P (impDual P a b) (impDual P a c))))
      (univEval P)
    rw [subst_iInf_univEval P (fun _ : PUnit.{u + 1} ↦ fun a : D ↦
        ⨅ b : D, ⨅ c : D,
          impDual P (impDual P a (impDual P b c)) (impDual P (impDual P a b) (impDual P a c))),
      top_le_fa_iff,
      subst_iInf_univEval P (fun p : PUnit.{u + 1} × D ↦ fun b : D ↦
        ⨅ c : D,
          impDual P (impDual P p.2 (impDual P b c))
            (impDual P (impDual P p.2 b) (impDual P p.2 c))),
      top_le_fa_iff,
      subst_iInf_univEval P (fun p : (PUnit.{u + 1} × D) × D ↦ fun c : D ↦
        impDual P (impDual P p.1.2 (impDual P p.2 c))
          (impDual P (impDual P p.1.2 p.2) (impDual P p.1.2 c))),
      top_le_fa_iff]
    let T := ((PUnit.{u + 1} × D) × D) × D
    rw [subst_impDual_univEval P
        (fun t : T ↦ impDual P t.1.1.2 (impDual P t.1.2 t.2))
        (fun t : T ↦ impDual P (impDual P t.1.1.2 t.1.2) (impDual P t.1.1.2 t.2)),
      subst_impDual_univEval P
        (fun t : T ↦ t.1.1.2) (fun t : T ↦ impDual P t.1.2 t.2),
      subst_impDual_univEval P (fun t : T ↦ t.1.2) (fun t : T ↦ t.2),
      subst_impDual_univEval P
        (fun t : T ↦ impDual P t.1.1.2 t.1.2) (fun t : T ↦ impDual P t.1.1.2 t.2),
      subst_impDual_univEval P (fun t : T ↦ t.1.1.2) (fun t : T ↦ t.1.2),
      subst_impDual_univEval P (fun t : T ↦ t.1.1.2) (fun t : T ↦ t.2)]
    exact top_le_sComb_heyting _ _ _

/-- The canonical implicative algebra `ImplicativeAlgebra.{u}` associated with a set-based tripos
`P : SetTripos.{w, u}`, constructed on the complete lattice `OrderDual (Set P.genericCarrier)` via
the universal evaluation predicate of `P`. -/
noncomputable def implicativeAlgebraOfTripos (P : SetTripos.{w, u}) :
    ImplicativeAlgebra.{u} :=
  rawImplicativeAlgebra P

/-- The underlying carrier of `implicativeAlgebraOfTripos P` is
`OrderDual (Set P.genericCarrier)`. -/
lemma implicativeAlgebraOfTripos_carrier (P : SetTripos.{w, u}) :
    (implicativeAlgebraOfTripos P).carrier = OrderDual (Set P.genericCarrier) := by
  unfold implicativeAlgebraOfTripos rawImplicativeAlgebra
  rfl

end ImplicationConstruction

section CompletenessIso

private def rawToSet {P : SetTripos.{w, u}} (a : rawImplicativeAlgebra P) :
    Set P.genericCarrier :=
  OrderDual.ofDual (α := Set P.genericCarrier) a

private def setToRaw {P : SetTripos.{w, u}} (s : Set P.genericCarrier) :
    rawImplicativeAlgebra P :=
  OrderDual.toDual s

private lemma top_le_subst_snd_punit_iff (P : SetTripos.{w, u}) {X : Type u}
    (θ : P.fiber X) :
    ⊤ ≤ P.subst (_root_.Prod.snd : PUnit.{u + 1} × X → X) θ ↔ ⊤ ≤ θ := by
  constructor
  · intro h
    let s : X → PUnit.{u + 1} × X := fun x ↦ (PUnit.unit, x)
    have hsub := (P.subst s).monotone h
    have hs : (_root_.Prod.snd : PUnit.{u + 1} × X → X) ∘ s = id := rfl
    rwa [P.subst_top, ← P.subst_comp s (_root_.Prod.snd : PUnit.{u + 1} × X → X), hs,
      P.subst_id] at hsub
  · intro h
    rw [← P.subst_top (_root_.Prod.snd : PUnit.{u + 1} × X → X)]
    exact (P.subst _).monotone h

private lemma entails_rawImplicativeAlgebra_iff (P : SetTripos.{w, u}) {X : Type u}
    (Φ Ψ : X → rawImplicativeAlgebra P) :
    (rawImplicativeAlgebra P).entails Φ Ψ ↔
      P.subst (fun x ↦ rawToSet (Φ x)) (univEval P) ≤
        P.subst (fun x ↦ rawToSet (Ψ x)) (univEval P) := by
  rw [(rawImplicativeAlgebra P).entails_def]
  let Φ' : X → OrderDual (Set P.genericCarrier) := Φ
  let Ψ' : X → OrderDual (Set P.genericCarrier) := Ψ
  change ⊤ ≤ P.subst (fun _ : PUnit.{u + 1} ↦
    OrderDual.ofDual (⨅ x : X, impDual P (Φ' x) (Ψ' x))) (univEval P) ↔
      P.subst (fun x ↦ OrderDual.ofDual (Φ' x)) (univEval P) ≤
        P.subst (fun x ↦ OrderDual.ofDual (Ψ' x)) (univEval P)
  rw [subst_iInf_univEval P (fun _ : PUnit.{u + 1} ↦ fun x : X ↦ impDual P (Φ' x) (Ψ' x)),
    top_le_fa_iff]
  have hcomp : (fun p : PUnit.{u + 1} × X ↦ OrderDual.ofDual (impDual P (Φ' p.2) (Ψ' p.2))) =
      (fun x : X ↦ OrderDual.ofDual (impDual P (Φ' x) (Ψ' x))) ∘
        (_root_.Prod.snd : PUnit.{u + 1} × X → X) := rfl
  rw [hcomp,
    P.subst_comp (_root_.Prod.snd : PUnit.{u + 1} × X → X)
      (fun x : X ↦ OrderDual.ofDual (impDual P (Φ' x) (Ψ' x))),
    top_le_subst_snd_punit_iff,
    subst_impDual_univEval P Φ' Ψ', le_himp_iff, top_inf_eq]

private noncomputable def evalFiberOrderIso (P : SetTripos.{w, u}) (X : Type u) :
    (implicativeTripos (rawImplicativeAlgebra P)).fiber X ≃o P.fiber X where
  toFun := _root_.Quotient.lift
    (fun Φ : X → rawImplicativeAlgebra P ↦ P.subst (fun x ↦ rawToSet (Φ x)) (univEval P))
    (fun Φ Ψ h ↦ by
      have heq := ((rawImplicativeAlgebra P).equiv_def Φ Ψ).mp
        (((rawImplicativeAlgebra P).equivSetoid_r_iff Φ Ψ).mp h)
      exact le_antisymm
        ((entails_rawImplicativeAlgebra_iff P Φ Ψ).mp heq.1)
        ((entails_rawImplicativeAlgebra_iff P Ψ Φ).mp heq.2))
  invFun φ :=
    _root_.Quotient.mk ((rawImplicativeAlgebra P).equivSetoid X)
      (fun x ↦ setToRaw ({(P.classifies φ).choose x} : Set P.genericCarrier))
  left_inv := _root_.Quotient.ind fun Φ ↦ by
    let φ := P.subst (fun x ↦ rawToSet (Φ x)) (univEval P)
    let Ψ : X → rawImplicativeAlgebra P :=
      fun x ↦ setToRaw ({(P.classifies φ).choose x} : Set P.genericCarrier)
    have hΨ : P.subst (fun x ↦ rawToSet (Ψ x)) (univEval P) = φ := by
      have hsing : (fun x : X ↦ rawToSet (Ψ x)) =
          (fun q : P.genericCarrier ↦ ({q} : Set P.genericCarrier)) ∘
            (P.classifies φ).choose := rfl
      rw [hsing,
        P.subst_comp (P.classifies φ).choose
          (fun q : P.genericCarrier ↦ ({q} : Set P.genericCarrier)),
        subst_singleton_univEval, (P.classifies φ).choose_spec]
    exact _root_.Quotient.sound
      (((rawImplicativeAlgebra P).equivSetoid_r_iff Ψ Φ).mpr
        (((rawImplicativeAlgebra P).equiv_def Ψ Φ).mpr
          ⟨(entails_rawImplicativeAlgebra_iff P Ψ Φ).mpr (by rw [hΨ]),
           (entails_rawImplicativeAlgebra_iff P Φ Ψ).mpr (by rw [hΨ])⟩))
  right_inv φ := by
    change P.subst
      ((fun q : P.genericCarrier ↦ ({q} : Set P.genericCarrier)) ∘
        (P.classifies φ).choose) (univEval P) = φ
    rw [P.subst_comp (P.classifies φ).choose
        (fun q : P.genericCarrier ↦ ({q} : Set P.genericCarrier)),
      subst_singleton_univEval, (P.classifies φ).choose_spec]
  map_rel_iff' := @fun q₁ q₂ ↦
    _root_.Quotient.inductionOn₂ q₁ q₂ fun Φ Ψ ↦
      (entails_rawImplicativeAlgebra_iff P Φ Ψ).symm.trans
        ((rawImplicativeAlgebra P).quotient_mk_le_iff Φ Ψ).symm

private noncomputable def triposIsoFromRaw (P : SetTripos.{w, u}) :
    TriposIso (implicativeTripos (rawImplicativeAlgebra P)).toHyperdoctrine
      P.toHyperdoctrine where
  fiberIso := evalFiberOrderIso P
  reindex_natural {X Y} f := _root_.Quotient.ind fun Ψ ↦ by
    rw [implicativeTripos_reindex_mk]
    change P.subst ((fun y : Y ↦ rawToSet (Ψ y)) ∘ (f : X → Y)) (univEval P) =
      P.reindex f (P.subst (fun y : Y ↦ rawToSet (Ψ y)) (univEval P))
    rw [P.subst_comp (f : X → Y) (fun y : Y ↦ rawToSet (Ψ y))]
    rfl

/-- Natural hyperdoctrine isomorphism between any set-based tripos `P : SetTripos.{w, u}` and the
implicative tripos of its canonical implicative algebra `implicativeAlgebraOfTripos P`. -/
noncomputable def triposIsoImplicativeAlgebra (P : SetTripos.{w, u}) :
    TriposIso P.toHyperdoctrine
      (implicativeTripos (implicativeAlgebraOfTripos P)).toHyperdoctrine := by
  unfold implicativeAlgebraOfTripos
  exact (triposIsoFromRaw P).symm

/-- **Miquel's Completeness Theorem**: every set-based tripos `P : SetTripos.{w, u}` over `Type u`
is isomorphic as a hyperdoctrine over `Type u` to `implicativeTripos A` for some implicative
algebra `A : ImplicativeAlgebra.{u}`. -/
theorem exists_implicativeTripos_iso (P : SetTripos.{w, u}) :
    ∃ A : ImplicativeAlgebra.{u},
      Nonempty (TriposIso P.toHyperdoctrine (implicativeTripos A).toHyperdoctrine) :=
  ⟨implicativeAlgebraOfTripos P, ⟨triposIsoImplicativeAlgebra P⟩⟩

end CompletenessIso

section ClassicalityAndSeparation

private lemma orderIso_map_himp {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (e : H₁ ≃o H₂) (a b : H₁) :
    e (a ⇨ b) = e a ⇨ e b := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← OrderIso.map_inf]
    exact e.monotone himp_inf_le
  · rw [← e.symm_apply_le, le_himp_iff, ← e.le_iff_le,
      OrderIso.map_inf, OrderIso.apply_symm_apply]
    exact himp_inf_le

private lemma orderIso_map_compl {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (e : H₁ ≃o H₂) (a : H₁) :
    e aᶜ = (e a)ᶜ := by
  rw [← himp_bot, ← himp_bot, orderIso_map_himp, OrderIso.map_bot]

private lemma implicativeTripos_peirce_iff (A : ImplicativeAlgebra.{u}) :
    A.IsClassical ↔
      ∀ (X : Type u) (φ ψ : (implicativeTripos A).fiber X), (φ ⇨ ψ) ⇨ φ ≤ φ := by
  rw [A.isClassical_def]
  constructor
  · intro hC X φ ψ
    refine _root_.Quotient.inductionOn₂ φ ψ fun Φ Ψ ↦ ?_
    change A.entails (fun x ↦ A.imp (A.imp (Φ x) (Ψ x)) (Φ x)) Φ
    rw [A.entails_def]
    exact A.separator_upper hC (le_iInf fun x ↦ (iInf_le _ (Φ x)).trans (iInf_le _ (Ψ x)))
  · intro hP
    have hprod := hP (A × A)
      (_root_.Quotient.mk (A.equivSetoid (A × A)) _root_.Prod.fst)
      (_root_.Quotient.mk (A.equivSetoid (A × A)) _root_.Prod.snd)
    change A.entails (fun p : A × A ↦ A.imp (A.imp p.1 p.2) p.1) _root_.Prod.fst at hprod
    rw [A.entails_def] at hprod
    exact A.separator_upper hprod
      (le_iInf fun a ↦ le_iInf fun b ↦ iInf_le _ (a, b))

/-- The canonical implicative algebra `implicativeAlgebraOfTripos P` of a set-based tripos `P` is
classical if and only if every fiber `P.fiber X` satisfies Peirce's law `(φ ⇨ ψ) ⇨ φ ≤ φ`. -/
theorem isClassical_implicativeAlgebraOfTripos_iff (P : SetTripos.{w, u}) :
    (implicativeAlgebraOfTripos P).IsClassical ↔
      ∀ (X : Type u) (φ ψ : P.fiber X), (φ ⇨ ψ) ⇨ φ ≤ φ := by
  rw [implicativeTripos_peirce_iff]
  let e := triposIsoImplicativeAlgebra P
  constructor
  · intro h X φ ψ
    have hq := h X (e.fiberIso X φ) (e.fiberIso X ψ)
    rw [← orderIso_map_himp, ← orderIso_map_himp, (e.fiberIso X).le_iff_le] at hq
    exact hq
  · intro h X q₁ q₂
    have hp := h X ((e.fiberIso X).symm q₁) ((e.fiberIso X).symm q₂)
    rw [← (e.fiberIso X).le_iff_le, orderIso_map_himp, orderIso_map_himp,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hp
    exact hp

/-- Reconstructing an implicative algebra from `implicativeTripos A` preserves classicality:
`(implicativeAlgebraOfTripos (implicativeTripos A)).IsClassical ↔ A.IsClassical`. -/
theorem isClassical_implicativeAlgebra_implicativeTripos (A : ImplicativeAlgebra.{u}) :
    (implicativeAlgebraOfTripos (implicativeTripos A)).IsClassical ↔ A.IsClassical :=
  (isClassical_implicativeAlgebraOfTripos_iff (implicativeTripos A)).trans
    (implicativeTripos_peirce_iff A).symm

/-- On `powerSetTripos`, the implicative tripos of `implicativeAlgebraOfTripos powerSetTripos`
remains nontrivial (`⊥ ≠ ⊤`) over `PUnit`. -/
theorem powerSetTripos_implicative_bot_ne_top :
    (⊥ : (implicativeTripos (implicativeAlgebraOfTripos powerSetTripos.{u})).fiber
      PUnit.{u + 1}) ≠ ⊤ := by
  let e := (triposIsoImplicativeAlgebra powerSetTripos.{u}).fiberIso PUnit.{u + 1}
  intro h
  have hbt : e ⊥ = e ⊤ := by rw [OrderIso.map_bot, OrderIso.map_top, h]
  have hset : (⊥ : Set PUnit.{u + 1}) = (⊤ : Set PUnit.{u + 1}) := e.injective hbt
  have hmem : (PUnit.unit : PUnit.{u + 1}) ∈ (⊥ : Set PUnit.{u + 1}) := by
    rw [hset]
    exact Set.mem_univ (PUnit.unit : PUnit.{u + 1})
  exact Set.notMem_empty (PUnit.unit : PUnit.{u + 1}) hmem

/-- The canonical implicative algebra `implicativeAlgebraOfTripos powerSetTripos` of the classical
power-set tripos is classical. -/
theorem isClassical_implicativeAlgebra_powerSetTripos :
    (implicativeAlgebraOfTripos powerSetTripos.{u}).IsClassical := by
  refine (isClassical_implicativeAlgebraOfTripos_iff powerSetTripos.{u}).mpr fun X φ ψ ↦ ?_
  have hlem : φ ⊔ φᶜ = ⊤ := Hyperdoctrine.powerSetHyperdoctrine_sup_compl φ
  have h₁ : φᶜ ≤ φ ⇨ ψ := le_himp_iff.mpr (by rw [compl_inf_self]; exact bot_le)
  have h₂ : ((φ ⇨ ψ) ⇨ φ) ⊓ φᶜ ≤ φ :=
    (inf_le_inf_left _ h₁).trans himp_inf_le
  calc (φ ⇨ ψ) ⇨ φ
    _ = ((φ ⇨ ψ) ⇨ φ) ⊓ ⊤ := (inf_top_eq _).symm
    _ = ((φ ⇨ ψ) ⇨ φ) ⊓ (φ ⊔ φᶜ) := by rw [← hlem]
    _ = ((φ ⇨ ψ) ⇨ φ) ⊓ φ ⊔ ((φ ⇨ ψ) ⇨ φ) ⊓ φᶜ := inf_sup_left _ _ _
    _ ≤ φ := sup_le inf_le_right h₂

/-- The canonical implicative algebra reconstructed from the three-element Heyting frame tripos
`implicativeTripos (ImplicativeAlgebra.ofFrame (Fin 3))` is non-classical. -/
theorem not_isClassical_implicativeAlgebra_fin3 :
    ¬ (implicativeAlgebraOfTripos
      (implicativeTripos (ImplicativeAlgebra.ofFrame (Fin 3)))).IsClassical :=
  (isClassical_implicativeAlgebra_implicativeTripos
    (ImplicativeAlgebra.ofFrame (Fin 3))).not.mpr
      ImplicativeAlgebra.not_isClassical_ofFrame_fin3

/-- Transferring the intermediate truth value of `Fin 3` across `triposIsoImplicativeAlgebra`
produces a predicate on `PUnit` violating excluded middle `φ ⊔ φᶜ = ⊤` in the reconstructed
implicative tripos. -/
theorem exists_sup_compl_ne_top_implicative_fin3 :
    ∃ φ : (implicativeTripos (implicativeAlgebraOfTripos
      (implicativeTripos (ImplicativeAlgebra.ofFrame (Fin 3))))).fiber PUnit,
      φ ⊔ φᶜ ≠ ⊤ := by
  let A₃ := ImplicativeAlgebra.ofFrame (Fin 3)
  let P₃ := implicativeTripos A₃
  let e := (triposIsoImplicativeAlgebra P₃).fiberIso PUnit
  let one₃ : A₃ := (1 : Fin 3)
  let q : P₃.fiber PUnit :=
    _root_.Quotient.mk (A₃.equivSetoid PUnit) (fun _ ↦ one₃)
  refine ⟨e q, fun htop ↦ ?_⟩
  have hq : q ⊔ qᶜ = ⊤ := by
    apply e.injective
    rw [OrderIso.map_sup, orderIso_map_compl, OrderIso.map_top]
    exact htop
  have hdne : qᶜᶜ ≤ q := by
    calc qᶜᶜ
      _ = (q ⊔ qᶜ) ⊓ qᶜᶜ := by rw [hq, top_inf_eq]
      _ = q ⊓ qᶜᶜ ⊔ qᶜ ⊓ qᶜᶜ := inf_sup_right _ _ _
      _ ≤ q := sup_le inf_le_left (by rw [inf_compl_self]; exact bot_le)
  let bot₃ : A₃ := ⨅ c : A₃, A₃.imp ⊤ c
  have hent : A₃.entails (fun _ : PUnit ↦ A₃.imp (A₃.imp one₃ bot₃) bot₃)
      (fun _ : PUnit ↦ one₃) := hdne
  rw [A₃.entails_def] at hent
  have hent' : (⨅ _ : PUnit, A₃.imp (A₃.imp (A₃.imp one₃ bot₃) bot₃) one₃) = ⊤ :=
    (ImplicativeAlgebra.mem_ofFrame_separator_iff (Fin 3) _).mp hent
  have hunit : (((1 : Fin 3) ⇨ (⨅ c : Fin 3, (⊤ : Fin 3) ⇨ c)) ⇨
      (⨅ c : Fin 3, (⊤ : Fin 3) ⇨ c)) ⇨ (1 : Fin 3) = ⊤ :=
    iInf_eq_top.mp hent' PUnit.unit
  have hbot : (⨅ c : Fin 3, (⊤ : Fin 3) ⇨ c) = (0 : Fin 3) := by
    refine le_antisymm ?_ bot_le
    exact (iInf_le (fun c : Fin 3 ↦ (⊤ : Fin 3) ⇨ c) 0).trans (by rw [top_himp])
  rw [hbot, himp_eq_top_iff] at hunit
  have himp10 : ((1 : Fin 3) ⇨ (0 : Fin 3)) = 0 := by
    refine le_antisymm ?_ bot_le
    rcases le_or_gt ((1 : Fin 3) ⇨ (0 : Fin 3)) 0 with hle | hgt
    · exact hle
    · have h1le : (1 : Fin 3) ≤ (1 : Fin 3) ⇨ (0 : Fin 3) := by omega
      have h10 : (1 : Fin 3) ≤ 0 := by
        calc (1 : Fin 3)
          _ = ((1 : Fin 3) ⇨ (0 : Fin 3)) ⊓ 1 := (inf_eq_left.mpr h1le).symm
          _ ≤ 0 := himp_inf_le
      exact absurd h10 (by decide)
  rw [himp10] at hunit
  have h00 : ((0 : Fin 3) ⇨ (0 : Fin 3)) = ⊤ := himp_self
  rw [h00] at hunit
  exact absurd hunit (by decide)

end ClassicalityAndSeparation

end SetTripos

end CategoryTheory
