module

public import PaperLib.CategoryTheory.Logic.KripkeJoyal

/-!
# Presheaf Classifier Evaluation and Quantifier Forcing Semantics

This module evaluates classifying morphisms, equality and relation predicates, truth-value
connectives (`∧`, `⇒`), and universal quantification (`∀`) in categories of presheaves
`Dᵒᵖ ⥤ Type (max u v)` with the canonical subobject classifier `Presheaf.classifier D`:

- **Classifying morphisms and predicates**: sieve membership characterizations of
  `(Presheaf.classifier D).χ m`, `Subobject.relPred`, `Subobject.Classifier.eqPred`,
  and representable equality forcing.
- **Truth-value connectives and power-object components**: componentwise formulas for
  `conjHom`, `impHom`, and the representable identification `P_X.obj(c) ≃ (X × y(c) ⟶ Ω)`.
- **Universal quantification in presheaves**: representable forcing semantics of `forallProp`,
  componentwise sieve formulas, the Mac Lane–Moerdijk `sSup` formula, and evaluation of closed
  universal quantification `P_Y.predTranspose _ (prod.fst ≫ φ) ≫ P_Y.forallMor _`.

## Main declarations

- `CategoryTheory.Subobject.Classifier.presheaf_χ_mem_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_relPred_mem_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_relPred_mem_iff_presheafComponentRel`,
  `CategoryTheory.Subobject.Classifier.presheaf_eqPred_mem_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_forces_eqPred_uliftYoneda_iff`
- `CategoryTheory.Subobject.Classifier.presheaf_conjHom_app`,
  `CategoryTheory.Subobject.Classifier.presheaf_impHom_mem_iff_pullback_le`,
  `CategoryTheory.Subobject.Classifier.presheaf_impHom_mem_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_impHom_eq_top_iff`,
  `CategoryTheory.Subobject.Classifier.presheafPowerObjectObjEquiv`
- `CategoryTheory.Subobject.Classifier.presheaf_forces_forallProp_uliftYoneda_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_forallProp_mem_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_forallProp_app_eq_sSup`,
  `CategoryTheory.Subobject.Classifier.presheaf_forallProp_terminal_app`,
  `CategoryTheory.Subobject.Classifier.presheaf_forallProp_terminal_mem_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_predTranspose_comp_forallMor_terminal_app`,
  `CategoryTheory.Subobject.Classifier.presheaf_predTranspose_comp_forallMor_terminal_mem_iff`

## References

* Michael J. Lambert, *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an
  Application to the Logic of Branching Spacetime*, arXiv:2410.13078 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits ConcreteCategory

namespace Subobject.Classifier

section PresheafClassifierForcing

variable {D : Type u} [Category.{v} D]

private lemma presheaf_classifier_sieves_map {c d : D} (f : d ⟶ c) (S : Sieve c) :
    ((Presheaf.classifier D).Ω.map f.op S : Sieve d) = S.pullback f := by
  refine Sieve.ext fun e g ↦ Iff.rfl

private lemma presheaf_prod_map_prodMk {X Y : Dᵒᵖ ⥤ Type (max u v)} {c d : D} (f : d ⟶ c)
    (a : X.obj (Opposite.op c)) (b : Y.obj (Opposite.op c)) :
    (Limits.prod X Y).map f.op (FunctorToTypes.prodMk a b) =
      FunctorToTypes.prodMk (X.map f.op a) (Y.map f.op b) := by
  let ab : (Limits.prod X Y).obj (Opposite.op c) := FunctorToTypes.prodMk a b
  refine FunctorToTypes.prod_ext' X Y (Opposite.op d) _ _ ?_ ?_
  · have h := NatTrans.naturality_apply (Limits.prod.fst (X := X) (Y := Y)) f.op ab
    rw [FunctorToTypes.prodMk_fst] at h
    rw [← h, FunctorToTypes.prodMk_fst]
  · have h := NatTrans.naturality_apply (Limits.prod.snd (X := X) (Y := Y)) f.op ab
    rw [FunctorToTypes.prodMk_snd] at h
    rw [← h, FunctorToTypes.prodMk_snd]

private lemma uliftYoneda_map_comp_symm {c d : D} (f : d ⟶ c)
    {X : Dᵒᵖ ⥤ Type (max u v)} (x : X.obj (Opposite.op c)) :
    uliftYoneda.{u}.map f ≫ uliftYonedaEquiv.{u}.symm x =
      uliftYonedaEquiv.{u}.symm (X.map f.op x) :=
  uliftYonedaEquiv_symm_naturality_left f X x

private noncomputable def presheafProdOmega {c : D} (S₁ S₂ : Sieve c) :
    (Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω).obj (Opposite.op c) :=
  FunctorToTypes.prodMk (F := (Presheaf.classifier D).Ω) (G := (Presheaf.classifier D).Ω)
    (S₁ : (Presheaf.classifier D).Ω.obj (Opposite.op c))
    (S₂ : (Presheaf.classifier D).Ω.obj (Opposite.op c))

/-- Sieve membership characterization of `(Presheaf.classifier D).χ m` on presheaves:
`f : d ⟶ c` belongs to `((Presheaf.classifier D).χ m)_c(a)` iff `X.map f.op a` lies in the
range of `m_d`. -/
theorem presheaf_χ_mem_iff {U X : Dᵒᵖ ⥤ Type (max u v)} (m : U ⟶ X) [Mono m]
    {c d : D} (f : d ⟶ c) (a : X.obj (Opposite.op c)) :
    Sieve.arrows (((Presheaf.classifier D).χ m).app (Opposite.op c) a : Sieve c) f ↔
      X.map f.op a ∈ Set.range (m.app (Opposite.op d)) := by
  change (∃ z, X.map f.op a = m.app (Opposite.op d) z) ↔ _
  simp only [Set.mem_range, eq_comm]

/-- Sieve membership characterization of an internal relation classifier `r.relPred` in
presheaves: `f : d ⟶ c` lies in `(r.relPred _)_c ⟨a, b⟩` iff `⟨a·f, b·f⟩` lies in the range
of `r.arrow_d`. -/
theorem presheaf_relPred_mem_iff {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (r : Subobject (Limits.prod X Y)) {c d : D} (f : d ⟶ c)
    (a : X.obj (Opposite.op c)) (b : Y.obj (Opposite.op c)) :
    Sieve.arrows ((r.relPred (Presheaf.classifier D)).app (Opposite.op c)
        (FunctorToTypes.prodMk a b) : Sieve c) f ↔
      FunctorToTypes.prodMk (X.map f.op a) (Y.map f.op b) ∈
        Set.range (r.arrow.app (Opposite.op d)) := by
  rw [Subobject.relPred_def, presheaf_χ_mem_iff, presheaf_prod_map_prodMk]

/-- Componentwise relation characterization of `r.relPred` in presheaves:
`f : d ⟶ c` lies in `(r.relPred _)_c ⟨a, b⟩` iff `r.presheafComponentRel (.op d) (a·f) (b·f)`. -/
theorem presheaf_relPred_mem_iff_presheafComponentRel {X : Dᵒᵖ ⥤ Type (max u v)}
    (r : Subobject (Limits.prod X X)) {c d : D} (f : d ⟶ c)
    (a b : X.obj (Opposite.op c)) :
    Sieve.arrows ((r.relPred (Presheaf.classifier D)).app (Opposite.op c)
        (FunctorToTypes.prodMk a b) : Sieve c) f ↔
      r.presheafComponentRel (Opposite.op d) (X.map f.op a) (X.map f.op b) :=
  presheaf_relPred_mem_iff r f a b

private lemma presheaf_diag_app_apply {X : Dᵒᵖ ⥤ Type (max u v)} (c : Dᵒᵖ) (x : X.obj c) :
    (Limits.diag X).app c x = FunctorToTypes.prodMk x x := by
  refine FunctorToTypes.prod_ext' X X c _ _ ?_ ?_
  · have h1 := congr_hom
      (NatTrans.congr_app (by simp : (Limits.diag X ≫ Limits.prod.fst : X ⟶ X) = 𝟙 X) c) x
    simpa only [FunctorToTypes.prodMk_fst, NatTrans.comp_app, comp_apply, NatTrans.id_app,
      id_apply] using h1
  · have h2 := congr_hom
      (NatTrans.congr_app (by simp : (Limits.diag X ≫ Limits.prod.snd : X ⟶ X) = 𝟙 X) c) x
    simpa only [FunctorToTypes.prodMk_snd, NatTrans.comp_app, comp_apply, NatTrans.id_app,
      id_apply] using h2

/-- Sieve membership characterization of internal equality `(Presheaf.classifier D).eqPred X`:
`f : d ⟶ c` lies in `(eqPred X)_c ⟨a, b⟩` iff `X.map f.op a = X.map f.op b`. -/
theorem presheaf_eqPred_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)} {c d : D} (f : d ⟶ c)
    (a b : X.obj (Opposite.op c)) :
    Sieve.arrows (((Presheaf.classifier D).eqPred X).app (Opposite.op c)
        (FunctorToTypes.prodMk a b) : Sieve c) f ↔
      X.map f.op a = X.map f.op b := by
  rw [eqPred_def, presheaf_χ_mem_iff, presheaf_prod_map_prodMk]
  constructor
  · rintro ⟨z, hz⟩
    have hfst := congrArg (fun p ↦ (Limits.prod.fst (X := X) (Y := X)).app (Opposite.op d) p) hz
    have hsnd := congrArg (fun p ↦ (Limits.prod.snd (X := X) (Y := X)).app (Opposite.op d) p) hz
    rw [presheaf_diag_app_apply, FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_fst] at hfst
    rw [presheaf_diag_app_apply, FunctorToTypes.prodMk_snd, FunctorToTypes.prodMk_snd] at hsnd
    exact hfst.symm.trans hsnd
  · intro h
    refine ⟨X.map f.op a, ?_⟩
    rw [presheaf_diag_app_apply, h]

/-- Representable forcing of internal equality in presheaves:
`⟨a, b⟩` forces `eqPred X` iff `a = b`. -/
theorem presheaf_forces_eqPred_uliftYoneda_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (a b : X.obj (Opposite.op c)) :
    (Presheaf.classifier D).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b))
        ((Presheaf.classifier D).eqPred X) ↔
      a = b := by
  rw [forces_eqPred_iff]
  exact uliftYonedaEquiv.{u}.symm.injective.eq_iff

private lemma presheaf_prod_lift_symm {c : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (Opposite.op c)) (b : Y.obj (Opposite.op c)) :
    Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b) =
      uliftYonedaEquiv.{u}.symm (FunctorToTypes.prodMk a b) := by
  apply uliftYonedaEquiv.{u}.injective
  rw [Equiv.apply_symm_apply]
  refine FunctorToTypes.prod_ext' X Y (Opposite.op c) _ _ ?_ ?_
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_fst, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_fst]
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_snd]

/-- Component evaluation of `(Presheaf.classifier D).conjHom` is sieve intersection `S₁ ⊓ S₂`. -/
theorem presheaf_conjHom_app {c : D} (S₁ S₂ : Sieve c) :
    ((Presheaf.classifier D).conjHom.app (Opposite.op c)
        (FunctorToTypes.prodMk (F := (Presheaf.classifier D).Ω) (G := (Presheaf.classifier D).Ω)
          (S₁ : (Presheaf.classifier D).Ω.obj (Opposite.op c))
          (S₂ : (Presheaf.classifier D).Ω.obj (Opposite.op c))) : Sieve c) =
      S₁ ⊓ S₂ := by
  refine Sieve.ext fun {d} f ↦ ?_
  let lhs : Sieve c := (Presheaf.classifier D).conjHom.app (Opposite.op c)
    (presheafProdOmega S₁ S₂)
  let rhs : Sieve d := (Presheaf.classifier D).conjHom.app (Opposite.op d)
    (presheafProdOmega (S₁.pullback f) (S₂.pullback f))
  change lhs.arrows f ↔ (S₁ ⊓ S₂).arrows f
  have hnat : rhs = lhs.pullback f := by
    have hp : (Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω).map f.op
        (presheafProdOmega S₁ S₂) = presheafProdOmega (S₁.pullback f) (S₂.pullback f) :=
      presheaf_prod_map_prodMk f _ _
    have h := NatTrans.naturality_apply (Presheaf.classifier D).conjHom f.op
      (presheafProdOmega S₁ S₂)
    change (Presheaf.classifier D).conjHom.app (Opposite.op d)
        ((Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω).map f.op
          (presheafProdOmega S₁ S₂)) =
        (Presheaf.classifier D).Ω.map f.op lhs at h
    rw [hp] at h
    exact h.trans (presheaf_classifier_sieves_map f lhs)
  rw [Sieve.mem_iff_pullback_eq_top, ← hnat]
  have htop : (Presheaf.classifier D).Forces
      (uliftYonedaEquiv.{u}.symm (presheafProdOmega (S₁.pullback f) (S₂.pullback f)))
      (Presheaf.classifier D).conjHom ↔ rhs = (⊤ : Sieve d) :=
    presheaf_forces_uliftYoneda_iff _ (Presheaf.classifier D).conjHom
  rw [← htop]
  let s₁ : (Presheaf.classifier D).Ω.obj (Opposite.op d) := S₁.pullback f
  let s₂ : (Presheaf.classifier D).Ω.obj (Opposite.op d) := S₂.pullback f
  have hconj : Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) =
      uliftYonedaEquiv.{u}.symm (presheafProdOmega (S₁.pullback f) (S₂.pullback f)) :=
    presheaf_prod_lift_symm s₁ s₂
  have hforces : (Presheaf.classifier D).Forces
      (uliftYonedaEquiv.{u}.symm (presheafProdOmega (S₁.pullback f) (S₂.pullback f)))
      (Presheaf.classifier D).conjHom ↔
      (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm s₁)
        (𝟙 (Presheaf.classifier D).Ω) ∧
      (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm s₂)
        (𝟙 (Presheaf.classifier D).Ω) := by
    have hdiag : (Presheaf.classifier D).conjHom =
        Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ (Presheaf.classifier D).conjHom := by
      have hidp : Limits.prod.lift
          (Limits.prod.fst : Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω ⟶
            (Presheaf.classifier D).Ω)
          Limits.prod.snd = 𝟙 _ := by
        apply Limits.prod.hom_ext <;> simp
      rw [hidp, id_comp]
    rw [hdiag, forces_conjHom_iff, ← hconj]
    have hfst : Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) ≫
        Limits.prod.fst = uliftYonedaEquiv.{u}.symm s₁ ≫ 𝟙 (Presheaf.classifier D).Ω := by
      rw [Limits.prod.lift_fst, comp_id]
    have hsnd : Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) ≫
        Limits.prod.snd = uliftYonedaEquiv.{u}.symm s₂ ≫ 𝟙 (Presheaf.classifier D).Ω := by
      rw [Limits.prod.lift_snd, comp_id]
    rw [forces_def, forces_def, forces_def, forces_def, Limits.prod.lift_fst,
      Limits.prod.lift_snd, comp_id, comp_id]
  rw [hforces, presheaf_forces_uliftYoneda_iff, presheaf_forces_uliftYoneda_iff]
  simp only [NatTrans.id_app, id_apply]
  change (S₁.pullback f = ⊤ ∧ S₂.pullback f = ⊤) ↔ _
  simp only [← Sieve.mem_iff_pullback_eq_top, Sieve.inter_apply]

/-- Sieve pullback characterization of `(Presheaf.classifier D).impHom`:
`f : d ⟶ c` lies in `impHom_c(S₁, S₂)` iff `S₁.pullback f ≤ S₂.pullback f`. -/
theorem presheaf_impHom_mem_iff_pullback_le {c : D} (S₁ S₂ : Sieve c) {d : D} (f : d ⟶ c) :
    Sieve.arrows ((Presheaf.classifier D).impHom.app (Opposite.op c)
        (FunctorToTypes.prodMk (F := (Presheaf.classifier D).Ω) (G := (Presheaf.classifier D).Ω)
          (S₁ : (Presheaf.classifier D).Ω.obj (Opposite.op c))
          (S₂ : (Presheaf.classifier D).Ω.obj (Opposite.op c))) : Sieve c) f ↔
      S₁.pullback f ≤ S₂.pullback f := by
  let lhs : Sieve c := (Presheaf.classifier D).impHom.app (Opposite.op c)
    (presheafProdOmega S₁ S₂)
  let rhs : Sieve d := (Presheaf.classifier D).impHom.app (Opposite.op d)
    (presheafProdOmega (S₁.pullback f) (S₂.pullback f))
  change lhs.arrows f ↔ S₁.pullback f ≤ S₂.pullback f
  have hnat : rhs = lhs.pullback f := by
    have hp : (Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω).map f.op
        (presheafProdOmega S₁ S₂) = presheafProdOmega (S₁.pullback f) (S₂.pullback f) :=
      presheaf_prod_map_prodMk f _ _
    have h := NatTrans.naturality_apply (Presheaf.classifier D).impHom f.op
      (presheafProdOmega S₁ S₂)
    change (Presheaf.classifier D).impHom.app (Opposite.op d)
        ((Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω).map f.op
          (presheafProdOmega S₁ S₂)) =
        (Presheaf.classifier D).Ω.map f.op lhs at h
    rw [hp] at h
    exact h.trans (presheaf_classifier_sieves_map f lhs)
  rw [Sieve.mem_iff_pullback_eq_top, ← hnat]
  have htop : (Presheaf.classifier D).Forces
      (uliftYonedaEquiv.{u}.symm (presheafProdOmega (S₁.pullback f) (S₂.pullback f)))
      (Presheaf.classifier D).impHom ↔ rhs = (⊤ : Sieve d) :=
    presheaf_forces_uliftYoneda_iff _ (Presheaf.classifier D).impHom
  rw [← htop]
  have hid : (Presheaf.classifier D).impHom =
      Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ (Presheaf.classifier D).impHom := by
    have hidp : Limits.prod.lift
        (Limits.prod.fst : Limits.prod (Presheaf.classifier D).Ω (Presheaf.classifier D).Ω ⟶
          (Presheaf.classifier D).Ω)
        Limits.prod.snd = 𝟙 _ := by
      apply Limits.prod.hom_ext <;> simp
    rw [hidp, id_comp]
  let s₁ : (Presheaf.classifier D).Ω.obj (Opposite.op d) := S₁.pullback f
  let s₂ : (Presheaf.classifier D).Ω.obj (Opposite.op d) := S₂.pullback f
  have hpair : Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) =
      uliftYonedaEquiv.{u}.symm (presheafProdOmega (S₁.pullback f) (S₂.pullback f)) :=
    presheaf_prod_lift_symm s₁ s₂
  rw [hid, ← hpair, forces_impHom_iff]
  constructor
  · intro h e g hg
    have hV := h (uliftYoneda.map g)
    let sg₁ : (Presheaf.classifier D).Ω.obj (Opposite.op e) := (S₁.pullback f).pullback g
    let sg₂ : (Presheaf.classifier D).Ω.obj (Opposite.op e) := (S₂.pullback f).pullback g
    have hfst : uliftYoneda.map g ≫
        Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) ≫
          Limits.prod.fst = uliftYonedaEquiv.{u}.symm sg₁ := by
      rw [Limits.prod.lift_fst, uliftYoneda_map_comp_symm, presheaf_classifier_sieves_map]
    have hsnd : uliftYoneda.map g ≫
        Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) ≫
          Limits.prod.snd = uliftYonedaEquiv.{u}.symm sg₂ := by
      rw [Limits.prod.lift_snd, uliftYoneda_map_comp_symm, presheaf_classifier_sieves_map]
    rw [forces_def, assoc, hfst, ← comp_id (uliftYonedaEquiv.{u}.symm sg₁), ← forces_def,
      presheaf_forces_uliftYoneda_iff] at hV
    change ((S₁.pullback f).pullback g = ⊤ → _) at hV
    rw [← Sieve.mem_iff_pullback_eq_top] at hV
    have hres := hV hg
    rw [forces_def, assoc, hsnd, ← comp_id (uliftYonedaEquiv.{u}.symm sg₂), ← forces_def,
      presheaf_forces_uliftYoneda_iff] at hres
    change (S₂.pullback f).pullback g = ⊤ at hres
    exact (Sieve.mem_iff_pullback_eq_top g).mpr hres
  · intro hle V b hb
    have hb' : (Presheaf.classifier D).Forces b (uliftYonedaEquiv.{u}.symm s₁) := by
      rw [forces_def]
      rw [forces_def, assoc, Limits.prod.lift_fst] at hb
      exact hb
    rw [forces_def, assoc, Limits.prod.lift_snd, ← forces_def, presheaf_forces_iff]
    rw [presheaf_forces_iff] at hb'
    intro e w
    have hbw := hb' e w
    let g : e ⟶ d := (b.app (Opposite.op e) w).down
    have h1 : (uliftYonedaEquiv.{u}.symm s₁).app (Opposite.op e) (b.app (Opposite.op e) w) =
        (S₁.pullback f).pullback g := by
      change ((Presheaf.classifier D).Ω.map g.op (S₁.pullback f) : Sieve e) = _
      exact presheaf_classifier_sieves_map g (S₁.pullback f)
    have h2 : (uliftYonedaEquiv.{u}.symm s₂).app (Opposite.op e) (b.app (Opposite.op e) w) =
        (S₂.pullback f).pullback g := by
      change ((Presheaf.classifier D).Ω.map g.op (S₂.pullback f) : Sieve e) = _
      exact presheaf_classifier_sieves_map g (S₂.pullback f)
    change ((uliftYonedaEquiv.{u}.symm s₁).app (Opposite.op e) (b.app (Opposite.op e) w) :
        Sieve e) = (⊤ : Sieve e) at hbw
    change ((uliftYonedaEquiv.{u}.symm s₂).app (Opposite.op e) (b.app (Opposite.op e) w) :
        Sieve e) = (⊤ : Sieve e)
    rw [h1] at hbw
    rw [h2]
    exact (Sieve.mem_iff_pullback_eq_top g).mp
      (hle g ((Sieve.mem_iff_pullback_eq_top g).mpr hbw))

/-- Explicit morphism-level membership characterization of `(Presheaf.classifier D).impHom`:
`f : d ⟶ c` lies in `impHom_c(S₁, S₂)` iff `g ≫ f ∈ S₁ → g ≫ f ∈ S₂` for all `g : e ⟶ d`. -/
theorem presheaf_impHom_mem_iff {c : D} (S₁ S₂ : Sieve c) {d : D} (f : d ⟶ c) :
    Sieve.arrows ((Presheaf.classifier D).impHom.app (Opposite.op c)
        (FunctorToTypes.prodMk (F := (Presheaf.classifier D).Ω) (G := (Presheaf.classifier D).Ω)
          (S₁ : (Presheaf.classifier D).Ω.obj (Opposite.op c))
          (S₂ : (Presheaf.classifier D).Ω.obj (Opposite.op c))) : Sieve c) f ↔
      ∀ ⦃e : D⦄ (g : e ⟶ d), S₁ (g ≫ f) → S₂ (g ≫ f) := by
  rw [presheaf_impHom_mem_iff_pullback_le]
  rfl

/-- Top characterization of `(Presheaf.classifier D).impHom`: `impHom_c(S₁, S₂) = ⊤` iff
`S₁ ≤ S₂`. -/
theorem presheaf_impHom_eq_top_iff {c : D} (S₁ S₂ : Sieve c) :
    ((Presheaf.classifier D).impHom.app (Opposite.op c)
        (FunctorToTypes.prodMk (F := (Presheaf.classifier D).Ω) (G := (Presheaf.classifier D).Ω)
          (S₁ : (Presheaf.classifier D).Ω.obj (Opposite.op c))
          (S₂ : (Presheaf.classifier D).Ω.obj (Opposite.op c))) : Sieve c) = (⊤ : Sieve c) ↔
      S₁ ≤ S₂ := by
  let lhs : Sieve c := (Presheaf.classifier D).impHom.app (Opposite.op c) (presheafProdOmega S₁ S₂)
  change lhs = ⊤ ↔ S₁ ≤ S₂
  rw [← Sieve.id_mem_iff_eq_top]
  exact (presheaf_impHom_mem_iff_pullback_le S₁ S₂ (𝟙 c)).trans (by simp only [Sieve.pullback_id])

/-- Representable Yoneda–PowerObject equivalence in `Dᵒᵖ ⥤ Type (max u v)`: elements of
`P_X.obj(c)` correspond canonically to morphisms `Limits.prod X (uliftYoneda.obj c) ⟶ Ω`. -/
noncomputable def presheafPowerObjectObjEquiv {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (c : D) :
    P_X.obj.obj (Opposite.op c) ≃
      (Limits.prod X (uliftYoneda.{u}.obj c) ⟶ (Presheaf.classifier D).Ω) :=
  uliftYonedaEquiv.{u}.symm.trans (P_X.predEquiv (Presheaf.classifier D) (uliftYoneda.{u}.obj c))

/-- Evaluation of `presheafPowerObjectObjEquiv` on `s : P_X.obj(c)`. -/
@[simp, grind =]
theorem presheafPowerObjectObjEquiv_apply {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) {c : D} (s : P_X.obj.obj (Opposite.op c)) :
    presheafPowerObjectObjEquiv P_X c s =
      Limits.prod.map (𝟙 X) (uliftYonedaEquiv.{u}.symm s) ≫
        P_X.memPred (Presheaf.classifier D) := by
  rfl

/-- Evaluation of `(presheafPowerObjectObjEquiv P_X c).symm` on `τ : X ⨯ y(c) ⟶ Ω`. -/
@[simp, grind =]
theorem presheafPowerObjectObjEquiv_symm_apply {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) {c : D}
    (τ : Limits.prod X (uliftYoneda.{u}.obj c) ⟶ (Presheaf.classifier D).Ω) :
    (presheafPowerObjectObjEquiv P_X c).symm τ =
      uliftYonedaEquiv.{u} (P_X.predTranspose (Presheaf.classifier D) τ) := by
  rfl

/-- **Presheaf Universal Forcing at Representables**:
`uliftYoneda.obj c ⊩ (∀ y, φ(a, y))` holds iff for every `f : d ⟶ c` and `b : Y(d)`,
`φ_d(a·f, b) = ⊤`. -/
theorem presheaf_forces_forallProp_uliftYoneda_iff {c : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (Opposite.op c)) (φ : Limits.prod X Y ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm a)
        ((Presheaf.classifier D).forallProp φ) ↔
      ∀ ⦃d : D⦄ (f : d ⟶ c) (b : Y.obj (Opposite.op d)),
        (φ.app (Opposite.op d) (FunctorToTypes.prodMk (X.map f.op a) b) : Sieve d) =
          (⊤ : Sieve d) := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  rw [forces_forallProp_iff]
  constructor
  · intro h d f b
    have h0 := h (uliftYoneda.map f) (uliftYonedaEquiv.{u}.symm b)
    rw [uliftYoneda_map_comp_symm, presheaf_prod_lift_symm,
      presheaf_forces_uliftYoneda_iff] at h0
    exact h0
  · intro h V p b
    rw [presheaf_forces_iff]
    intro d w
    have hnat_lift : (Limits.prod.lift (p ≫ uliftYonedaEquiv.{u}.symm a) b).app
        (Opposite.op d) w =
        FunctorToTypes.prodMk (X.map (p.app (Opposite.op d) w).down.op a)
          (b.app (Opposite.op d) w) := by
      refine FunctorToTypes.prod_ext' X Y (Opposite.op d) _ _ ?_ ?_
      · have h1 := congr_hom
          (NatTrans.congr_app (Limits.prod.lift_fst (p ≫ uliftYonedaEquiv.{u}.symm a) b)
            (Opposite.op d)) w
        rw [NatTrans.comp_app, comp_apply] at h1
        rw [FunctorToTypes.prodMk_fst, h1, NatTrans.comp_app, comp_apply]
        rfl
      · have h2 := congr_hom
          (NatTrans.congr_app (Limits.prod.lift_snd (p ≫ uliftYonedaEquiv.{u}.symm a) b)
            (Opposite.op d)) w
        rw [NatTrans.comp_app, comp_apply] at h2
        rw [FunctorToTypes.prodMk_snd, h2]
    rw [hnat_lift]
    exact h (p.app (Opposite.op d) w).down (b.app (Opposite.op d) w)

/-- Morphism-level membership characterization of `forallProp φ` in presheaves:
`f : d ⟶ c` lies in `(forallProp φ)_c(a)` iff for all `g : e ⟶ d` and `b : Y(e)`,
`φ_e(a·(g ≫ f), b) = ⊤`. -/
theorem presheaf_forallProp_mem_iff {c d : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (f : d ⟶ c) (a : X.obj (Opposite.op c)) (φ : Limits.prod X Y ⟶ (Presheaf.classifier D).Ω) :
    Sieve.arrows (((Presheaf.classifier D).forallProp φ).app (Opposite.op c) a : Sieve c) f ↔
      ∀ ⦃e : D⦄ (g : e ⟶ d) (b : Y.obj (Opposite.op e)),
        (φ.app (Opposite.op e) (FunctorToTypes.prodMk (X.map (g ≫ f).op a) b) : Sieve e) =
          (⊤ : Sieve e) := by
  let lhs : Sieve c := ((Presheaf.classifier D).forallProp φ).app (Opposite.op c) a
  let rhs : Sieve d := ((Presheaf.classifier D).forallProp φ).app (Opposite.op d) (X.map f.op a)
  change lhs.arrows f ↔ _
  have hnat : rhs = lhs.pullback f := by
    have h := NatTrans.naturality_apply ((Presheaf.classifier D).forallProp φ) f.op a
    exact h.trans (presheaf_classifier_sieves_map f lhs)
  rw [Sieve.mem_iff_pullback_eq_top, ← hnat]
  change (((Presheaf.classifier D).forallProp φ).app (Opposite.op d) (X.map f.op a) : Sieve d) =
      (⊤ : Sieve d) ↔ _
  rw [← presheaf_forces_uliftYoneda_iff, presheaf_forces_forallProp_uliftYoneda_iff]
  simp only [op_comp, Functor.map_comp, comp_apply]

/-- **Mac Lane–Moerdijk Sieve Formula for `forallProp`**:
`(forallProp φ)_c(a) = sSup { S | ∀ u : d → c, ∀ b : Y(d), S.pullback u ≤ φ_d(a·u, b) }`. -/
theorem presheaf_forallProp_app_eq_sSup {c : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (Opposite.op c)) (φ : Limits.prod X Y ⟶ (Presheaf.classifier D).Ω) :
    (((Presheaf.classifier D).forallProp φ).app (Opposite.op c) a : Sieve c) =
      SupSet.sSup { S : Sieve c | ∀ ⦃d : D⦄ (u : d ⟶ c) (b : Y.obj (Opposite.op d)),
        S.pullback u ≤ (φ.app (Opposite.op d) (FunctorToTypes.prodMk (X.map u.op a) b) :
          Sieve d) } := by
  let lhs : Sieve c := ((Presheaf.classifier D).forallProp φ).app (Opposite.op c) a
  change lhs = _
  refine Sieve.ext fun {d} f ↦ ?_
  rw [Sieve.sSup_apply]
  have hlhs_iff : lhs.arrows f ↔
      ∀ ⦃e : D⦄ (g : e ⟶ d) (b : Y.obj (Opposite.op e)),
        (φ.app (Opposite.op e) (FunctorToTypes.prodMk (X.map (g ≫ f).op a) b) : Sieve e) =
          (⊤ : Sieve e) :=
    presheaf_forallProp_mem_iff f a φ
  rw [hlhs_iff]
  constructor
  · intro hf
    refine ⟨lhs, ?_, ?_⟩
    · intro e u b k ku hk
      rw [Sieve.pullback_apply] at hk
      have hk' := (presheaf_forallProp_mem_iff (ku ≫ u) a φ).mp hk
      have h1 := hk' (𝟙 _) (Y.map ku.op b)
      rw [id_comp] at h1
      let φe : Sieve e := φ.app (Opposite.op e) (FunctorToTypes.prodMk (X.map u.op a) b)
      change φe.arrows ku
      rw [Sieve.mem_iff_pullback_eq_top]
      have hnatφ : (φ.app (Opposite.op k)
          (FunctorToTypes.prodMk (X.map (ku ≫ u).op a) (Y.map ku.op b)) : Sieve k) =
          φe.pullback ku := by
        have h := NatTrans.naturality_apply φ ku.op
          (FunctorToTypes.prodMk (F := X) (G := Y) (X.map u.op a) b)
        change φ.app (Opposite.op k) ((Limits.prod X Y).map ku.op
            (FunctorToTypes.prodMk (X.map u.op a) b)) =
            (Presheaf.classifier D).Ω.map ku.op φe at h
        rw [presheaf_prod_map_prodMk] at h
        have hcomp : X.map ku.op (X.map u.op a) = X.map (ku ≫ u).op a := by
          rw [op_comp, Functor.map_comp, comp_apply]
        rw [hcomp] at h
        exact h.trans (presheaf_classifier_sieves_map ku φe)
      rw [← hnatφ]
      exact h1
    · exact hlhs_iff.mpr hf
  · rintro ⟨S, hS, hf⟩ e g b
    have hmem : (S.pullback (g ≫ f)).arrows (𝟙 e) := by
      rw [Sieve.pullback_apply, id_comp]
      exact S.downward_closed hf g
    have hle := hS (g ≫ f) b (𝟙 e) hmem
    let φe : Sieve e := φ.app (Opposite.op e)
      (FunctorToTypes.prodMk (X.map (g ≫ f).op a) b)
    change φe = ⊤
    exact Sieve.id_mem_iff_eq_top.mp hle

/-- Closed universal quantification over the terminal object `(Presheaf.classifier D).Ω₀`
evaluates at `c : D` to `sSup { S | ∀ u : d → c, ∀ b : Y(d), S.pullback u ≤ φ_d(b) }`. -/
theorem presheaf_forallProp_terminal_app {c : D} {Y : Dᵒᵖ ⥤ Type (max u v)}
    (φ : Y ⟶ (Presheaf.classifier D).Ω)
    (t : (Presheaf.classifier D).Ω₀.obj (Opposite.op c)) :
    (((Presheaf.classifier D).forallProp
        ((Limits.prod.snd : Limits.prod (Presheaf.classifier D).Ω₀ Y ⟶ Y) ≫ φ)).app
        (Opposite.op c) t : Sieve c) =
      SupSet.sSup { S : Sieve c | ∀ ⦃d : D⦄ (u : d ⟶ c) (b : Y.obj (Opposite.op d)),
        S.pullback u ≤ (φ.app (Opposite.op d) b : Sieve d) } := by
  rw [presheaf_forallProp_app_eq_sSup]
  congr 1
  ext S
  refine forall₃_congr fun d u b ↦ ?_
  simp only [NatTrans.comp_app, comp_apply, FunctorToTypes.prodMk_snd]

/-- Morphism-level membership characterization of closed universal quantification in presheaves:
`f : d ⟶ c` lies in `(forallProp (prod.snd ≫ φ))_c(t)` iff for all `g : e ⟶ d` and `b : Y(e)`,
`φ_e(b) = ⊤`. -/
theorem presheaf_forallProp_terminal_mem_iff {c d : D} {Y : Dᵒᵖ ⥤ Type (max u v)}
    (f : d ⟶ c) (φ : Y ⟶ (Presheaf.classifier D).Ω)
    (t : (Presheaf.classifier D).Ω₀.obj (Opposite.op c)) :
    Sieve.arrows (((Presheaf.classifier D).forallProp
        ((Limits.prod.snd : Limits.prod (Presheaf.classifier D).Ω₀ Y ⟶ Y) ≫ φ)).app
        (Opposite.op c) t : Sieve c) f ↔
      ∀ ⦃e : D⦄ (_ : e ⟶ d) (b : Y.obj (Opposite.op e)),
        (φ.app (Opposite.op e) b : Sieve e) = (⊤ : Sieve e) := by
  rw [presheaf_forallProp_mem_iff]
  refine forall₃_congr fun e g b ↦ ?_
  let z := FunctorToTypes.prodMk
    (((Presheaf.classifier D).Ω₀).map (g ≫ f).op t) b
  change (((Limits.prod.snd : Limits.prod (Presheaf.classifier D).Ω₀ Y ⟶ Y) ≫ φ).app
      (Opposite.op e) z : Sieve e) = (⊤ : Sieve e) ↔ _
  rw [NatTrans.comp_app, comp_apply, FunctorToTypes.prodMk_snd]

/-- Evaluation of closed universal quantification
`P_Y.predTranspose _ (prod.fst ≫ φ) ≫ P_Y.forallMor _` in presheaves equals the
Mac Lane–Moerdijk `sSup` formula. -/
theorem presheaf_predTranspose_comp_forallMor_terminal_app {c : D}
    {Y : Dᵒᵖ ⥤ Type (max u v)} (P_Y : PowerObject Y) (φ : Y ⟶ (Presheaf.classifier D).Ω)
    (t : (Presheaf.classifier D).Ω₀.obj (Opposite.op c)) :
    ((P_Y.predTranspose (Presheaf.classifier D)
        ((Limits.prod.fst : Limits.prod Y (Presheaf.classifier D).Ω₀ ⟶ Y) ≫ φ) ≫
        P_Y.forallMor (Presheaf.classifier D)).app (Opposite.op c) t : Sieve c) =
      SupSet.sSup { S : Sieve c | ∀ ⦃d : D⦄ (u : d ⟶ c) (b : Y.obj (Opposite.op d)),
        S.pullback u ≤ (φ.app (Opposite.op d) b : Sieve d) } := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  have _ : Regular (Dᵒᵖ ⥤ Type (max u v)) := regularOfIsElementaryTopos _
  have hbraid : (Limits.prod.braiding Y (Presheaf.classifier D).Ω₀).hom ≫
      (Limits.prod.snd : Limits.prod (Presheaf.classifier D).Ω₀ Y ⟶ Y) ≫ φ =
      (Limits.prod.fst : Limits.prod Y (Presheaf.classifier D).Ω₀ ⟶ Y) ≫ φ := by
    rw [← assoc]
    congr 1
    simp
  rw [← hbraid, predTranspose_comp_forallMor_eq_forallProp, presheaf_forallProp_terminal_app]

/-- Morphism-level membership characterization of
`P_Y.predTranspose _ (prod.fst ≫ φ) ≫ P_Y.forallMor _` in presheaves. -/
theorem presheaf_predTranspose_comp_forallMor_terminal_mem_iff {c d : D}
    {Y : Dᵒᵖ ⥤ Type (max u v)} (P_Y : PowerObject Y) (f : d ⟶ c)
    (φ : Y ⟶ (Presheaf.classifier D).Ω)
    (t : (Presheaf.classifier D).Ω₀.obj (Opposite.op c)) :
    Sieve.arrows ((P_Y.predTranspose (Presheaf.classifier D)
        ((Limits.prod.fst : Limits.prod Y (Presheaf.classifier D).Ω₀ ⟶ Y) ≫ φ) ≫
        P_Y.forallMor (Presheaf.classifier D)).app (Opposite.op c) t : Sieve c) f ↔
      ∀ ⦃e : D⦄ (_ : e ⟶ d) (b : Y.obj (Opposite.op e)),
        (φ.app (Opposite.op e) b : Sieve e) = (⊤ : Sieve e) := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  have _ : Regular (Dᵒᵖ ⥤ Type (max u v)) := regularOfIsElementaryTopos _
  have hbraid : (Limits.prod.braiding Y (Presheaf.classifier D).Ω₀).hom ≫
      (Limits.prod.snd : Limits.prod (Presheaf.classifier D).Ω₀ Y ⟶ Y) ≫ φ =
      (Limits.prod.fst : Limits.prod Y (Presheaf.classifier D).Ω₀ ⟶ Y) ≫ φ := by
    rw [← assoc]
    congr 1
    simp
  rw [← hbraid, predTranspose_comp_forallMor_eq_forallProp,
    presheaf_forallProp_terminal_mem_iff]

end PresheafClassifierForcing

end Subobject.Classifier

end CategoryTheory
