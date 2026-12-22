module

public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.StrongBenign
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.TripleCentralProduct
public import Mathlib.GroupTheory.Subgroup.Center

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveAmalgProd
import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveHNN
import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Center-Preserving Word-Problem Embeddings via the Center Rope Trick

Establishes Ould Houcine's center-preserving finitely presented embedding theorem
(`exists_fp_embedding_preserving_center_of_stronglyBenign`) via a five-step HNN center-rope tower
built on the triple central product and reflexive HNN double-copy subgroups from
`PaperLib.GroupTheory.Presentation.ClaphamEmbedding.TripleCentralProduct`.
-/

public section

open scoped Monoid.Coprod Pointwise
universe u v w

namespace PaperLib.ClaphamEmbedding

/-! ### Reusable HNN Center-Rope Step and Ould Houcine's Theorem II -/

section CenterRopeMain

private lemma isFinitelyPresented_prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] :
    Group.IsFinitelyPresented (G₁ × G₂) := by
  obtain ⟨S₁, hS₁cl, hS₁fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G₁)
  obtain ⟨S₂, hS₂cl, hS₂fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G₂)
  let f : G₁ ∗ G₂ →* G₁ × G₂ := Monoid.Coprod.lift (MonoidHom.inl G₁ G₂) (MonoidHom.inr G₁ G₂)
  let cm : G₁ × G₂ → G₁ ∗ G₂ := fun p ↦ Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2 *
    (Monoid.Coprod.inl p.1)⁻¹ * (Monoid.Coprod.inr p.2)⁻¹
  refine Group.IsFinitelyPresented.of_surjective f
    (fun ⟨a, b⟩ ↦ ⟨Monoid.Coprod.inl a * Monoid.Coprod.inr b, by simp [f]⟩)
    ⟨cm '' (S₁ ×ˢ S₂), (hS₁fin.prod hS₂fin).image cm, ?_⟩
  set N := Subgroup.normalClosure (cm '' (S₁ ×ˢ S₂))
  refine le_antisymm (Subgroup.normalClosure_le_normal fun _ ⟨⟨a, b⟩, _, hr⟩ ↦ by
    subst hr; change f (cm (a, b)) = 1; simp [f, cm, Prod.ext_iff]) fun w hw ↦ ?_
  let q : G₁ ∗ G₂ →* (G₁ ∗ G₂) ⧸ N := QuotientGroup.mk' N
  have hcG : ∀ a ∈ S₁, ∀ b ∈ S₂, Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)) :=
    fun a ha b hb ↦ by
      have h1 : q (cm (a, b)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨(a, b), ⟨ha, hb⟩, rfl⟩)
      simp only [cm, map_mul, map_inv] at h1; exact eq_mul_of_mul_inv_eq (mul_inv_eq_one.mp h1)
  have hcR : ∀ a ∈ S₁, ∀ b, Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)) :=
    fun a ha b ↦ Subgroup.closure_induction (k := S₂)
      (p := fun b _ ↦ Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)))
      (hcG a ha) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simpa [map_mul] using h₁.mul_right h₂)
      (fun _ _ h ↦ by simpa [map_inv] using h.inv_right) (hS₂cl.symm ▸ Subgroup.mem_top b)
  have hcA : ∀ a b, Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)) := fun a b ↦
    Subgroup.closure_induction (k := S₁)
      (p := fun a _ ↦ Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)))
      (fun x hx ↦ hcR x hx b) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simpa [map_mul] using h₁.mul_left h₂)
      (fun _ _ h ↦ by simpa [map_inv] using h.inv_left) (hS₁cl.symm ▸ Subgroup.mem_top a)
  let ψ : G₁ × G₂ →* (G₁ ∗ G₂) ⧸ N :=
    { toFun := fun p ↦ q (Monoid.Coprod.inl p.1) * q (Monoid.Coprod.inr p.2), map_one' := by simp
      map_mul' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [mul_assoc, ← mul_assoc (q (Monoid.Coprod.inl p₂.1)), (hcA p₂.1 p₁.2).eq]; group }
  have hψf : ψ.comp f = q := Monoid.Coprod.hom_ext (by ext; simp [ψ, f]) (by ext; simp [ψ, f])
  exact (QuotientGroup.eq_one_iff w).mp
    (show q w = 1 by rw [← hψf, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one])

private lemma hasSolvableWordProblem_prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (h₁ : Group.HasSolvableWordProblem G₁) (h₂ : Group.HasSolvableWordProblem G₂) :
    Group.HasSolvableWordProblem (G₁ × G₂) := by
  rw [← Group.hasDecidableMem_singleton_one_iff, show ({1} : Set (G₁ × G₂)) =
    ({1} : Set G₁) ×ˢ ({1} : Set G₂) by ext ⟨_, _⟩; simp [Prod.ext_iff]]
  exact (Group.hasDecidableMem_singleton_one_iff.mpr h₁).prod_set
    (Group.hasDecidableMem_singleton_one_iff.mpr h₂)

private lemma hasDecidableMem_map_of_injective {A : Type u} {B : Type v} [Group A] [Group B]
    [Group.FG A] {j : A →* B} (hj : Function.Injective j)
    (hWPB : Group.HasSolvableWordProblem B) (hj_range : Group.HasDecidableMem (j.range : Set B))
    {S : Set A} (hS : Group.HasDecidableMem S) : Group.HasDecidableMem (j '' S) := by
  obtain ⟨nA, φA, hφA, hS_comp⟩ := hS; obtain ⟨nB, φB, hφB, _⟩ := id hWPB
  have : Group.FG j.range := Group.fg_of_surjective j.rangeRestrict_surjective
  obtain ⟨lift, hlift_comp, hlift_spec⟩ := Group.exists_computable_lift_of_fg hφB hφA hWPB hj_range
    (MonoidHom.ofInjective hj).symm.toMonoidHom
  have hlj : ∀ w, φB w ∈ j.range → j (φA (lift w)) = φB w := fun w hr ↦ by
    simpa using (show j (φA (lift w)) =
      ((MonoidHom.ofInjective hj) ((MonoidHom.ofInjective hj).symm ⟨φB w, hr⟩) : B) by
        rw [hlift_spec w hr]; rfl)
  exact (Group.hasDecidableMem_iff_of_surjective hφB).mpr
    ((((Group.hasDecidableMem_iff_of_surjective hφB).mp hj_range).and
      (ComputablePred.computable_of_manyOneReducible ⟨lift, hlift_comp, fun _ ↦ Iff.rfl⟩
        hS_comp)).of_eq fun w ↦ ⟨fun ⟨hr, hs⟩ ↦ ⟨φA (lift w), hs, hlj w hr⟩,
      fun ⟨a, ha, hja⟩ ↦ ⟨⟨a, hja⟩, hj ((hlj w ⟨a, hja⟩).trans hja.symm) ▸ ha⟩⟩)

private lemma fg_sup {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h₁ : Group.FG H₁) (h₂ : Group.FG H₂) : Group.FG (H₁ ⊔ H₂ : Subgroup G) := by
  obtain ⟨S₁, hS₁, hF₁⟩ := Group.fg_iff.mp h₁; obtain ⟨S₂, hS₂, hF₂⟩ := Group.fg_iff.mp h₂
  let i₁ : H₁ →* (H₁ ⊔ H₂ : Subgroup G) := Subgroup.inclusion le_sup_left
  let i₂ : H₂ →* (H₁ ⊔ H₂ : Subgroup G) := Subgroup.inclusion le_sup_right
  refine Group.fg_iff.mpr ⟨i₁ '' S₁ ∪ i₂ '' S₂, eq_top_iff.mpr fun x _ ↦ ?_,
    (hF₁.image _).union (hF₂.image _)⟩
  have hle : H₁ ⊔ H₂ ≤ (Subgroup.closure (i₁ '' S₁ ∪ i₂ '' S₂)).map (H₁ ⊔ H₂).subtype := sup_le
    (fun g hg ↦ ⟨i₁ ⟨g, hg⟩, Subgroup.closure_mono Set.subset_union_left
      (by rw [← MonoidHom.map_closure, hS₁]; exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩), rfl⟩)
    (fun g hg ↦ ⟨i₂ ⟨g, hg⟩, Subgroup.closure_mono Set.subset_union_right
      (by rw [← MonoidHom.map_closure, hS₂]; exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩), rfl⟩)
  obtain ⟨y, hy, heq⟩ := hle x.property; exact (Subtype.ext heq : y = x) ▸ hy

private noncomputable def ropeTwist {K P : Type} [Group K] [Group P]
    (M : Subgroup K) (F : Subgroup P) (ψ : M →* P)
    (hcomm : ∀ (m : M) (f : F), ψ m * f.val = f.val * ψ m) :
    (M.prod F : Subgroup (K × P)) →* K × P where
  toFun x := (x.val.1, ψ ⟨x.val.1, x.property.1⟩ * x.val.2)
  map_one' := Prod.ext rfl (by change ψ 1 * 1 = 1; simp)
  map_mul' x y := Prod.ext rfl <| by
    change ψ (⟨x.val.1, x.property.1⟩ * ⟨y.val.1, y.property.1⟩) * (x.val.2 * y.val.2) =
      (ψ ⟨x.val.1, x.property.1⟩ * x.val.2) * (ψ ⟨y.val.1, y.property.1⟩ * y.val.2)
    rw [map_mul, mul_assoc, ← mul_assoc (ψ ⟨y.val.1, y.property.1⟩),
      hcomm ⟨y.val.1, y.property.1⟩ ⟨x.val.2, x.property.2⟩]
    simp only [mul_assoc]

private lemma ropeTwist_injective {K P : Type} [Group K] [Group P]
    (M : Subgroup K) (F : Subgroup P) (ψ : M →* P)
    (hcomm : ∀ (m : M) (f : F), ψ m * f.val = f.val * ψ m) :
    Function.Injective (ropeTwist M F ψ hcomm) := by
  rw [injective_iff_map_eq_one]; rintro ⟨⟨m, f⟩, hm, hf⟩ h
  have hm1 : m = 1 := (Prod.mk.inj h).1; subst hm1
  exact Subtype.ext (Prod.ext rfl (by have h2 : ψ 1 * f = 1 := (Prod.mk.inj h).2; simpa using h2))

private lemma prod_hasDecidableMem_twisted {K P : Type} [Group K] [Group P]
    (hWPK : Group.HasSolvableWordProblem K) (hWPP : Group.HasSolvableWordProblem P)
    (M : Subgroup K) [Group.FG M] (hM : Group.HasDecidableMem (M : Set K))
    (F : Subgroup P) (hF : Group.HasDecidableMem (F : Set P))
    (ψ : M →* P) (hcomm : ∀ (m : M) (f : F), ψ m * f.val = f.val * ψ m) :
    Group.HasDecidableMem ((ropeTwist M F ψ hcomm).range : Set (K × P)) := by
  obtain ⟨nK, φK, hφK, _⟩ := id hWPK; obtain ⟨nP, φP, hφP, _⟩ := id hWPP
  have hM_c := (Group.hasDecidableMem_iff_of_surjective hφK).mp hM
  have hF_c := (Group.hasDecidableMem_iff_of_surjective hφP).mp hF
  obtain ⟨liftψ, hliftψ_c, hliftψ_s⟩ := Group.exists_computable_lift_of_fg hφK hφP hWPK hM ψ
  let pK : FreeGroup (Fin nK ⊕ Fin nP) →* FreeGroup (Fin nK) :=
    FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1))
  let pP : FreeGroup (Fin nK ⊕ Fin nP) →* FreeGroup (Fin nP) :=
    FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
  have hpK_c : Computable pK := FreeGroup.computable_lift (Primrec.dom_finite _).to_comp
  have hpP_c : Computable pP := FreeGroup.computable_lift (Primrec.dom_finite _).to_comp
  let φKP : FreeGroup (Fin nK ⊕ Fin nP) →* K × P := (φK.comp pK).prod (φP.comp pP)
  have hL : ∀ w, φKP (FreeGroup.map Sum.inl w) = (φK w, 1) := DFunLike.congr_fun
    (by ext i <;> simp [φKP, pK, pP] : φKP.comp (FreeGroup.map Sum.inl) =
      (MonoidHom.inl K P).comp φK)
  have hR : ∀ w, φKP (FreeGroup.map Sum.inr w) = (1, φP w) := DFunLike.congr_fun
    (by ext i <;> simp [φKP, pK, pP] : φKP.comp (FreeGroup.map Sum.inr) =
      (MonoidHom.inr K P).comp φP)
  have hφKP_surj : Function.Surjective φKP := fun ⟨k, p⟩ ↦ by
    obtain ⟨wK, rfl⟩ := hφK k; obtain ⟨wP, rfl⟩ := hφP p
    exact ⟨FreeGroup.map Sum.inl wK * FreeGroup.map Sum.inr wP, by rw [map_mul, hL, hR]; simp⟩
  rw [Group.hasDecidableMem_iff_of_surjective hφKP_surj]
  refine ((ComputablePred.computable_of_manyOneReducible ⟨pK, hpK_c, fun _ ↦ Iff.rfl⟩ hM_c).and
    (ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ (liftψ (pK w))⁻¹ * pP w, (hliftψ_c.comp hpK_c).inv.mul hpP_c,
        fun _ ↦ Iff.rfl⟩ hF_c)).of_eq fun w ↦ ?_
  change (φK (pK w) ∈ M ∧ φP ((liftψ (pK w))⁻¹ * pP w) ∈ F) ↔
    φKP w ∈ (ropeTwist M F ψ hcomm).range
  refine ⟨fun ⟨hm, hf⟩ ↦ ?_, fun ⟨⟨⟨m, f⟩, hm, hf⟩, heq⟩ ↦ ?_⟩
  · have hf' : (ψ ⟨φK (pK w), hm⟩)⁻¹ * φP (pP w) ∈ F := by
      simpa [map_mul, map_inv, hliftψ_s (pK w) hm] using hf
    exact ⟨⟨(φK (pK w), (ψ ⟨φK (pK w), hm⟩)⁻¹ * φP (pP w)), hm, hf'⟩,
      Prod.ext rfl (by simp [ropeTwist, φKP])⟩
  · have hm_eq : φK (pK w) = m := (Prod.mk.inj heq).1.symm
    have hp_eq : φP (pP w) = ψ ⟨m, hm⟩ * f := (Prod.mk.inj heq).2.symm
    have hmw : φK (pK w) ∈ M := hm_eq ▸ hm
    have hlp : φP (liftψ (pK w)) = ψ ⟨m, hm⟩ := by
      rw [hliftψ_s (pK w) hmw]; congr 1; exact Subtype.ext hm_eq
    exact ⟨hmw, by rw [map_mul, map_inv, hlp, hp_eq, inv_mul_cancel_left]; exact hf⟩

private lemma exists_centerRopeStep {G Kbig E : Type} [Group G] [Group Kbig] [Group E]
    {cExp : Kbig →* Multiplicative ℤ} (cHom : E →* Multiplicative ℤ) (c₀ : E) (hc₀ : cHom c₀ ≠ 1)
    (ι₀ : Kbig × TripleCentralProduct G →* E) (hι₀ : Function.Injective ι₀)
    (hι₀_dec : Group.HasDecidableMem (ι₀.range : Set E))
    (hcHom_ι₀ : cHom.comp ι₀ = cExp.comp (MonoidHom.fst Kbig _))
    (hWPE : Group.HasSolvableWordProblem E)
    (hZ : Subgroup.center E =
      (Subgroup.center G).map (ι₀.comp ((MonoidHom.inr Kbig _).comp tripleEmb₁)))
    (hWPK : Group.HasSolvableWordProblem Kbig)
    (hWPP : Group.HasSolvableWordProblem (TripleCentralProduct G))
    (M : Subgroup Kbig) [Group.FG M] (hM_dec : Group.HasDecidableMem (M : Set Kbig))
    (hM_ker : M ≤ cExp.ker) (F : Subgroup (TripleCentralProduct G)) [Group.FG F]
    (hF_dec : Group.HasDecidableMem (F : Set (TripleCentralProduct G)))
    (hZF : Subgroup.center (TripleCentralProduct G) ≤ F) (ψ : M →* TripleCentralProduct G)
    (hcomm : ∀ (m : M) (f : F), ψ m * f.val = f.val * ψ m) :
    ∃ (E' : Type) (_ : Group E') (ofE : E →* E') (t' : E') (cHom' : E' →* Multiplicative ℤ),
      Function.Injective ofE ∧ Function.Injective (ofE.comp ι₀) ∧
      Group.HasDecidableMem ((ofE.comp ι₀).range : Set E') ∧
      cHom' (ofE c₀) ≠ 1 ∧ cHom'.comp (ofE.comp ι₀) = cExp.comp (MonoidHom.fst Kbig _) ∧
      Group.HasSolvableWordProblem E' ∧
      Subgroup.center E' = (Subgroup.center G).map
        ((ofE.comp ι₀).comp ((MonoidHom.inr Kbig _).comp tripleEmb₁)) ∧
      (∀ m (hm : m ∈ M) f (_ : f ∈ F),
        t' * ofE (ι₀ (m, f)) * t'⁻¹ = ofE (ι₀ (m, ψ ⟨m, hm⟩ * f))) ∧
      (∀ {Q : Type} [Group Q] (qE : E →* Q) (s : Q),
        (∀ m (hm : m ∈ M) f (_ : f ∈ F), s * qE (ι₀ (m, f)) = qE (ι₀ (m, ψ ⟨m, hm⟩ * f)) * s) →
        ∃ qE' : E' →* Q, qE'.comp ofE = qE ∧ qE' t' = s) ∧
      (∀ {Q : Type} [Group Q] (f : E' →* Q) (S : Subgroup Q),
        (∀ x, f (ofE x) ∈ S) → f t' ∈ S → ∀ y, f y ∈ S) := by
  let P₃ := TripleCentralProduct G
  let A₀ : Subgroup (Kbig × P₃) := M.prod F; let A : Subgroup E := A₀.map ι₀
  let B₀' : Subgroup (Kbig × P₃) := (ropeTwist M F ψ hcomm).range
  let B : Subgroup E := B₀'.map ι₀
  let e : A ≃* B := (Subgroup.equivMapOfInjective A₀ ι₀ hι₀).symm.trans
    ((MonoidHom.ofInjective (ropeTwist_injective M F ψ hcomm)).trans
      (Subgroup.equivMapOfInjective B₀' ι₀ hι₀))
  have he_app : ∀ m (hm : m ∈ M) f (hf : f ∈ F),
      (e ⟨ι₀ (m, f), ⟨(m, f), ⟨hm, hf⟩, rfl⟩⟩ : E) = ι₀ (m, ψ ⟨m, hm⟩ * f) := fun m hm f hf ↦ by
    have h1 : (Subgroup.equivMapOfInjective A₀ ι₀ hι₀).symm ⟨ι₀ (m, f), ⟨(m, f), ⟨hm, hf⟩, rfl⟩⟩ =
        ⟨(m, f), hm, hf⟩ := (Subgroup.equivMapOfInjective A₀ ι₀ hι₀).injective
      (by rw [MulEquiv.apply_symm_apply]; exact Subtype.ext rfl)
    change ((Subgroup.equivMapOfInjective B₀' ι₀ hι₀)
      ((MonoidHom.ofInjective (ropeTwist_injective M F ψ hcomm))
        ((Subgroup.equivMapOfInjective A₀ ι₀ hι₀).symm _)) : E) = _
    rw [h1]; rfl
  have : Group.FG (Kbig × P₃) := (hasSolvableWordProblem_prod hWPK hWPP).fg
  have : Group.FG A₀ := Group.fg_of_surjective (f := (Subgroup.prodEquiv M F).symm.toMonoidHom)
    (Subgroup.prodEquiv M F).symm.surjective
  have : Group.FG A := Group.fg_of_surjective
    (f := (Subgroup.equivMapOfInjective A₀ ι₀ hι₀).toMonoidHom)
    (Subgroup.equivMapOfInjective A₀ ι₀ hι₀).surjective
  have hA_dec := hasDecidableMem_map_of_injective hι₀ hWPE hι₀_dec (hM_dec.prod_set hF_dec)
  have hB_dec := hasDecidableMem_map_of_injective hι₀ hWPE hι₀_dec
    (prod_hasDecidableMem_twisted hWPK hWPP M hM_dec F hF_dec ψ hcomm)
  have hcHom_A : ∀ a ∈ A, cHom a = 1 := by
    rintro _ ⟨⟨m, f⟩, ⟨hm, _⟩, rfl⟩
    simpa [MonoidHom.mem_ker.mp (hM_ker hm)] using DFunLike.congr_fun hcHom_ι₀ (m, f)
  have hcHom_B : ∀ b ∈ B, cHom b = 1 := by
    rintro _ ⟨_, ⟨⟨⟨m, f⟩, hm, _⟩, rfl⟩, rfl⟩
    simpa [ropeTwist, MonoidHom.mem_ker.mp (hM_ker hm)] using
      DFunLike.congr_fun hcHom_ι₀ (m, ψ ⟨m, hm⟩ * f)
  let E' := HNNExtension E A B e; let ofE : E →* E' := HNNExtension.of
  have hWP' := hasSolvableWordProblem_hnnExtension A B e hWPE hA_dec hB_dec
  have hof_dec := hasDecidableMem_of_range_hnnExtension A B e hWPE hA_dec hB_dec
  have : Group.FG E := hWPE.fg
  have hZA : Subgroup.center E ≤ A := by
    rw [hZ]; rintro _ ⟨z, hz, rfl⟩
    exact ⟨(1, tripleEmb₁ z),
      ⟨M.one_mem, hZF ((center_tripleCentralProduct (G := G)).symm ▸ ⟨z, hz, rfl⟩)⟩, rfl⟩
  have hZfix : ∀ (z : E) (hz : z ∈ Subgroup.center E), (e ⟨z, hZA hz⟩ : E) = z := by
    intro z hz; rw [hZ] at hz; rcases hz with ⟨g, hg, rfl⟩
    have htg : tripleEmb₁ g ∈ F := hZF ((center_tripleCentralProduct (G := G)).symm ▸ ⟨g, hg, rfl⟩)
    change (e ⟨ι₀ (1, tripleEmb₁ g), _⟩ : E) = ι₀ (1, tripleEmb₁ g)
    rw [he_app 1 M.one_mem _ htg, show (⟨1, M.one_mem⟩ : M) = 1 from rfl, map_one, one_mul]
  have hgap : ∃ g : E, ∀ x : E, x * g * x⁻¹ ∉ A ∧ x * g * x⁻¹ ∉ B := ⟨c₀, fun x ↦ by
    have hcx : cHom (x * c₀ * x⁻¹) ≠ 1 := by
      rw [map_mul, map_mul, map_inv, mul_comm (cHom x) (cHom c₀), mul_inv_cancel_right]; exact hc₀
    exact ⟨fun hA ↦ hcx (hcHom_A _ hA), fun hB ↦ hcx (hcHom_B _ hB)⟩⟩
  have hcHom_rel : ∀ a : A, (1 : Multiplicative ℤ) * cHom a.val = cHom (e a).val * 1 :=
    fun a ↦ by simp [hcHom_A a.val a.property, hcHom_B (e a).val (e a).property]
  let cHom' : E' →* Multiplicative ℤ := HNNExtension.lift cHom 1 hcHom_rel
  have hcH' : cHom'.comp ofE = cHom :=
    MonoidHom.ext fun x ↦ HNNExtension.lift_of (φ := e) cHom 1 hcHom_rel x
  refine ⟨E', inferInstance, ofE, HNNExtension.t, cHom', HNNExtension.of_injective e,
    (HNNExtension.of_injective e).comp hι₀,
    (by
      rw [MonoidHom.range_comp, Subgroup.coe_map]
      exact hasDecidableMem_map_of_injective (HNNExtension.of_injective e) hWP' hof_dec hι₀_dec),
    (by rw [← MonoidHom.comp_apply, hcH']; exact hc₀),
    (by rw [← MonoidHom.comp_assoc, hcH']; exact hcHom_ι₀), hWP',
    (by rw [center_hnnExtension_eq_map_of A B e hZA hZfix hgap, hZ, Subgroup.map_map]; rfl),
    fun m hm f hf ↦ by
      have h1 := HNNExtension.equiv_eq_conj (φ := e) ⟨ι₀ (m, f), ⟨(m, f), ⟨hm, hf⟩, rfl⟩⟩
      rw [he_app m hm f hf] at h1; exact h1.symm,
    fun qE s hrel ↦
      have hrel' : ∀ a : A, s * qE a.val = qE (e a).val * s := by
        rintro ⟨_, ⟨⟨m, f⟩, ⟨hm, hf⟩, rfl⟩⟩; rw [he_app m hm f hf]; exact hrel m hm f hf
      ⟨HNNExtension.lift qE s hrel',
        MonoidHom.ext fun x ↦ HNNExtension.lift_of (φ := e) qE s hrel' x,
        HNNExtension.lift_t (φ := e) qE s hrel'⟩,
    fun f S hof ht y ↦ by
      induction y using HNNExtension.induction_on with
      | of x => exact hof x | t => exact ht
      | mul _ _ a b => rw [map_mul]; exact S.mul_mem a b
      | inv _ a => rw [map_inv]; exact S.inv_mem a⟩

private lemma doubleCopy_map_comm {Kbig P₃ : Type*} [Group Kbig] [Group P₃] {k : ℕ}
    {j₁ j₂ : FreeGroup (Fin k) →* Kbig} (ψ : (j₁.range ⊔ j₂.range : Subgroup Kbig) →* P₃) (f : P₃)
    (h1 : ∀ w, ψ ⟨j₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩ * f =
      f * ψ ⟨j₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩)
    (h2 : ∀ w, ψ ⟨j₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩ * f =
      f * ψ ⟨j₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩) :
    ∀ m : (j₁.range ⊔ j₂.range : Subgroup Kbig), ψ m * f = f * ψ m := by
  let M : Subgroup Kbig := j₁.range ⊔ j₂.range
  let S : Subgroup M := (Subgroup.centralizer {f}).comap ψ
  have hle : M ≤ S.map M.subtype := sup_le
    (by rintro _ ⟨w, rfl⟩; exact ⟨⟨j₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩,
        fun _ h ↦ (Set.mem_singleton_iff.mp h ▸ (h1 w).symm), rfl⟩)
    (by rintro _ ⟨w, rfl⟩; exact ⟨⟨j₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩,
        fun _ h ↦ (Set.mem_singleton_iff.mp h ▸ (h2 w).symm), rfl⟩)
  intro m; obtain ⟨m', hm', heq⟩ := hle m.property
  exact ((Subtype.ext heq.symm : m = m') ▸ hm' f rfl).symm

private lemma conj_eq_of_generators {Q : Type*} [Group Q] {k : ℕ}
    (u v : FreeGroup (Fin k) →* Q) (s : Q) (hcomm : ∀ w₁ w₂, Commute (u w₁) (v w₂))
    (hgen : ∀ i : Fin k, s * u (FreeGroup.of i) * s⁻¹ = u (FreeGroup.of i) * v (FreeGroup.of i)) :
    ∀ w : FreeGroup (Fin k), s * u w * s⁻¹ = u w * v w := by
  let rhs : FreeGroup (Fin k) →* Q :=
    { toFun := fun w ↦ u w * v w, map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ by
        simp only [map_mul, mul_assoc]; rw [← mul_assoc (v w₁), (hcomm w₂ w₁).eq.symm, mul_assoc] }
  exact DFunLike.congr_fun (by ext i; exact hgen i : (MulAut.conj s).toMonoidHom.comp u = rhs)

private lemma hnn_rel_of_doubleCopy_and_factor {Kbig G Q P₃ : Type*}
    [Group Kbig] [Group G] [Group Q] [Group P₃] {k : ℕ}
    (j₁ j₂ : FreeGroup (Fin k) →* Kbig) (embF : G →* P₃)
    (mkG : FreeGroup (Fin k) →* G) (hmkG_surj : Function.Surjective mkG)
    (ψ : (j₁.range ⊔ j₂.range : Subgroup Kbig) →* P₃) (qK : Kbig →* Q) (qP₃ : P₃ →* Q) (s : Q)
    (hKP_comm : ∀ x p, Commute (qK x) (qP₃ p))
    (hψ₁ : ∀ i : Fin k, s * qK (j₁ (FreeGroup.of i)) * s⁻¹ =
      qK (j₁ (FreeGroup.of i)) * qP₃ (ψ ⟨j₁ (FreeGroup.of i), Subgroup.mem_sup_left ⟨_, rfl⟩⟩))
    (hψ₂ : ∀ i : Fin k, s * qK (j₂ (FreeGroup.of i)) * s⁻¹ =
      qK (j₂ (FreeGroup.of i)) * qP₃ (ψ ⟨j₂ (FreeGroup.of i), Subgroup.mem_sup_right ⟨_, rfl⟩⟩))
    (hF : ∀ i : Fin k, s * qP₃ (embF (mkG (FreeGroup.of i))) * s⁻¹ =
      qP₃ (embF (mkG (FreeGroup.of i)))) :
    ∀ (m : Kbig) (hm : m ∈ j₁.range ⊔ j₂.range) (f : P₃) (_hf : f ∈ embF.range),
      s * (qK m * qP₃ f) = (qK m * qP₃ (ψ ⟨m, hm⟩ * f)) * s := by
  let M : Subgroup Kbig := j₁.range ⊔ j₂.range
  have hM_all : ∀ m : M, s * qK m.val * s⁻¹ = qK m.val * qP₃ (ψ m) := by
    let lhsM : M →* Q := (MulAut.conj s).toMonoidHom.comp (qK.comp M.subtype)
    let rhsM : M →* Q :=
      { toFun := fun m ↦ qK m.val * qP₃ (ψ m), map_one' := by simp
        map_mul' := fun m₁ m₂ ↦ by
          simp only [Subgroup.coe_mul, map_mul, mul_assoc]
          rw [← mul_assoc (qP₃ (ψ m₁)), (hKP_comm m₂.val (ψ m₁)).eq.symm, mul_assoc] }
    let u₁ := j₁.codRestrict M (fun w ↦ Subgroup.mem_sup_left ⟨w, rfl⟩)
    let u₂ := j₂.codRestrict M (fun w ↦ Subgroup.mem_sup_right ⟨w, rfl⟩)
    have hle : M ≤ (MonoidHom.eqLocus lhsM rhsM).map M.subtype := sup_le
      (by rintro _ ⟨w, rfl⟩; exact ⟨u₁ w, DFunLike.congr_fun
          (by ext i; exact hψ₁ i : lhsM.comp u₁ = rhsM.comp u₁) w, rfl⟩)
      (by rintro _ ⟨w, rfl⟩; exact ⟨u₂ w, DFunLike.congr_fun
          (by ext i; exact hψ₂ i : lhsM.comp u₂ = rhsM.comp u₂) w, rfl⟩)
    intro m; obtain ⟨m', hm', heq⟩ := hle m.property; exact (Subtype.ext heq.symm : m = m') ▸ hm'
  have hF_all : ∀ f ∈ embF.range, s * qP₃ f * s⁻¹ = qP₃ f := by
    rintro _ ⟨g, rfl⟩; obtain ⟨w, rfl⟩ := hmkG_surj g
    exact DFunLike.congr_fun (by ext i; exact hF i :
      (MulAut.conj s).toMonoidHom.comp (qP₃.comp (embF.comp mkG)) = qP₃.comp (embF.comp mkG)) w
  intro m hm f hf; refine eq_mul_of_mul_inv_eq ?_
  calc s * (qK m * qP₃ f) * s⁻¹ = (s * qK m * s⁻¹) * (s * qP₃ f * s⁻¹) := by group
    _ = (qK m * qP₃ (ψ ⟨m, hm⟩)) * qP₃ f := by rw [hM_all ⟨m, hm⟩, hF_all f hf]
    _ = qK m * qP₃ (ψ ⟨m, hm⟩ * f) := by rw [map_mul, mul_assoc]

private def stepRelSet {k : ℕ} {P : Type*} [Group P] (s : P) (a₁ b₁ a₂ b₂ a₃ : Fin k → P) : Set P :=
  Set.range (fun i ↦ s * a₁ i * s⁻¹ * (b₁ i)⁻¹) ∪ Set.range (fun i ↦ s * a₂ i * s⁻¹ * (b₂ i)⁻¹) ∪
    Set.range (fun i ↦ s * a₃ i * s⁻¹ * (a₃ i)⁻¹)

private lemma stepRelSet_finite {k : ℕ} {P : Type*} [Group P] (s : P)
    (a₁ b₁ a₂ b₂ a₃ : Fin k → P) : (stepRelSet s a₁ b₁ a₂ b₂ a₃).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

private lemma stepRelSet_subset_ker {k : ℕ} {P B : Type*} [Group P] [Group B] (π : P →* B)
    (s : P) (a₁ b₁ a₂ b₂ a₃ : Fin k → P) (h1 : ∀ i, π s * π (a₁ i) * (π s)⁻¹ = π (b₁ i))
    (h2 : ∀ i, π s * π (a₂ i) * (π s)⁻¹ = π (b₂ i))
    (h3 : ∀ i, π s * π (a₃ i) * (π s)⁻¹ = π (a₃ i)) : stepRelSet s a₁ b₁ a₂ b₂ a₃ ⊆ π.ker := by
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;>
    (change π _ = 1; simp only [map_mul, map_inv, h1, h2, h3, mul_inv_cancel])

private lemma stepRelSet_conj {k : ℕ} {P : Type*} [Group P] {W : Subgroup P} [W.Normal]
    (s : P) (a₁ b₁ a₂ b₂ a₃ : Fin k → P) (hsub : stepRelSet s a₁ b₁ a₂ b₂ a₃ ⊆ (W : Set P)) :
    let q := QuotientGroup.mk' W
    (∀ i, q s * q (a₁ i) * (q s)⁻¹ = q (b₁ i)) ∧ (∀ i, q s * q (a₂ i) * (q s)⁻¹ = q (b₂ i)) ∧
    (∀ i, q s * q (a₃ i) * (q s)⁻¹ = q (a₃ i)) := by
  have go : ∀ a b, s * a * s⁻¹ * b⁻¹ ∈ W →
      QuotientGroup.mk' W s * QuotientGroup.mk' W a * (QuotientGroup.mk' W s)⁻¹ =
        QuotientGroup.mk' W b := fun a b h ↦ by
    have h1 : QuotientGroup.mk' W (s * a * s⁻¹ * b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    simp only [map_mul, map_inv] at h1; exact mul_inv_eq_one.mp h1
  exact ⟨fun i ↦ go _ _ (hsub (Or.inl (Or.inl ⟨i, rfl⟩))),
    fun i ↦ go _ _ (hsub (Or.inl (Or.inr ⟨i, rfl⟩))), fun i ↦ go _ _ (hsub (Or.inr ⟨i, rfl⟩))⟩

private structure DoubleCopyIn (Kbig : Type) [Group Kbig] {k : ℕ}
    (cExp : Kbig →* Multiplicative ℤ) (H : Subgroup (FreeGroup (Fin k))) where
  u₁ : FreeGroup (Fin k) →* Kbig
  u₂ : FreeGroup (Fin k) →* Kbig
  heq : ∀ u ∈ H, u₁ u = u₂ u
  instFG : Group.FG (u₁.range ⊔ u₂.range : Subgroup Kbig)
  hdec : Group.HasDecidableMem ((u₁.range ⊔ u₂.range : Subgroup Kbig) : Set Kbig)
  hker : u₁.range ⊔ u₂.range ≤ cExp.ker
  lift : ∀ {Q : Type} [Group Q] (ψ₁ ψ₂ : FreeGroup (Fin k) →* Q), (∀ h ∈ H, ψ₁ h = ψ₂ h) →
    ∃ ψ : (u₁.range ⊔ u₂.range : Subgroup Kbig) →* Q,
      (∀ w, ψ ⟨u₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩ = ψ₁ w) ∧
      (∀ w, ψ ⟨u₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩ = ψ₂ w)

private lemma mkDoubleCopyIn {k : ℕ} {K Kbig : Type} [Group K] [Group Kbig]
    {ι : FreeGroup (Fin k) →* K} {L : Subgroup K} {H : Subgroup (FreeGroup (Fin k))}
    (hι : Function.Injective ι) (hinf : ι.range ⊓ L = H.map ι)
    (emb : HNNExtension K L L (MulEquiv.refl L) →* Kbig) (hemb : Function.Injective emb)
    (cExp : Kbig →* Multiplicative ℤ) (hcExp : cExp.comp emb = 1)
    (hdec : Group.HasDecidableMem ((((HNNExtension.of.comp ι : FreeGroup (Fin k) →*
        HNNExtension K L L (MulEquiv.refl L)).range ⊔
        ((MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp (HNNExtension.of.comp ι)).range :
        Subgroup _).map emb : Subgroup Kbig) : Set Kbig)) :
    Nonempty (DoubleCopyIn Kbig cExp H) := by
  let j₁ : FreeGroup (Fin k) →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
  let j₂ : FreeGroup (Fin k) →* HNNExtension K L L (MulEquiv.refl L) :=
    (MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁
  let u₁ := emb.comp j₁; let u₂ := emb.comp j₂
  have hcomm : ∀ u ∈ H, j₁ u = j₂ u := fun u hu ↦ by
    have hL : ι u ∈ L := (show ι u ∈ ι.range ⊓ L from hinf ▸ ⟨u, hu, rfl⟩).2
    simpa [j₁, j₂] using HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι u, hL⟩
  have hmap : (j₁.range ⊔ j₂.range).map emb = u₁.range ⊔ u₂.range := by
    simp only [Subgroup.map_sup, MonoidHom.map_range]; rfl
  refine ⟨⟨u₁, u₂, fun u hu ↦ congrArg emb (hcomm u hu),
    fg_sup (Group.fg_of_surjective u₁.rangeRestrict_surjective)
      (Group.fg_of_surjective u₂.rangeRestrict_surjective),
    hmap ▸ hdec, by rw [← hmap]; rintro _ ⟨x, _, rfl⟩; exact DFunLike.congr_fun hcExp x,
    fun ψ₁ ψ₂ hψ ↦ by
      obtain ⟨ψ₀, h1, h2⟩ := exists_doubleCopy_hom hι hinf ψ₁ ψ₂ hψ
      let e := (Subgroup.equivMapOfInjective (j₁.range ⊔ j₂.range) emb hemb).trans
        (MulEquiv.subgroupCongr hmap)
      refine ⟨ψ₀.comp e.symm.toMonoidHom, fun w ↦ ?_, fun w ↦ ?_⟩
      · have h : e ⟨j₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩ =
            ⟨u₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩ :=
          Subtype.ext rfl
        change ψ₀ (e.symm _) = _; rw [← h, e.symm_apply_apply]; exact h1 w
      · have h : e ⟨j₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩ =
            ⟨u₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩ :=
          Subtype.ext rfl
        change ψ₀ (e.symm _) = _; rw [← h, e.symm_apply_apply]; exact h2 w⟩⟩

private structure RopeTowerData {k : ℕ} (rels : Set (FreeGroup (Fin k))) where
  Kbig : Type
  instKbig : Group Kbig
  instFPKbig : Group.IsFinitelyPresented Kbig
  hWPKbig : Group.HasSolvableWordProblem Kbig
  hWPG : Group.HasSolvableWordProblem (PresentedGroup rels)
  hZG_dec : Group.HasDecidableMem
    (Subgroup.center (PresentedGroup rels) : Set (PresentedGroup rels))
  cExp : Kbig →* Multiplicative ℤ
  c₀ : Kbig
  hc₀ : cExp c₀ ≠ 1
  hZB₀ : Subgroup.center (Kbig × TripleCentralProduct (PresentedGroup rels)) =
    (Subgroup.center (PresentedGroup rels)).map
      ((MonoidHom.inr Kbig (TripleCentralProduct (PresentedGroup rels))).comp tripleEmb₁)
  dN : DoubleCopyIn Kbig cExp (Subgroup.normalClosure rels)
  dZ : DoubleCopyIn Kbig cExp ((Subgroup.center (PresentedGroup rels)).comap
    (PresentedGroup.mk rels))

private lemma center_le_tripleEmb {G : Type u} [Group G] :
    Subgroup.center (TripleCentralProduct G) ≤ tripleEmb₁.range ∧
    Subgroup.center (TripleCentralProduct G) ≤ tripleEmb₂.range ∧
    Subgroup.center (TripleCentralProduct G) ≤ tripleEmb₃.range := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [center_tripleCentralProduct]
  · rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, (tripleEmb_eq_of_mem_center hz).1.symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ((tripleEmb_eq_of_mem_center hz).1.trans (tripleEmb_eq_of_mem_center hz).2).symm⟩

private lemma exists_ropeStage5_fp {k : ℕ} {rels : Set (FreeGroup (Fin k))}
    (D : RopeTowerData rels) :
    let _ := D.instKbig
    ∃ (E₅ : Type) (_ : Group E₅) (_ : Group.IsFinitelyPresented E₅)
      (ι₅ : D.Kbig × TripleCentralProduct (PresentedGroup rels) →* E₅),
      Function.Injective ι₅ ∧ Group.HasSolvableWordProblem E₅ ∧
      Subgroup.center E₅ = (Subgroup.center (PresentedGroup rels)).map
        (ι₅.comp ((MonoidHom.inr D.Kbig _).comp tripleEmb₁)) := by
  let _ := D.instKbig; have := D.instFPKbig; have := D.dN.instFG; have := D.dZ.instFG
  let G := PresentedGroup rels; let mkG : FreeGroup (Fin k) →* G := PresentedGroup.mk rels
  have hmkG_surj : Function.Surjective mkG := QuotientGroup.mk'_surjective _
  let P₃ := TripleCentralProduct G; let Fk := FreeGroup (Fin k)
  have : Group.FG G := D.hWPG.fg
  have : Group.FG (tripleEmb₁ : G →* P₃).range :=
    Group.fg_of_surjective tripleEmb₁.rangeRestrict_surjective
  have : Group.FG (tripleEmb₂ : G →* P₃).range :=
    Group.fg_of_surjective tripleEmb₂.rangeRestrict_surjective
  have : Group.FG (tripleEmb₃ : G →* P₃).range :=
    Group.fg_of_surjective tripleEmb₃.rangeRestrict_surjective
  have hWPP₃ := hasSolvableWordProblem_tripleCentralProduct D.hWPG D.hZG_dec
  have hkerN : ∀ w ∈ Subgroup.normalClosure rels, mkG w = 1 :=
    fun w hw ↦ (QuotientGroup.eq_one_iff w).mpr hw
  obtain ⟨ψ₁, hψ₁_1, hψ₁_2⟩ := D.dN.lift (tripleEmb₁.comp mkG) 1
    (fun h hh ↦ by simp [hkerN h hh, mem_centralTripleKer_iff])
  obtain ⟨ψ₂, hψ₂_1, hψ₂_2⟩ := D.dN.lift (tripleEmb₂.comp mkG) 1
    (fun h hh ↦ by simp [hkerN h hh, mem_centralTripleKer_iff])
  obtain ⟨ψ₃, hψ₃_1, hψ₃_2⟩ := D.dN.lift (tripleEmb₃.comp mkG) 1
    (fun h hh ↦ by simp [hkerN h hh, mem_centralTripleKer_iff])
  obtain ⟨ψ₄, hψ₄_1, hψ₄_2⟩ := D.dZ.lift (tripleEmb₁.comp mkG) (tripleEmb₂.comp mkG)
    (fun h hh ↦ (tripleEmb_eq_of_mem_center hh).1)
  obtain ⟨ψ₅, hψ₅_1, hψ₅_2⟩ := D.dZ.lift (tripleEmb₂.comp mkG) (tripleEmb₃.comp mkG)
    (fun h hh ↦ (tripleEmb_eq_of_mem_center hh).2)
  let MN' : Subgroup D.Kbig := D.dN.u₁.range ⊔ D.dN.u₂.range
  let MZ' : Subgroup D.Kbig := D.dZ.u₁.range ⊔ D.dZ.u₂.range
  have hWP₀ := hasSolvableWordProblem_prod D.hWPKbig hWPP₃
  have hι₀_dec : Group.HasDecidableMem
      ((MonoidHom.id (D.Kbig × P₃)).range : Set (D.Kbig × P₃)) := by
    have : Group.FG (D.Kbig × P₃) := hWP₀.fg
    rw [show ((MonoidHom.id (D.Kbig × P₃)).range : Set (D.Kbig × P₃)) = Set.univ by ext; simp]
    exact Group.hasDecidableMem_univ
  obtain ⟨E₁, _, of₁, t₁, cH₁, _, hι₁, hι₁_d, hc1, hc1_ι, hWP₁, hZ₁, hcj₁, hlf₁, hgn₁⟩ :=
    exists_centerRopeStep (D.cExp.comp (MonoidHom.fst D.Kbig P₃)) (D.c₀, 1) (by simpa using D.hc₀)
      (MonoidHom.id _) Function.injective_id hι₀_dec rfl hWP₀ D.hZB₀ D.hWPKbig hWPP₃ MN' D.dN.hdec
      D.dN.hker tripleEmb₃.range (hasDecidableMem_tripleEmb₃_range D.hWPG D.hZG_dec)
      center_le_tripleEmb.2.2 ψ₁ (fun m ⟨_, _, rfl⟩ ↦ doubleCopy_map_comm ψ₁ _
        (fun _ ↦ by rw [hψ₁_1]; exact tripleEmb₁_mul_tripleEmb₃_comm _ _)
        (fun _ ↦ by rw [hψ₁_2]; simp) m)
  obtain ⟨E₂, _, of₂, t₂, cH₂, _, hι₂, hι₂_d, hc2, hc2_ι, hWP₂, hZ₂, hcj₂, hlf₂, hgn₂⟩ :=
    exists_centerRopeStep cH₁ (of₁ (D.c₀, 1)) hc1 (of₁.comp (MonoidHom.id _)) hι₁ hι₁_d hc1_ι
      hWP₁ hZ₁ D.hWPKbig hWPP₃ MN' D.dN.hdec D.dN.hker tripleEmb₁.range
      (hasDecidableMem_tripleEmb₁_range D.hWPG D.hZG_dec) center_le_tripleEmb.1 ψ₂
      (fun m ⟨_, _, rfl⟩ ↦ doubleCopy_map_comm ψ₂ _
        (fun _ ↦ by rw [hψ₂_1]; exact (tripleEmb₁_mul_tripleEmb₂_comm _ _).symm)
        (fun _ ↦ by rw [hψ₂_2]; simp) m)
  obtain ⟨E₃, _, of₃, t₃, cH₃, _, hι₃, hι₃_d, hc3, hc3_ι, hWP₃, hZ₃, hcj₃, hlf₃, hgn₃⟩ :=
    exists_centerRopeStep cH₂ (of₂ (of₁ (D.c₀, 1))) hc2 (of₂.comp (of₁.comp (MonoidHom.id _)))
      hι₂ hι₂_d hc2_ι hWP₂ hZ₂ D.hWPKbig hWPP₃ MN' D.dN.hdec D.dN.hker tripleEmb₂.range
      (hasDecidableMem_tripleEmb₂_range D.hWPG D.hZG_dec) center_le_tripleEmb.2.1 ψ₃
      (fun m ⟨_, _, rfl⟩ ↦ doubleCopy_map_comm ψ₃ _
        (fun _ ↦ by rw [hψ₃_1]; exact (tripleEmb₂_mul_tripleEmb₃_comm _ _).symm)
        (fun _ ↦ by rw [hψ₃_2]; simp) m)
  obtain ⟨E₄, _, of₄, t₄, cH₄, _, hι₄, hι₄_d, hc4, hc4_ι, hWP₄, hZ₄, hcj₄, hlf₄, hgn₄⟩ :=
    exists_centerRopeStep cH₃ (of₃ (of₂ (of₁ (D.c₀, 1)))) hc3
      (of₃.comp (of₂.comp (of₁.comp (MonoidHom.id _)))) hι₃ hι₃_d hc3_ι hWP₃ hZ₃ D.hWPKbig hWPP₃
      MZ' D.dZ.hdec D.dZ.hker tripleEmb₃.range (hasDecidableMem_tripleEmb₃_range D.hWPG D.hZG_dec)
      center_le_tripleEmb.2.2 ψ₄ (fun m ⟨_, _, rfl⟩ ↦ doubleCopy_map_comm ψ₄ _
        (fun _ ↦ by rw [hψ₄_1]; exact tripleEmb₁_mul_tripleEmb₃_comm _ _)
        (fun _ ↦ by rw [hψ₄_2]; exact tripleEmb₂_mul_tripleEmb₃_comm _ _) m)
  obtain ⟨E₅, _, of₅, t₅, _, _, hι₅, _, _, _, hWP₅, hZ₅, hcj₅, hlf₅, hgn₅⟩ :=
    exists_centerRopeStep cH₄ (of₄ (of₃ (of₂ (of₁ (D.c₀, 1))))) hc4
      (of₄.comp (of₃.comp (of₂.comp (of₁.comp (MonoidHom.id _))))) hι₄ hι₄_d hc4_ι hWP₄ hZ₄
      D.hWPKbig hWPP₃ MZ' D.dZ.hdec D.dZ.hker tripleEmb₁.range
      (hasDecidableMem_tripleEmb₁_range D.hWPG D.hZG_dec) center_le_tripleEmb.1 ψ₅
      (fun m ⟨_, _, rfl⟩ ↦ doubleCopy_map_comm ψ₅ _
        (fun _ ↦ by rw [hψ₅_1]; exact (tripleEmb₁_mul_tripleEmb₂_comm _ _).symm)
        (fun _ ↦ by rw [hψ₅_2]; exact (tripleEmb₁_mul_tripleEmb₃_comm _ _).symm) m)
  let ι₅ : D.Kbig × P₃ →* E₅ :=
    of₅.comp (of₄.comp (of₃.comp (of₂.comp (of₁.comp (MonoidHom.id _)))))
  have hFP₅ : Group.IsFinitelyPresented E₅ := by
    let P₀ := (D.Kbig × (Fk × Fk × Fk)) ∗ FreeGroup (Fin 5)
    have : Group.IsFinitelyPresented (Fk × Fk × Fk) :=
      @isFinitelyPresented_prod Fk (Fk × Fk) _ _ _ (@isFinitelyPresented_prod Fk Fk _ _ _ _)
    have : Group.IsFinitelyPresented (D.Kbig × (Fk × Fk × Fk)) := isFinitelyPresented_prod
    have : Group.IsFinitelyPresented P₀ := isFinitelyPresented_coprod
    let f₁₅ : E₁ →* E₅ := of₅.comp (of₄.comp (of₃.comp of₂))
    let f₂₅ : E₂ →* E₅ := of₅.comp (of₄.comp of₃)
    let f₃₅ : E₃ →* E₅ := of₅.comp of₄
    let tVec : Fin 5 → E₅ := ![f₁₅ t₁, f₂₅ t₂, f₃₅ t₃, of₅ t₄, t₅]
    let mkP₃ : Fk × Fk × Fk →* P₃ :=
      (QuotientGroup.mk' (centralTripleKer G)).comp (mkG.prodMap (mkG.prodMap mkG))
    let π : P₀ →* E₅ := Monoid.Coprod.lift (ι₅.comp ((MonoidHom.id D.Kbig).prodMap mkP₃))
      (FreeGroup.lift tVec)
    have hπs : ∀ r : Fin 5, π (Monoid.Coprod.inr (FreeGroup.of r)) = tVec r := fun r ↦ by
      dsimp only [π]; rw [Monoid.Coprod.lift_apply_inr]; simp
    have hπ_surj : Function.Surjective π := by
      have hbase : ∀ x : D.Kbig × P₃, ι₅ x ∈ π.range := fun ⟨x, p⟩ ↦ by
        obtain ⟨⟨g₁, g₂, g₃⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralTripleKer G) p
        obtain ⟨w₁, rfl⟩ := hmkG_surj g₁; obtain ⟨w₂, rfl⟩ := hmkG_surj g₂
        obtain ⟨w₃, rfl⟩ := hmkG_surj g₃; exact ⟨Monoid.Coprod.inl (x, w₁, w₂, w₃), rfl⟩
      exact hgn₅ (MonoidHom.id E₅) π.range (hgn₄ of₅ π.range (hgn₃ f₃₅ π.range (hgn₂ f₂₅ π.range
        (hgn₁ f₁₅ π.range hbase ⟨_, hπs 0⟩) ⟨_, hπs 1⟩) ⟨_, hπs 2⟩) ⟨_, hπs 3⟩) ⟨_, hπs 4⟩
    let inK : D.Kbig →* P₀ := Monoid.Coprod.inl.comp (MonoidHom.inl D.Kbig (Fk × Fk × Fk))
    let inF₁ : Fk →* P₀ := Monoid.Coprod.inl.comp
      ((MonoidHom.inr D.Kbig (Fk × Fk × Fk)).comp (MonoidHom.inl Fk (Fk × Fk)))
    let inF₂ : Fk →* P₀ := Monoid.Coprod.inl.comp
      ((MonoidHom.inr D.Kbig (Fk × Fk × Fk)).comp
        ((MonoidHom.inr Fk (Fk × Fk)).comp (MonoidHom.inl Fk Fk)))
    let inF₃ : Fk →* P₀ := Monoid.Coprod.inl.comp
      ((MonoidHom.inr D.Kbig (Fk × Fk × Fk)).comp
        ((MonoidHom.inr Fk (Fk × Fk)).comp (MonoidHom.inr Fk Fk)))
    let sL : Fin 5 → P₀ := fun r ↦ Monoid.Coprod.inr (FreeGroup.of r)
    let gN₁ := fun i ↦ inK (D.dN.u₁ (FreeGroup.of i))
    let gN₂ := fun i ↦ inK (D.dN.u₂ (FreeGroup.of i))
    let gZ₁ := fun i ↦ inK (D.dZ.u₁ (FreeGroup.of i))
    let gZ₂ := fun i ↦ inK (D.dZ.u₂ (FreeGroup.of i))
    let gF₁ := fun i ↦ inF₁ (FreeGroup.of i); let gF₂ := fun i ↦ inF₂ (FreeGroup.of i)
    let gF₃ := fun i ↦ inF₃ (FreeGroup.of i)
    let relSet : Set P₀ :=
      stepRelSet (sL 0) gN₁ (fun i ↦ gN₁ i * gF₁ i) gN₂ gN₂ gF₃ ∪
      stepRelSet (sL 1) gN₁ (fun i ↦ gN₁ i * gF₂ i) gN₂ gN₂ gF₁ ∪
      stepRelSet (sL 2) gN₁ (fun i ↦ gN₁ i * gF₃ i) gN₂ gN₂ gF₂ ∪
      stepRelSet (sL 3) gZ₁ (fun i ↦ gZ₁ i * gF₁ i) gZ₂ (fun i ↦ gZ₂ i * gF₂ i) gF₃ ∪
      stepRelSet (sL 4) gZ₁ (fun i ↦ gZ₁ i * gF₂ i) gZ₂ (fun i ↦ gZ₂ i * gF₃ i) gF₁
    refine Group.IsFinitelyPresented.of_surjective π hπ_surj
      ⟨relSet, ((((stepRelSet_finite ..).union (stepRelSet_finite ..)).union
        (stepRelSet_finite ..)).union (stepRelSet_finite ..)).union (stepRelSet_finite ..), ?_⟩
    set W := Subgroup.normalClosure relSet
    have hconj0 : ∀ m hm f hf, tVec 0 * ι₅ (m, f) * (tVec 0)⁻¹ = ι₅ (m, ψ₁ ⟨m, hm⟩ * f) :=
      fun m hm f hf ↦ by
        simpa [f₁₅, ι₅, tVec] using congrArg f₁₅ (hcj₁ m hm f hf)
    have hconj1 : ∀ m hm f hf, tVec 1 * ι₅ (m, f) * (tVec 1)⁻¹ = ι₅ (m, ψ₂ ⟨m, hm⟩ * f) :=
      fun m hm f hf ↦ by
        simpa [f₂₅, ι₅, tVec] using congrArg f₂₅ (hcj₂ m hm f hf)
    have hconj2 : ∀ m hm f hf, tVec 2 * ι₅ (m, f) * (tVec 2)⁻¹ = ι₅ (m, ψ₃ ⟨m, hm⟩ * f) :=
      fun m hm f hf ↦ by
        simpa [f₃₅, ι₅, tVec] using congrArg f₃₅ (hcj₃ m hm f hf)
    have hconj3 : ∀ m hm f hf, tVec 3 * ι₅ (m, f) * (tVec 3)⁻¹ = ι₅ (m, ψ₄ ⟨m, hm⟩ * f) :=
      fun m hm f hf ↦ by
        simpa [ι₅, tVec] using congrArg of₅ (hcj₄ m hm f hf)
    have hpair : ∀ (x : D.Kbig) (p : P₃), ι₅ (x, 1) * ι₅ (1, p) = ι₅ (x, p) :=
      fun x p ↦ by rw [← map_mul]; simp
    have hπK : ∀ x : D.Kbig, π (inK x) = ι₅ (x, 1) := fun x ↦ by
      dsimp only [π, inK]; rw [MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inl]; simp
    have hπF₁ : ∀ w : Fk, π (inF₁ w) = ι₅ (1, tripleEmb₁ (mkG w)) := fun w ↦ by
      dsimp only [π, inF₁]; rw [MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inl]
      simp [mkP₃, tripleEmb₁_apply, Prod.map]
    have hπF₂ : ∀ w : Fk, π (inF₂ w) = ι₅ (1, tripleEmb₂ (mkG w)) := fun w ↦ by
      dsimp only [π, inF₂]; rw [MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inl]
      simp [mkP₃, tripleEmb₂_apply]
    have hπF₃ : ∀ w : Fk, π (inF₃ w) = ι₅ (1, tripleEmb₃ (mkG w)) := fun w ↦ by
      dsimp only [π, inF₃]; rw [MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inl]
      simp [mkP₃, tripleEmb₃_apply]
    have mkRel : ∀ {M : Subgroup D.Kbig} {F : Subgroup P₃} {ψ : M →* P₃} (r : Fin 5)
        (hconj : ∀ m hm f (_ : f ∈ F), tVec r * ι₅ (m, f) * (tVec r)⁻¹ = ι₅ (m, ψ ⟨m, hm⟩ * f))
        {u₁ u₂ : Fk →* D.Kbig} (hu₁ : ∀ w, u₁ w ∈ M) (hu₂ : ∀ w, u₂ w ∈ M)
        {b₁ b₂ a₃ : Fin k → P₀}
        (h1 : ∀ i, π (b₁ i) = ι₅ (u₁ (FreeGroup.of i), ψ ⟨u₁ (FreeGroup.of i), hu₁ _⟩))
        (h2 : ∀ i, π (b₂ i) = ι₅ (u₂ (FreeGroup.of i), ψ ⟨u₂ (FreeGroup.of i), hu₂ _⟩))
        (h3 : ∀ i, ∃ f ∈ F, π (a₃ i) = ι₅ (1, f)),
        stepRelSet (sL r) (fun i ↦ inK (u₁ (FreeGroup.of i))) b₁
          (fun i ↦ inK (u₂ (FreeGroup.of i))) b₂ a₃ ⊆ π.ker :=
      fun {M F ψ} r hconj {u₁ u₂} hu₁ hu₂ {b₁ b₂ a₃} h1 h2 h3 ↦
      stepRelSet_subset_ker π (sL r) _ _ _ _ _
        (fun i ↦ by rw [hπs, hπK, h1]; exact (hconj _ (hu₁ _) 1 F.one_mem).trans (by rw [mul_one]))
        (fun i ↦ by rw [hπs, hπK, h2]; exact (hconj _ (hu₂ _) 1 F.one_mem).trans (by rw [mul_one]))
        (fun i ↦ by obtain ⟨f, hf, hfi⟩ := h3 i; rw [hπs, hfi]
                    exact (hconj 1 M.one_mem f hf).trans
                      (by rw [show (⟨1, M.one_mem⟩ : M) = 1 from rfl, map_one, one_mul]))
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
    · refine Set.union_subset
        (Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_
      · exact mkRel 0 hconj0 (fun _ ↦ Subgroup.mem_sup_left ⟨_, rfl⟩)
          (fun _ ↦ Subgroup.mem_sup_right ⟨_, rfl⟩)
          (fun i ↦ by rw [map_mul, hπK, hπF₁, hψ₁_1]; exact hpair _ _)
          (fun i ↦ by rw [hπK, hψ₁_2]; rfl) (fun i ↦ ⟨_, ⟨_, rfl⟩, hπF₃ _⟩)
      · exact mkRel 1 hconj1 (fun _ ↦ Subgroup.mem_sup_left ⟨_, rfl⟩)
          (fun _ ↦ Subgroup.mem_sup_right ⟨_, rfl⟩)
          (fun i ↦ by rw [map_mul, hπK, hπF₂, hψ₂_1]; exact hpair _ _)
          (fun i ↦ by rw [hπK, hψ₂_2]; rfl) (fun i ↦ ⟨_, ⟨_, rfl⟩, hπF₁ _⟩)
      · exact mkRel 2 hconj2 (fun _ ↦ Subgroup.mem_sup_left ⟨_, rfl⟩)
          (fun _ ↦ Subgroup.mem_sup_right ⟨_, rfl⟩)
          (fun i ↦ by rw [map_mul, hπK, hπF₃, hψ₃_1]; exact hpair _ _)
          (fun i ↦ by rw [hπK, hψ₃_2]; rfl) (fun i ↦ ⟨_, ⟨_, rfl⟩, hπF₂ _⟩)
      · exact mkRel 3 hconj3 (fun _ ↦ Subgroup.mem_sup_left ⟨_, rfl⟩)
          (fun _ ↦ Subgroup.mem_sup_right ⟨_, rfl⟩)
          (fun i ↦ by rw [map_mul, hπK, hπF₁, hψ₄_1]; exact hpair _ _)
          (fun i ↦ by rw [map_mul, hπK, hπF₂, hψ₄_2]; exact hpair _ _)
          (fun i ↦ ⟨_, ⟨_, rfl⟩, hπF₃ _⟩)
      · exact mkRel 4 hcj₅ (fun _ ↦ Subgroup.mem_sup_left ⟨_, rfl⟩)
          (fun _ ↦ Subgroup.mem_sup_right ⟨_, rfl⟩)
          (fun i ↦ by rw [map_mul, hπK, hπF₂, hψ₅_1]; exact hpair _ _)
          (fun i ↦ by rw [map_mul, hπK, hπF₃, hψ₅_2]; exact hpair _ _)
          (fun i ↦ ⟨_, ⟨_, rfl⟩, hπF₁ _⟩)
    · intro w hw
      let Q := P₀ ⧸ W; let q : P₀ →* Q := QuotientGroup.mk' W
      let qK := q.comp inK; let qF₁ := q.comp inF₁; let qF₂ := q.comp inF₂; let qF₃ := q.comp inF₃
      let qs : Fin 5 → Q := fun r ↦ q (sL r)
      have hsubW : relSet ⊆ (W : Set P₀) := Subgroup.subset_normalClosure
      have hRm : ∀ {s a b c : P₀}, q s * q a * (q s)⁻¹ = q (b * c) →
          q s * q a * (q s)⁻¹ = q b * q c := fun h ↦ h.trans (map_mul q _ _)
      obtain ⟨hR0, hR1, hR2⟩ := stepRelSet_conj (W := W) (sL 0) gN₁ (fun i ↦ gN₁ i * gF₁ i) gN₂ gN₂
        gF₃ (fun _ hx ↦ hsubW (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
      obtain ⟨hR3, hR4, hR5⟩ := stepRelSet_conj (W := W) (sL 1) gN₁ (fun i ↦ gN₁ i * gF₂ i) gN₂ gN₂
        gF₁ (fun _ hx ↦ hsubW (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
      obtain ⟨hR6, hR7, hR8⟩ := stepRelSet_conj (W := W) (sL 2) gN₁ (fun i ↦ gN₁ i * gF₃ i) gN₂ gN₂
        gF₂ (fun _ hx ↦ hsubW (Or.inl (Or.inl (Or.inr hx))))
      obtain ⟨hR9, hR10, hR11⟩ := stepRelSet_conj (W := W) (sL 3) gZ₁ (fun i ↦ gZ₁ i * gF₁ i)
        gZ₂ (fun i ↦ gZ₂ i * gF₂ i) gF₃ (fun _ hx ↦ hsubW (Or.inl (Or.inr hx)))
      obtain ⟨hR12, hR13, hR14⟩ := stepRelSet_conj (W := W) (sL 4) gZ₁ (fun i ↦ gZ₁ i * gF₂ i)
        gZ₂ (fun i ↦ gZ₂ i * gF₃ i) gF₁ (fun _ hx ↦ hsubW (Or.inr hx))
      have hcm : ∀ {a b : P₀}, a * b = b * a → Commute (q a) (q b) := fun {a b} h ↦ by
        change q a * q b = q b * q a; rw [← map_mul, ← map_mul, h]
      have hcKF₁ : ∀ x u, Commute (qK x) (qF₁ u) := fun _ _ ↦ hcm (by simp [inK, inF₁, ← map_mul])
      have hcKF₂ : ∀ x u, Commute (qK x) (qF₂ u) := fun _ _ ↦ hcm (by simp [inK, inF₂, ← map_mul])
      have hcKF₃ : ∀ x u, Commute (qK x) (qF₃ u) := fun _ _ ↦ hcm (by simp [inK, inF₃, ← map_mul])
      have hcF₁₂ : ∀ u v, Commute (qF₁ u) (qF₂ v) := fun _ _ ↦ hcm (by simp [inF₁, inF₂, ← map_mul])
      have hcF₁₃ : ∀ u v, Commute (qF₁ u) (qF₃ v) := fun _ _ ↦ hcm (by simp [inF₁, inF₃, ← map_mul])
      have hcF₂₃ : ∀ u v, Commute (qF₂ u) (qF₃ v) := fun _ _ ↦ hcm (by simp [inF₂, inF₃, ← map_mul])
      have hconjEq : ∀ {H : Subgroup Fk} (d : DoubleCopyIn D.Kbig D.cExp H) (qFa qFb : Fk →* Q)
          (r : Fin 5), (∀ x u, Commute (qK x) (qFa u)) → (∀ x u, Commute (qK x) (qFb u)) →
          (∀ i, qs r * qK (d.u₁ (FreeGroup.of i)) * (qs r)⁻¹ =
            qK (d.u₁ (FreeGroup.of i)) * qFa (FreeGroup.of i)) →
          (∀ i, qs r * qK (d.u₂ (FreeGroup.of i)) * (qs r)⁻¹ =
            qK (d.u₂ (FreeGroup.of i)) * qFb (FreeGroup.of i)) →
          ∀ u ∈ H, qFa u = qFb u := fun d qFa qFb r hca hcb h1 h2 u hu ↦ by
        have ha := conj_eq_of_generators (qK.comp d.u₁) qFa (qs r) (fun _ _ ↦ hca _ _) h1 u
        have hb := conj_eq_of_generators (qK.comp d.u₂) qFb (qs r) (fun _ _ ↦ hcb _ _) h2 u
        simp only [MonoidHom.comp_apply] at ha hb; rw [d.heq u hu] at ha
        exact mul_left_cancel (a := qK (d.u₂ u)) (ha.symm.trans hb)
      let qG₁ : G →* Q := QuotientGroup.lift _ qF₁ (fun u hu ↦ hconjEq D.dN qF₁ 1 0 hcKF₁
        (fun _ _ ↦ by simp) (fun i ↦ hRm (hR0 i))
        (fun i ↦ by rw [MonoidHom.one_apply, mul_one]; exact hR1 i) u hu)
      let qG₂ : G →* Q := QuotientGroup.lift _ qF₂ (fun u hu ↦ hconjEq D.dN qF₂ 1 1 hcKF₂
        (fun _ _ ↦ by simp) (fun i ↦ hRm (hR3 i))
        (fun i ↦ by rw [MonoidHom.one_apply, mul_one]; exact hR4 i) u hu)
      let qG₃ : G →* Q := QuotientGroup.lift _ qF₃ (fun u hu ↦ hconjEq D.dN qF₃ 1 2 hcKF₃
        (fun _ _ ↦ by simp) (fun i ↦ hRm (hR6 i))
        (fun i ↦ by rw [MonoidHom.one_apply, mul_one]; exact hR7 i) u hu)
      have hcG₁₂ : ∀ a b : G, Commute (qG₁ a) (qG₂ b) := fun a b ↦ by
        obtain ⟨u, rfl⟩ := hmkG_surj a; obtain ⟨v, rfl⟩ := hmkG_surj b; exact hcF₁₂ u v
      have hcG₁₃ : ∀ a b : G, Commute (qG₁ a) (qG₃ b) := fun a b ↦ by
        obtain ⟨u, rfl⟩ := hmkG_surj a; obtain ⟨v, rfl⟩ := hmkG_surj b; exact hcF₁₃ u v
      have hcG₂₃ : ∀ a b : G, Commute (qG₂ a) (qG₃ b) := fun a b ↦ by
        obtain ⟨u, rfl⟩ := hmkG_surj a; obtain ⟨v, rfl⟩ := hmkG_surj b; exact hcF₂₃ u v
      have hqG_Z12 : ∀ z ∈ Subgroup.center G, qG₁ z = qG₂ z := fun z hz ↦ by
        obtain ⟨u, rfl⟩ := hmkG_surj z
        exact hconjEq D.dZ qF₁ qF₂ 3 hcKF₁ hcKF₂ (fun i ↦ hRm (hR9 i)) (fun i ↦ hRm (hR10 i)) u hz
      have hqG_Z23 : ∀ z ∈ Subgroup.center G, qG₂ z = qG₃ z := fun z hz ↦ by
        obtain ⟨u, rfl⟩ := hmkG_surj z
        exact hconjEq D.dZ qF₂ qF₃ 4 hcKF₂ hcKF₃ (fun i ↦ hRm (hR12 i)) (fun i ↦ hRm (hR13 i)) u hz
      let qGProd : G × G × G →* Q :=
        { toFun := fun p ↦ qG₁ p.1 * qG₂ p.2.1 * qG₃ p.2.2, map_one' := by simp
          map_mul' := fun p₁ p₂ ↦ by
            calc qG₁ (p₁.1 * p₂.1) * qG₂ (p₁.2.1 * p₂.2.1) * qG₃ (p₁.2.2 * p₂.2.2)
                = qG₁ p₁.1 * (qG₁ p₂.1 * qG₂ p₁.2.1) * qG₂ p₂.2.1 * qG₃ p₁.2.2 * qG₃ p₂.2.2 := by
                    simp [map_mul, mul_assoc]
              _ = qG₁ p₁.1 * qG₂ p₁.2.1 * (qG₁ p₂.1 * (qG₂ p₂.2.1 * qG₃ p₁.2.2)) * qG₃ p₂.2.2 := by
                    rw [(hcG₁₂ p₂.1 p₁.2.1).eq]; simp [mul_assoc]
              _ = qG₁ p₁.1 * qG₂ p₁.2.1 * ((qG₁ p₂.1 * qG₃ p₁.2.2) * qG₂ p₂.2.1) * qG₃ p₂.2.2 := by
                    rw [(hcG₂₃ p₂.2.1 p₁.2.2).eq]; simp [mul_assoc]
              _ = qG₁ p₁.1 * qG₂ p₁.2.1 * qG₃ p₁.2.2 * (qG₁ p₂.1 * qG₂ p₂.2.1 * qG₃ p₂.2.2) := by
                    rw [(hcG₁₃ p₂.1 p₁.2.2).eq]; simp [mul_assoc] }
      let qP₃ : P₃ →* Q := QuotientGroup.lift (centralTripleKer G) qGProd <| by
        rintro ⟨z₁, z₂, z₃⟩ hz
        obtain ⟨_, hz₂, hz₃, hprod⟩ := mem_centralTripleKer_iff.mp hz
        change qG₁ z₁ * qG₂ z₂ * qG₃ z₃ = 1
        rw [← hqG_Z12 z₂ hz₂, ← hqG_Z23 z₃ hz₃, ← hqG_Z12 z₃ hz₃, ← map_mul, ← map_mul, hprod,
          map_one]
      have hqP₃_1 : ∀ g, qP₃ (tripleEmb₁ g) = qG₁ g := fun g ↦ by
        rw [tripleEmb₁_apply]; exact (QuotientGroup.lift_mk' _ _ (g, 1, 1)).trans (by simp [qGProd])
      have hqP₃_2 : ∀ g, qP₃ (tripleEmb₂ g) = qG₂ g := fun g ↦ by
        rw [tripleEmb₂_apply]; exact (QuotientGroup.lift_mk' _ _ (1, g, 1)).trans (by simp [qGProd])
      have hqP₃_3 : ∀ g, qP₃ (tripleEmb₃ g) = qG₃ g := fun g ↦ by
        rw [tripleEmb₃_apply]; exact (QuotientGroup.lift_mk' _ _ (1, 1, g)).trans (by simp [qGProd])
      have hcKP₃ : ∀ x p, Commute (qK x) (qP₃ p) := fun x p ↦ by
        obtain ⟨⟨g₁, g₂, g₃⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralTripleKer G) p
        obtain ⟨u₁, rfl⟩ := hmkG_surj g₁; obtain ⟨u₂, rfl⟩ := hmkG_surj g₂
        obtain ⟨u₃, rfl⟩ := hmkG_surj g₃; change Commute (qK x) (qF₁ u₁ * qF₂ u₂ * qF₃ u₃)
        exact ((hcKF₁ x u₁).mul_right (hcKF₂ x u₂)).mul_right (hcKF₃ x u₃)
      let qB₀ : D.Kbig × P₃ →* Q :=
        { toFun := fun p ↦ qK p.1 * qP₃ p.2, map_one' := by simp
          map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
            simp only [Prod.mk_mul_mk, map_mul, mul_assoc]
            rw [← mul_assoc (qP₃ y₁), (hcKP₃ x₂ y₁).eq.symm, mul_assoc] }
      have mkLift : ∀ {E E' : Type} [Group E] [Group E'] {ofE : E →* E'} {t' : E'}
          {ιE : D.Kbig × P₃ →* E} {u₁ u₂ : Fk →* D.Kbig} {embF : G →* P₃}
          {ψ : (u₁.range ⊔ u₂.range : Subgroup D.Kbig) →* P₃} (qE : E →* Q)
          (hqE : ∀ p, qE (ιE p) = qB₀ p) (r : Fin 5)
          (hlf : ∀ {Q' : Type} [Group Q'] (qE : E →* Q') (s : Q'),
            (∀ m (hm : m ∈ u₁.range ⊔ u₂.range) f (_ : f ∈ embF.range),
              s * qE (ιE (m, f)) = qE (ιE (m, ψ ⟨m, hm⟩ * f)) * s) →
            ∃ qE' : E' →* Q', qE'.comp ofE = qE ∧ qE' t' = s)
          (h1 : ∀ i, qs r * qK (u₁ (FreeGroup.of i)) * (qs r)⁻¹ = qK (u₁ (FreeGroup.of i)) *
            qP₃ (ψ ⟨u₁ (FreeGroup.of i), Subgroup.mem_sup_left ⟨_, rfl⟩⟩))
          (h2 : ∀ i, qs r * qK (u₂ (FreeGroup.of i)) * (qs r)⁻¹ = qK (u₂ (FreeGroup.of i)) *
            qP₃ (ψ ⟨u₂ (FreeGroup.of i), Subgroup.mem_sup_right ⟨_, rfl⟩⟩))
          (h3 : ∀ i, qs r * qP₃ (embF (mkG (FreeGroup.of i))) * (qs r)⁻¹ =
            qP₃ (embF (mkG (FreeGroup.of i)))),
          ∃ qE' : E' →* Q, qE'.comp ofE = qE ∧ qE' t' = qs r ∧
            ∀ p, qE' ((ofE.comp ιE) p) = qB₀ p :=
        fun {E E'} [_] [_] {ofE t' ιE u₁ u₂ embF ψ} qE hqE r hlf h1 h2 h3 ↦ by
        obtain ⟨qE', ho, ht⟩ := hlf qE (qs r) fun m hm f hf ↦ by
          rw [hqE, hqE]; exact hnn_rel_of_doubleCopy_and_factor u₁ u₂ embF mkG hmkG_surj ψ qK qP₃
            (qs r) hcKP₃ h1 h2 h3 m hm f hf
        exact ⟨qE', ho, ht, fun p ↦ (DFunLike.congr_fun ho (ιE p)).trans (hqE p)⟩
      obtain ⟨qB₁, hq1o, hq1t, hq1ι⟩ := mkLift qB₀ (fun _ ↦ rfl) 0 hlf₁
        (fun i ↦ by rw [hψ₁_1, MonoidHom.comp_apply tripleEmb₁ mkG, hqP₃_1]; exact hRm (hR0 i))
        (fun i ↦ by rw [hψ₁_2, MonoidHom.one_apply, map_one, mul_one]; exact hR1 i)
        (fun i ↦ by rw [hqP₃_3]; exact hR2 i)
      obtain ⟨qB₂, hq2o, hq2t, hq2ι⟩ := mkLift qB₁ hq1ι 1 hlf₂
        (fun i ↦ by rw [hψ₂_1, MonoidHom.comp_apply tripleEmb₂ mkG, hqP₃_2]; exact hRm (hR3 i))
        (fun i ↦ by rw [hψ₂_2, MonoidHom.one_apply, map_one, mul_one]; exact hR4 i)
        (fun i ↦ by rw [hqP₃_1]; exact hR5 i)
      obtain ⟨qB₃, hq3o, hq3t, hq3ι⟩ := mkLift qB₂ hq2ι 2 hlf₃
        (fun i ↦ by rw [hψ₃_1, MonoidHom.comp_apply tripleEmb₃ mkG, hqP₃_3]; exact hRm (hR6 i))
        (fun i ↦ by rw [hψ₃_2, MonoidHom.one_apply, map_one, mul_one]; exact hR7 i)
        (fun i ↦ by rw [hqP₃_2]; exact hR8 i)
      obtain ⟨qB₄, hq4o, hq4t, hq4ι⟩ := mkLift qB₃ hq3ι 3 hlf₄
        (fun i ↦ by rw [hψ₄_1, MonoidHom.comp_apply tripleEmb₁ mkG, hqP₃_1]; exact hRm (hR9 i))
        (fun i ↦ by rw [hψ₄_2, MonoidHom.comp_apply tripleEmb₂ mkG, hqP₃_2]; exact hRm (hR10 i))
        (fun i ↦ by rw [hqP₃_3]; exact hR11 i)
      obtain ⟨qB₅, hq5o, hq5t, hq5ι⟩ := mkLift qB₄ hq4ι 4 hlf₅
        (fun i ↦ by rw [hψ₅_1, MonoidHom.comp_apply tripleEmb₂ mkG, hqP₃_2]; exact hRm (hR12 i))
        (fun i ↦ by rw [hψ₅_2, MonoidHom.comp_apply tripleEmb₃ mkG, hqP₃_3]; exact hRm (hR13 i))
        (fun i ↦ by rw [hqP₃_1]; exact hR14 i)
      have hqB₅_π : qB₅.comp π = q := by
        apply Monoid.Coprod.hom_ext
        · ext ⟨x, u₁, u₂, u₃⟩
          change qB₅ (ι₅ (x, QuotientGroup.mk' (centralTripleKer G) (mkG u₁, mkG u₂, mkG u₃))) =
            q (Monoid.Coprod.inl (x, u₁, u₂, u₃))
          rw [hq5ι]; change qK x * (qF₁ u₁ * qF₂ u₂ * qF₃ u₃) = _
          simp only [qK, qF₁, qF₂, qF₃, MonoidHom.comp_apply, ← map_mul]
          congr 1; simp [inK, inF₁, inF₂, inF₃, ← map_mul]
        · ext r; change qB₅ (π (sL r)) = qs r; rw [hπs r]; fin_cases r
          · exact (DFunLike.congr_fun hq5o _).trans <| (DFunLike.congr_fun hq4o _).trans <|
              (DFunLike.congr_fun hq3o _).trans <| (DFunLike.congr_fun hq2o _).trans hq1t
          · exact (DFunLike.congr_fun hq5o _).trans <| (DFunLike.congr_fun hq4o _).trans <|
              (DFunLike.congr_fun hq3o _).trans hq2t
          · exact (DFunLike.congr_fun hq5o _).trans <| (DFunLike.congr_fun hq4o _).trans hq3t
          · exact (DFunLike.congr_fun hq5o _).trans hq4t
          · exact hq5t
      exact (QuotientGroup.eq_one_iff w).mp
        (show q w = 1 by rw [← hqB₅_π, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one])
  exact ⟨E₅, inferInstance, hFP₅, ι₅, hι₅, hWP₅, hZ₅⟩

private lemma exists_ropeTowerData {k : ℕ} (rels : Set (FreeGroup (Fin k)))
    (hWP : PresentedGroup.HasSolvableWordProblem rels)
    (hN : IsStronglyBenign (Subgroup.normalClosure rels))
    (hZ : IsStronglyBenign
      ((Subgroup.center (PresentedGroup rels)).comap (PresentedGroup.mk rels))) :
    Nonempty (RopeTowerData rels) := by
  classical
  set G := PresentedGroup rels
  have hWPG := Group.hasSolvableWordProblem_presentedGroup_iff.mpr hWP
  have hZG_dec : Group.HasDecidableMem (Subgroup.center G : Set G) := by
    have hZF_dec := IsStronglyBenign.hasDecidableMem hZ
    rw [Group.hasDecidableMem_freeGroup_fin_iff] at hZF_dec
    exact (Group.hasDecidableMem_iff_of_surjective (QuotientGroup.mk'_surjective _)).mpr hZF_dec
  obtain ⟨KN, _, _, ιN, LN, hWPN, hιN, hFGLN, hinfN, hLN, hιNr, hprodN⟩ :=
    isStronglyBenign_iff_type0.mp hN
  obtain ⟨KZ, _, _, ιZ, LZ, hWPZ, hιZ, hFGLZ, hinfZ, hLZ, hιZr, hprodZ⟩ :=
    isStronglyBenign_iff_type0.mp hZ
  let KN₁ := HNNExtension KN LN LN (MulEquiv.refl LN)
  let KZ₁ := HNNExtension KZ LZ LZ (MulEquiv.refl LZ)
  have : Group.IsFinitelyPresented KN₁ := isFinitelyPresented_hnnExtension LN LN (MulEquiv.refl LN)
  have : Group.IsFinitelyPresented KZ₁ := isFinitelyPresented_hnnExtension LZ LZ (MulEquiv.refl LZ)
  have hWPN₁ := hasSolvableWordProblem_hnnExtension LN LN (MulEquiv.refl LN) hWPN hLN hLN
  have hWPZ₁ := hasSolvableWordProblem_hnnExtension LZ LZ (MulEquiv.refl LZ) hWPZ hLZ hLZ
  let KNZ := KN₁ ∗ KZ₁; let Kbig := KNZ ∗ Multiplicative ℤ
  have : Group.IsFinitelyPresented KNZ := isFinitelyPresented_coprod
  have : Group.IsFinitelyPresented Kbig := isFinitelyPresented_coprod
  have hWPKNZ := hasSolvableWordProblem_coprod hWPN₁ hWPZ₁
  have hWPKbig :=
    hasSolvableWordProblem_coprod hWPKNZ Group.hasSolvableWordProblem_multiplicative_int
  have : Nontrivial KNZ := ⟨⟨Monoid.Coprod.inl (HNNExtension.t : KN₁), 1, fun h ↦ by
    have ht1 : (HNNExtension.t : KN₁) = 1 :=
      Monoid.Coprod.inl_injective (h.trans (map_one Monoid.Coprod.inl).symm)
    exact hnnWordEval_ne_one_of_isHNNPinchFree (FreeGroup.lift id) (MulEquiv.refl LN)
      (w := (1, [(true, 1)])) (isHNNPinchFree_singleton (FreeGroup.lift id) LN LN (true, 1))
      (by simp) (by simp [hnnWordEval_cons, hnnWordEval_nil, ht1])⟩⟩
  have : Nontrivial (Multiplicative ℤ) := ⟨⟨Multiplicative.ofAdd (1 : ℤ), 1, by decide⟩⟩
  have hZKbig : Subgroup.center Kbig = ⊥ := center_coprod_eq_bot
  let cExp : Kbig →* Multiplicative ℤ := Monoid.Coprod.lift 1 (MonoidHom.id _)
  let embN : KN₁ →* Kbig := Monoid.Coprod.inl.comp Monoid.Coprod.inl
  let embZ : KZ₁ →* Kbig := Monoid.Coprod.inl.comp Monoid.Coprod.inr
  have hdecInl := hasDecidableMem_coprod_inl_range hWPKNZ
    Group.hasSolvableWordProblem_multiplicative_int
  obtain ⟨dN⟩ := mkDoubleCopyIn hιN hinfN embN
    (Monoid.Coprod.inl_injective.comp Monoid.Coprod.inl_injective) cExp
    (MonoidHom.ext fun x ↦
      Monoid.Coprod.lift_apply_inl (1 : KNZ →* Multiplicative ℤ) (MonoidHom.id _)
        (Monoid.Coprod.inl x)) <| by
      rw [show Subgroup.map embN _ = (Subgroup.map Monoid.Coprod.inl _).map Monoid.Coprod.inl from
        (Subgroup.map_map ..).symm]
      exact hasDecidableMem_map_of_injective Monoid.Coprod.inl_injective hWPKbig hdecInl
        (hasDecidableMem_map_of_injective Monoid.Coprod.inl_injective hWPKNZ
          (hasDecidableMem_coprod_inl_range hWPN₁ hWPZ₁)
          (hasDecidableMem_doubleCopy hιN hinfN hLN hιNr hprodN))
  obtain ⟨dZ⟩ := mkDoubleCopyIn hιZ hinfZ embZ
    (Monoid.Coprod.inl_injective.comp Monoid.Coprod.inr_injective) cExp
    (MonoidHom.ext fun x ↦
      Monoid.Coprod.lift_apply_inl (1 : KNZ →* Multiplicative ℤ) (MonoidHom.id _)
        (Monoid.Coprod.inr x)) <| by
      rw [show Subgroup.map embZ _ = (Subgroup.map Monoid.Coprod.inr _).map Monoid.Coprod.inl from
        (Subgroup.map_map ..).symm]
      exact hasDecidableMem_map_of_injective Monoid.Coprod.inl_injective hWPKbig hdecInl
        (hasDecidableMem_map_of_injective Monoid.Coprod.inr_injective hWPKNZ
          (hasDecidableMem_coprod_inr_range hWPN₁ hWPZ₁)
          (hasDecidableMem_doubleCopy hιZ hinfZ hLZ hιZr hprodZ))
  let P₃ := TripleCentralProduct G
  have hZB₀ : Subgroup.center (Kbig × P₃) =
      (Subgroup.center G).map ((MonoidHom.inr Kbig P₃).comp tripleEmb₁) := by
    ext ⟨x, p⟩; rw [Subgroup.mem_center_iff]
    simp only [Prod.forall, Prod.mk_mul_mk, Prod.ext_iff, Subgroup.mem_map, MonoidHom.comp_apply,
      MonoidHom.inr_apply]
    refine ⟨fun h ↦ ?_, fun ⟨z, hz, hx, hp⟩ y q ↦ ?_⟩
    · have hx1 : x = 1 := by
        have hxZ : x ∈ Subgroup.center Kbig := Subgroup.mem_center_iff.mpr fun y ↦ (h y 1).1
        rwa [hZKbig] at hxZ
      obtain ⟨z, hz, rfl⟩ : p ∈ (Subgroup.center G).map tripleEmb₁ :=
        (center_tripleCentralProduct (G := G)) ▸ (Subgroup.mem_center_iff.mpr fun q ↦ (h 1 q).2)
      exact ⟨z, hz, hx1.symm, rfl⟩
    · subst hx hp; exact ⟨by simp,
        Subgroup.mem_center_iff.mp ((center_tripleCentralProduct (G := G)).symm ▸ ⟨z, hz, rfl⟩) q⟩
  have hc0 : cExp (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) ≠ 1 := by
    rw [show cExp (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) = Multiplicative.ofAdd (1 : ℤ)
      from Monoid.Coprod.lift_apply_inr ..]; decide
  exact ⟨⟨Kbig, inferInstance, inferInstance, hWPKbig, hWPG, hZG_dec, cExp,
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)), hc0, hZB₀, dN, dZ⟩⟩

/-- **Ould Houcine's Center-Preserving Word-Problem Embedding Theorem (Triple Central Product
Rope Trick)**: if a finitely generated group presentation `rels : Set (FreeGroup (Fin k))` has
solvable word problem, and both `Subgroup.normalClosure rels` and the preimage of
`Subgroup.center (PresentedGroup rels)` in `FreeGroup (Fin k)` are strongly benign, then
`PresentedGroup rels` embeds computably into a finitely presented group with solvable word problem
whose center equals the image of `Subgroup.center (PresentedGroup rels)`. -/
theorem exists_fp_embedding_preserving_center_of_stronglyBenign {k : ℕ}
    (rels : Set (FreeGroup (Fin k)))
    (hWP : PresentedGroup.HasSolvableWordProblem rels)
    (hN : IsStronglyBenign (Subgroup.normalClosure rels))
    (hZ : IsStronglyBenign
      ((Subgroup.center (PresentedGroup rels)).comap (PresentedGroup.mk rels))) :
    ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
      (φ : FreeGroup (Fin k) →* FreeGroup (Fin m))
      (ι : PresentedGroup rels →* PresentedGroup (S : Set (FreeGroup (Fin m)))),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup (Fin k),
        ι (PresentedGroup.mk rels w) = PresentedGroup.mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
      (Subgroup.center (PresentedGroup rels)).map ι =
        Subgroup.center (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      PresentedGroup.HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) := by
  classical
  obtain ⟨D⟩ := exists_ropeTowerData rels hWP hN hZ
  let _ := D.instKbig
  obtain ⟨E₅, _, _, ι₅, hι₅, hWP₅, hZ₅⟩ := exists_ropeStage5_fp D
  obtain ⟨m, S_set, hSfin, ⟨eB⟩⟩ :=
    Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := E₅)
  let S : Finset (FreeGroup (Fin m)) := hSfin.toFinset; rw [← hSfin.coe_toFinset] at eB
  let G := PresentedGroup rels; let P₃ := TripleCentralProduct G
  let ιG : G →* E₅ := ι₅.comp ((MonoidHom.inr D.Kbig P₃).comp tripleEmb₁)
  have hinr : Function.Injective (MonoidHom.inr D.Kbig P₃) := fun _ _ h ↦ (Prod.mk.inj h).2
  let ι : G →* PresentedGroup (S : Set (FreeGroup (Fin m))) := eB.toMonoidHom.comp ιG
  choose genLift hgenLift using fun i : Fin k ↦
    QuotientGroup.mk'_surjective (Subgroup.normalClosure (S : Set (FreeGroup (Fin m))))
      (ι (PresentedGroup.mk rels (FreeGroup.of i)))
  let φ : FreeGroup (Fin k) →* FreeGroup (Fin m) := FreeGroup.lift genLift
  refine ⟨m, S, φ, ι, FreeGroup.computable_lift (Primrec.dom_finite genLift).to_comp,
    eB.injective.comp (hι₅.comp (hinr.comp tripleEmb₁_injective)),
    fun w ↦ DFunLike.congr_fun
      (by
        ext i
        change ι (PresentedGroup.mk rels (FreeGroup.of i)) =
          PresentedGroup.mk (S : Set (FreeGroup (Fin m))) (FreeGroup.lift genLift (FreeGroup.of i))
        rw [show FreeGroup.lift genLift (FreeGroup.of i) = genLift i by simp]
        exact (hgenLift i).symm :
        ι.comp (PresentedGroup.mk rels) = (PresentedGroup.mk (S : Set _)).comp φ) w,
    ?_, Group.hasSolvableWordProblem_presentedGroup_iff.mp (eB.hasSolvableWordProblem_iff.mp hWP₅)⟩
  change (Subgroup.center G).map (eB.toMonoidHom.comp ιG) = _
  rw [← Subgroup.map_map, ← hZ₅]; ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ Subgroup.mem_center_iff.mpr fun g ↦ ?_,
    fun hy ↦ ⟨eB.symm y, Subgroup.mem_center_iff.mpr fun g ↦ eB.injective
      (by simpa [map_mul] using Subgroup.mem_center_iff.mp hy (eB g)), eB.apply_symm_apply y⟩⟩
  obtain ⟨g', rfl⟩ := eB.surjective g
  simpa [map_mul] using congrArg eB (Subgroup.mem_center_iff.mp hx g')

end CenterRopeMain

end PaperLib.ClaphamEmbedding

end
