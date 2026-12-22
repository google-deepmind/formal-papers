module

public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveAmalgProd
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveHNN
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Arithmetic
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.Computability.EffectiveAlgebra.Basic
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
# Strongly Benign Subgroups: Closure Properties and Partial-Automorphism Closure

Clapham's strong benignity theory (`ClaphamEmbedding.IsStronglyBenign`), the word-problem-preserving
counterpart of Higman's benign subgroups:
1. **Definition and universe lowering**: `IsStronglyBenign`, `isStronglyBenign_iff_type0`.
2. **Basic and structural closure**: `IsStronglyBenign.{hasDecidableMem,of_fg,bot,top,of_mulEquiv,
   prod,comap_of_injective,map_of_injective}`.
3. **Strong intersection**: `IsStronglyBenign.inf`.
4. **Strong partial-automorphism closure**: `partialAutClosure` (re-exporting
   `HigmanEmbedding.partialAutClosure`), `isStronglyBenign_partialAutClosure`.
-/

public section

open scoped Monoid.Coprod Pointwise
universe u v w

namespace PaperLib.ClaphamEmbedding

/-! ### 1. Definition of Strong Benignity and Universe Transfer -/

section Definition

/-- A subgroup `H ≤ G` is **strongly benign** if `G` embeds via `ι : G →* K` into a finitely
presented group `K` with solvable word problem carrying a finitely generated subgroup `L ≤ K`
such that `ι.range ⊓ L = H.map ι` and `L`, `ι.range`, and `ι.range * L` have decidable membership
in `K`. -/
@[expose] def IsStronglyBenign {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (ι : G →* K) (L : Subgroup K),
    Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ Group.FG L ∧
    ι.range ⊓ L = H.map ι ∧ Group.HasDecidableMem (L : Set K) ∧
    Group.HasDecidableMem (ι.range : Set K) ∧
    Group.HasDecidableMem ((ι.range : Set K) * (L : Set K))

/-- Definitional unfolding of `ClaphamEmbedding.IsStronglyBenign`. -/
theorem isStronglyBenign_def {G : Type u} [Group G] (H : Subgroup G) :
    IsStronglyBenign H =
      ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (ι : G →* K) (L : Subgroup K),
        Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ Group.FG L ∧
        ι.range ⊓ L = H.map ι ∧ Group.HasDecidableMem (L : Set K) ∧
        Group.HasDecidableMem (ι.range : Set K) ∧
        Group.HasDecidableMem ((ι.range : Set K) * (L : Set K)) := rfl

/-- Characterization of `ClaphamEmbedding.IsStronglyBenign`. -/
theorem isStronglyBenign_iff {G : Type u} [Group G] {H : Subgroup G} :
    IsStronglyBenign H ↔
      ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (ι : G →* K) (L : Subgroup K),
        Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ Group.FG L ∧
        ι.range ⊓ L = H.map ι ∧ Group.HasDecidableMem (L : Set K) ∧
        Group.HasDecidableMem (ι.range : Set K) ∧
        Group.HasDecidableMem ((ι.range : Set K) * (L : Set K)) := Iff.rfl

private lemma strongBenign_witness_transfer {G : Type u} {K : Type v} {K' : Type w}
    [Group G] [Group K] [Group K'] [Group.IsFinitelyPresented K]
    (e : K ≃* K') {H : Subgroup G} {ι : G →* K} {L : Subgroup K}
    (hWP : Group.HasSolvableWordProblem K) (hι : Function.Injective ι) (hFG : Group.FG L)
    (hinf : ι.range ⊓ L = H.map ι) (hL : Group.HasDecidableMem (L : Set K))
    (hιr : Group.HasDecidableMem (ι.range : Set K))
    (hprod : Group.HasDecidableMem ((ι.range : Set K) * (L : Set K))) :
    Group.IsFinitelyPresented K' ∧ Group.HasSolvableWordProblem K' ∧
      Function.Injective (e.toMonoidHom.comp ι) ∧ Group.FG (L.map e.toMonoidHom) ∧
      (e.toMonoidHom.comp ι).range ⊓ L.map e.toMonoidHom = H.map (e.toMonoidHom.comp ι) ∧
      Group.HasDecidableMem ((L.map e.toMonoidHom : Subgroup K') : Set K') ∧
      Group.HasDecidableMem ((e.toMonoidHom.comp ι).range : Set K') ∧
      Group.HasDecidableMem (((e.toMonoidHom.comp ι).range : Set K') *
        ((L.map e.toMonoidHom : Subgroup K') : Set K')) := by
  have hrange : (e.toMonoidHom.comp ι).range = ι.range.map e.toMonoidHom := MonoidHom.range_comp _ _
  have hιr_set : ((e.toMonoidHom.comp ι).range : Set K') = e '' (ι.range : Set K) := by
    rw [hrange]; rfl
  have hprod_set : (((e.toMonoidHom.comp ι).range : Set K') *
      ((L.map e.toMonoidHom : Subgroup K') : Set K')) = e '' ((ι.range : Set K) * (L : Set K)) := by
    rw [hιr_set]; exact (Set.image_mul e).symm
  exact ⟨Group.IsFinitelyPresented.equiv e, e.hasSolvableWordProblem_iff.mp hWP,
    e.injective.comp hι, Group.fg_of_surjective (f := e.toMonoidHom.subgroupMap L)
      (fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩),
    by rw [hrange, ← Subgroup.map_inf_eq _ _ e.toMonoidHom e.injective, hinf, Subgroup.map_map],
    hL.of_mulEquiv e, hιr_set ▸ hιr.of_mulEquiv e, hprod_set ▸ hprod.of_mulEquiv e⟩

/-- Universe-lowering characterization of `ClaphamEmbedding.IsStronglyBenign`: the finitely
presented ambient group `K` may always be taken in `Type 0`. -/
theorem isStronglyBenign_iff_type0 {G : Type u} [Group G] {H : Subgroup G} :
    IsStronglyBenign H ↔
      ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (ι : G →* K) (L : Subgroup K),
        Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ Group.FG L ∧
        ι.range ⊓ L = H.map ι ∧ Group.HasDecidableMem (L : Set K) ∧
        Group.HasDecidableMem (ι.range : Set K) ∧
        Group.HasDecidableMem ((ι.range : Set K) * (L : Set K)) := by
  refine ⟨fun ⟨K, _, _, ι, L, hWP, hι, hFG, hinf, hL, hιr, hprod⟩ ↦ ?_,
    fun ⟨K, _, _, ι, L, hWP, hι, hFG, hinf, hL, hιr, hprod⟩ ↦ ?_⟩
  · obtain ⟨_, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := K)
    have : Finite s := hsfin.to_subtype
    obtain ⟨hFP', hWP', hι', hFG', hinf', hL', hιr', hprod'⟩ :=
      strongBenign_witness_transfer e hWP hι hFG hinf hL hιr hprod
    exact ⟨PresentedGroup s, inferInstance, hFP', e.toMonoidHom.comp ι, L.map e.toMonoidHom,
      hWP', hι', hFG', hinf', hL', hιr', hprod'⟩
  · obtain ⟨hFP', hWP', hι', hFG', hinf', hL', hιr', hprod'⟩ :=
      strongBenign_witness_transfer (MulEquiv.ulift (α := K)).symm hWP hι hFG hinf hL hιr hprod
    exact ⟨ULift.{u} K, inferInstance, hFP', (MulEquiv.ulift (α := K)).symm.toMonoidHom.comp ι,
      L.map (MulEquiv.ulift (α := K)).symm.toMonoidHom, hWP', hι', hFG', hinf', hL', hιr', hprod'⟩

end Definition

/-! ### 2. Shared Computability and Amalgamated-Product Helpers -/

section Helpers

private lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a && g a :=
  (Computable.cond hf hg (Computable.const false)).of_eq fun a ↦ by cases f a <;> rfl

private lemma computable_list_match2 {α γ : Type*} [Primcodable α] [Primcodable γ]
    {f0 : α → Bool} {f1 : γ → Bool} {f2 : γ × γ → Bool}
    (hf0 : Computable f0) (hf1 : Computable f1) (hf2 : Computable f2) :
    Computable fun q : α × List γ ↦
      match q.2 with | [] => f0 q.1 | [x₀] => f1 x₀ | [x₀, x₁] => f2 (x₀, x₁) | _ => false := by
  have hlen : Computable fun q : α × List γ ↦ q.2.length :=
    Computable.list_length.comp Computable.snd
  have hg0 : Computable fun q : α × List γ ↦ q.2[0]? :=
    Computable.list_getElem?.comp Computable.snd (Computable.const 0)
  have hg1 : Computable fun q : α × List γ ↦ q.2[1]? :=
    Computable.list_getElem?.comp Computable.snd (Computable.const 1)
  have hc1 := Computable.option_casesOn hg0 (Computable.const false) (hf1.comp Computable.snd).to₂
  have hc2 := Computable.option_casesOn hg0 (Computable.const false)
    (Computable.option_casesOn (hg1.comp Computable.fst) (Computable.const false)
      (hf2.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂).to₂
  refine (Computable.cond (hlen.computablePred_eq (Computable.const 0)).decide
    (hf0.comp Computable.fst) (Computable.cond (hlen.computablePred_eq (Computable.const 1)).decide
      hc1 (Computable.cond (hlen.computablePred_eq (Computable.const 2)).decide hc2
        (Computable.const false)))).of_eq fun ⟨_, l⟩ ↦ ?_
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp

private lemma subgroup_map_mul_image {A : Type*} {B : Type*} [Group A] [Group B]
    (j : A →* B) (S T : Subgroup A) :
    ((S.map j : Subgroup B) : Set B) * ((T.map j : Subgroup B) : Set B) =
      j '' ((S : Set A) * (T : Set A)) := by
  ext x; simp only [Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map, Set.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, _, ⟨b, hb, h2⟩, h3⟩ ↦
      ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by rw [map_mul, h1, h2]; exact h3⟩,
    fun ⟨_, ⟨a, ha, b, hb, h1⟩, h2⟩ ↦
      ⟨j a, ⟨a, ha, rfl⟩, j b, ⟨b, hb, rfl⟩, by rw [← map_mul, h1]; exact h2⟩⟩

private lemma subgroup_mul_top_univ {G : Type*} [Group G] (S : Subgroup G) :
    ((S : Set G) * ((⊤ : Subgroup G) : Set G)) = Set.univ :=
  Set.ext fun g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, S.one_mem, g, trivial, one_mul g⟩⟩

private lemma top_mul_subgroup_univ {G : Type*} [Group G] (S : Subgroup G) :
    (((⊤ : Subgroup G) : Set G) * (S : Set G)) = Set.univ :=
  Set.ext fun g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨g, trivial, 1, S.one_mem, mul_one g⟩⟩

private lemma hasDecidableMem_map_of_injective {A : Type u} {B : Type v} [Group A] [Group B]
    [Group.FG A] {j : A →* B} (hj : Function.Injective j)
    (hWPB : Group.HasSolvableWordProblem B)
    (hj_range : Group.HasDecidableMem (j.range : Set B))
    {S : Set A} (hS : Group.HasDecidableMem S) :
    Group.HasDecidableMem (j '' S) := by
  obtain ⟨nA, φA, hφA, hS_comp⟩ := hS; obtain ⟨nB, φB, hφB, _⟩ := id hWPB
  have : Group.FG j.range := Group.fg_of_surjective j.rangeRestrict_surjective
  obtain ⟨lift, hlift_comp, hlift_spec⟩ := Group.exists_computable_lift_of_fg hφB hφA hWPB hj_range
    (MonoidHom.ofInjective hj).symm.toMonoidHom
  have hlift_j : ∀ w, φB w ∈ j.range → j (φA (lift w)) = φB w := fun w hr ↦ by
    have h2 : j (φA (lift w)) = ((MonoidHom.ofInjective hj)
        ((MonoidHom.ofInjective hj).symm ⟨φB w, hr⟩) : B) := by rw [hlift_spec w hr]; rfl
    simpa using h2
  refine (Group.hasDecidableMem_iff_of_surjective hφB).mpr
    ((((Group.hasDecidableMem_iff_of_surjective hφB).mp hj_range).and
      (ComputablePred.computable_of_manyOneReducible ⟨lift, hlift_comp, fun _ ↦ Iff.rfl⟩
        hS_comp)).of_eq fun w ↦ ⟨fun ⟨hr, hs⟩ ↦ ⟨φA (lift w), hs, hlift_j w hr⟩,
      fun ⟨a, ha, hja⟩ ↦ ⟨⟨a, hja⟩, hj ((hlift_j w ⟨a, hja⟩).trans hja.symm) ▸ ha⟩⟩)

private lemma amalg_tail_nil {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {u : H} {t : List (G₁ ⊕ G₂)} (ht : AmalgProd.IsAlternatingReduced f₁ f₂ t)
    (heq : AmalgProd.inl f₁ f₂ (f₁ u) * AmalgProd.eval f₁ f₂ t = 1) : t = [] ∧ u = 1 := by
  have hnil : t = [] := by
    by_contra hnt
    exact AmalgProd.eval_not_mem_base_range hf₁ hf₂ hnt ht ⟨u⁻¹, by simp [eq_inv_mul_of_mul_eq heq]⟩
  subst hnil; exact ⟨rfl, hf₁ (AmalgProd.inl_injective hf₁ hf₂ (by simpa using heq))⟩

private lemma amalg_match_inl {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {h : H} {l : List (G₁ ⊕ G₂)} {a : G₁} {t₂ : List (G₁ ⊕ G₂)}
    (hr₁ : AmalgProd.IsAlternatingReduced f₁ f₂ l)
    (hr₂ : AmalgProd.IsAlternatingReduced f₁ f₂ (Sum.inl a :: t₂))
    (heq : AmalgProd.inl f₁ f₂ (f₁ h) * AmalgProd.eval f₁ f₂ l =
      AmalgProd.eval f₁ f₂ (Sum.inl a :: t₂)) :
    ∃ (b : G₁) (t₁ : List (G₁ ⊕ G₂)) (u : H), l = Sum.inl b :: t₁ ∧ f₁ h * b = a * f₁ u ∧
      AmalgProd.IsAlternatingReduced f₁ f₂ t₁ ∧
      AmalgProd.inl f₁ f₂ (f₁ u) * AmalgProd.eval f₁ f₂ t₁ = AmalgProd.eval f₁ f₂ t₂ := by
  rcases l with _ | ⟨_, t₁⟩
  · exact (AmalgProd.eval_not_mem_base_range hf₁ hf₂ (by simp) hr₂ ⟨h, by simpa using heq⟩).elim
  · obtain ⟨u, ⟨b, _, rfl, ha, hab⟩ | ⟨_, _, _, hc, _⟩, htail⟩ :=
      AmalgProd.alternatingReduced_cons_eq_cons hf₁ hf₂ hr₁ hr₂ heq
    · cases ha
      exact ⟨b, t₁, u, rfl, hab, ⟨hr₁.1.tail, fun z hz ↦ hr₁.2 z (List.mem_cons_of_mem _ hz)⟩,
        htail⟩
    · cases hc

private lemma amalg_match_inr {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {h : H} {l : List (G₁ ⊕ G₂)} {a : G₂} {t₂ : List (G₁ ⊕ G₂)}
    (hr₁ : AmalgProd.IsAlternatingReduced f₁ f₂ l)
    (hr₂ : AmalgProd.IsAlternatingReduced f₁ f₂ (Sum.inr a :: t₂))
    (heq : AmalgProd.inl f₁ f₂ (f₁ h) * AmalgProd.eval f₁ f₂ l =
      AmalgProd.eval f₁ f₂ (Sum.inr a :: t₂)) :
    ∃ (b : G₂) (t₁ : List (G₁ ⊕ G₂)) (u : H), l = Sum.inr b :: t₁ ∧ f₂ h * b = a * f₂ u ∧
      AmalgProd.IsAlternatingReduced f₁ f₂ t₁ ∧
      AmalgProd.inl f₁ f₂ (f₁ u) * AmalgProd.eval f₁ f₂ t₁ = AmalgProd.eval f₁ f₂ t₂ := by
  rcases l with _ | ⟨_, t₁⟩
  · exact (AmalgProd.eval_not_mem_base_range hf₁ hf₂ (by simp) hr₂ ⟨h, by simpa using heq⟩).elim
  · obtain ⟨u, ⟨_, _, _, hc, _⟩ | ⟨b, _, rfl, ha, hab⟩, htail⟩ :=
      AmalgProd.alternatingReduced_cons_eq_cons hf₁ hf₂ hr₁ hr₂ heq
    · cases hc
    · cases ha
      exact ⟨b, t₁, u, rfl, hab, ⟨hr₁.1.tail, fun z hz ↦ hr₁.2 z (List.mem_cons_of_mem _ hz)⟩,
        htail⟩

private lemma amalg_mul_factor_subgroups_decidable {G : Type u} {K₁ : Type v} {K₂ : Type w}
    [Group G] [Group K₁] [Group K₂] [Group.FG G]
    (hWP₁ : Group.HasSolvableWordProblem K₁) (hWP₂ : Group.HasSolvableWordProblem K₂)
    {j₁ : G →* K₁} {j₂ : G →* K₂} (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (hj₁_dec : Group.HasDecidableMem (j₁.range : Set K₁))
    (hj₂_dec : Group.HasDecidableMem (j₂.range : Set K₂))
    {H₁ H₂ : Subgroup G} {D₁ : Subgroup K₁} {D₂ : Subgroup K₂}
    (hD₁_inf : D₁ ⊓ j₁.range = H₁.map j₁) (hD₂_inf : D₂ ⊓ j₂.range = H₂.map j₂)
    (hD₂_dec : Group.HasDecidableMem (D₂ : Set K₂))
    (hD₂j₂ : Group.HasDecidableMem ((D₂ : Set K₂) * (j₂.range : Set K₂)))
    (hH₂H₁ : Group.HasDecidableMem ((H₂ : Set G) * (H₁ : Set G)))
    (hH₂D₁ : Group.HasDecidableMem ((H₂.map j₁ : Set K₁) * (D₁ : Set K₁)))
    (hD₂H₁ : Group.HasDecidableMem ((D₂ : Set K₂) * (H₁.map j₂ : Set K₂))) :
    Group.HasDecidableMem (((D₂.map (AmalgProd.inr j₁ j₂) : Subgroup (AmalgProd j₁ j₂)) :
        Set (AmalgProd j₁ j₂)) *
      ((D₁.map (AmalgProd.inl j₁ j₂) : Subgroup (AmalgProd j₁ j₂)) : Set (AmalgProd j₁ j₂))) := by
  classical
  let in₁ := AmalgProd.inl j₁ j₂; let in₂ := AmalgProd.inr j₁ j₂
  have hin₁ := AmalgProd.inl_injective hj₁ hj₂; have hin₂ := AmalgProd.inr_injective hj₁ hj₂
  have hH₂H₁_j₁ : Group.HasDecidableMem ((H₂.map j₁ : Set K₁) * (H₁.map j₁ : Set K₁)) := by
    rw [subgroup_map_mul_image]; exact hasDecidableMem_map_of_injective hj₁ hWP₁ hj₁_dec hH₂H₁
  obtain ⟨n₁, φ₁, hφ₁, _⟩ := id hWP₁; obtain ⟨n₂, φ₂, hφ₂, _⟩ := id hWP₂
  obtain ⟨red, hred_c, hred⟩ :=
    exists_computable_amalgReduce hφ₁ hφ₂ hWP₁ hWP₂ hj₁ hj₂ hj₁_dec hj₂_dec
  have : Group.FG j₂.range := Group.fg_of_surjective j₂.rangeRestrict_surjective
  obtain ⟨split₂, hs₂_c, hs₂⟩ := Group.exists_computable_factor_mul_fg hφ₂ hD₂_dec hD₂j₂
  let iso₂₁ : j₂.range →* K₁ := j₁.comp (MonoidHom.ofInjective hj₂).symm.toMonoidHom
  obtain ⟨lift₂₁, hl₂₁_c, hl₂₁⟩ := Group.exists_computable_lift_of_fg hφ₂ hφ₁ hWP₂ hj₂_dec iso₂₁
  have hlift_spec : ∀ v g, φ₂ v = j₂ g → φ₁ (lift₂₁ v) = j₁ g := fun v g hv ↦ by
    have hm : φ₂ v ∈ j₂.range := ⟨g, hv.symm⟩
    rw [hl₂₁ v hm, show (⟨φ₂ v, hm⟩ : j₂.range) = MonoidHom.ofInjective hj₂ g from Subtype.ext hv]
    simp [iso₂₁]
  let F₁ := FreeGroup (Fin n₁); let F₂ := FreeGroup (Fin n₂)
  let b0 : F₁ → Bool := fun u ↦ decide (φ₁ u ∈ (H₂.map j₁ : Set K₁) * (H₁.map j₁ : Set K₁))
  let bL : F₁ → Bool := fun u ↦ decide (φ₁ u ∈ (H₂.map j₁ : Set K₁) * (D₁ : Set K₁))
  let bR : F₂ → Bool := fun v ↦ decide (φ₂ v ∈ (D₂ : Set K₂) * (H₁.map j₂ : Set K₂))
  let bD₂J₂ : F₂ → Bool := fun v ↦ decide (φ₂ v ∈ (D₂ : Set K₂) * (j₂.range : Set K₂))
  have hb0 := ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hH₂H₁_j₁).decide
  have hbL := ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hH₂D₁).decide
  have hbR := ((Group.hasDecidableMem_iff_of_surjective hφ₂).mp hD₂H₁).decide
  have hbD₂J₂ := ((Group.hasDecidableMem_iff_of_surjective hφ₂).mp hD₂j₂).decide
  let f1 : F₁ ⊕ F₂ → Bool := fun s ↦ Sum.casesOn s bL bR
  let f2 : (F₁ ⊕ F₂) × (F₁ ⊕ F₂) → Bool := fun p ↦ Sum.casesOn p.1 (fun _ ↦ false) fun v ↦
    Sum.casesOn p.2 (fun u ↦ bD₂J₂ v && bL (lift₂₁ (split₂ v) * u)) (fun _ ↦ false)
  have hf1 : Computable f1 :=
    Computable.sumCasesOn Computable.id (hbL.comp Computable.snd).to₂ (hbR.comp Computable.snd).to₂
  have hf2 : Computable f2 := Computable.sumCasesOn Computable.fst (Computable.const false).to₂
    (Computable.sumCasesOn (Computable.snd.comp Computable.fst)
      (computable_bool_and (hbD₂J₂.comp (Computable.snd.comp Computable.fst))
        (hbL.comp ((hl₂₁_c.comp (hs₂_c.comp (Computable.snd.comp Computable.fst))).mul
          Computable.snd))).to₂ (Computable.const false).to₂).to₂
  let test : F₁ × List (F₁ ⊕ F₂) → Bool := fun q ↦
    match q.2 with | [] => b0 q.1 | [s] => f1 s | [s₀, s₁] => f2 (s₀, s₁) | _ => false
  have htest_c : Computable test := (computable_list_match2 hb0 hf1 hf2).of_eq fun ⟨_, l⟩ ↦ by
    rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  have hH₁D₁ : ∀ h ∈ H₁, j₁ h ∈ D₁ := fun h hh ↦ (show j₁ h ∈ D₁ ⊓ j₁.range from
    hD₁_inf ▸ ⟨h, hh, rfl⟩).1
  have hH₂D₂ : ∀ h ∈ H₂, j₂ h ∈ D₂ := fun h hh ↦ (show j₂ h ∈ D₂ ⊓ j₂.range from
    hD₂_inf ▸ ⟨h, hh, rfl⟩).1
  have hmemH₁ : ∀ g, j₁ g ∈ D₁ → g ∈ H₁ := fun g hg ↦ by
    obtain ⟨h, hh, heq⟩ : j₁ g ∈ H₁.map j₁ := hD₁_inf ▸ ⟨hg, ⟨g, rfl⟩⟩; exact hj₁ heq ▸ hh
  have hmemH₂ : ∀ g, j₂ g ∈ D₂ → g ∈ H₂ := fun g hg ↦ by
    obtain ⟨h, hh, heq⟩ : j₂ g ∈ H₂.map j₂ := hD₂_inf ▸ ⟨hg, ⟨g, rfl⟩⟩; exact hj₂ heq ▸ hh
  refine (Group.hasDecidableMem_iff_of_surjective (amalgSurj_surjective hφ₁ hφ₂)).mpr <|
    (Computable.computablePred (p := fun w ↦ test (red w) = true)
      ((htest_c.comp hred_c).of_eq fun _ ↦ by simp)).of_eq fun w ↦ ?_
  obtain ⟨heval, harnf, hnil_red, hne⟩ := hred w
  constructor
  · intro htest; rcases hl : (red w).2 with _ | ⟨u | v, _ | ⟨u' | v', _ | _⟩⟩
    all_goals try (simp [test, hl, f2] at htest; done)
    · simp only [test, hl, b0, decide_eq_true_eq] at htest
      obtain ⟨_, ⟨h₂, hh₂, rfl⟩, _, ⟨h₁, hh₁, rfl⟩, hmul⟩ := htest; dsimp only at hmul
      exact ⟨in₂ (j₂ h₂), ⟨j₂ h₂, hH₂D₂ h₂ hh₂, rfl⟩, in₁ (j₁ h₁), ⟨j₁ h₁, hH₁D₁ h₁ hh₁, rfl⟩, by
        change in₂ (j₂ h₂) * in₁ (j₁ h₁) = amalgSurj j₁ j₂ φ₁ φ₂ w
        rw [← heval, hl, List.map_nil, AmalgProd.eval_nil, mul_one, ← AmalgProd.inl_apply_eq_inr,
          ← map_mul, hmul]⟩
    · have h1 := hne (by simp [hl]); simp only [test, hl, f1, bL, decide_eq_true_eq] at htest
      obtain ⟨_, ⟨h₂, hh₂, rfl⟩, d₁, hd₁, hmul⟩ := htest; dsimp only at hmul
      exact ⟨in₂ (j₂ h₂), ⟨j₂ h₂, hH₂D₂ h₂ hh₂, rfl⟩, in₁ d₁, ⟨d₁, hd₁, rfl⟩, by
        change in₂ (j₂ h₂) * in₁ d₁ = amalgSurj j₁ j₂ φ₁ φ₂ w
        rw [← heval, hl, h1]; simp only [List.map_cons, List.map_nil, Sum.map_inl,
          AmalgProd.eval_cons, AmalgProd.eval_nil, Sum.elim_inl, map_one, one_mul, mul_one]
        rw [← AmalgProd.inl_apply_eq_inr, ← map_mul, hmul]⟩
    · have h1 := hne (by simp [hl]); simp only [test, hl, f1, bR, decide_eq_true_eq] at htest
      obtain ⟨d₂, hd₂, _, ⟨h₁, hh₁, rfl⟩, hmul⟩ := htest; dsimp only at hmul
      exact ⟨in₂ d₂, ⟨d₂, hd₂, rfl⟩, in₁ (j₁ h₁), ⟨j₁ h₁, hH₁D₁ h₁ hh₁, rfl⟩, by
        change in₂ d₂ * in₁ (j₁ h₁) = amalgSurj j₁ j₂ φ₁ φ₂ w
        rw [← heval, hl, h1]; simp only [List.map_cons, List.map_nil, Sum.map_inr,
          AmalgProd.eval_cons, AmalgProd.eval_nil, Sum.elim_inr, map_one, one_mul, mul_one]
        rw [AmalgProd.inl_apply_eq_inr, ← map_mul, hmul]⟩
    · have h1 := hne (by simp [hl])
      simp only [test, hl, f2, Bool.and_eq_true, bD₂J₂, bL, decide_eq_true_eq] at htest
      obtain ⟨⟨a₀, ha₀⟩, hd₂⟩ := hs₂ v htest.1
      obtain ⟨_, ⟨h₂, hh₂, rfl⟩, d₁, hd₁, hmul⟩ := htest.2; dsimp only at hmul
      rw [map_mul, hlift_spec (split₂ v) a₀ ha₀.symm] at hmul
      refine ⟨in₂ ((φ₂ v * (j₂ a₀)⁻¹) * j₂ h₂), ⟨_, D₂.mul_mem (ha₀ ▸ hd₂) (hH₂D₂ h₂ hh₂), rfl⟩,
        in₁ d₁, ⟨d₁, hd₁, rfl⟩, ?_⟩
      change in₂ ((φ₂ v * (j₂ a₀)⁻¹) * j₂ h₂) * in₁ d₁ = amalgSurj j₁ j₂ φ₁ φ₂ w
      rw [← heval, hl, h1]; simp only [List.map_cons, List.map_nil, Sum.map_inl, Sum.map_inr,
        AmalgProd.eval_cons, AmalgProd.eval_nil, Sum.elim_inl, Sum.elim_inr, map_one, one_mul,
        mul_one]
      change in₂ ((φ₂ v * (j₂ a₀)⁻¹) * j₂ h₂) * in₁ d₁ = in₂ (φ₂ v) * in₁ (φ₁ u')
      rw [show φ₂ v = (φ₂ v * (j₂ a₀)⁻¹) * j₂ a₀ by simp,
        show φ₁ u' = (j₁ a₀)⁻¹ * (j₁ h₂ * d₁) by rw [hmul, inv_mul_cancel_left]]
      simp only [in₁, in₂, map_mul, map_inv]
      rw [← AmalgProd.inl_apply_eq_inr j₁ j₂ a₀, ← AmalgProd.inl_apply_eq_inr j₁ j₂ h₂]; group
  · rintro ⟨_, ⟨d₂, hd₂, rfl⟩, _, ⟨d₁, hd₁, rfl⟩, hEq⟩
    change in₂ d₂ * in₁ d₁ = amalgSurj j₁ j₂ φ₁ φ₂ w at hEq
    by_cases hd₂_mem : d₂ ∈ j₂.range
    · obtain ⟨g₂, hg₂⟩ := hd₂_mem; have hg₂H₂ : g₂ ∈ H₂ := hmemH₂ g₂ (hg₂ ▸ hd₂)
      have hEq' : in₁ (j₁ g₂ * d₁) = amalgSurj j₁ j₂ φ₁ φ₂ w := by
        rw [← hEq, ← hg₂, ← AmalgProd.inl_apply_eq_inr, map_mul]
      by_cases hd₁_mem : d₁ ∈ j₁.range
      · obtain ⟨g₁, hg₁⟩ := hd₁_mem; have hg₁H₁ : g₁ ∈ H₁ := hmemH₁ g₁ (hg₁ ▸ hd₁)
        have hEq'' : in₁ (j₁ (g₂ * g₁)) = amalgSurj j₁ j₂ φ₁ φ₂ w := by rw [map_mul, hg₁, hEq']
        have hnil : (red w).2 = [] := by
          by_contra hne'; rw [hne hne', map_one, map_one, one_mul, ← hEq''] at heval
          exact AmalgProd.eval_not_mem_base_range hj₁ hj₂ (by simp [hne']) harnf ⟨g₂ * g₁,
            heval.symm⟩
        rw [hnil, List.map_nil, AmalgProd.eval_nil, mul_one, ← hEq''] at heval
        simp only [test, hnil, b0, decide_eq_true_eq]
        exact ⟨j₁ g₂, ⟨g₂, hg₂H₂, rfl⟩, j₁ g₁, ⟨g₁, hg₁H₁, rfl⟩, by
          change j₁ g₂ * j₁ g₁ = φ₁ (red w).1; rw [← map_mul]; exact (hin₁ heval).symm⟩
      · have hnot : j₁ g₂ * d₁ ∉ j₁.range := fun hm ↦ hd₁_mem <| by
          simpa [mul_assoc] using mul_mem (inv_mem (⟨g₂, rfl⟩ : j₁ g₂ ∈ j₁.range)) hm
        have hne' : (red w).2 ≠ [] := fun hnil ↦ by
          have h1 := hnil_red hnil
          rw [hnil, List.map_nil, AmalgProd.eval_nil, mul_one, ← hEq'] at heval
          exact hnot (hin₁ heval ▸ h1)
        rw [hne hne', map_one, map_one, one_mul, ← hEq'] at heval
        obtain ⟨_, t₁, u₁, hmap, hab, ht₁_red, htail⟩ := amalg_match_inl hj₁ hj₂ (h := 1)
          (a := j₁ g₂ * d₁) (t₂ := []) harnf ⟨by simp, by simpa using hnot⟩
          (by simpa [in₁] using heval)
        obtain ⟨ht₁_nil, hu₁⟩ := amalg_tail_nil hj₁ hj₂ ht₁_red (by simpa using htail)
        rcases hl : (red w).2 with _ | ⟨u | _, _ | _⟩
        all_goals try (simp [hl, ht₁_nil] at hmap; done)
        simp only [hl, List.map_cons, List.map_nil, Sum.map_inl, List.cons.injEq,
          Sum.inl.injEq] at hmap
        simp only [test, hl, f1, bL, decide_eq_true_eq]
        exact ⟨j₁ g₂, ⟨g₂, hg₂H₂, rfl⟩, d₁, hd₁, by simpa [hmap.1, hu₁] using hab.symm⟩
    · by_cases hd₁_mem : d₁ ∈ j₁.range
      · obtain ⟨g₁, hg₁⟩ := hd₁_mem; have hg₁H₁ : g₁ ∈ H₁ := hmemH₁ g₁ (hg₁ ▸ hd₁)
        have hnot : d₂ * j₂ g₁ ∉ j₂.range := fun hm ↦ hd₂_mem <| by
          simpa [mul_assoc] using mul_mem hm (inv_mem (⟨g₁, rfl⟩ : j₂ g₁ ∈ j₂.range))
        have hEq' : in₂ (d₂ * j₂ g₁) = amalgSurj j₁ j₂ φ₁ φ₂ w := by
          rw [← hEq, ← hg₁, AmalgProd.inl_apply_eq_inr, map_mul]
        have hne' : (red w).2 ≠ [] := fun hnil ↦ by
          obtain ⟨g₀, hg₀⟩ := hnil_red hnil
          rw [hnil, List.map_nil, AmalgProd.eval_nil, mul_one, ← hEq', ← hg₀,
            AmalgProd.inl_apply_eq_inr] at heval; exact hnot ⟨g₀, hin₂ heval⟩
        rw [hne hne', map_one, map_one, one_mul, ← hEq'] at heval
        obtain ⟨_, t₁, u₁, hmap, hab, ht₁_red, htail⟩ := amalg_match_inr hj₁ hj₂ (h := 1)
          (a := d₂ * j₂ g₁) (t₂ := []) harnf ⟨by simp, by simpa using hnot⟩
          (by simpa [in₂] using heval)
        obtain ⟨ht₁_nil, hu₁⟩ := amalg_tail_nil hj₁ hj₂ ht₁_red (by simpa using htail)
        rcases hl : (red w).2 with _ | ⟨_ | v, _ | _⟩
        all_goals try (simp [hl, ht₁_nil] at hmap; done)
        simp only [hl, List.map_cons, List.map_nil, Sum.map_inr, List.cons.injEq,
          Sum.inr.injEq] at hmap
        simp only [test, hl, f1, bR, decide_eq_true_eq]
        exact ⟨d₂, hd₂, j₂ g₁, ⟨g₁, hg₁H₁, rfl⟩, by simpa [hmap.1, hu₁] using hab.symm⟩
      · have hred2 : AmalgProd.IsAlternatingReduced j₁ j₂ [Sum.inr d₂, Sum.inl d₁] :=
          ⟨by simp, fun _ hs ↦ (List.mem_cons.mp hs).elim (· ▸ hd₂_mem) fun hs' ↦
            (List.mem_singleton.mp hs') ▸ hd₁_mem⟩
        have hne' : (red w).2 ≠ [] := fun hnil ↦ by
          obtain ⟨g₀, hg₀⟩ := hnil_red hnil
          rw [hnil, List.map_nil, AmalgProd.eval_nil, mul_one, ← hEq, ← hg₀] at heval
          exact AmalgProd.eval_not_mem_base_range hj₁ hj₂ (by simp) hred2 ⟨g₀, by
            simpa [in₁, in₂] using heval⟩
        rw [hne hne', map_one, map_one, one_mul, ← hEq] at heval
        obtain ⟨_, t₁, a₁, hmap₁, hab₁, ht₁_red, htail₁⟩ := amalg_match_inr hj₁ hj₂ (h := 1) harnf
          hred2 (by simpa [in₁, in₂] using heval)
        obtain ⟨_, t₂, a₂, hmap₂, hab₂, ht₂_red, htail₂⟩ := amalg_match_inl hj₁ hj₂ (h := a₁)
          (a := d₁) (t₂ := []) ht₁_red ⟨by simp, by simpa using hd₁_mem⟩ htail₁
        obtain ⟨ht₂_nil, ha₂⟩ := amalg_tail_nil hj₁ hj₂ ht₂_red (by simpa using htail₂)
        rcases hl : (red w).2 with _ | ⟨_ | v, _ | ⟨u | _, _ | _⟩⟩
        all_goals try (simp [hl, hmap₂, ht₂_nil] at hmap₁; done)
        simp only [hl, hmap₂, ht₂_nil, List.map_cons, List.map_nil, Sum.map_inl, Sum.map_inr,
          List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at hmap₁
        have hv_eq : φ₂ v = d₂ * j₂ a₁ := by simpa [hmap₁.1] using hab₁
        have hu_eq : j₁ a₁ * φ₁ u = d₁ := by simpa [hmap₁.2, ha₂] using hab₂
        have hv_mem : φ₂ v ∈ (D₂ : Set K₂) * (j₂.range : Set K₂) :=
          ⟨d₂, hd₂, j₂ a₁, ⟨a₁, rfl⟩, hv_eq.symm⟩
        obtain ⟨⟨a₀, ha₀⟩, hd₂'⟩ := hs₂ v hv_mem
        have hdiff : j₂ (a₀ * a₁⁻¹) = (φ₂ v * (j₂ a₀)⁻¹)⁻¹ * d₂ := by
          rw [hv_eq, map_mul, map_inv]; group
        simp only [test, hl, f2, Bool.and_eq_true, bD₂J₂, bL, decide_eq_true_eq]
        refine ⟨hv_mem, ⟨j₁ (a₀ * a₁⁻¹), ⟨a₀ * a₁⁻¹,
          hmemH₂ _ (hdiff ▸ D₂.mul_mem (D₂.inv_mem (ha₀ ▸ hd₂')) hd₂), rfl⟩, d₁, hd₁, ?_⟩⟩
        change j₁ (a₀ * a₁⁻¹) * d₁ = φ₁ (lift₂₁ (split₂ v) * u)
        rw [map_mul (f := φ₁), hlift_spec (split₂ v) a₀ ha₀.symm, ← hu_eq, map_mul, map_inv]; group

private lemma isFinitelyPresented_prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] :
    Group.IsFinitelyPresented (G₁ × G₂) := by
  obtain ⟨S₁, hS₁cl, hS₁fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G₁)
  obtain ⟨S₂, hS₂cl, hS₂fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G₂)
  let f : G₁ ∗ G₂ →* G₁ × G₂ := Monoid.Coprod.lift (MonoidHom.inl G₁ G₂) (MonoidHom.inr G₁ G₂)
  let comm : G₁ × G₂ → G₁ ∗ G₂ := fun p ↦ Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2 *
    (Monoid.Coprod.inl p.1)⁻¹ * (Monoid.Coprod.inr p.2)⁻¹
  refine Group.IsFinitelyPresented.of_surjective f
    (fun ⟨a, b⟩ ↦ ⟨Monoid.Coprod.inl a * Monoid.Coprod.inr b, by simp [f]⟩)
    ⟨comm '' (S₁ ×ˢ S₂), (hS₁fin.prod hS₂fin).image comm, ?_⟩
  set N := Subgroup.normalClosure (comm '' (S₁ ×ˢ S₂))
  refine le_antisymm (Subgroup.normalClosure_le_normal fun _ ⟨⟨a, b⟩, _, hr⟩ ↦ by
    subst hr; change f (comm (a, b)) = 1; simp [f, comm, Prod.ext_iff]) fun w hw ↦ ?_
  let Q := (G₁ ∗ G₂) ⧸ N; let q : G₁ ∗ G₂ →* Q := QuotientGroup.mk' N
  have hcomm_gens : ∀ a ∈ S₁, ∀ b ∈ S₂,
      Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)) := fun a ha b hb ↦ by
    have h1 : q (comm (a, b)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨(a, b), ⟨ha, hb⟩, rfl⟩)
    simp only [comm, map_mul, map_inv] at h1; exact eq_mul_of_mul_inv_eq (mul_inv_eq_one.mp h1)
  have hcomm_right : ∀ a ∈ S₁, ∀ b : G₂,
      Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)) := fun a ha b ↦
    Subgroup.closure_induction (p := fun y _ ↦ Commute (q (Monoid.Coprod.inl a))
        (q (Monoid.Coprod.inr y))) (hcomm_gens a ha) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simpa [map_mul] using h₁.mul_right h₂)
      (fun _ _ h ↦ by simpa [map_inv] using h.inv_right) (hS₂cl.symm ▸ Subgroup.mem_top b)
  have hcomm_all : ∀ a : G₁, ∀ b : G₂,
      Commute (q (Monoid.Coprod.inl a)) (q (Monoid.Coprod.inr b)) := fun a b ↦
    Subgroup.closure_induction (p := fun x _ ↦ Commute (q (Monoid.Coprod.inl x))
        (q (Monoid.Coprod.inr b))) (fun x hx ↦ hcomm_right x hx b) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simpa [map_mul] using h₁.mul_left h₂)
      (fun _ _ h ↦ by simpa [map_inv] using h.inv_left) (hS₁cl.symm ▸ Subgroup.mem_top a)
  let ψ : G₁ × G₂ →* Q :=
    { toFun := fun p ↦ q (Monoid.Coprod.inl p.1) * q (Monoid.Coprod.inr p.2)
      map_one' := by simp
      map_mul' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [mul_assoc, ← mul_assoc (q (Monoid.Coprod.inl p₂.1)), (hcomm_all p₂.1 p₁.2).eq]; group }
  have hψf : ψ.comp f = q := Monoid.Coprod.hom_ext (by ext; simp [ψ, f]) (by ext; simp [ψ, f])
  exact (QuotientGroup.eq_one_iff w).mp
    (show q w = 1 by rw [← hψf, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one])

end Helpers

/-! ### 3. Basic and Structural Closure Properties -/

section BasicClosure

/-- Every strongly benign subgroup of a finitely generated group has decidable membership. -/
theorem IsStronglyBenign.hasDecidableMem {G : Type u} [Group G] [Group.FG G]
    {H : Subgroup G} (hH : IsStronglyBenign H) : Group.HasDecidableMem (H : Set G) := by
  obtain ⟨K, _, _, ι, L, _, hι, _, hinf, hL, _, _⟩ := hH
  have hpre : (H : Set G) = ι ⁻¹' (L : Set K) := by
    ext g; simp only [Set.mem_preimage, SetLike.mem_coe]
    refine ⟨fun hg ↦ (show ι g ∈ ι.range ⊓ L from hinf ▸ ⟨g, hg, rfl⟩).2, fun hLmem ↦ ?_⟩
    obtain ⟨h, hh, heq⟩ : ι g ∈ H.map ι := hinf ▸ ⟨⟨g, rfl⟩, hLmem⟩
    exact hι heq ▸ hh
  rw [hpre]; exact hL.preimage ι

/-- Every finitely generated subgroup with decidable membership in a finitely presented group with
solvable word problem is strongly benign. -/
theorem IsStronglyBenign.of_fg {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (hWP : Group.HasSolvableWordProblem G) {H : Subgroup G} [hFG : Group.FG H]
    (hH : Group.HasDecidableMem (H : Set G)) : IsStronglyBenign H :=
  ⟨G, inferInstance, inferInstance, MonoidHom.id G, H, hWP, Function.injective_id, hFG,
    by ext; simp, hH,
    by rw [show ((MonoidHom.id G).range : Set G) = Set.univ by ext; simp]
       exact Group.hasDecidableMem_univ,
    by rw [show ((MonoidHom.id G).range : Set G) = ((⊤ : Subgroup G) : Set G) by ext; simp,
         top_mul_subgroup_univ]; exact Group.hasDecidableMem_univ⟩

/-- The trivial subgroup `⊥` of a finitely presented group with solvable word problem is strongly
benign. -/
theorem IsStronglyBenign.bot {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (hWP : Group.HasSolvableWordProblem G) : IsStronglyBenign (⊥ : Subgroup G) := by
  have : Group.FG (⊥ : Subgroup G) :=
    Group.fg_iff.mpr ⟨∅, by ext ⟨x, hx⟩; simp [Subgroup.mem_bot.mp hx], Set.finite_empty⟩
  exact IsStronglyBenign.of_fg hWP (by rw [show ((⊥ : Subgroup G) : Set G) = {1} by ext; simp]
                                       exact Group.hasDecidableMem_singleton_one_iff.mpr hWP)

/-- The whole group `⊤` of a finitely presented group with solvable word problem is strongly
benign. -/
theorem IsStronglyBenign.top {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (hWP : Group.HasSolvableWordProblem G) : IsStronglyBenign (⊤ : Subgroup G) := by
  have : Group.FG (⊤ : Subgroup G) := Group.fg_of_surjective
    (f := (Subgroup.topEquiv (G := G)).symm.toMonoidHom) (Subgroup.topEquiv (G :=
      G)).symm.surjective
  exact IsStronglyBenign.of_fg hWP (by rw [show ((⊤ : Subgroup G) : Set G) = Set.univ by ext; simp]
                                       exact Group.hasDecidableMem_univ)

/-- Strong benignity transfers across group isomorphisms (including across universes). -/
theorem IsStronglyBenign.of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} (hH : IsStronglyBenign H) :
    IsStronglyBenign (H.map e.toMonoidHom) := by
  rw [isStronglyBenign_iff_type0] at hH ⊢
  obtain ⟨K, _, _, ι, L, hWP, hι, hFG, hinf, hL, hιr, hprod⟩ := hH
  let ι' : G' →* K := ι.comp e.symm.toMonoidHom
  have hrange : ι'.range = ι.range :=
    Subgroup.ext fun _ ↦ ⟨fun ⟨g', h⟩ ↦ ⟨e.symm g', h⟩, fun ⟨g, h⟩ ↦ ⟨e g, by simpa [ι'] using h⟩⟩
  exact ⟨K, inferInstance, inferInstance, ι', L, hWP, hι.comp e.symm.injective, hFG,
    by rw [hrange, hinf, Subgroup.map_map, show ι'.comp e.toMonoidHom = ι by ext; simp [ι']],
    hL, hrange ▸ hιr, hrange ▸ hprod⟩

/-- The direct product `H₁.prod H₂` of two strongly benign subgroups is strongly benign. -/
theorem IsStronglyBenign.prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (h₁ : IsStronglyBenign H₁) (h₂ : IsStronglyBenign H₂) :
    IsStronglyBenign (H₁.prod H₂) := by
  obtain ⟨K₁, _, _, ι₁, L₁, hWP₁, hι₁, hFG₁, hinf₁, hL₁, hιr₁, hprod₁⟩ := h₁
  obtain ⟨K₂, _, _, ι₂, L₂, hWP₂, hι₂, hFG₂, hinf₂, hL₂, hιr₂, hprod₂⟩ := h₂
  let ι : G₁ × G₂ →* K₁ × K₂ := ι₁.prodMap ι₂; let L : Subgroup (K₁ × K₂) := L₁.prod L₂
  have hrange : (ι.range : Set (K₁ × K₂)) = (ι₁.range : Set K₁) ×ˢ (ι₂.range : Set K₂) := by
    ext ⟨k₁, k₂⟩; simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_prod, ι]
    exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨a, (Prod.mk.inj h).1⟩, ⟨b, (Prod.mk.inj h).2⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨⟨a, b⟩, Prod.ext ha hb⟩⟩
  have hprod_set : ((ι.range : Set (K₁ × K₂)) * (L : Set (K₁ × K₂))) =
      ((ι₁.range : Set K₁) * (L₁ : Set K₁)) ×ˢ ((ι₂.range : Set K₂) * (L₂ : Set K₂)) := by
    rw [hrange]; ext ⟨k₁, k₂⟩
    simp only [Set.mem_mul, Set.mem_prod, SetLike.mem_coe, Subgroup.mem_prod, Prod.ext_iff, L]
    exact ⟨fun ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, h1, h2⟩ ↦
        ⟨⟨a₁, ha₁, b₁, hb₁, h1⟩, ⟨a₂, ha₂, b₂, hb₂, h2⟩⟩,
      fun ⟨⟨a₁, ha₁, b₁, hb₁, h1⟩, ⟨a₂, ha₂, b₂, hb₂, h2⟩⟩ ↦
        ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, h1, h2⟩⟩
  refine ⟨K₁ × K₂, inferInstance, isFinitelyPresented_prod, ι, L, ?_,
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hι₁ (Prod.mk.inj h).1) (hι₂ (Prod.mk.inj h).2),
    Group.fg_of_surjective (f := (Subgroup.prodEquiv L₁ L₂).symm.toMonoidHom)
      (Subgroup.prodEquiv L₁ L₂).symm.surjective, ?_,
    hL₁.prod_set hL₂, hrange ▸ hιr₁.prod_set hιr₂, hprod_set ▸ hprod₁.prod_set hprod₂⟩
  · rw [← Group.hasDecidableMem_singleton_one_iff,
      show ({1} : Set (K₁ × K₂)) =
        ({1} : Set K₁) ×ˢ ({1} : Set K₂) by ext ⟨_, _⟩; simp [Prod.ext_iff]]
    exact (Group.hasDecidableMem_singleton_one_iff.mpr hWP₁).prod_set
      (Group.hasDecidableMem_singleton_one_iff.mpr hWP₂)
  · ext ⟨k₁, k₂⟩
    simp only [Subgroup.mem_inf, Subgroup.mem_map, MonoidHom.mem_range, Subgroup.mem_prod, ι, L]
    refine ⟨fun ⟨⟨⟨g₁, g₂⟩, h⟩, hk₁, hk₂⟩ ↦ ?_, fun ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, h⟩ ↦
      ⟨⟨(x₁, x₂), h⟩, (hinf₁.symm ▸ ⟨x₁, hx₁, (Prod.mk.inj h).1⟩ : k₁ ∈ ι₁.range ⊓ L₁).2,
        (hinf₂.symm ▸ ⟨x₂, hx₂, (Prod.mk.inj h).2⟩ : k₂ ∈ ι₂.range ⊓ L₂).2⟩⟩
    obtain ⟨x₁, hx₁, h1⟩ : k₁ ∈ H₁.map ι₁ := hinf₁ ▸ ⟨⟨g₁, (Prod.mk.inj h).1⟩, hk₁⟩
    obtain ⟨x₂, hx₂, h2⟩ : k₂ ∈ H₂.map ι₂ := hinf₂ ▸ ⟨⟨g₂, (Prod.mk.inj h).2⟩, hk₂⟩
    exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, Prod.ext h1 h2⟩

/-- Preimage of a strongly benign subgroup along an injective homomorphism `f : G →* G'` with
decidable `f.range` and `f.range * H'` is strongly benign. -/
theorem IsStronglyBenign.comap_of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Injective f) {H' : Subgroup G'}
    (hH' : IsStronglyBenign H') (hf_range : Group.HasDecidableMem (f.range : Set G'))
    (hfH' : Group.HasDecidableMem ((f.range : Set G') * (H' : Set G'))) :
    IsStronglyBenign (H'.comap f) := by
  have : Group.FG G' := hf_range.fg; rw [isStronglyBenign_iff_type0] at hH' ⊢
  obtain ⟨K, _, _, ι, L, hWP, hι, hFG, hinf, hL, hιr, hprod⟩ := hH'
  let ι' : G →* K := ι.comp f
  have hinf' : ι'.range ⊓ L = (H'.comap f).map ι' := by
    ext k; simp only [Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_comap,
      ι', MonoidHom.comp_apply]
    refine ⟨?_, fun ⟨g, hg, h⟩ ↦ h ▸ ⟨⟨g, rfl⟩, (show ι (f g) ∈ ι.range ⊓ L from hinf ▸ ⟨f g, hg,
      rfl⟩).2⟩⟩
    rintro ⟨⟨g, rfl⟩, hkL⟩
    obtain ⟨h', hh', heq⟩ : ι (f g) ∈ H'.map ι := hinf ▸ ⟨⟨f g, rfl⟩, hkL⟩
    exact ⟨g, hι heq ▸ hh', rfl⟩
  refine ⟨K, inferInstance, inferInstance, ι', L, hWP, hι.comp hf, hFG, hinf', hL, ?_, ?_⟩
  · rw [show (ι'.range : Set K) = ι '' (f.range : Set G') from by
      rw [show ι'.range = f.range.map ι from MonoidHom.range_comp _ _]; rfl]
    exact hasDecidableMem_map_of_injective hι hWP hιr hf_range
  · obtain ⟨nK, φK, hφK, _⟩ := id hWP; obtain ⟨nG', φG', hφG', hfH'_comp⟩ := hfH'
    have : Group.FG ι.range := Group.fg_of_surjective ι.rangeRestrict_surjective
    obtain ⟨lift, hlift_c, hlift_s⟩ := Group.exists_computable_lift_of_fg hφK hφG' hWP hιr
      (MonoidHom.ofInjective hι).symm.toMonoidHom
    obtain ⟨split, hsplit_c, hsplit_s⟩ := Group.exists_computable_factor_mul_fg hφK hιr hprod
    have hrem_c : ComputablePred fun w : FreeGroup (Fin nK) ↦
        φG' (lift (w * (split w)⁻¹)) ∈ (f.range : Set G') * (H' : Set G') :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun w ↦ lift (w * (split w)⁻¹), hlift_c.comp (Computable.id.mul hsplit_c.inv),
          fun _ ↦ Iff.rfl⟩ hfH'_comp
    have hlift_eq : ∀ w, φK w ∈ ι.range → ι (φG' (lift w)) = φK w := fun w hw ↦ by
      have : ι (φG' (lift w)) = ((MonoidHom.ofInjective hι)
          ((MonoidHom.ofInjective hι).symm ⟨φK w, hw⟩) : K) := by rw [hlift_s w hw]; rfl
      simpa using this
    refine (Group.hasDecidableMem_iff_of_surjective hφK).mpr
      ((((Group.hasDecidableMem_iff_of_surjective hφK).mp hprod).and hrem_c).of_eq fun w ↦ ⟨?_, ?_⟩)
    · rintro ⟨hw_prod, ⟨_, ⟨g, rfl⟩, h', hh', hgh'⟩⟩; dsimp only at hgh'
      obtain ⟨hℓL, hk₀⟩ := hsplit_s w hw_prod
      have hι_lift := hlift_eq (w * (split w)⁻¹) (by simpa [map_mul, map_inv] using hk₀)
      refine ⟨ι' g, ⟨g, rfl⟩, ι h' * φK (split w),
        L.mul_mem (show ι h' ∈ ι.range ⊓ L from hinf ▸ ⟨h', hh', rfl⟩).2 hℓL, ?_⟩
      change ι' g * (ι h' * φK (split w)) = φK w
      rw [show ι' g * (ι h' * φK (split w)) = ι (f g * h') * φK (split w) by
        simp [ι', map_mul, mul_assoc], hgh', hι_lift]; simp [map_mul, map_inv]
    · rintro ⟨_, ⟨g, rfl⟩, ℓ, hℓL, hEq⟩; dsimp only at hEq
      have hw_prod : φK w ∈ (ι.range : Set K) * (L : Set K) := ⟨ι (f g), ⟨f g, rfl⟩, ℓ, hℓL, hEq⟩
      refine ⟨hw_prod, ?_⟩
      obtain ⟨hℓ₀L, hk₀⟩ := hsplit_s w hw_prod
      have hι_lift := hlift_eq (w * (split w)⁻¹) (by simpa [map_mul, map_inv] using hk₀)
      set g' := φG' (lift (w * (split w)⁻¹))
      have hdiff : ι ((f g)⁻¹ * g') = ℓ * (φK (split w))⁻¹ := by
        rw [map_mul, map_inv, hι_lift, map_mul, map_inv, ← hEq]; simp [ι', mul_assoc]
      obtain ⟨h', hh', hh'eq⟩ : ι ((f g)⁻¹ * g') ∈ H'.map ι :=
        hinf ▸ ⟨⟨(f g)⁻¹ * g', rfl⟩, hdiff ▸ L.mul_mem hℓL (L.inv_mem hℓ₀L)⟩
      exact ⟨f g, ⟨g, rfl⟩, h', hh', by change f g * h' = g'; rw [hι hh'eq, mul_inv_cancel_left]⟩

/-- Image of a strongly benign subgroup along an injective homomorphism `f : G →* G'` into a
finitely presented group `G'` with solvable word problem and decidable `f.range` is strongly
benign. -/
theorem IsStronglyBenign.map_of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    [Group.FG G] [Group.IsFinitelyPresented G'] (hWP' : Group.HasSolvableWordProblem G')
    {f : G →* G'} (hf : Function.Injective f) (hf_range : Group.HasDecidableMem (f.range : Set G'))
    {H : Subgroup G} (hH : IsStronglyBenign H) : IsStronglyBenign (H.map f) := by
  obtain ⟨K, _, _, ι, L, hWP_K, hι, hFG, hinf, hL, hιr, hprod⟩ := isStronglyBenign_iff_type0.mp hH
  let P := AmalgProd f ι; let in₁ := AmalgProd.inl f ι; let in₂ := AmalgProd.inr f ι
  let L' : Subgroup P := L.map in₂
  have hin₁ := AmalgProd.inl_injective hf hι; have hin₂ := AmalgProd.inr_injective hf hι
  have hWP_P := hasSolvableWordProblem_amalgProd hWP' hWP_K hf hι hf_range hιr
  have hin₂_dec := hasDecidableMem_amalgProd_inr_range hWP' hWP_K hf hι hf_range hιr
  refine ⟨P, inferInstance, isFinitelyPresented_amalgProd f ι, in₁, L', hWP_P, hin₁,
    Group.fg_of_surjective (f := in₂.subgroupMap L) (fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩), ?_,
    by have : Group.FG K :=
      inferInstance; exact hasDecidableMem_map_of_injective hin₂ hWP_P hin₂_dec hL,
    hasDecidableMem_amalgProd_inl_range hWP' hWP_K hf hι hf_range hιr, ?_⟩
  · ext x; refine ⟨?_, fun ⟨_, ⟨h, hh, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ ⟨⟨f h, rfl⟩,
      ⟨ι h, (show ι h ∈ ι.range ⊓ L from hinf ▸ ⟨h, hh, rfl⟩).2,
        (AmalgProd.inl_apply_eq_inr f ι h).symm⟩⟩⟩
    rintro ⟨hx₁, ⟨ℓ, hℓL, rfl⟩⟩
    obtain ⟨g, hg⟩ : in₂ ℓ ∈ (in₁.comp f).range := AmalgProd.inf_range_eq hf hι ▸ ⟨hx₁, ⟨ℓ, rfl⟩⟩
    have hιg : ι g = ℓ := hin₂ (by rw [← AmalgProd.inl_apply_eq_inr f ι g]; exact hg)
    obtain ⟨h, hh, hheq⟩ : ι g ∈ H.map ι := hinf ▸ ⟨⟨g, rfl⟩, hιg ▸ hℓL⟩
    exact ⟨f g, ⟨g, hι hheq ▸ hh, rfl⟩, hg⟩
  · have hLι := (Group.hasDecidableMem_mul_subgroup_comm L ι.range).mpr hprod
    have hfac := amalg_mul_factor_subgroups_decidable hWP' hWP_K hf hι hf_range hιr
      (D₁ := ⊤) (D₂ := L) (H₁ := ⊤) (H₂ := H) (by ext; simp) (by rw [inf_comm]; exact hinf) hL hLι
      (by rw [subgroup_mul_top_univ]; exact Group.hasDecidableMem_univ)
      (by rw [subgroup_mul_top_univ]; exact Group.hasDecidableMem_univ)
      (by rw [show ((⊤ : Subgroup G).map ι : Subgroup K) = ι.range by ext; simp]; exact hLι)
    rw [show ((⊤ : Subgroup G').map in₁ : Subgroup P) = in₁.range by ext; simp] at hfac
    exact (Group.hasDecidableMem_mul_subgroup_comm in₁.range L').mpr hfac

end BasicClosure

/-! ### 4. Strong Intersection Closure -/

section StrongInf

private lemma exists_reflHNN_of_strongBenign {G : Type u} [Group G] [Group.FG G] {H : Subgroup G}
    (hH : IsStronglyBenign H) :
    ∃ (K₁ : Type u) (_ : Group K₁) (_ : Group.IsFinitelyPresented K₁) (j : G →* K₁) (t : K₁),
      Group.HasSolvableWordProblem K₁ ∧ Function.Injective j ∧
      Group.HasDecidableMem (j.range : Set K₁) ∧
      (∀ g : G, t⁻¹ * j g * t ∈ j.range ↔ g ∈ H) ∧ (∀ g : G, t * j g * t⁻¹ ∈ j.range ↔ g ∈ H) ∧
      (∀ g ∈ H, t⁻¹ * j g * t = j g) ∧ (∀ g ∈ H, t * j g * t⁻¹ = j g) ∧
      (∀ S : Subgroup G, Group.HasDecidableMem ((S : Set G) * (H : Set G)) →
        Group.HasDecidableMem ((S.map j : Set K₁) *
          ((j.range.map (MulAut.conj t⁻¹).toMonoidHom : Subgroup K₁) : Set K₁))) ∧
      (∀ S : Subgroup G, Group.HasDecidableMem ((S : Set G) * (H : Set G)) →
        Group.HasDecidableMem ((S.map j : Set K₁) *
          ((j.range.map (MulAut.conj t).toMonoidHom : Subgroup K₁) : Set K₁))) := by
  obtain ⟨M, _, _, ι, L, hWP, hι, hFG, hinf, hL, hιr, hprod⟩ := hH
  let K₁ := HNNExtension M L L (MulEquiv.refl L); let j : G →* K₁ := HNNExtension.of.comp ι
  have hWP₁ := hasSolvableWordProblem_hnnExtension L L (MulEquiv.refl L) hWP hL hL
  have hmemH : ∀ g : G, ι g ∈ L ↔ g ∈ H := fun g ↦
    ⟨fun hm ↦ by obtain ⟨h, hh, heq⟩ : ι g ∈ H.map ι := hinf ▸ ⟨⟨g, rfl⟩, hm⟩; exact hι heq ▸ hh,
      fun hg ↦ (show ι g ∈ ι.range ⊓ L from hinf ▸ ⟨g, hg, rfl⟩).2⟩
  have hconj_inv : ∀ g ∈ H, (HNNExtension.t⁻¹ : K₁) * j g * HNNExtension.t = j g := fun g hg ↦ by
    simpa [j] using (HNNExtension.equiv_symm_eq_conj (φ :=
      MulEquiv.refl L) ⟨ι g, (hmemH g).mpr hg⟩).symm
  have hconj_t : ∀ g ∈ H, (HNNExtension.t : K₁) * j g * HNNExtension.t⁻¹ = j g := fun g hg ↦ by
    simpa [j] using (HNNExtension.equiv_eq_conj (φ := MulEquiv.refl L) ⟨ι g, (hmemH g).mpr hg⟩).symm
  have hSH_map : ∀ S : Subgroup G, Group.HasDecidableMem ((S : Set G) * (H : Set G)) →
      Group.HasDecidableMem (((S.map ι : Subgroup M) : Set M) *
        ((ι.range ⊓ L : Subgroup M) : Set M)) := fun S hSH ↦ by
    rw [hinf, subgroup_map_mul_image]; exact hasDecidableMem_map_of_injective hι hWP hιr hSH
  refine ⟨K₁, inferInstance, isFinitelyPresented_hnnExtension L L (MulEquiv.refl L), j,
    HNNExtension.t, hWP₁, (HNNExtension.of_injective _).comp hι, ?_,
    fun g ↦ ⟨fun ⟨g', hg'⟩ ↦ (hmemH g).mp (HNNExtension.inv_t_mul_of_mul_t_mem_range_iff.mp
        ⟨ι g', hg'⟩), fun hg ↦ ⟨g, (hconj_inv g hg).symm⟩⟩,
    fun g ↦ ⟨fun ⟨g', hg'⟩ ↦ (hmemH g).mp (HNNExtension.t_mul_of_mul_inv_t_mem_range_iff.mp
        ⟨ι g', hg'⟩), fun hg ↦ ⟨g, (hconj_t g hg).symm⟩⟩,
    hconj_inv, hconj_t,
    fun S hSH ↦ by
      rw [← Subgroup.map_map, ← (MonoidHom.range_comp (HNNExtension.of (φ :=
        MulEquiv.refl L)) ι).symm]
      exact hasDecidableMem_mul_conj_inv_t L hL ι.range hιr hprod (S.map ι)
        (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩) (hSH_map S hSH),
    fun S hSH ↦ by
      rw [← Subgroup.map_map, ← (MonoidHom.range_comp (HNNExtension.of (φ :=
        MulEquiv.refl L)) ι).symm]
      exact hasDecidableMem_mul_conj_t L hL ι.range hιr hprod (S.map ι)
        (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩) (hSH_map S hSH)⟩
  have : Group.FG M := inferInstance
  rw [show (j.range : Set K₁) = HNNExtension.of '' (ι.range : Set M) from by
    rw [show j.range = ι.range.map HNNExtension.of from MonoidHom.range_comp _ _]; rfl]
  exact hasDecidableMem_map_of_injective (HNNExtension.of_injective _) hWP₁
    (hasDecidableMem_of_range_hnnExtension L L (MulEquiv.refl L) hWP hL hL) hιr

/-- **Strong Intersection Theorem**: in a finitely presented group `G` with solvable word problem,
if `H₁, H₂ ≤ G` are strongly benign and `(H₂ : Set G) * (H₁ : Set G)` has decidable membership in
`G`, then `H₁ ⊓ H₂` is strongly benign. -/
theorem IsStronglyBenign.inf {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (_hWP : Group.HasSolvableWordProblem G) {H₁ H₂ : Subgroup G}
    (h₁ : IsStronglyBenign H₁) (h₂ : IsStronglyBenign H₂)
    (hH₂H₁ : Group.HasDecidableMem ((H₂ : Set G) * (H₁ : Set G))) :
    IsStronglyBenign (H₁ ⊓ H₂) := by
  obtain ⟨K₁, _, _, j₁, t₁, hWP_K₁, hj₁, hj₁_dec, ht₁_inv_mem, _, ht₁_inv, _, hconj1_inv, _⟩ :=
    exists_reflHNN_of_strongBenign h₁
  obtain ⟨K₂, _, _, j₂, t₂, hWP_K₂, hj₂, hj₂_dec, _, ht₂_mem, ht₂_inv, ht₂_fwd, _, hconj2_t⟩ :=
    exists_reflHNN_of_strongBenign h₂
  let K := AmalgProd j₁ j₂; let in₁ := AmalgProd.inl j₁ j₂; let in₂ := AmalgProd.inr j₁ j₂
  let ιG : G →* K := in₁.comp j₁; let c : K := (in₁ t₁ * in₂ t₂)⁻¹
  let L : Subgroup K := ιG.range.map (MulAut.conj c).toMonoidHom
  have hin₁ := AmalgProd.inl_injective hj₁ hj₂; have hin₂ := AmalgProd.inr_injective hj₁ hj₂
  have hιG_dec := hasDecidableMem_amalgProd_base_range hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec
  have hc_conj : ∀ g : G, c * ιG g * c⁻¹ = in₂ t₂⁻¹ * (in₁ t₁⁻¹ * ιG g * in₁ t₁) * in₂ t₂ :=
    fun g ↦ by simp [c, map_inv, mul_assoc]
  refine ⟨K, inferInstance, isFinitelyPresented_amalgProd j₁ j₂, ιG, L,
    hasSolvableWordProblem_amalgProd hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec, hin₁.comp hj₁, ?_, ?_,
    hιG_dec.conj_image c, hιG_dec, ?_⟩
  · have : Group.FG ιG.range := Group.fg_of_surjective ιG.rangeRestrict_surjective
    exact Group.fg_of_surjective (f := (MulAut.conj c).toMonoidHom.subgroupMap ιG.range)
      (fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
  · ext x; constructor
    · rintro ⟨⟨g₁, rfl⟩, ⟨_, ⟨g₂, rfl⟩, hEq⟩⟩
      change c * ιG g₂ * c⁻¹ = ιG g₁ at hEq; rw [hc_conj] at hEq
      have hmid : in₂ (t₂ * j₂ g₁ * t₂⁻¹) = in₁ (t₁⁻¹ * j₁ g₂ * t₁) := by
        have h1 := congrArg (fun z ↦ in₂ t₂ * z * in₂ t₂⁻¹) hEq.symm
        simp only [ιG, MonoidHom.comp_apply] at h1 ⊢
        rw [AmalgProd.inl_apply_eq_inr j₁ j₂ g₁] at h1; simpa [map_mul, map_inv, mul_assoc] using h1
      obtain ⟨g₃, hg₃⟩ : in₁ (t₁⁻¹ * j₁ g₂ * t₁) ∈ ιG.range :=
        AmalgProd.inf_range_eq hj₁ hj₂ ▸ ⟨⟨t₁⁻¹ * j₁ g₂ * t₁, rfl⟩, ⟨t₂ * j₂ g₁ * t₂⁻¹, hmid⟩⟩
      have h1_eq : t₁⁻¹ * j₁ g₂ * t₁ = j₁ g₃ := hin₁ hg₃.symm
      have hg₂H₁ : g₂ ∈ H₁ := (ht₁_inv_mem g₂).mp ⟨g₃, h1_eq.symm⟩
      have h2_eq : t₂ * j₂ g₁ * t₂⁻¹ = j₂ g₃ :=
        hin₂ (hmid.trans (hg₃.symm.trans (AmalgProd.inl_apply_eq_inr j₁ j₂ g₃)))
      have hg₁H₂ : g₁ ∈ H₂ := (ht₂_mem g₁).mp ⟨g₃, h2_eq.symm⟩
      exact ⟨g₁, ⟨(hj₂ ((ht₂_fwd g₁ hg₁H₂).symm.trans h2_eq)).trans
        (hj₁ ((ht₁_inv g₂ hg₂H₁).symm.trans h1_eq)).symm ▸ hg₂H₁, hg₁H₂⟩, rfl⟩
    · rintro ⟨g, ⟨hg₁, hg₂⟩, rfl⟩
      refine ⟨⟨g, rfl⟩, ⟨ιG g, ⟨g, rfl⟩, ?_⟩⟩
      change c * ιG g * c⁻¹ = ιG g; rw [hc_conj]
      rw [show in₁ t₁⁻¹ * ιG g * in₁ t₁ = ιG g by
        change in₁ t₁⁻¹ * in₁ (j₁ g) * in₁ t₁ = in₁ (j₁ g)
        rw [← map_mul, ← map_mul, ht₁_inv g hg₁]]
      change in₂ t₂⁻¹ * in₁ (j₁ g) * in₂ t₂ = in₁ (j₁ g)
      rw [AmalgProd.inl_apply_eq_inr j₁ j₂ g, ← map_mul, ← map_mul, ht₂_inv g hg₂]
  · let D₁ : Subgroup K₁ := j₁.range.map (MulAut.conj t₁⁻¹).toMonoidHom
    let D₂ : Subgroup K₂ := j₂.range.map (MulAut.conj t₂).toMonoidHom
    have hD₁_inf : D₁ ⊓ j₁.range = H₁.map j₁ := by
      ext x; refine ⟨?_, ?_⟩
      · rintro ⟨⟨_, ⟨g, rfl⟩, rfl⟩, hx⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hx ⊢
        exact ⟨g, (ht₁_inv_mem g).mp hx, (ht₁_inv g ((ht₁_inv_mem g).mp hx)).symm⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨j₁ g, ⟨g, rfl⟩, by simpa [MulAut.conj_apply] using ht₁_inv g hg⟩, ⟨g, rfl⟩⟩
    have hD₂_inf : D₂ ⊓ j₂.range = H₂.map j₂ := by
      ext x; refine ⟨?_, ?_⟩
      · rintro ⟨⟨_, ⟨g, rfl⟩, rfl⟩, hx⟩
        exact ⟨g, (ht₂_mem g).mp hx, (ht₂_fwd g ((ht₂_mem g).mp hx)).symm⟩
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨j₂ g, ⟨g, rfl⟩, ht₂_fwd g hg⟩, ⟨g, rfl⟩⟩
    have hD₂j₂ : Group.HasDecidableMem ((D₂ : Set K₂) * (j₂.range : Set K₂)) := by
      have hraw := hconj2_t ⊤ (by rw [top_mul_subgroup_univ]; exact Group.hasDecidableMem_univ)
      rw [show ((⊤ : Subgroup G).map j₂ : Subgroup K₂) = j₂.range by ext; simp] at hraw
      exact (Group.hasDecidableMem_mul_subgroup_comm D₂ j₂.range).mpr hraw
    have hfac := amalg_mul_factor_subgroups_decidable hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec
      hD₁_inf hD₂_inf (hj₂_dec.conj_image t₂) hD₂j₂ hH₂H₁ (hconj1_inv H₂ hH₂H₁)
      ((Group.hasDecidableMem_mul_subgroup_comm D₂ (H₁.map j₂)).mpr
        (hconj2_t H₁ ((Group.hasDecidableMem_mul_subgroup_comm H₁ H₂).mpr hH₂H₁)))
    have hmul_id : ∀ g₁ g₂ : G, in₂ t₂⁻¹ * (in₂ (t₂ * j₂ g₁ * t₂⁻¹) * in₁ (t₁⁻¹ * j₁ g₂ * t₁)) *
        (in₂ t₂⁻¹)⁻¹ = ιG g₁ * (c * ιG g₂ * c⁻¹) := fun g₁ g₂ ↦ by
      rw [hc_conj]; simp only [ιG, in₁, in₂, MonoidHom.comp_apply, map_mul, map_inv, inv_inv]
      rw [AmalgProd.inl_apply_eq_inr j₁ j₂ g₁]; group
    have hconj_eq : (MulAut.conj (in₂ t₂⁻¹)) '' (((D₂.map in₂ : Subgroup K) : Set K) *
        ((D₁.map in₁ : Subgroup K) : Set K)) = (ιG.range : Set K) * (L : Set K) := by
      ext x; simp only [Set.mem_image, Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map,
        MonoidHom.mem_range, MulAut.conj_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨g₁, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨g₂, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨ιG g₁, ⟨g₁, rfl⟩, c * ιG g₂ * c⁻¹, ⟨ιG g₂, ⟨g₂, rfl⟩, rfl⟩, by
          simpa [MulAut.conj_apply] using (hmul_id g₁ g₂).symm⟩
      · rintro ⟨_, ⟨g₁, rfl⟩, _, ⟨_, ⟨g₂, rfl⟩, rfl⟩, rfl⟩
        exact ⟨in₂ (t₂ * j₂ g₁ * t₂⁻¹) * in₁ (t₁⁻¹ * j₁ g₂ * t₁),
          ⟨_, ⟨_, ⟨j₂ g₁, ⟨g₁, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨j₁ g₂, ⟨g₂, rfl⟩, rfl⟩, rfl⟩, by
            simp [MulAut.conj_apply]⟩, by simpa using hmul_id g₁ g₂⟩
    rw [← hconj_eq]; exact hfac.conj_image (in₂ t₂⁻¹)

end StrongInf

/-! ### 5. Strong Partial-Automorphism Closure -/

section PartialAutClosure

/-- The **partial-automorphism closure** of a subgroup `S₀ ≤ G` under finitely many automorphisms
`θ i : MulAut G` restricted to domains `A i` and codomains `B i`: the smallest subgroup `S ≤ G`
containing `S₀` and closed under `(S ⊓ A i).map (θ i)` and `(S ⊓ B i).map (θ i).symm`. -/
abbrev partialAutClosure {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) : Subgroup G :=
  HigmanEmbedding.partialAutClosure S₀ A B θ

/-- Definitional unfolding of `ClaphamEmbedding.partialAutClosure`. -/
theorem partialAutClosure_def {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) :
    partialAutClosure S₀ A B θ = sInf {S : Subgroup G | S₀ ≤ S ∧
      (∀ i, (S ⊓ A i).map (θ i).toMonoidHom ≤ S) ∧
      (∀ i, (S ⊓ B i).map (θ i).symm.toMonoidHom ≤ S)} :=
  congrArg sInf (Set.ext fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩⟩)

/-- `S₀` is contained in its partial-automorphism closure. -/
theorem le_partialAutClosure {G : Type u} [Group G] {S₀ : Subgroup G} {k : ℕ}
    {A B : Fin k → Subgroup G} {θ : Fin k → MulAut G} : S₀ ≤ partialAutClosure S₀ A B θ :=
  HigmanEmbedding.le_partialAutClosure S₀ A B θ

/-- Induction principle for `ClaphamEmbedding.partialAutClosure`. -/
theorem partialAutClosure_le {G : Type u} [Group G] {S₀ T : Subgroup G} {k : ℕ}
    {A B : Fin k → Subgroup G} {θ : Fin k → MulAut G} (h₀ : S₀ ≤ T)
    (hA : ∀ i, (T ⊓ A i).map (θ i).toMonoidHom ≤ T)
    (hB : ∀ i, (T ⊓ B i).map (θ i).symm.toMonoidHom ≤ T) :
    partialAutClosure S₀ A B θ ≤ T := sInf_le ⟨h₀, fun i ↦ ⟨hA i, hB i⟩⟩

/-- `partialAutClosure S₀ A B θ` is closed under each forward partial automorphism `θ i` on
`A i`. -/
theorem partialAutClosure_map_le {G : Type u} [Group G] {S₀ : Subgroup G} {k : ℕ}
    {A B : Fin k → Subgroup G} {θ : Fin k → MulAut G} (i : Fin k) :
    (partialAutClosure S₀ A B θ ⊓ A i).map (θ i).toMonoidHom ≤ partialAutClosure S₀ A B θ :=
  HigmanEmbedding.partialAutClosure_map_le S₀ A B θ i

/-- `partialAutClosure S₀ A B θ` is closed under each inverse partial automorphism `(θ i).symm` on
`B i`. -/
theorem partialAutClosure_map_inv_le {G : Type u} [Group G] {S₀ : Subgroup G} {k : ℕ}
    {A B : Fin k → Subgroup G} {θ : Fin k → MulAut G} (i : Fin k) :
    (partialAutClosure S₀ A B θ ⊓ B i).map (θ i).symm.toMonoidHom ≤ partialAutClosure S₀ A B θ :=
  HigmanEmbedding.partialAutClosure_map_inv_le S₀ A B θ i

section HNNGreedy

private def tPow {H : Type*} [Group H] {U V : Subgroup H} {φ : U ≃* V} (b : Bool) :
    HNNExtension H U V φ := if b then HNNExtension.t else HNNExtension.t⁻¹

private def hnnDom {H : Type*} [Group H] (U V : Subgroup H) (b : Bool) : Subgroup H :=
  if b then V else U

private def hnnMap {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) :
    ∀ (b : Bool), hnnDom U V b → H
  | true, v => (φ.symm v : H)
  | false, u => (φ u : H)

private lemma hnnMap_mem_S {H : Type*} [Group H] {U V S_H : Subgroup H} (φ : U ≃* V)
    (hφ_S : ∀ u : U, (u : H) ∈ S_H ↔ (φ u : H) ∈ S_H) (b : Bool) (x : hnnDom U V b) :
    hnnMap φ b x ∈ S_H ↔ (x : H) ∈ S_H := by
  cases b with
  | true => dsimp only [hnnDom,
    ↓reduceIte] at x; exact (hφ_S (φ.symm x)).trans (by rw [φ.apply_symm_apply])
  | false => exact (hφ_S x).symm

private lemma hnn_of_mul_tPow {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) (b : Bool)
    (x : hnnDom U V b) :
    HNNExtension.of (φ := φ) (x : H) * tPow b = tPow b * HNNExtension.of (hnnMap φ b x) := by
  cases b with
  | true =>
    dsimp only [hnnDom, ↓reduceIte] at x
    have h := HNNExtension.equiv_eq_conj (φ := φ) (φ.symm x)
    rw [φ.apply_symm_apply] at h; simp only [tPow, hnnMap, ↓reduceIte]; rw [h]; group
  | false =>
    dsimp only [hnnDom, Bool.false_eq_true, ↓reduceIte] at x
    have h := HNNExtension.equiv_symm_eq_conj (φ := φ) (φ x)
    rw [φ.symm_apply_apply] at h; simp only [tPow, hnnMap, Bool.false_eq_true,
      ↓reduceIte]; rw [h]; group

private def hnnEval {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) (h₀ : H)
    (l : List (Bool × H)) : HNNExtension H U V φ :=
  HNNExtension.of h₀ * (l.map fun p ↦ tPow p.1 * HNNExtension.of p.2).prod

private lemma hnnEval_cons {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) (h₀ : H)
    (b : Bool) (h₁ : H) (r : List (Bool × H)) :
    hnnEval φ h₀ ((b, h₁) :: r) = HNNExtension.of h₀ * tPow b * hnnEval φ h₁ r := by
  simp [hnnEval, mul_assoc]

private def IsPinchFreeH {H : Type*} [Group H] (U V : Subgroup H) (l : List (Bool × H)) : Prop :=
  l.IsChain fun p q ↦ p.1 = !q.1 → p.2 ∉ hnnDom U V q.1

private def b2u (b : Bool) : ℤˣ := if b then 1 else -1

private def toHNNRW {H : Type*} [Group H] {U V : Subgroup H} (h₀ : H) (l : List (Bool × H))
    (hpf : IsPinchFreeH U V l) : HNNExtension.NormalWord.ReducedWord H U V where
  head := h₀
  toList := l.map fun p ↦ (b2u p.1, p.2)
  chain := by
    rw [List.isChain_map]; refine hpf.imp fun p q hpq hm ↦ ?_
    cases hb₁ : p.1 <;> cases hb₂ : q.1
    · rfl
    · exact (hpq (by simp [hb₁, hb₂]) (by simpa [hb₁, hb₂, b2u, hnnDom] using hm)).elim
    · exact (hpq (by simp [hb₁, hb₂]) (by simpa [hb₁, hb₂, b2u, hnnDom] using hm)).elim
    · rfl

private lemma toHNNRW_prod {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) (h₀ : H)
    (l : List (Bool × H)) (hpf : IsPinchFreeH U V l) :
    (toHNNRW h₀ l hpf).prod φ = hnnEval φ h₀ l := by
  simp only [HNNExtension.NormalWord.ReducedWord.prod, toHNNRW, hnnEval, List.map_map]
  congr 2; exact List.map_congr_left fun ⟨b, _⟩ _ ↦ by cases b <;> simp [b2u, tPow]

private def mulLastHNN {H : Type*} [Group H] (hend : H) : List (Bool × H) → List (Bool × H)
  | [] => []
  | [(b, s)] => [(b, s * hend)]
  | p :: q :: r => p :: mulLastHNN hend (q :: r)

private lemma mulLastHNN_pinchFree {H : Type*} [Group H] {U V : Subgroup H} (hend : H) :
    ∀ {l : List (Bool × H)}, IsPinchFreeH U V l → IsPinchFreeH U V (mulLastHNN hend l)
  | [], _ => by simp [mulLastHNN, IsPinchFreeH]
  | [_], _ => by simp [mulLastHNN, IsPinchFreeH]
  | p :: q :: r, hpf => by
    have hc := List.isChain_cons_cons.mp hpf
    cases r with
    | nil => exact List.isChain_cons_cons.mpr ⟨by simpa [mulLastHNN] using hc.1, .singleton _⟩
    | cons _ _ => exact List.isChain_cons_cons.mpr ⟨hc.1, mulLastHNN_pinchFree hend hc.2⟩

private lemma hnnEval_mulLastHNN {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) (hend : H)
    (s₀ : H) : ∀ {l : List (Bool × H)}, l ≠ [] →
      hnnEval φ s₀ (mulLastHNN hend l) = hnnEval φ s₀ l * HNNExtension.of hend
  | [], hne => (hne rfl).elim
  | [(_, _)], _ => by simp [mulLastHNN, hnnEval, map_mul, mul_assoc]
  | (_, s) :: q :: r, _ => by
    rw [mulLastHNN, hnnEval_cons, hnnEval_mulLastHNN φ hend s (l := q :: r) (by simp),
      ← mul_assoc, ← hnnEval_cons]

private lemma mem_LP_imp_pinchFree {H : Type*} [Group H] {U V S_H : Subgroup H} (φ : U ≃* V)
    (hφ_S : ∀ u : U, (u : H) ∈ S_H ↔ (φ u : H) ∈ S_H) {d : HNNExtension H U V φ}
    (hd : d ∈ S_H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t) :
    ∃ (s₀ : H) (l' : List (Bool × H)), s₀ ∈ S_H ∧ (∀ p ∈ l', p.2 ∈ S_H) ∧
      IsPinchFreeH U V l' ∧ hnnEval φ s₀ l' = d := by
  let InLP : HNNExtension H U V φ → Prop := fun x ↦
    ∃ (s₀ : H) (l' : List (Bool × H)), s₀ ∈ S_H ∧ (∀ p ∈ l', p.2 ∈ S_H) ∧
      IsPinchFreeH U V l' ∧ hnnEval φ s₀ l' = x
  have hmul_S : ∀ s ∈ S_H, ∀ y, InLP y → InLP (HNNExtension.of s * y) :=
    fun s hs _ ⟨s₀, l', hs₀, hl', hpf, hy⟩ ↦
      ⟨s * s₀, l', S_H.mul_mem hs hs₀, hl', hpf, by rw [← hy]; simp [hnnEval, map_mul, mul_assoc]⟩
  have hmul_tPow : ∀ b : Bool, ∀ y, InLP y → InLP (tPow b * y) :=
      fun b _ ⟨s₀, l', hs₀, hl', hpf, hy⟩ ↦ by
    subst hy; cases l' with
    | nil => exact ⟨1, [(b, s₀)], S_H.one_mem, by simp [hs₀], by simp [IsPinchFreeH],
      by simp [hnnEval]⟩
    | cons p r =>
      by_cases hp : p.1 = !b ∧ s₀ ∈ hnnDom U V (!b)
      · refine ⟨hnnMap φ (!b) ⟨s₀, hp.2⟩ * p.2, r,
          S_H.mul_mem ((hnnMap_mem_S φ hφ_S (!b) ⟨s₀,
            hp.2⟩).mpr hs₀) (hl' p (List.mem_cons_self ..)),
          fun q hq ↦ hl' q (List.mem_cons_of_mem _ hq), (List.isChain_cons.mp hpf).2, ?_⟩
        have hconj : tPow (φ := φ) b * HNNExtension.of s₀ * tPow (!b) =
            HNNExtension.of (hnnMap φ (!b) ⟨s₀, hp.2⟩) := by
          cases b <;> [exact (HNNExtension.equiv_symm_eq_conj (φ := φ) ⟨s₀, hp.2⟩).symm;
            exact (HNNExtension.equiv_eq_conj (φ := φ) ⟨s₀, hp.2⟩).symm]
        rw [show hnnEval φ s₀ (p :: r) = HNNExtension.of s₀ * tPow (!b) * hnnEval φ p.2 r by
          rw [← hp.1, ← hnnEval_cons], ← mul_assoc, ← mul_assoc, hconj]
        simp [hnnEval, map_mul, mul_assoc]
      · refine ⟨1, (b, s₀) :: p :: r, S_H.one_mem, fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hs₀)
          (hl' q), List.isChain_cons_cons.mpr ⟨fun hnb hm ↦ ?_, hpf⟩, by simp [hnnEval, mul_assoc]⟩
        have hp1 : p.1 = !b := by cases b <;> cases h : p.1 <;> simp_all
        exact hp ⟨hp1, hp1 ▸ hm⟩
  let K : Subgroup (HNNExtension H U V φ) :=
    { carrier := {g | (∀ y, InLP y → InLP (g * y)) ∧ (∀ y, InLP y → InLP (g⁻¹ * y))}
      one_mem' := ⟨fun _ hy ↦ by simpa using hy, fun _ hy ↦ by simpa using hy⟩
      mul_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨fun y hy ↦ by rw [mul_assoc]; exact a1 _ (b1 y hy),
        fun y hy ↦ by rw [mul_inv_rev, mul_assoc]; exact b2 _ (a2 y hy)⟩
      inv_mem' := fun ⟨a1, a2⟩ ↦ ⟨a2, fun y hy ↦ by simpa using a1 y hy⟩ }
  have hle : S_H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t ≤ K := sup_le
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hmul_S s hs,
      fun y hy ↦ by rw [← map_inv]; exact hmul_S s⁻¹ (S_H.inv_mem hs) y hy⟩)
    (Subgroup.zpowers_le.mpr ⟨hmul_tPow true, hmul_tPow false⟩)
  have hres := (hle hd).1 1 ⟨1, [], S_H.one_mem, by simp, by simp [IsPinchFreeH], by simp [hnnEval]⟩
  rwa [mul_one] at hres

private def HasHNNChain {H : Type*} [Group H] {U V : Subgroup H} (φ : U ≃* V) (S_H : Subgroup H)
    (Pend : H → Prop) : H → List (Bool × H) → Prop
  | cur, [] => Pend cur
  | cur, (b, h₁) :: r =>
      ∃ x : hnnDom U V b, cur * (x : H)⁻¹ ∈ S_H ∧ HasHNNChain φ S_H Pend (hnnMap φ b x * h₁) r

private lemma hasHNNChain_mul_S {H : Type*} [Group H] {U V S_H : Subgroup H} (φ : U ≃* V)
    {Pend : H → Prop} (hPend : ∀ s ∈ S_H, ∀ h, Pend (s * h) ↔ Pend h)
    {s cur : H} (hs : s ∈ S_H) : ∀ l : List (Bool × H),
    HasHNNChain φ S_H Pend (s * cur) l ↔ HasHNNChain φ S_H Pend cur l
  | [] => hPend s hs cur
  | _ :: _ => exists_congr fun _ ↦ and_congr_left fun _ ↦
      ⟨fun hm ↦ by simpa [mul_assoc] using S_H.mul_mem (S_H.inv_mem hs) hm,
        fun hm ↦ by simpa [mul_assoc] using S_H.mul_mem hs hm⟩

private lemma hasHNNChain_sound {H : Type*} [Group H] {U V S_H : Subgroup H} (φ : U ≃* V)
    {Pend : H → Prop} : ∀ (l : List (Bool × H)) (cur : H), HasHNNChain φ S_H Pend cur l →
      ∃ d ∈ S_H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t,
        ∃ hend : H, Pend hend ∧ hnnEval φ cur l = d * HNNExtension.of hend
  | [], cur, hc => ⟨1, one_mem _, cur, hc, by simp [hnnEval]⟩
  | (b, h₁) :: r, cur, ⟨x, hxS, hcr⟩ => by
    obtain ⟨d, hd, hend, hPend, heq⟩ := hasHNNChain_sound φ r _ hcr
    refine ⟨HNNExtension.of (cur * (x : H)⁻¹) * tPow b * d,
      mul_mem (mul_mem (Subgroup.mem_sup_left ⟨_, hxS, rfl⟩)
        (Subgroup.mem_sup_right (by cases b <;> simp [tPow, Subgroup.mem_zpowers]))) hd,
      hend, hPend, ?_⟩
    have hcur : HNNExtension.of (φ := φ) cur * tPow b =
        HNNExtension.of (cur * (x : H)⁻¹) * tPow b * HNNExtension.of (hnnMap φ b x) := by
      rw [mul_assoc, ← hnn_of_mul_tPow φ b x, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
    rw [hnnEval_cons, hcur, mul_assoc, show HNNExtension.of (hnnMap φ b x) * hnnEval φ h₁ r =
      hnnEval φ (hnnMap φ b x * h₁) r by simp [hnnEval, map_mul, mul_assoc], heq]; group

private lemma hasHNNChain_complete {H : Type*} [Group H] {U V S_H : Subgroup H} (φ : U ≃* V)
    {Pend : H → Prop} (hPend : ∀ s ∈ S_H, ∀ h, Pend (s * h) ↔ Pend h) {hend : H}
    (hEnd : Pend hend) : ∀ (l l' : List (Bool × H)) (h₀ s₀ : H),
      IsPinchFreeH U V l → IsPinchFreeH U V l' → s₀ ∈ S_H → (∀ p ∈ l', p.2 ∈ S_H) →
      hnnEval φ h₀ l = hnnEval φ s₀ l' * HNNExtension.of hend → HasHNNChain φ S_H Pend h₀ l
  | [], [], h₀, s₀, _, _, hs₀, _, heq => by
    simp only [hnnEval, List.map_nil, List.prod_nil, mul_one, ← map_mul] at heq
    rw [HNNExtension.of_injective φ heq]; exact (hPend s₀ hs₀ hend).mpr hEnd
  | [], p :: r', h₀, s₀, _, hpf', _, _, heq => by
    exfalso; have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ
      (toHNNRW s₀ (mulLastHNN hend (p :: r')) (mulLastHNN_pinchFree hend hpf'))
      ⟨h₀, by rw [toHNNRW_prod, hnnEval_mulLastHNN φ hend s₀ (by simp), ← heq]; simp [hnnEval]⟩
    cases r' <;> simp [toHNNRW, mulLastHNN] at hnil
  | (b, h₁) :: r, [], h₀, s₀, hpf, _, _, _, heq => by
    exfalso; have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ
      (toHNNRW h₀ ((b, h₁) :: r) hpf)
      ⟨s₀ * hend, by rw [toHNNRW_prod, heq]; simp [hnnEval, map_mul]⟩
    simp [toHNNRW] at hnil
  | (b, h₁) :: r, (b', s₁) :: r', h₀, s₀, hpf, hpf', hs₀, hl', heq => by
    have hprod : (toHNNRW h₀ ((b, h₁) :: r) hpf).prod φ =
        (toHNNRW s₀ (mulLastHNN hend ((b', s₁) :: r'))
          (mulLastHNN_pinchFree hend hpf')).prod φ := by
      rw [toHNNRW_prod, toHNNRW_prod, hnnEval_mulLastHNN φ hend s₀ (by simp), heq]
    obtain ⟨hfst, hhead⟩ := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hprod
    have hbb' : b = b' := by
      have h1 : b2u b = b2u b' := by
        cases r' <;> simp only [toHNNRW, mulLastHNN, List.map_cons, List.map_nil,
          List.cons.injEq] at hfst <;> exact hfst.1
      cases b <;> cases b' <;> simp_all [b2u]
    subst hbb'
    have hcos := hhead (b2u b) (by simp [toHNNRW]); dsimp only [toHNNRW] at hcos
    let x : hnnDom U V b := ⟨s₀⁻¹ * h₀, by
      have h : h₀⁻¹ * s₀ ∈ hnnDom U V b := by cases b <;> simpa [b2u, hnnDom] using hcos
      simpa [mul_inv_rev] using (hnnDom U V b).inv_mem h⟩
    have htail : hnnEval φ (hnnMap φ b x * h₁) r = hnnEval φ s₁ r' * HNNExtension.of hend := by
      apply mul_left_cancel (a := HNNExtension.of s₀ * tPow b)
      have hL : HNNExtension.of s₀ * tPow b * hnnEval φ (hnnMap φ b x * h₁) r =
          hnnEval φ h₀ ((b, h₁) :: r) := by
        rw [show hnnEval φ (hnnMap φ b x * h₁) r = HNNExtension.of (hnnMap φ b x) * hnnEval φ h₁ r
            by simp [hnnEval, map_mul, mul_assoc], ← mul_assoc, mul_assoc (HNNExtension.of s₀),
          ← hnn_of_mul_tPow φ b x, ← mul_assoc, ← map_mul, show s₀ * (x : H) = h₀ by simp [x],
          hnnEval_cons]
      rw [hL, heq, hnnEval_cons, mul_assoc]
    exact ⟨x, by simpa [x] using hs₀, hasHNNChain_complete φ hPend hEnd r r' _ s₁
      (List.isChain_cons.mp hpf).2 (List.isChain_cons.mp hpf').2 (hl' (b,
        s₁) (List.mem_cons_self ..))
      (fun p hp ↦ hl' p (List.mem_cons_of_mem _ hp)) htail⟩

private def hnnGreedyStep {n : ℕ} (inSU inSV : FreeGroup (Fin n) → Bool)
    (splitU splitV fU fV : FreeGroup (Fin n) → FreeGroup (Fin n))
    (st p : Bool × FreeGroup (Fin n)) : Bool × FreeGroup (Fin n) :=
  cond st.1 (cond p.1
    (cond (inSV st.2) (true, fV (splitV st.2) * p.2) (false, 1))
    (cond (inSU st.2) (true, fU (splitU st.2) * p.2) (false, 1))) (false, 1)

private lemma computable_hnnGreedyStep {n : ℕ} {inSU inSV : FreeGroup (Fin n) → Bool}
    {splitU splitV fU fV : FreeGroup (Fin n) → FreeGroup (Fin n)}
    (hSU : Computable inSU) (hSV : Computable inSV) (hsU : Computable splitU)
    (hsV : Computable splitV) (hfU : Computable fU) (hfV : Computable fV) :
    Computable₂ (hnnGreedyStep inSU inSV splitU splitV fU fV) := by
  let hcur : Computable fun q : (Bool × FreeGroup (Fin n)) × (Bool × FreeGroup (Fin n)) ↦ q.1.2 :=
    Computable.snd.comp Computable.fst
  let hnext : Computable fun q : (Bool × FreeGroup (Fin n)) × (Bool × FreeGroup (Fin n)) ↦ q.2.2 :=
    Computable.snd.comp Computable.snd
  exact Computable.cond (Computable.fst.comp Computable.fst)
    (Computable.cond (Computable.fst.comp Computable.snd)
      (Computable.cond (hSV.comp hcur)
        ((Computable.const true).pair ((hfV.comp (hsV.comp hcur)).mul hnext))
        (Computable.const (false, 1)))
      (Computable.cond (hSU.comp hcur)
        ((Computable.const true).pair ((hfU.comp (hsU.comp hcur)).mul hnext))
        (Computable.const (false, 1)))) (Computable.const (false, 1))

private lemma foldl_hnnGreedyStep_false {n : ℕ} (inSU inSV : FreeGroup (Fin n) → Bool)
    (splitU splitV fU fV : FreeGroup (Fin n) → FreeGroup (Fin n)) (c : FreeGroup (Fin n))
    (l : List (Bool × FreeGroup (Fin n))) :
    (l.foldl (hnnGreedyStep inSU inSV splitU splitV fU fV) (false, c)).1 = false := by
  induction l generalizing c with | nil => rfl | cons _ _ ih => simpa [hnnGreedyStep] using ih 1

private lemma foldl_hnnGreedyStep_spec {H : Type*} [Group H] {U V S_H : Subgroup H}
    (φ : U ≃* V) (hφ_S : ∀ u : U, (u : H) ∈ S_H ↔ (φ u : H) ∈ S_H)
    {Pend : H → Prop} (hPend : ∀ s ∈ S_H, ∀ h, Pend (s * h) ↔ Pend h)
    {n : ℕ} {φH : FreeGroup (Fin n) →* H} {inSU inSV : FreeGroup (Fin n) → Bool}
    {splitU splitV fU fV : FreeGroup (Fin n) → FreeGroup (Fin n)}
    (hinSU : ∀ z, inSU z = true ↔ φH z ∈ (S_H : Set H) * (U : Set H))
    (hinSV : ∀ z, inSV z = true ↔ φH z ∈ (S_H : Set H) * (V : Set H))
    (hsU : ∀ z, φH z ∈ (S_H : Set H) * (U : Set H) →
      φH (splitU z) ∈ U ∧ φH z * (φH (splitU z))⁻¹ ∈ S_H)
    (hsV : ∀ z, φH z ∈ (S_H : Set H) * (V : Set H) →
      φH (splitV z) ∈ V ∧ φH z * (φH (splitV z))⁻¹ ∈ S_H)
    (hfU : ∀ (z : FreeGroup (Fin n)) (h : φH z ∈ U), φH (fU z) = (φ ⟨φH z, h⟩ : H))
    (hfV : ∀ (z : FreeGroup (Fin n)) (h : φH z ∈ V), φH (fV z) = (φ.symm ⟨φH z, h⟩ : H))
    (l : List (Bool × FreeGroup (Fin n))) : ∀ cur : FreeGroup (Fin n),
      let res := l.foldl (hnnGreedyStep inSU inSV splitU splitV fU fV) (true, cur)
      res.1 = true ∧ Pend (φH res.2) ↔
        HasHNNChain φ S_H Pend (φH cur) (l.map fun p ↦ (p.1, φH p.2)) := by
  let inS : Bool → FreeGroup (Fin n) → Bool := fun b ↦ if b then inSV else inSU
  let spl : Bool → FreeGroup (Fin n) → FreeGroup (Fin n) := fun b ↦ if b then splitV else splitU
  let fM : Bool → FreeGroup (Fin n) → FreeGroup (Fin n) := fun b ↦ if b then fV else fU
  have hinS : ∀ b z, inS b z = true ↔ φH z ∈ (S_H : Set H) * (hnnDom U V b : Set H) :=
    fun b z ↦ by cases b <;> [exact hinSU z; exact hinSV z]
  have hspl : ∀ b z, φH z ∈ (S_H : Set H) * (hnnDom U V b : Set H) →
      φH (spl b z) ∈ hnnDom U V b ∧ φH z * (φH (spl b z))⁻¹ ∈ S_H :=
    fun b z h ↦ by cases b <;> [exact hsU z h; exact hsV z h]
  have hfM : ∀ b z (h : φH z ∈ hnnDom U V b), φH (fM b z) = hnnMap φ b ⟨φH z, h⟩ :=
    fun b z h ↦ by cases b <;> [exact hfU z h; exact hfV z h]
  induction l with
  | nil => intro cur; simp [HasHNNChain]
  | cons p r ih =>
    intro cur; rcases p with ⟨b, w₁⟩
    rw [List.foldl_cons, show hnnGreedyStep inSU inSV splitU splitV fU fV (true, cur) (b, w₁) =
      cond (inS b cur) (true, fM b (spl b cur) * w₁) (false, 1) by cases b <;> rfl]
    cases hc : inS b cur with
    | false =>
      have hno : ¬ HasHNNChain φ S_H Pend (φH cur) ((b, φH w₁) :: r.map fun q ↦ (q.1, φH q.2)) :=
        fun ⟨x, hxS, _⟩ ↦ absurd ((hinS b cur).mpr ⟨_, hxS, x, x.property, by group⟩) (by simp [hc])
      simp [foldl_hnnGreedyStep_false inSU inSV splitU splitV fU fV 1 r, hno]
    | true =>
      obtain ⟨hx₀, hcurS⟩ := hspl b cur ((hinS b cur).mp hc)
      let x₀ : hnnDom U V b := ⟨φH (spl b cur), hx₀⟩
      have hnext : φH (fM b (spl b cur) * w₁) = hnnMap φ b x₀ * φH w₁ := by
        rw [map_mul, hfM b (spl b cur) hx₀]
      simp only [Bool.cond_true, List.map_cons]
      refine (ih _).trans (hnext ▸ ⟨fun h ↦ ⟨x₀, hcurS, h⟩, fun ⟨x, hxS, h⟩ ↦ ?_⟩)
      have hdiffS : (x₀ * x⁻¹ : hnnDom U V b).val ∈ S_H := by
        change (x₀ : H) * (x : H)⁻¹ ∈ S_H
        rw [show (x₀ : H) * (x : H)⁻¹ = (φH cur * (x₀ : H)⁻¹)⁻¹ * (φH cur * (x : H)⁻¹) by group]
        exact S_H.mul_mem (S_H.inv_mem hcurS) hxS
      have hmul : hnnMap φ b x₀ = hnnMap φ b (x₀ * x⁻¹) * hnnMap φ b x := by
        cases b with
        | false =>
          dsimp only [hnnDom, Bool.false_eq_true, ↓reduceIte] at x x₀
          have h := congrArg (fun z : V ↦ (z : H)) (φ.map_mul (x₀ * x⁻¹) x)
          rw [inv_mul_cancel_right] at h; exact h
        | true =>
          dsimp only [hnnDom, ↓reduceIte] at x x₀
          have h := congrArg (fun z : U ↦ (z : H)) (φ.symm.map_mul (x₀ * x⁻¹) x)
          rw [inv_mul_cancel_right] at h; exact h
      rw [hmul, mul_assoc]
      exact (hasHNNChain_mul_S φ hPend ((hnnMap_mem_S φ hφ_S b (x₀ * x⁻¹)).mpr hdiffS) _).mpr h

private lemma hnn_greedy_decidable {H : Type*} [Group H] (hWP_H : Group.HasSolvableWordProblem H)
    {U V S_H G_H : Subgroup H} (φ : U ≃* V) [Group.FG U] (hSG : S_H ≤ G_H)
    (hU_dec : Group.HasDecidableMem (U : Set H)) (hV_dec : Group.HasDecidableMem (V : Set H))
    (hS_dec : Group.HasDecidableMem (S_H : Set H)) (hG_dec : Group.HasDecidableMem (G_H : Set H))
    (hSU_dec : Group.HasDecidableMem ((S_H : Set H) * (U : Set H)))
    (hSV_dec : Group.HasDecidableMem ((S_H : Set H) * (V : Set H)))
    (hφ_S : ∀ u : U, (u : H) ∈ S_H ↔ (φ u : H) ∈ S_H) :
    let P := HNNExtension H U V φ
    let L_P : Subgroup P := S_H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t
    G_H.map HNNExtension.of ⊓ L_P = S_H.map HNNExtension.of ∧ Group.HasDecidableMem (L_P : Set P) ∧
      Group.HasDecidableMem (((G_H.map HNNExtension.of : Subgroup P) : Set P) * (L_P : Set P)) := by
  classical
  dsimp only; set P := HNNExtension H U V φ
  set L_P : Subgroup P := S_H.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t
  have hinf : G_H.map HNNExtension.of ⊓ L_P = S_H.map HNNExtension.of := by
    ext x; refine ⟨?_, fun ⟨s, hs, h⟩ ↦ h ▸ ⟨⟨s, hSG hs, rfl⟩, Subgroup.mem_sup_left ⟨s, hs, rfl⟩⟩⟩
    rintro ⟨⟨g, _, rfl⟩, hxLP⟩
    obtain ⟨s₀, l', hs₀, _, hpf', heq⟩ := mem_LP_imp_pinchFree φ hφ_S hxLP
    have hl' : l' = [] := List.map_eq_nil_iff.mp
      (HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ (toHNNRW s₀ l' hpf')
        ⟨g, by rw [toHNNRW_prod, heq]⟩)
    subst hl'; exact ⟨s₀, hs₀, by simpa [hnnEval] using heq⟩
  have : Group.FG V := Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective
  obtain ⟨n, φH, hφH, _⟩ := id hWP_H
  obtain ⟨fU, hfU_c, hfU⟩ :=
    Group.exists_computable_lift_of_fg hφH hφH hWP_H hU_dec (V.subtype.comp φ.toMonoidHom)
  obtain ⟨fV, hfV_c, hfV⟩ :=
    Group.exists_computable_lift_of_fg hφH hφH hWP_H hV_dec (U.subtype.comp φ.symm.toMonoidHom)
  obtain ⟨red, hred_c, hred_eval, hred_pf⟩ := exists_computable_hnnReduce φH U V φ
    ((Group.hasDecidableMem_iff_of_surjective hφH).mp hU_dec)
    ((Group.hasDecidableMem_iff_of_surjective hφH).mp hV_dec) fU fV hfU_c hfV_c hfU hfV
  obtain ⟨splitU, hsU_c, hsU⟩ := Group.exists_computable_factor_mul_fg hφH hS_dec hSU_dec
  obtain ⟨splitV, hsV_c, hsV⟩ := Group.exists_computable_factor_mul_fg hφH hS_dec hSV_dec
  let inSU : FreeGroup (Fin n) → Bool := fun z ↦ decide (φH z ∈ (S_H : Set H) * (U : Set H))
  let inSV : FreeGroup (Fin n) → Bool := fun z ↦ decide (φH z ∈ (S_H : Set H) * (V : Set H))
  have hstep_c := computable_hnnGreedyStep
    ((Group.hasDecidableMem_iff_of_surjective hφH).mp hSU_dec).decide
    ((Group.hasDecidableMem_iff_of_surjective hφH).mp hSV_dec).decide hsU_c hsV_c hfU_c hfV_c
  let run := fun w : FreeGroup (Option (Fin n)) ↦
    (red w).2.foldl (hnnGreedyStep inSU inSV splitU splitV fU fV) (true, (red w).1)
  have hrun_c : Computable run := Computable.list_foldl (Computable.snd.comp hred_c)
    ((Computable.const true).pair (Computable.fst.comp hred_c))
    (hstep_c.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  have hok_c := (Computable.fst.comp hrun_c).computablePred_eq (Computable.const true)
  have hEval_eq : ∀ w : FreeGroup (Option (Fin n)),
      hnnEval φ (φH (red w).1) ((red w).2.map fun p ↦ (p.1, φH p.2)) = hnnWordHom φH φ w :=
    fun w ↦ by rw [← hred_eval w, hnnWordEval_def, hnnEval, List.map_map]; rfl
  have hPF_eq : ∀ w : FreeGroup (Option (Fin n)),
      IsPinchFreeH U V ((red w).2.map fun p ↦ (p.1, φH p.2)) := fun w ↦ by
    have hpf := hred_pf w; rw [isHNNPinchFree_def] at hpf
    exact List.isChain_map_of_isChain (fun p : Bool × FreeGroup (Fin n) ↦ (p.1, φH p.2))
      (fun p q h hnb ↦ by cases hp : p.1 <;> cases hq : q.1 <;> simp_all [hnnDom]) hpf
  have hmul_sub : ∀ {T : Subgroup H} (_ : S_H ≤ T) (hT : Group.HasDecidableMem (T : Set H)),
      Group.HasDecidableMem ((L_P : Set P) * ((T.map HNNExtension.of : Subgroup P) : Set P)) := by
    intro T hST hT
    have hT_c : ComputablePred fun w : FreeGroup (Option (Fin n)) ↦ φH (run w).2 ∈ T :=
      ComputablePred.computable_of_manyOneReducible ⟨fun w ↦ (run w).2, Computable.snd.comp hrun_c,
        fun _ ↦ Iff.rfl⟩ ((Group.hasDecidableMem_iff_of_surjective hφH).mp hT)
    have hT_inv : ∀ s ∈ S_H, ∀ h, s * h ∈ T ↔ h ∈ T := fun s hs h ↦
      ⟨fun hm ↦ by simpa [mul_assoc] using T.mul_mem (T.inv_mem (hST hs)) hm, T.mul_mem (hST hs)⟩
    refine (Group.hasDecidableMem_iff_of_surjective (hnnWordHom_surjective φH φ hφH)).mpr
      ((hok_c.and hT_c).of_eq fun w ↦ (foldl_hnnGreedyStep_spec φ hφ_S hT_inv
        (fun _ ↦ decide_eq_true_iff) (fun _ ↦ decide_eq_true_iff) hsU hsV hfU hfV
        (red w).2 (red w).1).trans ⟨fun hc ↦ ?_, fun ⟨d, hd, _, ⟨hend, hEnd, rfl⟩, heq⟩ ↦ ?_⟩)
    · obtain ⟨d, hd, hend, hEnd, heq⟩ := hasHNNChain_sound φ _ _ hc
      exact ⟨d, hd, HNNExtension.of hend, ⟨hend, hEnd, rfl⟩, ((hEval_eq w).symm.trans heq).symm⟩
    · obtain ⟨s₀, l', hs₀, hl', hpf', hdeq⟩ := mem_LP_imp_pinchFree φ hφ_S hd
      exact hasHNNChain_complete φ hT_inv hEnd _ l' _ s₀ (hPF_eq w) hpf' hs₀ hl'
        (by rw [hEval_eq w, ← heq, hdeq])
  have hLP_eq : ((L_P : Set P) * ((S_H.map HNNExtension.of : Subgroup P) : Set P)) =
    (L_P : Set P) :=
    Set.ext fun x ↦ ⟨fun ⟨_, ha, _, hb, h⟩ ↦ h ▸ L_P.mul_mem ha (Subgroup.mem_sup_left hb),
      fun hx ↦ ⟨x, hx, 1, one_mem _, mul_one x⟩⟩
  exact ⟨hinf, hLP_eq ▸ hmul_sub le_rfl hS_dec,
    (Group.hasDecidableMem_mul_subgroup_comm _ L_P).mpr (hmul_sub hSG hG_dec)⟩

end HNNGreedy

private lemma exists_single_strongPartialAut_ext {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] {A B S : Subgroup G} {θ : MulAut G}
    (hA : IsStronglyBenign A) (hB : IsStronglyBenign B) (hAB : A.map θ.toMonoidHom = B)
    (hSA : (S ⊓ A).map θ.toMonoidHom ≤ S) (hSB : (S ⊓ B).map θ.symm.toMonoidHom ≤ S)
    (hS_dec : Group.HasDecidableMem (S : Set G))
    (hSA_dec : Group.HasDecidableMem ((S : Set G) * (A : Set G)))
    (hSB_dec : Group.HasDecidableMem ((S : Set G) * (B : Set G))) :
    ∃ (P : Type u) (_ : Group P) (_ : Group.IsFinitelyPresented P) (ιP : G →* P) (τ : P),
      let L_P : Subgroup P := S.map ιP ⊔ Subgroup.zpowers τ
      Group.HasSolvableWordProblem P ∧ Function.Injective ιP ∧
      (∀ g ∈ A, τ * ιP g * τ⁻¹ = ιP (θ g)) ∧ (∀ g ∈ B, τ⁻¹ * ιP g * τ = ιP (θ.symm g)) ∧
      ιP.range ⊓ L_P = S.map ιP ∧ Group.HasDecidableMem (L_P : Set P) ∧
      Group.HasDecidableMem (ιP.range : Set P) ∧
      Group.HasDecidableMem ((ιP.range : Set P) * (L_P : Set P)) := by
  obtain ⟨K₁, _, _, j₁, t₁, hWP_K₁, hj₁, hj₁_dec, ht₁_inv_mem, _, ht₁_inv, _, hconj1_inv, _⟩ :=
    exists_reflHNN_of_strongBenign hA
  obtain ⟨K₂, _, _, j₂, t₂, hWP_K₂, hj₂, hj₂_dec, ht₂_inv_mem, _, ht₂_inv, _, hconj2_inv, _⟩ :=
    exists_reflHNN_of_strongBenign hB
  let H := AmalgProd j₁ j₂; let in₁ := AmalgProd.inl j₁ j₂; let in₂ := AmalgProd.inr j₁ j₂
  let ιH : G →* H := in₁.comp j₁; have hin₁ := AmalgProd.inl_injective hj₁ hj₂
  have hin₂ := AmalgProd.inr_injective hj₁ hj₂; have hιH : Function.Injective ιH := hin₁.comp hj₁
  have hFP_H : Group.IsFinitelyPresented H := isFinitelyPresented_amalgProd j₁ j₂
  have hWP_H := hasSolvableWordProblem_amalgProd hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec
  have hιH_dec := hasDecidableMem_amalgProd_base_range hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec
  have hin₁_dec := hasDecidableMem_amalgProd_inl_range hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec
  have hin₂_dec := hasDecidableMem_amalgProd_inr_range hWP_K₁ hWP_K₂ hj₁ hj₂ hj₁_dec hj₂_dec
  let fU : G →* H := (MulAut.conj (in₁ t₁)⁻¹).toMonoidHom.comp ιH
  let fV : G →* H := (MulAut.conj (in₂ t₂)⁻¹).toMonoidHom.comp ιH
  have hfU : Function.Injective fU := (MulAut.conj (in₁ t₁)⁻¹).injective.comp hιH
  have hfV : Function.Injective fV := (MulAut.conj (in₂ t₂)⁻¹).injective.comp hιH
  let U : Subgroup H := fU.range; let V : Subgroup H := fV.range
  let φ : U ≃* V := (MonoidHom.ofInjective hfU).symm.trans (θ.trans (MonoidHom.ofInjective hfV))
  have hFG_U : Group.FG U := Group.fg_of_surjective fU.rangeRestrict_surjective
  have hU_dec : Group.HasDecidableMem (U : Set H) := by
    rw [show U = ιH.range.map (MulAut.conj (in₁ t₁)⁻¹).toMonoidHom from MonoidHom.range_comp _ _]
    exact hιH_dec.conj_image (in₁ t₁)⁻¹
  have hV_dec : Group.HasDecidableMem (V : Set H) := by
    rw [show V = ιH.range.map (MulAut.conj (in₂ t₂)⁻¹).toMonoidHom from MonoidHom.range_comp _ _]
    exact hιH_dec.conj_image (in₂ t₂)⁻¹
  have hfU_A : ∀ g ∈ A, fU g = ιH g := fun g hg ↦ by
    simp only [fU, ιH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [← map_inv, ← map_mul, ← map_mul, ht₁_inv g hg]
  have hfV_B : ∀ g ∈ B, fV g = ιH g := fun g hg ↦ by
    simp only [fV, ιH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [AmalgProd.inl_apply_eq_inr j₁ j₂ g, ← map_inv, ← map_mul, ← map_mul, ht₂_inv g hg]
  have hφ_S : ∀ x : U, (x : H) ∈ S.map ιH ↔ (φ x : H) ∈ S.map ιH := fun x ↦ by
    obtain ⟨g, hg⟩ := x.property
    have hφx : (φ x : H) = fV (θ g) := by
      rw [show x = MonoidHom.ofInjective hfU g from Subtype.ext hg.symm]
      simp only [φ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
    rw [← hg, hφx]; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, hsg⟩
      have h1 : t₁⁻¹ * j₁ g * t₁ = j₁ s := hin₁ (by simpa [fU, ιH, map_mul, map_inv] using hsg.symm)
      have hgA : g ∈ A := (ht₁_inv_mem g).mp ⟨s, h1.symm⟩
      exact ⟨θ g, hSA ⟨g, ⟨(hj₁ ((ht₁_inv g hgA).symm.trans h1)) ▸ hs, hgA⟩, rfl⟩,
        (hfV_B (θ g) (hAB ▸ ⟨g, hgA, rfl⟩)).symm⟩
    · rintro ⟨s, hs, hsg⟩
      have h1 : t₂⁻¹ * j₂ (θ g) * t₂ = j₂ s := hin₂ (by
        have h' : (in₂ t₂)⁻¹ * in₂ (j₂ (θ g)) * in₂ t₂ = in₂ (j₂ s) := by
          simpa [fV, ιH, in₁, in₂, AmalgProd.inl_apply_eq_inr] using hsg.symm
        simpa [map_mul, map_inv] using h')
      have hθB : θ g ∈ B := (ht₂_inv_mem (θ g)).mp ⟨s, h1.symm⟩
      obtain ⟨a, ha, haeq⟩ : θ g ∈ A.map θ.toMonoidHom := hAB.symm ▸ hθB
      exact ⟨g, by simpa using hSB ⟨θ g, ⟨(hj₂ ((ht₂_inv (θ g) hθB).symm.trans h1)) ▸ hs, hθB⟩,
        rfl⟩, (hfU_A g (θ.injective haeq ▸ ha)).symm⟩
  have hSU_dec : Group.HasDecidableMem (((S.map ιH : Subgroup H) : Set H) * (U : Set H)) := by
    have : Group.FG K₁ := inferInstance
    rw [show S.map ιH = (S.map j₁).map in₁ from (Subgroup.map_map _ _ _).symm,
      show U = (j₁.range.map (MulAut.conj t₁⁻¹).toMonoidHom).map in₁ from Subgroup.ext fun y ↦ by
        simp only [U, MonoidHom.mem_range, Subgroup.mem_map]
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, ⟨j₁ g, ⟨g, rfl⟩, rfl⟩, by simpa [fU, ιH, map_mul,
          map_inv] using hg⟩,
          fun ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg⟩ ↦ ⟨g, by simpa [fU, ιH, map_mul, map_inv] using hg⟩⟩,
      subgroup_map_mul_image]
    exact hasDecidableMem_map_of_injective hin₁ hWP_H hin₁_dec (hconj1_inv S hSA_dec)
  have hSV_dec : Group.HasDecidableMem (((S.map ιH : Subgroup H) : Set H) * (V : Set H)) := by
    have : Group.FG K₂ := inferInstance
    rw [show S.map ιH = (S.map j₂).map in₂ by rw [Subgroup.map_map, ← AmalgProd.inl_comp j₁ j₂],
      show V = (j₂.range.map (MulAut.conj t₂⁻¹).toMonoidHom).map in₂ from Subgroup.ext fun y ↦ by
        simp only [V, MonoidHom.mem_range, Subgroup.mem_map]
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, ⟨j₂ g, ⟨g, rfl⟩, rfl⟩, by
            simpa [fV, ιH, in₁, in₂, AmalgProd.inl_apply_eq_inr, map_mul, map_inv] using hg⟩,
          fun ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg⟩ ↦ ⟨g, by
            simpa [fV, ιH, in₁, in₂, AmalgProd.inl_apply_eq_inr, map_mul, map_inv] using hg⟩⟩,
      subgroup_map_mul_image]
    exact hasDecidableMem_map_of_injective hin₂ hWP_H hin₂_dec (hconj2_inv S hSB_dec)
  let P := HNNExtension H U V φ; let ιP : G →* P := HNNExtension.of.comp ιH
  have hWP_P := hasSolvableWordProblem_hnnExtension U V φ hWP_H hU_dec hV_dec
  obtain ⟨hinf_P, hLP_dec, hprod_P⟩ := hnn_greedy_decidable hWP_H φ
    (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩) hU_dec hV_dec
    (hasDecidableMem_map_of_injective hιH hWP_H hιH_dec hS_dec) hιH_dec hSU_dec hSV_dec hφ_S
  rw [Subgroup.map_map] at hinf_P hLP_dec hprod_P; rw [← MonoidHom.range_comp] at hinf_P hprod_P
  refine ⟨P, inferInstance, isFinitelyPresented_hnnExtension U V φ, ιP, HNNExtension.t, hWP_P,
    (HNNExtension.of_injective _).comp hιH, fun g hg ↦ ?_, fun g hg ↦ ?_, hinf_P, hLP_dec, ?_,
    hprod_P⟩
  · have h1 := HNNExtension.equiv_eq_conj (φ := φ) (MonoidHom.ofInjective hfU g)
    have hL : (φ (MonoidHom.ofInjective hfU g) : H) = ιH (θ g) := by
      simp only [φ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      exact hfV_B (θ g) (hAB ▸ ⟨g, hg, rfl⟩)
    rw [hL, show ((MonoidHom.ofInjective hfU g) : H) = ιH g from hfU_A g hg] at h1; exact h1.symm
  · obtain ⟨a, ha, haeq⟩ : g ∈ A.map θ.toMonoidHom := hAB.symm ▸ hg
    have h1 := HNNExtension.equiv_symm_eq_conj (φ := φ) (MonoidHom.ofInjective hfV g)
    have hL : (φ.symm (MonoidHom.ofInjective hfV g) : H) = ιH (θ.symm g) := by
      simp only [φ, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]
      exact hfU_A (θ.symm g) (by simpa [← haeq] using ha)
    rw [hL, show ((MonoidHom.ofInjective hfV g) : H) = ιH g from hfV_B g hg] at h1; exact h1.symm
  · have : Group.FG H := inferInstance
    rw [show (ιP.range : Set P) = HNNExtension.of '' (ιH.range : Set H) from by
      rw [show ιP.range = ιH.range.map HNNExtension.of from MonoidHom.range_comp _ _]; rfl]
    exact hasDecidableMem_map_of_injective (HNNExtension.of_injective _) hWP_P
      (hasDecidableMem_of_range_hnnExtension U V φ hWP_H hU_dec hV_dec) hιH_dec

private lemma exists_tower_strongPartialAut_ext {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] (hWP : Group.HasSolvableWordProblem G) {S : Subgroup G}
    (hS_dec : Group.HasDecidableMem (S : Set G)) :
    ∀ {k : ℕ} (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G),
      (∀ i, IsStronglyBenign (A i)) → (∀ i, IsStronglyBenign (B i)) →
      (∀ i, (A i).map (θ i).toMonoidHom = B i) →
      (∀ i, (S ⊓ A i).map (θ i).toMonoidHom ≤ S) →
      (∀ i, (S ⊓ B i).map (θ i).symm.toMonoidHom ≤ S) →
      (∀ i, Group.HasDecidableMem ((S : Set G) * (A i : Set G))) →
      (∀ i, Group.HasDecidableMem ((S : Set G) * (B i : Set G))) →
      ∃ (Q : Type u) (_ : Group Q) (_ : Group.IsFinitelyPresented Q)
        (ιQ : G →* Q) (τ : Fin k → Q),
        let D : Subgroup Q := S.map ιQ ⊔ Subgroup.closure (Set.range τ)
        Group.HasSolvableWordProblem Q ∧ Function.Injective ιQ ∧
        (∀ i, ∀ g ∈ A i, τ i * ιQ g * (τ i)⁻¹ = ιQ (θ i g)) ∧
        (∀ i, ∀ g ∈ B i, (τ i)⁻¹ * ιQ g * τ i = ιQ ((θ i).symm g)) ∧
        ιQ.range ⊓ D = S.map ιQ ∧ Group.HasDecidableMem (D : Set Q) ∧
        Group.HasDecidableMem (ιQ.range : Set Q) ∧
        Group.HasDecidableMem ((ιQ.range : Set Q) * (D : Set Q))
  | 0, _, _, _, _, _, _, _, _, _, _ => by
    have hD : S.map (MonoidHom.id G) ⊔ Subgroup.closure (Set.range (Fin.elim0 : Fin 0 → G)) = S :=
      by simp [Set.range_eq_empty]
    refine ⟨G, inferInstance, inferInstance, MonoidHom.id G, Fin.elim0, hWP,
      Function.injective_id, fun i ↦ i.elim0, fun i ↦ i.elim0, by rw [hD]; ext; simp,
      by simpa [hD] using hS_dec,
      by rw [show ((MonoidHom.id G).range : Set G) = Set.univ by ext; simp]
         exact Group.hasDecidableMem_univ,
      by rw [show ((MonoidHom.id G).range : Set G) = ((⊤ : Subgroup G) : Set G) by ext; simp,
           top_mul_subgroup_univ]; exact Group.hasDecidableMem_univ⟩
  | k + 1, A, B, θ, hA, hB, hAB, hSA, hSB, hSA_dec, hSB_dec => by
    obtain ⟨Q₁, _, _, ι₁, τ₁, hWP₁, hι₁, hτ₁A, hτ₁B, hinf₁, hD₁, hι₁r, hprod₁⟩ :=
      exists_tower_strongPartialAut_ext hWP hS_dec (A ∘ Fin.castSucc) (B ∘ Fin.castSucc)
        (θ ∘ Fin.castSucc) (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc)
        (fun i ↦ hAB i.castSucc) (fun i ↦ hSA i.castSucc) (fun i ↦ hSB i.castSucc)
        (fun i ↦ hSA_dec i.castSucc) (fun i ↦ hSB_dec i.castSucc)
    obtain ⟨P, _, _, ιP, τlast, hWPP, hιP, hτPA, hτPB, hinfP, hLP, hιPr, hprodP⟩ :=
      exists_single_strongPartialAut_ext (hA (Fin.last k)) (hB (Fin.last k)) (hAB (Fin.last k))
        (hSA (Fin.last k)) (hSB (Fin.last k)) hS_dec (hSA_dec (Fin.last k)) (hSB_dec (Fin.last k))
    let Q := AmalgProd ι₁ ιP; let in₁ := AmalgProd.inl ι₁ ιP; let in₂ := AmalgProd.inr ι₁ ιP
    let ιQ : G →* Q := in₁.comp ι₁
    let τ : Fin (k + 1) → Q := Fin.lastCases (in₂ τlast) (fun i ↦ in₁ (τ₁ i))
    let D₁ : Subgroup Q₁ := S.map ι₁ ⊔ Subgroup.closure (Set.range τ₁)
    let L_P : Subgroup P := S.map ιP ⊔ Subgroup.zpowers τlast
    obtain ⟨hinfQ, hDQ, hprodQ⟩ := hasDecidableMem_sup_amalgProd hWP₁ hWPP hι₁ hιP hι₁r hιPr
      (by rw [inf_comm]; exact hinf₁) (by rw [inf_comm]; exact hinfP) hD₁ hLP
      ((Group.hasDecidableMem_mul_subgroup_comm D₁ ι₁.range).mpr hprod₁)
      ((Group.hasDecidableMem_mul_subgroup_comm L_P ιP.range).mpr hprodP)
    have hDeq : D₁.map in₁ ⊔ L_P.map in₂ = S.map ιQ ⊔ Subgroup.closure (Set.range τ) := by
      have hrange : Set.range τ = {in₂ τlast} ∪ Set.range fun i : Fin k ↦ in₁ (τ₁ i) :=
        Set.ext fun x ↦ ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.lastCases (Or.inl (by simp [τ]))
            (fun i ↦ Or.inr ⟨i, by simp [τ]⟩) j,
          fun h ↦ h.elim (fun h ↦ ⟨Fin.last k, by simp [τ, Set.mem_singleton_iff.mp h]⟩)
            (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by simp [τ, hi]⟩)⟩
      rw [Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_map,
        show (S.map ιP).map in₂ = S.map ιQ by rw [Subgroup.map_map, ← AmalgProd.inl_comp ι₁ ιP],
        show (Subgroup.closure (Set.range τ₁)).map in₁ = Subgroup.closure
          (Set.range fun i : Fin k ↦ in₁ (τ₁ i)) by
          rw [MonoidHom.map_closure, ← Set.range_comp]; rfl,
        show (Subgroup.zpowers τlast).map in₂ = Subgroup.closure {in₂ τlast} by
          rw [Subgroup.zpowers_eq_closure, MonoidHom.map_closure, Set.image_singleton],
        hrange, Subgroup.closure_union]
      change (S.map ιQ ⊔ _) ⊔ (S.map ιQ ⊔ _) = _
      simp only [sup_assoc, sup_left_comm]
      rw [← sup_assoc (S.map ιQ), sup_idem, sup_comm (Subgroup.closure (Set.range _))]
    rw [hDeq] at hinfQ hDQ hprodQ
    refine ⟨Q, inferInstance, isFinitelyPresented_amalgProd ι₁ ιP, ιQ, τ,
      hasSolvableWordProblem_amalgProd hWP₁ hWPP hι₁ hιP hι₁r hιPr,
      (AmalgProd.inl_injective hι₁ hιP).comp hι₁,
      Fin.lastCases (motive := fun j ↦ ∀ g ∈ A j, τ j * ιQ g * (τ j)⁻¹ = ιQ (θ j g))
        (fun g hg ↦ by
          simpa [τ, ιQ, in₁, in₂, AmalgProd.inl_apply_eq_inr, map_mul, map_inv] using
            congrArg in₂ (hτPA g hg))
        (fun i g hg ↦ by simpa [τ, ιQ, map_mul, map_inv] using congrArg in₁ (hτ₁A i g hg)),
      Fin.lastCases (motive := fun j ↦ ∀ g ∈ B j, (τ j)⁻¹ * ιQ g * τ j = ιQ ((θ j).symm g))
        (fun g hg ↦ by
          simpa [τ, ιQ, in₁, in₂, AmalgProd.inl_apply_eq_inr, map_mul, map_inv] using
            congrArg in₂ (hτPB g hg))
        (fun i g hg ↦ by simpa [τ, ιQ, map_mul, map_inv] using congrArg in₁ (hτ₁B i g hg)),
      hinfQ, hDQ, hasDecidableMem_amalgProd_base_range hWP₁ hWPP hι₁ hιP hι₁r hιPr, hprodQ⟩

/-- **Strong Partial-Automorphism Closure Theorem**: if `G` is finitely presented with solvable
word problem, `S₀ ≤ G` is finitely generated, `A i, B i ≤ G` are strongly benign with
`(A i).map (θ i) = B i`, and `S := partialAutClosure S₀ A B θ` together with every `S * A i` and
`S * B i` has decidable membership in `G`, then `S` is strongly benign. -/
theorem isStronglyBenign_partialAutClosure {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (hWP : Group.HasSolvableWordProblem G) {S₀ : Subgroup G} [hS₀ : Group.FG S₀] {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G)
    (hA : ∀ i, IsStronglyBenign (A i)) (hB : ∀ i, IsStronglyBenign (B i))
    (hAB : ∀ i, (A i).map (θ i).toMonoidHom = B i)
    (hS_dec : Group.HasDecidableMem (partialAutClosure S₀ A B θ : Set G))
    (hSA_dec : ∀ i, Group.HasDecidableMem ((partialAutClosure S₀ A B θ : Set G) * (A i : Set G)))
    (hSB_dec : ∀ i, Group.HasDecidableMem ((partialAutClosure S₀ A B θ : Set G) * (B i : Set G))) :
    IsStronglyBenign (partialAutClosure S₀ A B θ) := by
  let S := partialAutClosure S₀ A B θ
  obtain ⟨Q, _, _, ιQ, τ, hWP_Q, hιQ, hτA, hτB, hinfQ, hDQ, hιQr, hprodQ⟩ :=
    exists_tower_strongPartialAut_ext hWP hS_dec A B θ hA hB hAB
      (fun i ↦ partialAutClosure_map_le i) (fun i ↦ partialAutClosure_map_inv_le i) hSA_dec hSB_dec
  let L : Subgroup Q := S₀.map ιQ ⊔ Subgroup.closure (Set.range τ)
  have hτL : ∀ i, τ i ∈ L := fun i ↦ Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)
  have hLD : L = S.map ιQ ⊔ Subgroup.closure (Set.range τ) := by
    refine le_antisymm (sup_le_sup_right (Subgroup.map_mono le_partialAutClosure) _)
      (sup_le ?_ le_sup_right)
    rw [Subgroup.map_le_iff_le_comap]
    refine partialAutClosure_le (by rw [← Subgroup.map_le_iff_le_comap]; exact le_sup_left)
      (fun i _ ⟨g, ⟨hgL, hgA⟩, hg⟩ ↦ hg ▸ by
        change ιQ (θ i g) ∈ L; rw [← hτA i g hgA]
        exact L.mul_mem (L.mul_mem (hτL i) hgL) (L.inv_mem (hτL i)))
      (fun i _ ⟨g, ⟨hgL, hgB⟩, hg⟩ ↦ hg ▸ by
        change ιQ ((θ i).symm g) ∈ L; rw [← hτB i g hgB]
        exact L.mul_mem (L.mul_mem (L.inv_mem (hτL i)) hgL) (hτL i))
  have hFG_L : Group.FG L := by
    obtain ⟨T₀, hT₀cl, hT₀fin⟩ := Group.fg_iff.mp hS₀
    let f₀ : S₀ →* L :=
      (ιQ.comp S₀.subtype).codRestrict L fun x ↦ Subgroup.mem_sup_left ⟨x.val, x.property, rfl⟩
    let gτ : Fin k → L := fun i ↦ ⟨τ i, hτL i⟩
    refine Group.fg_iff.mpr ⟨f₀ '' T₀ ∪ Set.range gτ, ?_,
      (hT₀fin.image f₀).union (Set.finite_range gτ)⟩
    have hLle : L ≤ (Subgroup.closure (f₀ '' T₀ ∪ Set.range gτ)).map L.subtype :=
      sup_le (fun _ ⟨s, hs, h⟩ ↦ h ▸ ⟨f₀ ⟨s, hs⟩, Subgroup.closure_mono Set.subset_union_left
          (by rw [← MonoidHom.map_closure, hT₀cl]; exact ⟨⟨s, hs⟩, trivial, rfl⟩), rfl⟩)
        (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
            exact ⟨gτ i, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩)
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := hLle x.property; exact (Subtype.ext hyx) ▸ hy
  rw [← hLD] at hinfQ hDQ hprodQ
  exact ⟨Q, inferInstance, inferInstance, ιQ, L, hWP_Q, hιQ, hFG_L, hinfQ, hDQ, hιQr, hprodQ⟩

end PartialAutClosure

end PaperLib.ClaphamEmbedding

end
