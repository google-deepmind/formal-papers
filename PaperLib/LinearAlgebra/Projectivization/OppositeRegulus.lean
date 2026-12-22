module

public import PaperLib.LinearAlgebra.Projectivization.Regulus

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Opposite Reguli, Regulus Switching, and Regular Spreads in $\mathrm{PG}(3, F)$

This module develops opposite reguli in $\mathrm{PG}(3, F)$ ($t = 2$, $\dim_F V = 4$), Bruck–Bose
regulus switching inside $1$-spreads, and regular $(t - 1)$-spreads:

1. **Opposite reguli (`Projectivization.oppositeRegulus`)**:
   - Definition of the opposite regulus `oppositeRegulus R` as the set of $2$-subspaces of `V`
     meeting every member of `R`, with `oppositeRegulus_def` and `@[simp, grind =]
     mem_oppositeRegulus_iff`.
   - Over a finite field `F`, `isRegulus_oppositeRegulus` (`oppositeRegulus R` is a regulus),
     involutivity `oppositeRegulus_oppositeRegulus`, and vector-union preservation
     `biUnion_oppositeRegulus_eq`.
   - Bruck–Bose regulus switching `isSpread_sdiff_union_oppositeRegulus` and pairwise disjointness
     of opposite reguli of distinct reguli inside a spread (`oppositeRegulus_disjoint_of_ne`).
2. **Regular spreads (`Projectivization.IsRegularSpread`)**:
   - Definition and `@[simp, grind =]` characterization `isRegularSpread_iff`, transport
     `IsRegularSpread.map`, and finite-field characterization
     `isRegularSpread_iff_forall_isRegulus`.
3. **Concrete witnesses**:
   - Positive regulus witnesses in `Fin 4 → ZMod 2` and `Fin 4 → ZMod 3`, a regular spread witness
     in `Fin 4 → ZMod 2`, and negative witnesses including a size-$4$ partial spread in
     `Fin 4 → ZMod 3` that is not a regulus.

## Main declarations

* `Projectivization.oppositeRegulus`, `Projectivization.oppositeRegulus_def`,
  `Projectivization.mem_oppositeRegulus_iff`, `Projectivization.isRegulus_oppositeRegulus`,
  `Projectivization.oppositeRegulus_oppositeRegulus`,
  `Projectivization.biUnion_oppositeRegulus_eq`,
  `Projectivization.isSpread_sdiff_union_oppositeRegulus`,
  `Projectivization.oppositeRegulus_disjoint_of_ne`.
* `Projectivization.IsRegularSpread`, `Projectivization.isRegularSpread_def`,
  `Projectivization.isRegularSpread_iff`, `Projectivization.IsRegularSpread.map`,
  `Projectivization.isRegularSpread_iff_forall_isRegulus`.
* `Projectivization.exists_isRegulus_fin_four_zmod_two`,
  `Projectivization.exists_isRegulus_fin_four_zmod_three`,
  `Projectivization.exists_isPartialSpread_ncard_four_not_isRegulus_zmod_three`,
  `Projectivization.exists_not_isRegulus_fin_four_zmod_two`,
  `Projectivization.exists_isRegularSpread_fin_four_zmod_two`.

## References

* Jeremy M. Dover, *Nests and nest accessories*, arXiv:2610.05514 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Projectivization

section OppositeRegulus

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma exists_mem_ne_zero_of_not_disjoint {A B : Submodule F V} (h : ¬ Disjoint A B) :
    ∃ v ∈ A ⊓ B, v ≠ 0 := by
  by_contra h0
  push Not at h0
  exact h (disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr h0))

/-- The *opposite regulus* `oppositeRegulus R` of a regulus `R` in $\mathrm{PG}(3, F)$: the set of
all $2$-subspaces `L` of `V` meeting every member of `R`. -/
def oppositeRegulus (R : Set (Submodule F V)) : Set (Submodule F V) :=
  {L : Submodule F V | Module.finrank F L = 2 ∧ ∀ U ∈ R, ¬ Disjoint L U}

/-- Definitional unfolding of `Projectivization.oppositeRegulus`. -/
theorem oppositeRegulus_def (R : Set (Submodule F V)) :
    oppositeRegulus R =
      {L : Submodule F V | Module.finrank F L = 2 ∧ ∀ U ∈ R, ¬ Disjoint L U} := rfl

/-- Membership characterization of `Projectivization.oppositeRegulus`. -/
@[simp, grind =] lemma mem_oppositeRegulus_iff (R : Set (Submodule F V)) (L : Submodule F V) :
    L ∈ oppositeRegulus R ↔ Module.finrank F L = 2 ∧ ∀ U ∈ R, ¬ Disjoint L U := Iff.rfl

private lemma fin2_basis_lin_indep {M : Type*} [AddCommGroup M] [Module F M]
    (b : Module.Basis (Fin 2) F M) {a c : F} (h : a • b 0 + c • b 1 = 0) : a = 0 ∧ c = 0 := by
  have h0 := congrArg (fun x ↦ b.repr x 0) h
  have h1 := congrArg (fun x ↦ b.repr x 1) h
  simp only [map_add, map_smul, map_zero, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, FunLike.coe_zero,
    Pi.zero_apply] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

private lemma mem_oppositeRegulus_regulusOfThree_iff [FiniteDimensional F V]
    {U₁ U₂ U₃ : Submodule F V}
    (hV : Module.finrank F V = 4) (h₁ : Module.finrank F U₁ = 2)
    (h₂ : Module.finrank F U₂ = 2) (h₃ : Module.finrank F U₃ = 2)
    (h₁₂ : Disjoint U₁ U₂) (h₁₃ : Disjoint U₁ U₃) (h₂₃ : Disjoint U₂ U₃) (L : Submodule F V) :
    L ∈ oppositeRegulus (regulusOfThree U₁ U₂ U₃) ↔
      ∃ u₁ : U₁, u₁ ≠ 0 ∧
        L = F ∙ (u₁ : V) ⊔ F ∙ (regulusTransferEquiv hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ u₁ : V) := by
  have hV' : Module.finrank F V = 2 * 2 := hV
  rw [mem_oppositeRegulus_iff]
  constructor
  · rintro ⟨hL, hmeet⟩
    exact exists_transversalLine_eq_of_meets_three hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hL
      (mem_regulusOfThree_self_left (sup_eq_top_of_disjoint_of_finrank_eq hV' h₂ h₃ h₂₃ ▸ le_top))
      (mem_regulusOfThree_self_mid U₁ U₂ U₃)
      (mem_regulusOfThree_self_right (sup_eq_top_of_disjoint_of_finrank_eq hV' h₁ h₂ h₁₂ ▸ le_top))
      (fun h ↦ by subst h; rw [disjoint_self] at h₁₂; rw [h₁₂, finrank_bot] at h₁; omega)
      (fun h ↦ by subst h; rw [disjoint_self] at h₁₃; rw [h₁₃, finrank_bot] at h₁; omega)
      (fun h ↦ by subst h; rw [disjoint_self] at h₂₃; rw [h₂₃, finrank_bot] at h₂; omega)
      (hmeet U₁ (mem_regulusOfThree_self_left
        (sup_eq_top_of_disjoint_of_finrank_eq hV' h₂ h₃ h₂₃ ▸ le_top)))
      (hmeet U₂ (mem_regulusOfThree_self_mid U₁ U₂ U₃))
      (hmeet U₃ (mem_regulusOfThree_self_right
        (sup_eq_top_of_disjoint_of_finrank_eq hV' h₁ h₂ h₁₂ ▸ le_top)))
  · rintro ⟨u₁, hu₁, rfl⟩
    exact ⟨finrank_span_regulusTransfer hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hu₁, fun W hW ↦
      not_disjoint_transversalLine_regulusOfThree hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hu₁ hW⟩

private lemma oppositeRegulus_regulusOfThree_eq [FiniteDimensional F V]
    {U₁ U₂ U₃ : Submodule F V}
    (hV : Module.finrank F V = 4) (h₁ : Module.finrank F U₁ = 2)
    (h₂ : Module.finrank F U₂ = 2) (h₃ : Module.finrank F U₃ = 2)
    (h₁₂ : Disjoint U₁ U₂) (h₁₃ : Disjoint U₁ U₃) (h₂₃ : Disjoint U₂ U₃) :
    ∃ L₁ L₂ L₃ : Submodule F V,
      Module.finrank F L₁ = 2 ∧ Module.finrank F L₂ = 2 ∧ Module.finrank F L₃ = 2 ∧
      Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧ Disjoint L₂ L₃ ∧
      oppositeRegulus (regulusOfThree U₁ U₂ U₃) = regulusOfThree L₁ L₂ L₃ := by
  have hV' : Module.finrank F V = 2 * 2 := hV
  let φ := regulusTransferEquiv hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let b : Module.Basis (Fin 2) F U₁ := Module.finBasisOfFinrankEq F U₁ h₁
  let e₀ : U₁ := b 0; let e₁ : U₁ := b 1
  let trans : U₁ → Submodule F V := fun u ↦ F ∙ (u : V) ⊔ F ∙ (φ u : V)
  have htrans_disj : ∀ {u v : U₁}, u ≠ 0 → v ∉ F ∙ u → Disjoint (trans u) (trans v) := by
    intro u v hu huv
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rw [Submodule.mem_sup] at hx1 hx2
    obtain ⟨_, hx₁, _, hy₁, hsum1⟩ := hx1
    obtain ⟨_, hx₂, _, hy₂, hsum2⟩ := hx2
    obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b₁, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    obtain ⟨b₂, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    obtain ⟨ha_rel, hφ_rel⟩ := eq_of_add_eq_of_disjoint h₁₂
      (u₁ := a₁ • u) (u₁' := a₂ • v) (u₂ := b₁ • φ u) (u₂' := b₂ • φ v)
      (by simpa only [SetLike.val_smul] using hsum1.trans hsum2.symm)
    have hb_rel : b₁ • u = b₂ • v := φ.injective (by simpa [map_smul] using hφ_rel)
    have hcoeff_zero : ∀ {c d : F}, c • u = d • v → c = 0 ∧ d = 0 := fun {c d} hcd ↦ by
      have hd : d = 0 := by
        by_contra hd0; apply huv; rw [Submodule.mem_span_singleton]
        refine ⟨d⁻¹ * c, ?_⟩
        simpa [smul_smul, inv_mul_cancel₀ hd0] using
          (congrArg (fun z : U₁ ↦ d⁻¹ • z) hcd.symm).symm
      rw [hd, zero_smul] at hcd
      exact ⟨(smul_eq_zero.mp hcd).resolve_right hu, hd⟩
    obtain ⟨ha₁, _⟩ := hcoeff_zero ha_rel; obtain ⟨hb₁, _⟩ := hcoeff_zero hb_rel
    rw [← hsum1, ha₁, hb₁, zero_smul, zero_smul, add_zero]
  have he_c0 : ∀ c : F, e₀ + c • e₁ ≠ 0 := fun c h ↦
    one_ne_zero (fin2_basis_lin_indep b (by simpa using h)).1
  have he₀ : e₀ ≠ 0 := b.ne_zero 0; have he₁ : e₁ ≠ 0 := b.ne_zero 1
  have he₁_notMem : e₁ ∉ F ∙ e₀ := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact one_ne_zero (neg_eq_zero.mp (fin2_basis_lin_indep b (a := c) (c := -1) (by
      change c • e₀ + (-1 : F) • e₁ = 0; rw [hc, neg_one_smul, add_neg_cancel])).2)
  have he₀₁_notMem0 : e₀ + e₁ ∉ F ∙ e₀ := fun hmem ↦
    he₁_notMem (by simpa using Submodule.sub_mem _ hmem (Submodule.subset_span rfl))
  have he₀₁_notMem1 : e₀ + e₁ ∉ F ∙ e₁ := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by
      simpa using Submodule.sub_mem _ hmem (Submodule.subset_span rfl) : e₀ ∈ F ∙ e₁)
    exact one_ne_zero (neg_eq_zero.mp (fin2_basis_lin_indep b (a := -1) (c := c) (by
      change (-1 : F) • e₀ + c • e₁ = 0; rw [hc, neg_one_smul, neg_add_cancel])).1)
  have hL₁_dim := finrank_span_regulusTransfer hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ he₀
  have hL₂_dim := finrank_span_regulusTransfer hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ he₁
  have hL₃_dim := finrank_span_regulusTransfer hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (by simpa using he_c0 1)
  have hL₁₂ : Disjoint (trans e₀) (trans e₁) := htrans_disj he₀ he₁_notMem
  have hL₁₃ : Disjoint (trans e₀) (trans (e₀ + e₁)) := htrans_disj he₀ he₀₁_notMem0
  have hL₂₃ : Disjoint (trans e₁) (trans (e₀ + e₁)) := htrans_disj he₁ he₀₁_notMem1
  have hmem_trans : ∀ c : F, regulusMember (trans e₀) (trans e₁) (trans (e₀ + e₁)) c =
      trans (e₀ + c • e₁) := fun c ↦ by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_regulusMember_iff]
        exact ⟨(e₀ : V), Submodule.mem_sup_left (Submodule.subset_span rfl),
          (e₁ : V), Submodule.mem_sup_left (Submodule.subset_span rfl), rfl,
          Submodule.mem_sup_left (Submodule.subset_span rfl)⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_regulusMember_iff]
        refine ⟨(φ e₀ : V), Submodule.mem_sup_right (Submodule.subset_span rfl),
          (φ e₁ : V), Submodule.mem_sup_right (Submodule.subset_span rfl),
          by simp [map_add, map_smul], ?_⟩
        have hφ_add : (φ e₀ : V) + (φ e₁ : V) = (φ (e₀ + e₁) : V) := by
          rw [← Submodule.coe_add, ← map_add]
        exact hφ_add ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
    · rw [finrank_span_regulusTransfer hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (he_c0 c),
        finrank_regulusMember hV' hL₁_dim hL₂_dim hL₃_dim hL₁₂ hL₁₃ hL₂₃ c]
  refine ⟨trans e₀, trans e₁, trans (e₀ + e₁), hL₁_dim, hL₂_dim, hL₃_dim, hL₁₂, hL₁₃, hL₂₃, ?_⟩
  ext L
  rw [mem_oppositeRegulus_regulusOfThree_iff hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃, mem_regulusOfThree_iff]
  constructor
  · rintro ⟨u, hu0, rfl⟩
    have hu_rep : u = b.repr u 0 • e₀ + b.repr u 1 • e₁ := by
      have hs := (b.sum_repr u).symm; rw [Fin.sum_univ_two] at hs; exact hs
    by_cases ha : b.repr u 0 = 0
    · have hb : b.repr u 1 ≠ 0 := fun hb0 ↦ hu0 (by rw [hu_rep, ha, hb0, zero_smul, zero_smul,
        add_zero])
      refine Or.inl ?_
      rw [hu_rep, ha, zero_smul, zero_add]
      change F ∙ ((b.repr u 1 • e₁ : U₁) : V) ⊔ F ∙ (φ (b.repr u 1 • e₁) : V) = trans e₁
      rw [SetLike.val_smul, map_smul, SetLike.val_smul,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hb),
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hb)]
    · let c := (b.repr u 0)⁻¹ * b.repr u 1
      have hu_fac : u = b.repr u 0 • (e₀ + c • e₁) := by
        dsimp only [c]; nth_rw 1 [hu_rep]; rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha]
      have hspan : F ∙ (u : V) ⊔ F ∙ (φ u : V) = trans (e₀ + c • e₁) := by
        rw [hu_fac, SetLike.val_smul, map_smul, SetLike.val_smul,
          Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ha),
          Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ha)]
      exact Or.inr ⟨c, by rw [hmem_trans, hspan]⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨e₁, he₁, rfl⟩
    · exact ⟨e₀ + c • e₁, he_c0 c, hmem_trans c⟩

private lemma biUnion_oppositeRegulus_regulusOfThree_eq [FiniteDimensional F V]
    {U₁ U₂ U₃ : Submodule F V}
    (hV : Module.finrank F V = 4) (h₁ : Module.finrank F U₁ = 2)
    (h₂ : Module.finrank F U₂ = 2) (h₃ : Module.finrank F U₃ = 2)
    (h₁₂ : Disjoint U₁ U₂) (h₁₃ : Disjoint U₁ U₃) (h₂₃ : Disjoint U₂ U₃) :
    (⋃ L ∈ oppositeRegulus (regulusOfThree U₁ U₂ U₃), (L : Set V)) =
      ⋃ U ∈ regulusOfThree U₁ U₂ U₃, (U : Set V) := by
  have hV' : Module.finrank F V = 2 * 2 := hV
  let φ := regulusTransferEquiv hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  ext v
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨L, hL, hvL⟩
    rw [mem_oppositeRegulus_regulusOfThree_iff hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃] at hL
    obtain ⟨u₁, _, rfl⟩ := hL
    rw [Submodule.mem_sup] at hvL
    obtain ⟨_, hx, _, hy, rfl⟩ := hvL
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    by_cases ha : a = 0
    · exact ⟨U₂, mem_regulusOfThree_self_mid U₁ U₂ U₃, by
        rw [ha, zero_smul, zero_add]; exact U₂.smul_mem b (φ u₁).property⟩
    · refine ⟨regulusMember U₁ U₂ U₃ (a⁻¹ * b), Set.mem_insert_of_mem _ ⟨a⁻¹ * b, rfl⟩, ?_⟩
      rw [regulusMember_eq_range hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (a⁻¹ * b), LinearMap.mem_range]
      exact ⟨a • u₁, by simp [regulusLinearMap_apply, map_smul, smul_smul,
        mul_inv_cancel_left₀ ha]⟩
  · rintro ⟨U, hU, hvU⟩
    by_cases hv0 : v = 0
    · subst hv0
      obtain ⟨u₁, hu₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show U₁ ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at h₁; omega)
      let u₁' : U₁ := ⟨u₁, hu₁.1⟩
      refine ⟨F ∙ (u₁' : V) ⊔ F ∙ (φ u₁' : V), ?_, Submodule.zero_mem _⟩
      rw [mem_oppositeRegulus_regulusOfThree_iff hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
      exact ⟨u₁', fun h ↦ hu₁.2 (congrArg Subtype.val h), rfl⟩
    · rcases (mem_regulusOfThree_iff U₁ U₂ U₃ U).mp hU with rfl | ⟨c, rfl⟩
      · obtain ⟨u₁, hu₁⟩ := φ.surjective ⟨v, hvU⟩
        have hu₁0 : u₁ ≠ 0 := fun h ↦ hv0 (by
          rw [h, map_zero] at hu₁; exact (congrArg Subtype.val hu₁).symm)
        refine ⟨F ∙ (u₁ : V) ⊔ F ∙ (φ u₁ : V), ?_, ?_⟩
        · rw [mem_oppositeRegulus_regulusOfThree_iff hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
          exact ⟨u₁, hu₁0, rfl⟩
        · rw [show v = (φ u₁ : V) from (congrArg Subtype.val hu₁).symm]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      · rw [regulusMember_eq_range hV' h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ c, LinearMap.mem_range] at hvU
        obtain ⟨u₁, hu₁⟩ := hvU
        have hu₁0 : u₁ ≠ 0 := fun h ↦ hv0 (by rw [h, map_zero] at hu₁; exact hu₁.symm)
        refine ⟨F ∙ (u₁ : V) ⊔ F ∙ (φ u₁ : V), ?_, ?_⟩
        · rw [mem_oppositeRegulus_regulusOfThree_iff hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
          exact ⟨u₁, hu₁0, rfl⟩
        · rw [← hu₁]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
            (Submodule.smul_mem _ c (Submodule.mem_sup_right (Submodule.subset_span rfl)))

/-- The opposite regulus `oppositeRegulus R` of a regulus in $\mathrm{PG}(3, F)$ is again a
regulus `IsRegulus 2 (oppositeRegulus R)`. -/
theorem isRegulus_oppositeRegulus [Finite F] [FiniteDimensional F V]
    {R : Set (Submodule F V)} (hR : IsRegulus 2 R) :
    IsRegulus 2 (oppositeRegulus R) := by
  obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ := exists_three_mem_of_isRegulus hR
  have hR_eq := eq_regulusOfThree_of_isRegulus hR hU₁ hU₂ hU₃ h12 h13 h23
  have hps := isPartialSpread_iff.mp hR.1
  obtain ⟨L₁, L₂, L₃, hL₁, hL₂, hL₃, hL₁₂, hL₁₃, hL₂₃, hopp⟩ :=
    oppositeRegulus_regulusOfThree_eq hR.2.2.1 (hps.1 U₁ hU₁) (hps.1 U₂ hU₂) (hps.1 U₃ hU₃)
      (hps.2 hU₁ hU₂ h12) (hps.2 hU₁ hU₃ h13) (hps.2 hU₂ hU₃ h23)
  rw [hR_eq, hopp]
  exact isRegulus_regulusOfThree le_rfl hR.2.2.1 hL₁ hL₂ hL₃ hL₁₂ hL₁₃ hL₂₃

/-- Taking the opposite regulus twice in $\mathrm{PG}(3, F)$ recovers `R`. -/
theorem oppositeRegulus_oppositeRegulus [Finite F] [FiniteDimensional F V]
    {R : Set (Submodule F V)} (hR : IsRegulus 2 R) :
    oppositeRegulus (oppositeRegulus R) = R := by
  have hOpp := isRegulus_oppositeRegulus hR
  have hOppOpp := isRegulus_oppositeRegulus hOpp
  have hsub : R ⊆ oppositeRegulus (oppositeRegulus R) := fun U hU ↦ by
    rw [mem_oppositeRegulus_iff]
    exact ⟨(isPartialSpread_iff.mp hR.1).1 U hU, fun L hL ↦
      by rw [disjoint_comm]; exact (mem_oppositeRegulus_iff R L).mp hL |>.2 U hU⟩
  have hfin : (oppositeRegulus (oppositeRegulus R)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hOppOpp.2.2.2.1]; omega)
  have hcard : (oppositeRegulus (oppositeRegulus R)).ncard ≤ R.ncard := by
    rw [hOppOpp.2.2.2.1, hR.2.2.2.1]
  exact (Set.eq_of_subset_of_ncard_le hsub hcard hfin).symm

/-- A regulus `R` and its opposite regulus `oppositeRegulus R` in $\mathrm{PG}(3, F)$ cover the
exact same set of vectors in `V`. -/
theorem biUnion_oppositeRegulus_eq [Finite F] [FiniteDimensional F V]
    {R : Set (Submodule F V)} (hR : IsRegulus 2 R) :
    (⋃ L ∈ oppositeRegulus R, (L : Set V)) = ⋃ U ∈ R, (U : Set V) := by
  obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ := exists_three_mem_of_isRegulus hR
  have hR_eq := eq_regulusOfThree_of_isRegulus hR hU₁ hU₂ hU₃ h12 h13 h23
  have hps := isPartialSpread_iff.mp hR.1
  rw [hR_eq]
  exact biUnion_oppositeRegulus_regulusOfThree_eq hR.2.2.1 (hps.1 U₁ hU₁) (hps.1 U₂ hU₂)
    (hps.1 U₃ hU₃) (hps.2 hU₁ hU₂ h12) (hps.2 hU₁ hU₃ h13) (hps.2 hU₂ hU₃ h23)

/-- **Regulus switching (Bruck–Bose)**: replacing a regulus `R ⊆ S` inside a $1$-spread `S` of
$\mathrm{PG}(3, F)$ by its opposite regulus `oppositeRegulus R` yields a new $1$-spread. -/
theorem isSpread_sdiff_union_oppositeRegulus [Finite F] [FiniteDimensional F V]
    {S R : Set (Submodule F V)} (hS : IsSpread 2 S) (hR : IsRegulus 2 R) (hRS : R ⊆ S) :
    IsSpread 2 ((S \ R) ∪ oppositeRegulus R) := by
  have hOpp := isRegulus_oppositeRegulus hR
  have hSps := isPartialSpread_iff.mp hS.1
  have hOppps := isPartialSpread_iff.mp hOpp.1
  have hUnion := biUnion_oppositeRegulus_eq hR
  rw [isSpread_iff, isPartialSpread_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro W (⟨hWS, _⟩ | hWOpp)
    · exact hSps.1 W hWS
    · exact hOppps.1 W hWOpp
  · rintro W₁ (⟨hW₁S, hW₁R⟩ | hW₁Opp) W₂ (⟨hW₂S, hW₂R⟩ | hW₂Opp) hne
    · exact hSps.2 hW₁S hW₂S hne
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      obtain ⟨U, hUR, hvU'⟩ := Set.mem_iUnion₂.mp (hUnion ▸ Set.mem_biUnion hW₂Opp hv₂)
      exact Submodule.disjoint_def.mp (hSps.2 hW₁S (hRS hUR) (fun h ↦ hW₁R (h ▸ hUR))) v hv₁ hvU'
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      obtain ⟨U, hUR, hvU'⟩ := Set.mem_iUnion₂.mp (hUnion ▸ Set.mem_biUnion hW₁Opp hv₁)
      exact Submodule.disjoint_def.mp (hSps.2 (hRS hUR) hW₂S (fun h ↦ hW₂R (h ▸ hUR))) v hvU' hv₂
    · exact hOppps.2 hW₁Opp hW₂Opp hne
  · intro v hv0
    obtain ⟨W, hWS, hvW⟩ := (isSpread_iff.mp hS).2 v hv0
    by_cases hWR : W ∈ R
    · obtain ⟨L, hLOpp, hvL⟩ := Set.mem_iUnion₂.mp (hUnion.symm ▸ Set.mem_biUnion hWR hvW)
      exact ⟨L, Or.inr hLOpp, hvL⟩
    · exact ⟨W, Or.inl ⟨hWS, hWR⟩, hvW⟩

/-- Opposite reguli of distinct reguli contained in a $1$-spread `S` of $\mathrm{PG}(3, F)$ are
disjoint. -/
theorem oppositeRegulus_disjoint_of_ne [Finite F] [FiniteDimensional F V]
    {S R₁ R₂ : Set (Submodule F V)} (hS : IsSpread 2 S)
    (hR₁ : IsRegulus 2 R₁) (hR₂ : IsRegulus 2 R₂)
    (hR₁S : R₁ ⊆ S) (hR₂S : R₂ ⊆ S) (hne : R₁ ≠ R₂) :
    Disjoint (oppositeRegulus R₁) (oppositeRegulus R₂) := by
  rw [Set.disjoint_left]
  intro L hL₁ hL₂
  have hUnion₂ := biUnion_oppositeRegulus_eq hR₂
  have hSps := isPartialSpread_iff.mp hS.1
  have hsub : R₁ ⊆ R₂ := fun U hU ↦ by
    obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_not_disjoint
      ((mem_oppositeRegulus_iff R₁ L).mp hL₁ |>.2 U hU)
    rcases Submodule.mem_inf.mp hv with ⟨hvL, hvU⟩
    obtain ⟨W, hWR₂, hvW⟩ := Set.mem_iUnion₂.mp (hUnion₂ ▸ Set.mem_biUnion hL₂ hvL)
    have hUW : U = W := by
      by_contra hneUW
      exact hv0 (Submodule.disjoint_def.mp (hSps.2 (hR₁S hU) (hR₂S hWR₂) hneUW) v hvU hvW)
    exact hUW ▸ hWR₂
  have hfin₂ : R₂.Finite := Set.finite_of_ncard_ne_zero (by rw [hR₂.2.2.2.1]; omega)
  have hcard : R₂.ncard ≤ R₁.ncard := by rw [hR₁.2.2.2.1, hR₂.2.2.2.1]
  exact hne (Set.eq_of_subset_of_ncard_le hsub hcard hfin₂)

end OppositeRegulus

section RegularSpread

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A *regular $(t - 1)$-spread* in a $2t$-dimensional space `V` (`2 ≤ t`) is a $(t - 1)$-spread
`S` containing `regulusOfThree U₁ U₂ U₃` for every three pairwise distinct members
`U₁, U₂, U₃ ∈ S`. -/
def IsRegularSpread (t : ℕ) (S : Set (Submodule F V)) : Prop :=
  IsSpread t S ∧ 2 ≤ t ∧ Module.finrank F V = 2 * t ∧
    ∀ ⦃U₁ U₂ U₃ : Submodule F V⦄, U₁ ∈ S → U₂ ∈ S → U₃ ∈ S →
      U₁ ≠ U₂ → U₁ ≠ U₃ → U₂ ≠ U₃ → regulusOfThree U₁ U₂ U₃ ⊆ S

/-- Definitional unfolding of `Projectivization.IsRegularSpread`. -/
theorem isRegularSpread_def {t : ℕ} {S : Set (Submodule F V)} :
    IsRegularSpread t S ↔
      IsSpread t S ∧ 2 ≤ t ∧ Module.finrank F V = 2 * t ∧
        ∀ ⦃U₁ U₂ U₃ : Submodule F V⦄, U₁ ∈ S → U₂ ∈ S → U₃ ∈ S →
          U₁ ≠ U₂ → U₁ ≠ U₃ → U₂ ≠ U₃ → regulusOfThree U₁ U₂ U₃ ⊆ S := Iff.rfl

/-- Unfolding characterization of `Projectivization.IsRegularSpread`. -/
@[simp, grind =] lemma isRegularSpread_iff {t : ℕ} {S : Set (Submodule F V)} :
    IsRegularSpread t S ↔
      IsSpread t S ∧ 2 ≤ t ∧ Module.finrank F V = 2 * t ∧
        ∀ ⦃U₁ U₂ U₃ : Submodule F V⦄, U₁ ∈ S → U₂ ∈ S → U₃ ∈ S →
          U₁ ≠ U₂ → U₁ ≠ U₃ → U₂ ≠ U₃ → regulusOfThree U₁ U₂ U₃ ⊆ S := Iff.rfl

/-- Transport of `IsRegularSpread` along a linear equivalence. -/
lemma IsRegularSpread.map {t : ℕ} {S : Set (Submodule F V)} (hS : IsRegularSpread t S)
    (e : V ≃ₗ[F] W) :
    IsRegularSpread t ((Submodule.map e.toLinearMap) '' S) := by
  rw [isRegularSpread_iff]
  refine ⟨hS.1.map e, hS.2.1, by rw [← e.finrank_eq, hS.2.2.1], ?_⟩
  rintro _ _ _ ⟨U₁, hU₁, rfl⟩ ⟨U₂, hU₂, rfl⟩ ⟨U₃, hU₃, rfl⟩ h12 h13 h23
  rw [← map_regulusOfThree e U₁ U₂ U₃]
  exact Set.image_mono (hS.2.2.2 hU₁ hU₂ hU₃
    (fun h ↦ h12 (congrArg (Submodule.map e.toLinearMap) h))
    (fun h ↦ h13 (congrArg (Submodule.map e.toLinearMap) h))
    (fun h ↦ h23 (congrArg (Submodule.map e.toLinearMap) h)))

/-- Over a finite field `F`, a $(t - 1)$-spread in a $2t$-dimensional space (`2 ≤ t`) is regular if
and only if every three distinct members of `S` lie in a regulus contained in `S`. -/
theorem isRegularSpread_iff_forall_isRegulus [Finite F] {t : ℕ} {S : Set (Submodule F V)} :
    IsRegularSpread t S ↔
      IsSpread t S ∧ 2 ≤ t ∧ Module.finrank F V = 2 * t ∧
        ∀ ⦃U₁ U₂ U₃ : Submodule F V⦄, U₁ ∈ S → U₂ ∈ S → U₃ ∈ S →
          U₁ ≠ U₂ → U₁ ≠ U₃ → U₂ ≠ U₃ →
          ∃ R : Set (Submodule F V), IsRegulus t R ∧ U₁ ∈ R ∧ U₂ ∈ R ∧ U₃ ∈ R ∧ R ⊆ S := by
  rw [isRegularSpread_iff]
  constructor
  · rintro ⟨hS, ht, hV, hreg⟩
    have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
    refine ⟨hS, ht, hV, fun U₁ U₂ U₃ hU₁ hU₂ hU₃ h12 h13 h23 ↦ ?_⟩
    have hps := isPartialSpread_iff.mp (isSpread_iff.mp hS).1
    refine ⟨regulusOfThree U₁ U₂ U₃,
      isRegulus_regulusOfThree ht hV (hps.1 U₁ hU₁) (hps.1 U₂ hU₂) (hps.1 U₃ hU₃)
        (hps.2 hU₁ hU₂ h12) (hps.2 hU₁ hU₃ h13) (hps.2 hU₂ hU₃ h23),
      mem_regulusOfThree_self_left (sup_eq_top_of_disjoint_of_finrank_eq hV (hps.1 U₂ hU₂)
        (hps.1 U₃ hU₃) (hps.2 hU₂ hU₃ h23) ▸ le_top),
      mem_regulusOfThree_self_mid U₁ U₂ U₃,
      mem_regulusOfThree_self_right (sup_eq_top_of_disjoint_of_finrank_eq hV (hps.1 U₁ hU₁)
        (hps.1 U₂ hU₂) (hps.2 hU₁ hU₂ h12) ▸ le_top),
      hreg hU₁ hU₂ hU₃ h12 h13 h23⟩
  · rintro ⟨hS, ht, hV, hreg⟩
    have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
    refine ⟨hS, ht, hV, fun U₁ U₂ U₃ hU₁ hU₂ hU₃ h12 h13 h23 ↦ ?_⟩
    obtain ⟨R, hR, hR₁, hR₂, hR₃, hRS⟩ := hreg hU₁ hU₂ hU₃ h12 h13 h23
    rwa [← eq_regulusOfThree_of_isRegulus hR hR₁ hR₂ hR₃ h12 h13 h23]

end RegularSpread

section ConcreteWitnesses

private def lin24 {F : Type*} [Field F] (a b c d : F) : (Fin 2 → F) →ₗ[F] (Fin 4 → F) where
  toFun x := ![x 0, x 1, a * x 0 + b * x 1, c * x 0 + d * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' k x := by ext i; fin_cases i <;> simp <;> ring

private def stdRightMap (F : Type*) [Field F] : (Fin 2 → F) →ₗ[F] (Fin 4 → F) where
  toFun x := ![0, 0, x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' k x := by ext i; fin_cases i <;> simp

private lemma lin24_inj {F : Type*} [Field F] (a b c d : F) :
    Function.Injective (lin24 a b c d) :=
  fun _ _ h ↦ by ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]

private lemma finrank_range_lin24 {F : Type*} [Field F] (a b c d : F) :
    Module.finrank F (LinearMap.range (lin24 a b c d)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (lin24_inj a b c d)]; simp

private lemma disjoint_range_lin24_right {F : Type*} [Field F] (a b c d : F) :
    Disjoint (LinearMap.range (lin24 a b c d)) (LinearMap.range (stdRightMap F)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx0 : x 0 = 0 := (congrFun hy 0).symm
  have hx1 : x 1 = 0 := (congrFun hy 1).symm
  ext i; fin_cases i <;> simp [lin24, hx0, hx1]

private lemma disjoint_range_lin24 {F : Type*} [Field F] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F}
    (hdet : (a₁ - a₂) * (d₁ - d₂) - (b₁ - b₂) * (c₁ - c₂) ≠ 0) :
    Disjoint (LinearMap.range (lin24 a₁ b₁ c₁ d₁)) (LinearMap.range (lin24 a₂ b₂ c₂ d₂)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h0 : y 0 = x 0 := congrFun hy 0
  have h1 : y 1 = x 1 := congrFun hy 1
  have h2 : (a₁ - a₂) * x 0 + (b₁ - b₂) * x 1 = 0 := by
    have he := (congrFun hy 2).symm
    change a₁ * x 0 + b₁ * x 1 = a₂ * y 0 + b₂ * y 1 at he
    rw [h0, h1] at he
    calc (a₁ - a₂) * x 0 + (b₁ - b₂) * x 1
        = (a₁ * x 0 + b₁ * x 1) - (a₂ * x 0 + b₂ * x 1) := by ring
      _ = 0 := sub_eq_zero.mpr he
  have h3 : (c₁ - c₂) * x 0 + (d₁ - d₂) * x 1 = 0 := by
    have he := (congrFun hy 3).symm
    change c₁ * x 0 + d₁ * x 1 = c₂ * y 0 + d₂ * y 1 at he
    rw [h0, h1] at he
    calc (c₁ - c₂) * x 0 + (d₁ - d₂) * x 1
        = (c₁ * x 0 + d₁ * x 1) - (c₂ * x 0 + d₂ * x 1) := by ring
      _ = 0 := sub_eq_zero.mpr he
  have hx0 : x 0 = 0 := by
    have hmul : ((a₁ - a₂) * (d₁ - d₂) - (b₁ - b₂) * (c₁ - c₂)) * x 0 =
        (d₁ - d₂) * ((a₁ - a₂) * x 0 + (b₁ - b₂) * x 1) -
          (b₁ - b₂) * ((c₁ - c₂) * x 0 + (d₁ - d₂) * x 1) := by ring
    rw [h2, h3, mul_zero, mul_zero, sub_self, mul_eq_zero] at hmul
    exact hmul.resolve_left hdet
  have hx1 : x 1 = 0 := by
    have hmul : ((a₁ - a₂) * (d₁ - d₂) - (b₁ - b₂) * (c₁ - c₂)) * x 1 =
        (a₁ - a₂) * ((c₁ - c₂) * x 0 + (d₁ - d₂) * x 1) -
          (c₁ - c₂) * ((a₁ - a₂) * x 0 + (b₁ - b₂) * x 1) := by ring
    rw [h2, h3, mul_zero, mul_zero, sub_self, mul_eq_zero] at hmul
    exact hmul.resolve_left hdet
  have hx : x = 0 := by ext i; fin_cases i <;> [exact hx0; exact hx1]
  simp [hx]

private lemma isRegulus_std_fin_four (F : Type*) [Field F] [Finite F] :
    IsRegulus 2 (regulusOfThree (LinearMap.range (lin24 (0 : F) 0 0 0))
      (LinearMap.range (stdRightMap F)) (LinearMap.range (lin24 (1 : F) 0 0 1))) :=
  isRegulus_regulusOfThree le_rfl (by simp)
    (finrank_range_lin24 0 0 0 0)
    (by rw [LinearMap.finrank_range_of_inj (fun _ _ h ↦ by
      ext i; fin_cases i <;> [exact congrFun h 2; exact congrFun h 3])]; simp)
    (finrank_range_lin24 1 0 0 1)
    (disjoint_range_lin24_right 0 0 0 0)
    (disjoint_range_lin24 (by norm_num))
    (disjoint_range_lin24_right 1 0 0 1).symm

/-- Positive witness: `Fin 4 → ZMod 2` admits a regulus of `2`-subspaces of size `3`. -/
theorem exists_isRegulus_fin_four_zmod_two :
    ∃ R : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)), IsRegulus 2 R ∧ R.ncard = 3 :=
  let hR := isRegulus_std_fin_four (ZMod 2)
  ⟨_, hR, by rw [hR.2.2.2.1, Nat.card_zmod]⟩

/-- Positive witness: `Fin 4 → ZMod 3` admits a regulus of `2`-subspaces of size `4`. -/
theorem exists_isRegulus_fin_four_zmod_three :
    ∃ R : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3)), IsRegulus 2 R ∧ R.ncard = 4 :=
  let hR := isRegulus_std_fin_four (ZMod 3)
  ⟨_, hR, by rw [hR.2.2.2.1, Nat.card_zmod]⟩

/-- Negative witness: `Fin 4 → ZMod 3` admits a partial `1`-spread of size `4` (matching the
regulus size `Nat.card (ZMod 3) + 1 = 4`) that is not a regulus. -/
theorem exists_isPartialSpread_ncard_four_not_isRegulus_zmod_three :
    ∃ R : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3)),
      IsPartialSpread 2 R ∧ R.ncard = 4 ∧ ¬ IsRegulus 2 R := by
  let U₁ := LinearMap.range (lin24 (0 : ZMod 3) 0 0 0)
  let U₂ := LinearMap.range (stdRightMap (ZMod 3))
  let U₃ := LinearMap.range (lin24 (1 : ZMod 3) 0 0 1)
  let U₄ := LinearMap.range (lin24 (2 : ZMod 3) 1 0 2)
  have h₁ := finrank_range_lin24 (0 : ZMod 3) 0 0 0
  have h₂ : Module.finrank (ZMod 3) U₂ = 2 := by
    rw [LinearMap.finrank_range_of_inj (fun _ _ h ↦ by
      ext i; fin_cases i <;> [exact congrFun h 2; exact congrFun h 3])]; simp
  have h₃ := finrank_range_lin24 (1 : ZMod 3) 0 0 1
  have h₄ := finrank_range_lin24 (2 : ZMod 3) 1 0 2
  have h₁₂ := disjoint_range_lin24_right (0 : ZMod 3) 0 0 0
  have h₁₃ := disjoint_range_lin24 (F := ZMod 3) (a₁ := 0) (b₁ := 0) (c₁ := 0) (d₁ := 0)
    (a₂ := 1) (b₂ := 0) (c₂ := 0) (d₂ := 1) (by decide)
  have h₁₄ := disjoint_range_lin24 (F := ZMod 3) (a₁ := 0) (b₁ := 0) (c₁ := 0) (d₁ := 0)
    (a₂ := 2) (b₂ := 1) (c₂ := 0) (d₂ := 2) (by decide)
  have h₂₃ := (disjoint_range_lin24_right (1 : ZMod 3) 0 0 1).symm
  have h₂₄ := (disjoint_range_lin24_right (2 : ZMod 3) 1 0 2).symm
  have h₃₄ := disjoint_range_lin24 (F := ZMod 3) (a₁ := 1) (b₁ := 0) (c₁ := 0) (d₁ := 1)
    (a₂ := 2) (b₂ := 1) (c₂ := 0) (d₂ := 2) (by decide)
  have ne_of_disj : ∀ {A B : Submodule (ZMod 3) (Fin 4 → ZMod 3)},
      Module.finrank (ZMod 3) A = 2 → Disjoint A B → A ≠ B := fun hA hAB heq ↦ by
    rw [← heq, disjoint_self] at hAB
    rw [hAB, finrank_bot] at hA
    omega
  have hne₁₂ : U₁ ≠ U₂ := ne_of_disj h₁ h₁₂
  have hne₁₃ : U₁ ≠ U₃ := ne_of_disj h₁ h₁₃
  have hne₁₄ : U₁ ≠ U₄ := ne_of_disj h₁ h₁₄
  have hne₂₃ : U₂ ≠ U₃ := ne_of_disj h₂ h₂₃
  have hne₂₄ : U₂ ≠ U₄ := ne_of_disj h₂ h₂₄
  have hne₃₄ : U₃ ≠ U₄ := ne_of_disj h₃ h₃₄
  refine ⟨{U₁, U₂, U₃, U₄}, ?_, ?_, ?_⟩
  · rw [isPartialSpread_iff]
    refine ⟨fun W hW ↦ by rcases hW with rfl | rfl | rfl | rfl <;> assumption, ?_⟩
    rintro A (rfl | rfl | rfl | rfl) B (rfl | rfl | rfl | rfl) hne <;>
      first | exact (hne rfl).elim | exact h₁₂ | exact h₁₂.symm | exact h₁₃ | exact h₁₃.symm |
        exact h₁₄ | exact h₁₄.symm | exact h₂₃ | exact h₂₃.symm | exact h₂₄ | exact h₂₄.symm |
        exact h₃₄ | exact h₃₄.symm
  · have hn1 : U₁ ∉ ({U₂, U₃, U₄} : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne₁₂, hne₁₃, hne₁₄⟩
    have hn2 : U₂ ∉ ({U₃, U₄} : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne₂₃, hne₂₄⟩
    have hn3 : U₃ ∉ ({U₄} : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))) := by
      simp only [Set.mem_singleton_iff, hne₃₄, not_false_eq_true]
    rw [Set.ncard_insert_of_notMem hn1 (Set.toFinite _),
      Set.ncard_insert_of_notMem hn2 (Set.toFinite _),
      Set.ncard_insert_of_notMem hn3 (Set.toFinite _), Set.ncard_singleton]
  · intro hreg
    have heq := eq_regulusOfThree_of_isRegulus hreg (Set.mem_insert U₁ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert U₂ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert U₃ _)))
      hne₁₂ hne₁₃ hne₂₃
    have hU₄_mem : U₄ ∈ regulusOfThree U₁ U₂ U₃ :=
      heq ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rcases (mem_regulusOfThree_iff U₁ U₂ U₃ U₄).mp hU₄_mem with h | ⟨c, hc⟩
    · exact hne₂₄ h.symm
    · have hv : lin24 (2 : ZMod 3) 1 0 2 ![0, 1] ∈ regulusMember U₁ U₂ U₃ c :=
        hc ▸ LinearMap.mem_range_self _ _
      rw [mem_regulusMember_iff] at hv
      obtain ⟨_, ⟨x₁, hx₁⟩, _, ⟨x₂, hx₂⟩, hv_eq, ⟨y, hy⟩⟩ := hv
      rw [← hx₁, ← hx₂] at hv_eq hy
      have h0 : x₁ 0 = 0 := by simpa [lin24, stdRightMap] using (congrFun hv_eq 0).symm
      have h2 : c * x₂ 0 = 1 := by simpa [lin24, stdRightMap] using (congrFun hv_eq 2).symm
      have hy0 : y 0 = x₁ 0 := by simpa [lin24, stdRightMap] using congrFun hy 0
      have hy2 : y 0 = x₂ 0 := by simpa [lin24, stdRightMap] using congrFun hy 2
      rw [hy2.symm.trans (hy0.trans h0), mul_zero] at h2
      exact zero_ne_one h2

/-- Negative witness: two non-disjoint `2`-subspaces and a third `2`-subspace in `Fin 4 → ZMod 2`
fail `IsRegulus 2`. -/
theorem exists_not_isRegulus_fin_four_zmod_two :
    ∃ R : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)), R.ncard = 3 ∧ ¬ IsRegulus 2 R := by
  let U₁ := LinearMap.range (lin24 (0 : ZMod 2) 0 0 0)
  let U₂ := LinearMap.range (stdRightMap (ZMod 2))
  let U₃ := Submodule.span (ZMod 2) ({![1, 0, 0, 0], ![0, 0, 1, 0]} : Set (Fin 4 → ZMod 2))
  have hnot13 : U₁ ≠ U₃ := fun h ↦ by
    have hv : (![0, 0, 1, 0] : Fin 4 → ZMod 2) ∈ U₃ :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [← h] at hv; obtain ⟨x, hx⟩ := hv
    have hx2 := congrFun hx 2
    simp [lin24] at hx2
  have hnot23 : U₂ ≠ U₃ := fun h ↦ by
    have hv : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ U₃ := Submodule.subset_span (Set.mem_insert _ _)
    rw [← h] at hv; obtain ⟨x, hx⟩ := hv
    have hx0 := congrFun hx 0
    simp [stdRightMap] at hx0
  have hnot12 : U₁ ≠ U₂ := fun h ↦ by
    have hv : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ U₁ :=
      ⟨![1, 0], by ext i; fin_cases i <;> simp [lin24]⟩
    rw [h] at hv; obtain ⟨x, hx⟩ := hv
    have hx0 := congrFun hx 0
    simp [stdRightMap] at hx0
  refine ⟨{U₁, U₂, U₃}, ?_, ?_⟩
  · have hn1 : U₁ ∉ ({U₂, U₃} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) := by
      simp [hnot12, hnot13]
    have hn2 : U₂ ∉ ({U₃} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) := by simp [hnot23]
    rw [Set.ncard_insert_of_notMem hn1 (Set.toFinite _),
      Set.ncard_insert_of_notMem hn2 (Set.toFinite _), Set.ncard_singleton]
  · intro hreg
    have hdisj := (isPartialSpread_iff.mp hreg.1).2 (Set.mem_insert U₁ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) hnot13
    have hv1 : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ U₁ :=
      ⟨![1, 0], by ext i; fin_cases i <;> simp [lin24]⟩
    have hv3 : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ U₃ := Submodule.subset_span (Set.mem_insert _ _)
    exact one_ne_zero (congrFun (Submodule.disjoint_def.mp hdisj _ hv1 hv3) 0)

/-- Positive witness: `Fin 4 → ZMod 2` admits a regular `1`-spread. -/
theorem exists_isRegularSpread_fin_four_zmod_two :
    ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)), IsRegularSpread 2 S := by
  have hV : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 2 * 2 := by simp
  obtain ⟨S, hS⟩ := exists_isSpread_of_dvd (F := ZMod 2) (V := Fin 4 → ZMod 2)
    (t := 2) (by decide) (by rw [hV]; exact dvd_mul_right 2 2)
  refine ⟨S, ?_⟩
  rw [isRegularSpread_iff]
  refine ⟨hS, le_rfl, hV, fun U₁ U₂ U₃ hU₁ hU₂ hU₃ h12 h13 h23 W hW ↦ ?_⟩
  have hps := isPartialSpread_iff.mp (isSpread_iff.mp hS).1
  rcases (mem_regulusOfThree_iff U₁ U₂ U₃ W).mp hW with rfl | ⟨c, rfl⟩
  · exact hU₂
  · have hc : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with rfl | rfl
    · exact (regulusMember_zero (sup_eq_top_of_disjoint_of_finrank_eq hV (hps.1 U₂ hU₂)
        (hps.1 U₃ hU₃) (hps.2 hU₂ hU₃ h23) ▸ le_top)).symm ▸ hU₁
    · exact (regulusMember_one (sup_eq_top_of_disjoint_of_finrank_eq hV (hps.1 U₁ hU₁)
        (hps.1 U₂ hU₂) (hps.2 hU₁ hU₂ h12) ▸ le_top)).symm ▸ hU₃

end ConcreteWitnesses

end Projectivization
