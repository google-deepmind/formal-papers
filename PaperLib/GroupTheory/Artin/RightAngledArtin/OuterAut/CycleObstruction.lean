module

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph

import PaperLib.GroupTheory.Artin.RightAngledArtin.AbelianBlock

/-!
# Cycle Obstruction for Pure Symmetric Outer Automorphism Groups

This module establishes the necessity direction of Day--Wade's characterization of when the pure
symmetric outer automorphism group `PSO(A(Γ))` of a right-angled Artin group is itself isomorphic
to a right-angled Artin group `A(Λ)` over a finite simple graph `Λ`: every support graph
`supportGraph Γ v` must be acyclic.

## Main results

- `PaperLib.RightAngledArtinGroup.isAcyclic_supportGraph_of_raag_equiv`: necessity of
  acyclic support graphs when `PSO(A(Γ)) ≃* A(Λ)` for a finite simple graph `Λ`.

## References

- M. B. Day and R. D. Wade, *Subspace arrangements, BNS invariants, and pure symmetric outer
  automorphisms of right-angled Artin groups*, Groups Geom. Dyn. **12** (2018), no. 1, 173--206.
-/

public section

noncomputable section

namespace PaperLib.RightAngledArtinGroup

open _root_.SimpleGraph hiding support
open _root_.SimpleGraph.RightAngledArtinGroup

section RetractionHelpers

variable {V : Type*}

private lemma commute_of_conj_eq {G : Type*} [Group G] {a b x : G}
    (h : a * x * a⁻¹ = b * x * b⁻¹) : Commute (b⁻¹ * a) x := by
  rw [Commute, SemiconjBy]
  calc b⁻¹ * a * x
      = b⁻¹ * (a * x * a⁻¹) * a := by simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = b⁻¹ * (b * x * b⁻¹) * a := by rw [h]
    _ = x * (b⁻¹ * a) := by simp only [mul_assoc, inv_mul_cancel_left]

private lemma toFinsuppInt_eq_zero_of_notMem_support {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} {v : V} (hv : v ∉ support g) :
    (Γ.toFinsuppInt g).toAdd v = 0 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  have hne : ∀ s ∈ W, s.1 ≠ v := fun s hs heq ↦
    hv ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr ⟨s, hs, heq⟩)
  clear hW hv
  induction W with
  | nil => simp
  | cons s W ih =>
    have hs : s.1 ≠ v := hne s List.mem_cons_self
    rw [evalSyllableWord_cons, map_mul, map_zpow, toAdd_mul, toAdd_zpow,
      SimpleGraph.toFinsuppInt_raagGen, toAdd_ofAdd, add_apply, smul_apply,
      Finsupp.single_eq_of_ne hs.symm, smul_zero, zero_add]
    exact ih fun t ht ↦ hne t (List.mem_cons_of_mem s ht)

private lemma toFinsuppInt_retractHom_apply {Γ : SimpleGraph V} (U : Set V)
    (g : Γ.RightAngledArtinGroup) (u : U) :
    ((Γ.induce U).toFinsuppInt (retractHom Γ U g)).toAdd u = (Γ.toFinsuppInt g).toAdd u.val := by
  let φ₁ : Γ.RightAngledArtinGroup →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (((Γ.induce U).toFinsuppInt (retractHom Γ U x)).toAdd u)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  let φ₂ : Γ.RightAngledArtinGroup →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Γ.toFinsuppInt x).toAdd u.val)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  have hφ : φ₁ = φ₂ := Γ.raag_hom_ext fun w ↦ by
    classical
    apply Multiplicative.toAdd.injective
    change (((Γ.induce U).toFinsuppInt (retractHom Γ U (Γ.raagGen w))).toAdd u) =
      (Γ.toFinsuppInt (Γ.raagGen w)).toAdd u.val
    by_cases hw : w ∈ U
    · rw [retractHom_raagGen_of_mem Γ U hw, SimpleGraph.toFinsuppInt_raagGen,
        SimpleGraph.toFinsuppInt_raagGen, toAdd_ofAdd, toAdd_ofAdd,
        Finsupp.single_apply, Finsupp.single_apply]
      simp [Subtype.ext_iff]
    · rw [retractHom_raagGen_of_notMem Γ U hw, SimpleGraph.toFinsuppInt_raagGen]
      simp [show w ≠ u.val from fun h ↦ hw (h ▸ u.property)]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hφ g)

private lemma toFinsuppInt_pureSymmetricAut {Γ : SimpleGraph V}
    {ψ : MulAut Γ.RightAngledArtinGroup} (hψ : ψ ∈ pureSymmetricAutSubgroup Γ)
    (g : Γ.RightAngledArtinGroup) :
    Γ.toFinsuppInt (ψ g) = Γ.toFinsuppInt g := by
  have h : Γ.toFinsuppInt.comp ψ.toMonoidHom = Γ.toFinsuppInt := Γ.raag_hom_ext fun w ↦ by
    obtain ⟨c, hc⟩ := hψ w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hc, map_mul, map_inv,
      mul_inv_cancel_comm]
  exact DFunLike.congr_fun h g

private lemma retractHom_eq_one_of_support_disjoint {Γ : SimpleGraph V} {U : Set V}
    {g : Γ.RightAngledArtinGroup} (hdisj : ∀ u ∈ support g, u ∉ U) :
    retractHom Γ U g = 1 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  have hnot : ∀ s ∈ W, s.1 ∉ U := fun s hs ↦
    hdisj s.1 ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr ⟨s, hs, rfl⟩)
  clear hW hdisj
  induction W with
  | nil => simp
  | cons s W ih =>
    simp only [evalSyllableWord_cons, map_mul, map_zpow,
      retractHom_raagGen_of_notMem Γ U (hnot s List.mem_cons_self), one_zpow, one_mul]
    exact ih fun t ht ↦ hnot t (List.mem_cons_of_mem s ht)

private lemma eq_raagGen_zpow_of_support_subset_singleton {Γ : SimpleGraph V} {v : V}
    {g : Γ.RightAngledArtinGroup} (hsub : (support g : Set V) ⊆ {v}) :
    ∃ m : ℤ, g = Γ.raagGen v ^ m := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  rcases W with _ | ⟨s, _ | ⟨t, W''⟩⟩
  · exact ⟨0, by simp⟩
  · have hsv : s.1 = v := Set.mem_singleton_iff.mp <| hsub <|
      (mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr ⟨s, List.mem_cons_self, rfl⟩
    exact ⟨s.2.val, by simp [hsv]⟩
  · exfalso
    have hsv : s.1 = v := Set.mem_singleton_iff.mp <| hsub <|
      (mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr ⟨s, List.mem_cons_self, rfl⟩
    have htv : t.1 = v := Set.mem_singleton_iff.mp <| hsub <|
      (mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr
        ⟨t, List.mem_cons_of_mem s List.mem_cons_self, rfl⟩
    obtain ⟨k, hk0, hk1, _⟩ := (isReducedSyllableWord_iff.mp hW)
      ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr (by decide)) (by simp [hsv, htv])
    change 0 < k.val at hk0; change k.val < 1 at hk1; omega

private lemma toFinsuppInt_injective_of_eq_top {Γ : SimpleGraph V} (hΓ : Γ = ⊤) :
    Function.Injective Γ.toFinsuppInt := by
  subst hΓ
  have hEq : (⊤ : SimpleGraph V).toFinsuppInt =
      SimpleGraph.completeRightAngledArtinEquiv.toMonoidHom :=
    (⊤ : SimpleGraph V).raag_hom_ext fun v ↦ by
      simp [SimpleGraph.toFinsuppInt_raagGen, SimpleGraph.completeRightAngledArtinEquiv_raagGen]
  rw [hEq]; exact SimpleGraph.completeRightAngledArtinEquiv.injective

end RetractionHelpers

section ConjExpFunctional

variable {V : Type*}

private def conjExp (Γ : SimpleGraph V) (v : V) (ψ : pureSymmetricAutSubgroup Γ) (u : V) : ℤ :=
  (Γ.toFinsuppInt (Classical.choose (ψ.property u))).toAdd v

private lemma conjExp_eq_of_conj {Γ : SimpleGraph V} {v u : V} (hu : u ∉ closedStar Γ v)
    {ψ : pureSymmetricAutSubgroup Γ} {g : Γ.RightAngledArtinGroup}
    (hg : ψ.val (Γ.raagGen u) = g * Γ.raagGen u * g⁻¹) :
    conjExp Γ v ψ u = (Γ.toFinsuppInt g).toAdd v := by
  set g₀ := Classical.choose (ψ.property u)
  have hcomm := commute_of_conj_eq ((Classical.choose_spec (ψ.property u)).symm.trans hg)
  have hv_not : v ∉ support (g⁻¹ * g₀) := fun hv ↦ by
    rcases Set.mem_insert_iff.mp (commute_raagGen_right_iff.mp hcomm hv) with rfl | huv
    · exact hu (self_mem_closedStar Γ v)
    · exact hu (mem_closedStar_iff.mpr (Or.inr huv.symm))
  have hzero := toFinsuppInt_eq_zero_of_notMem_support hv_not
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, add_apply, neg_apply] at hzero
  change (Γ.toFinsuppInt g₀).toAdd v = (Γ.toFinsuppInt g).toAdd v
  omega

private lemma conjExp_one {Γ : SimpleGraph V} {v u : V} (hu : u ∉ closedStar Γ v) :
    conjExp Γ v 1 u = 0 := by
  rw [conjExp_eq_of_conj hu (g := 1) (by simp)]; simp

private lemma conjExp_mul {Γ : SimpleGraph V} {v u : V} (hu : u ∉ closedStar Γ v)
    (ψ₁ ψ₂ : pureSymmetricAutSubgroup Γ) :
    conjExp Γ v (ψ₁ * ψ₂) u = conjExp Γ v ψ₁ u + conjExp Γ v ψ₂ u := by
  obtain ⟨g₁, hg₁⟩ := ψ₁.property u
  obtain ⟨g₂, hg₂⟩ := ψ₂.property u
  have h12 : (ψ₁ * ψ₂).val (Γ.raagGen u) = (ψ₁.val g₂ * g₁) * Γ.raagGen u * (ψ₁.val g₂ * g₁)⁻¹ := by
    change ψ₁.val (ψ₂.val (Γ.raagGen u)) = _
    rw [hg₂, map_mul, map_mul, map_inv, hg₁]; simp only [mul_inv_rev, mul_assoc]
  rw [conjExp_eq_of_conj hu h12, conjExp_eq_of_conj hu hg₁, conjExp_eq_of_conj hu hg₂,
    map_mul, toAdd_mul, add_apply, toFinsuppInt_pureSymmetricAut ψ₁.property g₂]
  omega

private lemma conjExp_conj_mul {Γ : SimpleGraph V} {v u : V} (hu : u ∉ closedStar Γ v)
    (y : Γ.RightAngledArtinGroup) (ψ : pureSymmetricAutSubgroup Γ) :
    conjExp Γ v (⟨MulAut.conj y, innerAut_le_pureSymmetricAutSubgroup Γ ⟨y, rfl⟩⟩ * ψ) u =
      (Γ.toFinsuppInt y).toAdd v + conjExp Γ v ψ u := by
  rw [conjExp_mul hu, conjExp_eq_of_conj hu (g := y) rfl]

private lemma conjExp_eq_of_adj {Γ : SimpleGraph V} {v u₁ u₂ : V}
    (hu₁ : u₁ ∉ closedStar Γ v) (hu₂ : u₂ ∉ closedStar Γ v) (hadj : Γ.Adj u₁ u₂)
    (ψ : pureSymmetricAutSubgroup Γ) :
    conjExp Γ v ψ u₁ = conjExp Γ v ψ u₂ := by
  obtain ⟨g₁, hg₁⟩ := ψ.property u₁
  obtain ⟨g₂, hg₂⟩ := ψ.property u₂
  let U : Set V := {v, u₁, u₂}
  let Δ := Γ.induce U
  let v' : U := ⟨v, by simp [U]⟩
  let u₁' : U := ⟨u₁, by simp [U]⟩
  let u₂' : U := ⟨u₂, by simp [U]⟩
  let ρ := retractHom Γ U
  let x : Δ.RightAngledArtinGroup := ρ (g₂⁻¹ * g₁)
  have hcomm12 : Commute (g₁ * Γ.raagGen u₁ * g₁⁻¹) (g₂ * Γ.raagGen u₂ * g₂⁻¹) := by
    rw [← hg₁, ← hg₂]; exact (Γ.commute_raagGen_of_adj hadj).map ψ.val.toMonoidHom
  have hcomm_conj : Commute ((g₂⁻¹ * g₁) * Γ.raagGen u₁ * (g₂⁻¹ * g₁)⁻¹) (Γ.raagGen u₂) := by
    simpa [mul_assoc, mul_inv_rev] using hcomm12.conj g₂⁻¹
  have hcomm_Δ : Commute (x * Δ.raagGen u₁' * x⁻¹) (Δ.raagGen u₂') := by
    have h := hcomm_conj.map ρ
    rw [map_mul, map_mul, map_inv, retractHom_raagGen_of_mem Γ U (by simp [U] : u₁ ∈ U),
      retractHom_raagGen_of_mem Γ U (by simp [U] : u₂ ∈ U)] at h
    exact h
  let K : Set U := {u₁', u₂'}
  have hsubK : (support (x * Δ.raagGen u₁' * x⁻¹) : Set U) ⊆ K := fun ⟨w, hw⟩ ha ↦ by
    have ha' := commute_raagGen_right_iff.mp hcomm_Δ ha
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwv | rfl | rfl
    · exfalso
      rcases Set.mem_insert_iff.mp ha' with h | h
      · have hvu₂ : u₂ = v := (congrArg Subtype.val h).symm.trans hwv
        exact hu₂ (hvu₂ ▸ self_mem_closedStar Γ v)
      · exact hu₂ (mem_closedStar_iff.mpr (Or.inr (hwv ▸ h.symm)))
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨y, hy⟩ := mem_parabolicSubgroup_def.mp
    (mem_parabolicSubgroup_iff_support_subset.mpr hsubK)
  have hK_top : Δ.induce K = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim
  let u₁'' : K := ⟨u₁', Or.inl rfl⟩
  have hy_eq : y = (Δ.induce K).raagGen u₁'' := by
    apply toFinsuppInt_injective_of_eq_top hK_top
    apply Multiplicative.toAdd.injective; ext a
    rw [← retractHom_induceHom_apply Δ K y, toFinsuppInt_retractHom_apply, hy]
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, SimpleGraph.toFinsuppInt_raagGen,
      toAdd_ofAdd, add_neg_cancel_comm]
    by_cases h : u₁'' = a
    · subst h; simp [u₁'']
    · simp [h, show u₁' ≠ a.val from fun heq ↦ h (Subtype.ext heq)]
  have hfix : x * Δ.raagGen u₁' * x⁻¹ = Δ.raagGen u₁' := by rw [← hy, hy_eq, induceHom_raagGen]
  have hcomm_x : Commute x (Δ.raagGen u₁') := by
    rw [Commute, SemiconjBy]
    calc x * Δ.raagGen u₁' = (x * Δ.raagGen u₁' * x⁻¹) * x := by simp [mul_assoc]
      _ = Δ.raagGen u₁' * x := by rw [hfix]
  have hv'_not : v' ∉ support x := fun hv' ↦ by
    rcases Set.mem_insert_iff.mp (commute_raagGen_right_iff.mp hcomm_x hv') with h | h
    · have hvu₁ : u₁ = v := (congrArg Subtype.val h).symm
      exact hu₁ (hvu₁ ▸ self_mem_closedStar Γ v)
    · exact hu₁ (mem_closedStar_iff.mpr (Or.inr h.symm))
  have hzero := toFinsuppInt_eq_zero_of_notMem_support hv'_not
  rw [show x = retractHom Γ U (g₂⁻¹ * g₁) from rfl, toFinsuppInt_retractHom_apply] at hzero
  dsimp only [v'] at hzero
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, add_apply, neg_apply] at hzero
  rw [conjExp_eq_of_conj hu₁ hg₁, conjExp_eq_of_conj hu₂ hg₂]; omega

private lemma conjExp_eq_of_walk {Γ : SimpleGraph V} {v : V} {a b : ((closedStar Γ v)ᶜ : Set V)}
    (w : (deletedStar Γ v).Walk a b) (ψ : pureSymmetricAutSubgroup Γ) :
    conjExp Γ v ψ a.val = conjExp Γ v ψ b.val := by
  induction w with
  | nil => rfl
  | @cons a b _ hab _ ih => exact (conjExp_eq_of_adj a.property b.property
      (deletedStar_adj.mp hab) ψ).trans ih

private lemma conjExp_eq_of_mem_deletedStarComponentSet {Γ : SimpleGraph V} {v : V}
    {C : (deletedStar Γ v).ConnectedComponent} {u₁ u₂ : V}
    (hu₁ : u₁ ∈ deletedStarComponentSet Γ v C) (hu₂ : u₂ ∈ deletedStarComponentSet Γ v C)
    (ψ : pureSymmetricAutSubgroup Γ) :
    conjExp Γ v ψ u₁ = conjExp Γ v ψ u₂ := by
  obtain ⟨w⟩ := ConnectedComponent.exact (hu₁.2.trans hu₂.2.symm)
  exact conjExp_eq_of_walk w ψ

private lemma conjExp_sub_eq_of_outAutMk_eq {Γ : SimpleGraph V} {v a b : V}
    (ha : a ∉ closedStar Γ v) (hb : b ∉ closedStar Γ v)
    {ψ₁ ψ₂ : pureSymmetricAutSubgroup Γ}
    (heq : MulAut.outAutMk Γ.RightAngledArtinGroup ψ₁.val =
      MulAut.outAutMk Γ.RightAngledArtinGroup ψ₂.val) :
    conjExp Γ v ψ₁ b - conjExp Γ v ψ₁ a = conjExp Γ v ψ₂ b - conjExp Γ v ψ₂ a := by
  obtain ⟨y, hy⟩ := MulAut.outAutMk_eq_iff.mp heq
  have hψ₂ : ψ₂ = ⟨MulAut.conj y, innerAut_le_pureSymmetricAutSubgroup Γ ⟨y, rfl⟩⟩ * ψ₁ :=
    Subtype.ext (MulEquiv.ext hy)
  rw [hψ₂, conjExp_conj_mul hb, conjExp_conj_mul ha]; omega

private def conjExpDiff (Γ : SimpleGraph V) (v : V)
    (A B : (deletedStar Γ v).ConnectedComponent) :
    pureSymmetricOuterSubgroup Γ →* Multiplicative ℤ where
  toFun z :=
    Multiplicative.ofAdd
      (conjExp Γ v ⟨Classical.choose z.property, (Classical.choose_spec z.property).1⟩
          (Classical.choose (deletedStarComponentSet_nonempty Γ v B)) -
        conjExp Γ v ⟨Classical.choose z.property, (Classical.choose_spec z.property).1⟩
          (Classical.choose (deletedStarComponentSet_nonempty Γ v A)))
  map_one' := by
    apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_one]
    have ha := (Classical.choose_spec (deletedStarComponentSet_nonempty Γ v A)).1
    have hb := (Classical.choose_spec (deletedStarComponentSet_nonempty Γ v B)).1
    have h1 : MulAut.outAutMk Γ.RightAngledArtinGroup
        (Classical.choose (1 : pureSymmetricOuterSubgroup Γ).property) =
        MulAut.outAutMk Γ.RightAngledArtinGroup (1 : pureSymmetricAutSubgroup Γ).val := by
      simpa using (Classical.choose_spec (1 : pureSymmetricOuterSubgroup Γ).property).2
    rw [conjExp_sub_eq_of_outAutMk_eq ha hb h1, conjExp_one hb, conjExp_one ha, sub_self]
  map_mul' z₁ z₂ := by
    apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul]
    have ha := (Classical.choose_spec (deletedStarComponentSet_nonempty Γ v A)).1
    have hb := (Classical.choose_spec (deletedStarComponentSet_nonempty Γ v B)).1
    let ψ₁ : pureSymmetricAutSubgroup Γ :=
        ⟨Classical.choose z₁.property, (Classical.choose_spec z₁.property).1⟩
    let ψ₂ : pureSymmetricAutSubgroup Γ :=
        ⟨Classical.choose z₂.property, (Classical.choose_spec z₂.property).1⟩
    let ψ₁₂ : pureSymmetricAutSubgroup Γ :=
      ⟨Classical.choose (z₁ * z₂).property, (Classical.choose_spec (z₁ * z₂).property).1⟩
    have heq : MulAut.outAutMk Γ.RightAngledArtinGroup ψ₁₂.val =
        MulAut.outAutMk Γ.RightAngledArtinGroup (ψ₁ * ψ₂).val := by
      rw [Subgroup.coe_mul, map_mul, (Classical.choose_spec z₁.property).2,
        (Classical.choose_spec z₂.property).2, (Classical.choose_spec (z₁ * z₂).property).2]; rfl
    change conjExp Γ v ψ₁₂ _ - conjExp Γ v ψ₁₂ _ =
      (conjExp Γ v ψ₁ _ - conjExp Γ v ψ₁ _) + (conjExp Γ v ψ₂ _ - conjExp Γ v ψ₂ _)
    rw [conjExp_sub_eq_of_outAutMk_eq ha hb heq, conjExp_mul hb, conjExp_mul ha]; omega

private lemma toAdd_conjExpDiff_mk {Γ : SimpleGraph V} {v : V}
    {A B : (deletedStar Γ v).ConnectedComponent}
    {ψ : MulAut Γ.RightAngledArtinGroup} (hψ : ψ ∈ pureSymmetricAutSubgroup Γ)
    {a b : V} (ha : a ∈ deletedStarComponentSet Γ v A) (hb : b ∈ deletedStarComponentSet Γ v B) :
    (conjExpDiff Γ v A B ⟨MulAut.outAutMk Γ.RightAngledArtinGroup ψ,
      outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr hψ⟩).toAdd =
      conjExp Γ v ⟨ψ, hψ⟩ b - conjExp Γ v ⟨ψ, hψ⟩ a := by
  dsimp only [conjExpDiff, MonoidHom.coe_mk, OneHom.coe_mk]; rw [toAdd_ofAdd]
  set a₀ := Classical.choose (deletedStarComponentSet_nonempty Γ v A)
  set b₀ := Classical.choose (deletedStarComponentSet_nonempty Γ v B)
  have ha₀ := Classical.choose_spec (deletedStarComponentSet_nonempty Γ v A)
  have hb₀ := Classical.choose_spec (deletedStarComponentSet_nonempty Γ v B)
  have hz : ∃ φ ∈ pureSymmetricAutSubgroup Γ,
      MulAut.outAutMk Γ.RightAngledArtinGroup φ = MulAut.outAutMk Γ.RightAngledArtinGroup ψ :=
    ⟨ψ, hψ, rfl⟩
  obtain ⟨y, hy⟩ := MulAut.outAutMk_eq_iff.mp (Classical.choose_spec hz).2
  have hψ' : (⟨ψ, hψ⟩ : pureSymmetricAutSubgroup Γ) =
      ⟨MulAut.conj y, innerAut_le_pureSymmetricAutSubgroup Γ ⟨y, rfl⟩⟩ *
        ⟨Classical.choose hz, (Classical.choose_spec hz).1⟩ := Subtype.ext (MulEquiv.ext hy)
  rw [conjExp_eq_of_mem_deletedStarComponentSet hb₀ hb,
    conjExp_eq_of_mem_deletedStarComponentSet ha₀ ha,
    hψ', conjExp_conj_mul hb.1, conjExp_conj_mul ha.1]; omega

private lemma toAdd_conjExpDiff_symm {Γ : SimpleGraph V} {v : V}
    (A B : (deletedStar Γ v).ConnectedComponent) (z : pureSymmetricOuterSubgroup Γ) :
    (conjExpDiff Γ v B A z).toAdd = -(conjExpDiff Γ v A B z).toAdd := by
  obtain ⟨ψ, hψ, hψz⟩ := z.property
  have hz : z = ⟨MulAut.outAutMk Γ.RightAngledArtinGroup ψ,
      outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr hψ⟩ := Subtype.ext hψz.symm
  obtain ⟨a, ha⟩ := deletedStarComponentSet_nonempty Γ v A
  obtain ⟨b, hb⟩ := deletedStarComponentSet_nonempty Γ v B
  rw [hz, toAdd_conjExpDiff_mk hψ hb ha, toAdd_conjExpDiff_mk hψ ha hb]; omega

end ConjExpFunctional

section EdgeCommutation

variable {V : Type*}

private lemma conjExpDiff_eq_zero_of_commute_partialConj {Γ : SimpleGraph V} {v : V}
    {A B : (deletedStar Γ v).ConnectedComponent}
    {w : V} (hw : w ∈ deletedStarComponentSet Γ v B)
    {C : (deletedStar Γ w).ConnectedComponent}
    (hC : deletedStarComponentSet Γ w C = deletedStarComponentSet Γ v A)
    {z : pureSymmetricOuterSubgroup Γ}
    (hcomm : Commute z ⟨MulAut.outAutMk Γ.RightAngledArtinGroup (partialConj Γ w C),
      outAutMk_partialConj_mem_pureSymmetricOuterSubgroup Γ w C⟩) :
    (conjExpDiff Γ v A B z).toAdd = 0 := by
  obtain ⟨ψ₀, hψ₀, hψ₀z⟩ := z.property
  obtain ⟨g_v, hgv⟩ := hψ₀ v
  let ψ : MulAut Γ.RightAngledArtinGroup := MulAut.conj g_v⁻¹ * ψ₀
  have hψ : ψ ∈ pureSymmetricAutSubgroup Γ :=
    (pureSymmetricAutSubgroup Γ).mul_mem
      (innerAut_le_pureSymmetricAutSubgroup Γ ⟨g_v⁻¹, rfl⟩) hψ₀
  have hψz : z = ⟨MulAut.outAutMk Γ.RightAngledArtinGroup ψ,
      outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr hψ⟩ := Subtype.ext (by
    change z.val = MulAut.outAutMk Γ.RightAngledArtinGroup (MulAut.conj g_v⁻¹ * ψ₀)
    rw [map_mul, MulAut.outAutMk_conj, one_mul, hψ₀z])
  have hψv : ψ (Γ.raagGen v) = Γ.raagGen v := by
    change g_v⁻¹ * ψ₀ (Γ.raagGen v) * (g_v⁻¹)⁻¹ = Γ.raagGen v; rw [hgv]; simp [mul_assoc]
  have hcomm_out :
      MulAut.outAutMk Γ.RightAngledArtinGroup (partialConj Γ w C * ψ) =
        MulAut.outAutMk Γ.RightAngledArtinGroup (ψ * partialConj Γ w C) := by
    have h := congrArg Subtype.val hcomm.eq; rw [hψz] at h; simpa [map_mul] using h.symm
  obtain ⟨y, hy⟩ := MulAut.outAutMk_eq_iff.mp hcomm_out
  let U : Set V := {v, w}
  let Δ := Γ.induce U
  let v' : U := ⟨v, Or.inl rfl⟩
  let w' : U := ⟨w, Or.inr rfl⟩
  let ρ := retractHom Γ U
  have hρv : ρ (Γ.raagGen v) = Δ.raagGen v' := retractHom_raagGen_of_mem Γ U (Or.inl rfl)
  have hρw : ρ (Γ.raagGen w) = Δ.raagGen w' := retractHom_raagGen_of_mem Γ U (Or.inr rfl)
  have hvw : v ≠ w := fun h ↦ hw.1 (h ▸ self_mem_closedStar Γ v)
  have hv'w' : v' ≠ w' := fun h ↦ hvw (congrArg Subtype.val h)
  have hnadj_vw : ¬ Γ.Adj v w := fun h ↦ hw.1 (mem_closedStar_iff.mpr (Or.inr h))
  have hv_not_C : v ∉ deletedStarComponentSet Γ w C := fun hvC ↦
    (hC ▸ hvC : v ∈ deletedStarComponentSet Γ v A).1 (self_mem_closedStar Γ v)
  have hw_not_C : w ∉ deletedStarComponentSet Γ w C := fun hwC ↦ hwC.1 (self_mem_closedStar Γ w)
  have hρ_pc : ∀ x, ρ (partialConj Γ w C x) = ρ x := by
    have hcomp : ρ.comp (partialConj Γ w C).toMonoidHom = ρ := Γ.raag_hom_ext fun u ↦ by
      classical
      change ρ (partialConj Γ w C (Γ.raagGen u)) = ρ (Γ.raagGen u)
      by_cases huC : u ∈ deletedStarComponentSet Γ w C
      · have huU : u ∉ U := fun huU ↦ by
          rcases huU with rfl | rfl
          · exact hv_not_C huC
          · exact hw_not_C huC
        rw [partialConj_raagGen_of_mem Γ w C huC, map_mul, map_mul, map_inv,
          retractHom_raagGen_of_notMem Γ U huU]; simp
      · rw [partialConj_raagGen_of_notMem Γ w C huC]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hcomm_yv : Commute y (Γ.raagGen v) := by
    have hv_eq := hy (Γ.raagGen v)
    change ψ (partialConj Γ w C (Γ.raagGen v)) =
      y * partialConj Γ w C (ψ (Γ.raagGen v)) * y⁻¹ at hv_eq
    rw [partialConj_raagGen_of_notMem Γ w C hv_not_C, hψv,
      partialConj_raagGen_of_notMem Γ w C hv_not_C] at hv_eq
    have h1 := commute_of_conj_eq (a := 1) (b := y) (by simpa using hv_eq)
    rw [mul_one] at h1; exact Commute.inv_left_iff.mp h1
  have hρy_supp : (support (ρ y) : Set U) ⊆ {v'} := fun ⟨x, hx⟩ ha ↦ by
    rcases hx with hx | hx
    · exact Subtype.ext hx
    · exfalso
      have hcomm_ρ : Commute (ρ y) (Δ.raagGen v') := by rw [← hρv]; exact hcomm_yv.map ρ
      rcases Set.mem_insert_iff.mp (commute_raagGen_right_iff.mp hcomm_ρ ha) with h | h
      · exact hvw (hx ▸ (congrArg Subtype.val h).symm)
      · exact hnadj_vw (hx ▸ h)
  obtain ⟨m, hm⟩ := eq_raagGen_zpow_of_support_subset_singleton hρy_supp
  obtain ⟨g_w, hgw⟩ := hψ w
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hw_eq := hy (Γ.raagGen w)
    change ψ (partialConj Γ w C (Γ.raagGen w)) =
      y * partialConj Γ w C (ψ (Γ.raagGen w)) * y⁻¹ at hw_eq
    rw [partialConj_raagGen_of_notMem Γ w C hw_not_C] at hw_eq
    have hρw_eq := congrArg ρ hw_eq
    rw [map_mul, map_mul, map_inv, hρ_pc, hm] at hρw_eq
    have hcomm_w : Commute (ρ (ψ (Γ.raagGen w))) (Δ.raagGen v' ^ m) := by
      have h1 := commute_of_conj_eq (a := 1) (b := Δ.raagGen v' ^ m) (by simpa using hρw_eq)
      rw [mul_one] at h1; exact (Commute.inv_left_iff.mp h1).symm
    have hw'_not : w' ∉ support (ρ (ψ (Γ.raagGen w))) := fun hw' ↦ by
      rcases Set.mem_insert_iff.mp ((commute_raagGen_zpow_iff hm_ne).mp hcomm_w hw') with h | h
      · exact hv'w'.symm h
      · exact hnadj_vw h
    have hzero := toFinsuppInt_eq_zero_of_notMem_support hw'_not
    rw [show ρ (ψ (Γ.raagGen w)) = retractHom Γ U (ψ (Γ.raagGen w)) from rfl,
      toFinsuppInt_retractHom_apply, toFinsuppInt_pureSymmetricAut hψ,
      SimpleGraph.toFinsuppInt_raagGen] at hzero
    simp [w'] at hzero
  have hρy : ρ y = 1 := by simp [hm, hm0]
  obtain ⟨u, huA⟩ := deletedStarComponentSet_nonempty Γ v A
  have huC : u ∈ deletedStarComponentSet Γ w C := hC.symm ▸ huA
  obtain ⟨g_u, hgu⟩ := hψ u
  have hu_eq := hy (Γ.raagGen u)
  change ψ (partialConj Γ w C (Γ.raagGen u)) =
    y * partialConj Γ w C (ψ (Γ.raagGen u)) * y⁻¹ at hu_eq
  rw [partialConj_raagGen_of_mem Γ w C huC, map_mul, map_mul, map_inv, hgw, hgu,
    map_mul, map_mul, map_inv, partialConj_raagGen_of_mem Γ w C huC] at hu_eq
  let a₁ : Γ.RightAngledArtinGroup := g_w * Γ.raagGen w * g_w⁻¹ * g_u
  let a₂ : Γ.RightAngledArtinGroup := y * partialConj Γ w C g_u * Γ.raagGen w
  have hcomm_u : Commute (a₂⁻¹ * a₁) (Γ.raagGen u) :=
    commute_of_conj_eq (by simpa only [a₁, a₂, mul_inv_rev, inv_inv, mul_assoc] using hu_eq)
  have hρ_a : ρ (a₂⁻¹ * a₁) = 1 := retractHom_eq_one_of_support_disjoint fun x hx hxU ↦ by
    have hx' := commute_raagGen_right_iff.mp hcomm_u hx
    rcases hxU with hxv | hxw
    · rcases Set.mem_insert_iff.mp hx' with h | hux
      · exact huA.1 ((h.symm.trans hxv) ▸ self_mem_closedStar Γ v)
      · exact huA.1 (mem_closedStar_iff.mpr (Or.inr (hxv ▸ hux.symm)))
    · rcases Set.mem_insert_iff.mp hx' with h | hux
      · exact huC.1 ((h.symm.trans hxw) ▸ self_mem_closedStar Γ w)
      · exact huC.1 (mem_closedStar_iff.mpr (Or.inr (hxw ▸ hux.symm)))
  have hρ_eq : ρ a₁ = ρ a₂ :=
    (inv_mul_eq_one.mp (by simpa [map_mul, map_inv] using hρ_a)).symm
  have hρ_conj : ((ρ g_u)⁻¹ * ρ g_w) * Δ.raagGen w' * ((ρ g_u)⁻¹ * ρ g_w)⁻¹ = Δ.raagGen w' := by
    have h1 : ρ a₁ = ρ g_w * Δ.raagGen w' * (ρ g_w)⁻¹ * ρ g_u := by
      simp [a₁, map_mul, map_inv, hρw]
    have h2 : ρ a₂ = ρ g_u * Δ.raagGen w' := by simp [a₂, map_mul, hρy, hρ_pc, hρw]
    rw [h1, h2] at hρ_eq
    calc ((ρ g_u)⁻¹ * ρ g_w) * Δ.raagGen w' * ((ρ g_u)⁻¹ * ρ g_w)⁻¹
        = (ρ g_u)⁻¹ * (ρ g_w * Δ.raagGen w' * (ρ g_w)⁻¹ * ρ g_u) := by
            simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = (ρ g_u)⁻¹ * (ρ g_u * Δ.raagGen w') := by rw [hρ_eq]
      _ = Δ.raagGen w' := by simp only [inv_mul_cancel_left]
  have hcomm_gw : Commute ((ρ g_u)⁻¹ * ρ g_w) (Δ.raagGen w') := by
    have h1 := commute_of_conj_eq (a := (ρ g_u)⁻¹ * ρ g_w) (b := 1) (by simpa using hρ_conj)
    simpa using h1
  have hv'_not : v' ∉ support ((ρ g_u)⁻¹ * ρ g_w) := fun hv' ↦ by
    rcases Set.mem_insert_iff.mp (commute_raagGen_right_iff.mp hcomm_gw hv') with h | h
    · exact hv'w' h
    · exact hnadj_vw h.symm
  have hzero := toFinsuppInt_eq_zero_of_notMem_support hv'_not
  rw [show (ρ g_u)⁻¹ * ρ g_w = retractHom Γ U (g_u⁻¹ * g_w) by simp [ρ, map_mul, map_inv],
    toFinsuppInt_retractHom_apply] at hzero
  dsimp only [v'] at hzero
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, add_apply, neg_apply] at hzero
  rw [hψz, toAdd_conjExpDiff_mk hψ huA hw, conjExp_eq_of_conj hw.1 hgw,
    conjExp_eq_of_conj huA.1 hgu]
  omega

private lemma partialConj_zpow_raagGen_of_mem {Γ : SimpleGraph V} (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) {u : V}
    (hu : u ∈ deletedStarComponentSet Γ v A) (m : ℤ) :
    (partialConj Γ v A ^ m) (Γ.raagGen u) =
      Γ.raagGen v ^ m * Γ.raagGen u * (Γ.raagGen v ^ m)⁻¹ := by
  have hv : v ∉ deletedStarComponentSet Γ v A := fun hv' ↦ hv'.1 (self_mem_closedStar Γ v)
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, ih, map_mul, map_mul, map_inv,
      map_zpow, partialConj_raagGen_of_notMem Γ v A hv, partialConj_raagGen_of_mem Γ v A hu]
    have hc₁ : Γ.raagGen v ^ (n : ℤ) * Γ.raagGen v = Γ.raagGen v * Γ.raagGen v ^ (n : ℤ) :=
      ((Commute.refl (Γ.raagGen v)).zpow_left (n : ℤ)).eq
    simp only [zpow_one_add, mul_inv_rev, mul_assoc, ← hc₁]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-n : ℤ) (-1), zpow_add, zpow_neg_one, MulAut.mul_apply, ih,
      map_mul, map_mul, map_inv, map_zpow]
    change (partialConj Γ v A).symm (Γ.raagGen v) ^ (-n : ℤ) *
      (partialConj Γ v A).symm (Γ.raagGen u) *
      ((partialConj Γ v A).symm (Γ.raagGen v) ^ (-n : ℤ))⁻¹ = _
    rw [partialConj_symm_raagGen_of_notMem Γ v A hv, partialConj_symm_raagGen_of_mem Γ v A hu,
      zpow_add, zpow_neg_one]
    have hc₁ : Γ.raagGen v ^ (-n : ℤ) * (Γ.raagGen v)⁻¹ =
        (Γ.raagGen v)⁻¹ * Γ.raagGen v ^ (-n : ℤ) :=
      ((Commute.refl (Γ.raagGen v)).zpow_left (-n : ℤ)).inv_right.eq
    simp only [mul_inv_rev, inv_inv, mul_assoc, ← hc₁]

private lemma partialConj_zpow_raagGen_of_notMem {Γ : SimpleGraph V} (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) {u : V}
    (hu : u ∉ deletedStarComponentSet Γ v A) (m : ℤ) :
    (partialConj Γ v A ^ m) (Γ.raagGen u) = Γ.raagGen u := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, ih,
      partialConj_raagGen_of_notMem Γ v A hu]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-n : ℤ) (-1), zpow_add, zpow_neg_one, MulAut.mul_apply, ih]
    exact partialConj_symm_raagGen_of_notMem Γ v A hu

private lemma commute_partialConj_same_vertex {Γ : SimpleGraph V} (v : V)
    (C₁ C₂ : (deletedStar Γ v).ConnectedComponent) :
    Commute (partialConj Γ v C₁) (partialConj Γ v C₂) := by
  by_cases hC : C₁ = C₂
  · subst hC; exact Commute.refl _
  · apply MulEquiv.toMonoidHom_injective; refine Γ.raag_hom_ext fun u ↦ ?_
    classical
    have hv₁ : v ∉ deletedStarComponentSet Γ v C₁ := fun h ↦ h.1 (self_mem_closedStar Γ v)
    have hv₂ : v ∉ deletedStarComponentSet Γ v C₂ := fun h ↦ h.1 (self_mem_closedStar Γ v)
    change partialConj Γ v C₁ (partialConj Γ v C₂ (Γ.raagGen u)) =
      partialConj Γ v C₂ (partialConj Γ v C₁ (Γ.raagGen u))
    by_cases hu₁ : u ∈ deletedStarComponentSet Γ v C₁
    · simp [hu₁, show u ∉ deletedStarComponentSet Γ v C₂ from fun h ↦ hC (hu₁.2.symm.trans h.2),
      hv₂]
    · by_cases hu₂ : u ∈ deletedStarComponentSet Γ v C₂ <;> simp [hu₁, hu₂, hv₁]

private lemma partialConj_list_prod_apply_of_mem {Γ : SimpleGraph V} {v : V} {k : ℕ}
    {A : Fin k → (deletedStar Γ v).ConnectedComponent} (hA : Function.Injective A)
    (c : Fin k → ℤ) {u : V} {s : Fin k} (hu : u ∈ deletedStarComponentSet Γ v (A s)) :
    ∀ L : List (Fin k), L.Nodup → s ∈ L →
      ((L.map fun i ↦ partialConj Γ v (A i) ^ c i).prod) (Γ.raagGen u) =
        Γ.raagGen v ^ c s * Γ.raagGen u * (Γ.raagGen v ^ c s)⁻¹
  | [], _, hs => by cases hs
  | i :: L, hnodup, hs => by
    obtain ⟨hiL, hLnodup⟩ := List.nodup_cons.mp hnodup
    have hv : v ∉ deletedStarComponentSet Γ v (A i) := fun h ↦ h.1 (self_mem_closedStar Γ v)
    simp only [List.map_cons, List.prod_cons, MulAut.mul_apply]
    rcases List.mem_cons.mp hs with rfl | hsL
    · have hrest : ((L.map fun j ↦ partialConj Γ v (A j) ^ c j).prod) (Γ.raagGen u) =
          Γ.raagGen u := by
        clear hs hLnodup hv hnodup
        induction L with
        | nil => simp
        | cons j L' ih =>
          have hjs : j ≠ s := fun h ↦ hiL (h ▸ List.mem_cons_self)
          have huj : u ∉ deletedStarComponentSet Γ v (A j) := fun huj ↦
            hjs (hA (huj.2.symm.trans hu.2))
          simp only [List.map_cons, List.prod_cons, MulAut.mul_apply]
          rw [ih fun h ↦ hiL (List.mem_cons_of_mem j h),
            partialConj_zpow_raagGen_of_notMem v (A j) huj]
      rw [hrest, partialConj_zpow_raagGen_of_mem v (A s) hu]
    · have his : i ≠ s := fun h ↦ hiL (h ▸ hsL)
      have hui : u ∉ deletedStarComponentSet Γ v (A i) := fun hui ↦
        his (hA (hui.2.symm.trans hu.2))
      rw [partialConj_list_prod_apply_of_mem hA c hu L hLnodup hsL, map_mul, map_mul, map_inv,
        map_zpow, partialConj_zpow_raagGen_of_notMem v (A i) hv,
        partialConj_zpow_raagGen_of_notMem v (A i) hui]

private lemma partialConj_list_prod_apply_of_notMem {Γ : SimpleGraph V} {v : V} {k : ℕ}
    {A : Fin k → (deletedStar Γ v).ConnectedComponent} (c : Fin k → ℤ) {u : V}
    (hu : ∀ s : Fin k, u ∉ deletedStarComponentSet Γ v (A s)) :
    ∀ L : List (Fin k),
      ((L.map fun i ↦ partialConj Γ v (A i) ^ c i).prod) (Γ.raagGen u) = Γ.raagGen u
  | [] => rfl
  | i :: L => by
    simp only [List.map_cons, List.prod_cons, MulAut.mul_apply]
    rw [partialConj_list_prod_apply_of_notMem c hu L,
      partialConj_zpow_raagGen_of_notMem v (A i) (hu i)]

private lemma commute_partialConj_list_prod_of_eq {Γ : SimpleGraph V} {v : V} {k : ℕ}
    {A : Fin k → (deletedStar Γ v).ConnectedComponent} (hA : Function.Injective A)
    {r₁ r₂ : Fin k} {w : V} (hw : w ∈ deletedStarComponentSet Γ v (A r₂))
    {C : (deletedStar Γ w).ConnectedComponent}
    (hC : deletedStarComponentSet Γ w C = deletedStarComponentSet Γ v (A r₁))
    (c : Fin k → ℤ) (heq : c r₁ = c r₂) :
    Commute ((List.finRange k).map fun i ↦ partialConj Γ v (A i) ^ c i).prod
      (partialConj Γ w C) := by
  set φ := ((List.finRange k).map fun i ↦ partialConj Γ v (A i) ^ c i).prod
  have hφw : φ (Γ.raagGen w) = Γ.raagGen v ^ c r₂ * Γ.raagGen w * (Γ.raagGen v ^ c r₂)⁻¹ :=
    partialConj_list_prod_apply_of_mem hA c hw (List.finRange k) (List.nodup_finRange k)
      (List.mem_finRange r₂)
  have hv_not_C : v ∉ deletedStarComponentSet Γ w C := fun hvC ↦
    (hC ▸ hvC : v ∈ deletedStarComponentSet Γ v (A r₁)).1 (self_mem_closedStar Γ v)
  apply MulEquiv.toMonoidHom_injective; refine Γ.raag_hom_ext fun u ↦ ?_
  classical
  change φ (partialConj Γ w C (Γ.raagGen u)) = partialConj Γ w C (φ (Γ.raagGen u))
  by_cases huC : u ∈ deletedStarComponentSet Γ w C
  · have hφu := partialConj_list_prod_apply_of_mem hA c (hC ▸ huC) (List.finRange k)
      (List.nodup_finRange k) (List.mem_finRange r₁)
    rw [partialConj_raagGen_of_mem Γ w C huC, map_mul, map_mul, map_inv, hφw, hφu,
      map_mul, map_mul, map_inv, map_zpow, partialConj_raagGen_of_notMem Γ w C hv_not_C,
      partialConj_raagGen_of_mem Γ w C huC, heq]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  · rw [partialConj_raagGen_of_notMem Γ w C huC]
    by_cases hex : ∃ s : Fin k, u ∈ deletedStarComponentSet Γ v (A s)
    · obtain ⟨s, hus⟩ := hex
      rw [partialConj_list_prod_apply_of_mem hA c hus (List.finRange k) (List.nodup_finRange k)
        (List.mem_finRange s), map_mul, map_mul, map_inv, map_zpow,
        partialConj_raagGen_of_notMem Γ w C hv_not_C, partialConj_raagGen_of_notMem Γ w C huC]
    · push Not at hex
      rw [partialConj_list_prod_apply_of_notMem c hex, partialConj_raagGen_of_notMem Γ w C huC]

end EdgeCommutation

section CycleObstructionHelpers

variable {V W : Type*}

private def cyclePGen (Γ : SimpleGraph V) (v : V) {k : ℕ}
    (A : Fin k → (deletedStar Γ v).ConnectedComponent) (s : Fin k) :
    pureSymmetricOuterSubgroup Γ :=
  ⟨MulAut.outAutMk Γ.RightAngledArtinGroup (partialConj Γ v (A s)),
    outAutMk_partialConj_mem_pureSymmetricOuterSubgroup Γ v (A s)⟩

private def cyclePartialConjHom (Γ : SimpleGraph V) (v : V) {k : ℕ}
    (A : Fin k → (deletedStar Γ v).ConnectedComponent) :
    Multiplicative (Fin k → ℤ) →* pureSymmetricOuterSubgroup Γ where
  toFun c := ((List.finRange k).map fun s ↦ cyclePGen Γ v A s ^ c.toAdd s).prod
  map_one' := List.prod_eq_one fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
  map_mul' c₁ c₂ := by
    have hcomm : ∀ i j : Fin k, Commute (cyclePGen Γ v A i) (cyclePGen Γ v A j) := fun i j ↦
      Subtype.ext (by
        change MulAut.outAutMk _ (partialConj Γ v (A i)) *
          MulAut.outAutMk _ (partialConj Γ v (A j)) =
          MulAut.outAutMk _ (partialConj Γ v (A j)) *
          MulAut.outAutMk _ (partialConj Γ v (A i))
        rw [← map_mul, ← map_mul, (commute_partialConj_same_vertex v (A i) (A j)).eq])
    simp only [toAdd_mul, Pi.add_apply]
    suffices h : ∀ L : List (Fin k),
        (L.map fun s ↦ cyclePGen Γ v A s ^ (c₁.toAdd s + c₂.toAdd s)).prod =
          (L.map fun s ↦ cyclePGen Γ v A s ^ c₁.toAdd s).prod *
            (L.map fun s ↦ cyclePGen Γ v A s ^ c₂.toAdd s).prod from h (List.finRange k)
    intro L; induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.map_cons, List.prod_cons, zpow_add, ih, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons]
      have hcommL : Commute (cyclePGen Γ v A s ^ c₂.toAdd s)
          (L.map fun i ↦ cyclePGen Γ v A i ^ c₁.toAdd i).prod :=
        Commute.list_prod_right _ _ fun y hy ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact (hcomm s i).zpow_zpow _ _
      rw [mul_assoc, ← mul_assoc (cyclePGen Γ v A s ^ c₂.toAdd s), hcommL.eq]
      simp only [mul_assoc]

private lemma coe_cyclePartialConjHom_ofAdd (Γ : SimpleGraph V) (v : V) {k : ℕ}
    (A : Fin k → (deletedStar Γ v).ConnectedComponent) (c : Fin k → ℤ) :
    (cyclePartialConjHom Γ v A (Multiplicative.ofAdd c)).val =
      MulAut.outAutMk Γ.RightAngledArtinGroup
        ((List.finRange k).map fun s ↦ partialConj Γ v (A s) ^ c s).prod := by
  change (((List.finRange k).map fun s ↦ cyclePGen Γ v A s ^ c s).prod).val = _
  rw [map_list_prod, List.map_map]
  suffices h : ∀ L : List (Fin k),
      (((L.map fun s ↦ cyclePGen Γ v A s ^ c s).prod) : MulAut.OutAut Γ.RightAngledArtinGroup) =
        (L.map fun s ↦
          MulAut.outAutMk Γ.RightAngledArtinGroup (partialConj Γ v (A s)) ^ c s).prod by
    rw [h]; exact congrArg List.prod (List.map_congr_left fun s _ ↦ by simp [map_zpow])
  intro L; induction L with
  | nil => simp
  | cons s L ih =>
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, Subgroup.coe_zpow, ih,
      List.map_cons, List.prod_cons]; rfl

private lemma cyclePartialConjHom_single (Γ : SimpleGraph V) (v : V) {k : ℕ}
    (A : Fin k → (deletedStar Γ v).ConnectedComponent) (s : Fin k) :
    cyclePartialConjHom Γ v A (Multiplicative.ofAdd (Pi.single s (1 : ℤ))) = cyclePGen Γ v A s := by
  let f : Fin k → ℤ := Pi.single s (1 : ℤ)
  change ((List.finRange k).map fun i ↦ cyclePGen Γ v A i ^ f i).prod = _
  suffices h : ∀ L : List (Fin k), L.Nodup →
      (L.map fun i ↦ cyclePGen Γ v A i ^ f i).prod = if s ∈ L then cyclePGen Γ v A s else 1 by
    simpa using h (List.finRange k) (List.nodup_finRange k)
  intro L hnd; induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hiL, hLnd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.prod_cons, ih hLnd, List.mem_cons]
    by_cases his : i = s
    · subst his; simp [f, hiL]
    · simp [f, Ne.symm his]

private lemma toAdd_conjExpDiff_cyclePartialConjHom {Γ : SimpleGraph V} {v : V} {k : ℕ}
    {A : Fin k → (deletedStar Γ v).ConnectedComponent} (hA : Function.Injective A)
    (r₁ r₂ : Fin k) (c : Fin k → ℤ) :
    (conjExpDiff Γ v (A r₁) (A r₂) (cyclePartialConjHom Γ v A (Multiplicative.ofAdd c))).toAdd =
      c r₂ - c r₁ := by
  let φ := ((List.finRange k).map fun s ↦ partialConj Γ v (A s) ^ c s).prod
  have hφ : φ ∈ pureSymmetricAutSubgroup Γ := Subgroup.list_prod_mem _ fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.zpow_mem _ (partialConj_mem_pureSymmetricAutSubgroup Γ v (A s)) _
  obtain ⟨a₁, ha₁⟩ := deletedStarComponentSet_nonempty Γ v (A r₁)
  obtain ⟨a₂, ha₂⟩ := deletedStarComponentSet_nonempty Γ v (A r₂)
  rw [show cyclePartialConjHom Γ v A (Multiplicative.ofAdd c) =
      ⟨MulAut.outAutMk _ φ, outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr hφ⟩ from
      Subtype.ext (coe_cyclePartialConjHom_ofAdd Γ v A c),
    toAdd_conjExpDiff_mk hφ ha₁ ha₂,
    conjExp_eq_of_conj ha₂.1 (partialConj_list_prod_apply_of_mem hA c ha₂ _
      (List.nodup_finRange k) (List.mem_finRange r₂)),
    conjExp_eq_of_conj ha₁.1 (partialConj_list_prod_apply_of_mem hA c ha₁ _
      (List.nodup_finRange k) (List.mem_finRange r₁))]
  simp [SimpleGraph.toFinsuppInt_raagGen]

private lemma sum_conjExpDiff_cycle_eq_zero {Γ : SimpleGraph V} {v : V} {k : ℕ} [NeZero k]
    (A : Fin k → (deletedStar Γ v).ConnectedComponent) (z : pureSymmetricOuterSubgroup Γ) :
    ∑ r : Fin k, (conjExpDiff Γ v (A r) (A (r + 1)) z).toAdd = 0 := by
  obtain ⟨ψ, hψ, hψz⟩ := z.property
  let a : Fin k → V := fun s ↦ Classical.choose (deletedStarComponentSet_nonempty Γ v (A s))
  have ha := fun s ↦ Classical.choose_spec (deletedStarComponentSet_nonempty Γ v (A s))
  have hterm : ∀ r : Fin k, (conjExpDiff Γ v (A r) (A (r + 1)) z).toAdd =
      conjExp Γ v ⟨ψ, hψ⟩ (a (r + 1)) - conjExp Γ v ⟨ψ, hψ⟩ (a r) := fun r ↦ by
    rw [show z = ⟨MulAut.outAutMk _ ψ, outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr hψ⟩ from
      Subtype.ext hψz.symm, toAdd_conjExpDiff_mk hψ (ha r) (ha (r + 1))]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun r ↦ conjExp Γ v ⟨ψ, hψ⟩ (a r))
  change ∑ r : Fin k, conjExp Γ v ⟨ψ, hψ⟩ (a (r + 1)) = _ at hshift
  rw [hshift, sub_self]

private lemma exists_edge_witness_of_adj {Γ : SimpleGraph V} {v : V} {k : ℕ}
    {A : Fin k → (deletedStar Γ v).ConnectedComponent} (hA : Function.Injective A)
    {r₁ r₂ : Fin k} (hadj : (supportGraph Γ v).Adj (A r₁) (A r₂)) :
    ∃ h : pureSymmetricOuterSubgroup Γ,
      (∀ z : pureSymmetricOuterSubgroup Γ, Commute z h →
        (conjExpDiff Γ v (A r₁) (A r₂) z).toAdd = 0) ∧
      (∀ x ∈ (cyclePartialConjHom Γ v A).range,
        (conjExpDiff Γ v (A r₁) (A r₂) x).toAdd = 0 → Commute x h) := by
  have hcomm_from_aut : ∀ (i₁ i₂ : Fin k) (w : V) (hw : w ∈ deletedStarComponentSet Γ v (A i₂))
      (C : (deletedStar Γ w).ConnectedComponent)
      (_ : deletedStarComponentSet Γ w C = deletedStarComponentSet Γ v (A i₁))
      (c : Fin k → ℤ), c i₁ = c i₂ →
      Commute (cyclePartialConjHom Γ v A (Multiplicative.ofAdd c))
        ⟨MulAut.outAutMk _ (partialConj Γ w C),
          outAutMk_partialConj_mem_pureSymmetricOuterSubgroup Γ w C⟩ := fun i₁ i₂ w hw C hC c heq ↦
    Subtype.ext (by
      change (cyclePartialConjHom Γ v A (Multiplicative.ofAdd c)).val *
          MulAut.outAutMk _ (partialConj Γ w C) =
        MulAut.outAutMk _ (partialConj Γ w C) *
          (cyclePartialConjHom Γ v A (Multiplicative.ofAdd c)).val
      rw [coe_cyclePartialConjHom_ofAdd Γ v A c, ← map_mul, ← map_mul,
        (commute_partialConj_list_prod_of_eq hA hw hC c heq).eq])
  rcases (supportGraph_adj.mp hadj).2 with ⟨w, hw, C, hC⟩ | ⟨w, hw, C, hC⟩
  · refine ⟨⟨MulAut.outAutMk _ (partialConj Γ w C),
        outAutMk_partialConj_mem_pureSymmetricOuterSubgroup Γ w C⟩,
      fun z hcomm ↦ conjExpDiff_eq_zero_of_commute_partialConj hw hC hcomm, ?_⟩
    rintro _ ⟨c, rfl⟩ h0
    have hc : c.toAdd r₁ = c.toAdd r₂ := by
      have := toAdd_conjExpDiff_cyclePartialConjHom hA r₁ r₂ c.toAdd
      rw [ofAdd_toAdd] at this; omega
    simpa using hcomm_from_aut r₁ r₂ w hw C hC c.toAdd hc
  · refine ⟨⟨MulAut.outAutMk _ (partialConj Γ w C),
        outAutMk_partialConj_mem_pureSymmetricOuterSubgroup Γ w C⟩,
      fun z hcomm ↦ by
        have h0 := conjExpDiff_eq_zero_of_commute_partialConj hw hC hcomm
        rw [toAdd_conjExpDiff_symm] at h0; omega, ?_⟩
    rintro _ ⟨c, rfl⟩ h0
    have hc : c.toAdd r₂ = c.toAdd r₁ := by
      have := toAdd_conjExpDiff_cyclePartialConjHom hA r₁ r₂ c.toAdd
      rw [ofAdd_toAdd] at this; omega
    simpa using hcomm_from_aut r₂ r₁ w hw C hC c.toAdd hc

private lemma list_prod_toAdd_eq_sum {G : Type*} [Group G] {d : ℕ}
    (φ : G →* Multiplicative ℤ) (z : Fin d → G) (m : Fin d → ℤ) :
    (φ ((List.finRange d).map fun i ↦ z i ^ m i).prod).toAdd =
      ∑ i : Fin d, m i * (φ (z i)).toAdd := by
  have h1 : ∀ L : List (Fin d),
      (φ (L.map fun i ↦ z i ^ m i).prod).toAdd = (L.map fun i ↦ m i * (φ (z i)).toAdd).sum := by
    intro L; induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_zpow, toAdd_mul,
        toAdd_zpow, zsmul_eq_mul, Int.cast_id, ih]
  rw [h1 (List.finRange d), ← Fin.sum_univ_def]

private lemma false_of_cycle_data {G : Type*} [Group G] {W : Type*} [Finite W]
    {Λ : SimpleGraph W} (e : G ≃* Λ.RightAngledArtinGroup)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (M : Subgroup G) (hM_comm : ∀ x ∈ M, ∀ y ∈ M, Commute x y)
    (p : Fin k → G) (hp_mem : ∀ s, p s ∈ M)
    (χ : Fin k → G →* Multiplicative ℤ)
    (hχ_p : ∀ r s : Fin k, (χ r (p s)).toAdd =
      (if s = r + 1 then (1 : ℤ) else 0) - (if s = r then 1 else 0))
    (hsum : ∀ z : G, ∑ r : Fin k, (χ r z).toAdd = 0)
    (hEdge : Fin k → G)
    (hEdge_fwd : ∀ r z, Commute z (hEdge r) → (χ r z).toAdd = 0)
    (hEdge_bwd : ∀ r, ∀ x ∈ M, (χ r x).toAdd = 0 → Commute x (hEdge r)) : False := by
  classical
  have h1_ne : (1 : Fin k) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
  have h2_ne : (1 : Fin k) + 1 ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : 2 < k)] at hv
  let M_Λ : Subgroup Λ.RightAngledArtinGroup := M.map e.toMonoidHom
  have hM_Λ_comm : ∀ x ∈ M_Λ, ∀ y ∈ M_Λ, Commute x y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hM_comm x hx y hy).map e.toMonoidHom
  obtain ⟨h₀, d, u, c, _, hM_eq, hcent⟩ := exists_simultaneous_block_decomp Λ M_Λ hM_Λ_comm
  let z : Fin d → G := fun i ↦ e.symm (h₀ * u i * h₀⁻¹)
  let c' : M →* Multiplicative (Fin d → ℤ) :=
    { toFun := fun x ↦ c ⟨e x.val, Subgroup.mem_map_of_mem e.toMonoidHom x.property⟩
      map_one' := by
        have h1 : (⟨e (1 : M).val, Subgroup.mem_map_of_mem e.toMonoidHom
            (1 : M).property⟩ : M_Λ) = 1 :=
          Subtype.ext (map_one e)
        rw [h1, map_one]
      map_mul' := fun x y ↦ by
        have hmul : (⟨e (x * y).val, Subgroup.mem_map_of_mem e.toMonoidHom
            (x * y).property⟩ : M_Λ) =
            ⟨e x.val, Subgroup.mem_map_of_mem e.toMonoidHom x.property⟩ *
              ⟨e y.val, Subgroup.mem_map_of_mem e.toMonoidHom y.property⟩ :=
                  Subtype.ext (map_mul e x.val y.val)
        rw [hmul, map_mul] }
  have hx_decomp : ∀ x : M, x.val = ((List.finRange d).map fun i ↦ z i ^ (c' x).toAdd i).prod := by
    intro x
    have hxΛ := congrArg (fun t ↦ h₀ * t * h₀⁻¹)
      (hM_eq ⟨e x.val, Subgroup.mem_map_of_mem e.toMonoidHom x.property⟩)
    have hlhs : h₀ * (h₀⁻¹ * e x.val * h₀) * h₀⁻¹ = e x.val := by simp [mul_assoc]
    rw [hlhs] at hxΛ
    have heq : e x.val =
        ((List.finRange d).map fun i ↦ (h₀ * u i * h₀⁻¹) ^ (c' x).toAdd i).prod := by
      rw [hxΛ]
      change (MulAut.conj h₀) ((List.finRange d).map fun i ↦ u i ^ (c' x).toAdd i).prod = _
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ ↦ by simp [map_zpow, MulAut.conj_apply])
    rw [← e.symm_apply_apply x.val, heq, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ by simp [z, map_zpow])
  have hcomm_iff : ∀ (x : M) (w : G),
      Commute x.val w ↔ ∀ i : Fin d, (c' x).toAdd i ≠ 0 → Commute (z i) w := fun x w ↦ by
    have h1 : Commute x.val w ↔ Commute (h₀⁻¹ * e x.val * h₀) (h₀⁻¹ * e w * h₀) :=
      ⟨fun h ↦ by simpa [mul_assoc] using (h.map e.toMonoidHom).conj h₀⁻¹,
       fun h ↦ by
         have h' : Commute (e x.val) (e w) := by simpa [mul_assoc] using h.conj h₀
         simpa using h'.map e.symm.toMonoidHom⟩
    rw [h1, hcent ⟨e x.val, Subgroup.mem_map_of_mem e.toMonoidHom x.property⟩ (h₀⁻¹ * e w * h₀)]
    refine forall_congr' fun i ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by
        have h' : Commute (h₀ * u i * h₀⁻¹) (e w) := by simpa [mul_assoc] using h.conj h₀
        simpa [z] using h'.map e.symm.toMonoidHom,
       fun h ↦ by simpa [z, mul_assoc] using (h.map e.toMonoidHom).conj h₀⁻¹⟩
  have hc'_zero : ∀ i : Fin d, (χ 0 (z i)).toAdd ≠ 0 →
      ∀ s : Fin k, (c' ⟨p s, hp_mem s⟩).toAdd i = 0 := fun i hi ↦ by
    have hex_r2 : ∃ r₂ : Fin k, r₂ ≠ 0 ∧ (χ r₂ (z i)).toAdd ≠ 0 := by
      by_contra h; push Not at h
      have hsum_i := hsum (z i)
      rw [Finset.sum_eq_single 0 (fun r _ hr ↦ h r hr) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
        at hsum_i
      exact hi hsum_i
    obtain ⟨r₂, hr20, hi2⟩ := hex_r2
    have hvanish : ∀ r : Fin k, (χ r (z i)).toAdd ≠ 0 →
        ∀ x : M, (χ r x.val).toAdd = 0 → (c' x).toAdd i = 0 := fun r hir x hχx ↦ by
      by_contra hcx
      exact hir (hEdge_fwd r (z i) ((hcomm_iff x (hEdge r)).mp
          (hEdge_bwd r x.val x.property hχx) i hcx))
    intro s
    by_cases hs1 : s = 0 ∨ s = 1
    · by_cases hs2 : s = r₂ ∨ s = r₂ + 1
      · let t : Fin k := if s = 0 then 1 else 0
        have ht2 : t ≠ r₂ ∧ t ≠ r₂ + 1 := by
          rcases hs1 with rfl | rfl
          · simp only [↓reduceIte, t]
            have hr2 : r₂ + 1 = 0 := (hs2.resolve_left hr20.symm).symm
            exact ⟨fun h ↦ h2_ne ((congrArg (· + (1 : Fin k)) h).trans hr2),
              fun h ↦ h1_ne (by rw [hr2] at h; exact h)⟩
          · simp only [h1_ne, ↓reduceIte, t]
            have hr2 : r₂ = 1 := (hs2.resolve_right fun h ↦
              hr20 (add_right_cancel (h.symm.trans (zero_add 1).symm))).symm
            exact ⟨hr20.symm, fun h ↦ h2_ne ((congrArg (· + (1 : Fin k)) hr2.symm).trans h.symm)⟩
        have hct := hvanish r₂ hi2 ⟨p t, hp_mem t⟩ (by rw [hχ_p]; simp [ht2.1, ht2.2])
        have hχ1_st : (χ 0 (p s * p t)).toAdd = 0 := by
          rw [map_mul, toAdd_mul, hχ_p, hχ_p]
          rcases hs1 with rfl | rfl <;> simp [t, h1_ne, h1_ne.symm]
        have hcst := hvanish 0 hi (⟨p s, hp_mem s⟩ * ⟨p t, hp_mem t⟩) hχ1_st
        rw [map_mul, toAdd_mul, Pi.add_apply, hct, add_zero] at hcst; exact hcst
      · push Not at hs2
        exact hvanish r₂ hi2 ⟨p s, hp_mem s⟩ (by rw [hχ_p]; simp [hs2.1, hs2.2])
    · push Not at hs1
      exact hvanish 0 hi ⟨p s, hp_mem s⟩ (by rw [hχ_p]; simp [hs1.1, hs1.2])
  let x₀ : M := ⟨p 1, hp_mem 1⟩
  have h1 : (χ 0 x₀.val).toAdd = 1 := by rw [show x₀.val = p 1 from rfl, hχ_p]; simp [h1_ne]
  have h0 : (χ 0 x₀.val).toAdd = 0 := by
    rw [hx_decomp x₀, list_prod_toAdd_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (χ 0 (z i)).toAdd = 0
    · simp [hi]
    · simp [x₀, hc'_zero i hi 1]
  omega

end CycleObstructionHelpers

section MainTheorem

/-- **Cycle Obstruction (Necessity in Day--Wade's Theorem)**: if `PSO(A(Γ))` is isomorphic to a
right-angled Artin group `A(Λ)` over a finite simple graph `Λ`, then every support graph
`supportGraph Γ v` is acyclic. -/
theorem isAcyclic_supportGraph_of_raag_equiv {V W : Type*} [Finite W]
    {Γ : SimpleGraph V} {Λ : SimpleGraph W}
    (e : pureSymmetricOuterSubgroup Γ ≃* Λ.RightAngledArtinGroup) (v : V) :
    (supportGraph Γ v).IsAcyclic := by
  intro A₀ p hp
  set k : ℕ := p.length
  have hk : 3 ≤ k := hp.isCircuit.three_le_length
  have : NeZero k := ⟨by omega⟩
  let A : Fin k → (deletedStar Γ v).ConnectedComponent := fun r ↦ p.getVert (r.val + 1)
  have hA_inj : Function.Injective A := fun r₁ r₂ heq ↦ by
    have hnodup := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have hlen : p.support.tail.length = k := by simp [k]
    have hget : ∀ r : Fin k, p.support.tail[r.val]'(by omega) = A r := fun r ↦ by
      rw [List.getElem_tail, ← p.getVert_eq_support_getElem (by omega)]
    have hfin : (⟨r₁.val, by omega⟩ : Fin p.support.tail.length) = ⟨r₂.val, by omega⟩ :=
      hnodup (by dsimp only; rw [hget r₁, hget r₂]; exact heq)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hA_adj : ∀ r : Fin k, (supportGraph Γ v).Adj (A r) (A (r + 1)) := fun r ↦ by
    have hval : (r + 1 : Fin k).val = (r.val + 1) % k := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k)]
    dsimp only [A]; rw [hval]
    by_cases hr : r.val + 1 < k
    · rw [Nat.mod_eq_of_lt hr]; exact p.adj_getVert_succ hr
    · have hrk : r.val + 1 = k := by omega
      rw [hrk, Nat.mod_self, zero_add, p.getVert_length]
      have h0 := p.adj_getVert_succ (by omega : 0 < p.length)
      rwa [p.getVert_zero] at h0
  choose hEdge hEdge_fwd hEdge_bwd using fun r ↦ exists_edge_witness_of_adj hA_inj (hA_adj r)
  exact false_of_cycle_data e hk (cyclePartialConjHom Γ v A).range
    (by rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩; exact (Commute.all c₁ c₂).map _)
    (cyclePGen Γ v A) (fun s ↦ ⟨_, cyclePartialConjHom_single Γ v A s⟩)
    (fun r ↦ conjExpDiff Γ v (A r) (A (r + 1)))
    (fun r s ↦ by
      rw [← cyclePartialConjHom_single Γ v A s, toAdd_conjExpDiff_cyclePartialConjHom hA_inj]
      simp [Pi.single_apply, eq_comm])
    (sum_conjExpDiff_cycle_eq_zero A) hEdge hEdge_fwd hEdge_bwd

end MainTheorem

end PaperLib.RightAngledArtinGroup
