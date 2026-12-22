module

public import PaperLib.GroupTheory.VerbalConciseness.OuterCommutator

import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Unique Bracket Decomposition and Height of Outer Commutator Words

This module proves unique bracket decomposition for outer commutator words in `FreeGroup α`
(`FreeGroup.commutatorElement_inj_of_isOuterCommutatorOn`), uniqueness of the underlying
`Group.OuterCommutatorTree` representing a free-group outer commutator word
(`Group.OuterCommutatorTree.eq_of_toFreeGroupIn_eq`), and well-definedness and basic API for the
height `FreeGroup.ocwHeight` of an outer commutator word.

## Main declarations

* **Bracket uniqueness and tree rigidity**:
  `FreeGroup.commutatorElement_inj_of_isOuterCommutatorOn`,
  `Group.OuterCommutatorTree.eq_of_toFreeGroupIn_eq`,
  `Group.OuterCommutatorTree.height_eq_of_toFreeGroupIn_eq`.
* **Height of free-group outer commutator words**:
  `FreeGroup.ocwHeight`, `FreeGroup.ocwHeight_toFreeGroupIn`, `FreeGroup.ocwHeight_toFreeGroup`,
  `FreeGroup.ocwHeight_of`, `FreeGroup.ocwHeight_comm`,
  `FreeGroup.ocwHeight_eq_zero_of_not_isOuterCommutator`,
  `FreeGroup.ocwHeight_nilpotentWord`, `FreeGroup.ocwHeight_solvableWord`.
* **Height separation witness**:
  `FreeGroup.ocwHeight_witness`.

## References

* Gustavo A. Fernández-Alcober, Matteo Pintonello, *Conciseness on normal subgroups and new
  concise words from outer commutator words*, arXiv:2404.00023 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped commutatorElement

namespace FreeGroup

/-! ### 1. Reduced Words for Disjoint-Support Outer Commutators -/

section ReducedSupport

private theorem isReduced_append_of_getLast_ne_head {α : Type*} :
    ∀ {L M : List (α × Bool)},
      FreeGroup.IsReduced L →
      FreeGroup.IsReduced M →
      (∀ a ∈ L.getLast?, ∀ b ∈ M.head?, a.1 ≠ b.1) →
      FreeGroup.IsReduced (L ++ M)
  | [], _, _, hM, _ => hM
  | [a], [], _, _, _ => by simp [FreeGroup.IsReduced.singleton]
  | [a], b :: M', _, hM, hne => by
    rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
    refine ⟨fun heq ↦ False.elim (hne a (by simp) b (by simp) heq), hM⟩
  | a :: c :: L', M, hL, hM, hne => by
    rw [FreeGroup.isReduced_cons_cons] at hL
    have ih := isReduced_append_of_getLast_ne_head hL.2 hM fun x hx y hy ↦ by
      refine hne x ?_ y hy
      rw [List.getLast?_cons_cons]
      exact hx
    rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons]
    exact ⟨hL.1, ih⟩

private theorem toWord_mul_eq_append {α : Type*} [DecidableEq α] {x y : FreeGroup α}
    (hne : ∀ a ∈ x.toWord.getLast?, ∀ b ∈ y.toWord.head?, a.1 ≠ b.1) :
    (x * y).toWord = x.toWord ++ y.toWord := by
  rw [FreeGroup.toWord_mul]
  exact (isReduced_append_of_getLast_ne_head FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    hne).reduce_eq

private theorem mem_invRev_var {α : Type*} {L : List (α × Bool)} {A : Set α}
    (hL : ∀ p ∈ L, p.1 ∈ A) : ∀ p ∈ FreeGroup.invRev L, p.1 ∈ A := by
  intro p hp
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hL q hq

private theorem invRev_ne_nil {α : Type*} {L : List (α × Bool)} (hL : L ≠ []) :
    FreeGroup.invRev L ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [FreeGroup.invRev_length, List.length_nil, List.length_eq_zero_iff] at hlen
  exact hL hlen

private theorem toWord_commutator_of_disjoint_vars {α : Type*} [DecidableEq α]
    {A B : Set α} {u v : FreeGroup α} (hAB : Disjoint A B)
    (hu_ne : u.toWord ≠ []) (hu_mem : ∀ p ∈ u.toWord, p.1 ∈ A)
    (hv_ne : v.toWord ≠ []) (hv_mem : ∀ p ∈ v.toWord, p.1 ∈ B) :
    ⁅u, v⁆.toWord =
      ((u.toWord ++ v.toWord) ++ FreeGroup.invRev u.toWord) ++ FreeGroup.invRev v.toWord := by
  have hAB_ne : ∀ {a b : α}, a ∈ A → b ∈ B → a ≠ b :=
    fun ha hb heq ↦ Set.disjoint_left.mp hAB ha (heq ▸ hb)
  have hBA_ne : ∀ {a b : α}, a ∈ B → b ∈ A → a ≠ b :=
    fun ha hb heq ↦ Set.disjoint_left.mp hAB (heq ▸ hb) ha
  have huv : (u * v).toWord = u.toWord ++ v.toWord :=
    toWord_mul_eq_append fun a ha b hb ↦
      hAB_ne (hu_mem a (List.mem_of_mem_getLast? ha)) (hv_mem b (List.mem_of_mem_head? hb))
  have huinv_mem : ∀ p ∈ (u⁻¹).toWord, p.1 ∈ A := by
    rw [FreeGroup.toWord_inv]
    exact mem_invRev_var hu_mem
  have hvinv_mem : ∀ p ∈ (v⁻¹).toWord, p.1 ∈ B := by
    rw [FreeGroup.toWord_inv]
    exact mem_invRev_var hv_mem
  have huv_uinv : (u * v * u⁻¹).toWord = (u.toWord ++ v.toWord) ++ FreeGroup.invRev u.toWord := by
    have h := toWord_mul_eq_append (x := u * v) (y := u⁻¹) fun a ha b hb ↦ by
      rw [huv, List.getLast?_append_of_ne_nil u.toWord hv_ne] at ha
      exact hBA_ne (hv_mem a (List.mem_of_mem_getLast? ha))
        (huinv_mem b (List.mem_of_mem_head? hb))
    rwa [huv, FreeGroup.toWord_inv] at h
  have hfull : (u * v * u⁻¹ * v⁻¹).toWord =
      ((u.toWord ++ v.toWord) ++ FreeGroup.invRev u.toWord) ++ FreeGroup.invRev v.toWord := by
    have h := toWord_mul_eq_append (x := u * v * u⁻¹) (y := v⁻¹) fun a ha b hb ↦ by
      rw [huv_uinv, List.getLast?_append_of_ne_nil _ (invRev_ne_nil hu_ne)] at ha
      have ha_mem : a.1 ∈ A := mem_invRev_var hu_mem a (List.mem_of_mem_getLast? ha)
      have hb_mem : b.1 ∈ B := hvinv_mem b (List.mem_of_mem_head? hb)
      exact hAB_ne ha_mem hb_mem
    rwa [huv_uinv, FreeGroup.toWord_inv] at h
  rw [commutatorElement_def]
  exact hfull

private theorem toWord_properties_of_isOuterCommutatorOn {α : Type*} [DecidableEq α] :
    ∀ {A : Set α} {w : FreeGroup α}, IsOuterCommutatorOn A w →
      w.toWord ≠ [] ∧ ∀ p ∈ w.toWord, p.1 ∈ A
  | _, _, .of a => by
    refine ⟨by simp, fun p hp ↦ ?_⟩
    simp only [FreeGroup.toWord_of, List.mem_singleton] at hp
    rw [hp]
    exact Set.mem_singleton a
  | _, _, .comm (A := A) (B := B) (u := u) (v := v) hAB hu hv => by
    obtain ⟨hu_ne, hu_mem⟩ := toWord_properties_of_isOuterCommutatorOn hu
    obtain ⟨hv_ne, hv_mem⟩ := toWord_properties_of_isOuterCommutatorOn hv
    have hcomm := toWord_commutator_of_disjoint_vars hAB hu_ne hu_mem hv_ne hv_mem
    refine ⟨?_, fun p hp ↦ ?_⟩
    · rw [hcomm]
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at hlen
      have hu_pos : 0 < u.toWord.length := List.length_pos_of_ne_nil hu_ne
      omega
    · rw [hcomm] at hp
      simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact Or.inl (hu_mem p hp)
      · exact Or.inr (hv_mem p hp)
      · exact Or.inl (mem_invRev_var hu_mem p hp)
      · exact Or.inr (mem_invRev_var hv_mem p hp)

private theorem toWord_commutatorElement_of_isOuterCommutatorOn {α : Type*} [DecidableEq α]
    {A B : Set α} {u v : FreeGroup α} (hAB : Disjoint A B)
    (hu : IsOuterCommutatorOn A u) (hv : IsOuterCommutatorOn B v) :
    ⁅u, v⁆.toWord =
      (u.toWord ++ v.toWord) ++ (FreeGroup.invRev u.toWord ++ FreeGroup.invRev v.toWord) := by
  obtain ⟨hu_ne, hu_mem⟩ := toWord_properties_of_isOuterCommutatorOn hu
  obtain ⟨hv_ne, hv_mem⟩ := toWord_properties_of_isOuterCommutatorOn hv
  rw [toWord_commutator_of_disjoint_vars hAB hu_ne hu_mem hv_ne hv_mem, List.append_assoc]

end ReducedSupport

/-! ### 2. Unique Bracket Decomposition and Tree Rigidity -/

section UniqueBracket

private theorem append_eq_append_disjoint_aux {α : Type*}
    {U₁ V₁ U₂ V₂ : List (α × Bool)} {A₂ B₂ : Set α}
    (hUV : U₁ ++ V₁ = U₂ ++ V₂) (hVU : V₁ ++ U₁ = V₂ ++ U₂)
    (hle : U₁.length ≤ U₂.length) (hV₂_ne : V₂ ≠ [])
    (hU₂_mem : ∀ p ∈ U₂, p.1 ∈ A₂) (hV₂_mem : ∀ p ∈ V₂, p.1 ∈ B₂)
    (hAB₂ : Disjoint A₂ B₂) : U₁ = U₂ ∧ V₁ = V₂ := by
  rcases List.append_eq_append_iff.mp hUV with ⟨P, hU₂, hV₁⟩ | ⟨Q, hU₁, hV₂⟩
  · by_cases hP : P = []
    · subst hP
      simp [hU₂, hV₁]
    · exfalso
      have hcomm : P ++ (V₂ ++ U₁) = V₂ ++ (U₁ ++ P) := by
        simpa [hV₁, hU₂, List.append_assoc] using hVU
      have hhead := congrArg List.head? hcomm
      rw [List.head?_append_of_ne_nil P hP, List.head?_append_of_ne_nil V₂ hV₂_ne] at hhead
      cases hPeq : P with
      | nil => exact hP hPeq
      | cons p P' =>
        have hpP : P.head? = some p := by simp [hPeq]
        have hpV₂ : V₂.head? = some p := hhead.symm.trans hpP
        have hmP : p ∈ P := List.mem_of_mem_head? hpP
        have hmV₂ : p ∈ V₂ := List.mem_of_mem_head? hpV₂
        have hmU₂ : p ∈ U₂ := hU₂ ▸ List.mem_append_right U₁ hmP
        exact Set.disjoint_left.mp hAB₂ (hU₂_mem p hmU₂) (hV₂_mem p hmV₂)
  · have hlen := congrArg List.length hU₁
    rw [List.length_append] at hlen
    have hQ : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hQ
    simp [hU₁, hV₂]

/-- Unique bracket decomposition for outer commutator words: if `⁅u₁, v₁⁆ = ⁅u₂, v₂⁆` where
`uᵢ, vᵢ` are outer commutator words on disjoint variable sets, then `u₁ = u₂` and `v₁ = v₂`. -/
theorem commutatorElement_inj_of_isOuterCommutatorOn {α : Type*}
    {A₁ B₁ A₂ B₂ : Set α} {u₁ v₁ u₂ v₂ : FreeGroup α}
    (h₁ : Disjoint A₁ B₁) (hu₁ : IsOuterCommutatorOn A₁ u₁) (hv₁ : IsOuterCommutatorOn B₁ v₁)
    (h₂ : Disjoint A₂ B₂) (hu₂ : IsOuterCommutatorOn A₂ u₂) (hv₂ : IsOuterCommutatorOn B₂ v₂)
    (heq : ⁅u₁, v₁⁆ = ⁅u₂, v₂⁆) : u₁ = u₂ ∧ v₁ = v₂ := by
  classical
  have hword : ⁅u₁, v₁⁆.toWord = ⁅u₂, v₂⁆.toWord := congrArg FreeGroup.toWord heq
  rw [toWord_commutatorElement_of_isOuterCommutatorOn h₁ hu₁ hv₁,
    toWord_commutatorElement_of_isOuterCommutatorOn h₂ hu₂ hv₂] at hword
  have hlen_full := congrArg List.length hword
  simp only [List.length_append, FreeGroup.invRev_length] at hlen_full
  have htail_len :
      (FreeGroup.invRev u₁.toWord ++ FreeGroup.invRev v₁.toWord).length =
        (FreeGroup.invRev u₂.toWord ++ FreeGroup.invRev v₂.toWord).length := by
    simp only [List.length_append, FreeGroup.invRev_length]
    omega
  obtain ⟨hUV, hinv⟩ := List.append_inj' hword htail_len
  rw [← FreeGroup.invRev_append, ← FreeGroup.invRev_append] at hinv
  have hVU : v₁.toWord ++ u₁.toWord = v₂.toWord ++ u₂.toWord :=
    FreeGroup.invRev_injective hinv
  obtain ⟨hu₁_ne, hu₁_mem⟩ := toWord_properties_of_isOuterCommutatorOn hu₁
  obtain ⟨hv₁_ne, hv₁_mem⟩ := toWord_properties_of_isOuterCommutatorOn hv₁
  obtain ⟨hu₂_ne, hu₂_mem⟩ := toWord_properties_of_isOuterCommutatorOn hu₂
  obtain ⟨hv₂_ne, hv₂_mem⟩ := toWord_properties_of_isOuterCommutatorOn hv₂
  have hwords : u₁.toWord = u₂.toWord ∧ v₁.toWord = v₂.toWord := by
    rcases le_total u₁.toWord.length u₂.toWord.length with hle | hle
    · exact append_eq_append_disjoint_aux hUV hVU hle hv₂_ne hu₂_mem hv₂_mem h₂
    · have hswap := append_eq_append_disjoint_aux hUV.symm hVU.symm hle hv₁_ne hu₁_mem hv₁_mem h₁
      exact ⟨hswap.1.symm, hswap.2.symm⟩
  exact ⟨FreeGroup.toWord_inj.mp hwords.1, FreeGroup.toWord_inj.mp hwords.2⟩

end UniqueBracket

end FreeGroup

namespace Group

namespace OuterCommutatorTree

private def leftEmbedding {α : Type*} (l r : OuterCommutatorTree)
    (ι : Fin (arity (.comm l r)) ↪ α) : Fin l.arity ↪ α :=
  ⟨fun j ↦ ι (Fin.castAdd r.arity j), fun _ _ h ↦ Fin.castAdd_injective _ _ (ι.injective h)⟩

private def rightEmbedding {α : Type*} (l r : OuterCommutatorTree)
    (ι : Fin (arity (.comm l r)) ↪ α) : Fin r.arity ↪ α :=
  ⟨fun k ↦ ι (Fin.natAdd l.arity k), fun _ _ h ↦ Fin.natAdd_injective _ _ (ι.injective h)⟩

private theorem disjoint_leftEmbedding_rightEmbedding {α : Type*} (l r : OuterCommutatorTree)
    (ι : Fin (arity (.comm l r)) ↪ α) :
    Disjoint (Set.range (leftEmbedding l r ι)) (Set.range (rightEmbedding l r ι)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
  have hinj := congrArg Fin.val (ι.injective hk)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hinj
  omega

/-- If two outer commutator trees embed as the same element of `FreeGroup α` along injective
variable maps, then the trees are equal. -/
theorem eq_of_toFreeGroupIn_eq {α : Type*} :
    ∀ {t₁ t₂ : OuterCommutatorTree} {ι₁ : Fin t₁.arity ↪ α} {ι₂ : Fin t₂.arity ↪ α},
      t₁.toFreeGroupIn ι₁ = t₂.toFreeGroupIn ι₂ → t₁ = t₂
  | .leaf, .leaf, _, _, _ => rfl
  | .leaf, .comm l r, ι₁, ι₂, heq => by
    exfalso
    classical
    rw [toFreeGroupIn_leaf, toFreeGroupIn_comm] at heq
    have hword := congrArg FreeGroup.toWord heq
    have hu := FreeGroup.isOuterCommutatorOn_toFreeGroupIn l (leftEmbedding l r ι₂)
    have hv := FreeGroup.isOuterCommutatorOn_toFreeGroupIn r (rightEmbedding l r ι₂)
    have hdisj := disjoint_leftEmbedding_rightEmbedding l r ι₂
    change [(ι₁ 0, true)] =
      ⁅l.toFreeGroupIn (leftEmbedding l r ι₂),
        r.toFreeGroupIn (rightEmbedding l r ι₂)⁆.toWord at hword
    rw [FreeGroup.toWord_commutatorElement_of_isOuterCommutatorOn hdisj hu hv] at hword
    have hlen := congrArg List.length hword
    simp only [List.length_singleton, List.length_append, FreeGroup.invRev_length] at hlen
    omega
  | .comm l r, .leaf, ι₁, ι₂, heq => by
    exfalso
    classical
    rw [toFreeGroupIn_leaf, toFreeGroupIn_comm] at heq
    have hword := congrArg FreeGroup.toWord heq
    have hu := FreeGroup.isOuterCommutatorOn_toFreeGroupIn l (leftEmbedding l r ι₁)
    have hv := FreeGroup.isOuterCommutatorOn_toFreeGroupIn r (rightEmbedding l r ι₁)
    have hdisj := disjoint_leftEmbedding_rightEmbedding l r ι₁
    change ⁅l.toFreeGroupIn (leftEmbedding l r ι₁),
      r.toFreeGroupIn (rightEmbedding l r ι₁)⁆.toWord = [(ι₂ 0, true)] at hword
    rw [FreeGroup.toWord_commutatorElement_of_isOuterCommutatorOn hdisj hu hv] at hword
    have hlen := congrArg List.length hword
    simp only [List.length_singleton, List.length_append, FreeGroup.invRev_length] at hlen
    omega
  | .comm l₁ r₁, .comm l₂ r₂, ι₁, ι₂, heq => by
    rw [toFreeGroupIn_comm, toFreeGroupIn_comm] at heq
    have hu₁ := FreeGroup.isOuterCommutatorOn_toFreeGroupIn l₁ (leftEmbedding l₁ r₁ ι₁)
    have hv₁ := FreeGroup.isOuterCommutatorOn_toFreeGroupIn r₁ (rightEmbedding l₁ r₁ ι₁)
    have hu₂ := FreeGroup.isOuterCommutatorOn_toFreeGroupIn l₂ (leftEmbedding l₂ r₂ ι₂)
    have hv₂ := FreeGroup.isOuterCommutatorOn_toFreeGroupIn r₂ (rightEmbedding l₂ r₂ ι₂)
    have hdisj₁ := disjoint_leftEmbedding_rightEmbedding l₁ r₁ ι₁
    have hdisj₂ := disjoint_leftEmbedding_rightEmbedding l₂ r₂ ι₂
    obtain ⟨hl, hr⟩ := FreeGroup.commutatorElement_inj_of_isOuterCommutatorOn
      hdisj₁ hu₁ hv₁ hdisj₂ hu₂ hv₂ heq
    have hl_eq : l₁ = l₂ := eq_of_toFreeGroupIn_eq hl
    have hr_eq : r₁ = r₂ := eq_of_toFreeGroupIn_eq hr
    rw [hl_eq, hr_eq]

/-- Any two outer commutator trees representing the same element of `FreeGroup α` along injective
variable maps have the same height. -/
theorem height_eq_of_toFreeGroupIn_eq {α : Type*} {t₁ t₂ : OuterCommutatorTree}
    {ι₁ : Fin t₁.arity ↪ α} {ι₂ : Fin t₂.arity ↪ α}
    (h : t₁.toFreeGroupIn ι₁ = t₂.toFreeGroupIn ι₂) : t₁.height = t₂.height :=
  congrArg height (eq_of_toFreeGroupIn_eq h)

end OuterCommutatorTree

end Group

/-! ### 3. Well-Defined Height on `FreeGroup` -/

namespace FreeGroup

open Group

/-- The height `ocwHeight w` of an outer commutator word `w : FreeGroup α` (totalized to `0` when
`w` is not an outer commutator word). -/
@[expose] noncomputable def ocwHeight {α : Type*} (w : FreeGroup α) : ℕ := by
  classical
  exact if h : ∃ A : Set α, IsOuterCommutatorOn A w then
    (exists_outerCommutatorTree_of_isOuterCommutatorOn h.choose_spec).choose.height
  else 0

/-- For any outer commutator tree `t` and injective embedding `ι : Fin t.arity ↪ α`,
`ocwHeight (t.toFreeGroupIn ι) = t.height`. -/
theorem ocwHeight_toFreeGroupIn {α : Type*} (t : OuterCommutatorTree)
    (ι : Fin t.arity ↪ α) : ocwHeight (t.toFreeGroupIn ι) = t.height := by
  classical
  have hex : ∃ A : Set α, IsOuterCommutatorOn A (t.toFreeGroupIn ι) :=
    ⟨Set.range ι, isOuterCommutatorOn_toFreeGroupIn t ι⟩
  simp only [ocwHeight, hex, ↓reduceDIte]
  let hspec := (exists_outerCommutatorTree_of_isOuterCommutatorOn hex.choose_spec).choose_spec
  obtain ⟨ι', _, hword⟩ := hspec
  exact OuterCommutatorTree.height_eq_of_toFreeGroupIn_eq hword

/-- The height of the canonical tree word `t.toFreeGroup` equals `t.height`. -/
@[simp]
theorem ocwHeight_toFreeGroup (t : OuterCommutatorTree) :
    ocwHeight t.toFreeGroup = t.height := by
  have h := ocwHeight_toFreeGroupIn t (Function.Embedding.refl (Fin t.arity))
  have hword : t.toFreeGroupIn (Function.Embedding.refl (Fin t.arity)) = t.toFreeGroup := by
    have hhom : FreeGroup.lift (FreeGroup.of ∘ ⇑(Function.Embedding.refl (Fin t.arity))) =
        MonoidHom.id (FreeGroup (Fin t.arity)) := by
      ext i
      simp
    exact DFunLike.congr_fun hhom t.toFreeGroup
  rwa [hword] at h

/-- Single generators have height `0`. -/
@[simp]
theorem ocwHeight_of {α : Type*} (a : α) : ocwHeight (FreeGroup.of a) = 0 := by
  let ι : Fin OuterCommutatorTree.leaf.arity ↪ α :=
    ⟨fun _ ↦ a, fun i j _ ↦ Fin.ext (by
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega)⟩
  have hword : OuterCommutatorTree.leaf.toFreeGroupIn ι = FreeGroup.of a := by
    rw [OuterCommutatorTree.toFreeGroupIn_leaf]
    rfl
  rw [← hword, ocwHeight_toFreeGroupIn, OuterCommutatorTree.height_leaf]

/-- The height of a disjoint-support commutator `[u, v]` of outer commutator words is
`1 + max (ocwHeight u) (ocwHeight v)`. -/
theorem ocwHeight_comm {α : Type*} {A B : Set α} {u v : FreeGroup α}
    (hAB : Disjoint A B) (hu : IsOuterCommutatorOn A u) (hv : IsOuterCommutatorOn B v) :
    ocwHeight ⁅u, v⁆ = 1 + max (ocwHeight u) (ocwHeight v) := by
  obtain ⟨tl, ιl, hAl, hwl⟩ := exists_outerCommutatorTree_of_isOuterCommutatorOn hu
  obtain ⟨tr, ιr, hBr, hwr⟩ := exists_outerCommutatorTree_of_isOuterCommutatorOn hv
  let ι : Fin (OuterCommutatorTree.comm tl tr).arity ↪ α :=
    ⟨Fin.addCases ιl ιr, fun i j hij ↦ by
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ hij' ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ hij' ↦ ?_) j) i hij
      · simp only [Fin.addCases_left] at hij'
        exact congrArg (Fin.castAdd tr.arity) (ιl.injective hij')
      · exfalso
        simp only [Fin.addCases_left, Fin.addCases_right] at hij'
        have ha : ιl i₁ ∈ A := by rw [← hAl]; exact ⟨i₁, rfl⟩
        have hb : ιl i₁ ∈ B := by rw [← hBr]; exact ⟨j₂, hij'.symm⟩
        exact Set.disjoint_left.mp hAB ha hb
      · exfalso
        simp only [Fin.addCases_right, Fin.addCases_left] at hij'
        have ha : ιr i₂ ∈ A := by rw [← hAl]; exact ⟨j₁, hij'.symm⟩
        have hb : ιr i₂ ∈ B := by rw [← hBr]; exact ⟨i₂, rfl⟩
        exact Set.disjoint_left.mp hAB ha hb
      · simp only [Fin.addCases_right] at hij'
        exact congrArg (Fin.natAdd tl.arity) (ιr.injective hij')⟩
  have hcomm_word : (OuterCommutatorTree.comm tl tr).toFreeGroupIn ι = ⁅u, v⁆ := by
    rw [OuterCommutatorTree.toFreeGroupIn_comm]
    congr 1
    · rw [← hwl]
      congr 1
      ext j
      change Fin.addCases ιl ιr (Fin.castAdd tr.arity j) = ιl j
      exact Fin.addCases_left j
    · rw [← hwr]
      congr 1
      ext k
      change Fin.addCases ιl ιr (Fin.natAdd tl.arity k) = ιr k
      exact Fin.addCases_right k
  rw [← hcomm_word, ← hwl, ← hwr,
    ocwHeight_toFreeGroupIn (.comm tl tr) ι,
    ocwHeight_toFreeGroupIn tl ιl,
    ocwHeight_toFreeGroupIn tr ιr,
    OuterCommutatorTree.height_comm]

/-- If `w` is not an outer commutator word on any variable set, then `ocwHeight w = 0`. -/
theorem ocwHeight_eq_zero_of_not_isOuterCommutator {α : Type*} {w : FreeGroup α}
    (hw : ¬ ∃ A : Set α, IsOuterCommutatorOn A w) : ocwHeight w = 0 := by
  classical
  simp [ocwHeight, hw]

/-- `FreeGroup.nilpotentWord c` has outer commutator height `c`. -/
@[simp]
theorem ocwHeight_nilpotentWord (c : ℕ) : ocwHeight (nilpotentWord c) = c := by
  let e : Fin (OuterCommutatorTree.nilpotentTree c).arity ↪ Fin (c + 1) :=
    (finCongr (OuterCommutatorTree.arity_nilpotentTree c)).toEmbedding
  have hword : (OuterCommutatorTree.nilpotentTree c).toFreeGroupIn e = nilpotentWord c :=
    OuterCommutatorTree.toFreeGroupIn_nilpotentTree c
  rw [← hword, ocwHeight_toFreeGroupIn, OuterCommutatorTree.height_nilpotentTree]

/-- `FreeGroup.solvableWord d` has outer commutator height `d`. -/
@[simp]
theorem ocwHeight_solvableWord (d : ℕ) : ocwHeight (solvableWord d) = d := by
  let e : Fin (OuterCommutatorTree.solvableTree d).arity ↪ Fin (2 ^ d) :=
    (finCongr (OuterCommutatorTree.arity_solvableTree d)).toEmbedding
  have hword : (OuterCommutatorTree.solvableTree d).toFreeGroupIn e = solvableWord d :=
    OuterCommutatorTree.toFreeGroupIn_solvableTree d
  rw [← hword, ocwHeight_toFreeGroupIn, OuterCommutatorTree.height_solvableTree]

/-! ### 4. Height Separation Witness -/

/-- Concrete height separation witness in `FreeGroup (Fin 4)`: `solvableWord 2` has height `2`
while `nilpotentWord 3` has height `3`, distinguishing them as free-group words. -/
theorem ocwHeight_witness :
    ocwHeight (solvableWord 2) = 2 ∧
      ocwHeight (nilpotentWord 3) = 3 ∧
      (solvableWord 2 : FreeGroup (Fin 4)) ≠ (nilpotentWord 3 : FreeGroup (Fin (3 + 1))) := by
  refine ⟨ocwHeight_solvableWord 2, ocwHeight_nilpotentWord 3, fun h ↦ ?_⟩
  have hh := congrArg ocwHeight h
  rw [ocwHeight_solvableWord, ocwHeight_nilpotentWord] at hh
  omega

end FreeGroup

end
