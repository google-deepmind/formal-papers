module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelWellOrder

/-!
# Gödel Pairing, Regularity of Successor Cardinals, and Countable Closure in Transitive ZFC Models

Cardinal arithmetic and regularity (under standard Lean axioms) inside arbitrary transitive
$\mathrm{ZF}$- and $\mathrm{ZFC}$-model classes `M : ZFClass.{u}`:

1. **Limit cardinals and Gödel pairing**: `IsZFModel.stSuccLimit_of_isInnerModelCardinal`,
   `IsZFModel.exists_godelPairing` (bijection `κ ≃ κ × κ` in `M` with `β ≤ α` and `γ ≤ α`),
   and `IsZFModel.stExst_isZFInjection_prod_self`.
2. **Regularity of successor cardinals and countable-union closure**:
   `IsZFModel.bdd_of_isInnerModelRegularCardinal`,
   `IsZFCModel.stInnerModelRegCardinal_innerModelOrdSuccCard`,
   `IsZFCModel.stInnerModelRegCardinal_modelOmegaOneCard`,
   `IsZFCModel.isModelCountable_sUnion`, and `IsZFCModel.isModelCountable_union`.

## Main declarations

- `ZFClass.IsZFModel.stSuccLimit_of_isInnerModelCardinal`, `ZFClass.IsZFModel.exists_godelPairing`,
  `ZFClass.IsZFModel.stExst_isZFInjection_prod_self`.
- `ZFClass.IsZFModel.bdd_of_isInnerModelRegularCardinal`,
  `ZFClass.IsZFCModel.stInnerModelRegCardinal_innerModelOrdSuccCard`,
  `ZFClass.IsZFCModel.stInnerModelRegCardinal_modelOmegaOneCard`,
  `ZFClass.IsZFCModel.isModelCountable_sUnion`, `ZFClass.IsZFCModel.isModelCountable_union`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

section CardinalCore

variable {M : ZFClass.{u}}

/-! ### 4. Limit Cardinals and Gödel Pairing -/

/-- Every infinite `M`-cardinal inside a transitive `ZF`-model class `M` is a limit ordinal. -/
theorem IsZFModel.stSuccLimit_of_isInnerModelCardinal (hZF : M.IsZFModel) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) : Order.IsSuccLimit κ := by
  refine ⟨fun h0 ↦ (Ordinal.omega0_pos.trans_le hω).ne' (isMin_iff_eq_bot.mp h0), fun γ hγ ↦ ?_⟩
  have hκEq : κ = γ + 1 := by rw [← hγ.succ_eq, Order.succ_eq_add_one]
  have hωγ : Ordinal.omega0 ≤ γ := by
    by_contra hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hlt)
    exact (Ordinal.lt_omega0.mpr ⟨n + 1, by push_cast; rfl⟩).not_ge (hκEq ▸ hω)
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hγM : γ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle (hκEq ▸ le_of_lt (lt_add_one γ)) hκ.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  let f := (κ.toZFSet.prod γ.toZFSet).sep (fun p ↦ p = ZFSet.pair γ.toZFSet ∅ ∨
    (∃ u : M, u.val ∈ Ordinal.omega0.toZFSet ∧ ∃ s : M, s.val = insert u.val u.val ∧
      p = ZFSet.pair u.val s.val) ∨
    (∃ u : M, u.val ∈ γ.toZFSet ∧ u.val ∉ Ordinal.omega0.toZFSet ∧ p = ZFSet.pair u.val u.val))
  have hfM : f ∈ M := (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact or_congr_left (by simp [Subtype.ext_iff])) <|
    ((StDef.of_const_eq 0 ⟨_, hrud.pair_mem hγM hrud.empty_mem⟩).or <|
      (StDef.ex ((StDef.of_mem_const 0 ⟨_, hωM⟩).and
        (StDef.ex (((isDef_isInsert htr).relabel ![1, 1, 0]).and
          ((isDef_isPair htr).relabel ![1, 0, 2]))))).or <|
      StDef.ex ((StDef.of_mem_const 0 ⟨_, hγM⟩).and
        ((StDef.of_mem_const 0 ⟨_, hωM⟩).not.and
          ((isDef_isPair htr).relabel ![0, 0, 1]))))).sep_mem htr
      hZF.satisfiesComprehension (hrud.prod_mem hκ.1 hγM)
  have hsucc_om : ∀ u ∈ Ordinal.omega0.toZFSet, insert u u ∈ Ordinal.omega0.toZFSet :=
    fun u hu ↦ let ⟨_, hn, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hu
      let ⟨k, hk⟩ := Ordinal.lt_omega0.mp hn
      hEq ▸ hk ▸ (Ordinal.toZFSet_add_one _).symm ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.lt_omega0.mpr ⟨k + 1, by push_cast; rfl⟩)
  have h0om : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have hom_sub : ∀ {u}, u ∈ Ordinal.omega0.toZFSet → u ∈ γ.toZFSet := fun hu ↦
    let ⟨m, hm, e⟩ := Ordinal.mem_toZFSet_iff.mp hu
    e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hm.trans_le hωγ)
  have hγnOm : γ.toZFSet ∉ Ordinal.omega0.toZFSet := fun h ↦
    (Ordinal.toZFSet_mem_toZFSet_iff.mp h).not_ge hωγ
  have hfMem : ∀ a b, ZFSet.pair a b ∈ f ↔ (a = γ.toZFSet ∧ b = ∅) ∨
      (a ∈ Ordinal.omega0.toZFSet ∧ b = insert a a) ∨
      (a ∈ γ.toZFSet ∧ a ∉ Ordinal.omega0.toZFSet ∧ b = a) := fun a b ↦ by
    simp only [f, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | ⟨u, hu, _, hs, h⟩ | ⟨u, hu, hno, h⟩
      · exact Or.inl (ZFSet.pair_injective h)
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h; exact Or.inr (Or.inl ⟨hu, hs⟩)
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h; exact Or.inr (Or.inr ⟨hu, hno, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, hno, rfl⟩
      · exact ⟨⟨hκEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one γ), hom_sub h0om⟩,
          Or.inl rfl⟩
      · have huM := htr.mem_of_mem hωM hu
        exact ⟨⟨hκEq ▸ Ordinal.toZFSet_add_one γ ▸ ZFSet.mem_insert_of_mem _ (hom_sub hu),
          hom_sub (hsucc_om a hu)⟩, Or.inr (Or.inl ⟨⟨a, huM⟩, hu, ⟨_, hrud.insert_mem huM huM⟩,
          rfl, rfl⟩)⟩
      · exact ⟨⟨hκEq ▸ Ordinal.toZFSet_add_one γ ▸ ZFSet.mem_insert_of_mem _ hu, hu⟩,
          Or.inr (Or.inr ⟨⟨b, htr.mem_of_mem hγM hu⟩, hu, hno, rfl⟩)⟩
  refine hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hκ (hκEq ▸ lt_add_one γ)
    ⟨f, hfM, ⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun x hx ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
  · rcases (by simpa [hκEq, Ordinal.toZFSet_add_one] using hx :
      x = γ.toZFSet ∨ x ∈ γ.toZFSet) with rfl | hxγ
    · exact ⟨∅, (hfMem _ _).mpr (Or.inl ⟨rfl, rfl⟩), fun _ hy ↦
        (hfMem _ _).mp hy |>.elim (·.2) (·.elim (fun h ↦ (hγnOm h.1).elim)
          fun h ↦ (ZFSet.mem_irrefl _ h.1).elim)⟩
    · by_cases hxo : x ∈ Ordinal.omega0.toZFSet
      · exact ⟨insert x x, (hfMem _ _).mpr (Or.inr (Or.inl ⟨hxo, rfl⟩)), fun _ hy ↦
          (hfMem _ _).mp hy |>.elim (fun h ↦ (hγnOm (h.1 ▸ hxo)).elim)
            (·.elim (·.2) fun h ↦ (h.2.1 hxo).elim)⟩
      · exact ⟨x, (hfMem _ _).mpr (Or.inr (Or.inr ⟨hxγ, hxo, rfl⟩)), fun _ hy ↦
          (hfMem _ _).mp hy |>.elim (fun h ↦ (ZFSet.mem_irrefl _ (h.1 ▸ hxγ)).elim)
            (·.elim (fun h ↦ (hxo h.1).elim) (·.2.2))⟩
  · have hne0 : ∀ u : ZFSet.{u}, insert u u ≠ ∅ := fun u h ↦
      ZFSet.notMem_empty u (h ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl))
    have hinj : ∀ u₁ u₂ : ZFSet.{u}, u₁.IsOrdinal → u₂.IsOrdinal →
        insert u₁ u₁ = insert u₂ u₂ → u₁ = u₂ := fun u₁ u₂ ho₁ ho₂ h ↦ by
      rw [← ho₁.toZFSet_rank_eq, ← ho₂.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one,
        ← Ordinal.toZFSet_add_one] at h
      rw [← ho₁.toZFSet_rank_eq, ← ho₂.toZFSet_rank_eq]
      exact congrArg Ordinal.toZFSet (Order.succ_injective
        (by simpa [Order.succ_eq_add_one] using Ordinal.toZFSet_injective h))
    rcases (hfMem _ _).mp h1 with ⟨rfl, rfl⟩ | ⟨hu₁, rfl⟩ | ⟨_, hno₁, rfl⟩ <;>
    rcases (hfMem _ _).mp h2 with ⟨rfl, h⟩ | ⟨hu₂, h⟩ | ⟨_, hno₂, h⟩
    · rfl
    · exact (hne0 _ h.symm).elim
    · exact (hno₂ (h ▸ h0om)).elim
    · exact (hne0 _ h).elim
    · exact hinj _ _ ((ZFSet.isOrdinal_toZFSet _).mem hu₁)
        ((ZFSet.isOrdinal_toZFSet _).mem hu₂) h
    · exact (hno₂ (h ▸ hsucc_om _ hu₁)).elim
    · exact (hno₁ (h.symm ▸ h0om)).elim
    · exact (hno₁ (h.symm ▸ hsucc_om _ hu₂)).elim
    · exact h

/-- **Internal Gödel Pairing Bijection**: for every infinite `M`-cardinal `κ` in a transitive
`ZF`-model class `M`, there exists a bijection `e : κ.toZFSet ≃ κ.toZFSet × κ.toZFSet` in `M`
such that `e(α) = (β, γ)` implies `β ≤ α ∧ γ ≤ α`. -/
theorem IsZFModel.exists_godelPairing (hZF : M.IsZFModel) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    ∃ e ∈ M, ZFSet.IsZFBijection κ.toZFSet (κ.toZFSet.prod κ.toZFSet) e ∧
      ∀ α β γ : Ordinal.{u}, α < κ →
        ZFSet.pair α.toZFSet (ZFSet.pair β.toZFSet γ.toZFSet) ∈ e → β ≤ α ∧ γ ≤ α := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
    let P := κ.toZFSet.prod κ.toZFSet
    have hPM : P ∈ M := hrud.prod_mem hκ.1 hκ.1
    let mlt : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a₁ b₁ a₂ b₂ ↦
      (a₁ ∈ a₂ ∨ a₁ ∈ b₂) ∧ (b₁ ∈ a₂ ∨ b₁ ∈ b₂)
    let glt : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a₁ b₁ a₂ b₂ ↦
      mlt a₁ b₁ a₂ b₂ ∨ (¬ mlt a₁ b₁ a₂ b₂ ∧ ¬ mlt a₂ b₂ a₁ b₁ ∧ (a₁ ∈ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ b₂)))
    have hkp : M.StDef 5 (fun xs ↦ (xs 4).val = ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val)
        (ZFSet.pair (xs 2).val (xs 3).val)) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).property (xs 1).property⟩,
            ⟨_, hrud.pair_mem (xs 2).property (xs 3).property⟩, rfl, rfl, h⟩,
          fun ⟨_, _, h1, h2, h3⟩ ↦ by rw [h3, h1, h2]⟩) <|
      StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![2, 3, 1]).and
        (((isDef_isPair htr).relabel ![4, 5, 0]).and ((isDef_isPair htr).relabel ![1, 0, 6]))))
    let R := (P.prod P).sep (fun q ↦ ∃ a₁ b₁ a₂ b₂ : M, a₁.val ∈ κ.toZFSet ∧ b₁.val ∈ κ.toZFSet ∧
      a₂.val ∈ κ.toZFSet ∧ b₂.val ∈ κ.toZFSet ∧
      q = ZFSet.pair (ZFSet.pair a₁.val b₁.val) (ZFSet.pair a₂.val b₂.val) ∧
          glt a₁.val b₁.val a₂.val b₂.val)
    have hRM : R ∈ M := by
      have hmlt : M.StDef 4 (fun xs ↦ mlt (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
        ((StDef.of_mem 0 2).or (StDef.of_mem 0 3)).and ((StDef.of_mem 1 2).or (StDef.of_mem 1 3))
      have hglt : M.StDef 4 (fun xs ↦ glt (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
        StDef.congr (fun xs ↦ by simp [glt, Function.comp_apply, Subtype.ext_iff]) <|
        hmlt.or (hmlt.not.and ((hmlt.relabel ![2, 3, 0, 1]).not.and
          ((StDef.of_mem 0 2).or ((StDef.of_eq 0 2).and (StDef.of_mem 1 3)))))
      exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
        StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
          (StDef.of_mem_const 3 ⟨_, hκ.1⟩).and <| (StDef.of_mem_const 2 ⟨_, hκ.1⟩).and <|
          (StDef.of_mem_const 1 ⟨_, hκ.1⟩).and <| (StDef.of_mem_const 0 ⟨_, hκ.1⟩).and <|
          (hkp.relabel ![3, 2, 1, 0, 4]).and (hglt.relabel ![3, 2, 1, 0]))))).sep_mem htr
        hZF.satisfiesComprehension (hrud.prod_mem hPM hPM)
    classical
    let key : ZFSet.{u} → Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} := fun p ↦
      if h : ∃ a b, p = ZFSet.pair a b then
        toLex (max (Classical.choose h).rank (Classical.choose (Classical.choose_spec h)).rank,
          toLex ((Classical.choose h).rank, (Classical.choose (Classical.choose_spec h)).rank))
      else toLex (0, toLex (0, 0))
    have hkey : ∀ a b,
        key (ZFSet.pair a b) = toLex (max a.rank b.rank, toLex (a.rank, b.rank)) := fun a b ↦ by
      have hex : ∃ x y, ZFSet.pair a b = ZFSet.pair x y := ⟨a, b, rfl⟩
      simp only [key, hex, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective (Classical.choose_spec (Classical.choose_spec hex))
      rw [congrArg ZFSet.rank h1.symm, congrArg ZFSet.rank h2.symm]
    have hltκ : ∀ u v, u ∈ κ.toZFSet → v ∈ κ.toZFSet → (u ∈ v ↔ u.rank < v.rank) := fun u v hu hv ↦
      by rw [← Ordinal.toZFSet_mem_toZFSet_iff,
        ((ZFSet.isOrdinal_toZFSet κ).mem hu).toZFSet_rank_eq,
        ((ZFSet.isOrdinal_toZFSet κ).mem hv).toZFSet_rank_eq]
    have hRiff : ∀ p₁ p₂ : P, ZFSet.pair p₁.val p₂.val ∈ R ↔ key p₁.val < key p₂.val :=
        fun p₁ p₂ ↦ by
      obtain ⟨a₁, ha₁, b₁, hb₁, hp₁⟩ := ZFSet.mem_prod.mp p₁.property
      obtain ⟨a₂, ha₂, b₂, hb₂, hp₂⟩ := ZFSet.mem_prod.mp p₂.property
      have hmlt_iff : ∀ x₁ y₁ x₂ y₂, x₁ ∈ κ.toZFSet → y₁ ∈ κ.toZFSet → x₂ ∈ κ.toZFSet →
          y₂ ∈ κ.toZFSet → (mlt x₁ y₁ x₂ y₂ ↔ max x₁.rank y₁.rank < max x₂.rank y₂.rank) :=
        fun x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ ↦ by
          rw [max_lt_iff, lt_max_iff, lt_max_iff]
          simp only [mlt, hltκ _ _ hx₁ hx₂, hltκ _ _ hx₁ hy₂, hltκ _ _ hy₁ hx₂, hltκ _ _ hy₁ hy₂]
      have hglt_iff : glt a₁ b₁ a₂ b₂ ↔ key (ZFSet.pair a₁ b₁) < key (ZFSet.pair a₂ b₂) := by
        have heq : a₁ = a₂ ↔ a₁.rank = a₂.rank := ⟨congrArg ZFSet.rank, fun h ↦ by
          rw [← ((ZFSet.isOrdinal_toZFSet κ).mem ha₁).toZFSet_rank_eq,
            ← ((ZFSet.isOrdinal_toZFSet κ).mem ha₂).toZFSet_rank_eq, h]⟩
        rw [hkey, hkey, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
        simp only [glt, hmlt_iff _ _ _ _ ha₁ hb₁ ha₂ hb₂, hmlt_iff _ _ _ _ ha₂ hb₂ ha₁ hb₁,
          hltκ _ _ ha₁ ha₂, hltκ _ _ hb₁ hb₂, heq, ofLex_toLex, not_lt]
        exact or_congr_right
          (and_assoc.symm.trans (and_congr_left fun _ ↦ and_comm.trans le_antisymm_iff.symm))
      rw [hp₁, hp₂, hglt_iff.symm]; simp only [R, ZFSet.mem_sep]
      exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, hpeq, hg⟩ ↦
        let ⟨e1, e2⟩ := ZFSet.pair_injective hpeq
        let ⟨ea1, eb1⟩ := ZFSet.pair_injective e1; let ⟨ea2, eb2⟩ := ZFSet.pair_injective e2
        ea1 ▸ eb1 ▸ ea2 ▸ eb2 ▸ hg, fun hg ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hp₁ ▸ p₁.property, hp₂ ▸
            p₂.property⟩,
        ⟨a₁, htr.mem_of_mem hκ.1 ha₁⟩, ⟨b₁, htr.mem_of_mem hκ.1 hb₁⟩,
        ⟨a₂, htr.mem_of_mem hκ.1 ha₂⟩, ⟨b₂, htr.mem_of_mem hκ.1 hb₂⟩,
        ha₁, hb₁, ha₂, hb₂, rfl, hg⟩⟩
    have hwo : IsWellOrder P (fun p₁ p₂ : P ↦ ZFSet.pair p₁.val p₂.val ∈ R) :=
      @IsWellOrder.mk _ _ ⟨fun p₁ p₂ h1 h2 ↦ Subtype.ext <| by
        have hEq : key p₁.val = key p₂.val := le_antisymm
          (not_lt.mp fun h ↦ h2 ((hRiff p₂ p₁).mpr h)) (not_lt.mp fun h ↦ h1 ((hRiff p₁ p₂).mpr h))
        obtain ⟨a₁, ha₁, b₁, hb₁, hp₁⟩ := ZFSet.mem_prod.mp p₁.property
        obtain ⟨a₂, ha₂, b₂, hb₂, hp₂⟩ :=
            ZFSet.mem_prod.mp p₂.property; rw [hp₁, hp₂, hkey, hkey] at hEq
        have haEq : a₁.rank = a₂.rank := congrArg (fun t ↦ (ofLex (ofLex t).2).1) hEq
        have hbEq : b₁.rank = b₂.rank := congrArg (fun t ↦ (ofLex (ofLex t).2).2) hEq
        rw [hp₁, hp₂, ← ((ZFSet.isOrdinal_toZFSet κ).mem ha₁).toZFSet_rank_eq,
          ← ((ZFSet.isOrdinal_toZFSet κ).mem ha₂).toZFSet_rank_eq,
          ← ((ZFSet.isOrdinal_toZFSet κ).mem hb₁).toZFSet_rank_eq,
          ← ((ZFSet.isOrdinal_toZFSet κ).mem hb₂).toZFSet_rank_eq, haEq, hbEq]⟩
        (Subrelation.wf (r := InvImage (· < ·) (fun p : P ↦ key p.val))
          (fun h ↦ (hRiff _ _).mp h) (InvImage.wf _ wellFounded_lt))
    obtain ⟨ξ, hξM, e, heM, he⟩ := hZF.stExst_ord_relIso hPM hRM hwo
    have hξle : ξ ≤ κ := by
      by_contra hκξ
      have hκξ' : κ < ξ := lt_of_not_ge hκξ
      obtain ⟨q, hκq, _⟩ := he.2.1.2 κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ')
      have hqP := (ZFSet.pair_mem_prod.mp (he.2.1.1 hκq)).2
      obtain ⟨a, ha, b, hb, hqEq⟩ := ZFSet.mem_prod.mp hqP
      let δ : Ordinal.{u} := max a.rank b.rank + 1
      have hδκ : δ < κ := (hZF.stSuccLimit_of_isInnerModelCardinal hω hκ).succ_lt
        (max_lt (by simpa using ZFSet.rank_lt_of_mem ha) (by simpa using ZFSet.rank_lt_of_mem hb))
      have hδM : δ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hδκ.le hκ.1
      have htrξ : ∀ {u}, u ∈ κ.toZFSet → u ∈ ξ.toZFSet := fun hu ↦
        (ZFSet.isOrdinal_toZFSet ξ).isTransitive.mem_trans hu
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ')
      have heDom : ∀ u ∈ κ.toZFSet, ∃ x ∈ δ.toZFSet, ∃ y ∈ δ.toZFSet,
          ZFSet.pair u (ZFSet.pair x y) ∈ e := fun u hu ↦ by
        obtain ⟨v, huv, _⟩ := he.2.1.2 u (htrξ hu)
        have hvP := (ZFSet.pair_mem_prod.mp (he.2.1.1 huv)).2
        have hltK : key v < key q := (hRiff ⟨v, hvP⟩ ⟨q, hqP⟩).mp <| (he.2.2.2 u (htrξ hu)
          κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ') v hvP q hqP huv hκq).mp hu
        obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hvP
        rw [hqEq, hkey, hkey, Prod.Lex.lt_iff] at hltK
        have hmle := hltK.elim le_of_lt fun ⟨h, _⟩ ↦ le_of_eq h
        exact ⟨x, ((ZFSet.isOrdinal_toZFSet κ).mem hx).toZFSet_rank_eq ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr
              ((le_max_left _ _).trans hmle |>.trans_lt (lt_add_one _)),
          y, ((ZFSet.isOrdinal_toZFSet κ).mem hy).toZFSet_rank_eq ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr
              ((le_max_right _ _).trans hmle |>.trans_lt (lt_add_one _)), huv⟩
      by_cases hδom : δ < Ordinal.omega0
      · have hδf : δ.toZFSet.card < ℵ₀ := let ⟨n, e⟩ := Ordinal.lt_omega0.mp hδom
          by rw [e]; simp [Cardinal.natCast_lt_aleph0]
        have hle : κ.toZFSet.card ≤ δ.toZFSet.card * δ.toZFSet.card := by
          rw [← Cardinal.lift_le.{u + 1}, Cardinal.lift_mul, ← ZFSet.cardinalMk_coe_sort,
            ← ZFSet.cardinalMk_coe_sort]
          simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_le_of_injective
            (f := fun u : κ.toZFSet ↦ ((⟨(heDom u.val u.property).choose,
                (heDom u.val u.property).choose_spec.1⟩,
              ⟨(heDom u.val u.property).choose_spec.2.choose,
                (heDom u.val u.property).choose_spec.2.choose_spec.1⟩) : δ.toZFSet × δ.toZFSet))
            fun u₁ u₂ hEq ↦ Subtype.ext <| he.isZFBijection.2.1 u₁.val (htrξ u₁.property) u₂.val
                (htrξ u₂.property)
              _ (heDom u₁.val u₁.property).choose_spec.2.choose_spec.2
              ((congrArg₂ ZFSet.pair (congrArg (fun t ↦ t.1.val) hEq)
                (congrArg (fun t ↦ t.2.val) hEq)) ▸
                    (heDom u₂.val u₂.property).choose_spec.2.choose_spec.2)
        exact (hle.trans_lt (Cardinal.mul_lt_aleph0 hδf hδf)).not_ge
          (by simpa using Ordinal.card_le_card hω : ℵ₀ ≤ κ.toZFSet.card)
      · obtain ⟨θ, hθδ, hθC, g, hgM, hg⟩ := hZF.exists_isInnerModelCardinal_bij_ord hδM
        have hθom : Ordinal.omega0 ≤ θ := by
          by_contra hlt
          obtain ⟨n, hθn⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hlt)
          exact (by rw [hθn]; simp [Cardinal.natCast_lt_aleph0] : θ.toZFSet.card < ℵ₀).not_ge <|
            (by simpa using Ordinal.card_le_card (not_lt.mp hδom) : ℵ₀ ≤ δ.toZFSet.card).trans_eq
              (ZFSet.card_eq_of_isZFBijection hg).symm
        obtain ⟨eθ, heθM, heθ, _⟩ := ih θ (hθδ.trans_lt hδκ) hθom hθC
        let πθ := ZFSet.funcInv (θ.toZFSet.prod θ.toZFSet) θ.toZFSet eθ
        have hπθM : πθ ∈ M := hZF.funcInv_mem hθC.1 (hrud.prod_mem hθC.1 hθC.1) heθM
        have hπθ : ZFSet.IsZFInjection (θ.toZFSet.prod θ.toZFSet) θ.toZFSet πθ :=
          (ZFSet.isZFBijection_funcInv heθ).isZFInjection
        let F := (κ.toZFSet.prod θ.toZFSet).sep fun p ↦ ∃ u x y a b w q1 q2 : M,
          u.val ∈ κ.toZFSet ∧ x.val ∈ δ.toZFSet ∧ y.val ∈ δ.toZFSet ∧ a.val ∈ θ.toZFSet ∧
          b.val ∈ θ.toZFSet ∧ q1.val = ZFSet.pair x.val y.val ∧ q2.val = ZFSet.pair a.val b.val ∧
          ZFSet.pair u.val q1.val ∈ e ∧ ZFSet.pair a.val x.val ∈ g ∧ ZFSet.pair b.val y.val ∈ g ∧
          ZFSet.pair q2.val w.val ∈ πθ ∧ p = ZFSet.pair u.val w.val
        have hFM : F ∈ M := (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
          StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
            (StDef.of_mem_const 7 ⟨_, hκ.1⟩).and <| (StDef.of_mem_const 6 ⟨_, hδM⟩).and <|
            (StDef.of_mem_const 5 ⟨_, hδM⟩).and <| (StDef.of_mem_const 4 ⟨_, hθC.1⟩).and <|
            (StDef.of_mem_const 3 ⟨_, hθC.1⟩).and <| ((isDef_isPair htr).relabel ![6, 5, 1]).and <|
            ((isDef_isPair htr).relabel ![4, 3, 0]).and <|
            (stDef_pairMem_const htr ⟨e, heM⟩ 7 1).and <|
            (stDef_pairMem_const htr ⟨g, hgM⟩ 4 6).and <|
            (stDef_pairMem_const htr ⟨g, hgM⟩ 3 5).and <|
            (stDef_pairMem_const htr ⟨πθ, hπθM⟩ 0 2).and <|
            (isDef_isPair htr).relabel ![7, 2, 8])))))))).sep_mem htr
          hZF.satisfiesComprehension (hrud.prod_mem hκ.1 hθC.1)
        refine hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hκ (hθδ.trans_lt hδκ)
          ⟨F, hFM, ⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun u hu ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
        · obtain ⟨x, hx, y, hy, huxy⟩ := heDom u hu
          obtain ⟨a, ha, hax⟩ := hg.2.2 x hx; obtain ⟨b, hb, hby⟩ := hg.2.2 y hy
          obtain ⟨w, habw, _⟩ := hπθ.1.2 _ (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)
          have hw := (ZFSet.pair_mem_prod.mp (hπθ.1.1 habw)).2
          have hxM := htr.mem_of_mem hδM hx; have hyM := htr.mem_of_mem hδM hy
          have haM := htr.mem_of_mem hθC.1 ha; have hbM := htr.mem_of_mem hθC.1 hb
          refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hw⟩,
            ⟨u, htr.mem_of_mem hκ.1 hu⟩, ⟨x, hxM⟩, ⟨y, hyM⟩, ⟨a, haM⟩, ⟨b, hbM⟩,
            ⟨w, htr.mem_of_mem hθC.1 hw⟩, ⟨_, hrud.pair_mem hxM hyM⟩, ⟨_, hrud.pair_mem haM hbM⟩,
            hu, hx, hy, ha, hb, rfl, rfl, huxy, hax, hby, habw, rfl⟩, fun w' hw' ↦ ?_⟩
          obtain ⟨_, _, _, _, a', b', w'', _, _, _, _, _, ha', hb', hq1, hq2, huq, hax', hby',
            hqw', hp⟩ := ZFSet.mem_sep.mp hw'
          obtain ⟨eu, ew⟩ := ZFSet.pair_injective hp
          obtain ⟨ex, ey⟩ := ZFSet.pair_injective
            (hq1.symm.trans ((he.2.1.2 u (htrξ hu)).unique (eu ▸ huq) huxy))
          have ha'Eq : a'.val = a := hg.2.1 a'.val ha' a ha x (ex ▸ hax') hax
          have hb'Eq : b'.val = b := hg.2.1 b'.val hb' b hb y (ey ▸ hby') hby
          rw [hq2, ha'Eq, hb'Eq] at hqw'
          exact ew.trans ((hπθ.1.2 _ (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)).unique hqw' habw)
        · obtain ⟨_, u₁, x₁, y₁, a₁, b₁, _, _, _, hu₁, _, _, ha₁, hb₁, hq1₁, hq2₁, he₁, hg1x, hg1y,
            hπ₁, hp₁⟩ := ZFSet.mem_sep.mp h1
          obtain ⟨_, u₂, x₂, y₂, a₂, b₂, _, _, _, hu₂, _, _, ha₂, hb₂, hq1₂, hq2₂, he₂, hg2x, hg2y,
            hπ₂, hp₂⟩ := ZFSet.mem_sep.mp h2
          obtain ⟨eu₁, ew₁⟩ := ZFSet.pair_injective hp₁
          obtain ⟨eu₂, ew₂⟩ := ZFSet.pair_injective hp₂
          obtain ⟨ea, eb⟩ := ZFSet.pair_injective (hq2₁.symm.trans <|
            (hπθ.2 _ (hq2₁ ▸ ZFSet.pair_mem_prod.mpr ⟨ha₁, hb₁⟩) _
              (hq2₂ ▸ ZFSet.pair_mem_prod.mpr ⟨ha₂, hb₂⟩) _ hπ₁
              (ew₁.symm.trans ew₂ ▸ hπ₂)).trans hq2₂)
          have hxEq : x₁.val = x₂.val := (hg.1.2 a₁.val ha₁).unique hg1x (ea ▸ hg2x)
          have hyEq : y₁.val = y₂.val := (hg.1.2 b₁.val hb₁).unique hg1y (eb ▸ hg2y)
          rw [hq1₁, hxEq, hyEq, ← hq1₂] at he₁; rw [eu₁, eu₂]
          exact he.isZFBijection.2.1 u₁.val (htrξ hu₁) u₂.val (htrξ hu₂) _ he₁ he₂
    have hκle : κ ≤ ξ := by
      by_contra hlt
      have hξκ : ξ < κ := lt_of_not_ge hlt
      have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet :=
        Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)
      let emb := (κ.toZFSet.prod P).sep (fun p ↦ ∃ a : M,
          a.val ∈ κ.toZFSet ∧ p = ZFSet.pair a.val (ZFSet.pair a.val ∅))
      have hembM : emb ∈ M :=
        (StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨a, ⟨_, hrud.pair_mem a.property hrud.empty_mem⟩, ha,
              ⟨⟨∅, hrud.empty_mem⟩, rfl, rfl⟩, hp⟩,
            fun ⟨a, q, ha, ⟨z, hz, hq⟩, hp⟩ ↦ ⟨a, ha, by rw [hp, hq, hz]⟩⟩) <|
          StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨_, hκ.1⟩).and
            ((StDef.ex ((StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and
              ((isDef_isPair htr).relabel ![2, 0, 1]))).and
              ((isDef_isPair htr).relabel ![1, 0, 2]))))).sep_mem htr hZF.satisfiesComprehension
          (hrud.prod_mem hκ.1 hPM)
      have hembInj : ZFSet.IsZFInjection κ.toZFSet P emb :=
        ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun a ha ↦
          ⟨ZFSet.pair a ∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨ha, ZFSet.pair_mem_prod.mpr ⟨ha, h0κ⟩⟩, ⟨a, htr.mem_of_mem hκ.1 ha⟩, ha, rfl⟩,
            fun q hq ↦ by
              obtain ⟨_, a', _, hp⟩ := ZFSet.mem_sep.mp hq
              obtain ⟨h1, h2⟩ := ZFSet.pair_injective hp; rw [h2, ← h1]⟩⟩,
         fun a₁ _ a₂ _ q h1 h2 ↦ by
          obtain ⟨_, _, _, hp1⟩ := ZFSet.mem_sep.mp h1
          obtain ⟨_, _, _, hp2⟩ := ZFSet.mem_sep.mp h2
          obtain ⟨h1a, h1q⟩ := ZFSet.pair_injective hp1
          obtain ⟨h2a, h2q⟩ := ZFSet.pair_injective hp2
          exact h1a.trans ((ZFSet.pair_injective (h1q.symm.trans h2q)).1.trans h2a.symm)⟩
      exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hκ hξκ
        ⟨ZFSet.funcComp κ.toZFSet ξ.toZFSet emb (ZFSet.funcInv P ξ.toZFSet e),
         hZF.funcComp_mem hκ.1 hPM hξM hembM (hZF.funcInv_mem hξM hPM heM) hembInj.1.1,
         ZFSet.isZFInjection_funcComp hembInj
          (ZFSet.isZFBijection_funcInv he.isZFBijection).isZFInjection⟩
    have hξeq : ξ = κ := le_antisymm hξle hκle
    rw [hξeq] at he
    have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
      rw [← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)
    have hphi : ∀ δ < κ, ∃ α < κ, ZFSet.pair α.toZFSet (ZFSet.pair δ.toZFSet ∅) ∈ e ∧ δ ≤ α := by
      intro δ
      induction δ using WellFoundedLT.induction with
      | ind δ ihδ =>
        intro hδκ
        have hpP : ZFSet.pair δ.toZFSet ∅ ∈ P :=
          ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hδκ, h0κ⟩
        obtain ⟨u, huκ, hup⟩ := he.2.2.1 _ hpP
        obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp huκ
        refine ⟨α, hακ, hup, le_of_forall_lt fun ε hεδ ↦ ?_⟩
        obtain ⟨α', hα'κ, hα'p, hεle⟩ := ihδ ε hεδ (hεδ.trans hδκ)
        have hεP : ZFSet.pair ε.toZFSet ∅ ∈ P :=
          ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hεδ.trans hδκ), h0κ⟩
        have hRlt : ZFSet.pair (ZFSet.pair ε.toZFSet ∅) (ZFSet.pair δ.toZFSet ∅) ∈ R := by
          rw [hRiff ⟨_, hεP⟩ ⟨_, hpP⟩, hkey, hkey, Prod.Lex.lt_iff]
          left; simp [hεδ]
        have hα'lt : α' < α := Ordinal.toZFSet_mem_toZFSet_iff.mp
          ((he.2.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα'κ) _
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ) _ hεP _ hpP hα'p hup).mpr hRlt)
        exact hεle.trans_lt hα'lt
    refine ⟨e, heM, he.isZFBijection, fun α β γ hακ hp ↦ ?_⟩
    have hpP : ZFSet.pair β.toZFSet γ.toZFSet ∈ P := (ZFSet.pair_mem_prod.mp (he.2.1.1 hp)).2
    have hleMax : ∀ δ < max β γ, δ < α := fun δ hδm ↦ by
      have hβκ : β < κ := Ordinal.toZFSet_mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp hpP).1
      have hγκ : γ < κ := Ordinal.toZFSet_mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp hpP).2
      have hδκ : δ < κ := hδm.trans_le (max_le hβκ.le hγκ.le)
      obtain ⟨α', hα'κ, hα'p, hδle⟩ := hphi δ hδκ
      have hδP : ZFSet.pair δ.toZFSet ∅ ∈ P :=
        ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hδκ, h0κ⟩
      have hRlt : ZFSet.pair (ZFSet.pair δ.toZFSet ∅) (ZFSet.pair β.toZFSet γ.toZFSet) ∈ R := by
        rw [hRiff ⟨_, hδP⟩ ⟨_, hpP⟩, hkey, hkey, Prod.Lex.lt_iff]
        left; simpa using hδm
      have hα'lt : α' < α := Ordinal.toZFSet_mem_toZFSet_iff.mp
        ((he.2.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα'κ) _
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ) _ hδP _ hpP hα'p hp).mpr hRlt)
      exact hδle.trans_lt hα'lt
    exact ⟨le_of_forall_lt fun δ hδβ ↦ hleMax δ (hδβ.trans_le (le_max_left β γ)),
      le_of_forall_lt fun δ hδγ ↦ hleMax δ (hδγ.trans_le (le_max_right β γ))⟩

/-- Every infinite `M`-cardinal `κ` admits an injection `κ × κ ↪ κ` inside `M`. -/
theorem IsZFModel.stExst_isZFInjection_prod_self (hZF : M.IsZFModel) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    ∃ π ∈ M, ZFSet.IsZFInjection (κ.toZFSet.prod κ.toZFSet) κ.toZFSet π := by
  obtain ⟨e, heM, he, _⟩ := hZF.exists_godelPairing hω hκ
  exact ⟨ZFSet.funcInv (κ.toZFSet.prod κ.toZFSet) κ.toZFSet e,
    hZF.funcInv_mem hκ.1 (hZF.isRudimentaryClosed.prod_mem hκ.1 hκ.1) heM,
    (ZFSet.isZFBijection_funcInv he).isZFInjection⟩

/-! ### 5. Regularity of Successor Cardinals and Countable Closure -/

/-- Boundedness form of `IsInnerModelRegularCardinal`: any function `f : γ → κ` in `M` with
`γ < κ` is bounded strictly below `κ`. -/
theorem IsZFModel.bdd_of_isInnerModelRegularCardinal (_hZF : M.IsZFModel) {κ γ : Ordinal.{u}}
    (hreg : M.IsInnerModelRegularCardinal κ) (hγκ : γ < κ) {f : ZFSet.{u}}
    (hfM : f ∈ M) (hf : ZFSet.IsFunc γ.toZFSet κ.toZFSet f) :
    ∃ δ < κ, ∀ a ∈ γ.toZFSet, ∀ b, ZFSet.pair a b ∈ f → b ∈ δ.toZFSet := by
  by_contra hnot
  refine hreg.2.2 γ hγκ ⟨f, hfM, hf, fun b hb ↦ ?_⟩
  obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  have h1 : ¬ ∀ a ∈ γ.toZFSet, ∀ c, ZFSet.pair a c ∈ f → c ∈ δ.toZFSet := fun h ↦ hnot ⟨δ, hδκ, h⟩
  have ⟨a, ha, c, hac, hcNot⟩ : ∃ a ∈ γ.toZFSet, ∃ c, ZFSet.pair a c ∈ f ∧ c ∉ δ.toZFSet := by
    by_contra h; exact h1 fun a ha c hac ↦ by_contra fun hc ↦ h ⟨a, ha, c, hac, hc⟩
  have hcκ : c ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hf.1 hac)).2
  obtain ⟨ξ, hξκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hcκ
  have hδξ : δ ≤ ξ := not_lt.mp fun h ↦ hcNot (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  refine ⟨a, ha, ξ.toZFSet, hcκ, hac, ?_⟩
  rcases hδξ.eq_or_lt with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

/-- Every successor cardinal `(μ^+)^M` of an infinite `M`-cardinal `μ` is regular inside any
transitive `ZFC`-model class `M`. -/
theorem IsZFCModel.stInnerModelRegCardinal_innerModelOrdSuccCard (hM : M.IsZFCModel)
    {μ : Ordinal.{u}} (hωμ : Ordinal.omega0 ≤ μ) (hμC : M.IsInnerModelCardinal μ) :
    M.IsInnerModelRegularCardinal (M.innerModelOrdSucc μ) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  let lam := M.innerModelOrdSucc μ
  have hspec := hZF.stInnrModelOrdSucc_spc hμC.1
  have hμlam : μ < lam := hspec.1
  have hlamCard : M.IsInnerModelCardinal lam := hspec.2.1
  have hlamLim := hZF.stSuccLimit_of_isInnerModelCardinal (hωμ.trans hμlam.le) hlamCard
  refine ⟨hωμ.trans hμlam.le, hlamCard, fun γ hγlam ⟨f, hfM, hff, hcof⟩ ↦ ?_⟩
  have hγM : γ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hγlam.le hlamCard.1
  obtain ⟨h, hhM, hh⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hμC.1 hγlam
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hωμ hμC
  let Ptot := M.powersetIn (lam.toZFSet.prod μ.toZFSet)
  have hPtotM : Ptot ∈ M := hZF.powersetIn_mem (hrud.prod_mem hlamCard.1 hμC.1)
  let Rinj := (γ.toZFSet.prod Ptot).sep fun p ↦ ∃ a c g : M,
    a.val ∈ γ.toZFSet ∧ ZFSet.pair a.val c.val ∈ f ∧ g.val ∈ Ptot ∧ p = ZFSet.pair a.val g.val ∧
    ZFSet.IsZFInjection (insert c.val c.val) μ.toZFSet g.val
  have hRinjM : Rinj ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, c, g, h1, h2, h3, h4, h5⟩ ↦
          ⟨a, c, g, ⟨insert c.val c.val, hrud.insert_mem c.property c.property⟩, h1, h2, h3, h4,
              rfl, h5⟩,
        fun ⟨a, c, g, _, h1, h2, h3, h4, hs, h5⟩ ↦ ⟨a, c, g, h1, h2, h3, h4, hs ▸ h5⟩⟩) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 3 ⟨_, hγM⟩).and <| (stDef_pairMem_const htr ⟨f, hfM⟩ 3 2).and <|
        (StDef.of_mem_const 1 ⟨Ptot, hPtotM⟩).and <| ((isDef_isPair htr).relabel ![3, 1, 4]).and <|
        ((isDef_isInsert htr).relabel ![2, 2, 0]).and <|
        (((isDef_isInj htr).relabel ![1, 0, 2]).fix ⟨_, hμC.1⟩).relabel ![0, 1])))).sep_mem htr
      hcomp (hrud.prod_mem hγM hPtotM)
  have htot : ∀ a ∈ γ.toZFSet, ∃ g ∈ Ptot, ZFSet.pair a g ∈ Rinj := fun a ha ↦ by
    obtain ⟨c, hac, _⟩ := hff.2 a ha
    obtain ⟨β, hβlam, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hff.1 hac)).2
    have hβ1 := hlamLim.succ_lt hβlam
    obtain ⟨g, hgM, hg⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hμC.1 hβ1
    have hgP : g ∈ Ptot := mem_powersetIn_iff.mpr ⟨fun p hp ↦
      let ⟨u, hu, v, hv, e⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      e ▸ ZFSet.pair_mem_prod.mpr ⟨(ZFSet.isOrdinal_toZFSet lam).isTransitive.mem_trans hu
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ1), hv⟩, hgM⟩
    exact ⟨g, hgP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hgP⟩,
      ⟨a, htr.mem_of_mem hγM ha⟩, ⟨_, hZF.stToZFSet_mm_ofle hβlam.le hlamCard.1⟩, ⟨g, hgM⟩,
      ha, hac, hgP, rfl, Ordinal.toZFSet_add_one β ▸ hg⟩⟩
  obtain ⟨sel, hselM, hselF, hselR⟩ := hM.exists_choice_func hγM hPtotM hRinjM htot
  have hselSpec : ∀ a ∈ γ.toZFSet, ∀ g, ZFSet.pair a g ∈ sel →
      ∃ c, ZFSet.pair a c ∈ f ∧ ZFSet.IsZFInjection (insert c c) μ.toZFSet g := fun a ha g hag ↦ by
    obtain ⟨_, a', c, g', _, ha'c, _, hpEq, hgInj⟩ := ZFSet.mem_sep.mp (hselR a g hag)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
    exact ⟨c.val, ha'c, hgInj⟩
  let Q := μ.toZFSet.prod μ.toZFSet
  have hQM : Q ∈ M := hrud.prod_mem hμC.1 hμC.1
  let Phi := (lam.toZFSet.prod Q).sep fun p ↦
    ∃ b a c g u v : M, b.val ∈ lam.toZFSet ∧ a.val ∈ γ.toZFSet ∧ ZFSet.pair a.val c.val ∈ f ∧
      (b.val = c.val ∨ b.val ∈ c.val) ∧
      (∀ a' c' : M, a'.val ∈ a.val → ZFSet.pair a'.val c'.val ∈ f →
          b.val ≠ c'.val ∧ b.val ∉ c'.val) ∧
      ZFSet.pair a.val g.val ∈ sel ∧ ZFSet.pair a.val u.val ∈ h ∧ ZFSet.pair b.val v.val ∈ g.val ∧
      p = ZFSet.pair b.val (ZFSet.pair u.val v.val)
  have hPhiM : Phi ∈ M := by
    have hmin : M.StDef 2 (fun xs ↦ ∀ a' c' : M, a'.val ∈ (xs 1).val →
        ZFSet.pair a'.val c'.val ∈ f →
        (xs 0).val ≠ c'.val ∧ (xs 0).val ∉ c'.val) :=
      StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
      StDef.all (StDef.all ((StDef.of_mem 1 3).imp ((stDef_pairMem_const htr ⟨f, hfM⟩ 1 0).imp
        ((StDef.of_eq 2 0).not.and (StDef.of_mem 2 0).not))))
    have hp3 : M.StDef 4 (fun xs ↦
        (xs 3).val = ZFSet.pair (xs 0).val (ZFSet.pair (xs 1).val (xs 2).val)) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 1).property
            (xs 2).property⟩, rfl, h⟩, fun ⟨_, q, h⟩ ↦ q ▸ h⟩) <|
      StDef.ex (((isDef_isPair htr).relabel ![2, 3, 0]).and ((isDef_isPair htr).relabel ![1, 0, 4]))
    exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 5 ⟨_, hlamCard.1⟩).and <| (StDef.of_mem_const 4 ⟨_, hγM⟩).and <|
        (stDef_pairMem_const htr ⟨f, hfM⟩ 4 3).and <|
        ((StDef.of_eq 5 3).or (StDef.of_mem 5 3)).and <| (hmin.relabel ![5, 4]).and <|
        (stDef_pairMem_const htr ⟨sel, hselM⟩ 4 2).and <|
        (stDef_pairMem_const htr ⟨h, hhM⟩ 4 1).and <|
        ((isDef_pairMem htr).relabel ![5, 0, 2]).and <|
        (hp3.relabel ![5, 1, 0, 6]))))))).sep_mem htr hcomp (hrud.prod_mem hlamCard.1 hQM)
  have hPhiInj : ZFSet.IsZFInjection lam.toZFSet Q Phi := by
    refine ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun b hb ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
    · let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < γ ∧ ∃ c ∈ lam.toZFSet,
          ZFSet.pair ξ.toZFSet c ∈ f ∧ (b = c ∨ b ∈ c)}
      have hne : S.Nonempty := let ⟨a, ha, c, hc, hac, hbc⟩ := hcof b hb
        let ⟨ξ, hξ, e⟩ := Ordinal.mem_toZFSet_iff.mp ha; ⟨ξ, hξ, c, hc, e ▸ hac, hbc⟩
      let ξ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hne
      obtain ⟨hξγ, c, hc, hξc, hbc⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hne
      have hξm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξγ
      obtain ⟨g, hξg, _⟩ := hselF.2 ξ.toZFSet hξm
      obtain ⟨c', hξc', hgInj⟩ := hselSpec ξ.toZFSet hξm g hξg
      rw [(hff.2 _ hξm).unique hξc' hξc] at hgInj
      obtain ⟨u, hξu, _⟩ := hh.1.2 ξ.toZFSet hξm
      have huμ := (ZFSet.pair_mem_prod.mp (hh.1.1 hξu)).2
      have hbIns : b ∈ insert c c := ZFSet.mem_insert_iff.mpr hbc
      obtain ⟨v, hbv, _⟩ := hgInj.1.2 b hbIns
      have hvμ := (ZFSet.pair_mem_prod.mp (hgInj.1.1 hbv)).2
      have hminξ : ∀ a' c' : M, a'.val ∈ ξ.toZFSet → ZFSet.pair a'.val c'.val ∈ f →
          b ≠ c'.val ∧ b ∉ c'.val := fun a' c' ha' ha'c' ↦
        let ⟨η, hηξ, e⟩ := Ordinal.mem_toZFSet_iff.mp ha'
        let hc'l := (ZFSet.pair_mem_prod.mp (hff.1 ha'c')).2
        ⟨fun he ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hηξ.trans hξγ, c'.val, hc'l, e ▸ ha'c', Or.inl he⟩ hηξ,
         fun hm ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hηξ.trans hξγ, c'.val, hc'l, e ▸ ha'c', Or.inr hm⟩ hηξ⟩
      refine ⟨ZFSet.pair u v, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨hb, ZFSet.pair_mem_prod.mpr ⟨huμ, hvμ⟩⟩,
        ⟨b, htr.mem_of_mem hlamCard.1 hb⟩, ⟨_, hZF.stToZFSet_mm_ofle hξγ.le hγM⟩,
        ⟨c, htr.mem_of_mem hlamCard.1 hc⟩, ⟨g, pair_right_mem htr (htr.mem_of_mem hselM hξg)⟩,
        ⟨u, htr.mem_of_mem hμC.1 huμ⟩, ⟨v, htr.mem_of_mem hμC.1 hvμ⟩,
        hb, hξm, hξc, hbc, hminξ, hξg, hξu, hbv, rfl⟩, fun q hq ↦ ?_⟩
      obtain ⟨_, _, a', c'', g', _, _, _, ha', ha'c'', hbc'', hmin', hsel', ha'u', hb'v',
        hpEq⟩ := ZFSet.mem_sep.mp hq
      obtain ⟨hbEq, hqEq⟩ := ZFSet.pair_injective hpEq; rw [← hbEq] at hbc'' hmin' hb'v'
      have haEq : a'.val = ξ.toZFSet := by
        obtain ⟨η, _, ha'Eq⟩ := Ordinal.mem_toZFSet_iff.mp ha'
        rcases lt_trichotomy η ξ with hlt | rfl | hgt
        · have hm := hminξ a' c'' (ha'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) ha'c''
          exact (hbc''.elim hm.1 hm.2).elim
        · exact ha'Eq.symm
        · have hm := hmin' ⟨_, hZF.stToZFSet_mm_ofle hξγ.le hγM⟩
            ⟨c, htr.mem_of_mem hlamCard.1 hc⟩
            (ha'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hξc
          exact (hbc.elim hm.1 hm.2).elim
      rw [haEq] at hsel' ha'u'
      have hg'Eq : g'.val = g := (hselF.2 _ hξm).unique hsel' hξg
      rw [hg'Eq] at hb'v'
      rw [hqEq, (hh.1.2 _ hξm).unique ha'u' hξu, (hgInj.1.2 b hbIns).unique hb'v' hbv]
    · obtain ⟨_, b₁', a₁, c₁, g₁, u₁, v₁, _, ha₁, ha₁c₁, hbc₁, _, hsel₁, ha₁u₁, hb₁v₁,
        hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, b₂', a₂, c₂, g₂, _, _, _, ha₂, ha₂c₂, hbc₂, _, hsel₂, ha₂u₂, hb₂v₂,
        hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eb1, eq1⟩ := ZFSet.pair_injective hp1; obtain ⟨eb2, eq2⟩ := ZFSet.pair_injective hp2
      obtain ⟨eu, ev⟩ := ZFSet.pair_injective (eq1.symm.trans eq2)
      have haEq := hh.2 a₁.val ha₁ a₂.val ha₂ u₁.val ha₁u₁ (eu ▸ ha₂u₂)
      obtain ⟨c₁', ha₁c₁', hg1Inj⟩ := hselSpec a₁.val ha₁ g₁.val hsel₁
      have hgEq : g₂.val = g₁.val := (hselF.2 a₁.val ha₁).unique (haEq ▸ hsel₂) hsel₁
      rw [eb1, eb2]
      exact hg1Inj.2 b₁'.val (ZFSet.mem_insert_iff.mpr
          ((hff.2 a₁.val ha₁).unique ha₁c₁ ha₁c₁' ▸ hbc₁))
        b₂'.val (ZFSet.mem_insert_iff.mpr ((hff.2 a₁.val ha₁).unique (haEq ▸ ha₂c₂) ha₁c₁' ▸ hbc₂))
        v₁.val hb₁v₁ (ev ▸ hgEq ▸ hb₂v₂)
  exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hlamCard hμlam
    ⟨ZFSet.funcComp lam.toZFSet μ.toZFSet Phi π,
      hZF.funcComp_mem hlamCard.1 hQM hμC.1 hPhiM hπM hPhiInj.1.1,
      ZFSet.isZFInjection_funcComp hPhiInj hπ⟩

/-- `M.modelOmegaOne` is an `M`-regular cardinal in any transitive `ZFC`-model class `M`. -/
theorem IsZFCModel.stInnerModelRegCardinal_modelOmegaOneCard (hM : M.IsZFCModel) :
    M.IsInnerModelRegularCardinal M.modelOmegaOne :=
  hM.stInnerModelRegCardinal_innerModelOrdSuccCard le_rfl
    (Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀
      (Cardinal.ord_aleph0.symm ▸ hM.isZFModel.stOmg0_toZFSet_mem))

/-- Subset monotonicity of `M.IsModelCountable`. -/
theorem IsZFModel.isModelCountable_mono (hZF : M.IsZFModel) {A B : ZFSet.{u}}
    (hAM : A ∈ M) (hAB : A ⊆ B) (hB : M.IsModelCountable B) : M.IsModelCountable A :=
  let ⟨_, f, hfM, hf⟩ := hB
  ⟨hAM, ZFSet.funcRestrict f A, hZF.funcRestrict_mem hfM hAM, hf.restrict hAB⟩

/-- Transfer of `M.IsModelCountable` along an injection in `M`. -/
theorem IsZFModel.isModelCountable_of_inj (hZF : M.IsZFModel) {A B f : ZFSet.{u}}
    (hAM : A ∈ M) (hfM : f ∈ M) (hf : ZFSet.IsZFInjection A B f) (hB : M.IsModelCountable B) :
    M.IsModelCountable A :=
  let ⟨hBM, g, hgM, hg⟩ := hB
  ⟨hAM, ZFSet.funcComp A Ordinal.omega0.toZFSet f g,
    hZF.funcComp_mem hAM hBM hZF.stOmg0_toZFSet_mem hfM hgM hf.1.1,
    ZFSet.isZFInjection_funcComp hf hg⟩

/-- Every finite ordinal `n.toZFSet` is `M`-countable. -/
theorem IsZFModel.isModelCountable_nat (hZF : M.IsZFModel) (n : ℕ) :
    M.IsModelCountable (n : Ordinal.{u}).toZFSet :=
  ⟨hZF.isRudimentaryClosed.natCast_toZFSet_mem n,
    ZFSet.funcId (n : Ordinal.{u}).toZFSet,
    hZF.funcId_mem (hZF.isRudimentaryClosed.natCast_toZFSet_mem n),
    (ZFSet.isZFBijection_funcId _).isZFInjection.mono_codomain fun u hu ↦ by
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans (Ordinal.natCast_lt_omega0 n))⟩

/-- In any transitive `ZFC`-model class `M`, the union `ℱ.sUnion` of an `M`-countable family
`ℱ ∈ M` of `M`-countable sets is `M`-countable. -/
theorem IsZFCModel.isModelCountable_sUnion (hM : M.IsZFCModel) {ℱ : ZFSet.{u}}
    (hℱcnt : M.IsModelCountable ℱ) (hall : ∀ A ∈ ℱ, M.IsModelCountable A) :
    M.IsModelCountable ℱ.sUnion := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  obtain ⟨hℱM, h, hhM, hh⟩ := hℱcnt
  let U := ℱ.sUnion
  have hUM : U ∈ M := hrud.sUnion_mem hℱM
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hωC : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hωM)
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self le_rfl hωC
  let Ptot := M.powersetIn (U.prod Ordinal.omega0.toZFSet)
  have hPtotM : Ptot ∈ M := hZF.powersetIn_mem (hrud.prod_mem hUM hωM)
  let Rinj := (ℱ.prod Ptot).sep fun p ↦ ∃ A g : M,
    A.val ∈ ℱ ∧ g.val ∈ Ptot ∧ p = ZFSet.pair A.val g.val ∧
    ZFSet.IsZFInjection A.val Ordinal.omega0.toZFSet g.val
  have hRinjM : Rinj ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨ℱ, hℱM⟩).and <|
        (StDef.of_mem_const 0 ⟨Ptot, hPtotM⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        (((isDef_isInj htr).relabel ![1, 0, 2]).fix ⟨_, hωM⟩).relabel ![1, 0])).sep_mem htr hcomp
      (hrud.prod_mem hℱM hPtotM)
  have htot : ∀ A ∈ ℱ, ∃ g ∈ Ptot, ZFSet.pair A g ∈ Rinj := fun A hA ↦ by
    obtain ⟨_, g, hgM, hg⟩ := hall A hA
    have hgP : g ∈ Ptot := mem_powersetIn_iff.mpr ⟨fun p hp ↦
      let ⟨a, ha, n, hn, e⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      e ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩, hn⟩, hgM⟩
    exact ⟨g, hgP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hgP⟩,
      ⟨A, htr.mem_of_mem hℱM hA⟩, ⟨g, hgM⟩, hA, hgP, rfl, hg⟩⟩
  obtain ⟨sel, hselM, hselF, hselR⟩ := hM.exists_choice_func hℱM hPtotM hRinjM htot
  let Q := Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet
  have hQM : Q ∈ M := hrud.prod_mem hωM hωM
  let Phi := (U.prod Q).sep fun p ↦ ∃ x A g m n : M,
    x.val ∈ U ∧ A.val ∈ ℱ ∧ x.val ∈ A.val ∧ ZFSet.pair A.val m.val ∈ h ∧
    (∀ A' m' : M, A'.val ∈ ℱ → x.val ∈ A'.val → ZFSet.pair A'.val m'.val ∈ h → m'.val ∉ m.val) ∧
    ZFSet.pair A.val g.val ∈ sel ∧ ZFSet.pair x.val n.val ∈ g.val ∧
    p = ZFSet.pair x.val (ZFSet.pair m.val n.val)
  have hPhiM : Phi ∈ M := by
    have hmin : M.StDef 2 (fun xs ↦ ∀ A' m' : M, A'.val ∈ ℱ → (xs 0).val ∈ A'.val →
        ZFSet.pair A'.val m'.val ∈ h → m'.val ∉ (xs 1).val) :=
      StDef.all (StDef.all ((StDef.of_mem_const 1 ⟨ℱ, hℱM⟩).imp
        ((StDef.of_mem 2 1).imp ((stDef_pairMem_const htr ⟨h, hhM⟩ 1 0).imp
          (StDef.of_mem 0 3).not))))
    have hp3 : M.StDef 4 (fun xs ↦
        (xs 3).val = ZFSet.pair (xs 0).val (ZFSet.pair (xs 1).val (xs 2).val)) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun e ↦ ⟨⟨_, hrud.pair_mem (xs 1).property
            (xs 2).property⟩, rfl, e⟩, fun ⟨_, q, e⟩ ↦ q ▸ e⟩) <|
      StDef.ex (((isDef_isPair htr).relabel ![2, 3, 0]).and ((isDef_isPair htr).relabel ![1, 0, 4]))
    exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 4 ⟨U, hUM⟩).and <| (StDef.of_mem_const 3 ⟨ℱ, hℱM⟩).and <|
        (StDef.of_mem 4 3).and <| (stDef_pairMem_const htr ⟨h, hhM⟩ 3 1).and <|
        (hmin.relabel ![4, 1]).and <| (stDef_pairMem_const htr ⟨sel, hselM⟩ 3 2).and <|
        ((isDef_pairMem htr).relabel ![4, 0, 2]).and <|
        (hp3.relabel ![4, 1, 0, 5])))))).sep_mem htr hcomp (hrud.prod_mem hUM hQM)
  have hPhiInj : ZFSet.IsZFInjection U Q Phi := by
    refine ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun x hx ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
    · let S : Set ℕ := {k : ℕ | ∃ A ∈ ℱ, x ∈ A ∧ ZFSet.pair A (k : Ordinal.{u}).toZFSet ∈ h}
      have hne : S.Nonempty := by
        obtain ⟨A, hAℱ, hxA⟩ := ZFSet.mem_sUnion.mp hx
        obtain ⟨m, hAm, _⟩ := hh.1.2 A hAℱ
        obtain ⟨α, hα, hmEq⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hh.1.1 hAm)).2
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨k, A, hAℱ, hxA, hmEq ▸ hAm⟩
      let k := WellFounded.min (wellFounded_lt (α := ℕ)) S hne
      obtain ⟨A, hAℱ, hxA, hAk⟩ := WellFounded.min_mem (wellFounded_lt (α := ℕ)) S hne
      obtain ⟨g, hAg, _⟩ := hselF.2 A hAℱ
      have hgInj : ZFSet.IsZFInjection A Ordinal.omega0.toZFSet g := by
        obtain ⟨_, A', g', _, _, hpEq, hI⟩ := ZFSet.mem_sep.mp (hselR A g hAg)
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq; exact hI
      obtain ⟨n, hxn, _⟩ := hgInj.1.2 x hxA
      have hnω := (ZFSet.pair_mem_prod.mp (hgInj.1.1 hxn)).2
      have hkω : (k : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
      have hmink : ∀ A' m' : M, A'.val ∈ ℱ → x ∈ A'.val → ZFSet.pair A'.val m'.val ∈ h →
          m'.val ∉ (k : Ordinal.{u}).toZFSet := fun A' m' hA' hxA' hA'm' hlt ↦ by
        obtain ⟨α, hα, hm'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
        obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 k))
        exact WellFounded.not_lt_min (wellFounded_lt (α := ℕ)) S
          ⟨A'.val, hA', hxA', hm'Eq ▸ hA'm'⟩ (Nat.cast_lt.mp hα)
      refine ⟨ZFSet.pair (k : Ordinal.{u}).toZFSet n, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.pair_mem_prod.mpr ⟨hkω, hnω⟩⟩,
            ⟨x, htr.mem_of_mem hUM hx⟩, ⟨A, htr.mem_of_mem hℱM hAℱ⟩,
            ⟨g, pair_right_mem htr (htr.mem_of_mem hselM hAg)⟩,
            ⟨_, hrud.natCast_toZFSet_mem k⟩, ⟨n, htr.mem_of_mem hωM hnω⟩,
            hx, hAℱ, hxA, hAk, hmink, hAg, hxn, rfl⟩, fun q hq ↦ ?_⟩
      obtain ⟨_, _, A', g', m', n', _, hA', hxA', hA'm', hmin', hA'g', hxn', hpEq⟩ :=
        ZFSet.mem_sep.mp hq
      obtain ⟨hxEq, hqEq⟩ := ZFSet.pair_injective hpEq; rw [← hxEq] at hxA' hmin' hxn'
      have hm'ω := (ZFSet.pair_mem_prod.mp (hh.1.1 hA'm')).2
      obtain ⟨α', hα', hm'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hm'ω
      obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp hα'
      have hjk : j = k := le_antisymm
        (not_lt.mp fun hlt ↦ hmin' ⟨A, htr.mem_of_mem hℱM hAℱ⟩ ⟨_, hrud.natCast_toZFSet_mem k⟩
          hAℱ hxA hAk (hm'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)))
        (not_lt.mp fun hlt ↦ hmink A' m' hA' hxA' hA'm'
          (hm'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)))
      have hmEq : m'.val = (k : Ordinal.{u}).toZFSet := hm'Eq.symm.trans (by rw [hjk])
      have hAEq : A'.val = A := hh.2 A'.val hA' A hAℱ _ (hmEq ▸ hA'm') hAk
      have hgEq : g'.val = g := (hselF.2 A hAℱ).unique (hAEq ▸ hA'g') hAg
      have hnEq : n'.val = n := (hgInj.1.2 x hxA).unique (by rw [← hgEq]; exact hxn') hxn
      rw [hqEq, hmEq, hnEq]
    · obtain ⟨_, x₁', A₁, g₁, m₁, n₁, _, hA₁, hx₁A₁, hA₁m₁, _, hA₁g₁, hx₁n₁, hp1⟩ :=
        ZFSet.mem_sep.mp h1
      obtain ⟨_, x₂', A₂, g₂, m₂, n₂, _, hA₂, hx₂A₂, hA₂m₂, _, hA₂g₂, hx₂n₂, hp2⟩ :=
        ZFSet.mem_sep.mp h2
      obtain ⟨ex1, eq1⟩ := ZFSet.pair_injective hp1; obtain ⟨ex2, eq2⟩ := ZFSet.pair_injective hp2
      obtain ⟨em, en⟩ := ZFSet.pair_injective (eq1.symm.trans eq2)
      have hAEq : A₁.val = A₂.val := hh.2 A₁.val hA₁ A₂.val hA₂ m₁.val hA₁m₁ (em ▸ hA₂m₂)
      have hgEq : g₁.val = g₂.val := (hselF.2 A₁.val hA₁).unique hA₁g₁ (hAEq ▸ hA₂g₂)
      have hgInj : ZFSet.IsZFInjection A₁.val Ordinal.omega0.toZFSet g₁.val := by
        obtain ⟨_, A', g', _, _, hpEq, hI⟩ := ZFSet.mem_sep.mp (hselR A₁.val g₁.val hA₁g₁)
        obtain ⟨eA, eg⟩ := ZFSet.pair_injective hpEq; rw [eA, eg]; exact hI
      rw [ex1, ex2]
      exact hgInj.2 x₁'.val hx₁A₁ x₂'.val (hAEq ▸ hx₂A₂) n₁.val hx₁n₁ (en ▸ hgEq ▸ hx₂n₂)
  exact ⟨hUM, ZFSet.funcComp U Ordinal.omega0.toZFSet Phi π,
    hZF.funcComp_mem hUM hQM hωM hPhiM hπM hPhiInj.1.1,
    ZFSet.isZFInjection_funcComp hPhiInj hπ⟩

/-- Binary union of two `M`-countable sets in a transitive `ZFC`-model `M` is `M`-countable. -/
theorem IsZFCModel.isModelCountable_union (hM : M.IsZFCModel) {A B : ZFSet.{u}}
    (hA : M.IsModelCountable A) (hB : M.IsModelCountable B) :
    M.IsModelCountable (A ∪ B) := by
  let hZF := hM.isZFModel; let hrud := hZF.isRudimentaryClosed
  let ℱ : ZFSet.{u} := insert A {B}
  have hℱM : ℱ ∈ M := hrud.insert_mem hA.1 (hrud.singleton_mem hB.1)
  have hUeq : ℱ.sUnion = A ∪ B := by
    ext z; simp [ℱ, ZFSet.mem_union]
  have hℱcnt : M.IsModelCountable ℱ := by
    let zero : ZFSet.{u} := ∅
    let one : ZFSet.{u} := insert ∅ ∅
    have h0ω : zero ∈ Ordinal.omega0.toZFSet := by
      change (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet
      rw [← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    have h1ω : one ∈ Ordinal.omega0.toZFSet := by
      have : one = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
        rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
          Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      exact this ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 1)
    by_cases hAB : A = B
    · refine ⟨hℱM, {ZFSet.pair A zero}, hrud.singleton_mem (hrud.pair_mem hA.1 hrud.empty_mem),
        ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, fun x₁ hx₁ x₂ hx₂ _ _ _ ↦ ?_⟩
      · rw [ZFSet.mem_singleton.mp hp]
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), h0ω⟩
      · have hxA : x = A := by
          rcases ZFSet.mem_insert_iff.mp hx with rfl | h
          · rfl
          · exact (ZFSet.mem_singleton.mp h).trans hAB.symm
        exact ⟨zero, ZFSet.mem_singleton.mpr (by rw [hxA]),
          fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩
      · have hx1 : x₁ = A := (ZFSet.mem_insert_iff.mp hx₁).elim id
          (fun h ↦ (ZFSet.mem_singleton.mp h).trans hAB.symm)
        have hx2 : x₂ = A := (ZFSet.mem_insert_iff.mp hx₂).elim id
          (fun h ↦ (ZFSet.mem_singleton.mp h).trans hAB.symm)
        exact hx1.trans hx2.symm
    · let f : ZFSet.{u} := insert (ZFSet.pair A zero) {ZFSet.pair B one}
      have hfM : f ∈ M := hrud.insert_mem (hrud.pair_mem hA.1 hrud.empty_mem)
        (hrud.singleton_mem (hrud.pair_mem hB.1 (hrud.insert_mem hrud.empty_mem hrud.empty_mem)))
      have h01 : zero ≠ one := fun h ↦ ZFSet.notMem_empty ∅ (by
        change (∅ : ZFSet.{u}) ∈ zero; rw [h]; exact ZFSet.mem_insert_iff.mpr (.inl rfl))
      refine ⟨hℱM, f, hfM, ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ n h1 h2 ↦ ?_⟩
      · rcases ZFSet.mem_insert_iff.mp hp with rfl | h
        · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), h0ω⟩
        · rw [ZFSet.mem_singleton.mp h]
          exact ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)), h1ω⟩
      · rcases ZFSet.mem_insert_iff.mp hx with rfl | h
        · refine ⟨zero, ZFSet.mem_insert_iff.mpr (.inl rfl), fun y hy ↦ ?_⟩
          rcases ZFSet.mem_insert_iff.mp hy with e | e
          · exact (ZFSet.pair_injective e).2
          · exact (hAB (ZFSet.pair_injective (ZFSet.mem_singleton.mp e)).1).elim
        · rw [ZFSet.mem_singleton.mp h]
          refine ⟨one, ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)), fun y hy ↦ ?_⟩
          rcases ZFSet.mem_insert_iff.mp hy with e | e
          · exact (hAB (ZFSet.pair_injective e).1.symm).elim
          · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp e)).2
      · rcases ZFSet.mem_insert_iff.mp h1 with e1 | e1 <;>
        rcases ZFSet.mem_insert_iff.mp h2 with e2 | e2
        · exact (ZFSet.pair_injective e1).1.trans (ZFSet.pair_injective e2).1.symm
        · exact (h01 ((ZFSet.pair_injective e1).2.symm.trans
            (ZFSet.pair_injective (ZFSet.mem_singleton.mp e2)).2)).elim
        · exact (h01 ((ZFSet.pair_injective e2).2.symm.trans
            (ZFSet.pair_injective (ZFSet.mem_singleton.mp e1)).2)).elim
        · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp e1)).1.trans
            (ZFSet.pair_injective (ZFSet.mem_singleton.mp e2)).1.symm
  rw [← hUeq]
  exact hM.isModelCountable_sUnion hℱcnt fun X hX ↦
    (ZFSet.mem_insert_iff.mp hX).elim (· ▸ hA) fun h ↦ (ZFSet.mem_singleton.mp h) ▸ hB

end CardinalCore

end ZFClass
