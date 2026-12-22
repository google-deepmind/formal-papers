module

public import PaperLib.Probability.ProbabilisticMetric.Archimedean

/-!
# Ling–Mostert–Shields Block Classification and Characterization of `(LS)` / `(LCS)`

This module extends the Archimedean Ling–Mostert–Shields theorem to arbitrary continuous
triangular conorms `L` on `ℝ≥0∞` and continuous triangular norms `T` on `unitInterval` by
restricting to non-idempotent complementary blocks `(a_x, b_x)`, and characterizes conditions
`(LS)` and `(LCS)` in terms of ordered-monoid isomorphisms of blocks with `(ℝ≥0∞, tconormAdd)`.

## Main declarations

* `ProbabilityTheory.ling_mostert_shields_block`,
  `ProbabilityTheory.ling_mostert_shields_block_lukasiewicz`: classification of non-idempotent
  blocks `[a_x, b_x]` of a continuous t-conorm `L` on `ℝ≥0∞` as isomorphic either to
  `(ℝ≥0∞, tconormAdd)` or to `(I, ⇑SNorm.lukasiewicz)` / `(ℝ≥0∞, tconormLukasiewicz)`.
* `ProbabilityTheory.ling_mostert_shields_tnorm_block`,
  `ProbabilityTheory.ling_mostert_shields_tnorm`: dual classification of non-idempotent blocks and
  global Archimedean continuous t-norms on `unitInterval` as isomorphic either to
  `(I, ⇑TNorm.product)` or to `(I, ⇑TNorm.lukasiewicz)`.
* `ProbabilityTheory.satisfiesLCS_of_isArchimedeanTConorm`,
  `ProbabilityTheory.satisfiesLS_iff_orderedOpIso_tconormAdd_of_isArchimedean`,
  `ProbabilityTheory.satisfiesLS_iff_forall_block_orderedOpIso_tconormAdd`,
  `ProbabilityTheory.satisfiesLCS_iff_forall_block_orderedOpIso_tconormAdd`: characterization of
  conditions `(LS)` and `(LCS)` via additive blocks.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter OrderDual Set Topology
open scoped unitInterval ENNReal

namespace ProbabilityTheory

/-! ### 1. Non-Idempotent Block Classification for Continuous T-Conorms -/

private noncomputable def intervalOrderIsoTop (a : ℝ≥0∞) (ha : a < ⊤) : ℝ≥0∞ ≃o Set.Icc a ⊤ where
  toFun t := ⟨a + t, le_self_add, le_top⟩
  invFun y := y.val - a
  left_inv t := by
    by_cases ht : t = ⊤
    · subst ht; simp [ENNReal.top_sub ha.ne]
    · exact ENNReal.add_sub_cancel_left ha.ne
  right_inv y := Subtype.ext (add_tsub_cancel_of_le y.property.1)
  map_rel_iff' := fun {s t} ↦ by
    change a + s ≤ a + t ↔ s ≤ t; exact ENNReal.add_le_add_iff_left ha.ne

private noncomputable def unitIntervalOrderIsoIcc {a b : ℝ≥0∞} (hab : a < b) (hb : b < ⊤) :
    I ≃o Set.Icc a b :=
  let ha : a < ⊤ := hab.trans hb
  let hba : 0 < b.toReal - a.toReal :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal ha.ne hb.ne).mpr hab)
  { toFun u := ⟨ENNReal.ofReal (a.toReal + (b.toReal - a.toReal) * (u : ℝ)), by
      have ha_le : a.toReal ≤ a.toReal + (b.toReal - a.toReal) * (u : ℝ) :=
        le_add_of_nonneg_right (mul_nonneg hba.le u.property.1)
      have hb_le : a.toReal + (b.toReal - a.toReal) * (u : ℝ) ≤ b.toReal := by
          nlinarith [u.property.2]
      exact ⟨by simpa [ENNReal.ofReal_toReal ha.ne] using ENNReal.ofReal_le_ofReal ha_le,
        by simpa [ENNReal.ofReal_toReal hb.ne] using ENNReal.ofReal_le_ofReal hb_le⟩⟩
    invFun y := ⟨(y.val.toReal - a.toReal) / (b.toReal - a.toReal),
      div_nonneg (sub_nonneg.mpr
        ((ENNReal.toReal_le_toReal ha.ne (y.property.2.trans_lt hb).ne).mpr y.property.1)) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right
        ((ENNReal.toReal_le_toReal (y.property.2.trans_lt hb).ne hb.ne).mpr y.property.2) a.toReal)⟩
    left_inv u := by
      apply Subtype.ext; dsimp only
      rw [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hba.le u.property.1))]
      field_simp [hba.ne']; ring
    right_inv y := by
      apply Subtype.ext; dsimp only
      rw [show a.toReal + (b.toReal - a.toReal) *
          ((y.val.toReal - a.toReal) / (b.toReal - a.toReal)) = y.val.toReal by
          field_simp [hba.ne']; ring, ENNReal.ofReal_toReal (y.property.2.trans_lt hb).ne]
    map_rel_iff' := fun {u v} ↦ by
      change ENNReal.ofReal (a.toReal + (b.toReal - a.toReal) * (u : ℝ)) ≤
        ENNReal.ofReal (a.toReal + (b.toReal - a.toReal) * (v : ℝ)) ↔ u ≤ v
      rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg
          (mul_nonneg hba.le v.property.1))]
      exact ⟨fun h ↦ Subtype.coe_le_coe.mp (by nlinarith), fun h ↦
        add_le_add_right (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr h) hba.le) _⟩ }

private noncomputable def intervalOrderIsoENNReal {a b : ℝ≥0∞} (hab : a < b) :
    ℝ≥0∞ ≃o Set.Icc a b :=
  if hb : b = ⊤ then
    (intervalOrderIsoTop a (hb ▸ hab)).trans (Set.orderIsoOfEq _ _ (by rw [hb]))
  else
    truncAddIsoLukasiewicz.symm.trans (unitIntervalOrderIsoIcc hab (lt_top_iff_ne_top.mpr hb))

private lemma ling_mostert_shields_interval {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {a b : ℝ≥0∞}
    (ha : a ∈ idempotentSet L) (hb : b ∈ idempotentSet L) (hab : a < b)
    (hno : ∀ e ∈ idempotentSet L, ¬ (a < e ∧ e < b)) :
    OrderedOpIso (tconormRestrict hL ha hb) tconormAdd ∨
      OrderedOpIso (tconormRestrict hL ha hb) (⇑SNorm.lukasiewicz) := by
  have : Fact (a ≤ b) := ⟨hab.le⟩
  let η : ℝ≥0∞ ≃o Set.Icc a b := intervalOrderIsoENNReal hab
  let Ltilde : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun u v ↦ η.symm (tconormRestrict hL ha hb (η u) (η v))
  have hη0 : η 0 = ⟨a, le_rfl, hab.le⟩ := η.map_bot' (fun _ ↦ bot_le) (fun u ↦ u.property.1)
  have hηtop : η ⊤ = ⟨b, hab.le, le_rfl⟩ := η.map_top' (fun _ ↦ le_top) (fun u ↦ u.property.2)
  have hLtilde_tconorm : IsTConorm Ltilde := by
    rw [isTConorm_iff]
    refine ⟨fun u v w ↦ ?_, fun u v ↦ ?_, fun u u' v v' hu hv ↦ ?_, fun u ↦ ?_⟩
    · simp [Ltilde, tconormRestrict_assoc]
    · simp [Ltilde, tconormRestrict_comm]
    · exact η.symm.monotone (tconormRestrict_mono hL ha hb (η.monotone hu) (η.monotone hv))
    · simp only [Ltilde, hη0, tconormRestrict_bot_left hL hc ha hb hab.le, η.symm_apply_apply]
  have hLtilde_cont : Continuous (Function.uncurry Ltilde) :=
    η.symm.continuous.comp ((continuous_tconormRestrict hL hc ha hb).comp
      (η.continuous.prodMap η.continuous))
  have hLtilde_arch : IsArchimedeanTConorm Ltilde := by
    rw [isArchimedeanTConorm_iff_forall_not_isIdempotentElem hLtilde_tconorm hLtilde_cont]
    intro u hu0 hutop huide
    have hηu_mem : (η u).val ∈ idempotentSet L := by
      have h1 := congrArg (fun z ↦ (η z).val) (isIdempotentElem_iff.mp huide)
      simpa [Ltilde] using h1
    exact hno (η u).val hηu_mem ⟨Subtype.coe_lt_coe.mpr (hη0 ▸ η.strictMono hu0),
      Subtype.coe_lt_coe.mpr (hηtop ▸ η.strictMono hutop)⟩
  have hIso : OrderedOpIso (tconormRestrict hL ha hb) Ltilde :=
    orderedOpIso_iff.mpr ⟨η.symm, isOrderedOpIso_iff.mpr fun u v ↦ by simp [Ltilde]⟩
  exact (ling_mostert_shields_archimedean hLtilde_tconorm hLtilde_cont hLtilde_arch).imp
    (hIso.trans ·) (hIso.trans ·)

/-- **Ling–Mostert–Shields block classification (`+` vs `⊕`)**: for every non-idempotent
`x : ℝ≥0∞` of a continuous t-conorm `L`, the restricted ordered monoid on
`Set.Icc (lowerIdempotent L x) (upperIdempotent L x)` is isomorphic either to `(ℝ≥0∞, tconormAdd)`
or to `(I, ⇑SNorm.lukasiewicz)`. -/
theorem ling_mostert_shields_block {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {x : ℝ≥0∞}
    (hx : ¬ IsIdempotentElem L x) :
    OrderedOpIso (tconormRestrict hL (lowerIdempotent_mem_idempotentSet hL hc x)
        (upperIdempotent_mem_idempotentSet hL hc x)) tconormAdd ∨
      OrderedOpIso (tconormRestrict hL (lowerIdempotent_mem_idempotentSet hL hc x)
        (upperIdempotent_mem_idempotentSet hL hc x)) (⇑SNorm.lukasiewicz) := by
  have hx_lt := (not_isIdempotentElem_iff_lt_enclosure hL hc).mp hx
  exact ling_mostert_shields_interval hL hc (lowerIdempotent_mem_idempotentSet hL hc x)
    (upperIdempotent_mem_idempotentSet hL hc x) (hx_lt.1.trans hx_lt.2)
    (not_mem_idempotentSet_between hL hc x)

/-- **Ling–Mostert–Shields block classification (`+` vs `W^*`)**: for every non-idempotent
`x : ℝ≥0∞` of a continuous t-conorm `L`, the restricted ordered monoid on
`Set.Icc (lowerIdempotent L x) (upperIdempotent L x)` is isomorphic either to `(ℝ≥0∞, tconormAdd)`
or to `(ℝ≥0∞, tconormLukasiewicz)`. -/
theorem ling_mostert_shields_block_lukasiewicz {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) {x : ℝ≥0∞}
    (hx : ¬ IsIdempotentElem L x) :
    OrderedOpIso (tconormRestrict hL (lowerIdempotent_mem_idempotentSet hL hc x)
        (upperIdempotent_mem_idempotentSet hL hc x)) tconormAdd ∨
      OrderedOpIso (tconormRestrict hL (lowerIdempotent_mem_idempotentSet hL hc x)
        (upperIdempotent_mem_idempotentSet hL hc x)) tconormLukasiewicz :=
  (ling_mostert_shields_block hL hc hx).imp id
    (fun h ↦ h.trans orderedOpIso_snormLukasiewicz_tconormLukasiewicz)

/-! ### 2. Dual Ling–Mostert–Shields Classification for Continuous T-Norms -/

private lemma orderedOpIso_of_dual {α β γ δ : Type*}
    [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    {op₁ : α → α → α} {op₁' : γ → γ → γ} {op₂ : β → β → β} {op₂' : δ → δ → δ}
    (e₁ : α ≃o γᵒᵈ) (e₂ : β ≃o δᵒᵈ)
    (h₁ : ∀ x y : α, ofDual (e₁ (op₁ x y)) = op₁' (ofDual (e₁ x)) (ofDual (e₁ y)))
    (h₂ : ∀ x y : β, ofDual (e₂ (op₂ x y)) = op₂' (ofDual (e₂ x)) (ofDual (e₂ y)))
    (hIso : OrderedOpIso op₁' op₂') : OrderedOpIso op₁ op₂ := by
  obtain ⟨Φ, hΦ⟩ := orderedOpIso_iff.mp hIso
  refine orderedOpIso_iff.mpr ⟨e₁.trans (Φ.dual.trans e₂.symm), isOrderedOpIso_iff.mpr fun x y ↦ ?_⟩
  apply e₂.injective; apply ofDual.injective
  have hL : ofDual (e₂ (e₁.trans (Φ.dual.trans e₂.symm) (op₁ x y))) =
      Φ (ofDual (e₁ (op₁ x y))) := by
    simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply, OrderIso.dual_apply, ofDual_toDual]
  have hR : ofDual (e₂ (op₂ (e₁.trans (Φ.dual.trans e₂.symm) x)
      (e₁.trans (Φ.dual.trans e₂.symm) y))) =
      op₂' (Φ (ofDual (e₁ x))) (Φ (ofDual (e₁ y))) := by rw [h₂]; simp
  rw [hL, h₁, hΦ.map_op, ← hR]

private noncomputable def negLogIccTo {a b : I} (u : Set.Icc a b) :
    (Set.Icc (negLogUnit b) (negLogUnit a))ᵒᵈ :=
  toDual ⟨negLogUnit u.val, Set.mem_Icc.mpr
    ⟨strictAnti_negLogUnit.le_iff_ge.mpr (Set.mem_Icc.mp u.property).2,
      strictAnti_negLogUnit.le_iff_ge.mpr (Set.mem_Icc.mp u.property).1⟩⟩

private noncomputable def negLogIccInv {a b : I}
    (v : (Set.Icc (negLogUnit b) (negLogUnit a))ᵒᵈ) : Set.Icc a b :=
  ⟨expNegUnit (ofDual v).val, Set.mem_Icc.mpr
    ⟨by simpa using strictAnti_expNegUnit.le_iff_ge.mpr (Set.mem_Icc.mp (ofDual v).property).2,
      by simpa using strictAnti_expNegUnit.le_iff_ge.mpr (Set.mem_Icc.mp (ofDual v).property).1⟩⟩

private noncomputable def negLogIccOrderIso {a b : I} :
    Set.Icc a b ≃o (Set.Icc (negLogUnit b) (negLogUnit a))ᵒᵈ where
  toFun := negLogIccTo; invFun := negLogIccInv
  left_inv u := by
    apply Subtype.ext; dsimp [negLogIccTo, negLogIccInv]; exact expNegUnit_negLogUnit u.val
  right_inv v := by
    apply toDual.injective; apply Subtype.ext
    dsimp [negLogIccTo, negLogIccInv]; exact negLogUnit_expNegUnit (ofDual v).val
  map_rel_iff' := fun {u v} ↦ by
    dsimp [negLogIccTo]
    rw [OrderDual.toDual_le_toDual, Subtype.mk_le_mk, strictAnti_negLogUnit.le_iff_ge]; rfl

private lemma negLogOrderIso_tnormProd (u v : I) :
    ofDual (negLogOrderIso (TNorm.product u v)) =
      tconormAdd (ofDual (negLogOrderIso u)) (ofDual (negLogOrderIso v)) := by
  rw [← tnormDual_product]; simp [tnormDual_def, expNegUnit_negLogUnit]

private lemma negLogOrderIso_tnormLukasiewicz (u v : I) :
    ofDual (negLogOrderIso (TNorm.lukasiewicz u v)) =
      tconormLukasiewicz (ofDual (negLogOrderIso u)) (ofDual (negLogOrderIso v)) := by
  rw [tconormLukasiewicz_def]; simp [tnormDual_def, expNegUnit_negLogUnit]

/-- **Ling–Mostert–Shields block classification for continuous t-norms**: for every
non-idempotent `x : I` of a continuous t-norm `T`, the restricted ordered monoid on
`Set.Icc (tnormLowerIdempotent T x) (tnormUpperIdempotent T x)` is isomorphic either to
`(I, ⇑TNorm.product)` or to `(I, ⇑TNorm.lukasiewicz)`. -/
theorem ling_mostert_shields_tnorm_block {T : I → I → I}
    (hT : IsTNorm T) (hc : Continuous (Function.uncurry T)) {x : I}
    (hx : ¬ IsIdempotentElem T x) :
    OrderedOpIso (tnormRestrict hT (tnormLowerIdempotent_mem_idempotentSet hT hc x)
        (tnormUpperIdempotent_mem_idempotentSet hT hc x)) (⇑TNorm.product) ∨
      OrderedOpIso (tnormRestrict hT (tnormLowerIdempotent_mem_idempotentSet hT hc x)
        (tnormUpperIdempotent_mem_idempotentSet hT hc x)) (⇑TNorm.lukasiewicz) := by
  have hL : IsTConorm (tnormDual T) := isTConorm_tnormDual_iff.mpr hT
  have hcL : Continuous (Function.uncurry (tnormDual T)) := continuous_tnormDual_iff.mpr hc
  have hy : ¬ IsIdempotentElem (tnormDual T) (negLogUnit x) := by
    rw [← mem_idempotentSet_iff, negLogUnit_mem_idempotentSet_tnormDual_iff, mem_idempotentSet_iff]
    exact hx
  have ha_eq : negLogUnit (tnormUpperIdempotent T x) =
      lowerIdempotent (tnormDual T) (negLogUnit x) := by
    rw [tnormUpperIdempotent_eq_expNegUnit, negLogUnit_expNegUnit]
  have hb_eq : negLogUnit (tnormLowerIdempotent T x) =
      upperIdempotent (tnormDual T) (negLogUnit x) := by
    rw [tnormLowerIdempotent_eq_expNegUnit, negLogUnit_expNegUnit]
  let e1 : Set.Icc (tnormLowerIdempotent T x) (tnormUpperIdempotent T x) ≃o
      (Set.Icc (lowerIdempotent (tnormDual T) (negLogUnit x))
        (upperIdempotent (tnormDual T) (negLogUnit x)))ᵒᵈ :=
    negLogIccOrderIso.trans (Set.orderIsoOfEq _ _ (by rw [ha_eq, hb_eq])).dual
  have he1_val : ∀ u, (ofDual (e1 u)).val = negLogUnit u.val := fun u ↦ rfl
  have h1 : ∀ u v, ofDual (e1 (tnormRestrict hT
      (tnormLowerIdempotent_mem_idempotentSet hT hc x)
      (tnormUpperIdempotent_mem_idempotentSet hT hc x) u v)) =
      tconormRestrict hL (lowerIdempotent_mem_idempotentSet hL hcL (negLogUnit x))
        (upperIdempotent_mem_idempotentSet hL hcL (negLogUnit x))
        (ofDual (e1 u)) (ofDual (e1 v)) := fun u v ↦ by
    apply Subtype.ext
    rw [he1_val, coe_tconormRestrict, coe_tnormRestrict, he1_val, he1_val, tnormDual_def,
      expNegUnit_negLogUnit, expNegUnit_negLogUnit]
  exact (ling_mostert_shields_block_lukasiewicz hL hcL hy).imp
    (orderedOpIso_of_dual e1 negLogOrderIso h1 negLogOrderIso_tnormProd)
    (orderedOpIso_of_dual e1 negLogOrderIso h1 negLogOrderIso_tnormLukasiewicz)

/-- **Ling–Mostert–Shields global representation for continuous t-norms**: a continuous t-norm `T`
on `unitInterval` having no nontrivial idempotents is isomorphic as an ordered monoid either to
`(I, ⇑TNorm.product)` or to `(I, ⇑TNorm.lukasiewicz)`. -/
theorem ling_mostert_shields_tnorm {T : I → I → I}
    (hT : IsTNorm T) (hc : Continuous (Function.uncurry T))
    (hNo : ∀ x : I, 0 < x → x < 1 → T x x ≠ x) :
    OrderedOpIso T (⇑TNorm.product) ∨ OrderedOpIso T (⇑TNorm.lukasiewicz) := by
  have hL : IsTConorm (tnormDual T) := isTConorm_tnormDual_iff.mpr hT
  have hcL : Continuous (Function.uncurry (tnormDual T)) := continuous_tnormDual_iff.mpr hc
  have hArch : IsArchimedeanTConorm (tnormDual T) := by
    rw [isArchimedeanTConorm_iff_forall_not_isIdempotentElem hL hcL]
    intro y hy0 hytop hy
    have hx_pos : 0 < expNegUnit y :=
      unitInterval.pos_iff_ne_zero.mpr (expNegUnit_ne_zero_iff.mpr hytop.ne)
    have hx_lt : expNegUnit y < 1 :=
      lt_of_le_of_ne unitInterval.le_one' fun h1 ↦ hy0.ne' (by simpa using congrArg negLogUnit h1)
    have hT_idem : T (expNegUnit y) (expNegUnit y) = expNegUnit y := by
      simpa [tnormDual_def, expNegUnit_negLogUnit] using
        congrArg expNegUnit (isIdempotentElem_iff.mp hy)
    exact hNo (expNegUnit y) hx_pos hx_lt hT_idem
  have h1 : ∀ u v : I,
      ofDual (negLogOrderIso (T u v)) =
        tnormDual T (ofDual (negLogOrderIso u)) (ofDual (negLogOrderIso v)) := fun u v ↦ by
    simp [tnormDual_def, expNegUnit_negLogUnit]
  exact (ling_mostert_shields_archimedean_lukasiewicz hL hcL hArch).imp
    (orderedOpIso_of_dual negLogOrderIso negLogOrderIso h1 negLogOrderIso_tnormProd)
    (orderedOpIso_of_dual negLogOrderIso negLogOrderIso h1 negLogOrderIso_tnormLukasiewicz)

/-! ### 3. Blockwise Characterization of Conditions `(LS)` and `(LCS)` -/

/-- Every continuous Archimedean t-conorm on `ℝ≥0∞` satisfies `(LCS)`. -/
theorem satisfiesLCS_of_isArchimedeanTConorm {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) : SatisfiesLCS L := by
  rw [satisfiesLCS_iff]; intro u u' v v' hu hv hfin
  exact (hL.mono_right u hv.le).trans_lt (hL.strictMono_left_of_lt_top hc hArch hu hfin)

private lemma exists_lt_diag_eq_of_orderedOpIso_snormLukasiewicz {α : Type*} [Preorder α]
    {op : α → α → α} {e : α ≃o I} (he : IsOrderedOpIso op (⇑SNorm.lukasiewicz) e) :
    ∃ u v : α, u < v ∧ op u u = e.symm 1 ∧ op v v = e.symm 1 := by
  let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let tq : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
  refine ⟨e.symm half, e.symm tq,
    e.symm.strictMono (Subtype.coe_lt_coe.mp (by change (1 : ℝ) / 2 < 3 / 4; norm_num)), ?_, ?_⟩
  · rw [← he.symm.map_op]; congr 1; apply Subtype.ext
    rw [SNorm.coe_lukasiewicz]; norm_num [half]
  · rw [← he.symm.map_op]; congr 1; apply Subtype.ext
    rw [SNorm.coe_lukasiewicz]; norm_num [tq]

/-- A continuous Archimedean t-conorm `L` satisfies `(LS)` if and only if `(ℝ≥0∞, L)` is
ordered-monoid isomorphic to `(ℝ≥0∞, tconormAdd)`. -/
theorem satisfiesLS_iff_orderedOpIso_tconormAdd_of_isArchimedean {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    SatisfiesLS L ↔ OrderedOpIso L tconormAdd := by
  constructor
  · intro hLS
    rcases ling_mostert_shields_archimedean hL hc hArch with hadd | hluk
    · exact hadd
    · obtain ⟨e, he⟩ := orderedOpIso_iff.mp hluk
      obtain ⟨u, v, huv, hu, hv⟩ := exists_lt_diag_eq_of_orderedOpIso_snormLukasiewicz he
      have hbad := satisfiesLS_iff.mp hLS huv huv; rw [hu, hv] at hbad; exact False.elim hbad.false
  · intro hiso
    obtain ⟨e, he⟩ := orderedOpIso_iff.mp hiso
    rw [satisfiesLS_iff]; intro u u' v v' hu hv
    have hadd := satisfiesLS_iff.mp satisfiesLS_tconormAdd (e.strictMono hu) (e.strictMono hv)
    rw [← he.map_op, ← he.map_op] at hadd; exact (e.lt_iff_lt).mp hadd

private lemma block_strict_of_tconormAdd {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) {a b u u' v v' : ℝ≥0∞} (ha : a ∈ idempotentSet L)
    (hb : b ∈ idempotentSet L) (hiso : OrderedOpIso (tconormRestrict hL ha hb) tconormAdd)
    (hu_mem : u ∈ Set.Ioo a b) (hv_mem : v ∈ Set.Ioo a b) (hu : u < u') (hv : v < v') :
    L u v < L u' v' := by
  obtain ⟨e, he⟩ := orderedOpIso_iff.mp hiso
  have hu_icc : u ∈ Set.Icc a b := ⟨hu_mem.1.le, hu_mem.2.le⟩
  have hv_icc : v ∈ Set.Icc a b := ⟨hv_mem.1.le, hv_mem.2.le⟩
  have he_top : e ⟨b, (hu_mem.1.trans hu_mem.2).le, le_rfl⟩ = ⊤ :=
    e.map_top' (fun z ↦ z.property.2) (fun _ ↦ le_top)
  have hLuv_lt_b : L u v < b := by
    have he_lt : e (tconormRestrict hL ha hb ⟨u, hu_icc⟩ ⟨v, hv_icc⟩) <
        e ⟨b, (hu_mem.1.trans hu_mem.2).le, le_rfl⟩ := by
      rw [he.map_op, tconormAdd_def, he_top]
      exact ENNReal.add_lt_top.mpr ⟨he_top ▸ e.strictMono (Subtype.coe_lt_coe.mp hu_mem.2),
        he_top ▸ e.strictMono (Subtype.coe_lt_coe.mp hv_mem.2)⟩
    rw [← coe_tconormRestrict hL ha hb ⟨u, hu_icc⟩ ⟨v, hv_icc⟩]
    exact Subtype.coe_lt_coe.mpr ((e.lt_iff_lt).mp he_lt)
  rcases le_or_gt b u' with hbu' | hu'b
  · exact hLuv_lt_b.trans_le (hbu'.trans (hL.le_left u' v'))
  rcases le_or_gt b v' with hbv' | hv'b
  · exact hLuv_lt_b.trans_le (hbv'.trans (hL.le_right u' v'))
  have hadd := satisfiesLS_iff.mp satisfiesLS_tconormAdd
    (e.strictMono (Subtype.coe_lt_coe.mp hu :
      (⟨u, hu_icc⟩ : Set.Icc a b) < ⟨u', (hu_mem.1.trans hu).le, hu'b.le⟩))
    (e.strictMono (Subtype.coe_lt_coe.mp hv :
      (⟨v, hv_icc⟩ : Set.Icc a b) < ⟨v', (hv_mem.1.trans hv).le, hv'b.le⟩))
  rw [← he.map_op, ← he.map_op] at hadd
  rw [← coe_tconormRestrict hL ha hb ⟨u, hu_icc⟩ ⟨v, hv_icc⟩,
    ← coe_tconormRestrict hL ha hb ⟨u', (hu_mem.1.trans hu).le, hu'b.le⟩
      ⟨v', (hv_mem.1.trans hv).le, hv'b.le⟩]
  exact Subtype.coe_lt_coe.mpr ((e.lt_iff_lt).mp hadd)

private lemma block_strict_of_snormLukasiewicz_lt_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) {a u u' v v' : ℝ≥0∞} (ha : a ∈ idempotentSet L)
    (htop : (⊤ : ℝ≥0∞) ∈ idempotentSet L) {e : Set.Icc a ⊤ ≃o I}
    (he : IsOrderedOpIso (tconormRestrict hL ha htop) (⇑SNorm.lukasiewicz) e)
    (hu_mem : u ∈ Set.Ioo a ⊤) (hv_mem : v ∈ Set.Ioo a ⊤)
    (hu : u < u') (hv : v < v') (hfin : L u' v' < ⊤) : L u v < L u' v' := by
  have hu_icc : u ∈ Set.Icc a ⊤ := ⟨hu_mem.1.le, le_top⟩
  have hv_icc : v ∈ Set.Icc a ⊤ := ⟨hv_mem.1.le, le_top⟩
  have hu'_icc : u' ∈ Set.Icc a ⊤ := ⟨(hu_mem.1.trans hu).le, le_top⟩
  have hv'_icc : v' ∈ Set.Icc a ⊤ := ⟨(hv_mem.1.trans hv).le, le_top⟩
  have he_top : e ⟨⊤, le_top, le_rfl⟩ = 1 :=
    e.map_top' (fun z ↦ z.property.2) (fun _ ↦ unitInterval.le_one')
  have hres_lt : tconormRestrict hL ha htop ⟨u', hu'_icc⟩ ⟨v', hv'_icc⟩ < ⟨⊤, le_top, le_rfl⟩ := by
    rw [← Subtype.coe_lt_coe, coe_tconormRestrict]; exact hfin
  have he_lt : e (tconormRestrict hL ha htop ⟨u', hu'_icc⟩ ⟨v', hv'_icc⟩) < 1 :=
    he_top ▸ e.strictMono hres_lt
  rw [he.map_op, ← Subtype.coe_lt_coe, SNorm.coe_lukasiewicz] at he_lt
  have hsum_lt : (e ⟨u', hu'_icc⟩ : ℝ) + (e ⟨v', hv'_icc⟩ : ℝ) < 1 := by
    by_contra hge; push Not at hge; rw [min_eq_left hge] at he_lt; exact he_lt.false
  have heu_lt : (e ⟨u, hu_icc⟩ : ℝ) < (e ⟨u', hu'_icc⟩ : ℝ) :=
    Subtype.coe_lt_coe.mpr (e.strictMono (Subtype.coe_lt_coe.mp hu))
  have hev_lt : (e ⟨v, hv_icc⟩ : ℝ) < (e ⟨v', hv'_icc⟩ : ℝ) :=
    Subtype.coe_lt_coe.mpr (e.strictMono (Subtype.coe_lt_coe.mp hv))
  have htrunc_lt : SNorm.lukasiewicz (e ⟨u, hu_icc⟩) (e ⟨v, hv_icc⟩) <
      SNorm.lukasiewicz (e ⟨u', hu'_icc⟩) (e ⟨v', hv'_icc⟩) := by
    rw [← Subtype.coe_lt_coe, SNorm.coe_lukasiewicz, SNorm.coe_lukasiewicz,
      min_eq_right (by linarith : (e ⟨u, hu_icc⟩ : ℝ) + (e ⟨v, hv_icc⟩ : ℝ) ≤ 1),
      min_eq_right hsum_lt.le]; linarith
  rw [← he.map_op, ← he.map_op] at htrunc_lt
  rw [← coe_tconormRestrict hL ha htop ⟨u, hu_icc⟩ ⟨v, hv_icc⟩,
    ← coe_tconormRestrict hL ha htop ⟨u', hu'_icc⟩ ⟨v', hv'_icc⟩]
  exact Subtype.coe_lt_coe.mpr ((e.lt_iff_lt).mp htrunc_lt)

/-- A continuous t-conorm `L` satisfies `(LS)` if and only if every non-idempotent block
`(a_x, b_x)` is ordered-monoid isomorphic to `(ℝ≥0∞, tconormAdd)`. -/
theorem satisfiesLS_iff_forall_block_orderedOpIso_tconormAdd {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) :
    SatisfiesLS L ↔ ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ¬ IsIdempotentElem L x →
      OrderedOpIso (tconormRestrict hL (lowerIdempotent_mem_idempotentSet hL hc x)
        (upperIdempotent_mem_idempotentSet hL hc x)) tconormAdd := by
  refine ⟨fun hLS x _ _ hx ↦ ?_, fun hblocks ↦ ?_⟩
  · rcases ling_mostert_shields_block hL hc hx with hadd | hluk
    · exact hadd
    · obtain ⟨e, he⟩ := orderedOpIso_iff.mp hluk
      obtain ⟨u, v, huv, hu, hv⟩ := exists_lt_diag_eq_of_orderedOpIso_snormLukasiewicz he
      have hbad := satisfiesLS_iff.mp hLS (Subtype.coe_lt_coe.mpr huv) (Subtype.coe_lt_coe.mpr huv)
      rw [show L u.val u.val = (e.symm 1).val from
          (coe_tconormRestrict _ _ _ u u).symm.trans (congrArg Subtype.val hu),
        show L v.val v.val = (e.symm 1).val from
          (coe_tconormRestrict _ _ _ v v).symm.trans (congrArg Subtype.val hv)] at hbad
      exact False.elim hbad.false
  · rw [satisfiesLS_iff]; intro u u' v v' hu hv
    rcases hL.exists_idempotent_between_or_mem_Ioo hc u v with
      ⟨e, he, hsep⟩ | ⟨hu_not, _, huIoo, hvIoo⟩
    · rw [hL.eq_max_of_le_idempotent_le hc he hsep]
      exact (max_lt_iff.mpr ⟨lt_max_of_lt_left hu, lt_max_of_lt_right hv⟩).trans_le
        (hL.max_le u' v')
    · exact block_strict_of_tconormAdd hL _ _
        (hblocks u ((bot_le : 0 ≤ lowerIdempotent L u).trans_lt huIoo.1)
          (huIoo.2.trans_le le_top) hu_not) huIoo hvIoo hu hv

/-- A continuous t-conorm `L` satisfies `(LCS)` if and only if every bounded non-idempotent block
`(a_x, b_x)` (`b_x < ⊤`) is ordered-monoid isomorphic to `(ℝ≥0∞, tconormAdd)`. -/
theorem satisfiesLCS_iff_forall_block_orderedOpIso_tconormAdd {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) :
    SatisfiesLCS L ↔ ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ¬ IsIdempotentElem L x →
      upperIdempotent L x < ⊤ → OrderedOpIso (tconormRestrict hL
        (lowerIdempotent_mem_idempotentSet hL hc x)
        (upperIdempotent_mem_idempotentSet hL hc x)) tconormAdd := by
  refine ⟨fun hLCS x _ _ hx hb_top ↦ ?_, fun hblocks ↦ ?_⟩
  · rcases ling_mostert_shields_block hL hc hx with hadd | hluk
    · exact hadd
    · obtain ⟨e, he⟩ := orderedOpIso_iff.mp hluk
      obtain ⟨u, v, huv, hu, hv⟩ := exists_lt_diag_eq_of_orderedOpIso_snormLukasiewicz he
      have hv' : L v.val v.val = (e.symm 1).val :=
        (coe_tconormRestrict _ _ _ v v).symm.trans (congrArg Subtype.val hv)
      have hbad := satisfiesLCS_iff.mp hLCS (Subtype.coe_lt_coe.mpr huv)
        (Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr huv))
        ((hv'.symm ▸ (e.symm 1).property.2).trans_lt hb_top)
      rw [show L u.val u.val = (e.symm 1).val from
          (coe_tconormRestrict _ _ _ u u).symm.trans (congrArg Subtype.val hu), hv'] at hbad
      exact False.elim hbad.false
  · rw [satisfiesLCS_iff]; intro u u' v v' hu hv hfin
    rcases hL.exists_idempotent_between_or_mem_Ioo hc u v with
      ⟨e, he, hsep⟩ | ⟨hu_not, _, huIoo, hvIoo⟩
    · rw [hL.eq_max_of_le_idempotent_le hc he hsep]
      exact (max_lt_iff.mpr ⟨lt_max_of_lt_left hu, lt_max_of_lt_right hv⟩).trans_le
        (hL.max_le u' v')
    · by_cases hb_top : upperIdempotent L u < ⊤
      · exact block_strict_of_tconormAdd hL _ _
          (hblocks u ((bot_le : 0 ≤ lowerIdempotent L u).trans_lt huIoo.1)
            (huIoo.2.trans_le le_top) hu_not hb_top) huIoo hvIoo hu hv
      · have hb_eq_top : upperIdempotent L u = ⊤ := top_le_iff.mp (not_lt.mp hb_top)
        have huIoo' : u ∈ Set.Ioo (lowerIdempotent L u) ⊤ := by rwa [← hb_eq_top]
        have hvIoo' : v ∈ Set.Ioo (lowerIdempotent L u) ⊤ := by rwa [← hb_eq_top]
        have hx_lt := (not_isIdempotentElem_iff_lt_enclosure hL hc).mp hu_not
        rcases ling_mostert_shields_interval hL hc (lowerIdempotent_mem_idempotentSet hL hc u)
            hL.top_mem_idempotentSet (hb_eq_top ▸ hx_lt.1.trans hx_lt.2)
            (fun e he ↦ hb_eq_top ▸ not_mem_idempotentSet_between hL hc u e he) with
          hadd | hluk
        · exact block_strict_of_tconormAdd hL _ _ hadd huIoo' hvIoo' hu hv
        · obtain ⟨e, he⟩ := orderedOpIso_iff.mp hluk
          exact block_strict_of_snormLukasiewicz_lt_top hL _ _ he huIoo' hvIoo' hu hv hfin

end ProbabilityTheory
