module

public import PaperLib.GroupTheory.Automorphism.HahnGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.RingTheory.HahnSeries.Lex

import Mathlib.Algebra.Order.Group.PiLex

/-!
# Lexicographic Order and Order-Preserving Automorphisms on Hahn Groups

This module equips `Lex (PaperLib.HahnProduct Γ A)` with its canonical lexicographic partial,
linear, and ordered additive group structures over a linearly ordered index set `Γ` with ordered
components `A γ`, establishes valuation-and-leading-entry characterizations of positivity and
absolute value, identifies `Lex R⟦Γ⟧` with `Lex (PaperLib.HahnProduct Γ (fun _ ↦ R))`,
transfers the lexicographic order to subgroups `G ≤ PaperLib.HahnProduct Γ A` via
`PaperLib.HahnProduct.lexSubgroup`, and defines the subgroup
`PaperLib.HahnProduct.oAutSubgroup G ≤ Multiplicative (AddAut G)` of order-preserving
automorphisms.

## Main declarations

- `PaperLib.HahnProduct.toLexAddEquiv`
- `PaperLib.HahnProduct.instPartialOrderLex`, `PaperLib.HahnProduct.lex_lt_iff`,
  `PaperLib.HahnProduct.lex_le_iff`
- `PaperLib.HahnProduct.instLinearOrderLex`, `PaperLib.HahnProduct.pos_iff_apply_valUntop_pos`,
  `PaperLib.HahnProduct.pos_iff_exists_valUntop_pos`,
  `PaperLib.HahnProduct.neg_iff_apply_valUntop_neg`
- `PaperLib.HahnProduct.instIsOrderedAddMonoidLex`, `PaperLib.HahnProduct.support_abs_lex`,
  `PaperLib.HahnProduct.val_abs_lex`, `PaperLib.HahnProduct.apply_valUntop_abs_lex`,
  `PaperLib.HahnProduct.abs_lex_lt_of_val_lt`
- `PaperLib.HahnProduct.hahnSeriesLexOrderAddEquiv`
- `PaperLib.HahnProduct.lexSubgroup`, `PaperLib.HahnProduct.mem_lexSubgroup_iff`,
  `PaperLib.HahnProduct.lexSubgroupEquiv`
- `PaperLib.HahnProduct.oAutSubgroup`, `PaperLib.HahnProduct.mem_oAutSubgroup_iff`,
  `PaperLib.HahnProduct.mem_oAutSubgroup_iff_pos`,
  `PaperLib.HahnProduct.oAutSubgroupMulEquivOrderAddMonoidIso`

## References

- H. Hahn, *Über die nichtarchimedischen Größensysteme*, Sitzungsber. Akad. Wiss. Wien 116
  (1907), 601–655.
- S. Kuhlmann, *Ordered Exponential Fields*, Fields Institute Monographs 12, AMS, 2000.
* Salma Kuhlmann, Michele Serra, *Automorphisms of valued Hahn groups*, arXiv:2302.06290 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.HahnProduct

open scoped HahnSeries PaperLib.OrderAddMonoidIso

section ToLexAddEquiv

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddZeroClass (A γ)]

/-- Canonical additive isomorphism between `HahnProduct Γ A` and `Lex (HahnProduct Γ A)`. -/
@[expose] def toLexAddEquiv : HahnProduct Γ A ≃+ Lex (HahnProduct Γ A) where
  toFun := toLex
  invFun := ofLex
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem toLexAddEquiv_apply (x : HahnProduct Γ A) : toLexAddEquiv x = toLex x := by
  rfl

@[simp]
theorem toLexAddEquiv_symm_apply (x : Lex (HahnProduct Γ A)) :
    toLexAddEquiv.symm x = ofLex x := by
  rfl

end ToLexAddEquiv

section PartialOrder

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, Zero (A γ)]
  [∀ γ, PartialOrder (A γ)]

/-- Lexicographic partial order on `Lex (HahnProduct Γ A)`, lifted from `Lex (∀ γ, A γ)`. -/
instance instPartialOrderLex : PartialOrder (Lex (HahnProduct Γ A)) :=
  PartialOrder.lift (fun x : Lex (HahnProduct Γ A) ↦ toLex (⇑(ofLex x)))
    (fun x y h ↦ by
      apply ofLex.injective
      exact coe_injective (toLex.injective h))

/-- Strict lexicographic inequality on `Lex (HahnProduct Γ A)` in terms of first differing
coordinates. -/
theorem lex_lt_iff (x y : Lex (HahnProduct Γ A)) :
    x < y ↔ ∃ γ : Γ, (∀ δ : Γ, δ < γ → ofLex x δ = ofLex y δ) ∧ ofLex x γ < ofLex y γ := by
  change (toLex (⇑(ofLex x)) : Lex (∀ γ, A γ)) < toLex (⇑(ofLex y)) ↔ _
  rfl

/-- Weak lexicographic inequality on `Lex (HahnProduct Γ A)`. -/
theorem lex_le_iff (x y : Lex (HahnProduct Γ A)) :
    x ≤ y ↔ x = y ∨ ∃ γ : Γ, (∀ δ : Γ, δ < γ → ofLex x δ = ofLex y δ) ∧ ofLex x γ < ofLex y γ := by
  rw [le_iff_eq_or_lt, lex_lt_iff]

end PartialOrder

section LinearOrder

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, Zero (A γ)]
  [∀ γ, LinearOrder (A γ)]

/-- Lexicographic total order on `Lex (HahnProduct Γ A)`, using well-orderedness of supports. -/
noncomputable instance instLinearOrderLex : LinearOrder (Lex (HahnProduct Γ A)) where
  le_total a b := by
    rcases eq_or_ne a b with rfl | hab
    · exact Or.inl le_rfl
    · have hne : ∃ γ : Γ, ofLex a γ ≠ ofLex b γ := by
        by_contra! hall
        exact hab (ofLex.injective (ext hall))
      let u : Set Γ := (ofLex a).support ∪ (ofLex b).support
      let v : Set Γ := { γ | ofLex a γ ≠ ofLex b γ }
      have hvu : v ⊆ u := by
        intro γ hγ
        rw [Set.mem_union, mem_support, mem_support]
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hγ (h.1.trans h.2.symm)
      have hv : v.IsWF := ((ofLex a).isWF_support.union (ofLex b).isWF_support).subset hvu
      let γ : Γ := hv.min hne
      have hlt (δ : Γ) (hδ : δ < γ) : ofLex a δ = ofLex b δ :=
        not_not.mp fun h' ↦ hv.not_lt_min hne h' hδ
      have hneγ : ofLex a γ ≠ ofLex b γ := hv.min_mem hne
      rcases lt_or_gt_of_ne hneγ with h | h
      · exact Or.inl (le_of_lt ((lex_lt_iff a b).mpr ⟨γ, hlt, h⟩))
      · exact Or.inr (le_of_lt ((lex_lt_iff b a).mpr ⟨γ, fun δ hδ ↦ (hlt δ hδ).symm, h⟩))
  toDecidableLE := Classical.decRel _

/-- A nonzero element `x : Lex (HahnProduct Γ A)` is strictly positive if and only if its
leading coefficient `(ofLex x) ((ofLex x).valUntop hx)` is strictly positive. -/
theorem pos_iff_apply_valUntop_pos {x : Lex (HahnProduct Γ A)} (hx : ofLex x ≠ 0) :
    0 < x ↔ 0 < ofLex x ((ofLex x).valUntop hx) := by
  rw [lex_lt_iff]
  constructor
  · rintro ⟨γ, hlt, hγ⟩
    have hγ0 : ofLex x γ ≠ 0 := by
      simpa only [ofLex_zero, zero_apply] using hγ.ne'
    have hle : (ofLex x).valUntop hx ≤ γ := valUntop_le_of_apply_ne_zero hx hγ0
    rcases eq_or_lt_of_le hle with hEq | hLt
    · cases hEq
      simpa only [ofLex_zero, zero_apply] using hγ
    · have h0 : (0 : A ((ofLex x).valUntop hx)) = ofLex x ((ofLex x).valUntop hx) := by
        simpa only [ofLex_zero, zero_apply] using hlt _ hLt
      exact False.elim (apply_valUntop_ne_zero hx h0.symm)
  · intro hpos
    refine ⟨(ofLex x).valUntop hx, fun δ hδ ↦ ?_, by simpa only [ofLex_zero, zero_apply] using hpos⟩
    simp [apply_eq_zero_of_lt_valUntop hx hδ]

/-- Characterization of `0 < x` in `Lex (HahnProduct Γ A)` via nonzeroness and positive leading
coefficient. -/
theorem pos_iff_exists_valUntop_pos (x : Lex (HahnProduct Γ A)) :
    0 < x ↔ ∃ hx : ofLex x ≠ 0, 0 < ofLex x ((ofLex x).valUntop hx) := by
  constructor
  · intro h
    have hx : ofLex x ≠ 0 := by
      intro h0
      rw [show x = 0 from ofLex.injective h0] at h
      exact lt_irrefl _ h
    exact ⟨hx, (pos_iff_apply_valUntop_pos hx).mp h⟩
  · rintro ⟨hx, hpos⟩
    exact (pos_iff_apply_valUntop_pos hx).mpr hpos

/-- A nonzero element `x : Lex (HahnProduct Γ A)` is strictly negative if and only if its
leading coefficient `(ofLex x) ((ofLex x).valUntop hx)` is strictly negative. -/
theorem neg_iff_apply_valUntop_neg {x : Lex (HahnProduct Γ A)} (hx : ofLex x ≠ 0) :
    x < 0 ↔ ofLex x ((ofLex x).valUntop hx) < 0 := by
  rw [lex_lt_iff]
  constructor
  · rintro ⟨γ, hlt, hγ⟩
    have hγ0 : ofLex x γ ≠ 0 := by
      simpa only [ofLex_zero, zero_apply] using hγ.ne
    have hle : (ofLex x).valUntop hx ≤ γ := valUntop_le_of_apply_ne_zero hx hγ0
    rcases eq_or_lt_of_le hle with hEq | hLt
    · cases hEq
      simpa only [ofLex_zero, zero_apply] using hγ
    · have h0 : ofLex x ((ofLex x).valUntop hx) = 0 := by
        simpa only [ofLex_zero, zero_apply] using hlt _ hLt
      exact False.elim (apply_valUntop_ne_zero hx h0)
  · intro hneg
    refine ⟨(ofLex x).valUntop hx, fun δ hδ ↦ ?_, by simpa only [ofLex_zero, zero_apply] using hneg⟩
    simp [apply_eq_zero_of_lt_valUntop hx hδ]

end LinearOrder

section OrderedAddMonoid

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommMonoid (A γ)]
  [∀ γ, PartialOrder (A γ)] [∀ γ, AddLeftStrictMono (A γ)]

/-- `Lex (HahnProduct Γ A)` is an ordered additive commutative monoid when each fiber is an
ordered additive commutative monoid with strict left monotonicity. -/
instance instIsOrderedAddMonoidLex : IsOrderedAddMonoid (Lex (HahnProduct Γ A)) where
  add_le_add_left a b hab c := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · apply le_of_lt
      rw [lex_lt_iff] at hlt ⊢
      obtain ⟨γ, hltγ, hγ⟩ := hlt
      refine ⟨γ, fun δ hδ ↦ ?_, ?_⟩
      · change ofLex a δ + ofLex c δ = ofLex b δ + ofLex c δ
        rw [hltγ δ hδ]
      · change ofLex a γ + ofLex c γ < ofLex b γ + ofLex c γ
        exact add_left_strictMono hγ

end OrderedAddMonoid

section OrderedAddGroup

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

@[simp]
theorem support_abs_lex (x : Lex (HahnProduct Γ A)) :
    (ofLex |x|).support = (ofLex x).support := by
  rcases le_total x 0 with hle | hge
  · rw [abs_eq_neg_self.mpr hle, ofLex_neg, support_neg]
  · rw [abs_eq_self.mpr hge]

@[simp]
theorem val_abs_lex (x : Lex (HahnProduct Γ A)) :
    (ofLex |x|).val = (ofLex x).val := by
  rcases le_total x 0 with hle | hge
  · rw [abs_eq_neg_self.mpr hle, ofLex_neg, val_neg]
  · rw [abs_eq_self.mpr hge]

/-- For nonzero `x`, `ofLex |x|` is nonzero. -/
theorem abs_lex_ne_zero {x : Lex (HahnProduct Γ A)} (hx : ofLex x ≠ 0) :
    ofLex |x| ≠ 0 := by
  intro h0
  have h1 : |x| = 0 := ofLex.injective (h0.trans ofLex_zero.symm)
  exact hx (congrArg ofLex (abs_eq_zero.mp h1))

/-- For nonzero `x : Lex (HahnProduct Γ A)`, `valUntop` of `|x|` equals `valUntop` of `x`. -/
theorem valUntop_abs_lex {x : Lex (HahnProduct Γ A)} (hx : ofLex x ≠ 0) :
    (ofLex |x|).valUntop (abs_lex_ne_zero hx) = (ofLex x).valUntop hx := by
  apply WithTop.coe_inj.mp
  rw [coe_valUntop, coe_valUntop, val_abs_lex]

/-- For nonzero `x : Lex (HahnProduct Γ A)`, the leading coefficient of `|x|` at `(ofLex x).valUntop
hx` equals `|x_{v(x)}|`. -/
theorem apply_valUntop_abs_lex {x : Lex (HahnProduct Γ A)} (hx : ofLex x ≠ 0) :
    ofLex |x| ((ofLex x).valUntop hx) = |ofLex x ((ofLex x).valUntop hx)| := by
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · have hneg : ofLex x ((ofLex x).valUntop hx) < 0 := (neg_iff_apply_valUntop_neg hx).mp hlt
    rw [abs_eq_neg_self.mpr hneg.le, abs_eq_neg_self.mpr hlt.le, ofLex_neg, neg_apply]
  · exact False.elim (hx (congrArg ofLex heq))
  · have hpos : 0 < ofLex x ((ofLex x).valUntop hx) := (pos_iff_apply_valUntop_pos hx).mp hgt
    rw [abs_eq_self.mpr hpos.le, abs_eq_self.mpr hgt.le]

/-- Strictly larger valuation implies strictly smaller absolute value in `Lex (HahnProduct Γ A)`. -/
theorem abs_lex_lt_of_val_lt {x y : Lex (HahnProduct Γ A)}
    (h : (ofLex y).val < (ofLex x).val) : |x| < |y| := by
  have hy : ofLex y ≠ 0 := by
    intro h0
    rw [h0, val_zero] at h
    exact not_top_lt h
  let γ := (ofLex y).valUntop hy
  have hxyγ : (γ : WithTop Γ) < (ofLex x).val := by
    rwa [coe_valUntop hy]
  have hxγ0 : ofLex x γ = 0 := apply_eq_zero_of_lt_val hxyγ
  have habs_x : ofLex |x| γ = 0 := by
    by_contra hne
    have hmem : γ ∈ (ofLex |x|).support := (mem_support _ _).mpr hne
    rw [support_abs_lex, mem_support] at hmem
    exact hmem hxγ0
  have habs_y_pos : 0 < ofLex |y| γ := by
    have h0 : 0 < |y| := abs_pos.mpr (fun h0 ↦ hy (congrArg ofLex h0))
    have hne : ofLex |y| ≠ 0 := abs_lex_ne_zero hy
    have hlead := (pos_iff_apply_valUntop_pos hne).mp h0
    rwa [valUntop_abs_lex hy] at hlead
  refine (lex_lt_iff |x| |y|).mpr ⟨γ, fun δ hδ ↦ ?_, by rw [habs_x]; exact habs_y_pos⟩
  have hδy : (δ : WithTop Γ) < (ofLex y).val := by
    rw [← coe_valUntop hy, WithTop.coe_lt_coe]
    exact hδ
  have hδx : (δ : WithTop Γ) < (ofLex x).val := hδy.trans h
  have hdx0 : ofLex |x| δ = 0 := by
    by_contra hne
    have hmem : δ ∈ (ofLex |x|).support := (mem_support _ _).mpr hne
    rw [support_abs_lex, mem_support] at hmem
    exact hmem (apply_eq_zero_of_lt_val hδx)
  have hdy0 : ofLex |y| δ = 0 := by
    by_contra hne
    have hmem : δ ∈ (ofLex |y|).support := (mem_support _ _).mpr hne
    rw [support_abs_lex, mem_support] at hmem
    exact hmem (apply_eq_zero_of_lt_val hδy)
  rw [hdx0, hdy0]

end OrderedAddGroup

section HahnSeriesBridge

variable {Γ R : Type*} [LinearOrder Γ] [AddCommMonoid R] [PartialOrder R]

/-- Ordered additive monoid isomorphism between `Lex R⟦Γ⟧` and
`Lex (HahnProduct Γ (fun _ ↦ R))`. -/
@[expose] def hahnSeriesLexOrderAddEquiv : Lex R⟦Γ⟧ ≃+o Lex (HahnProduct Γ (fun _ ↦ R)) where
  toFun x := toLex (hahnSeriesAddEquiv (ofLex x))
  invFun x := toLex (hahnSeriesAddEquiv.symm (ofLex x))
  left_inv x := toLex.injective (hahnSeriesAddEquiv.symm_apply_apply (ofLex x))
  right_inv x := toLex.injective (hahnSeriesAddEquiv.apply_symm_apply (ofLex x))
  map_add' x y := by
    apply ofLex.injective
    exact hahnSeriesAddEquiv.map_add (ofLex x) (ofLex y)
  map_le_map_iff' {a b} := by
    simp only [le_iff_eq_or_lt, HahnSeries.lt_iff, lex_lt_iff]
    constructor
    · rintro (heq | ⟨γ, hlt, hγ⟩)
      · exact Or.inl (ofLex.injective (hahnSeriesAddEquiv.injective (congrArg ofLex heq)))
      · exact Or.inr ⟨γ, fun δ hδ ↦ hlt δ hδ, hγ⟩
    · rintro (rfl | ⟨γ, hlt, hγ⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨γ, fun δ hδ ↦ hlt δ hδ, hγ⟩

@[simp]
theorem hahnSeriesLexOrderAddEquiv_apply (x : Lex R⟦Γ⟧) (γ : Γ) :
    ofLex (hahnSeriesLexOrderAddEquiv x) γ = (ofLex x).coeff γ := by
  rfl

@[simp]
theorem hahnSeriesLexOrderAddEquiv_symm_coeff
    (x : Lex (HahnProduct Γ (fun _ ↦ R))) (γ : Γ) :
    (ofLex (hahnSeriesLexOrderAddEquiv.symm x)).coeff γ = ofLex x γ := by
  rfl

end HahnSeriesBridge

section LexSubgroupAndOAut

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]

/-- View a subgroup `G ≤ HahnProduct Γ A` as a subgroup of `Lex (HahnProduct Γ A)`. -/
@[expose] def lexSubgroup (G : AddSubgroup (HahnProduct Γ A)) :
    AddSubgroup (Lex (HahnProduct Γ A)) :=
  G.comap toLexAddEquiv.symm.toAddMonoidHom

@[simp, grind =]
theorem mem_lexSubgroup_iff {G : AddSubgroup (HahnProduct Γ A)} {x : Lex (HahnProduct Γ A)} :
    x ∈ lexSubgroup G ↔ ofLex x ∈ G := Iff.rfl

/-- Canonical additive isomorphism between `G` and `lexSubgroup G`. -/
@[expose] def lexSubgroupEquiv (G : AddSubgroup (HahnProduct Γ A)) : G ≃+ lexSubgroup G where
  toFun g := ⟨toLex g.val, g.property⟩
  invFun g := ⟨ofLex g.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem lexSubgroupEquiv_apply (G : AddSubgroup (HahnProduct Γ A)) (g : G) :
    ((lexSubgroupEquiv G g : lexSubgroup G) : Lex (HahnProduct Γ A)) =
      toLex (g : HahnProduct Γ A) := by
  rfl

@[simp]
theorem lexSubgroupEquiv_symm_apply (G : AddSubgroup (HahnProduct Γ A)) (g : lexSubgroup G) :
    ((lexSubgroupEquiv G).symm g : HahnProduct Γ A) = ofLex (g : Lex (HahnProduct Γ A)) := by
  rfl

variable [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

/-- The subgroup `oAutSubgroup G ≤ Multiplicative (AddAut G)` consisting of lexicographic
order-preserving automorphisms of `G`. -/
@[expose] def oAutSubgroup (G : AddSubgroup (HahnProduct Γ A)) :
    Subgroup (Multiplicative (AddAut G)) where
  carrier := { σ | ∀ g : G, (0 : Lex (HahnProduct Γ A)) < toLex (g : HahnProduct Γ A) →
    (0 : Lex (HahnProduct Γ A)) < toLex ((σ.toAdd g : G) : HahnProduct Γ A) }
  one_mem' _ hg := hg
  mul_mem' {σ₁ σ₂} h₁ h₂ g hg := h₁ (σ₂.toAdd g) (h₂ g hg)
  inv_mem' {σ} hσ g hg := by
    have hle_or : (0 : Lex (HahnProduct Γ A)) < toLex ((σ⁻¹.toAdd g : G) : HahnProduct Γ A) ∨
        toLex ((σ⁻¹.toAdd g : G) : HahnProduct Γ A) ≤ (0 : Lex (HahnProduct Γ A)) :=
      lt_or_ge _ _
    rcases hle_or with hpos | hnonpos
    · exact hpos
    · exfalso
      rcases hnonpos.eq_or_lt with h0 | hneg
      · have h0' : (σ⁻¹.toAdd g : G) = 0 := Subtype.ext (ofLex.injective h0)
        have happly := congrArg (σ.toAdd) h0'
        rw [map_zero] at happly
        have hid : σ.toAdd (σ⁻¹.toAdd g) = g := by
          change (σ * σ⁻¹).toAdd g = g
          rw [mul_inv_cancel]
          rfl
        rw [hid] at happly
        rw [happly, ZeroMemClass.coe_zero, toLex_zero] at hg
        exact lt_irrefl _ hg
      · have hneg' : (0 : Lex (HahnProduct Γ A)) <
            toLex ((-σ⁻¹.toAdd g : G) : HahnProduct Γ A) := by
          rw [AddSubgroup.coe_neg, toLex_neg]
          exact neg_pos.mpr hneg
        have hpos' := hσ (-σ⁻¹.toAdd g) hneg'
        have hid : σ.toAdd (-σ⁻¹.toAdd g) = -g := by
          rw [map_neg]
          congr 1
          change (σ * σ⁻¹).toAdd g = g
          rw [mul_inv_cancel]
          rfl
        rw [hid, AddSubgroup.coe_neg, toLex_neg, neg_pos] at hpos'
        exact lt_asymm hg hpos'

/-- Unfolding characterization of `oAutSubgroup G` via preservation of strict positivity. -/
@[grind =]
theorem mem_oAutSubgroup_iff_pos {G : AddSubgroup (HahnProduct Γ A)}
    {σ : Multiplicative (AddAut G)} :
    σ ∈ oAutSubgroup G ↔
      ∀ g : G, (0 : Lex (HahnProduct Γ A)) < toLex (g : HahnProduct Γ A) →
        (0 : Lex (HahnProduct Γ A)) < toLex ((σ.toAdd g : G) : HahnProduct Γ A) := Iff.rfl

/-- Characterization of `σ ∈ oAutSubgroup G` via preservation and reflection of `≤` on
`lexSubgroup G`. -/
theorem mem_oAutSubgroup_iff {G : AddSubgroup (HahnProduct Γ A)}
    {σ : Multiplicative (AddAut G)} :
    σ ∈ oAutSubgroup G ↔
      ∀ x y : lexSubgroup G,
        x ≤ y ↔
          lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm x)) ≤
            lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm y)) := by
  constructor
  · intro hσ x y
    have hmono : ∀ u v : lexSubgroup G, u ≤ v →
        lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm u)) ≤
          lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm v)) := by
      intro u v huv
      rcases huv.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hpos : (0 : Lex (HahnProduct Γ A)) <
            toLex (((lexSubgroupEquiv G).symm (v - u) : G) : HahnProduct Γ A) := by
          simpa using sub_pos.mpr hlt
        have hres := hσ ((lexSubgroupEquiv G).symm (v - u)) hpos
        rw [map_sub, map_sub] at hres
        have hsub : (0 : Lex (HahnProduct Γ A)) <
            (lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm v)) :
              Lex (HahnProduct Γ A)) -
            (lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm u)) :
              Lex (HahnProduct Γ A)) := by
          simpa using hres
        exact (sub_pos.mp hsub).le
    refine ⟨fun huv ↦ hmono x y huv, fun hxy ↦ ?_⟩
    rcases le_total x y with h | h
    · exact h
    · have hyx := hmono y x h
      have heq := le_antisymm hxy hyx
      have hinj := (lexSubgroupEquiv G).injective heq
      have hinj' := σ.toAdd.injective hinj
      exact ((lexSubgroupEquiv G).symm.injective hinj').le
  · intro h x hx
    have hlt : (0 : lexSubgroup G) < lexSubgroupEquiv G x := hx
    have hle := (h 0 (lexSubgroupEquiv G x)).mp hlt.le
    have hne : lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm 0)) ≠
        lexSubgroupEquiv G (σ.toAdd ((lexSubgroupEquiv G).symm (lexSubgroupEquiv G x))) := by
      intro heq
      rw [map_zero, map_zero, map_zero, AddEquiv.symm_apply_apply] at heq
      have h0 : (0 : G) = σ.toAdd x := (lexSubgroupEquiv G).injective heq
      have hx0 : x = 0 := σ.toAdd.injective (by simpa using h0.symm)
      rw [hx0, ZeroMemClass.coe_zero, toLex_zero] at hx
      exact lt_irrefl _ hx
    have hlt' : (0 : lexSubgroup G) < lexSubgroupEquiv G (σ.toAdd x) := by
      simpa [map_zero] using lt_of_le_of_ne hle hne
    exact hlt'

/-- Canonical group isomorphism between `PaperLib.HahnProduct.oAutSubgroup G` and
`lexSubgroup G ≃+o lexSubgroup G`. -/
@[expose] def oAutSubgroupMulEquivOrderAddMonoidIso (G : AddSubgroup (HahnProduct Γ A)) :
    oAutSubgroup G ≃* (lexSubgroup G ≃+o lexSubgroup G) where
  toFun σ :=
    { toFun := fun x ↦ lexSubgroupEquiv G (σ.val.toAdd ((lexSubgroupEquiv G).symm x))
      invFun := fun x ↦ lexSubgroupEquiv G (σ.val.toAdd.symm ((lexSubgroupEquiv G).symm x))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ by simp
      map_le_map_iff' := fun {x y} ↦ (mem_oAutSubgroup_iff.mp σ.property x y).symm }
  invFun e :=
    ⟨Multiplicative.ofAdd
        ((lexSubgroupEquiv G).trans (e.toAddEquiv.trans (lexSubgroupEquiv G).symm)),
      by
        rw [mem_oAutSubgroup_iff]
        intro x y
        change x ≤ y ↔ e x ≤ e y
        exact (map_le_map_iff e).symm⟩
  left_inv σ := by
    ext g
    simp
  right_inv e := by
    ext x
    simp
  map_mul' σ₁ σ₂ := by
    ext x
    simp [OrderAddMonoidIso.mul_apply]

@[simp]
theorem oAutSubgroupMulEquivOrderAddMonoidIso_apply (G : AddSubgroup (HahnProduct Γ A))
    (σ : oAutSubgroup G) (x : lexSubgroup G) :
    oAutSubgroupMulEquivOrderAddMonoidIso G σ x =
      lexSubgroupEquiv G (σ.val.toAdd ((lexSubgroupEquiv G).symm x)) := by
  rfl

@[simp]
theorem oAutSubgroupMulEquivOrderAddMonoidIso_symm_apply (G : AddSubgroup (HahnProduct Γ A))
    (e : lexSubgroup G ≃+o lexSubgroup G) (g : G) :
    ((oAutSubgroupMulEquivOrderAddMonoidIso G).symm e : Multiplicative (AddAut G)).toAdd g =
      (lexSubgroupEquiv G).symm (e (lexSubgroupEquiv G g)) := by
  rfl

end LexSubgroupAndOAut

end PaperLib.HahnProduct
