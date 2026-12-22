module

public import PaperLib.Topology.Homotopy.HomotopyLimit

import TauCeti.Topology.Homotopy.Path

/-!
# Two-Dimensional Homotopy Assembly for Homotopy Pushouts

This module extends the topological homotopy pushout `HomotopyPushout f g`
(`PaperLib.Topology.Homotopy.HomotopyLimit`) with its $2$-dimensional homotopy assembly
principles, compactness preservation, and path-connectedness criterion.

Given continuous maps `f : C(A, X)` and `g : C(A, Y)` and two continuous maps
`Φ, Ψ : C(HomotopyPushout f g, Z)`, we assemble leg homotopies on `X` and `Y` together with a
compatible cylinder square `I × (I × A) → Z` into a homotopy `Φ.Homotopy Ψ` using the product
quotient property `HomotopyPushout.continuous_prod_iff`. When `A` is discrete, we convert
pointwise relative path homotopies on the gluing paths `HomotopyPushout.glue f g a` into a
continuous cylinder square via a closed quotient map `I × I → I × I` collapsing the top and
bottom edges to the diagonal corners `(0, 0)` and `(1, 1)`.

## Main declarations

* `HomotopyPushout.glue`, `HomotopyPushout.glue_apply`, `HomotopyPushout.commHomotopy_evalAt`,
  `HomotopyPushout.map_glue_desc`: canonical gluing paths `inl f g (f a) ⇝ inr f g (g a)` and
  their interaction with `HomotopyPushout.commHomotopy` and `HomotopyPushout.desc`.
* `HomotopyPushout.mkHomotopy`, `HomotopyPushout.mkHomotopy_inl`,
  `HomotopyPushout.mkHomotopy_inr`, `HomotopyPushout.mkHomotopy_mkCyl`: $2$-dimensional homotopy
  assembly out of `HomotopyPushout f g`.
* `HomotopyPushout.homotopic_of_pathHomotopic`,
  `HomotopyPushout.homotopic_of_symm_trans_pathHomotopic`: discrete path-square homotopy criteria
  for maps out of `HomotopyPushout f g`.
* `HomotopyPushout.compactSpace`, `HomotopyPushout.pathConnectedSpace`: compactness and
  path-connectedness of `HomotopyPushout f g`.
* `HomotopyPushout.nontrivial_and_pathConnectedSpace_id_punit`,
  `HomotopyPushout.nontrivial_and_not_pathConnectedSpace_pempty_punit`: positive and negative
  `[Nontrivial]` witnesses for path-connectedness.

## References

* Greg Langmead, *Discrete differential geometry in homotopy type theory*, arXiv:2504.20363
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology unitInterval

namespace HomotopyPushout

universe u v w z

/-! ### Gluing Paths -/

section GluingPaths

variable {A : Type u} {X : Type v} {Y : Type w} {Z : Type z}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Canonical gluing path `t ↦ mkCyl f g (t, a)` from `inl f g (f a)` to `inr f g (g a)`. -/
def glue (f : C(A, X)) (g : C(A, Y)) (a : A) :
    Path (inl f g (f a)) (inr f g (g a)) where
  toFun t := mkCyl f g (t, a)
  continuous_toFun := (mkCyl f g).continuous.comp (continuous_id.prodMk continuous_const)
  source' := mkCyl_zero a
  target' := mkCyl_one a

/-- Pointwise evaluation of `glue f g a` at `t : unitInterval`. -/
@[simp, grind =]
theorem glue_apply (f : C(A, X)) (g : C(A, Y)) (a : A) (t : I) :
    glue f g a t = mkCyl f g (t, a) := by
  rfl

/-- Evaluating `commHomotopy f g` at `a : A` recovers the gluing path `glue f g a`. -/
@[simp, grind =]
theorem commHomotopy_evalAt (f : C(A, X)) (g : C(A, Y)) (a : A) :
    (commHomotopy f g).evalAt a = glue f g a := by
  ext t
  rfl

/-- Mapping the gluing path `glue f g a` along `desc u v H` yields `H.evalAt a`. -/
@[simp, grind =]
theorem map_glue_desc {f : C(A, X)} {g : C(A, Y)}
    (u : C(X, Z)) (v : C(Y, Z)) (H : (u.comp f).Homotopy (v.comp g)) (a : A) :
    (glue f g a).map (desc u v H).continuous = H.evalAt a := by
  ext t
  rfl

end GluingPaths

/-! ### 2-Dimensional Homotopy Assembly -/

section TwoDimensional

private def sqLo (v : I) : ℝ := min 1 (2 * (v : ℝ))

private def sqHi (v : I) : ℝ := max 0 (2 * (v : ℝ) - 1)

private lemma sqLo_mem (v : I) : sqLo v ∈ I :=
  ⟨le_min zero_le_one (by linarith [v.property.1]), min_le_left _ _⟩

private lemma sqHi_mem (v : I) : sqHi v ∈ I :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [v.property.2])⟩

private lemma sqLo_add_sqHi (v : I) : sqLo v + sqHi v = 2 * (v : ℝ) := by
  simp only [sqLo, sqHi]
  rcases le_total 1 (2 * (v : ℝ)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

private lemma sqLo_eq_sqHi_iff (v : I) : sqLo v = sqHi v ↔ v = 0 ∨ v = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [sqLo, sqHi] at h
    rcases le_total 1 (2 * (v : ℝ)) with hv | hv
    · rw [min_eq_left hv, max_eq_right (by linarith)] at h
      exact Or.inr (Subtype.ext (by simp only [Icc.coe_one]; linarith))
    · rw [min_eq_right hv, max_eq_left (by linarith)] at h
      exact Or.inl (Subtype.ext (by simp only [Icc.coe_zero]; linarith))
  · rintro (rfl | rfl) <;> norm_num [sqLo, sqHi]

private def squareCollapse (q : I × I) : I × I :=
  (⟨(1 - (q.1 : ℝ)) * sqLo q.2 + (q.1 : ℝ) * sqHi q.2,
      convex_Icc (0 : ℝ) 1 (sqLo_mem q.2) (sqHi_mem q.2)
        (sub_nonneg.2 q.1.property.2) q.1.property.1 (sub_add_cancel 1 _)⟩,
    ⟨(1 - (q.1 : ℝ)) * sqHi q.2 + (q.1 : ℝ) * sqLo q.2,
      convex_Icc (0 : ℝ) 1 (sqHi_mem q.2) (sqLo_mem q.2)
        (sub_nonneg.2 q.1.property.2) q.1.property.1 (sub_add_cancel 1 _)⟩)

private lemma continuous_squareCollapse : Continuous squareCollapse := by
  unfold squareCollapse sqLo sqHi
  fun_prop

private lemma squareCollapse_coord_sum (q : I × I) :
    ((squareCollapse q).1 : ℝ) + ((squareCollapse q).2 : ℝ) = 2 * (q.2 : ℝ) := by
  change ((1 - (q.1 : ℝ)) * sqLo q.2 + (q.1 : ℝ) * sqHi q.2) +
      ((1 - (q.1 : ℝ)) * sqHi q.2 + (q.1 : ℝ) * sqLo q.2) = 2 * (q.2 : ℝ)
  have hsum := sqLo_add_sqHi q.2
  linear_combination hsum

private def squareSection (p : I × I) : I × I :=
  let s : ℝ := p.1
  let t : ℝ := p.2
  let v : I := ⟨(s +
      t) / 2, by linarith [p.1.property.1, p.2.property.1], by linarith [p.1.property.2,
          p.2.property.2]⟩
  if h1 : s + t ≤ 1 then
    if h0 : s + t = 0 then (0, v)
    else
      have hpos : 0 < s + t :=
          lt_of_le_of_ne (by linarith [p.1.property.1, p.2.property.1]) (Ne.symm h0)
      (⟨t / (s + t), div_nonneg p.2.property.1 hpos.le,
        (div_le_one hpos).2 (by linarith [p.1.property.1])⟩, v)
  else
    if h2 : s + t = 2 then (0, v)
    else
      have hlt2 : s + t < 2 := lt_of_le_of_ne (by linarith [p.1.property.2, p.2.property.2]) h2
      have hden : 0 < 2 - (s + t) := by linarith
      (⟨(1 - s) / (2 - (s + t)), div_nonneg (by linarith [p.1.property.2]) hden.le,
        (div_le_one hden).2 (by linarith [p.2.property.2])⟩, v)

private lemma squareCollapse_section (p : I × I) : squareCollapse (squareSection p) = p := by
  rcases p with ⟨⟨s, hs0, hs1⟩, ⟨t, ht0, ht1⟩⟩
  dsimp only [squareSection]
  split_ifs with h1 h0 h2
  · have hs : s = 0 := by linarith
    have ht : t = 0 := by linarith
    subst hs ht
    ext <;> norm_num [squareCollapse, sqLo, sqHi]
  · have hpos : s + t ≠ 0 := h0
    have hlo : sqLo ⟨(s + t) / 2, by linarith, by linarith⟩ = s + t := by
      simp only [sqLo]
      rw [show (2 : ℝ) * ((s + t) / 2) = s + t by ring, min_eq_right h1]
    have hhi : sqHi ⟨(s + t) / 2, by linarith, by linarith⟩ = 0 := by
      simp only [sqHi]
      rw [show (2 : ℝ) * ((s + t) / 2) - 1 = s + t - 1 by ring, max_eq_left (by linarith)]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (1 - t / (s + t)) * sqLo _ + t / (s + t) * sqHi _ = s
      rw [hlo, hhi]
      field_simp [hpos]
      ring
    · change (1 - t / (s + t)) * sqHi _ + t / (s + t) * sqLo _ = t
      rw [hlo, hhi]
      field_simp [hpos]
      ring
  · have hs : s = 1 := by linarith
    have ht : t = 1 := by linarith
    subst hs ht
    ext <;> norm_num [squareCollapse, sqLo, sqHi]
  · have hden : 2 - (s + t) ≠ 0 := by intro hd; exact h2 (by linarith)
    have hlo : sqLo ⟨(s + t) / 2, by linarith, by linarith⟩ = 1 := by
      simp only [sqLo]
      rw [show (2 : ℝ) * ((s + t) / 2) = s + t by ring, min_eq_left (by linarith)]
    have hhi : sqHi ⟨(s + t) / 2, by linarith, by linarith⟩ = s + t - 1 := by
      simp only [sqHi]
      rw [show (2 : ℝ) * ((s + t) / 2) - 1 = s + t - 1 by ring, max_eq_right (by linarith)]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (1 - (1 - s) / (2 - (s + t))) * sqLo _ + (1 - s) / (2 - (s + t)) * sqHi _ = s
      rw [hlo, hhi]
      field_simp [hden]
      ring
    · change (1 - (1 - s) / (2 - (s + t))) * sqHi _ + (1 - s) / (2 - (s + t)) * sqLo _ = t
      rw [hlo, hhi]
      field_simp [hden]
      ring

private lemma isQuotientMap_squareCollapse : IsQuotientMap squareCollapse :=
  continuous_squareCollapse.isClosedMap.isQuotientMap continuous_squareCollapse
    fun p ↦ ⟨squareSection p, squareCollapse_section p⟩

private lemma squareCollapse_eq_iff (q₁ q₂ : I × I) :
    squareCollapse q₁ = squareCollapse q₂ ↔
      q₁ = q₂ ∨ (q₁.2 = 0 ∧ q₂.2 = 0) ∨ (q₁.2 = 1 ∧ q₂.2 = 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hv_sum : 2 * (q₁.2 : ℝ) = 2 * (q₂.2 : ℝ) := by
      rw [← squareCollapse_coord_sum q₁, ← squareCollapse_coord_sum q₂, h]
    have hv : q₁.2 = q₂.2 := Subtype.ext (by linarith)
    by_cases h01 : q₁.2 = 0 ∨ q₁.2 = 1
    · rcases h01 with h0 | h1
      · exact Or.inr (Or.inl ⟨h0, hv ▸ h0⟩)
      · exact Or.inr (Or.inr ⟨h1, hv ▸ h1⟩)
    · have hne : sqLo q₁.2 ≠ sqHi q₁.2 := fun heq ↦ h01 ((sqLo_eq_sqHi_iff q₁.2).1 heq)
      have hfst : (1 - (q₁.1 : ℝ)) * sqLo q₁.2 + (q₁.1 : ℝ) * sqHi q₁.2 =
          (1 - (q₂.1 : ℝ)) * sqLo q₁.2 + (q₂.1 : ℝ) * sqHi q₁.2 := by
        have h1 := congrArg (fun p : I × I ↦ (p.1 : ℝ)) h
        simpa only [squareCollapse, ← hv] using h1
      have hmul : ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * (sqHi q₁.2 - sqLo q₁.2) = 0 := by linarith
      rcases mul_eq_zero.1 hmul with hu | hsub
      · exact Or.inl (Prod.ext (Subtype.ext (sub_eq_zero.1 hu)) hv)
      · exact absurd (sub_eq_zero.1 hsub).symm hne
  · rintro (rfl | ⟨h0₁, h0₂⟩ | ⟨h1₁, h1₂⟩)
    · rfl
    · rcases q₁ with ⟨u₁, v₁⟩
      rcases q₂ with ⟨u₂, v₂⟩
      dsimp only at h0₁ h0₂
      subst h0₁ h0₂
      ext <;> norm_num [squareCollapse, sqLo, sqHi]
    · rcases q₁ with ⟨u₁, v₁⟩
      rcases q₂ with ⟨u₂, v₂⟩
      dsimp only at h1₁ h1₂
      subst h1₁ h1₂
      ext <;> norm_num [squareCollapse, sqLo, sqHi]

private def continuousSquareOfPathHomotopy {Z : Type z} [TopologicalSpace Z]
    {z₀₀ z₀₁ z₁₀ z₁₁ : Z} {p₁ : Path z₀₀ z₁₀} {p₂ : Path z₀₁ z₁₁}
    {q₁ : Path z₀₀ z₀₁} {q₂ : Path z₁₀ z₁₁}
    (K : (p₁.trans q₂).Homotopy (q₁.trans p₂)) :
    {S : C(I × I, Z) //
      (∀ t : I, S (0, t) = q₁ t) ∧
      (∀ t : I, S (1, t) = q₂ t) ∧
      (∀ s : I, S (s, 0) = p₁ s) ∧
      (∀ s : I, S (s, 1) = p₂ s)} := by
  let SFun : I × I → Z := fun p ↦ K (squareSection p)
  have hK_eq : ∀ q₁' q₂' : I × I, squareCollapse q₁' = squareCollapse q₂' → K q₁' = K q₂' := by
    intro q₁' q₂' hcol
    rcases (squareCollapse_eq_iff q₁' q₂').1 hcol with rfl | ⟨h0₁, h0₂⟩ | ⟨h1₁, h1₂⟩
    · rfl
    · rw [← Prod.eta q₁', ← Prod.eta q₂', h0₁, h0₂, K.source, K.source]
    · rw [← Prod.eta q₁', ← Prod.eta q₂', h1₁, h1₂, K.target, K.target]
  have hSFun_comp : ∀ q : I × I, SFun (squareCollapse q) = K q := fun q ↦
    hK_eq _ _ (squareCollapse_section (squareCollapse q))
  have hSFun_cont : Continuous SFun :=
    isQuotientMap_squareCollapse.continuous_iff.2 (by
      have heq : SFun ∘ squareCollapse = K := funext hSFun_comp
      rw [heq]
      exact K.continuous)
  refine ⟨⟨SFun, hSFun_cont⟩, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · let v : I := ⟨(t : ℝ) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩
    have hcol : squareCollapse (1, v) = (0, t) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (1 - (1 : ℝ)) * sqLo v + (1 : ℝ) * sqHi v = 0
        simp only [sqHi, v]
        rw [max_eq_left (by linarith [t.property.2])]
        ring
      · change (1 - (1 : ℝ)) * sqHi v + (1 : ℝ) * sqLo v = t
        simp only [sqLo, v]
        rw [min_eq_right (by linarith [t.property.2])]
        ring
    change SFun (0, t) = q₁ t
    rw [← hcol, hSFun_comp, K.apply_one]
    exact Path.trans_apply_of_eq_two_mul q₁ p₂ t (by simp [v]; ring)
  · let v : I := ⟨(1 + (t : ℝ)) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩
    have hcol : squareCollapse (0, v) = (1, t) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (1 - (0 : ℝ)) * sqLo v + (0 : ℝ) * sqHi v = 1
        simp only [sqLo, v]
        rw [min_eq_left (by linarith [t.property.1])]
        ring
      · change (1 - (0 : ℝ)) * sqHi v + (0 : ℝ) * sqLo v = t
        simp only [sqHi, v]
        rw [max_eq_right (by linarith [t.property.1])]
        ring
    change SFun (1, t) = q₂ t
    rw [← hcol, hSFun_comp, K.apply_zero]
    exact Path.trans_apply_of_eq_two_mul_sub_one p₁ q₂ t (by simp [v]; ring)
  · let v : I := ⟨(s : ℝ) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩
    have hcol : squareCollapse (0, v) = (s, 0) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (1 - (0 : ℝ)) * sqLo v + (0 : ℝ) * sqHi v = s
        simp only [sqLo, v]
        rw [min_eq_right (by linarith [s.property.2])]
        ring
      · change (1 - (0 : ℝ)) * sqHi v + (0 : ℝ) * sqLo v = 0
        simp only [sqHi, v]
        rw [max_eq_left (by linarith [s.property.2])]
        ring
    change SFun (s, 0) = p₁ s
    rw [← hcol, hSFun_comp, K.apply_zero]
    exact Path.trans_apply_of_eq_two_mul p₁ q₂ s (by simp [v]; ring)
  · let v : I := ⟨(1 + (s : ℝ)) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩
    have hcol : squareCollapse (1, v) = (s, 1) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (1 - (1 : ℝ)) * sqLo v + (1 : ℝ) * sqHi v = s
        simp only [sqHi, v]
        rw [max_eq_right (by linarith [s.property.1])]
        ring
      · change (1 - (1 : ℝ)) * sqHi v + (1 : ℝ) * sqLo v = 1
        simp only [sqLo, v]
        rw [min_eq_left (by linarith [s.property.1])]
        ring
    change SFun (s, 1) = p₂ s
    rw [← hcol, hSFun_comp, K.apply_one]
    exact Path.trans_apply_of_eq_two_mul_sub_one q₁ p₂ s (by simp [v]; ring)

variable {A : Type u} {X : Type v} {Y : Type w} {Z : Type z}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(A, X)} {g : C(A, Y)}

/-- **$2$-dimensional universal homotopy assembly** out of `HomotopyPushout f g`.
Given maps `Φ, Ψ : C(HomotopyPushout f g, Z)`, leg homotopies
`HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g))` and
`HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g))`, and a continuous cylinder square
`S : C(I × (I × A), Z)` agreeing with `Φ ∘ mkCyl`, `Ψ ∘ mkCyl`, `HX`, and `HY` along the four
faces, descending fiberwise via `desc` and applying `continuous_prod_iff` produces a homotopy
`Φ.Homotopy Ψ` without any separation or local compactness assumptions on `A`, `X`, `Y`, or `Z`. -/
def mkHomotopy {Φ Ψ : C(HomotopyPushout f g, Z)}
    (HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g)))
    (HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g)))
    (S : C(I × (I × A), Z))
    (hS0 : ∀ (t : I) (a : A), S (0, (t, a)) = Φ (mkCyl f g (t, a)))
    (hS1 : ∀ (t : I) (a : A), S (1, (t, a)) = Ψ (mkCyl f g (t, a)))
    (hSX : ∀ (s : I) (a : A), S (s, (0, a)) = HX (s, f a))
    (hSY : ∀ (s : I) (a : A), S (s, (1, a)) = HY (s, g a)) :
    Φ.Homotopy Ψ where
  toFun p :=
    desc
      ⟨fun x ↦ HX (p.1, x), HX.continuous.comp (continuous_const.prodMk continuous_id)⟩
      ⟨fun y ↦ HY (p.1, y), HY.continuous.comp (continuous_const.prodMk continuous_id)⟩
      { toFun := fun q ↦ S (p.1, q)
        continuous_toFun := S.continuous.comp (continuous_const.prodMk continuous_id)
        map_zero_left := fun a ↦ hSX p.1 a
        map_one_left := fun a ↦ hSY p.1 a }
      p.2
  continuous_toFun := continuous_prod_iff.2 ⟨S.continuous, HX.continuous, HY.continuous⟩
  map_zero_left := ind (fun q ↦ hS0 q.1 q.2) HX.apply_zero HY.apply_zero
  map_one_left := ind (fun q ↦ hS1 q.1 q.2) HX.apply_one HY.apply_one

/-- Evaluation of `mkHomotopy` on `(s, inl f g x)`. -/
@[simp, grind =]
theorem mkHomotopy_inl {Φ Ψ : C(HomotopyPushout f g, Z)}
    (HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g)))
    (HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g)))
    (S : C(I × (I × A), Z))
    (hS0 : ∀ (t : I) (a : A), S (0, (t, a)) = Φ (mkCyl f g (t, a)))
    (hS1 : ∀ (t : I) (a : A), S (1, (t, a)) = Ψ (mkCyl f g (t, a)))
    (hSX : ∀ (s : I) (a : A), S (s, (0, a)) = HX (s, f a))
    (hSY : ∀ (s : I) (a : A), S (s, (1, a)) = HY (s, g a))
    (s : I) (x : X) :
    mkHomotopy HX HY S hS0 hS1 hSX hSY (s, inl f g x) = HX (s, x) := by
  rfl

/-- Evaluation of `mkHomotopy` on `(s, inr f g y)`. -/
@[simp, grind =]
theorem mkHomotopy_inr {Φ Ψ : C(HomotopyPushout f g, Z)}
    (HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g)))
    (HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g)))
    (S : C(I × (I × A), Z))
    (hS0 : ∀ (t : I) (a : A), S (0, (t, a)) = Φ (mkCyl f g (t, a)))
    (hS1 : ∀ (t : I) (a : A), S (1, (t, a)) = Ψ (mkCyl f g (t, a)))
    (hSX : ∀ (s : I) (a : A), S (s, (0, a)) = HX (s, f a))
    (hSY : ∀ (s : I) (a : A), S (s, (1, a)) = HY (s, g a))
    (s : I) (y : Y) :
    mkHomotopy HX HY S hS0 hS1 hSX hSY (s, inr f g y) = HY (s, y) := by
  rfl

/-- Evaluation of `mkHomotopy` on `(s, mkCyl f g (t, a))`. -/
@[simp, grind =]
theorem mkHomotopy_mkCyl {Φ Ψ : C(HomotopyPushout f g, Z)}
    (HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g)))
    (HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g)))
    (S : C(I × (I × A), Z))
    (hS0 : ∀ (t : I) (a : A), S (0, (t, a)) = Φ (mkCyl f g (t, a)))
    (hS1 : ∀ (t : I) (a : A), S (1, (t, a)) = Ψ (mkCyl f g (t, a)))
    (hSX : ∀ (s : I) (a : A), S (s, (0, a)) = HX (s, f a))
    (hSY : ∀ (s : I) (a : A), S (s, (1, a)) = HY (s, g a))
    (s t : I) (a : A) :
    mkHomotopy HX HY S hS0 hS1 hSX hSY (s, mkCyl f g (t, a)) = S (s, (t, a)) := by
  rfl

/-- **Path-homotopy square criterion for discrete indexing spaces:** when `A` has the discrete
topology, leg homotopies `HX` on `X` and `HY` on `Y` extend to a global homotopy `Φ.Homotopic Ψ`
as soon as for every `a : A` the concatenated path `(HX.evalAt (f a)).trans (Ψ ∘ glue f g a)` is
homotopic rel endpoints to `(Φ ∘ glue f g a).trans (HY.evalAt (g a))`. -/
theorem homotopic_of_pathHomotopic [DiscreteTopology A]
    {Φ Ψ : C(HomotopyPushout f g, Z)}
    (HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g)))
    (HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g)))
    (hsq : ∀ a : A,
      ((HX.evalAt (f a)).trans ((glue f g a).map Ψ.continuous)).Homotopic
        (((glue f g a).map Φ.continuous).trans (HY.evalAt (g a)))) :
    Φ.Homotopic Ψ := by
  let sqFam : A → C(I × I, Z) := fun a ↦ (continuousSquareOfPathHomotopy (hsq a).some).val
  have hsqFam_cont : Continuous sqFam := continuous_of_discreteTopology
  let S : C(I × (I × A), Z) :=
    ⟨fun q ↦ sqFam q.2.2 (q.1, q.2.1),
      continuous_eval.comp ((hsqFam_cont.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))⟩
  refine ⟨mkHomotopy HX HY S
    (fun t a ↦ (continuousSquareOfPathHomotopy (hsq a).some).property.1 t)
    (fun t a ↦ (continuousSquareOfPathHomotopy (hsq a).some).property.2.1 t)
    (fun s a ↦ (continuousSquareOfPathHomotopy (hsq a).some).property.2.2.1 s)
    (fun s a ↦ (continuousSquareOfPathHomotopy (hsq a).some).property.2.2.2 s)⟩

/-- Inverted-edge path-over variant of `homotopic_of_pathHomotopic`: when `[DiscreteTopology A]`
and `((Φ ∘ glue f g a).symm.trans ((HX.evalAt (f a)).trans (Ψ ∘ glue f g a)))` is homotopic rel
endpoints to `HY.evalAt (g a)` for every `a : A`, `Φ` is homotopic to `Ψ`. -/
theorem homotopic_of_symm_trans_pathHomotopic [DiscreteTopology A]
    {Φ Ψ : C(HomotopyPushout f g, Z)}
    (HX : (Φ.comp (inl f g)).Homotopy (Ψ.comp (inl f g)))
    (HY : (Φ.comp (inr f g)).Homotopy (Ψ.comp (inr f g)))
    (hsq : ∀ a : A,
      (((glue f g a).map Φ.continuous).symm.trans
        ((HX.evalAt (f a)).trans ((glue f g a).map Ψ.continuous))).Homotopic
          (HY.evalAt (g a))) :
    Φ.Homotopic Ψ := by
  refine homotopic_of_pathHomotopic HX HY fun a ↦ ?_
  let q₁ := (glue f g a).map Φ.continuous
  let m := (HX.evalAt (f a)).trans ((glue f g a).map Ψ.continuous)
  have hcancel : (q₁.trans (q₁.symm.trans m)).Homotopic m :=
    ((Path.Homotopic.trans_assoc q₁ q₁.symm m).symm.trans
      ((Path.Homotopic.trans_symm q₁).hcomp (.refl m))).trans (Path.Homotopic.refl_trans m)
  exact hcancel.symm.trans ((Path.Homotopic.refl q₁).hcomp (hsq a))

end TwoDimensional

/-! ### Compactness, Path-Connectedness, and Sharpness Witnesses -/

section TopologicalProperties

variable {A : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- The homotopy pushout of compact spaces along a compact indexing space is compact. -/
theorem compactSpace (f : C(A, X)) (g : C(A, Y))
    [CompactSpace A] [CompactSpace X] [CompactSpace Y] :
    CompactSpace (HomotopyPushout f g) :=
  ⟨by
    have hsurj : Function.Surjective
        (Sum.elim (⇑(mkCyl f g)) (Sum.elim (⇑(inl f g)) (⇑(inr f g)))) :=
      isQuotientMap_sumElim.surjective
    rw [← hsurj.range_eq]
    exact isCompact_range
      ((mkCyl f g).continuous.sumElim ((inl f g).continuous.sumElim (inr f g).continuous))⟩

/-- When `A` is nonempty and `X`, `Y` are path-connected, `HomotopyPushout f g` is
path-connected. -/
theorem pathConnectedSpace (f : C(A, X)) (g : C(A, Y))
    [Nonempty A] [PathConnectedSpace X] [PathConnectedSpace Y] :
    PathConnectedSpace (HomotopyPushout f g) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine PathConnectedSpace.mk ⟨inl f g (f a₀)⟩ ?_
  have joined_base : ∀ z : HomotopyPushout f g, Joined (inl f g (f a₀)) z := by
    intro z
    refine ind (fun q ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_) z
    · have hleft : Joined (inl f g (f a₀)) (inl f g (f q.2)) :=
        (PathConnectedSpace.joined (f a₀) (f q.2)).map (inl f g).continuous
      refine hleft.trans ⟨{
        toFun := fun s ↦ mkCyl f g (⟨(s : ℝ) *
            (q.1 : ℝ), unitInterval.mul_mem s.property q.1.property⟩, q.2)
        continuous_toFun := (mkCyl f g).continuous.comp
          (((continuous_subtypeVal.mul continuous_const).subtype_mk _).prodMk continuous_const)
        source' := by
          rw [← mkCyl_zero q.2]
          exact congrArg (mkCyl f g) (Prod.ext (Subtype.ext (zero_mul _)) rfl)
        target' := congrArg (mkCyl f g) (Prod.ext (Subtype.ext (one_mul _)) rfl) }⟩
    · exact (PathConnectedSpace.joined (f a₀) x).map (inl f g).continuous
    · exact Joined.trans ⟨glue f g a₀⟩
        ((PathConnectedSpace.joined (g a₀) y).map (inr f g).continuous)
  intro z₁ z₂
  exact (joined_base z₁).symm.trans (joined_base z₂)

/-- Positive `[Nontrivial]` witness: the homotopy pushout of `PUnit ← PUnit → PUnit` along
identity maps is both nontrivial and path-connected. -/
theorem nontrivial_and_pathConnectedSpace_id_punit :
    Nontrivial
        (HomotopyPushout (ContinuousMap.id PUnit.{u + 1}) (ContinuousMap.id PUnit.{u + 1})) ∧
      PathConnectedSpace
        (HomotopyPushout (ContinuousMap.id PUnit.{u + 1}) (ContinuousMap.id PUnit.{u + 1})) := by
  let f₀ : C(PUnit.{u + 1}, PUnit.{u + 1}) := ContinuousMap.id PUnit.{u + 1}
  refine ⟨⟨inl f₀ f₀ PUnit.unit, inr f₀ f₀ PUnit.unit, inl_ne_inr _ _⟩,
    pathConnectedSpace f₀ f₀⟩

/-- Negative `[Nontrivial]` witness: when the indexing space is `PEmpty` and both legs are
`PUnit`, `HomotopyPushout f g` is nontrivial and fails to be path-connected, showing sharpness of
`[Nonempty A]` in `pathConnectedSpace`. -/
theorem nontrivial_and_not_pathConnectedSpace_pempty_punit
    (f g : C(PEmpty.{u + 1}, PUnit.{v + 1})) :
    Nontrivial (HomotopyPushout f g) ∧ ¬ PathConnectedSpace (HomotopyPushout f g) := by
  let sep : C(HomotopyPushout f g, Bool) :=
    desc (ContinuousMap.const PUnit.{v + 1} false) (ContinuousMap.const PUnit.{v + 1} true)
      ⟨⟨fun p ↦ p.2.elim, continuous_iff_continuousAt.2 fun p ↦ p.2.elim⟩,
        fun a ↦ a.elim, fun a ↦ a.elim⟩
  refine ⟨⟨inl f g PUnit.unit, inr f g PUnit.unit, inl_ne_inr _ _⟩, fun hpc ↦ ?_⟩
  have hconn : ConnectedSpace (HomotopyPushout f g) := hpc.connectedSpace
  have hpre : IsPreconnected (Set.univ : Set (HomotopyPushout f g)) := isPreconnected_univ
  have himg : (sep '' Set.univ).Subsingleton :=
    (hpre.image sep sep.continuous.continuousOn).subsingleton
  exact Bool.false_ne_true
    (himg ⟨inl f g PUnit.unit, trivial, rfl⟩ ⟨inr f g PUnit.unit, trivial, rfl⟩)

end TopologicalProperties

end HomotopyPushout
