module

public import PaperLib.Combinatorics.PlanarDistance.BisectorEnergy

/-!
# Pruning Rich Lines and Circles from Isosceles Triple Counts

Over any field `F` with `(2 : F) ≠ 0`, removing from a finite set `A ⊆ F × F` a subset `C` that
lies on one affine line or on one circle `planarNormSq (x - g) = t` (any `t`, isotropic cases
included) loses at most `13 * |A| ^ 2` non-isotropic isosceles triples. Iterating this removes
every line and circle with more than `k` points at a total cost of `13 * |A| ^ 3 / k`.

These are the arbitrary-field forms of Lemmas 13 and 14 of Murphy–Petridis–Pham–Rudnev–Stevens,
*On the pinned distances problem in positive characteristic*, J. Lond. Math. Soc. **105** (2022),
469–499 (arXiv 2003.00510). The paper's constant `8` becomes `13` here because the count below
splits the extra triples by which vertex lies in `C`.

The geometric input is one fact: three distinct collinear points on a common circle force the
circle to have radius `0` and the line to be isotropic
(`isotropic_of_collinear_concyclic`).

## Main declarations

- `PlanarDistance.OnLineOrCircle`, `PlanarDistance.IsoTriple`.
- `PlanarDistance.card_filter_bisector_and_circle_le_two`: a non-isotropic perpendicular bisector
  meets any circle in at most two points of a finite set.
- `PlanarDistance.isoscelesTriples_le_sdiff_add`: Lemma 13.
- `PlanarDistance.exists_subset_isoscelesTriples_mul_le`: Lemma 14.
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence

section Defs

variable {F : Type*} [Field F]

/-- `C` lies on one affine line, or on one circle `planarNormSq (x - g) = t` for some centre `g`
and some `t` (possibly `0`). -/
@[expose] def OnLineOrCircle (C : Finset (F × F)) : Prop :=
  (∃ ℓ : AffineLine F, ∀ x ∈ C, ℓ.mem x) ∨
    ∃ g : F × F, ∃ t : F, ∀ x ∈ C, planarNormSq (x - g) = t

/-- The non-isotropic isosceles condition with apex `a` and base `b c`, as counted by
`isoscelesTriples`. -/
abbrev IsoTriple (a b c : F × F) : Prop :=
  planarNormSq (a - b) = planarNormSq (a - c) ∧ planarNormSq (b - c) ≠ 0

end Defs

section Geometry

variable {F : Type*} [Field F]

private lemma normDiff_sub_normDiff (x y b c : F × F) :
    planarNormSq (x - b) - planarNormSq (x - c) - (planarNormSq (y - b) - planarNormSq (y - c)) =
      -2 * planarDot (x - y) (b - c) := by
  simp only [planarNormSq_def, planarDot_def, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma planarDot_eq_zero_of_normDiff_eq (h2 : (2 : F) ≠ 0) {x y b c : F × F}
    (h : planarNormSq (x - b) - planarNormSq (x - c) =
      planarNormSq (y - b) - planarNormSq (y - c)) :
    planarDot (x - y) (b - c) = 0 := by
  have key := normDiff_sub_normDiff x y b c
  rw [h, sub_self] at key
  have h' : (2 : F) * planarDot (x - y) (b - c) = 0 := by linear_combination key
  exact (mul_eq_zero.mp h').resolve_left h2

private lemma crs_eq_zero_of_planarDot_eq_zero {n u v : F × F} (hn : n ≠ 0)
    (hu : planarDot u n = 0) (hv : planarDot v n = 0) : u.1 * v.2 - u.2 * v.1 = 0 := by
  rw [planarDot_def] at hu hv
  by_cases h1 : n.1 = 0
  · have h2 : n.2 ≠ 0 := fun h ↦ hn (Prod.ext_iff.mpr ⟨by simp [h1], by simp [h]⟩)
    have key : (u.1 * v.2 - u.2 * v.1) * n.2 = 0 := by linear_combination u.1 * hv - v.1 * hu
    exact (mul_eq_zero.mp key).resolve_right h2
  · have key : (u.1 * v.2 - u.2 * v.1) * n.1 = 0 := by linear_combination v.2 * hu - u.2 * hv
    exact (mul_eq_zero.mp key).resolve_right h1

private lemma exists_eq_smul_of_crs_eq_zero {u v : F × F} (hu : u ≠ 0)
    (h : u.1 * v.2 - u.2 * v.1 = 0) : ∃ s : F, v = s • u := by
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h' ↦ hu (Prod.ext_iff.mpr ⟨by simp [h1], by simp [h']⟩)
    have hv1 : v.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp [hv1, h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination h

/-- Three distinct collinear points on a common circle `planarNormSq (· - g) = t` force the
circle to have `t = 0` and the line through them to be isotropic. -/
theorem isotropic_of_collinear_concyclic (h2 : (2 : F) ≠ 0) {x y z g : F × F} {t : F}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcol : (y - x).1 * (z - x).2 - (y - x).2 * (z - x).1 = 0)
    (hx : planarNormSq (x - g) = t) (hy : planarNormSq (y - g) = t)
    (hz : planarNormSq (z - g) = t) :
    planarNormSq (y - x) = 0 ∧ t = 0 := by
  have hu : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨s, hs⟩ := exists_eq_smul_of_crs_eq_zero hu hcol
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hs
    exact hxz hs.symm
  have hs1 : s - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, one_smul, sub_left_inj] at hs
    exact hyz hs.symm
  have hz1 : z.1 = x.1 + s * (y.1 - x.1) := by
    have := congrArg Prod.fst hs
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
    linear_combination this
  have hz2 : z.2 = x.2 + s * (y.2 - x.2) := by
    have := congrArg Prod.snd hs
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
    linear_combination this
  have hu' : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu (Prod.ext_iff.mpr ⟨by simp [hc.1], by simp [hc.2]⟩)
  simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at hx hy hz ⊢
  rw [hz1, hz2] at hz
  have key : s * (s - 1) * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) = 0 := by
    linear_combination hz - hx - s * (hy - hx)
  have hN : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 = 0 :=
    (mul_eq_zero.mp key).resolve_left (mul_ne_zero hs0 hs1)
  have hD2 : 2 * ((x.1 - g.1) * (y.1 - x.1) + (x.2 - g.2) * (y.2 - x.2)) = 0 := by
    linear_combination hy - hx - hN
  have hD : (x.1 - g.1) * (y.1 - x.1) + (x.2 - g.2) * (y.2 - x.2) = 0 :=
    (mul_eq_zero.mp hD2).resolve_left h2
  have hK2 : ((x.2 - g.2) * (y.1 - x.1) - (x.1 - g.1) * (y.2 - x.2)) ^ 2 = 0 := by
    linear_combination ((x.1 - g.1) ^ 2 + (x.2 - g.2) ^ 2) * hN -
      ((x.1 - g.1) * (y.1 - x.1) + (x.2 - g.2) * (y.2 - x.2)) * hD
  have hK : (x.2 - g.2) * (y.1 - x.1) - (x.1 - g.1) * (y.2 - x.2) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp hK2
  refine ⟨hN, ?_⟩
  rw [← hx]
  rcases hu' with h1 | h1
  · have e : ((x.1 - g.1) ^ 2 + (x.2 - g.2) ^ 2) * (y.1 - x.1) = 0 := by
      linear_combination (x.1 - g.1) * hD + (x.2 - g.2) * hK
    exact (mul_eq_zero.mp e).resolve_right h1
  · have e : ((x.1 - g.1) ^ 2 + (x.2 - g.2) ^ 2) * (y.2 - x.2) = 0 := by
      linear_combination (x.2 - g.2) * hD - (x.1 - g.1) * hK
    exact (mul_eq_zero.mp e).resolve_right h1

private lemma eq_zero_of_planarDot_eq_zero_of_isotropic {u w : F × F}
    (hd : planarDot u w = 0) (hu : planarNormSq u = 0) (hw : planarNormSq w ≠ 0) : u = 0 := by
  have hl := planarDot_sq_add_cross_sq u w
  rw [hd, hu, zero_mul] at hl
  have hK : u.2 * w.1 - u.1 * w.2 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hl)
  rw [planarDot_def] at hd
  rw [planarNormSq_def] at hw
  have e1 : u.1 * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination w.1 * hd - w.2 * hK
  have e2 : u.2 * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination w.2 * hd + w.1 * hK
  exact Prod.ext_iff.mpr ⟨by simp [(mul_eq_zero.mp e1).resolve_right hw],
    by simp [(mul_eq_zero.mp e2).resolve_right hw]⟩

private lemma crs_eq_zero_of_mem {ℓ : AffineLine F} {x y z : F × F} (hx : ℓ.mem x)
    (hy : ℓ.mem y) (hz : ℓ.mem z) : (y - x).1 * (z - x).2 - (y - x).2 * (z - x).1 = 0 := by
  cases ℓ with
  | vertical x₀ =>
    simp only [AffineLine.mem_vertical] at hx hy hz
    simp only [Prod.fst_sub, Prod.snd_sub, hx, hy, hz]
    ring
  | nonVertical m b =>
    simp only [AffineLine.mem_nonVertical] at hx hy hz
    simp only [Prod.fst_sub, Prod.snd_sub, hx, hy, hz]
    ring

end Geometry

section Counting

variable {F : Type*} [Field F] [DecidableEq F]

private lemma card_filter_prod_eq_sum_right {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter fun x ↦ P x.1 x.2).card = ∑ y ∈ t, (s.filter fun x ↦ P x y).card := by
  rw [card_filter, sum_product_right]
  simp only [card_filter]

private lemma card_filter_prod_eq_sum_left {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter fun x ↦ P x.1 x.2).card = ∑ x ∈ s, (t.filter fun y ↦ P x y).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- Over any field with `(2 : F) ≠ 0`, the perpendicular bisector of a non-isotropic pair `b c`
meets any circle `planarNormSq (· - g) = t` in at most two points of a finite set `E`. -/
theorem card_filter_bisector_and_circle_le_two (h2 : (2 : F) ≠ 0) (E : Finset (F × F))
    {b c g : F × F} (t : F) (hbc : planarNormSq (b - c) ≠ 0) :
    (E.filter fun a ↦ planarNormSq (a - b) = planarNormSq (a - c) ∧
      planarNormSq (a - g) = t).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hlt
  simp only [Finset.mem_filter] at hx hy hz
  have hn : b - c ≠ 0 := fun h ↦ hbc (by rw [h, planarNormSq_zero])
  have hperp : ∀ w, planarNormSq (w - b) = planarNormSq (w - c) →
      planarDot (w - x) (b - c) = 0 := fun w hw ↦
    planarDot_eq_zero_of_normDiff_eq h2 (by rw [hw, hx.2.1, sub_self, sub_self])
  have hcol := crs_eq_zero_of_planarDot_eq_zero hn (hperp y hy.2.1) (hperp z hz.2.1)
  obtain ⟨hiso, -⟩ := isotropic_of_collinear_concyclic h2 hxy hxz hyz hcol hx.2.2 hy.2.2 hz.2.2
  exact hxy (sub_eq_zero.mp
    (eq_zero_of_planarDot_eq_zero_of_isotropic (hperp y hy.2.1) hiso hbc)).symm

omit [DecidableEq F] in
/-- If two distinct points of a set on a line lie on the bisector of `b c`, so does the whole
set. -/
private lemma forall_mem_bisector_of_two {ℓ : AffineLine F} {C : Finset (F × F)}
    (hℓ : ∀ x ∈ C, ℓ.mem x) (h2 : (2 : F) ≠ 0) {b c d₁ d₂ : F × F} (hd₁ : d₁ ∈ C) (hd₂ : d₂ ∈ C)
    (hne : d₁ ≠ d₂) (h₁ : planarNormSq (d₁ - b) = planarNormSq (d₁ - c))
    (h₂ : planarNormSq (d₂ - b) = planarNormSq (d₂ - c)) :
    ∀ x ∈ C, planarNormSq (x - b) = planarNormSq (x - c) := by
  intro x hx
  obtain ⟨s, hs⟩ := exists_eq_smul_of_crs_eq_zero (sub_ne_zero.mpr hne.symm)
    (crs_eq_zero_of_mem (hℓ d₁ hd₁) (hℓ d₂ hd₂) (hℓ x hx))
  have hdot : planarDot (d₂ - d₁) (b - c) = 0 :=
    planarDot_eq_zero_of_normDiff_eq h2 (by rw [h₁, h₂, sub_self, sub_self])
  have key := normDiff_sub_normDiff x d₁ b c
  rw [hs, planarDot_smul_left, hdot, mul_zero, mul_zero, h₁, sub_self, sub_zero,
    sub_eq_zero] at key
  exact key

/-- Triples whose apex lies in a set `C ⊆ A` on a line or circle number at most `3 * |A| ^ 2`. -/
theorem card_filter_apex_le (h2 : (2 : F) ≠ 0) {A C : Finset (F × F)} (hCA : C ⊆ A)
    (hC : OnLineOrCircle C) :
    ((C ×ˢ (A ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2).card ≤ 3 * A.card ^ 2 := by
  have hcard : C.card ≤ A.card := card_le_card hCA
  refine (card_filter_prod_eq_sum_right C (A ×ˢ A)
    (fun a p ↦ IsoTriple a p.1 p.2)).le.trans ?_
  rcases hC with ⟨ℓ, hℓ⟩ | ⟨g, t, hg⟩
  · by_cases hC1 : C.card ≤ 1
    · calc ∑ p ∈ A ×ˢ A, (C.filter fun a ↦ IsoTriple a p.1 p.2).card
          ≤ ∑ _p ∈ A ×ˢ A, 1 := sum_le_sum fun p _ ↦ (card_filter_le _ _).trans hC1
        _ ≤ 3 * A.card ^ 2 := by
          rw [sum_const, card_product, smul_eq_mul, mul_one, sq]
          omega
    push Not at hC1
    obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := one_lt_card.mp hC1
    let good : (F × F) × (F × F) → Prop := fun p ↦
      planarNormSq (p.1 - p.2) ≠ 0 ∧ ∀ x ∈ C, planarNormSq (x - p.1) = planarNormSq (x - p.2)
    classical
    have hterm : ∀ p ∈ A ×ˢ A, (C.filter fun a ↦ IsoTriple a p.1 p.2).card ≤
        1 + if good p then C.card else 0 := by
      intro p _
      by_cases hp : good p
      · simp only [hp, ↓reduceIte]
        exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · simp only [hp, ↓reduceIte, add_zero]
        by_contra hlt
        push Not at hlt
        obtain ⟨e₁, he₁, e₂, he₂, hee⟩ := one_lt_card.mp hlt
        rw [mem_filter] at he₁ he₂
        exact hp ⟨he₁.2.2, forall_mem_bisector_of_two hℓ h2 he₁.1 he₂.1 hee he₁.2.1 he₂.2.1⟩
    have hgood : ((A ×ˢ A).filter good).card ≤ A.card := by
      have := card_filter_prod_eq_sum_left A A (fun b c ↦ good (b, c))
      simp only [Prod.mk.eta] at this
      rw [this]
      calc ∑ b ∈ A, (A.filter fun c ↦ good (b, c)).card ≤ ∑ _b ∈ A, 1 := by
            refine sum_le_sum fun b _ ↦ card_le_one.mpr fun c hc c' hc' ↦ ?_
            by_contra hcc
            rw [mem_filter] at hc hc'
            obtain ⟨hbc, hcC⟩ := hc.2
            obtain ⟨hbc', hcC'⟩ := hc'.2
            have hbc0 : b ≠ c := fun h ↦ hbc (by rw [h, sub_self, planarNormSq_zero])
            have hbc0' : b ≠ c' := fun h ↦ hbc' (by rw [h, sub_self, planarNormSq_zero])
            have hside : ∀ w, (∀ x ∈ C, planarNormSq (x - b) = planarNormSq (x - w)) →
                planarNormSq (w - d₁) = planarNormSq (b - d₁) ∧
                  planarNormSq (w - d₂) = planarNormSq (b - d₂) := fun w hw ↦
              ⟨by rw [planarNormSq_sub_comm w, planarNormSq_sub_comm b, hw d₁ hd₁],
                by rw [planarNormSq_sub_comm w, planarNormSq_sub_comm b, hw d₂ hd₂]⟩
            have hperp : ∀ w, (∀ x ∈ C, planarNormSq (x - b) = planarNormSq (x - w)) →
                planarDot (w - b) (d₁ - d₂) = 0 := fun w hw ↦
              planarDot_eq_zero_of_normDiff_eq h2 (by rw [(hside w hw).1, (hside w hw).2])
            have hcol := crs_eq_zero_of_planarDot_eq_zero (sub_ne_zero.mpr hne)
              (hperp c hcC) (hperp c' hcC')
            obtain ⟨hiso, -⟩ := isotropic_of_collinear_concyclic h2 hbc0 hbc0' hcc hcol rfl
              (hside c hcC).1 (hside c' hcC').1
            exact hbc (by rw [planarNormSq_sub_comm, hiso])
        _ = A.card := by rw [sum_const, smul_eq_mul, mul_one]
    calc ∑ p ∈ A ×ˢ A, (C.filter fun a ↦ IsoTriple a p.1 p.2).card
        ≤ ∑ p ∈ A ×ˢ A, (1 + if good p then C.card else 0) := sum_le_sum hterm
      _ = A.card * A.card + C.card * ((A ×ˢ A).filter good).card := by
          rw [sum_add_distrib, sum_const, card_product, smul_eq_mul, mul_one, ← sum_filter,
            sum_const, smul_eq_mul, mul_comm C.card]
      _ ≤ 3 * A.card ^ 2 := by
          have := Nat.mul_le_mul hcard hgood
          nlinarith
  · calc ∑ p ∈ A ×ˢ A, (C.filter fun a ↦ IsoTriple a p.1 p.2).card
        ≤ ∑ _p ∈ A ×ˢ A, 2 := by
          refine sum_le_sum fun p _ ↦ ?_
          by_cases hp : planarNormSq (p.1 - p.2) = 0
          · rw [filter_false_of_mem fun a _ h ↦ h.2 hp, card_empty]
            exact Nat.zero_le _
          · refine (card_le_card ?_).trans
              (card_filter_bisector_and_circle_le_two h2 C (g := g) t hp)
            intro a ha
            rw [mem_filter] at ha ⊢
            exact ⟨ha.1, ha.2.1, hg a ha.1⟩
      _ ≤ 3 * A.card ^ 2 := by
          rw [sum_const, card_product, smul_eq_mul, sq]
          omega

/-- For a fixed apex `a` and a non-isotropic leg length, at most two points `b` of `C` give a
triple, provided any three points of `C` equidistant from `a` are collinear. -/
private lemma card_filter_base_pair_le (h2 : (2 : F) ≠ 0) {C : Finset (F × F)} {a c : F × F}
    (hcol3 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, planarNormSq (x - a) = planarNormSq (y - a) →
      planarNormSq (x - a) = planarNormSq (z - a) →
        (y - x).1 * (z - x).2 - (y - x).2 * (z - x).1 = 0) :
    (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hlt
  simp only [mem_filter] at hx hy hz
  have hrad : ∀ w, IsoTriple a w c → planarNormSq (w - a) = planarNormSq (a - c) :=
    fun w hw ↦ by rw [planarNormSq_sub_comm, hw.1]
  have hcol := hcol3 x hx.1 y hy.1 z hz.1 (by rw [hrad x hx.2.1, hrad y hy.2.1])
    (by rw [hrad x hx.2.1, hrad z hz.2.1])
  exact hx.2.2 (isotropic_of_collinear_concyclic h2 hxy hxz hyz hcol
    (hrad x hx.2.1) (hrad y hy.2.1) (hrad z hz.2.1)).2

/-- Triples whose first base point lies in a set `C ⊆ A` on a line or circle number at most
`5 * |A| ^ 2`. -/
theorem card_filter_base_le (h2 : (2 : F) ≠ 0) {A C : Finset (F × F)} (hCA : C ⊆ A)
    (hC : OnLineOrCircle C) :
    ((A ×ˢ (C ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2).card ≤ 5 * A.card ^ 2 := by
  have hcard : C.card ≤ A.card := card_le_card hCA
  set S := (A ×ˢ (C ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2
  rw [← card_filter_add_card_filter_not (s := S)
    (fun t ↦ planarNormSq (t.1 - t.2.2) = 0)]
  simp only [S, filter_filter]
  -- Triples with an isotropic leg: both legs are isotropic.
  have hzero : ((A ×ˢ (C ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2 ∧
      planarNormSq (t.1 - t.2.2) = 0).card ≤ 2 * (C.card * A.card) := by
    refine (card_filter_prod_eq_sum_right A (C ×ˢ A)
      (fun a q ↦ IsoTriple a q.1 q.2 ∧ planarNormSq (a - q.2) = 0)).le.trans ?_
    calc ∑ q ∈ C ×ˢ A, (A.filter fun a ↦ IsoTriple a q.1 q.2 ∧
          planarNormSq (a - q.2) = 0).card ≤ ∑ _q ∈ C ×ˢ A, 2 := by
          refine sum_le_sum fun q _ ↦ ?_
          by_cases hq : planarNormSq (q.1 - q.2) = 0
          · rw [filter_false_of_mem fun a _ h ↦ h.1.2 hq, card_empty]
            exact Nat.zero_le _
          · refine (card_le_card ?_).trans
              (card_filter_bisector_and_circle_le_two h2 A (g := q.1) 0 hq)
            intro a ha
            rw [mem_filter] at ha ⊢
            exact ⟨ha.1, ha.2.1.1, by rw [ha.2.1.1, ha.2.2]⟩
      _ = 2 * (C.card * A.card) := by rw [sum_const, card_product, smul_eq_mul, mul_comm]
  -- Triples with non-isotropic legs.
  have hpos : ((A ×ˢ (C ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2 ∧
      ¬planarNormSq (t.1 - t.2.2) = 0).card ≤ 2 * A.card ^ 2 + A.card * C.card := by
    refine (card_filter_prod_eq_sum_left A (C ×ˢ A)
      (fun a q ↦ IsoTriple a q.1 q.2 ∧ ¬planarNormSq (a - q.2) = 0)).le.trans ?_
    have hsplit : ∀ a, ((C ×ˢ A).filter fun q ↦ IsoTriple a q.1 q.2 ∧
        ¬planarNormSq (a - q.2) = 0).card =
          ∑ c ∈ A, (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card :=
      fun a ↦ card_filter_prod_eq_sum_right C A
        (fun b c ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0)
    simp only [hsplit]
    rcases hC with ⟨ℓ, hℓ⟩ | ⟨g, t, hg⟩
    · calc ∑ a ∈ A, ∑ c ∈ A,
            (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card
          ≤ ∑ _a ∈ A, ∑ _c ∈ A, 2 := sum_le_sum fun a _ ↦ sum_le_sum fun c _ ↦
            card_filter_base_pair_le h2 fun x hx y hy z hz _ _ ↦
              crs_eq_zero_of_mem (hℓ x hx) (hℓ y hy) (hℓ z hz)
        _ ≤ 2 * A.card ^ 2 + A.card * C.card := by
          simp only [sum_const, smul_eq_mul, sq]
          nlinarith
    · have hterm : ∀ a ∈ A, ∑ c ∈ A,
          (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card ≤
            2 * A.card + if a = g then A.card * C.card else 0 := by
        intro a _
        by_cases hag : a = g
        · rw [ite_eq_left hag]
          calc ∑ c ∈ A, (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card
              ≤ ∑ _c ∈ A, C.card := sum_le_sum fun c _ ↦ card_filter_le _ _
            _ ≤ 2 * A.card + A.card * C.card := by
              rw [sum_const, smul_eq_mul]
              omega
        · rw [ite_eq_right hag, add_zero]
          have hn : g - a ≠ 0 := fun h ↦ hag (sub_eq_zero.mp h).symm
          calc ∑ c ∈ A, (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card
              ≤ ∑ _c ∈ A, 2 := sum_le_sum fun c _ ↦ card_filter_base_pair_le h2
                fun x hx y hy z hz hxy hxz ↦ by
                  have hperp : ∀ w ∈ C, planarNormSq (w - a) = planarNormSq (x - a) →
                      planarDot (w - x) (g - a) = 0 := fun w hw hwa ↦
                    planarDot_eq_zero_of_normDiff_eq h2 (by rw [hg w hw, hg x hx, hwa])
                  exact crs_eq_zero_of_planarDot_eq_zero hn (hperp y hy hxy.symm)
                    (hperp z hz hxz.symm)
            _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle : (A.filter fun a ↦ a = g).card ≤ 1 :=
        card_le_one.mpr fun x hx y hy ↦ by
          rw [mem_filter] at hx hy
          rw [hx.2, hy.2]
      calc ∑ a ∈ A, ∑ c ∈ A,
            (C.filter fun b ↦ IsoTriple a b c ∧ ¬planarNormSq (a - c) = 0).card
          ≤ ∑ a ∈ A, (2 * A.card + if a = g then A.card * C.card else 0) := sum_le_sum hterm
        _ = A.card * (2 * A.card) + (A.filter fun a ↦ a = g).card * (A.card * C.card) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
        _ ≤ 2 * A.card ^ 2 + A.card * C.card := by
          have := Nat.mul_le_mul_right (A.card * C.card) hle
          nlinarith
  have := Nat.mul_le_mul_left A.card hcard
  nlinarith

/-- Triples whose second base point lies in a set `C ⊆ A` on a line or circle number at most
`5 * |A| ^ 2`. -/
theorem card_filter_base'_le (h2 : (2 : F) ≠ 0) {A C : Finset (F × F)} (hCA : C ⊆ A)
    (hC : OnLineOrCircle C) :
    ((A ×ˢ (A ×ˢ C)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2).card ≤ 5 * A.card ^ 2 := by
  refine le_trans ?_ (card_filter_base_le h2 hCA hC)
  refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.2, t.2.1)) ?_ ?_
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at ht ⊢
    obtain ⟨⟨ha, hb, hc⟩, h₁, h₂⟩ := ht
    exact ⟨⟨ha, hc, hb⟩, h₁.symm, by rwa [planarNormSq_sub_comm]⟩
  · intro t _ u _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

/-- **Pruning a line or circle** (Murphy–Petridis–Pham–Rudnev–Stevens, Lemma 13): over any field
with `(2 : F) ≠ 0`, removing from `A` a subset `C` on one line or one circle loses at most
`13 * |A| ^ 2` non-isotropic isosceles triples. -/
theorem isoscelesTriples_le_sdiff_add (h2 : (2 : F) ≠ 0) {A C : Finset (F × F)} (hCA : C ⊆ A)
    (hC : OnLineOrCircle C) :
    isoscelesTriples A A ≤ isoscelesTriples (A \ C) (A \ C) + 13 * A.card ^ 2 := by
  let S : Finset (F × F) → Finset ((F × F) × (F × F) × (F × F)) := fun E ↦
    (E ×ˢ (E ×ˢ E)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2
  let X₁ := (C ×ˢ (A ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2
  let X₂ := (A ×ˢ (C ×ˢ A)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2
  let X₃ := (A ×ˢ (A ×ˢ C)).filter fun t ↦ IsoTriple t.1 t.2.1 t.2.2
  have hsub : S A ⊆ S (A \ C) ∪ X₁ ∪ X₂ ∪ X₃ := by
    intro t ht
    simp only [S, X₁, X₂, X₃, mem_union, mem_filter, mem_product, mem_sdiff] at ht ⊢
    obtain ⟨⟨ha, hb, hc⟩, hiso⟩ := ht
    by_cases h₁ : t.1 ∈ C
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h₁, hb, hc⟩, hiso⟩))
    by_cases h₂ : t.2.1 ∈ C
    · exact Or.inl (Or.inr ⟨⟨ha, h₂, hc⟩, hiso⟩)
    by_cases h₃ : t.2.2 ∈ C
    · exact Or.inr ⟨⟨ha, hb, h₃⟩, hiso⟩
    exact Or.inl (Or.inl (Or.inl ⟨⟨⟨ha, h₁⟩, ⟨hb, h₂⟩, ⟨hc, h₃⟩⟩, hiso⟩))
  have hA : isoscelesTriples A A = (S A).card := by rw [isoscelesTriples_def]
  have hB : isoscelesTriples (A \ C) (A \ C) = (S (A \ C)).card := by
    rw [isoscelesTriples_def]
  rw [hA, hB]
  have h₁ := card_filter_apex_le h2 hCA hC
  have h₂ := card_filter_base_le h2 hCA hC
  have h₃ := card_filter_base'_le h2 hCA hC
  calc (S A).card ≤ (S (A \ C) ∪ X₁ ∪ X₂ ∪ X₃).card := card_le_card hsub
    _ ≤ (S (A \ C)).card + X₁.card + X₂.card + X₃.card := by
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      exact card_union_le _ _
    _ ≤ (S (A \ C)).card + 13 * A.card ^ 2 := by
      simp only [X₁, X₂, X₃]
      omega

/-- **Removing all rich lines and circles** (Murphy–Petridis–Pham–Rudnev–Stevens, Lemma 14):
over any field with `(2 : F) ≠ 0` and for any threshold `k`, every finite `A` has a subset `A'`
in which every line and every circle holds at most `k` points, losing at most `13 * |A| ^ 3 / k`
non-isotropic isosceles triples. -/
theorem exists_subset_isoscelesTriples_mul_le (h2 : (2 : F) ≠ 0) (k : ℕ)
    (A : Finset (F × F)) :
    ∃ A' ⊆ A, (∀ C ⊆ A', OnLineOrCircle C → C.card ≤ k) ∧
      isoscelesTriples A A * k ≤ isoscelesTriples A' A' * k + 13 * A.card ^ 3 := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hpoor : ∀ C ⊆ A, OnLineOrCircle C → C.card ≤ k
    · exact ⟨A, subset_rfl, hpoor, Nat.le_add_right _ _⟩
    push Not at hpoor
    obtain ⟨C, hCA, hC, hk⟩ := hpoor
    have hne : C.Nonempty := card_pos.mp (by omega)
    obtain ⟨A', hA', hpoor', hT⟩ := ih (A \ C) (sdiff_ssubset hCA hne)
    refine ⟨A', hA'.trans sdiff_subset, hpoor', ?_⟩
    have hstep := isoscelesTriples_le_sdiff_add h2 hCA hC
    have hcard := card_sdiff_add_card_eq_card hCA
    have hm : (A \ C).card + k ≤ A.card := by omega
    have hmn : (A \ C).card ≤ A.card := by omega
    have e1 : (A \ C).card ^ 3 ≤ A.card ^ 2 * (A \ C).card := by
      calc (A \ C).card ^ 3 = (A \ C).card ^ 2 * (A \ C).card := by ring
        _ ≤ A.card ^ 2 * (A \ C).card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmn 2)
    have e2 : A.card ^ 2 * ((A \ C).card + k) ≤ A.card ^ 2 * A.card := Nat.mul_le_mul_left _ hm
    have e3 : (A \ C).card ^ 3 + A.card ^ 2 * k ≤ A.card ^ 3 := by
      calc (A \ C).card ^ 3 + A.card ^ 2 * k ≤ A.card ^ 2 * (A \ C).card + A.card ^ 2 * k :=
            Nat.add_le_add_right e1 _
        _ = A.card ^ 2 * ((A \ C).card + k) := by ring
        _ ≤ A.card ^ 2 * A.card := e2
        _ = A.card ^ 3 := by ring
    calc isoscelesTriples A A * k
        ≤ (isoscelesTriples (A \ C) (A \ C) + 13 * A.card ^ 2) * k :=
          Nat.mul_le_mul_right _ hstep
      _ = isoscelesTriples (A \ C) (A \ C) * k + 13 * (A.card ^ 2 * k) := by ring
      _ ≤ isoscelesTriples A' A' * k + 13 * (A \ C).card ^ 3 + 13 * (A.card ^ 2 * k) := by
          omega
      _ ≤ isoscelesTriples A' A' * k + 13 * A.card ^ 3 := by omega

end Counting

end PlanarDistance
