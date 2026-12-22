module

public import Mathlib.Data.Fintype.Card
public import PaperLib.Algebra.EffectAlgebra.DefsExt

/-!
# Riesz Decomposition, Matrix Refinement, and Effect Algebra Models

This module develops the Riesz decomposition and matrix refinement theory of Foulis–Bennett
generalized effect algebras (`Order.GeneralizedEffectAlgebra`) and effect algebras
(`Order.EffectAlgebra`), together with canonical finite and horizontal-sum models and separation
witnesses under standard Lean axioms:

- **Riesz decomposition and $2 \times 2$ refinement (`Order.HasRieszDecomposition`)**: the Riesz
  decomposition property on generalized effect algebras, equivalence with $2 \times 2$ Riesz
  refinement (`Order.hasRieszDecomposition_iff_refinement`), and preservation under principal
  lower intervals (`Interval a`), together with scoped instances (`Order.EffectAlgebra.Instances`)
  for `Bool`, `ULift Bool`, `PUnit`, and Cartesian products `E₁ × E₂`.
- **Finite list orthosums and $m \times n$ matrix refinement
  (`Order.GeneralizedEffectAlgebra.ListOrthoSum`)**: inductive finite list orthosums with
  uniqueness, concatenation/splitting, member upper bounds, permutation invariance
  (`ListOrthoSum.perm`), and $m \times n$ matrix Riesz refinement
  (`Order.GeneralizedEffectAlgebra.exists_listOrthoSum_refinement`).
- **Concrete models and Riesz separation (`Order.ThreeChainEA`, `Order.HorizontalSumEA`,
  `Order.DiamondM2EA`)**: the three-element chain effect algebra `ThreeChainEA` satisfying Riesz
  decomposition, the horizontal sum (0–1 pasting) `HorizontalSumEA ι E` of an arbitrary family of
  effect algebras, and the 6-element Chinese lantern effect algebra `DiamondM2EA` separating
  effect algebras from those with Riesz decomposition
  (`Order.not_hasRieszDecomposition_diamondM2EA`).

## Main declarations

- `Order.HasRieszDecomposition`, `Order.hasRieszDecomposition_iff`,
  `Order.hasRieszDecomposition_iff_refinement`.
- `Order.GeneralizedEffectAlgebra.Interval.instHasRieszDecomposition`, and scoped instances
  (`open scoped Order.EffectAlgebra.Instances`) `Order.instHasRieszDecompositionBool`,
  `Order.instHasRieszDecompositionULiftBool`, `Order.instHasRieszDecompositionPUnit`,
  `Order.instHasRieszDecompositionProd`.
- `Order.GeneralizedEffectAlgebra.ListOrthoSum`,
  `Order.GeneralizedEffectAlgebra.listOrthoSum_unique`,
  `Order.GeneralizedEffectAlgebra.listOrthoSum_append_iff`,
  `Order.GeneralizedEffectAlgebra.ListOrthoSum.perm`,
  `Order.GeneralizedEffectAlgebra.exists_listOrthoSum_refinement`.
- `Order.ThreeChainEA`, `Order.ThreeChainEA.instEffectAlgebra`,
  `Order.ThreeChainEA.instHasRieszDecomposition`, `Order.ThreeChainEA.card`,
  `Order.ThreeChainEA.le_total`.
- `Order.HorizontalSumEA`, `Order.HorizontalSumEA.instEffectAlgebra`,
  `Order.HorizontalSumEA.of`, `Order.HorizontalSumEA.of_injective`,
  `Order.HorizontalSumEA.of_oadd?`, `Order.DiamondM2EA`,
  `Order.not_hasRieszDecomposition_horizontalSumEA`,
  `Order.not_hasRieszDecomposition_diamondM2EA`.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Order

/-! ### Riesz Decomposition and $2 \times 2$ Refinement -/

/-- A generalized effect algebra `E` has the *Riesz decomposition property*
(`Order.HasRieszDecomposition`) if whenever `Ortho b₁ b₂` and `a ≤ oadd b₁ b₂`, there exist
`a₁ ≤ b₁` and `a₂ ≤ b₂` with `Ortho a₁ a₂` and `a = oadd a₁ a₂`. -/
class HasRieszDecomposition (E : Type u) [GeneralizedEffectAlgebra E] : Prop where
  /-- Riesz decomposition of an element below an orthogonal sum. -/
  exists_decomposition :
    ∀ ⦃a b₁ b₂ : E⦄, GeneralizedEffectAlgebra.Ortho b₁ b₂ →
      a ≤ GeneralizedEffectAlgebra.oadd b₁ b₂ →
      ∃ a₁ a₂ : E, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
        GeneralizedEffectAlgebra.Ortho a₁ a₂ ∧ a = GeneralizedEffectAlgebra.oadd a₁ a₂

section RieszEquivalences

open GeneralizedEffectAlgebra
open scoped EffectAlgebra.Instances

/-- Characterization of `Order.HasRieszDecomposition E`. -/
theorem hasRieszDecomposition_iff (E : Type*) [GeneralizedEffectAlgebra E] :
    HasRieszDecomposition E ↔
      ∀ ⦃a b₁ b₂ : E⦄, Ortho b₁ b₂ → a ≤ oadd b₁ b₂ →
        ∃ a₁ a₂ : E, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ Ortho a₁ a₂ ∧ a = oadd a₁ a₂ :=
  ⟨fun h ↦ h.exists_decomposition, fun h ↦ ⟨h⟩⟩

/-- Equivalence between `Order.HasRieszDecomposition` and the $2 \times 2$ Riesz refinement
property. -/
theorem hasRieszDecomposition_iff_refinement (E : Type*) [GeneralizedEffectAlgebra E] :
    HasRieszDecomposition E ↔
      ∀ ⦃a₁ a₂ b₁ b₂ : E⦄, Ortho a₁ a₂ → Ortho b₁ b₂ → oadd a₁ a₂ = oadd b₁ b₂ →
        ∃ c₁₁ c₁₂ c₂₁ c₂₂ : E,
          Ortho c₁₁ c₁₂ ∧ a₁ = oadd c₁₁ c₁₂ ∧
          Ortho c₂₁ c₂₂ ∧ a₂ = oadd c₂₁ c₂₂ ∧
          Ortho c₁₁ c₂₁ ∧ b₁ = oadd c₁₁ c₂₁ ∧
          Ortho c₁₂ c₂₂ ∧ b₂ = oadd c₁₂ c₂₂ := by
  constructor
  · intro hRiesz a₁ a₂ b₁ b₂ ha hb hab
    obtain ⟨c₁₁, c₁₂, hc11, hc12, hc1, ha1⟩ :=
      hRiesz.exists_decomposition hb (hab ▸ le_oadd_left ha)
    refine ⟨c₁₁, c₁₂, osub b₁ c₁₁, osub b₂ c₁₂, hc1, ha1,
      ortho_osub_of_ortho hb hc11 hc12, ?_,
      ortho_osub_of_le hc11, (oadd_osub_of_le hc11).symm,
      ortho_osub_of_le hc12, (oadd_osub_of_le hc12).symm⟩
    rw [← osub_oadd_osub hb hc11 hc12, ← hab, ← ha1]
    exact (osub_eq_of_oadd (oadd?_eq_some ha)).symm
  · intro href; refine ⟨fun a b₁ b₂ hb ha ↦ ?_⟩
    obtain ⟨c₁₁, c₁₂, _, _, hc1, ha1, _, _, hr1, hb1, hr2, hb2⟩ :=
      href (ortho_osub_of_le ha) hb (oadd_osub_of_le ha)
    exact ⟨c₁₁, c₁₂, hb1 ▸ le_oadd_left hr1, hb2 ▸ le_oadd_left hr2, hc1, ha1⟩

/-- Principal lower intervals preserve `HasRieszDecomposition`. -/
instance GeneralizedEffectAlgebra.Interval.instHasRieszDecomposition
    {E : Type u} [GeneralizedEffectAlgebra E] [HasRieszDecomposition E] (a : E) :
    HasRieszDecomposition (Interval a) where
  exists_decomposition x b₁ b₂ hb hx := by
    rcases Interval.ortho_iff.mp hb with ⟨hbE, _⟩
    have hxE : (x : E) ≤ oadd (b₁ : E) b₂ := by
      have h1 := Interval.le_iff.mp hx; rwa [Interval.coe_oadd hb] at h1
    obtain ⟨a₁, a₂, ha1, ha2, haE, hxsum⟩ := HasRieszDecomposition.exists_decomposition hbE hxE
    have ha1_le := le_trans ha1 b₁.le_top; have ha2_le := le_trans ha2 b₂.le_top
    have haI : Ortho (⟨a₁, ha1_le⟩ : Interval a) ⟨a₂, ha2_le⟩ :=
      Interval.ortho_iff.mpr ⟨haE, hxsum ▸ x.le_top⟩
    exact ⟨⟨a₁, ha1_le⟩, ⟨a₂, ha2_le⟩, Interval.le_iff.mpr ha1, Interval.le_iff.mpr ha2,
      haI, Interval.ext ((Interval.coe_oadd haI).trans hxsum.symm).symm⟩

/-- `Bool` satisfies the Riesz decomposition property. -/
theorem instHasRieszDecompositionBool : HasRieszDecomposition Bool :=
  ⟨fun a b₁ b₂ hOrtho hLe ↦ by
    rw [bool_ortho_iff] at hOrtho
    rw [bool_le_iff, bool_oadd] at hLe
    cases a <;> cases b₁ <;> cases b₂
    · exact ⟨false, false, by simp, by simp, by simp, by simp⟩
    · exact ⟨false, false, by simp, by simp, by simp, by simp⟩
    · exact ⟨false, false, by simp, by simp, by simp, by simp⟩
    · simp at hOrtho
    · exact absurd (hLe rfl) Bool.false_ne_true
    · exact ⟨false, true, by simp, by simp, by simp, by simp⟩
    · exact ⟨true, false, by simp, by simp, by simp, by simp⟩
    · simp at hOrtho⟩

namespace EffectAlgebra.Instances
attribute [scoped instance] instHasRieszDecompositionBool
end EffectAlgebra.Instances
open scoped EffectAlgebra.Instances

/-- `ULift.{u} Bool` satisfies the Riesz decomposition property. -/
theorem instHasRieszDecompositionULiftBool : HasRieszDecomposition (ULift.{u} Bool) :=
  ⟨fun a b₁ b₂ hOrtho hLe ↦ by
    rw [uliftBool_ortho_iff] at hOrtho
    rw [uliftBool_le_iff, uliftBool_oadd] at hLe
    have hLe' : a.down ≤ oadd b₁.down b₂.down := by rwa [bool_oadd]
    obtain ⟨a₁, a₂, h1, h2, ho, hs⟩ :=
      HasRieszDecomposition.exists_decomposition (E := Bool)
        (bool_ortho_iff.mpr hOrtho) (bool_le_iff.mpr hLe')
    refine ⟨⟨a₁⟩, ⟨a₂⟩, uliftBool_le_iff.mpr (bool_le_iff.mp h1),
      uliftBool_le_iff.mpr (bool_le_iff.mp h2), uliftBool_ortho_iff.mpr (bool_ortho_iff.mp ho), ?_⟩
    rw [uliftBool_oadd]; rw [bool_oadd] at hs; exact ULift.ext hs⟩

namespace EffectAlgebra.Instances
attribute [scoped instance] instHasRieszDecompositionULiftBool
end EffectAlgebra.Instances

/-- `PUnit` satisfies the Riesz decomposition property in every universe. -/
theorem instHasRieszDecompositionPUnit : HasRieszDecomposition PUnit.{u + 1} :=
  ⟨fun _ _ _ _ _ ↦
    ⟨PUnit.unit, PUnit.unit, punit_le _ _, punit_le _ _, punit_ortho _ _, Subsingleton.elim _ _⟩⟩

namespace EffectAlgebra.Instances
attribute [scoped instance] instHasRieszDecompositionPUnit
end EffectAlgebra.Instances

/-- Cartesian products preserve `HasRieszDecomposition`. -/
theorem instHasRieszDecompositionProd {E₁ : Type u} {E₂ : Type v}
    [GeneralizedEffectAlgebra E₁] [GeneralizedEffectAlgebra E₂]
    [HasRieszDecomposition E₁] [HasRieszDecomposition E₂] :
    HasRieszDecomposition (E₁ × E₂) :=
  ⟨fun a b₁ b₂ hOrtho hLe ↦ by
    rw [prod_le_iff, prod_oadd hOrtho] at hLe
    rcases prod_ortho_iff.mp hOrtho with ⟨ho1, ho2⟩
    obtain ⟨x₁, y₁, hx1, hy1, hxy1, hs1⟩ :=
      HasRieszDecomposition.exists_decomposition ho1 hLe.1
    obtain ⟨x₂, y₂, hx2, hy2, hxy2, hs2⟩ :=
      HasRieszDecomposition.exists_decomposition ho2 hLe.2
    have hxy : Ortho (x₁, x₂) (y₁, y₂) := prod_ortho_iff.mpr ⟨hxy1, hxy2⟩
    refine ⟨(x₁, x₂), (y₁, y₂), prod_le_iff.mpr ⟨hx1, hx2⟩, prod_le_iff.mpr ⟨hy1, hy2⟩, hxy, ?_⟩
    rw [prod_oadd hxy, ← hs1, ← hs2]⟩

namespace EffectAlgebra.Instances
attribute [scoped instance] instHasRieszDecompositionProd
end EffectAlgebra.Instances

end RieszEquivalences

/-! ### Finite List Orthosums and $m \times n$ Matrix Riesz Refinement -/

namespace GeneralizedEffectAlgebra

section ListOrthoSum

variable {E : Type*} [GeneralizedEffectAlgebra E]

/-- Inductive finite orthosum predicate `ListOrthoSum xs s`: the elements of `xs` are jointly
orthogonal and sum to `s`. -/
inductive ListOrthoSum : List E → E → Prop where
  /-- The empty list has orthosum `0`. -/
  | nil : ListOrthoSum [] 0
  /-- Consing `x` onto `xs` with orthosum `t` yields orthosum `oadd x t`, provided `Ortho x t`. -/
  | cons {x : E} {xs : List E} {t : E} :
      Ortho x t → ListOrthoSum xs t → ListOrthoSum (x :: xs) (oadd x t)

/-- Characterization of `ListOrthoSum [] s`. -/
@[simp, grind =]
theorem listOrthoSum_nil_iff {s : E} : ListOrthoSum [] s ↔ s = 0 :=
  ⟨(by rintro ⟨⟩; rfl), (by rintro rfl; exact ListOrthoSum.nil)⟩

/-- Characterization of `ListOrthoSum (x :: xs) s`. -/
theorem listOrthoSum_cons_iff {x : E} {xs : List E} {s : E} :
    ListOrthoSum (x :: xs) s ↔ ∃ t, ListOrthoSum xs t ∧ Ortho x t ∧ s = oadd x t :=
  ⟨(by intro h; cases h with | cons hxt hxs => exact ⟨_, hxs, hxt, rfl⟩),
   (by rintro ⟨t, hxs, hxt, rfl⟩; exact ListOrthoSum.cons hxt hxs)⟩

/-- Characterization of `ListOrthoSum [x] s`. -/
@[simp, grind =]
theorem listOrthoSum_singleton_iff {x s : E} : ListOrthoSum [x] s ↔ s = x := by
  simp [listOrthoSum_cons_iff]

/-- Characterization of `ListOrthoSum [x, y] s`. -/
theorem listOrthoSum_two_iff {x y s : E} :
    ListOrthoSum [x, y] s ↔ Ortho x y ∧ s = oadd x y := by simp [listOrthoSum_cons_iff]

/-- Uniqueness of finite list orthosums. -/
theorem listOrthoSum_unique {xs : List E} {s₁ s₂ : E}
    (h₁ : ListOrthoSum xs s₁) (h₂ : ListOrthoSum xs s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil => exact (listOrthoSum_nil_iff.mp h₂).symm
  | cons _ _ ih => rcases listOrthoSum_cons_iff.mp h₂ with ⟨t₂, ht₂, _, rfl⟩; rw [ih ht₂]

/-- Splitting and concatenation characterization for `ListOrthoSum (xs ++ ys) s`. -/
theorem listOrthoSum_append_iff {xs ys : List E} {s : E} :
    ListOrthoSum (xs ++ ys) s ↔
      ∃ s₁ s₂, ListOrthoSum xs s₁ ∧ ListOrthoSum ys s₂ ∧ Ortho s₁ s₂ ∧ s = oadd s₁ s₂ := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h ↦ ⟨0, s, ListOrthoSum.nil, h, ortho_zero_left s, (oadd_zero_left s).symm⟩,
      by rintro ⟨s₁, s₂, h1, h2, _, rfl⟩; obtain rfl := listOrthoSum_nil_iff.mp h1; simpa using h2⟩
  | cons x xs ih =>
    constructor
    · intro h
      rcases listOrthoSum_cons_iff.mp h with ⟨t, ht, hxt, rfl⟩
      rcases ih.mp ht with ⟨u₁, u₂, hu1, hu2, hu, rfl⟩
      have hxu1 := ortho_left_of_ortho_oadd_right hu hxt
      exact ⟨oadd x u₁, u₂, ListOrthoSum.cons hxu1 hu1, hu2,
        (ortho_assoc_iff hxu1 hu).mpr hxt, (oadd_assoc hxu1 hu).symm⟩
    · rintro ⟨s₁, s₂, h1, h2, hs, rfl⟩
      rcases listOrthoSum_cons_iff.mp h1 with ⟨u₁, hu1, hxu1, rfl⟩
      have hu := ortho_right_of_ortho_oadd_left hxu1 hs
      rw [oadd_assoc hxu1 hu]
      exact ListOrthoSum.cons ((ortho_assoc_iff hxu1 hu).mp hs) (ih.mpr ⟨u₁, s₂, hu1, h2, hu, rfl⟩)

/-- Concatenation of two orthogonal finite list orthosums. -/
theorem listOrthoSum_append {xs ys : List E} {s₁ s₂ : E}
    (h₁ : ListOrthoSum xs s₁) (h₂ : ListOrthoSum ys s₂) (ho : Ortho s₁ s₂) :
    ListOrthoSum (xs ++ ys) (oadd s₁ s₂) :=
  listOrthoSum_append_iff.mpr ⟨s₁, s₂, h₁, h₂, ho, rfl⟩

/-- Every member of a list with orthosum `s` lies below `s`. -/
theorem mem_le_of_listOrthoSum {x : E} {xs : List E} {s : E}
    (hx : x ∈ xs) (hs : ListOrthoSum xs s) : x ≤ s := by
  rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
  rcases listOrthoSum_append_iff.mp hs with ⟨_, _, _, h2, ho, rfl⟩
  rcases listOrthoSum_cons_iff.mp h2 with ⟨_, _, hxt, rfl⟩
  exact le_trans (le_oadd_left hxt) (le_oadd_right ho)

/-- Permutation invariance of `ListOrthoSum`. -/
theorem ListOrthoSum.perm {xs ys : List E} {s : E}
    (hp : xs.Perm ys) (h : ListOrthoSum xs s) : ListOrthoSum ys s := by
  induction hp generalizing s with
  | nil => exact h
  | cons x _ ih =>
    rcases listOrthoSum_cons_iff.mp h with ⟨t, ht, hxt, rfl⟩; exact ListOrthoSum.cons hxt (ih ht)
  | swap x y zs =>
    rcases listOrthoSum_cons_iff.mp h with ⟨t, ht, hyt, rfl⟩
    rcases listOrthoSum_cons_iff.mp ht with ⟨u, hu, hxu, rfl⟩
    have hyx := ortho_left_of_ortho_oadd_right hxu hyt
    have hyxu := (ortho_assoc_iff hyx hxu).mpr hyt
    have hxyu : Ortho (oadd x y) u := by rwa [oadd_comm]
    have hxy := hyx.symm
    have hyu := ortho_right_of_ortho_oadd_left hxy hxyu
    have h1 : oadd y (oadd x u) = oadd x (oadd y u) := by
      rw [← oadd_assoc hyx hxu, oadd_comm y x, oadd_assoc hxy hyu]
    rw [h1]; exact ListOrthoSum.cons ((ortho_assoc_iff hxy hyu).mp hxyu) (ListOrthoSum.cons hyu hu)
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

private lemma exists_listOrthoSum_decomposing_add [HasRieszDecomposition E] :
    ∀ {n : ℕ} {a₀ s' : E} {b : Fin n → E},
      Ortho a₀ s' → ListOrthoSum (List.ofFn b) (oadd a₀ s') →
      ∃ r : Fin n → E,
        ListOrthoSum (List.ofFn r) a₀ ∧ (∀ j : Fin n, r j ≤ b j) ∧
        ListOrthoSum (List.ofFn fun j ↦ osub (b j) (r j)) s'
  | 0, a₀, s', b, ha0, hb => by
    rw [List.ofFn_zero, listOrthoSum_nil_iff] at hb
    obtain rfl : a₀ = 0 := eq_zero_of_oadd_eq_zero ha0 hb
    obtain rfl : s' = 0 := eq_zero_right_of_oadd_eq_zero ha0 hb
    exact ⟨Fin.elim0, by simp [List.ofFn_zero], fun j ↦ Fin.elim0 j, by simp [List.ofFn_zero]⟩
  | n + 1, a₀, s', b, ha0, hb => by
    rw [List.ofFn_succ] at hb
    rcases listOrthoSum_cons_iff.mp hb with ⟨tb, htb, hb0, hsum⟩
    obtain ⟨r₀, tr, hr0b, htrb, hr0tr, ha0eq⟩ :=
      HasRieszDecomposition.exists_decomposition hb0 (hsum ▸ le_oadd_left ha0)
    obtain ⟨r', hr'sum, hr'le, hres'⟩ :=
      exists_listOrthoSum_decomposing_add (ortho_osub_of_le htrb)
        ((oadd_osub_of_le htrb).symm ▸ htb)
    refine ⟨Fin.cases r₀ r', ?_, Fin.cases hr0b hr'le, ?_⟩
    · rw [List.ofFn_succ]; exact ha0eq ▸ ListOrthoSum.cons hr0tr hr'sum
    · rw [List.ofFn_succ]
      have hres_sum : oadd (osub (b 0) r₀) (osub tb tr) = s' := by
        rw [← osub_oadd_osub hb0 hr0b htrb, ← hsum, ← ha0eq]
        exact osub_eq_of_oadd (oadd?_eq_some ha0)
      exact hres_sum ▸ ListOrthoSum.cons (ortho_osub_of_ortho hb0 hr0b htrb) hres'

private lemma exists_listOrthoSum_refinement_aux [HasRieszDecomposition E] :
    ∀ {m n : ℕ} {a : Fin m → E} {b : Fin n → E} {s : E},
      ListOrthoSum (List.ofFn a) s → ListOrthoSum (List.ofFn b) s →
      ∃ c : Fin m → Fin n → E,
        (∀ i : Fin m, ListOrthoSum (List.ofFn fun j ↦ c i j) (a i)) ∧
        (∀ j : Fin n, ListOrthoSum (List.ofFn fun i ↦ c i j) (b j))
  | 0, _, a, b, s, ha, hb => by
    rw [List.ofFn_zero, listOrthoSum_nil_iff] at ha; subst ha
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    have hbj := le_zero_iff.mp (mem_le_of_listOrthoSum (List.mem_ofFn.mpr ⟨j, rfl⟩) hb)
    simp [List.ofFn_zero, hbj]
  | m + 1, n, a, b, s, ha, hb => by
    rw [List.ofFn_succ] at ha
    rcases listOrthoSum_cons_iff.mp ha with ⟨s', hs', ha0, rfl⟩
    obtain ⟨r, hrsum, hrle, hres⟩ := exists_listOrthoSum_decomposing_add ha0 hb
    obtain ⟨c', hrows, hcols⟩ := exists_listOrthoSum_refinement_aux hs' hres
    refine ⟨Fin.cases r c', Fin.cases hrsum hrows, fun j ↦ ?_⟩
    rw [List.ofFn_succ]
    exact (oadd_osub_of_le (hrle j)) ▸ ListOrthoSum.cons (ortho_osub_of_le (hrle j)) (hcols j)

/-- $m \times n$ matrix Riesz refinement theorem: in any generalized effect algebra with
`Order.HasRieszDecomposition`, whenever two finite families `a : Fin m → E` and `b : Fin n → E`
have the same orthosum `s`, there exists an $m \times n$ matrix `c : Fin m → Fin n → E` whose row
orthosums are `a i` and whose column orthosums are `b j`. -/
theorem exists_listOrthoSum_refinement [HasRieszDecomposition E] {m n : ℕ}
    {a : Fin m → E} {b : Fin n → E} {s : E}
    (ha : ListOrthoSum (List.ofFn a) s) (hb : ListOrthoSum (List.ofFn b) s) :
    ∃ c : Fin m → Fin n → E,
      (∀ i : Fin m, ListOrthoSum (List.ofFn fun j ↦ c i j) (a i)) ∧
      (∀ j : Fin n, ListOrthoSum (List.ofFn fun i ↦ c i j) (b j)) :=
  exists_listOrthoSum_refinement_aux ha hb

end ListOrthoSum

end GeneralizedEffectAlgebra

/-! ### Three-Element Chain Effect Algebra `ThreeChainEA` -/

/-- Three-element chain effect algebra `{0, 1/2, 1}`, with `half ⊕ half = 1`. -/
inductive ThreeChainEA : Type where
  /-- Bottom element `0`. -/
  | zero : ThreeChainEA
  /-- Interior self-complementary element `1/2`. -/
  | half : ThreeChainEA
  /-- Top element `1`. -/
  | one : ThreeChainEA
  deriving DecidableEq

namespace ThreeChainEA

open GeneralizedEffectAlgebra EffectAlgebra

/-- Finite enumeration of `ThreeChainEA`. -/
instance instFintype : Fintype ThreeChainEA where
  elems := {zero, half, one}
  complete x := by cases x <;> simp

/-- Canonical `EffectAlgebra` structure on `ThreeChainEA`. -/
instance instEffectAlgebra : EffectAlgebra ThreeChainEA where
  zero := zero
  one := one
  oadd?
    | zero, b => some b
    | a, zero => some a
    | half, half => some one
    | _, _ => none
  compl
    | zero => one
    | half => half
    | one => zero
  oadd?_comm a b := by cases a <;> cases b <;> rfl
  oadd?_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_oadd? a := by cases a <;> rfl
  oadd?_cancel {a b c s} hab hac := by
    cases a <;> cases b <;> cases c <;> cases hab <;> cases hac <;> rfl
  eq_zero_of_oadd?_eq_zero {a b} hab := by cases a <;> cases b <;> cases hab; rfl
  oadd?_eq_one_iff a b := by cases a <;> cases b <;> decide
  ortho_one_iff a := by cases a <;> decide

@[grind =] theorem zero_eq_zero : (zero : ThreeChainEA) = 0 := by rfl

@[grind =] theorem one_eq_one : (one : ThreeChainEA) = 1 := by rfl

@[simp, grind =] theorem compl_half : compl half = half := by rfl

@[simp] theorem ortho_half_half : Ortho half half := by rw [ortho_def]; rfl

@[simp, grind =] theorem oadd_half_half : oadd half half = 1 := by rw [oadd_def]; rfl

/-- `ThreeChainEA` has cardinality `3`. -/
theorem card : Fintype.card ThreeChainEA = 3 := by decide

/-- `ThreeChainEA` is totally ordered under its natural effect-algebra partial order. -/
theorem le_total (a b : ThreeChainEA) : a ≤ b ∨ b ≤ a := by
  cases a <;> cases b
  · exact Or.inl ⟨zero, rfl⟩
  · exact Or.inl ⟨half, rfl⟩
  · exact Or.inl ⟨one, rfl⟩
  · exact Or.inr ⟨half, rfl⟩
  · exact Or.inl ⟨zero, rfl⟩
  · exact Or.inl ⟨half, rfl⟩
  · exact Or.inr ⟨one, rfl⟩
  · exact Or.inr ⟨half, rfl⟩
  · exact Or.inl ⟨zero, rfl⟩

/-- `ThreeChainEA` satisfies the Riesz decomposition property. -/
instance instHasRieszDecomposition : HasRieszDecomposition ThreeChainEA where
  exists_decomposition a b₁ b₂ hOrtho hLe := by
    cases a with
    | zero =>
      exact ⟨0, 0, zero_le _, zero_le _, ortho_zero_left _, (oadd_zero_left 0).symm⟩
    | half =>
      cases b₁ with
      | zero =>
        rw [zero_eq_zero, oadd_zero_left] at hLe
        exact ⟨0, half, zero_le _, hLe, ortho_zero_left _, (oadd_zero_left half).symm⟩
      | half =>
        exact ⟨half, 0, le_rfl, zero_le _, ortho_zero_right _, (oadd_zero_right half).symm⟩
      | one =>
        exact ⟨half, 0, le_one half, zero_le _, ortho_zero_right _, (oadd_zero_right half).symm⟩
    | one =>
      have hsum : oadd b₁ b₂ = 1 := one_le_iff.mp hLe
      rw [ortho_def] at hOrtho
      rw [oadd_def] at hsum
      cases b₁ <;> cases b₂
      · cases hsum
      · cases hsum
      · exact ⟨0, 1, zero_le _, le_rfl, ortho_zero_left _, (oadd_zero_left 1).symm⟩
      · cases hsum
      · exact ⟨half, half, le_rfl, le_rfl, ortho_half_half, oadd_half_half.symm⟩
      · cases hOrtho
      · exact ⟨1, 0, le_rfl, zero_le _, ortho_zero_right _, (oadd_zero_right 1).symm⟩
      · cases hOrtho
      · cases hOrtho

end ThreeChainEA

/-! ### Horizontal Sums of Effect Algebras and Non-Riesz Separation Witness -/

/-- Horizontal sum (0–1 pasting / coproduct) `HorizontalSumEA ι E` of a family of effect algebras
`(E i)_{i : ι}`, identifying all bottom elements into a shared `zero`, all top elements into a
shared `one`, and keeping proper interior elements (`x ≠ 0` and `x ≠ 1`) disjoint across distinct
indices `i`. -/
inductive HorizontalSumEA (ι : Type u) (E : ι → Type v) [∀ i, EffectAlgebra (E i)] :
    Type (max u v) where
  /-- Shared bottom element `0`. -/
  | zero : HorizontalSumEA ι E
  /-- Shared top element `1`. -/
  | one : HorizontalSumEA ι E
  /-- Proper interior element `x : E i` (`x ≠ 0` and `x ≠ 1`) from summand `i`. -/
  | mid (i : ι) (x : E i) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : HorizontalSumEA ι E

namespace HorizontalSumEA

section Operations

open GeneralizedEffectAlgebra EffectAlgebra

variable {ι : Type u} {E : ι → Type v} [∀ i, EffectAlgebra (E i)]

private lemma dite_true {α : Sort*} {p : Prop} (hp : p) (t : p → α) (e : ¬ p → α) :
    @dite α p (Classical.propDecidable p) t e = t hp := by
  cases Classical.propDecidable p with
  | isFalse h => exact (h hp).elim
  | isTrue _ => rfl

private lemma dite_false {α : Sort*} {p : Prop} (hp : ¬ p) (t : p → α) (e : ¬ p → α) :
    @dite α p (Classical.propDecidable p) t e = e hp := by
  cases Classical.propDecidable p with
  | isFalse _ => rfl
  | isTrue h => exact (hp h).elim

/-- Canonical embedding `of i : E i → HorizontalSumEA ι E`, mapping `0 ↦ zero`, `1 ↦ one` when
`E i` is nontrivial, and interior elements `x ↦ mid i x hx0 hx1`. -/
noncomputable def of (i : ι) (x : E i) : HorizontalSumEA ι E :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ zero) fun hx0 ↦
    @dite _ (x = 1) (Classical.propDecidable _) (fun _ ↦ one) fun hx1 ↦ mid i x hx0 hx1

/-- Definitional characterization of `Order.HorizontalSumEA.of`. -/
theorem of_def (i : ι) (x : E i) :
    of i x = @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ zero) fun hx0 ↦
      @dite _ (x = 1) (Classical.propDecidable _) (fun _ ↦ one) fun hx1 ↦ mid i x hx0 hx1 := by
  rfl

private lemma of_zero_ctor (i : ι) : of i (0 : E i) = zero := by
  rw [of_def, dite_true rfl]

private lemma of_one_ctor (i : ι) [Nontrivial (E i)] : of i (1 : E i) = one := by
  rw [of_def, dite_false (EffectAlgebra.one_ne_zero (E := E i)), dite_true rfl]

/-- Characterization of `HorizontalSumEA.of i x` on interior elements (`x ≠ 0` and `x ≠ 1`). -/
theorem of_mid {i : ι} {x : E i} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    of i x = mid i x hx0 hx1 := by
  rw [of_def, dite_false hx0, dite_false hx1]

/-- For every index `i`, the canonical map `HorizontalSumEA.of i : E i → HorizontalSumEA ι E` is
injective. -/
theorem of_injective (i : ι) : Function.Injective (of (E := E) i) := by
  by_cases hnt : Nontrivial (E i)
  · intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0; rw [of_zero_ctor] at hxy
      by_cases hy0 : y = 0
      · exact hy0.symm
      · by_cases hy1 : y = 1
        · subst hy1; rw [of_one_ctor] at hxy; cases hxy
        · rw [of_mid hy0 hy1] at hxy; cases hxy
    · by_cases hx1 : x = 1
      · subst hx1; rw [of_one_ctor] at hxy
        by_cases hy0 : y = 0
        · subst hy0; rw [of_zero_ctor] at hxy; cases hxy
        · by_cases hy1 : y = 1
          · exact hy1.symm
          · rw [of_mid hy0 hy1] at hxy; cases hxy
      · rw [of_mid hx0 hx1] at hxy
        by_cases hy0 : y = 0
        · subst hy0; rw [of_zero_ctor] at hxy; cases hxy
        · by_cases hy1 : y = 1
          · subst hy1; rw [of_one_ctor] at hxy; cases hxy
          · rw [of_mid hy0 hy1] at hxy
            have hval := congrArg (fun u : HorizontalSumEA ι E ↦
              match u with
              | mid j v _ _ =>
                @dite (E i) (j = i) (Classical.propDecidable _) (fun h ↦ h ▸ v) (fun _ ↦ x)
              | _ => x) hxy
            dsimp only at hval; rw [dite_true rfl, dite_true rfl] at hval; exact hval
  · have : Subsingleton (E i) := not_nontrivial_iff_subsingleton.mp hnt
    exact fun x y _ ↦ Subsingleton.elim x y

/-- Partial addition of two interior elements in `HorizontalSumEA ι E`. -/
@[expose]
protected noncomputable def oaddAuxMid (i j : ι) (x : E i) (y : E j) :
    Option (HorizontalSumEA ι E) :=
  @dite _ (i = j) (Classical.propDecidable _)
    (fun h ↦ (oadd? x (h ▸ y)).map (of i)) (fun _ ↦ none)

/-- Partial addition on `HorizontalSumEA ι E`. -/
protected noncomputable def oaddAux :
    HorizontalSumEA ι E → HorizontalSumEA ι E → Option (HorizontalSumEA ι E)
  | zero, b => some b
  | a, zero => some a
  | one, _ => none
  | _, one => none
  | mid i x _ _, mid j y _ _ => HorizontalSumEA.oaddAuxMid i j x y

private lemma oaddAux_mid_same {i : ι} {x y : E i} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid i y hy0 hy1) = (oadd? x y).map (of i) := by
  change HorizontalSumEA.oaddAuxMid i i x y = _
  exact dite_true rfl _ _

private lemma oaddAux_mid_ne {i j : ι} (hij : i ≠ j) {x : E i} {y : E j}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid j y hy0 hy1) = none := by
  change HorizontalSumEA.oaddAuxMid i j x y = _
  exact dite_false hij _ _

private lemma oaddAux_of_mid {i : ι} (u : E i) {z : E i} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    HorizontalSumEA.oaddAux (of i u) (mid i z hz0 hz1) = (oadd? u z).map (of i) := by
  let _ : Nontrivial (E i) := ⟨⟨z, 0, hz0⟩⟩
  by_cases hu0 : u = 0
  · subst hu0; rw [of_zero_ctor, zero_oadd?]; exact congrArg some (of_mid hz0 hz1).symm
  · by_cases hu1 : u = 1
    · subst hu1; rw [of_one_ctor]
      have hnone : oadd? (1 : E i) z = none := by
        rw [oadd?_comm]; by_contra hne
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
        exact hz0 ((ortho_one_iff z).mp (by simp [hw]))
      rw [hnone]; rfl
    · rw [of_mid hu0 hu1, oaddAux_mid_same]

private lemma oaddAux_mid_of {i : ι} {x : E i} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (v : E i) :
    HorizontalSumEA.oaddAux (mid i x hx0 hx1) (of i v) = (oadd? x v).map (of i) := by
  let _ : Nontrivial (E i) := ⟨⟨x, 0, hx0⟩⟩
  by_cases hv0 : v = 0
  · subst hv0; rw [of_zero_ctor, oadd?_zero]; exact congrArg some (of_mid hx0 hx1).symm
  · by_cases hv1 : v = 1
    · subst hv1; rw [of_one_ctor]
      have hnone : oadd? x (1 : E i) = none := by
        by_contra hne
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
        exact hx0 ((ortho_one_iff x).mp (by simp [hw]))
      rw [hnone]; rfl
    · rw [of_mid hv0 hv1, oaddAux_mid_same]

private lemma oaddAux_of_one {i : ι} (ab : E i) (hab0 : ab ≠ 0) :
    HorizontalSumEA.oaddAux (of i ab) one = none := by
  let _ : Nontrivial (E i) := ⟨⟨ab, 0, hab0⟩⟩
  by_cases hab1 : ab = 1
  · subst hab1; rw [of_one_ctor]; rfl
  · rw [of_mid hab0 hab1]; rfl

private lemma oaddAux_one_of {j : ι} (bc : E j) (hbc0 : bc ≠ 0) :
    HorizontalSumEA.oaddAux one (of j bc) = none := by
  let _ : Nontrivial (E j) := ⟨⟨bc, 0, hbc0⟩⟩
  by_cases hbc1 : bc = 1
  · subst hbc1; rw [of_one_ctor]; rfl
  · rw [of_mid hbc0 hbc1]; rfl

private lemma oaddAux_of_mid_ne {i k : ι} (hik : i ≠ k) (ab : E i) (hab0 : ab ≠ 0)
    {z : E k} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    HorizontalSumEA.oaddAux (of i ab) (mid k z hz0 hz1) = none := by
  let _ : Nontrivial (E i) := ⟨⟨ab, 0, hab0⟩⟩
  by_cases hab1 : ab = 1
  · subst hab1; rw [of_one_ctor]; rfl
  · rw [of_mid hab0 hab1]; exact oaddAux_mid_ne hik hab0 hab1 hz0 hz1

private lemma oaddAux_mid_of_ne {i j : ι} (hij : i ≠ j) {x : E i} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (bc : E j) (hbc0 : bc ≠ 0) :
    HorizontalSumEA.oaddAux (mid i x hx0 hx1) (of j bc) = none := by
  let _ : Nontrivial (E j) := ⟨⟨bc, 0, hbc0⟩⟩
  by_cases hbc1 : bc = 1
  · subst hbc1; rw [of_one_ctor]; rfl
  · rw [of_mid hbc0 hbc1]; exact oaddAux_mid_ne hij hx0 hx1 hbc0 hbc1

private lemma option_map_bind_eq {α β γ : Type*} (m : Option α) (f : α → β)
    (g : β → Option γ) (h : α → Option γ) (hfg : ∀ x, g (f x) = h x) :
    (m.map f).bind g = m.bind h := by
  cases m with
  | none => rfl
  | some x => exact hfg x

private lemma option_bind_map_eq {α β γ : Type*} (m : Option α) (f : α → Option β) (g : β → γ) :
    (m.bind f).map g = m.bind (fun x ↦ (f x).map g) := by
  cases m <;> rfl

/-- Canonical `EffectAlgebra` instance on `HorizontalSumEA ι E`. -/
noncomputable instance instEffectAlgebra : EffectAlgebra (HorizontalSumEA ι E) where
  zero := zero
  one := one
  oadd? := HorizontalSumEA.oaddAux
  compl
    | zero => one
    | one => zero
    | mid i x hx0 hx1 =>
      mid i (compl x) (fun h ↦ hx1 (compl_eq_zero_iff.mp h)) (fun h ↦ hx0 (compl_eq_one_iff.mp h))
  oadd?_comm a b := by
    cases a with
    | zero => cases b <;> rfl
    | one => cases b <;> rfl
    | mid i x hx0 hx1 =>
      cases b with
      | zero => rfl
      | one => rfl
      | mid j y hy0 hy1 =>
        by_cases hij : i = j
        · subst hij; rw [oaddAux_mid_same, oaddAux_mid_same, oadd?_comm x y]
        · rw [oaddAux_mid_ne hij, oaddAux_mid_ne (fun h ↦ hij h.symm)]
  oadd?_assoc a b c := by
    cases a with
    | zero =>
      change HorizontalSumEA.oaddAux b c =
        (HorizontalSumEA.oaddAux b c).bind (fun bc ↦ some bc)
      cases HorizontalSumEA.oaddAux b c <;> rfl
    | one =>
      cases b with
      | zero => rfl
      | one => cases c <;> rfl
      | mid j y hy0 hy1 =>
        cases c with
        | zero => rfl
        | one => rfl
        | mid k z hz0 hz1 =>
          by_cases hjk : j = k
          · subst hjk
            change none = ((HorizontalSumEA.oaddAux (mid j y hy0 hy1) (mid j z hz0 hz1)).bind
              (fun bc ↦ HorizontalSumEA.oaddAux one bc))
            rw [oaddAux_mid_same]
            cases hyz : oadd? y z with
            | none => rfl
            | some bc =>
              rw [Option.map_some, Option.bind_some]
              exact (oaddAux_one_of bc (fun h0 ↦ hy0 (eq_zero_of_oadd?_eq_zero (h0 ▸ hyz)))).symm
          · change none = ((HorizontalSumEA.oaddAux (mid j y hy0 hy1) (mid k z hz0 hz1)).bind
              (fun bc ↦ HorizontalSumEA.oaddAux one bc))
            rw [oaddAux_mid_ne hjk]; rfl
    | mid i x hx0 hx1 =>
      cases b with
      | zero => rfl
      | one => cases c <;> rfl
      | mid j y hy0 hy1 =>
        cases c with
        | zero =>
          change ((HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid j y hy0 hy1)).bind
              (fun ab ↦ HorizontalSumEA.oaddAux ab zero)) =
            HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid j y hy0 hy1)
          cases HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid j y hy0 hy1) with
          | none => rfl
          | some val => cases val <;> rfl
        | one =>
          by_cases hij : i = j
          · subst hij
            change ((HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid i y hy0 hy1)).bind
              (fun ab ↦ HorizontalSumEA.oaddAux ab one)) = none
            rw [oaddAux_mid_same]
            cases hxy : oadd? x y with
            | none => rfl
            | some ab =>
              rw [Option.map_some, Option.bind_some]
              exact oaddAux_of_one ab (fun h0 ↦ hx0 (eq_zero_of_oadd?_eq_zero (h0 ▸ hxy)))
          · change ((HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid j y hy0 hy1)).bind
              (fun ab ↦ HorizontalSumEA.oaddAux ab one)) = none
            rw [oaddAux_mid_ne hij]; rfl
        | mid k z hz0 hz1 =>
          by_cases hij : i = j
          · subst hij
            by_cases hik : i = k
            · subst hik
              rw [oaddAux_mid_same, oaddAux_mid_same,
                option_map_bind_eq _ _ _ _ (fun ab ↦ oaddAux_of_mid ab hz0 hz1),
                option_map_bind_eq _ _ _ _ (fun bc ↦ oaddAux_mid_of hx0 hx1 bc),
                ← option_bind_map_eq, ← option_bind_map_eq, oadd?_assoc x y z]
            · rw [oaddAux_mid_same, oaddAux_mid_ne hik, Option.bind_none]
              cases hxy : oadd? x y with
              | none => rfl
              | some ab =>
                rw [Option.map_some, Option.bind_some]
                exact oaddAux_of_mid_ne hik ab
                  (fun h0 ↦ hx0 (eq_zero_of_oadd?_eq_zero (h0 ▸ hxy))) hz0 hz1
          · rw [oaddAux_mid_ne hij, Option.bind_none]
            by_cases hjk : j = k
            · subst hjk; rw [oaddAux_mid_same]
              cases hyz : oadd? y z with
              | none => rfl
              | some bc =>
                rw [Option.map_some, Option.bind_some]
                exact (oaddAux_mid_of_ne hij hx0 hx1 bc
                  (fun h0 ↦ hy0 (eq_zero_of_oadd?_eq_zero (h0 ▸ hyz)))).symm
            · rw [oaddAux_mid_ne hjk]; rfl
  zero_oadd? _ := by rfl
  oadd?_cancel {a b c s} hab hac := by
    cases a with
    | zero => exact (Option.some.inj hab).trans (Option.some.inj hac).symm
    | one =>
      cases b with
      | zero => cases c <;> first | rfl | cases hac
      | one => cases hab
      | mid _ _ _ _ => cases hab
    | mid i x hx0 hx1 =>
      cases b with
      | zero =>
        cases c with
        | zero => rfl
        | one => cases hac
        | mid k z hz0 hz1 =>
          by_cases hik : i = k
          · subst hik; rw [oaddAux_mid_same] at hac
            have hxz : (oadd? x z).map (of i) = some (of i x) :=
              (hac.trans hab.symm).trans (congrArg some (of_mid hx0 hx1)).symm
            cases h1 : oadd? x z with
            | none => rw [h1] at hxz; cases hxz
            | some w =>
              rw [h1, Option.map_some] at hxz
              have hwx : w = x := of_injective i (Option.some.inj hxz)
              subst hwx; exact (hz0 (oadd?_cancel h1 (oadd?_zero w))).elim
          · rw [oaddAux_mid_ne hik] at hac; cases hac
      | one => cases hab
      | mid j y hy0 hy1 =>
        by_cases hij : i = j
        · subst hij; rw [oaddAux_mid_same] at hab
          cases c with
          | zero =>
            have hxy : (oadd? x y).map (of i) = some (of i x) :=
              (hab.trans hac.symm).trans (congrArg some (of_mid hx0 hx1)).symm
            cases h1 : oadd? x y with
            | none => rw [h1] at hxy; cases hxy
            | some w =>
              rw [h1, Option.map_some] at hxy
              have hwx : w = x := of_injective i (Option.some.inj hxy)
              subst hwx; exact (hy0 (oadd?_cancel h1 (oadd?_zero w))).elim
          | one => cases hac
          | mid k z hz0 hz1 =>
            by_cases hik : i = k
            · subst hik; rw [oaddAux_mid_same] at hac
              have hxyz := Option.map_injective (of_injective i) (hab.trans hac.symm)
              cases h1 : oadd? x y with
              | none => rw [h1] at hab; cases hab
              | some w => obtain rfl : y = z := oadd?_cancel h1 (hxyz ▸ h1); rfl
            · rw [oaddAux_mid_ne hik] at hac; cases hac
        · rw [oaddAux_mid_ne hij] at hab; cases hab
  eq_zero_of_oadd?_eq_zero {a b} hab := by
    cases a with
    | zero => rfl
    | one => cases b <;> cases hab
    | mid i x hx0 hx1 =>
      cases b with
      | zero => cases hab
      | one => cases hab
      | mid j y hy0 hy1 =>
        by_cases hij : i = j
        · subst hij; rw [oaddAux_mid_same] at hab
          cases hxy : oadd? x y with
          | none => rw [hxy] at hab; cases hab
          | some w =>
            rw [hxy, Option.map_some] at hab
            have hw0 : w = 0 := of_injective i ((Option.some.inj hab).trans (of_zero_ctor i).symm)
            exact (hx0 (eq_zero_of_oadd?_eq_zero (hw0 ▸ hxy))).elim
        · rw [oaddAux_mid_ne hij] at hab; cases hab
  oadd?_eq_one_iff a b := by
    cases a with
    | zero =>
      cases b with
      | zero =>
        exact ⟨(fun h ↦ by have h' := Option.some.inj h; change zero = one at h'; cases h'),
          (fun h ↦ by change zero = one at h; cases h)⟩
      | one => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      | mid _ _ _ _ =>
        exact ⟨(fun h ↦ by have h' := Option.some.inj h; change _ = one at h'; cases h'),
          (fun h ↦ by change _ = one at h; cases h)⟩
    | one =>
      cases b with
      | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      | one => exact ⟨(fun h ↦ by cases h), (fun h ↦ by change one = zero at h; cases h)⟩
      | mid _ _ _ _ => exact ⟨(fun h ↦ by cases h), (fun h ↦ by change _ = zero at h; cases h)⟩
    | mid i x hx0 hx1 =>
      cases b with
      | zero =>
        exact ⟨(fun h ↦ by have h' := Option.some.inj h; change _ = one at h'; cases h'),
          (fun h ↦ by cases h)⟩
      | one => exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
      | mid j y hy0 hy1 =>
        by_cases hij : i = j
        · subst hij; rw [oaddAux_mid_same]
          let _ : Nontrivial (E i) := ⟨⟨x, 0, hx0⟩⟩
          have h1 : (oadd? x y).map (of i) = some one ↔ oadd? x y = some 1 := by
            rw [← of_one_ctor i]
            cases hxy : oadd? x y with
            | none => simp
            | some w => simp [Option.map_some, (of_injective i).eq_iff]
          change (oadd? x y).map (of i) = some one ↔ _
          rw [h1, oadd?_eq_one_iff]
          refine ⟨fun h ↦ by subst h; rfl, fun heq ↦ ?_⟩
          have hval := congrArg (fun u : HorizontalSumEA ι E ↦
            match u with
            | mid k v _ _ =>
              @dite (E i) (k = i) (Classical.propDecidable _) (fun h ↦ h ▸ v) (fun _ ↦ x)
            | _ => x) heq
          dsimp only at hval; rw [dite_true rfl, dite_true rfl] at hval; exact hval
        · rw [oaddAux_mid_ne hij]
          exact ⟨(fun h ↦ by cases h), (fun heq ↦ by cases heq; exact (hij rfl).elim)⟩
  ortho_one_iff a := by
    cases a with
    | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | one => exact ⟨(fun h ↦ by cases h), (fun h ↦ by change one = zero at h; cases h)⟩
    | mid _ _ _ _ => exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩

@[grind =] theorem zero_eq_zero : (zero : HorizontalSumEA ι E) = 0 := by rfl

@[grind =] theorem one_eq_one : (one : HorizontalSumEA ι E) = 1 := by rfl

/-- The embedding `HorizontalSumEA.of i` sends `0` to `0`. -/
@[simp, grind =] theorem of_zero (i : ι) : of (E := E) i 0 = 0 := by exact of_zero_ctor i

/-- When `E i` is nontrivial, `HorizontalSumEA.of i` sends `1` to `1`. -/
@[simp, grind =] theorem of_one (i : ι) [Nontrivial (E i)] : of (E := E) i 1 = 1 := by
  exact of_one_ctor i

/-- When `E i` is nontrivial, `HorizontalSumEA.of i` preserves orthocomplements. -/
@[simp, grind =] theorem of_compl (i : ι) [Nontrivial (E i)] (x : E i) :
    of i (EffectAlgebra.compl x) = EffectAlgebra.compl (of i x) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [compl_zero, of_one, of_zero, compl_zero]
  · by_cases hx1 : x = 1
    · subst hx1; rw [compl_one, of_zero, of_one, compl_one]
    · have hc0 : EffectAlgebra.compl x ≠ 0 := fun h ↦ hx1 (compl_eq_zero_iff.mp h)
      have hc1 : EffectAlgebra.compl x ≠ 1 := fun h ↦ hx0 (compl_eq_one_iff.mp h)
      rw [of_mid hx0 hx1, of_mid hc0 hc1]; rfl

/-- When `E i` is nontrivial, `HorizontalSumEA.of i` preserves partial addition `oadd?`. -/
theorem of_oadd? (i : ι) [Nontrivial (E i)] (x y : E i) :
    oadd? (of i x) (of i y) = (oadd? x y).map (of i) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [of_zero, zero_oadd?, zero_oadd?]; rfl
  · by_cases hy0 : y = 0
    · subst hy0; rw [of_zero, oadd?_zero, oadd?_zero]; rfl
    · by_cases hx1 : x = 1
      · subst hx1; rw [of_one i]
        have hnone : oadd? (1 : E i) y = none := by
          rw [oadd?_comm]; by_contra hne
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
          exact hy0 ((ortho_one_iff y).mp (by simp [hw]))
        rw [hnone]
        rcases hy_eq : of i y with _ | _ | ⟨j, v, hv0, hv1⟩
        · exact (hy0 (of_injective i (hy_eq.trans (of_zero_ctor i).symm))).elim
        · rfl
        · rfl
      · by_cases hy1 : y = 1
        · subst hy1; rw [of_one i]
          have hnone : oadd? x (1 : E i) = none := by
            by_contra hne
            obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
            exact hx0 ((ortho_one_iff x).mp (by simp [hw]))
          rw [hnone]
          rcases hx_eq : of i x with _ | _ | ⟨j, u, hu0, hu1⟩
          · exact (hx0 (of_injective i (hx_eq.trans (of_zero_ctor i).symm))).elim
          · rfl
          · rfl
        · rw [of_mid hx0 hx1, of_mid hy0 hy1]
          exact oaddAux_mid_same hx0 hx1 hy0 hy1

/-- Every horizontal sum `HorizontalSumEA ι E` is nontrivial (`zero ≠ one`). -/
instance instNontrivial : Nontrivial (HorizontalSumEA ι E) :=
  ⟨⟨0, 1, fun h ↦ by cases h⟩⟩

/-- Nonzero elements from distinct summands of `HorizontalSumEA ι E` are never orthogonal. -/
theorem oadd?_of_ne {i j : ι} (hij : i ≠ j) {x : E i} {y : E j} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    oadd? (of i x) (of j y) = none := by
  let _ : Nontrivial (E i) := ⟨⟨x, 0, hx0⟩⟩
  let _ : Nontrivial (E j) := ⟨⟨y, 0, hy0⟩⟩
  by_cases hx1 : x = 1
  · subst hx1
    rw [of_one i]
    exact oaddAux_one_of y hy0
  · by_cases hy1 : y = 1
    · subst hy1
      rw [of_one j]
      exact oaddAux_of_one x hx0
    · rw [of_mid hx0 hx1, of_mid hy0 hy1]
      exact oaddAux_mid_ne hij hx0 hx1 hy0 hy1

/-- Proper interior elements from distinct summands of `HorizontalSumEA ι E` are incomparable. -/
theorem not_of_le_of_ne {i j : ι} (hij : i ≠ j) {x : E i} {y : E j}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ¬ (of i x ≤ of j y) := by
  rw [of_mid hx0 hx1, of_mid hy0 hy1, le_def]
  rintro ⟨w, hw⟩
  cases w with
  | zero =>
    have hmid : mid i x hx0 hx1 = mid j y hy0 hy1 := Option.some.inj hw
    cases hmid
    exact hij rfl
  | one => cases hw
  | mid k z hz0 hz1 =>
    by_cases hik : i = k
    · subst hik
      change HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid i z hz0 hz1) =
        some (mid j y hy0 hy1) at hw
      rw [oaddAux_mid_same hx0 hx1 hz0 hz1, Option.map_eq_some_iff] at hw
      rcases hw with ⟨s, _, hs⟩
      by_cases hs0 : s = 0
      · subst hs0; rw [of_zero_ctor] at hs; cases hs
      · let _ : Nontrivial (E i) := ⟨⟨s, 0, hs0⟩⟩
        by_cases hs1 : s = 1
        · subst hs1; rw [of_one_ctor] at hs; cases hs
        · rw [of_mid hs0 hs1] at hs; cases hs; exact hij rfl
    · change HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid k z hz0 hz1) =
        some (mid j y hy0 hy1) at hw
      rw [oaddAux_mid_ne hik hx0 hx1 hz0 hz1] at hw
      cases hw

/-- Each canonical embedding `HorizontalSumEA.of i` preserves and reflects the natural order. -/
@[simp]
theorem of_le_iff (i : ι) {x y : E i} : of i x ≤ of i y ↔ x ≤ y := by
  by_cases hnt : Nontrivial (E i)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases le_def.mp h with ⟨c, hc⟩
      cases c with
      | zero =>
        rw [zero_eq_zero, oadd?_zero] at hc
        exact le_of_eq (of_injective i (Option.some.inj hc))
      | one =>
        rw [one_eq_one] at hc
        have hx0 : of i x = 0 := (ortho_one_iff (of i x)).mp (by simp [hc])
        have hx : x = 0 := of_injective i (hx0.trans (of_zero i).symm)
        subst hx
        exact zero_le y
      | mid j z hz0 hz1 =>
        by_cases hij : i = j
        · subst hij
          rw [← of_mid hz0 hz1, of_oadd? i, Option.map_eq_some_iff] at hc
          rcases hc with ⟨w, hw, hwy⟩
          exact le_def.mpr ⟨z, (of_injective i hwy) ▸ hw⟩
        · exfalso
          by_cases hx0 : x = 0
          · subst hx0
            rw [of_zero, zero_oadd?] at hc
            have hmid := Option.some.inj hc
            by_cases hy0 : y = 0
            · subst hy0; rw [of_zero_ctor] at hmid; cases hmid
            · by_cases hy1 : y = 1
              · subst hy1; rw [of_one_ctor] at hmid; cases hmid
              · rw [of_mid hy0 hy1] at hmid; cases hmid; exact hij rfl
          · by_cases hx1 : x = 1
            · subst hx1
              rw [of_one] at hc
              cases hc
            · rw [of_mid hx0 hx1] at hc
              change HorizontalSumEA.oaddAux (mid i x hx0 hx1) (mid j z hz0 hz1) =
                some (of i y) at hc
              rw [oaddAux_mid_ne hij hx0 hx1 hz0 hz1] at hc
              cases hc
    · obtain ⟨c, hc⟩ := le_def.mp h
      exact le_def.mpr ⟨of i c, by rw [of_oadd? i, hc, Option.map_some]⟩
  · have : Subsingleton (E i) := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim x y]
    exact iff_of_true le_rfl le_rfl

end Operations

end HorizontalSumEA

open scoped EffectAlgebra.Instances in
/-- The 6-element Chinese lantern effect algebra `DiamondM2EA`, realized as the horizontal sum
of two copies of the 4-element Boolean effect algebra `Bool × Bool`. -/
abbrev DiamondM2EA : Type :=
  HorizontalSumEA Bool (fun _ ↦ Bool × Bool)

section DiamondSeparation

open GeneralizedEffectAlgebra EffectAlgebra
open scoped EffectAlgebra.Instances

private lemma horizontalSum_of_ne {ι : Type u} {E : ι → Type v} [∀ i, EffectAlgebra (E i)]
    {i j : ι} {x : E i} {y : E j} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hij : i ≠ j) :
    HorizontalSumEA.of i x ≠ HorizontalSumEA.of j y := by
  rw [HorizontalSumEA.of_mid hx0 hx1, HorizontalSumEA.of_mid hy0 hy1]
  intro h; cases h; exact hij rfl

private lemma horizontalSum_of_ne_zero {ι : Type u} {E : ι → Type v}
    [∀ i, EffectAlgebra (E i)] {i : ι} {x : E i} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HorizontalSumEA.of i x ≠ 0 := by
  rw [HorizontalSumEA.of_mid hx0 hx1, ← HorizontalSumEA.zero_eq_zero]
  intro h; cases h

private lemma horizontalSum_of_ne_one {ι : Type u} {E : ι → Type v}
    [∀ i, EffectAlgebra (E i)] {i : ι} {x : E i} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HorizontalSumEA.of i x ≠ 1 := by
  rw [HorizontalSumEA.of_mid hx0 hx1, ← HorizontalSumEA.one_eq_one]
  intro h; cases h

private lemma horizontalSum_le_of_bool_prod {target : Bool × Bool}
    (ht0 : target ≠ (0 : Bool × Bool)) (ht1 : target ≠ (1 : Bool × Bool))
    {y : DiamondM2EA} (h : y ≤ HorizontalSumEA.of true target) :
    y = 0 ∨ ∃ u : Bool × Bool, u ≠ 0 ∧ u ≠ 1 ∧ y = HorizontalSumEA.of true u ∧
      ∃ v : Bool × Bool, oadd? u v = some target := by
  have : Nontrivial (Bool × Bool) := ⟨⟨(true, false), (false, true), fun h ↦ by cases h⟩⟩
  rw [le_def] at h
  rcases h with ⟨d, hd⟩
  rw [HorizontalSumEA.of_mid (i := true) ht0 ht1] at hd
  cases y with
  | zero => exact Or.inl HorizontalSumEA.zero_eq_zero
  | one => cases d <;> cases hd
  | mid i u hu0 hu1 =>
    cases d with
    | zero =>
      have hmid := Option.some.inj hd
      have hi : i = true := by
        have := congrArg (fun z : DiamondM2EA ↦ match z with
          | HorizontalSumEA.mid idx _ _ _ => idx | _ => false) hmid
        simpa using this
      subst hi
      have hu : u = target := by
        have := congrArg (fun z : DiamondM2EA ↦ match z with
          | HorizontalSumEA.mid _ val _ _ => val | _ => (false, false)) hmid
        simpa using this
      subst hu
      exact Or.inr ⟨u, hu0, hu1, (HorizontalSumEA.of_mid (i := true) hu0 hu1).symm,
        ⟨0, oadd?_zero u⟩⟩
    | one => cases hd
    | mid j v hv0 hv1 =>
      by_cases hij : i = j
      · subst hij
        rw [← HorizontalSumEA.of_mid (i := i) hu0 hu1, ← HorizontalSumEA.of_mid (i := i) hv0 hv1,
          HorizontalSumEA.of_oadd?] at hd
        cases huv : oadd? u v with
        | none => rw [huv] at hd; cases hd
        | some s =>
          rw [huv, Option.map_some, ← HorizontalSumEA.of_mid (i := true) ht0 ht1] at hd
          have hsome := Option.some.inj hd
          by_cases hs0 : s = 0
          · subst hs0; rw [HorizontalSumEA.of_zero] at hsome
            exact absurd hsome.symm (horizontalSum_of_ne_zero (i := true) ht0 ht1)
          · by_cases hs1 : s = 1
            · subst hs1; rw [HorizontalSumEA.of_one] at hsome
              exact absurd hsome.symm (horizontalSum_of_ne_one (i := true) ht0 ht1)
            · rw [HorizontalSumEA.of_mid (i := i) hs0 hs1,
                HorizontalSumEA.of_mid (i := true) ht0 ht1] at hsome
              have hi : i = true := by
                have := congrArg (fun z : DiamondM2EA ↦ match z with
                  | HorizontalSumEA.mid idx _ _ _ => idx | _ => false) hsome
                simpa using this
              subst hi
              have hst : s = target := by
                have := congrArg (fun z : DiamondM2EA ↦ match z with
                  | HorizontalSumEA.mid _ val _ _ => val | _ => (false, false)) hsome
                simpa using this
              subst hst
              exact Or.inr ⟨u, hu0, hu1, (HorizontalSumEA.of_mid (i := true) hu0 hu1).symm,
                ⟨v, huv⟩⟩
      · have hnone : oadd? (HorizontalSumEA.mid (E := fun _ ↦ Bool × Bool) i u hu0 hu1)
            (HorizontalSumEA.mid (E := fun _ ↦ Bool × Bool) j v hv0 hv1) = none :=
          HorizontalSumEA.oaddAux_mid_ne hij hu0 hu1 hv0 hv1
        rw [hnone] at hd; cases hd

private lemma prod_bool_atom_le {u target : Bool × Bool}
    (hu0 : u ≠ (0 : Bool × Bool)) (ht1 : target ≠ (1 : Bool × Bool))
    (h : ∃ v : Bool × Bool, oadd? u v = some target) : u = target := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨t₁, t₂⟩ := target
  rcases h with ⟨⟨v₁, v₂⟩, hv⟩
  rw [prod_oadd?_eq_some_iff, bool_oadd?, bool_oadd?] at hv
  have hu0' : ¬ (u₁ = false ∧ u₂ = false) := by
    rintro ⟨rfl, rfl⟩; exact hu0 prod_zero_def.symm
  have ht1' : ¬ (t₁ = true ∧ t₂ = true) := by
    rintro ⟨rfl, rfl⟩; exact ht1 prod_one_def.symm
  cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> cases t₁ <;> cases t₂ <;>
    simp at hv hu0' ht1' ⊢

/-- The 6-element Chinese lantern horizontal sum `HorizontalSumEA Bool (fun _ ↦ Bool × Bool)`
does not satisfy the Riesz decomposition property: an atom `a` in the `false` summand satisfies
`a ≤ b₁ ⊕ b₂ = 1` for complementary atoms `b₁, b₂` in the `true` summand, yet admits no
decomposition `a = a₁ ⊕ a₂` with `a₁ ≤ b₁` and `a₂ ≤ b₂`. -/
theorem not_hasRieszDecomposition_horizontalSumEA :
    ¬ HasRieszDecomposition (HorizontalSumEA Bool (fun _ ↦ Bool × Bool)) := by
  intro hRiesz
  have htf0 : (true, false) ≠ (0 : Bool × Bool) := by
    intro h; have := congrArg Prod.fst h; simp at this
  have htf1 : (true, false) ≠ (1 : Bool × Bool) := by
    intro h; have := congrArg Prod.snd h; simp at this
  have hft0 : (false, true) ≠ (0 : Bool × Bool) := by
    intro h; have := congrArg Prod.snd h; simp at this
  have hft1 : (false, true) ≠ (1 : Bool × Bool) := by
    intro h; have := congrArg Prod.fst h; simp at this
  have : Nontrivial (Bool × Bool) := ⟨⟨(true, false), (false, true), fun h ↦ by cases h⟩⟩
  let a : DiamondM2EA := HorizontalSumEA.of false (true, false)
  let b₁ : DiamondM2EA := HorizontalSumEA.of true (true, false)
  let b₂ : DiamondM2EA := HorizontalSumEA.of true (false, true)
  have hb_oadd? : oadd? b₁ b₂ = some 1 := by
    dsimp only [b₁, b₂]; rw [HorizontalSumEA.of_oadd?]
    have hc : EffectAlgebra.compl ((true, false) : Bool × Bool) = (false, true) := by simp
    have hprod : oadd? ((true, false) : Bool × Bool) (false, true) = some 1 :=
      hc ▸ oadd?_compl_self ((true, false) : Bool × Bool)
    rw [hprod, Option.map_some, HorizontalSumEA.of_one]
  rcases oadd?_eq_some_iff.mp hb_oadd? with ⟨hb_ortho, hb_sum⟩
  obtain ⟨a₁, a₂, ha1, ha2, _, haeq⟩ :=
    hRiesz.exists_decomposition hb_ortho (hb_sum ▸ le_one a)
  rcases horizontalSum_le_of_bool_prod htf0 htf1 ha1 with rfl | ⟨u, hu0, _, rfl, hut⟩ <;>
    rcases horizontalSum_le_of_bool_prod hft0 hft1 ha2 with rfl | ⟨v, hv0, _, rfl, hvt⟩
  · rw [oadd_zero_right] at haeq
    exact horizontalSum_of_ne_zero (i := false) htf0 htf1 haeq
  · obtain rfl := prod_bool_atom_le hv0 hft1 hvt
    rw [oadd_zero_left] at haeq
    exact horizontalSum_of_ne htf0 htf1 hft0 hft1 Bool.false_ne_true haeq
  · obtain rfl := prod_bool_atom_le hu0 htf1 hut
    rw [oadd_zero_right] at haeq
    exact horizontalSum_of_ne htf0 htf1 htf0 htf1 Bool.false_ne_true haeq
  · obtain rfl := prod_bool_atom_le hu0 htf1 hut
    obtain rfl := prod_bool_atom_le hv0 hft1 hvt
    change a = oadd b₁ b₂ at haeq
    rw [hb_sum] at haeq
    exact horizontalSum_of_ne_one (i := false) htf0 htf1 haeq

/-- `DiamondM2EA` does not satisfy `Order.HasRieszDecomposition`. -/
theorem not_hasRieszDecomposition_diamondM2EA : ¬ HasRieszDecomposition DiamondM2EA :=
  not_hasRieszDecomposition_horizontalSumEA

end DiamondSeparation

end Order
