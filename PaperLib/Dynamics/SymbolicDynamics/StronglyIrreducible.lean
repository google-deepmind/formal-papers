/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import PaperLib.Dynamics.SymbolicDynamics.SubshiftAut

/-!
# Strongly Irreducible Group Subshifts

This module develops strongly irreducible multiplicative subshifts on the canonical carrier
`SymbolicDynamics.FullShift.MulSubshift A G`, establishes their pointwise-separation
characterization, proves closure and degenerate-regime properties (full shift, empty subshift,
subsingleton subshifts, and subshifts over finite groups), proves invariance under group
isomorphisms via `MulSubshift.comapMulEquiv`, and provides positive and negative separation
examples over `Bool` and `Multiplicative ℤ` distinguishing strong irreducibility from finite type
on infinite groups. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Because `Mathlib.Dynamics.SymbolicDynamics.Basic` defines the shift action by left translation
`mulShift g x h = x (g * h)`, strong irreducibility uses right-multiplication separation
`Disjoint (F₁ : Set G) ((F₂ : Set G) * (K : Set G))`, equivalently
`∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K`.

## Main definitions

* `SymbolicDynamics.FullShift.MulSubshift.IsStronglyIrreducible`: strong irreducibility (uniform
  finite-gap window gluing) for a multiplicative subshift `X : MulSubshift A G`.

## Main results

* `SymbolicDynamics.FullShift.disjoint_mul_iff_inv_mul_notMem`,
  `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_def`,
  `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_iff`,
  `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_iff_disjoint_mul`:
  definitional and pointwise-set separation characterizations of strong irreducibility.
* `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_top`,
  `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_bot`,
  `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_of_subsingleton`,
  `SymbolicDynamics.FullShift.MulSubshift.isStronglyIrreducible_of_finite_group`,
  `SymbolicDynamics.FullShift.MulSubshift.comapMulEquiv_isStronglyIrreducible_iff`:
  closure under `⊤`, `⊥`, subsingleton subshifts, finite groups, and group-isomorphism pullbacks.
* `SymbolicDynamics.FullShift.isStronglyIrreducible_top_bool_multiplicative_int`,
  `SymbolicDynamics.FullShift.not_isStronglyIrreducible_constBoolSubshift`,
  `SymbolicDynamics.FullShift.constBoolSubshift_multiplicative_int_isOfFiniteType`,
  `SymbolicDynamics.FullShift.exists_sft_not_isStronglyIrreducible_bool_multiplicative_int`:
  concrete examples separating strong irreducibility from finite type on `Bool` and
  `Multiplicative ℤ`.

## References

* R. Burton and J. E. Steif, *Non-uniqueness of measures of maximal entropy for subshifts of
  finite type*, Ergodic Theory Dynam. Systems **14** (1994), no. 2, 213–235,
  `doi:10.1017/s0143385700007859`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer, Berlin, 2010, `doi:10.1007/978-3-642-14034-1`.
* T. Ceccherini-Silberstein and M. Coornaert, *On the density of periodic configurations in
  strongly irreducible subshifts*, Nonlinearity **25** (2012), no. 7, 2119–2131,
  `doi:10.1088/0951-7715/25/7/2119`.
* D. Kerr and H. Li, *Ergodic Theory: Independence and Dichotomies*, Springer Monographs in
  Mathematics, Springer, Cham, 2016, `doi:10.1007/978-3-319-49847-8`.
* S. J. Lightwood, *Morphisms from non-periodic $\mathbb{Z}^2$ subshifts I: constructing embeddings
  from homomorphisms*, Ergodic Theory Dynam. Systems **23** (2003), no. 2, 587–609,
  `doi:10.1017/s014338570200130x`.
* R. Pavlov, *Approximating the hard square entropy constant with probabilistic methods*, Ann.
  Probab. **40** (2012), no. 6, 2362–2399, `doi:10.1214/11-aop681`.
* Jacob Raymond, *Shifts of Finite Type on Locally Finite Groups*, arXiv:2304.07582 (2023)
  (source licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift, strongly irreducible, subshift of finite type, group action
-/

public section

noncomputable section

open Function Set
open scoped Pointwise

namespace SymbolicDynamics.FullShift

/-! ### 1. Definition and separation characterizations -/

section Definition

variable {A G : Type*} [Group G]

/-- Right-multiplication disjointness `Disjoint (F₁ : Set G) ((F₂ : Set G) * (K : Set G))` holds
if and only if `b⁻¹ * a ∉ K` for all `a ∈ F₁` and `b ∈ F₂`. -/
theorem disjoint_mul_iff_inv_mul_notMem (F₁ F₂ K : Finset G) :
    Disjoint (F₁ : Set G) ((F₂ : Set G) * (K : Set G)) ↔
      ∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K := by
  rw [Set.disjoint_left]
  constructor
  · intro h a ha b hb hmem
    refine h ha ?_
    rw [← mul_inv_cancel_left b a]
    exact Set.mul_mem_mul hb hmem
  · intro h a ha hmul
    rcases Set.mem_mul.mp hmul with ⟨b, hb, k, hk, rfl⟩
    exact h (b * k) ha b hb (by rw [inv_mul_cancel_left]; exact hk)

variable [TopologicalSpace A]

/-- A multiplicative subshift `X : MulSubshift A G` is **strongly irreducible** if there exists a
finite separating set `K : Finset G` such that any two admissible configurations on finite windows
`F₁, F₂` separated by `∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K` can be jointly realized by a single
configuration in `X`. -/
@[expose] def MulSubshift.IsStronglyIrreducible (X : MulSubshift A G) : Prop :=
  ∃ K : Finset G, ∀ (F₁ F₂ : Finset G) (x₁ x₂ : G → A),
    x₁ ∈ X → x₂ ∈ X →
    (∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K) →
    ∃ x ∈ X, (∀ a ∈ F₁, x a = x₁ a) ∧ (∀ b ∈ F₂, x b = x₂ b)

/-- Definitional expansion of `MulSubshift.IsStronglyIrreducible`. -/
theorem MulSubshift.isStronglyIrreducible_def (X : MulSubshift A G) :
    X.IsStronglyIrreducible =
      (∃ K : Finset G, ∀ (F₁ F₂ : Finset G) (x₁ x₂ : G → A),
        x₁ ∈ X → x₂ ∈ X →
        (∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K) →
        ∃ x ∈ X, (∀ a ∈ F₁, x a = x₁ a) ∧ (∀ b ∈ F₂, x b = x₂ b)) := rfl

/-- Characterization of `MulSubshift.IsStronglyIrreducible`. -/
@[simp, grind =]
theorem MulSubshift.isStronglyIrreducible_iff {X : MulSubshift A G} :
    X.IsStronglyIrreducible ↔
      ∃ K : Finset G, ∀ (F₁ F₂ : Finset G) (x₁ x₂ : G → A),
        x₁ ∈ X → x₂ ∈ X →
        (∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K) →
        ∃ x ∈ X, (∀ a ∈ F₁, x a = x₁ a) ∧ (∀ b ∈ F₂, x b = x₂ b) := Iff.rfl

/-- Pointwise-set formulation of strong irreducibility using `Disjoint F₁ (F₂ * K)`. -/
theorem MulSubshift.isStronglyIrreducible_iff_disjoint_mul {X : MulSubshift A G} :
    X.IsStronglyIrreducible ↔
      ∃ K : Finset G, ∀ (F₁ F₂ : Finset G) (x₁ x₂ : G → A),
        x₁ ∈ X → x₂ ∈ X →
        Disjoint (F₁ : Set G) ((F₂ : Set G) * (K : Set G)) →
        ∃ x ∈ X, (∀ a ∈ F₁, x a = x₁ a) ∧ (∀ b ∈ F₂, x b = x₂ b) := by
  simp only [MulSubshift.isStronglyIrreducible_iff, disjoint_mul_iff_inv_mul_notMem]

end Definition

/-! ### 2. Basic properties and group-isomorphism invariance -/

section BasicProperties

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- The full shift `⊤` is strongly irreducible (with separating set `{1}`). -/
theorem MulSubshift.isStronglyIrreducible_top :
    (⊤ : MulSubshift A G).IsStronglyIrreducible := by
  classical
  refine ⟨{1}, fun F₁ F₂ x₁ x₂ _ _ hsep ↦ ?_⟩
  refine ⟨fun g ↦ if g ∈ F₁ then x₁ g else x₂ g, MulSubshift.mem_top _,
    fun a ha ↦ ite_eq_left ha, fun b hb ↦ ite_eq_right fun hbF₁ ↦ ?_⟩
  exact hsep b hbF₁ b hb (by simpa only [inv_mul_cancel] using Finset.mem_singleton_self (1 : G))

/-- The empty subshift `⊥` is vacuously strongly irreducible. -/
theorem MulSubshift.isStronglyIrreducible_bot :
    (⊥ : MulSubshift A G).IsStronglyIrreducible :=
  ⟨∅, fun _ _ _ _ hx₁ ↦ (MulSubshift.notMem_bot _ hx₁).elim⟩

/-- Any subshift with at most one configuration is strongly irreducible. -/
theorem MulSubshift.isStronglyIrreducible_of_subsingleton {X : MulSubshift A G}
    [Subsingleton X] : X.IsStronglyIrreducible :=
  ⟨∅, fun _ _ x₁ x₂ hx₁ hx₂ _ ↦ by
    have hxeq : x₁ = x₂ := congrArg Subtype.val (Subsingleton.elim (⟨x₁, hx₁⟩ : X) ⟨x₂, hx₂⟩)
    exact ⟨x₁, hx₁, fun _ _ ↦ rfl, fun b _ ↦ hxeq ▸ rfl⟩⟩

/-- Every subshift over a finite group `G` is strongly irreducible (with separating set `univ`). -/
theorem MulSubshift.isStronglyIrreducible_of_finite_group [Finite G] (X : MulSubshift A G) :
    X.IsStronglyIrreducible := by
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨Finset.univ, fun F₁ F₂ x₁ x₂ hx₁ hx₂ hsep ↦ ?_⟩
  rcases F₁.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨x₂, hx₂, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ ↦ rfl⟩
  · refine ⟨x₁, hx₁, fun _ _ ↦ rfl, fun b hb ↦ ?_⟩
    exact (hsep a ha b hb (Finset.mem_univ _)).elim

private theorem comapMulEquiv_isStronglyIrreducible {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {X : MulSubshift A G₂} (e : G₁ ≃* G₂) (hX : X.IsStronglyIrreducible) :
    (X.comapMulEquiv e).IsStronglyIrreducible := by
  rcases hX with ⟨K, hK⟩
  refine ⟨K.map e.symm.toEmbedding, fun F₁ F₂ x₁ x₂ hx₁ hx₂ hsep ↦ ?_⟩
  have hsep₂ : ∀ a ∈ F₁.map e.toEmbedding, ∀ b ∈ F₂.map e.toEmbedding, b⁻¹ * a ∉ K := by
    intro a ha b hb hmem
    rcases Finset.mem_map.mp ha with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b₁, hb₁, rfl⟩
    refine hsep a₁ ha₁ b₁ hb₁ (Finset.mem_map.mpr ⟨(e b₁)⁻¹ * e a₁, hmem, ?_⟩)
    change e.symm ((e b₁)⁻¹ * e a₁) = b₁⁻¹ * a₁
    rw [map_mul, map_inv, e.symm_apply_apply, e.symm_apply_apply]
  obtain ⟨y, hyX, hy₁, hy₂⟩ :=
    hK (F₁.map e.toEmbedding) (F₂.map e.toEmbedding)
      (fun g₂ ↦ x₁ (e.symm g₂)) (fun g₂ ↦ x₂ (e.symm g₂)) hx₁ hx₂ hsep₂
  refine ⟨fun g₁ ↦ y (e g₁), ?_, fun a₁ ha₁ ↦ ?_, fun b₁ hb₁ ↦ ?_⟩
  · simpa only [MulSubshift.mem_comapMulEquiv_iff, MulEquiv.apply_symm_apply] using hyX
  · simpa only [MulEquiv.symm_apply_apply] using hy₁ (e a₁) (Finset.mem_map_of_mem _ ha₁)
  · simpa only [MulEquiv.symm_apply_apply] using hy₂ (e b₁) (Finset.mem_map_of_mem _ hb₁)

/-- Group-isomorphism transport preserves `MulSubshift.IsStronglyIrreducible` in both directions. -/
theorem MulSubshift.comapMulEquiv_isStronglyIrreducible_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {X : MulSubshift A G₂} (e : G₁ ≃* G₂) :
    (X.comapMulEquiv e).IsStronglyIrreducible ↔ X.IsStronglyIrreducible :=
  ⟨fun h ↦ X.comapMulEquiv_symm_comapMulEquiv e ▸ comapMulEquiv_isStronglyIrreducible e.symm h,
    comapMulEquiv_isStronglyIrreducible e⟩

end BasicProperties

/-! ### 3. Concrete separation examples on nontrivial carriers -/

section Witnesses

private lemma mulOccursInAt_fromConfig_pair {G : Type*} [DecidableEq G] [Monoid G]
    (a b : G) (c x : G → Bool) (g : G) :
    (Pattern.fromConfig c {a, b}).mulOccursInAt x g ↔ x (g * a) = c a ∧ x (g * b) = c b := by
  rw [Pattern.mulOccursInAt_iff, Pattern.fromConfig_support]
  constructor
  · intro h
    have ha : a ∈ ({a, b} : Finset G) := Finset.mem_insert_self a {b}
    have hb : b ∈ ({a, b} : Finset G) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact ⟨by simpa only [Pattern.fromConfig_config_of_mem c {a, b} ha] using h a ha,
      by simpa only [Pattern.fromConfig_config_of_mem c {a, b} hb] using h b hb⟩
  · rintro ⟨ha, hb⟩ u hu
    rw [Pattern.fromConfig_config_of_mem c {a, b} hu]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ha
    · rw [Finset.mem_singleton.mp hu']
      exact hb

/-- Positive example: the full binary shift on `Multiplicative ℤ` is strongly irreducible. -/
theorem isStronglyIrreducible_top_bool_multiplicative_int :
    (⊤ : MulSubshift Bool (Multiplicative ℤ)).IsStronglyIrreducible :=
  MulSubshift.isStronglyIrreducible_top

/-- Negative example on any infinite group `G`: the two-point constant subshift
`constBoolSubshift G` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_constBoolSubshift {G : Type*} [Group G] [Infinite G] :
    ¬ (constBoolSubshift G).IsStronglyIrreducible := by
  rintro ⟨K, hK⟩
  obtain ⟨a, haK⟩ := Infinite.exists_notMem_finset K
  have hsep : ∀ u ∈ ({a} : Finset G), ∀ v ∈ ({1} : Finset G), v⁻¹ * u ∉ K := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, inv_one, one_mul]
    exact haK
  obtain ⟨x, hx, hxa, hx1⟩ :=
    hK {a} {1} (fun _ ↦ true) (fun _ ↦ false) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsep
  have h1 : x a = true := hxa a (Finset.mem_singleton_self a)
  have h2 : x 1 = false := hx1 1 (Finset.mem_singleton_self 1)
  have h3 : x a = x 1 := hx a 1
  rw [h1, h2] at h3
  exact Bool.noConfusion h3

/-- The two-point constant binary subshift on `Multiplicative ℤ` is a subshift of finite type. -/
theorem constBoolSubshift_multiplicative_int_isOfFiniteType :
    (constBoolSubshift (Multiplicative ℤ)).IsOfFiniteType := by
  classical
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let W : Finset (Multiplicative ℤ) := {1, g₁}
  let p₀₁ : Pattern Bool (Multiplicative ℤ) :=
    Pattern.fromConfig (fun g ↦ decide (g = g₁)) W
  let p₁₀ : Pattern Bool (Multiplicative ℤ) :=
    Pattern.fromConfig (fun g ↦ decide (g = 1)) W
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ by
    have := congrArg Multiplicative.toAdd h
    simp [g₁] at this
  have hp₀₁ : ∀ x g, p₀₁.mulOccursInAt x g ↔ x (g * 1) = false ∧ x (g * g₁) = true :=
    fun x g ↦ by
      simpa only [p₀₁, W, decide_eq_false hg₁_ne.symm, decide_true] using
        mulOccursInAt_fromConfig_pair 1 g₁ (fun g ↦ decide (g = g₁)) x g
  have hp₁₀ : ∀ x g, p₁₀.mulOccursInAt x g ↔ x (g * 1) = true ∧ x (g * g₁) = false :=
    fun x g ↦ by
      simpa only [p₁₀, W, decide_true, decide_eq_false hg₁_ne] using
        mulOccursInAt_fromConfig_pair 1 g₁ (fun g ↦ decide (g = 1)) x g
  refine ⟨{p₀₁, p₁₀}, ?_⟩
  ext x
  rw [mem_constBoolSubshift_iff, MulSubshift.mem_ofForbidden_iff]
  constructor
  -- Step 1: Constant configurations avoid `{p₀₁, p₁₀}` because `x (g * 1) = x (g * g₁)`.
  · intro hx p hp g hoc
    have hxeq : x (g * 1) = x (g * g₁) := hx (g * 1) (g * g₁)
    rcases Finset.mem_coe.mp hp |> Finset.mem_insert.mp with rfl | hp'
    · rcases (hp₀₁ x g).mp hoc with ⟨h1, h2⟩
      rw [h1, h2] at hxeq
      exact Bool.noConfusion hxeq
    · rw [Finset.mem_singleton.mp hp'] at hoc
      rcases (hp₁₀ x g).mp hoc with ⟨h1, h2⟩
      rw [h1, h2] at hxeq
      exact Bool.noConfusion hxeq
  -- Step 2: Any configuration avoiding `{p₀₁, p₁₀}` satisfies `x (g * g₁) = x g`, hence is constant
  -- along `ℤ` by `Int.induction_on`.
  · intro hforb
    have hstep : ∀ g : Multiplicative ℤ, x (g * g₁) = x g := fun g ↦ by
      cases hgx : x g <;> cases hgg₁ : x (g * g₁)
      · rfl
      · exact (hforb p₀₁ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) g
          ((hp₀₁ x g).mpr ⟨by simpa only [mul_one] using hgx, hgg₁⟩)).elim
      · exact (hforb p₁₀
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          g ((hp₁₀ x g).mpr ⟨by simpa only [mul_one] using hgx, hgg₁⟩)).elim
      · rfl
    have hconst : ∀ n : ℤ, x (Multiplicative.ofAdd n) = x 1 := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        have hmul : Multiplicative.ofAdd ((k : ℤ) + 1) = Multiplicative.ofAdd (k : ℤ) * g₁ := by
          simp [g₁, ofAdd_add]
        rw [hmul, hstep, ih]
      | pred k ih =>
        have hmul : Multiplicative.ofAdd (-(k : ℤ) - 1) * g₁ = Multiplicative.ofAdd (-(k : ℤ)) := by
          simp [g₁]
        rw [← ih, ← hmul, hstep]
    intro k₁ k₂
    rw [← ofAdd_toAdd k₁, ← ofAdd_toAdd k₂, hconst, hconst]

/-- Combined separation example on `Bool` and `Multiplicative ℤ`: `constBoolSubshift` is a
nonempty SFT that is not strongly irreducible. -/
theorem exists_sft_not_isStronglyIrreducible_bool_multiplicative_int :
    ∃ X : MulSubshift Bool (Multiplicative ℤ),
      (X : Set (Multiplicative ℤ → Bool)).Nonempty ∧ X.IsOfFiniteType ∧
        ¬ X.IsStronglyIrreducible := by
  have _ : Infinite (Multiplicative ℤ) := Multiplicative.toAdd.infinite_iff.mpr inferInstance
  exact ⟨constBoolSubshift (Multiplicative ℤ), ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩,
    constBoolSubshift_multiplicative_int_isOfFiniteType,
    not_isStronglyIrreducible_constBoolSubshift⟩

end Witnesses

end SymbolicDynamics.FullShift
