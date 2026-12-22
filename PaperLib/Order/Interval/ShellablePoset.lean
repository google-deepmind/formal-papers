module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import PaperLib.Order.Interval.Intermediate
public import PaperLib.Order.SpecialMatching.Basic
public import Mathlib.Data.Finset.Grade
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FinCases
import TauCeti.Order.Chain

/-!
# Thin Graded Posets, Order Complexes, Shellability, and Pseudomanifold Structure

Combinatorial theory of thin `ℕ`-graded posets (`Order.IsThinPoset`), their order complexes
(`TauCeti.AbstractSimplicialComplex.orderComplex`), shellability transport, graded purity and
maximal chains, and the diamond-property pseudomanifold theorem (the combinatorial core of
Björner's theorem on thin shellable posets).

## Main declarations

- **Simplicial transport**: `PreAbstractSimplicialComplex.IsShellingOrder.image`,
  `PreAbstractSimplicialComplex.isShellable_map_iff`,
  `PreAbstractSimplicialComplex.IsShellable.isPseudomanifold_of_isWeakPseudomanifold`,
  `AbstractSimplicialComplex.IsShellable.isPseudomanifold_of_isWeakPseudomanifold`.
- **Thin posets & gradings**: `Order.exists_covBy_covBy_iff_le_grade_add_two`,
  `Order.isThinPoset_iff_covBy_exists_pair`, `Order.isThinPoset_iff_covBy_natCard_eq_two`,
  `Order.gradeOrderOrdConnected`, `Order.gradeOrderDualOfLe`, `Order.gradeOrderDual`,
  `Order.gradeOrderProd`, `Order.IsThinPoset.{ordConnected,Icc,Ioo,Ioi,prod}`,
  `Order.OrderIso.isThinPoset_iff`, `Order.isThinPoset_dual_iff_of_le`,
  `Order.isThinPoset_dual_iff`, `Order.isThinPoset_prod_iff`, `Order.isThinPoset_finset`.
- **Order complexes, links, & purity**:
  `Order.OrderIso.{map_orderComplex,isShellable_orderComplex_iff}`,
  `Order.map_toDual_orderComplex`, `Order.isShellable_orderComplex_dual_iff`,
  `Order.mem_map_orderComplex_subtype_iff`, `Order.link_orderComplex_Ici_eq_map_Ioi`,
  `Order.link_orderComplex_bot_top_eq_map_Ioo`, `Order.injOn_grade_of_isChain`,
  `Order.card_le_grade_sub_add_one_of_isChain`, `Order.exists_extension_chain_Icc`,
  `Order.isPure_orderComplex_{of_boundedOrder,Icc,Ioo,Ioi,of_finite}`,
  `Order.maximal_mem_orderComplex_{iff_card,iff_card_of_finite,Ioo_iff_card}`.
- **Pseudomanifolds & witnesses**:
  `Order.IsThinPoset.encard_incidentFacets_orderComplex_{of_mem,of_notMem,Ioo}`,
  `Order.IsThinPoset.isWeakPseudomanifold_orderComplex{,_Icc,_Ioi}`,
  `Order.IsThinPoset.isClosedWeakPseudomanifold_orderComplex_Ioo`,
  `Order.IsThinPoset.isPseudomanifold_orderComplex_{Ioo_,}of_isShellable`,
  `Order.isShellable_orderComplex_finset_fin_two`,
  `Order.isShellable_orderComplex_Ioo_finset_fin_three`, `Order.not_isThinPoset_threeDiamond`,
  `Order.not_isWeakPseudomanifold_orderComplex_threeDiamond`,
  `Order.not_isShellable_orderComplex_bool_sum`.

## References

* Huanchen Bao, Xuhua He, *Product structure and regularity theorem for totally nonnegative flag
  varieties*, arXiv:2203.02137 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex

/-! ### 1. Simplicial Relabeling Transport and Shellable Pseudomanifolds -/

namespace PreAbstractSimplicialComplex
section Transport

variable {ι κ : Type*}

/-- Pushing a shelling order forward along an injective map `f : ι → κ` yields a shelling order of
the same dimension. -/
theorem IsShellingOrder.image [DecidableEq κ] {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {f : ι → κ} (hf : Function.Injective f) :
    IsShellingOrder d (fun j ↦ (F j).image f) := by
  classical
  obtain ⟨hcard, hshell⟩ := isShellingOrder_iff_finset.mp hF
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ by rw [Finset.card_image_of_injective _ hf, hcard],
    fun i j hij ↦ ?_⟩
  obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
  exact ⟨k, f x, hkj, Finset.mem_image_of_mem f hxj,
    by rw [← Finset.image_inter _ _ hf, ← Finset.image_inter _ _ hf]
       exact Finset.image_subset_image hsub,
    by rw [← Finset.image_inter _ _ hf, hker, Finset.image_erase hf]⟩

private theorem ofFacets_image [DecidableEq κ] {m : ℕ} (F : Fin m → Finset ι) (f : ι → κ) :
    (ofFacets F).map f = ofFacets (fun j ↦ (F j).image f) := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_ofFacets_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ let ⟨hσne, j, hσj⟩ := mem_ofFacets_iff.mp hσ
      ⟨hEq ▸ hσne.image f, j, hEq ▸ Finset.image_subset_image hσj⟩,
    fun ⟨hτne, j, hτj⟩ ↦ ?_⟩
  let σ : Finset ι := (F j).filter fun x ↦ f x ∈ τ
  have himg : σ.image f = τ := by
    ext y; simp only [σ, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy, fun hy ↦ by
      obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hτj hy); exact ⟨x, ⟨hxFj, hy⟩, rfl⟩⟩
  obtain ⟨y, hy⟩ := hτne; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
  exact ⟨σ, mem_ofFacets_iff.mpr ⟨⟨x, hx⟩, j, Finset.filter_subset _ _⟩, himg⟩

/-- Injective vertex relabeling preserves and reflects shellability of a simplicial precomplex. -/
theorem isShellable_map_iff [DecidableEq κ] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).IsShellable d ↔ K.IsShellable d := by
  classical
  rw [isShellable_iff, isShellable_iff]
  refine ⟨fun ⟨m, G, hG, hEq⟩ ↦ ?_,
    fun ⟨m, F, hF, hEq⟩ ↦ ⟨m, fun j ↦ (F j).image f, hF.image hf, hEq ▸ ofFacets_image F f⟩⟩
  obtain ⟨hcard, hshell⟩ := isShellingOrder_iff_finset.mp hG
  choose F hFK hFimg using fun j : Fin m ↦ mem_map_iff.mp (hEq ▸ mem_ofFacets_iff.mpr
    ⟨Finset.card_pos.mp (by rw [hcard j]; omega), j, Finset.Subset.rfl⟩)
  have hFshell : IsShellingOrder d F := by
    refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ by
      rw [← Finset.card_image_of_injective (F j) hf, hFimg j, hcard j], fun i j hij ↦ ?_⟩
    obtain ⟨k, y, hkj, hyj, hsub, hker⟩ := hshell i j hij
    obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hFimg j ▸ hyj)
    refine ⟨k, x, hkj, hxFj, ?_, Finset.image_injective hf ?_⟩
    · rw [← Finset.image_subset_image_iff hf, Finset.image_inter _ _ hf,
        Finset.image_inter _ _ hf, hFimg i, hFimg j, hFimg k]; exact hsub
    · rw [Finset.image_inter _ _ hf, Finset.image_erase hf, hFimg k, hFimg j]; exact hker
  have hmap : K.map f = (ofFacets F).map f := by rw [hEq, ofFacets_image]; simp only [hFimg]
  refine ⟨m, F, hFshell, SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap.symm ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'

/-- Every shellable weak `d`-pseudomanifold is strongly ridge-connected, hence a strong
`d`-pseudomanifold. -/
theorem IsShellable.isPseudomanifold_of_isWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hshell : K.IsShellable d) (hweak : K.IsWeakPseudomanifold d) :
    K.IsPseudomanifold d := by
  classical
  refine isPseudomanifold_iff.mpr ⟨hweak, fun σ₁ σ₂ ↦ ?_⟩
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  obtain ⟨hFcard, hFshell⟩ := isShellingOrder_iff_finset.mp hF
  let Facet := {σ : Finset ι // σ ∈ ofFacets F ∧ σ.card = d + 1}
  let R : Facet → Facet → Prop := fun a b ↦ RidgeAdjacent d a.val b.val
  have hmem : ∀ j : Fin m, F j ∈ ofFacets F ∧ (F j).card = d + 1 := fun j ↦
    ⟨mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp (by rw [hFcard j]; omega), j, Finset.Subset.rfl⟩,
      hFcard j⟩
  have hfind : ∀ σ : Facet, ∃ j : Fin m, σ.val = F j := fun σ ↦ by
    obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp σ.property.1
    exact ⟨j, Finset.eq_of_subset_of_card_le hj (by rw [σ.property.2, hFcard j])⟩
  obtain ⟨j₁, hj₁⟩ := hfind σ₁; obtain ⟨j₂, hj₂⟩ := hfind σ₂
  have hm : 0 < m := Nat.zero_lt_of_lt j₁.isLt
  let f₀ : Facet := ⟨F ⟨0, hm⟩, hmem ⟨0, hm⟩⟩
  have hreach : ∀ n (hn : n < m), Relation.ReflTransGen R f₀ ⟨F ⟨n, hn⟩, hmem ⟨n, hn⟩⟩ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact .refl
      · obtain ⟨k, x, hkj, hxj, _, hker⟩ := hFshell ⟨0, hm⟩ ⟨n, hn⟩ hn_pos
        refine (ih k.val hkj k.isLt).tail (ridgeAdjacent_iff_card_inter.mpr
          ⟨fun heq ↦ hkj.ne (hF.injective heq), ?_⟩)
        rw [hker, Finset.card_erase_of_mem hxj, hFcard ⟨n, hn⟩]; omega
  have hsymm : ∀ a b : Facet, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hr; induction hr with
    | refl => exact .refl
    | @tail _ _ _ hyz ih => exact (Relation.ReflTransGen.single (r := R) hyz.symm).trans ih
  exact (hsymm f₀ σ₁ ((Subtype.ext hj₁.symm : (⟨F j₁, hmem j₁⟩ : Facet) = σ₁) ▸
    hreach j₁.val j₁.isLt)).trans ((Subtype.ext hj₂.symm : (⟨F j₂, hmem j₂⟩ : Facet) = σ₂) ▸
      hreach j₂.val j₂.isLt)

end Transport
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Every shellable weak `d`-pseudomanifold abstract simplicial complex is a strong
`d`-pseudomanifold. -/
theorem IsShellable.isPseudomanifold_of_isWeakPseudomanifold
    {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hshell : K.IsShellable d) (hweak : K.IsWeakPseudomanifold d) :
    K.IsPseudomanifold d :=
  isPseudomanifold_iff.mpr
    ((isShellable_def K d |>.mp hshell).isPseudomanifold_of_isWeakPseudomanifold
      (isWeakPseudomanifold_iff.mp hweak))

end AbstractSimplicialComplex

/-! ### 2. Covering Characterization, Induced Gradings, and Closure of `Order.IsThinPoset` -/

namespace Order

section ThinCharacterization

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

private lemma covBy_iff_lt_and_grade_add_one' [GradeOrder ℕ P] {x y : P} :
    x ⋖ y ↔ x < y ∧ grade ℕ y = grade ℕ x + 1 := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Nat.covBy_iff_add_one_eq, eq_comm]

/-- In an `ℕ`-graded poset, `x` and `z` are connected by a two-step covering chain `x ⋖ y ⋖ z`
iff `x ≤ z` and `grade ℕ z = grade ℕ x + 2`. -/
theorem exists_covBy_covBy_iff_le_grade_add_two [GradeOrder ℕ P] {x z : P} :
    (∃ y : P, x ⋖ y ∧ y ⋖ z) ↔ x ≤ z ∧ grade ℕ z = grade ℕ x + 2 := by
  constructor
  · rintro ⟨y, hxy, hyz⟩
    have := (covBy_iff_lt_and_grade_add_one'.mp hxy).2
    have := (covBy_iff_lt_and_grade_add_one'.mp hyz).2
    exact ⟨hxy.le.trans hyz.le, by omega⟩
  · rintro ⟨hxz, hgr⟩
    obtain ⟨y, hxy, hyz⟩ := exists_covBy_le_of_lt_of_gradeOrder
      (hxz.lt_of_ne fun h ↦ by subst h; omega)
    have := (covBy_iff_lt_and_grade_add_one'.mp hxy).2
    exact ⟨y, hxy, covBy_iff_lt_and_grade_add_one'.mpr
      ⟨hyz.lt_of_ne fun h ↦ by subst h; omega, by omega⟩⟩

/-- Grading-free covering characterization of `Order.IsThinPoset`: an `ℕ`-graded poset is thin iff
every two-step covering interval `(x, z)` consists of exactly two distinct elements. -/
theorem isThinPoset_iff_covBy_exists_pair [GradeOrder ℕ P] :
    IsThinPoset P ↔
      ∀ x z : P, (∃ y : P, x ⋖ y ∧ y ⋖ z) →
        ∃ y₁ y₂ : P, y₁ ≠ y₂ ∧ Set.Ioo x z = {y₁, y₂} := by
  rw [isThinPoset_iff_exists_Ioo_eq_pair]
  exact ⟨fun h x z hex ↦ let ⟨hxz, hgr⟩ := exists_covBy_covBy_iff_le_grade_add_two.mp hex
      h x z hxz hgr,
    fun h x z hxz hgr ↦ h x z (exists_covBy_covBy_iff_le_grade_add_two.mpr ⟨hxz, hgr⟩)⟩

/-- Cardinality covering characterization of `Order.IsThinPoset`: an `ℕ`-graded poset is thin iff
whenever `∃ y, x ⋖ y ∧ y ⋖ z`, the intermediate set `{y | x ⋖ y ∧ y ⋖ z}` has `Nat.card` equal
to `2`. -/
theorem isThinPoset_iff_covBy_natCard_eq_two [GradeOrder ℕ P] :
    IsThinPoset P ↔
      ∀ x z : P, (∃ y : P, x ⋖ y ∧ y ⋖ z) → Nat.card {y : P | x ⋖ y ∧ y ⋖ z} = 2 := by
  rw [isThinPoset_iff_covBy_exists_pair]
  refine forall₂_congr fun x z ↦ imp_congr_right fun hex ↦ ?_
  have hgr := (exists_covBy_covBy_iff_le_grade_add_two.mp hex).2
  have hset : {y : P | x ⋖ y ∧ y ⋖ z} = Set.Ioo x z :=
    Set.ext fun _ ↦ (mem_Ioo_iff_covBy_and_covBy hgr).symm
  rw [hset, Nat.card_coe_set_eq, Set.ncard_eq_two]

end ThinCharacterization

section InducedGradings

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Any order-connected subset `s` of an `ℕ`-graded poset inherits an `ℕ`-grading by restriction. -/
@[instance_reducible]
def gradeOrderOrdConnected [GradeOrder ℕ P] {s : Set P} (hs : s.OrdConnected) :
    GradeOrder ℕ s :=
  GradeOrder.liftRight Subtype.val (Subtype.val_strictMono _) fun _ _ h ↦
    h.image (OrderEmbedding.subtype _) (by simpa [Subtype.range_coe] using hs)

/-- The grade on an order-connected subposet equals the ambient grade. -/
@[simp, grind =]
theorem gradeOrderOrdConnected_grade [GradeOrder ℕ P] {s : Set P} (hs : s.OrdConnected) (x : s) :
    @grade ℕ s _ _ (gradeOrderOrdConnected hs) x = grade ℕ (x : P) := rfl

/-- If an `ℕ`-graded poset has grades bounded above by `N`, its order dual `Pᵒᵈ` inherits the
reversed `ℕ`-grading `x ↦ N - grade ℕ (ofDual x)`. -/
@[instance_reducible]
def gradeOrderDualOfLe [GradeOrder ℕ P] {N : ℕ} (hN : ∀ x : P, grade ℕ x ≤ N) :
    GradeOrder ℕ Pᵒᵈ where
  grade x := N - grade ℕ (OrderDual.ofDual x)
  grade_strictMono := fun a _ hab ↦ by
    dsimp only
    have := grade_strictMono (𝕆 := ℕ) (OrderDual.ofDual_lt_ofDual.mpr hab)
    have := hN (OrderDual.ofDual a); omega
  covBy_grade := fun a _ hab ↦ by
    have := (covBy_iff_lt_and_grade_add_one'.mp (ofDual_covBy_ofDual_iff.mpr hab)).2
    have := hN (OrderDual.ofDual a); rw [Nat.covBy_iff_add_one_eq]; omega

/-- Evaluation of `Order.gradeOrderDualOfLe`. -/
@[simp]
theorem gradeOrderDualOfLe_grade [GradeOrder ℕ P] {N : ℕ} (hN : ∀ x : P, grade ℕ x ≤ N)
    (x : Pᵒᵈ) :
    @grade ℕ Pᵒᵈ _ _ (gradeOrderDualOfLe hN) x = N - grade ℕ (OrderDual.ofDual x) := rfl

/-- For an `ℕ`-graded poset with top element `⊤`, its order dual `Pᵒᵈ` inherits the reversed
`ℕ`-grading `x ↦ grade ℕ ⊤ - grade ℕ (ofDual x)`. -/
@[instance_reducible]
def gradeOrderDual [OrderTop P] [GradeOrder ℕ P] : GradeOrder ℕ Pᵒᵈ :=
  gradeOrderDualOfLe (fun x ↦ grade_mono (le_top : x ≤ ⊤))

/-- Evaluation of `Order.gradeOrderDual`. -/
@[simp, grind =]
theorem gradeOrderDual_grade [OrderTop P] [GradeOrder ℕ P] (x : Pᵒᵈ) :
    @grade ℕ Pᵒᵈ _ _ gradeOrderDual x = grade ℕ (⊤ : P) - grade ℕ (OrderDual.ofDual x) := rfl

/-- Coordinate-sum `ℕ`-grading on the Cartesian product `P × Q` of two `ℕ`-graded posets. -/
@[instance_reducible]
def gradeOrderProd [GradeOrder ℕ P] [GradeOrder ℕ Q] : GradeOrder ℕ (P × Q) where
  grade p := grade ℕ p.1 + grade ℕ p.2
  grade_strictMono := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    dsimp only
    rcases Prod.lt_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      have := grade_strictMono (𝕆 := ℕ) h1; have := grade_mono (𝕆 := ℕ) h2; omega
    · dsimp only at h1 h2
      have := grade_mono (𝕆 := ℕ) h1; have := grade_strictMono (𝕆 := ℕ) h2; omega
  covBy_grade := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    dsimp only; rw [Nat.covBy_iff_add_one_eq]
    rcases Prod.mk_covBy_mk_iff.mp h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;>
      · have := (covBy_iff_lt_and_grade_add_one'.mp hc).2; omega

/-- Evaluation of `Order.gradeOrderProd`. -/
@[simp, grind =]
theorem gradeOrderProd_grade [GradeOrder ℕ P] [GradeOrder ℕ Q] (p : P × Q) :
    @grade ℕ (P × Q) _ _ gradeOrderProd p = grade ℕ p.1 + grade ℕ p.2 := rfl

end InducedGradings

section ThinClosure

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Every order-connected subposet of a thin `ℕ`-graded poset is thin. -/
theorem IsThinPoset.ordConnected [GradeOrder ℕ P] (hP : IsThinPoset P) {s : Set P}
    (hs : s.OrdConnected) :
    @IsThinPoset s _ (gradeOrderOrdConnected hs) := by
  let _ : GradeOrder ℕ s := gradeOrderOrdConnected hs
  rw [isThinPoset_iff_exists_Ioo_eq_pair]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy hgr
  obtain ⟨u, v, huv, hoo⟩ := (isThinPoset_iff_exists_Ioo_eq_pair.mp hP) x y hxy hgr
  have hu : u ∈ s := hs.out hx hy ⟨(hoo ▸ Set.mem_insert u {v} : u ∈ Set.Ioo x y).1.le,
    (hoo ▸ Set.mem_insert u {v} : u ∈ Set.Ioo x y).2.le⟩
  have hv : v ∈ s := hs.out hx hy
    ⟨(hoo ▸ Set.mem_insert_of_mem u (Set.mem_singleton v) : v ∈ Set.Ioo x y).1.le,
     (hoo ▸ Set.mem_insert_of_mem u (Set.mem_singleton v) : v ∈ Set.Ioo x y).2.le⟩
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h ↦ huv (congrArg Subtype.val h), Set.ext fun ⟨z, _⟩ ↦ ?_⟩
  have hmem : z ∈ Set.Ioo x y ↔ z = u ∨ z = v := by rw [hoo]; rfl
  simpa only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk_lt_mk,
    Subtype.mk.injEq] using hmem

/-- Every closed interval `Set.Icc a b` in a thin `ℕ`-graded poset is thin. -/
theorem IsThinPoset.Icc [GradeOrder ℕ P] (hP : IsThinPoset P) (a b : P) :
    @IsThinPoset (Set.Icc a b) _ (gradeOrderOrdConnected Set.ordConnected_Icc) :=
  hP.ordConnected Set.ordConnected_Icc

/-- Every open interval `Set.Ioo a b` in a thin `ℕ`-graded poset is thin. -/
theorem IsThinPoset.Ioo [GradeOrder ℕ P] (hP : IsThinPoset P) (a b : P) :
    @IsThinPoset (Set.Ioo a b) _ (gradeOrderOrdConnected Set.ordConnected_Ioo) :=
  hP.ordConnected Set.ordConnected_Ioo

/-- Every upper link poset `Set.Ioi a = {z | a < z}` in a thin `ℕ`-graded poset is thin. -/
theorem IsThinPoset.Ioi [GradeOrder ℕ P] (hP : IsThinPoset P) (a : P) :
    @IsThinPoset (Set.Ioi a) _ (gradeOrderOrdConnected Set.ordConnected_Ioi) :=
  hP.ordConnected Set.ordConnected_Ioi

private theorem isThinPoset_of_orderIso [GradeOrder ℕ P] [GradeOrder ℕ Q] (φ : P ≃o Q)
    (hP : IsThinPoset P) : IsThinPoset Q := by
  rw [isThinPoset_iff_covBy_exists_pair] at hP ⊢
  intro x z ⟨y, hxy, hyz⟩
  obtain ⟨u, v, huv, hoo⟩ := hP (φ.symm x) (φ.symm z) ⟨φ.symm y,
    (apply_covBy_apply_iff φ.symm).mpr hxy, (apply_covBy_apply_iff φ.symm).mpr hyz⟩
  refine ⟨φ u, φ v, φ.injective.ne huv, Set.ext fun w ↦ ?_⟩
  have hw : φ.symm w ∈ Set.Ioo (φ.symm x) (φ.symm z) ↔ φ.symm w ∈ ({u, v} : Set P) := by rw [hoo]
  simp only [Set.mem_Ioo, φ.symm.lt_iff_lt, Set.mem_insert_iff, Set.mem_singleton_iff,
    φ.symm_apply_eq] at hw
  exact hw

/-- Order isomorphisms preserve and reflect `Order.IsThinPoset` independently of the chosen
`ℕ`-gradings on `P` and `Q`. -/
theorem OrderIso.isThinPoset_iff [GradeOrder ℕ P] [GradeOrder ℕ Q] (e : P ≃o Q) :
    IsThinPoset P ↔ IsThinPoset Q :=
  ⟨isThinPoset_of_orderIso e, isThinPoset_of_orderIso e.symm⟩

/-- Under any reversed `ℕ`-grading `gradeOrderDualOfLe hN`, `Pᵒᵈ` is thin iff `P` is thin. -/
theorem isThinPoset_dual_iff_of_le [GradeOrder ℕ P] {N : ℕ} (hN : ∀ x : P, grade ℕ x ≤ N) :
    @IsThinPoset Pᵒᵈ _ (gradeOrderDualOfLe hN) ↔ IsThinPoset P := by
  let _ : GradeOrder ℕ Pᵒᵈ := gradeOrderDualOfLe hN
  rw [isThinPoset_iff_covBy_exists_pair, isThinPoset_iff_covBy_exists_pair]
  refine ⟨fun h x z ⟨y, hxy, hyz⟩ ↦ ?_, fun h x z ⟨y, hxy, hyz⟩ ↦ ?_⟩
  · obtain ⟨u, v, huv, hoo⟩ := h (OrderDual.toDual z) (OrderDual.toDual x)
      ⟨OrderDual.toDual y, toDual_covBy_toDual_iff.mpr hyz, toDual_covBy_toDual_iff.mpr hxy⟩
    refine ⟨OrderDual.ofDual u, OrderDual.ofDual v, fun heq ↦ huv (by simpa using heq),
      Set.ext fun w ↦ ?_⟩
    have hw : OrderDual.toDual w ∈ Set.Ioo (OrderDual.toDual z) (OrderDual.toDual x) ↔
        OrderDual.toDual w ∈ ({u, v} : Set Pᵒᵈ) := by rw [hoo]
    simpa [Set.mem_Ioo, and_comm, ← Equiv.eq_symm_apply] using hw
  · obtain ⟨u, v, huv, hoo⟩ := h (OrderDual.ofDual z) (OrderDual.ofDual x)
      ⟨OrderDual.ofDual y, ofDual_covBy_ofDual_iff.mpr hyz, ofDual_covBy_ofDual_iff.mpr hxy⟩
    refine ⟨OrderDual.toDual u, OrderDual.toDual v, fun heq ↦ huv (by simpa using heq),
      Set.ext fun w ↦ ?_⟩
    have hw : OrderDual.ofDual w ∈ Set.Ioo (OrderDual.ofDual z) (OrderDual.ofDual x) ↔
        OrderDual.ofDual w ∈ ({u, v} : Set P) := by rw [hoo]
    simpa [Set.mem_Ioo, and_comm, ← Equiv.eq_symm_apply] using hw

/-- For an `ℕ`-graded poset with top element `⊤`, `Pᵒᵈ` is thin iff `P` is thin. -/
theorem isThinPoset_dual_iff [OrderTop P] [GradeOrder ℕ P] :
    @IsThinPoset Pᵒᵈ _ gradeOrderDual ↔ IsThinPoset P :=
  isThinPoset_dual_iff_of_le _

/-- The Cartesian product of two thin `ℕ`-graded posets is thin under the sum grading. -/
theorem IsThinPoset.prod [GradeOrder ℕ P] [GradeOrder ℕ Q]
    (hP : IsThinPoset P) (hQ : IsThinPoset Q) :
    @IsThinPoset (P × Q) _ gradeOrderProd := by
  let _ : GradeOrder ℕ (P × Q) := gradeOrderProd
  rw [isThinPoset_iff_exists_Ioo_eq_pair]
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩ hgr
  dsimp only at hx hy; change grade ℕ x₂ + grade ℕ y₂ = grade ℕ x₁ + grade ℕ y₁ + 2 at hgr
  have := grade_mono (𝕆 := ℕ) hx; have := grade_mono (𝕆 := ℕ) hy
  have hcases : (grade ℕ x₂ = grade ℕ x₁ + 2 ∧ grade ℕ y₂ = grade ℕ y₁) ∨
      (grade ℕ x₂ = grade ℕ x₁ ∧ grade ℕ y₂ = grade ℕ y₁ + 2) ∨
      (grade ℕ x₂ = grade ℕ x₁ + 1 ∧ grade ℕ y₂ = grade ℕ y₁ + 1) := by omega
  rcases hcases with ⟨hgx2, hgy0⟩ | ⟨hgx0, hgy2⟩ | ⟨hgx1, hgy1⟩
  · obtain rfl : y₁ = y₂ :=
      hy.eq_of_not_lt fun hlt ↦ (grade_strictMono (𝕆 := ℕ) hlt).ne (by omega)
    obtain ⟨u, v, huv, hoo⟩ := (isThinPoset_iff_exists_Ioo_eq_pair.mp hP) x₁ x₂ hx hgx2
    refine ⟨(u, y₁), (v, y₁), fun h ↦ huv (congrArg Prod.fst h), Set.ext fun ⟨a, b⟩ ↦ ?_⟩
    have hm : a ∈ Set.Ioo x₁ x₂ ↔ a = u ∨ a = v := by rw [hoo]; rfl
    simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ let hb : b = y₁ := le_antisymm h2.le.2 h1.le.2
        (hm.mp ⟨Prod.mk_lt_mk_iff_left.mp (hb ▸ h1), Prod.mk_lt_mk_iff_left.mp (hb ▸ h2)⟩).imp
          (⟨·, hb⟩) (⟨·, hb⟩),
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have h' := hm.mpr (by tauto) <;>
        exact ⟨Prod.mk_lt_mk_iff_left.mpr h'.1, Prod.mk_lt_mk_iff_left.mpr h'.2⟩⟩
  · obtain rfl : x₁ = x₂ :=
      hx.eq_of_not_lt fun hlt ↦ (grade_strictMono (𝕆 := ℕ) hlt).ne (by omega)
    obtain ⟨u, v, huv, hoo⟩ := (isThinPoset_iff_exists_Ioo_eq_pair.mp hQ) y₁ y₂ hy hgy2
    refine ⟨(x₁, u), (x₁, v), fun h ↦ huv (congrArg Prod.snd h), Set.ext fun ⟨a, b⟩ ↦ ?_⟩
    have hm : b ∈ Set.Ioo y₁ y₂ ↔ b = u ∨ b = v := by rw [hoo]; rfl
    simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ let ha : a = x₁ := le_antisymm h2.le.1 h1.le.1
        (hm.mp ⟨Prod.mk_lt_mk_iff_right.mp (ha ▸ h1), Prod.mk_lt_mk_iff_right.mp (ha ▸ h2)⟩).imp
          (⟨ha, ·⟩) (⟨ha, ·⟩),
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have h' := hm.mpr (by tauto) <;>
        exact ⟨Prod.mk_lt_mk_iff_right.mpr h'.1, Prod.mk_lt_mk_iff_right.mpr h'.2⟩⟩
  · have hxlt : x₁ < x₂ := hx.lt_of_ne fun h ↦ by subst h; omega
    have hylt : y₁ < y₂ := hy.lt_of_ne fun h ↦ by subst h; omega
    have hxcov : x₁ ⋖ x₂ := covBy_iff_lt_and_grade_add_one'.mpr ⟨hxlt, hgx1⟩
    have hycov : y₁ ⋖ y₂ := covBy_iff_lt_and_grade_add_one'.mpr ⟨hylt, hgy1⟩
    refine ⟨(x₁, y₂), (x₂, y₁), fun h ↦ hxlt.ne (congrArg Prod.fst h), Set.ext fun ⟨a, b⟩ ↦ ?_⟩
    simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨rfl, rfl⟩ ↦ ⟨Prod.mk_lt_mk_iff_right.mpr hylt, Prod.mk_lt_mk_iff_left.mpr hxlt⟩)
      (fun ⟨rfl, rfl⟩ ↦ ⟨Prod.mk_lt_mk_iff_left.mpr hxlt, Prod.mk_lt_mk_iff_right.mpr hylt⟩)⟩
    rcases (covBy_iff_lt_and_eq_or_eq.mp hxcov).2 a h1.le.1 h2.le.1 with rfl | rfl <;>
      rcases (covBy_iff_lt_and_eq_or_eq.mp hycov).2 b h1.le.2 h2.le.2 with rfl | rfl
    · exact (h1.ne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (h2.ne rfl).elim

/-- For nonempty `ℕ`-graded posets `P` and `Q`, `P × Q` is thin iff both `P` and `Q` are thin. -/
theorem isThinPoset_prod_iff [Nonempty P] [Nonempty Q] [GradeOrder ℕ P] [GradeOrder ℕ Q] :
    @IsThinPoset (P × Q) _ gradeOrderProd ↔ IsThinPoset P ∧ IsThinPoset Q := by
  let _ : GradeOrder ℕ (P × Q) := gradeOrderProd
  refine ⟨fun hPQ ↦ ⟨?_, ?_⟩, fun ⟨hP, hQ⟩ ↦ hP.prod hQ⟩
  · obtain ⟨q₀⟩ := ‹Nonempty Q›
    have hs : ({p : P × Q | p.2 = q₀}).OrdConnected :=
      ⟨fun _ hp _ hr _ hz ↦ le_antisymm (hz.2.2.trans hr.le) (hp.ge.trans hz.1.2)⟩
    let _ : GradeOrder ℕ {p : P × Q | p.2 = q₀} := gradeOrderOrdConnected hs
    exact (OrderIso.isThinPoset_iff ⟨⟨fun x ↦ ⟨(x, q₀), rfl⟩, fun p ↦ p.val.1, fun _ ↦ rfl,
      fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm)⟩, by simp⟩).mpr (hPQ.ordConnected hs)
  · obtain ⟨p₀⟩ := ‹Nonempty P›
    have hs : ({p : P × Q | p.1 = p₀}).OrdConnected :=
      ⟨fun _ hp _ hr _ hz ↦ le_antisymm (hz.2.1.trans hr.le) (hp.ge.trans hz.1.1)⟩
    let _ : GradeOrder ℕ {p : P × Q | p.1 = p₀} := gradeOrderOrdConnected hs
    exact (OrderIso.isThinPoset_iff ⟨⟨fun y ↦ ⟨(p₀, y), rfl⟩, fun p ↦ p.val.2, fun _ ↦ rfl,
      fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)⟩, by simp⟩).mpr (hPQ.ordConnected hs)

/-- For every type `α`, the Boolean lattice `Finset α` is a thin `ℕ`-graded poset. -/
theorem isThinPoset_finset (α : Type*) : IsThinPoset (Finset α) := by
  classical
  rw [isThinPoset_iff_exists_Ioo_eq_pair]
  intro s t hst hgr; change t.card = s.card + 2 at hgr
  obtain ⟨a, b, hab, hts⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_sdiff_of_subset hst]; omega : (t \ s).card = 2)
  obtain ⟨hat, has⟩ := Finset.mem_sdiff.mp (hts ▸ Finset.mem_insert_self a {b})
  obtain ⟨hbt, hbs⟩ := Finset.mem_sdiff.mp
    (hts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨insert a s, insert b s, fun heq ↦
      has ((Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self a s)).resolve_left hab),
    Set.ext fun u ↦ ?_⟩
  simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hsu, hut⟩ ↦ ?_, fun h ↦ h.elim
    (· ▸ ⟨Finset.ssubset_insert has, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hat hst,
      fun heq ↦ hbs ((Finset.mem_insert.mp (heq ▸ hbt)).resolve_left hab.symm)⟩⟩)
    (· ▸ ⟨Finset.ssubset_insert hbs, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hbt hst,
      fun heq ↦ has ((Finset.mem_insert.mp (heq ▸ hat)).resolve_left hab)⟩⟩)⟩
  have := Finset.card_lt_card hsu; have := Finset.card_lt_card hut
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsu.le]; omega : (u \ s).card = 1)
  have hcmem : c ∈ u \ s := hc ▸ Finset.mem_singleton_self c
  have hueq : u = insert c s := by
    ext x; simp only [Finset.mem_insert]
    exact ⟨fun hxu ↦ if hxs : x ∈ s then Or.inr hxs
      else Or.inl (Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hxu, hxs⟩)),
      fun h ↦ h.elim (· ▸ (Finset.mem_sdiff.mp hcmem).1) (hsu.le ·)⟩
  have hcab : c ∈ ({a, b} : Finset α) :=
    hts ▸ Finset.sdiff_subset_sdiff hut.le Finset.Subset.rfl hcmem
  rcases Finset.mem_insert.mp hcab with rfl | hcb
  · exact Or.inl hueq
  · exact Or.inr (Finset.mem_singleton.mp hcb ▸ hueq)

end ThinClosure

/-! ### 3. Order Complexes under Order Isomorphisms, Duality, Intervals, and Links -/

section OrderComplexTransport

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- An order isomorphism `e : P ≃o Q` identifies the image of `orderComplex P` with
`orderComplex Q`. -/
theorem OrderIso.map_orderComplex [DecidableEq Q] (e : P ≃o Q) :
    (orderComplex P).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff,
    _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_,
    fun ⟨hτne, hτch⟩ ↦ ⟨τ.image e.symm, ?_, by simp [Finset.image_image, Function.comp_def]⟩⟩
  · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff] at hσ
    exact ⟨hEq ▸ hσ.1.image e,
      by rw [← hEq]; simpa only [Finset.coe_image] using e.monotone.isChain_image hσ.2⟩
  · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
    exact ⟨hτne.image e.symm,
      by simpa only [Finset.coe_image] using e.symm.monotone.isChain_image hτch⟩

/-- Order isomorphisms preserve and reflect shellability of order complexes. -/
theorem OrderIso.isShellable_orderComplex_iff (e : P ≃o Q) {d : ℕ} :
    (orderComplex P).IsShellable d ↔ (orderComplex Q).IsShellable d := by
  classical
  rw [_root_.AbstractSimplicialComplex.isShellable_def,
    _root_.AbstractSimplicialComplex.isShellable_def, ← OrderIso.map_orderComplex e,
    PreAbstractSimplicialComplex.isShellable_map_iff e.injective]

/-- Mapping `orderComplex P` along `OrderDual.toDual` yields `orderComplex Pᵒᵈ`. -/
theorem map_toDual_orderComplex [DecidableEq P] :
    (orderComplex P).toPreAbstractSimplicialComplex.map OrderDual.toDual =
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff,
    _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_,
    fun ⟨hτne, hτch⟩ ↦ ⟨τ.image OrderDual.ofDual, ?_, by simp [Finset.image_image]⟩⟩
  · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff'] at hσ
    refine ⟨hEq ▸ hσ.1.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hEq ▸ ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hEq ▸ hb)
    exact (hσ.2 x hx y hy).symm
  · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']
    refine ⟨hτne.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (hτch a ha b hb).symm

/-- Order duality preserves and reflects shellability of order complexes. -/
theorem isShellable_orderComplex_dual_iff {d : ℕ} :
    (orderComplex Pᵒᵈ).IsShellable d ↔ (orderComplex P).IsShellable d := by
  classical
  rw [_root_.AbstractSimplicialComplex.isShellable_def,
    _root_.AbstractSimplicialComplex.isShellable_def, ← map_toDual_orderComplex,
    PreAbstractSimplicialComplex.isShellable_map_iff OrderDual.toDual.injective]

/-- A finite subset `τ` of `P` belongs to `(orderComplex s).toPreAbstractSimplicialComplex.map
Subtype.val` iff it is a face of `orderComplex P` contained in `s`. -/
@[simp]
theorem mem_map_orderComplex_subtype_iff [DecidableEq P] (s : Set P) {τ : Finset P} :
    τ ∈ (orderComplex s).toPreAbstractSimplicialComplex.map Subtype.val ↔
      τ ∈ orderComplex P ∧ (τ : Set P) ⊆ s := by
  classical
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_orderComplex_iff']
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff'] at hσ
    refine ⟨⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩, fun a ha ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact hσ.2 x hx y hy
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.property
  · rintro ⟨⟨hτne, hτch⟩, hτs⟩
    let σ : Finset s := τ.attach.image fun a ↦ ⟨a.val, hτs a.property⟩
    have himg : σ.image Subtype.val = τ := by
      ext a; simp only [σ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨_, hb, hbe⟩, ha⟩ ↦ by subst ha; cases hbe; exact hb,
        fun ha ↦ ⟨a, hτs ha, ⟨a, ha, rfl⟩, rfl⟩⟩
    obtain ⟨a, ha⟩ := hτne; refine ⟨σ, ?_, himg⟩
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']
    exact ⟨⟨⟨a, hτs ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩,
      fun u hu v hv ↦ hτch u.val (himg ▸ Finset.mem_image_of_mem Subtype.val hu)
        v.val (himg ▸ Finset.mem_image_of_mem Subtype.val hv)⟩

end OrderComplexTransport

section LinkBridges

variable {P : Type*} [PartialOrder P]

/-- The simplicial link of `x` inside `orderComplex (Set.Ici x)` embeds onto the order complex of
the upper link poset `Set.Ioi x = {z | x < z}`. -/
theorem link_orderComplex_Ici_eq_map_Ioi [DecidableEq P] (x : P) :
    (PreAbstractSimplicialComplex.link
        (orderComplex (Set.Ici x)).toPreAbstractSimplicialComplex {⟨x, le_rfl⟩}).map Subtype.val =
      (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex.map Subtype.val := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_map_orderComplex_subtype_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hσne, hdisj, hunion⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hσ
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff'] at hunion
    refine ⟨mem_orderComplex_iff'.mpr ⟨hσne.image _, fun a ha b hb ↦ ?_⟩, fun a ha ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact hunion.2 u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact u.property.lt_of_ne fun h ↦ Finset.disjoint_left.mp hdisj hu
        (Finset.mem_singleton.mpr (Subtype.ext h.symm))
  · rintro ⟨hτ, hτIoi⟩
    obtain ⟨σ, hσ, hEq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp
      ((mem_map_orderComplex_subtype_iff (Set.Ici x)).mpr ⟨hτ, fun a ha ↦ (hτIoi ha).le⟩)
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff'] at hσ
    refine ⟨σ, PreAbstractSimplicialComplex.mem_link_nonempty.mpr ⟨hσ.1,
      Finset.disjoint_singleton_right.mpr fun hxσ ↦
        lt_irrefl x (hτIoi (hEq ▸ Finset.mem_image_of_mem Subtype.val hxσ)),
      mem_orderComplex_iff'.mpr ⟨hσ.1.mono Finset.subset_union_left, fun a ha b hb ↦ ?_⟩⟩, hEq⟩
    rcases Finset.mem_union.mp ha with haσ | ha0 <;> rcases Finset.mem_union.mp hb with hbσ | hb0
    · exact hσ.2 a haσ b hbσ
    · exact (Finset.mem_singleton.mp hb0).symm ▸ Or.inr a.property
    · exact (Finset.mem_singleton.mp ha0).symm ▸ Or.inl b.property
    · rw [Finset.mem_singleton.mp ha0, Finset.mem_singleton.mp hb0]; exact Or.inl le_rfl

/-- In a bounded poset, the simplicial link of `{⊥, ⊤}` in `orderComplex P` coincides with the
embedded open-interval order complex `orderComplex (Set.Ioo ⊥ ⊤)`. -/
theorem link_orderComplex_bot_top_eq_map_Ioo [BoundedOrder P] [DecidableEq P] :
    PreAbstractSimplicialComplex.link
        (orderComplex P).toPreAbstractSimplicialComplex ({⊥, ⊤} : Finset P) =
      (orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex.map Subtype.val := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_map_orderComplex_subtype_iff,
    _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff',
    mem_orderComplex_iff']
  refine ⟨fun ⟨hτne, hdisj, _, hch⟩ ↦ ⟨⟨hτne, fun a ha b hb ↦ hch a (Finset.mem_union_left _ ha) b
      (Finset.mem_union_left _ hb)⟩, fun a ha ↦ ?_⟩,
    fun ⟨⟨hτne, hτch⟩, hτIoo⟩ ↦ ⟨hτne, Finset.disjoint_left.mpr fun a ha hm ↦
        (Finset.mem_insert.mp hm).elim (fun h ↦ (hτIoo ha).1.ne h.symm)
          (fun h ↦ (Finset.mem_singleton.mp h ▸ (hτIoo ha).2).ne rfl),
      hτne.mono Finset.subset_union_left, fun a ha b hb ↦ ?_⟩⟩
  · have hnot : a ∉ ({⊥, ⊤} : Finset P) := Finset.disjoint_left.mp hdisj ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨bot_lt_iff_ne_bot.mpr hnot.1, lt_top_iff_ne_top.mpr hnot.2⟩
  · rcases Finset.mem_union.mp ha with haτ | hab <;> rcases Finset.mem_union.mp hb with hbτ | hbb
    · exact hτch a haτ b hbτ
    · exact (Finset.mem_insert.mp hbb).elim (· ▸ Or.inr bot_le)
        (fun h ↦ Finset.mem_singleton.mp h ▸ Or.inl le_top)
    · exact (Finset.mem_insert.mp hab).elim (· ▸ Or.inl bot_le)
        (fun h ↦ Finset.mem_singleton.mp h ▸ Or.inr le_top)
    · exact (Finset.mem_insert.mp hab).elim (· ▸ Or.inl bot_le)
        (fun h ↦ Finset.mem_singleton.mp h ▸ Or.inr le_top)

end LinkBridges

/-! ### 4. Graded Chains, Facets, and Purity of Order Complexes -/

section GradedChainsAndPurity

variable {P : Type*} [PartialOrder P]

private lemma insert_extreme_isChain [DecidableEq P] {σ : Finset P}
    (hch : IsChain (· ≤ ·) (σ : Set P)) {e : P} (he : ∀ x ∈ σ, e ≤ x ∨ x ≤ e) :
    IsChain (· ≤ ·) ((insert e σ : Finset P) : Set P) := fun x hx y hy hne ↦ by
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hne rfl).elim
  · exact he y hy
  · exact (he x hx).symm
  · exact hch hx hy hne

/-- In an `ℕ`-graded poset, `grade ℕ` is injective on every chain. -/
theorem injOn_grade_of_isChain [GradeOrder ℕ P] {s : Set P} (hs : IsChain (· ≤ ·) s) :
    Set.InjOn (grade ℕ) s := fun _ ha _ hb hgr ↦ by
  rcases hs.total ha hb with hab | hba
  · exact hab.eq_of_not_lt fun hlt ↦ (grade_strictMono (𝕆 := ℕ) hlt).ne hgr
  · exact (hba.eq_of_not_lt fun hlt ↦ (grade_strictMono (𝕆 := ℕ) hlt).ne hgr.symm).symm

/-- Every finite chain whose grades lie in `[l, u]` has cardinality at most `u + 1 - l`, with
equality iff its grades cover `Finset.Icc l u`. -/
theorem card_le_grade_sub_add_one_of_isChain [GradeOrder ℕ P] {σ : Finset P}
    (hch : IsChain (· ≤ ·) (σ : Set P)) {l u : ℕ}
    (hbnd : ∀ x ∈ σ, l ≤ grade ℕ x ∧ grade ℕ x ≤ u) :
    σ.card ≤ u + 1 - l ∧ (σ.card = u + 1 - l ↔ σ.image (grade ℕ) = Finset.Icc l u) := by
  have hsub : σ.image (grade ℕ) ⊆ Finset.Icc l u := fun _ hk ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr (hbnd x hx)
  have hcard_img : (σ.image (grade ℕ)).card = σ.card :=
    Finset.card_image_iff.mpr (injOn_grade_of_isChain hch)
  have hcard_Icc : (Finset.Icc l u).card = u + 1 - l := Nat.card_Icc l u
  exact ⟨by rw [← hcard_img, ← hcard_Icc]; exact Finset.card_le_card hsub,
    ⟨fun heq ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_Icc, heq]),
     fun heq ↦ by rw [← hcard_img, heq, hcard_Icc]⟩⟩

private lemma chain_lt_of_grade_lt [GradeOrder ℕ P] {σ : Finset P}
    (hch : IsChain (· ≤ ·) (σ : Set P)) {a b : P} (ha : a ∈ σ) (hb : b ∈ σ)
    (hgr : grade ℕ a < grade ℕ b) : a < b := by
  rcases hch.total (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) with hab | hba
  · exact hab.lt_of_ne fun h ↦ by subst h; exact lt_irrefl _ hgr
  · exact absurd (grade_mono hba) (not_le_of_gt hgr)

private lemma chain_le_of_grade_le [GradeOrder ℕ P] {σ : Finset P}
    (hch : IsChain (· ≤ ·) (σ : Set P)) {a b : P} (ha : a ∈ σ) (hb : b ∈ σ)
    (hgr : grade ℕ a ≤ grade ℕ b) : a ≤ b :=
  (eq_or_lt_of_le hgr).elim (fun heq ↦ (injOn_grade_of_isChain hch ha hb heq).le)
    (fun hlt ↦ (chain_lt_of_grade_lt hch ha hb hlt).le)

private lemma insert_isChain_of_grade_between [GradeOrder ℕ P] [DecidableEq P] {σ : Finset P}
    (hch : IsChain (· ≤ ·) (σ : Set P)) {a b z : P} (ha : a ∈ σ) (hb : b ∈ σ)
    (haz : a < z) (hzb : z < b)
    (hno : ∀ w ∈ σ, grade ℕ w ≤ grade ℕ a ∨ grade ℕ b ≤ grade ℕ w) :
    IsChain (· ≤ ·) ((insert z σ : Finset P) : Set P) :=
  insert_extreme_isChain hch fun w hw ↦ (hno w hw).elim
    (fun h ↦ Or.inr ((chain_le_of_grade_le hch hw ha h).trans haz.le))
    (fun h ↦ Or.inl (hzb.le.trans (chain_le_of_grade_le hch hb hw h)))

/-- In an `ℕ`-graded poset, every finite chain in `[a, b]` (`a ≤ b`) extends to a finite chain in
`[a, b]` containing `a` and `b` of full cardinality `grade ℕ b - grade ℕ a + 1`. -/
theorem exists_extension_chain_Icc [GradeOrder ℕ P] {a b : P} (hab : a ≤ b) {σ : Finset P}
    (hch : IsChain (· ≤ ·) (σ : Set P)) (hsub : ∀ x ∈ σ, x ∈ Set.Icc a b) :
    ∃ τ : Finset P, σ ⊆ τ ∧ IsChain (· ≤ ·) (τ : Set P) ∧
      (∀ x ∈ τ, x ∈ Set.Icc a b) ∧ a ∈ τ ∧ b ∈ τ ∧ τ.card = grade ℕ b - grade ℕ a + 1 := by
  classical
  let σ₀ : Finset P := insert a (insert b σ)
  have hσ₀_Icc : ∀ x ∈ σ₀, x ∈ Set.Icc a b := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨le_rfl, hab⟩
    · exact (Finset.mem_insert.mp hx').elim (fun h ↦ by subst h; exact ⟨hab, le_rfl⟩) (hsub x)
  have hσ₀_ch : IsChain (· ≤ ·) (σ₀ : Set P) :=
    insert_extreme_isChain (insert_extreme_isChain hch fun x hx ↦ Or.inr (hsub x hx).2)
      fun x hx ↦ Or.inl ((Finset.mem_insert.mp hx).elim (· ▸ hab) (fun hx' ↦ (hsub x hx').1))
  have hstep : ∀ n (τ : Finset P),
      IsChain (· ≤ ·) (τ : Set P) → (∀ x ∈ τ, x ∈ Set.Icc a b) → a ∈ τ → b ∈ τ →
      grade ℕ b + 1 - grade ℕ a - τ.card = n →
      ∃ τ' : Finset P, τ ⊆ τ' ∧ IsChain (· ≤ ·) (τ' : Set P) ∧
        (∀ x ∈ τ', x ∈ Set.Icc a b) ∧ a ∈ τ' ∧ b ∈ τ' ∧
        τ'.card = grade ℕ b - grade ℕ a + 1 := by
    intro n; induction n with
    | zero =>
      intro τ hτch hτIcc haτ hbτ hrem
      have := (card_le_grade_sub_add_one_of_isChain hτch fun x hx ↦
        ⟨grade_mono (hτIcc x hx).1, grade_mono (hτIcc x hx).2⟩).1
      have := grade_mono (𝕆 := ℕ) hab
      exact ⟨τ, Finset.Subset.rfl, hτch, hτIcc, haτ, hbτ, by omega⟩
    | succ k ih =>
      intro τ hτch hτIcc haτ hbτ hrem
      have hbnd : ∀ x ∈ τ, grade ℕ a ≤ grade ℕ x ∧ grade ℕ x ≤ grade ℕ b := fun x hx ↦
        ⟨grade_mono (hτIcc x hx).1, grade_mono (hτIcc x hx).2⟩
      have hssub : τ.image (grade ℕ) ⊂ Finset.Icc (grade ℕ a) (grade ℕ b) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun _ hm ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
                         exact Finset.mem_Icc.mpr (hbnd x hx),
           fun heq ↦ by have := (card_le_grade_sub_add_one_of_isChain hτch hbnd).2.mpr heq; omega⟩
      obtain ⟨m, hmIcc, hmnot⟩ := Finset.exists_of_ssubset hssub
      have ha_lt_m : grade ℕ a < m := lt_of_le_of_ne (Finset.mem_Icc.mp hmIcc).1 fun heq ↦
        hmnot (heq ▸ Finset.mem_image_of_mem (grade ℕ) haτ)
      have hm_lt_b : m < grade ℕ b := lt_of_le_of_ne (Finset.mem_Icc.mp hmIcc).2 fun heq ↦
        hmnot (heq ▸ Finset.mem_image_of_mem (grade ℕ) hbτ)
      obtain ⟨u, hu_mem, hu_max⟩ := (τ.filter fun x ↦ grade ℕ x < m).exists_max_image (grade ℕ)
        ⟨a, Finset.mem_filter.mpr ⟨haτ, ha_lt_m⟩⟩
      obtain ⟨v, hv_mem, hv_min⟩ := (τ.filter fun x ↦ m < grade ℕ x).exists_min_image (grade ℕ)
        ⟨b, Finset.mem_filter.mpr ⟨hbτ, hm_lt_b⟩⟩
      obtain ⟨huτ, hgu_lt⟩ := Finset.mem_filter.mp hu_mem
      obtain ⟨hvτ, hgv_gt⟩ := Finset.mem_filter.mp hv_mem
      obtain ⟨z, huz, hzv⟩ := exists_covBy_le_of_lt_of_gradeOrder
        (chain_lt_of_grade_lt hτch huτ hvτ (hgu_lt.trans hgv_gt))
      have hgz := (covBy_iff_lt_and_grade_add_one'.mp huz).2
      have hno : ∀ w ∈ τ, grade ℕ w ≤ grade ℕ u ∨ grade ℕ v ≤ grade ℕ w := fun w hw ↦ by
        rcases lt_trichotomy (grade ℕ w) m with hlt | heq | hgt
        · exact Or.inl (hu_max w (Finset.mem_filter.mpr ⟨hw, hlt⟩))
        · exact (hmnot (heq ▸ Finset.mem_image_of_mem (grade ℕ) hw)).elim
        · exact Or.inr (hv_min w (Finset.mem_filter.mpr ⟨hw, hgt⟩))
      have hz_not : z ∉ τ := fun hzτ ↦ by rcases hno z hzτ with h1 | h2 <;> omega
      obtain ⟨τ', hsub', hch', hIcc', ha', hb', hcard'⟩ := ih (insert z τ)
        (insert_isChain_of_grade_between hτch huτ hvτ huz.lt
          (hzv.lt_of_ne fun heq ↦ by subst heq; omega) hno)
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (· ▸ ⟨(hτIcc u huτ).1.trans huz.le, hzv.trans (hτIcc v hvτ).2⟩) (hτIcc x))
        (Finset.mem_insert_of_mem haτ) (Finset.mem_insert_of_mem hbτ)
        (by rw [Finset.card_insert_of_notMem hz_not]; omega)
      exact ⟨τ', (Finset.subset_insert z τ).trans hsub', hch', hIcc', ha', hb', hcard'⟩
  obtain ⟨τ, hsub', hch', hIcc', ha', hb', hcard'⟩ :=
    hstep (grade ℕ b + 1 - grade ℕ a - σ₀.card) σ₀ hσ₀_ch hσ₀_Icc
      (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) rfl
  exact ⟨τ, (show σ ⊆ σ₀ from fun _ hx ↦ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem hx)).trans hsub', hch', hIcc', ha', hb', hcard'⟩

/-- The order complex of any bounded `ℕ`-graded poset is pure of dimension
`grade ℕ ⊤ - grade ℕ ⊥`. -/
theorem isPure_orderComplex_of_boundedOrder [BoundedOrder P] [GradeOrder ℕ P] :
    (orderComplex P).toPreAbstractSimplicialComplex.IsPure (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff] at hσ
  obtain ⟨τ, hστ, hτch, _, haτ, _, hcard⟩ :=
    exists_extension_chain_Icc (bot_le : (⊥ : P) ≤ ⊤) hσ.2 fun _ _ ↦ ⟨bot_le, le_top⟩
  exact ⟨τ, mem_orderComplex_iff.mpr ⟨⟨⊥, haτ⟩, hτch⟩, hστ, hcard⟩

/-- The order complex of any closed interval `Set.Icc x y` in an `ℕ`-graded poset is pure of
dimension `grade ℕ y - grade ℕ x`. -/
theorem isPure_orderComplex_Icc [GradeOrder ℕ P] (x y : P) :
    (orderComplex (Set.Icc x y)).toPreAbstractSimplicialComplex.IsPure (grade ℕ y - grade ℕ x) := by
  by_cases hxy : x ≤ y
  · let _ : Fact (x ≤ y) := ⟨hxy⟩
    let _ : GradeOrder ℕ (Set.Icc x y) := gradeOrderOrdConnected Set.ordConnected_Icc
    exact isPure_orderComplex_of_boundedOrder (P := Set.Icc x y)
  · refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨⟨z, hz⟩, _⟩ := (mem_orderComplex_iff.mp hσ).1
    exact (hxy (hz.1.trans hz.2)).elim

private lemma lift_chain_to_subtype [DecidableEq P] {s : Set P} {σ : Finset s} {τ₀ : Finset P}
    (hτ₀_sub : ∀ a ∈ τ₀, a ∈ s) (hσ_sub : σ.image Subtype.val ⊆ τ₀)
    (hτ₀_ch : IsChain (· ≤ ·) (τ₀ : Set P)) :
    ∃ τ : Finset s, σ ⊆ τ ∧ IsChain (· ≤ ·) (τ : Set s) ∧ τ.card = τ₀.card ∧
      τ.image Subtype.val = τ₀ := by
  let τ : Finset s := τ₀.attach.image fun a ↦ ⟨a.val, hτ₀_sub a.val a.property⟩
  have hτ_img : τ.image Subtype.val = τ₀ := by
    ext a; simp only [τ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨_, hb, hbe⟩, ha⟩ ↦ by subst ha; cases hbe; exact hb,
      fun ha ↦ ⟨a, hτ₀_sub a ha, ⟨a, ha, rfl⟩, rfl⟩⟩
  refine ⟨τ, fun u hu ↦ Finset.mem_image.mpr
      ⟨⟨u.val, hσ_sub (Finset.mem_image_of_mem Subtype.val hu)⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩,
    fun a ha b hb hab ↦ hτ₀_ch (hτ_img ▸ Finset.mem_image_of_mem Subtype.val ha)
      (hτ_img ▸ Finset.mem_image_of_mem Subtype.val hb) (Subtype.coe_ne_coe.mpr hab),
    by rw [← Finset.card_image_of_injective τ Subtype.val_injective, hτ_img], hτ_img⟩

/-- The order complex of any open interval `Set.Ioo x y` in an `ℕ`-graded poset is pure of
dimension `grade ℕ y - grade ℕ x - 2`. -/
theorem isPure_orderComplex_Ioo [GradeOrder ℕ P] (x y : P) :
    (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex.IsPure
      (grade ℕ y - grade ℕ x - 2) := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff] at hσ
  obtain ⟨z₀, _⟩ := hσ.1
  have := grade_strictMono (𝕆 := ℕ) z₀.property.1; have := grade_strictMono (𝕆 := ℕ) z₀.property.2
  obtain ⟨τP, hsubP, hτPch, hτPIcc, hxτ, hyτ, hτPcard⟩ :=
    exists_extension_chain_Icc (σ := σ.image Subtype.val) (z₀.property.1.le.trans z₀.property.2.le)
      (by simpa only [Finset.coe_image] using (Subtype.val_monotone _).isChain_image hσ.2)
      fun a ha ↦ by obtain ⟨u, _, rfl⟩ :=
          Finset.mem_image.mp ha; exact ⟨u.property.1.le, u.property.2.le⟩
  obtain ⟨τ, hστ, hτch, hτcard, _⟩ := lift_chain_to_subtype (s := Set.Ioo x y) (σ := σ)
    (τ₀ := (τP.erase x).erase y)
    (fun a ha ↦ let ⟨hay, ha'⟩ := Finset.mem_erase.mp ha; let ⟨hax, haτ⟩ := Finset.mem_erase.mp ha'
      ⟨(hτPIcc a haτ).1.lt_of_ne (Ne.symm hax), (hτPIcc a haτ).2.lt_of_ne hay⟩)
    (fun a ha ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_erase.mpr ⟨u.property.2.ne, Finset.mem_erase.mpr
        ⟨u.property.1.ne', hsubP (Finset.mem_image_of_mem Subtype.val hu)⟩⟩)
    (hτPch.mono fun _ ha ↦ Finset.erase_subset x τP (Finset.erase_subset y _ ha))
  have hy_er : y ∈ τP.erase x := Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, hyτ⟩
  exact ⟨τ, mem_orderComplex_iff.mpr ⟨hσ.1.mono hστ, hτch⟩, hστ,
    by rw [hτcard, Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxτ, hτPcard]; omega⟩

/-- For an `ℕ`-graded poset with top element `⊤`, the upper link order complex
`orderComplex (Set.Ioi x)` is pure of dimension `grade ℕ ⊤ - grade ℕ x - 1`. -/
theorem isPure_orderComplex_Ioi [OrderTop P] [GradeOrder ℕ P] (x : P) :
    (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex.IsPure
      (grade ℕ (⊤ : P) - grade ℕ x - 1) := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff] at hσ
  obtain ⟨z₀, _⟩ := hσ.1
  have := grade_strictMono (𝕆 := ℕ) z₀.property; have := grade_mono (𝕆 := ℕ) (le_top : z₀.val ≤ ⊤)
  obtain ⟨τP, hsubP, hτPch, hτPIcc, hxτ, _, hτPcard⟩ :=
    exists_extension_chain_Icc (σ := σ.image Subtype.val) (le_top : x ≤ ⊤)
      (by simpa only [Finset.coe_image] using (Subtype.val_monotone _).isChain_image hσ.2)
      fun a ha ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha; exact ⟨u.property.le, le_top⟩
  obtain ⟨τ, hστ, hτch, hτcard, _⟩ :=
    lift_chain_to_subtype (s := Set.Ioi x) (σ := σ) (τ₀ := τP.erase x)
      (fun a ha ↦ let ⟨hax, haτ⟩ := Finset.mem_erase.mp ha
        (hτPIcc a haτ).1.lt_of_ne (Ne.symm hax))
      (fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_erase.mpr ⟨u.property.ne', hsubP (Finset.mem_image_of_mem Subtype.val hu)⟩)
      (hτPch.mono fun _ ha ↦ Finset.erase_subset x τP ha)
  exact ⟨τ, mem_orderComplex_iff.mpr ⟨hσ.1.mono hστ, hτch⟩, hστ,
    by rw [hτcard, Finset.card_erase_of_mem hxτ, hτPcard]; omega⟩

/-- If `P` is a finite `GradeMinOrder ℕ P` in which every maximal element has grade `d`, then
`orderComplex P` is pure of dimension `d`. -/
theorem isPure_orderComplex_of_finite [Finite P] [GradeMinOrder ℕ P] {d : ℕ}
    (hmax : ∀ x : P, IsMax x → grade ℕ x = d) :
    (orderComplex P).toPreAbstractSimplicialComplex.IsPure d := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff] at hσ
  obtain ⟨a, ha_least⟩ := hσ.2.exists_isLeast σ.finite_toSet (Finset.coe_nonempty.mpr hσ.1)
  obtain ⟨b, hb_great⟩ := hσ.2.exists_isGreatest σ.finite_toSet (Finset.coe_nonempty.mpr hσ.1)
  obtain ⟨m, hma, hm_min⟩ := (Set.toFinite (Set.Iic a)).exists_minimal ⟨a, le_rfl⟩
  have hmin : IsMin m := fun z hzm ↦ hm_min (hzm.trans hma) hzm
  have hgm : grade ℕ m = 0 := isMin_iff_eq_bot.mp (hmin.grade ℕ)
  obtain ⟨M, hbM, hM_max⟩ := (Set.toFinite (Set.Ici b)).exists_maximal ⟨b, le_rfl⟩
  have hgM : grade ℕ M = d := hmax M fun z hMz ↦ hM_max (hbM.trans hMz) hMz
  obtain ⟨τ, hστ, hτch, _, hmτ, _, hcard⟩ :=
    exists_extension_chain_Icc (hma.trans ((ha_least.2 hb_great.1).trans hbM)) hσ.2
      fun x hx ↦ ⟨hma.trans (ha_least.2 hx), (hb_great.2 hx).trans hbM⟩
  exact ⟨τ, mem_orderComplex_iff.mpr ⟨⟨m, hmτ⟩, hτch⟩, hστ, by rw [hcard, hgm, hgM]; omega⟩

private lemma maximal_mem_of_isPure {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hpure : K.toPreAbstractSimplicialComplex.IsPure d) {σ : Finset ι} :
    Maximal (· ∈ K) σ ↔ σ ∈ K ∧ σ.card = d + 1 :=
  ⟨fun hmax ↦ ⟨hmax.prop, hpure.card_eq_of_maximal hmax⟩,
   fun ⟨hσ, hcard⟩ ↦ ⟨hσ, fun _ hτ hστ ↦
     (Finset.eq_of_subset_of_card_le hστ (by have := hpure.card_le hτ; omega)).symm.subset⟩⟩

/-- In a bounded `ℕ`-graded poset, `σ` is a maximal face (facet) of `orderComplex P` iff
`σ ∈ orderComplex P` and `σ.card = grade ℕ ⊤ - grade ℕ ⊥ + 1`. -/
theorem maximal_mem_orderComplex_iff_card [BoundedOrder P] [GradeOrder ℕ P] {σ : Finset P} :
    Maximal (· ∈ orderComplex P) σ ↔
      σ ∈ orderComplex P ∧ σ.card = grade ℕ (⊤ : P) - grade ℕ (⊥ : P) + 1 :=
  maximal_mem_of_isPure (isPure_orderComplex_of_boundedOrder (P := P))

/-- In a finite `GradeMinOrder ℕ P` where every maximal element has grade `d`, the maximal faces
(facets) of `orderComplex P` are precisely the chains of cardinality `d + 1`. -/
theorem maximal_mem_orderComplex_iff_card_of_finite [Finite P] [GradeMinOrder ℕ P] {d : ℕ}
    (hmax : ∀ x : P, IsMax x → grade ℕ x = d) {σ : Finset P} :
    Maximal (· ∈ orderComplex P) σ ↔ σ ∈ orderComplex P ∧ σ.card = d + 1 :=
  maximal_mem_of_isPure (isPure_orderComplex_of_finite hmax)

/-- For an open interval `Set.Ioo x y` in an `ℕ`-graded poset with `grade ℕ x + 2 ≤ grade ℕ y`,
the maximal faces of `orderComplex (Set.Ioo x y)` are precisely the chains of cardinality
`grade ℕ y - grade ℕ x - 1`. -/
theorem maximal_mem_orderComplex_Ioo_iff_card [GradeOrder ℕ P] {x y : P}
    (hgr : grade ℕ x + 2 ≤ grade ℕ y) {σ : Finset (Set.Ioo x y)} :
    Maximal (· ∈ orderComplex (Set.Ioo x y)) σ ↔
      σ ∈ orderComplex (Set.Ioo x y) ∧ σ.card = grade ℕ y - grade ℕ x - 1 := by
  have hd : grade ℕ y - grade ℕ x - 2 + 1 = grade ℕ y - grade ℕ x - 1 := by omega
  simpa only [hd] using maximal_mem_of_isPure (isPure_orderComplex_Ioo x y) (σ := σ)

end GradedChainsAndPurity

/-! ### 5. Diamond Property and Pseudomanifold Theorems for Thin Graded Posets -/

section ThinPseudomanifold

variable {P : Type*} [PartialOrder P]

private theorem encard_incidentFacets_orderComplex_bounded_aux [BoundedOrder P] [GradeOrder ℕ P]
    (hThin : IsThinPoset P) {ρ : Finset P}
    (hρ : (orderComplex P).toPreAbstractSimplicialComplex.IsRidge
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ) :
    (⊥ ∈ ρ ∧ ⊤ ∈ ρ → ((orderComplex P).toPreAbstractSimplicialComplex.incidentFacets
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ).encard = 2) ∧
    (⊥ ∉ ρ ∨ ⊤ ∉ ρ → ((orderComplex P).toPreAbstractSimplicialComplex.incidentFacets
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ).encard = 1) := by
  classical
  set d := grade ℕ (⊤ : P) - grade ℕ (⊥ : P)
  obtain ⟨hρK, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  have hρch : IsChain (· ≤ ·) (ρ : Set P) := (mem_orderComplex_iff.mp hρK).2
  let I : Finset ℕ := Finset.Icc (grade ℕ (⊥ : P)) (grade ℕ (⊤ : P))
  have hI_card : I.card = d + 1 := by
    have := grade_mono (𝕆 := ℕ) (bot_le : (⊥ : P) ≤ ⊤); rw [Nat.card_Icc]; omega
  have himg_sub : ρ.image (grade ℕ) ⊆ I := fun _ hk ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨grade_mono bot_le, grade_mono le_top⟩
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset himg_sub, hI_card,
      Finset.card_image_iff.mpr (injOn_grade_of_isChain hρch), hρcard]; omega :
      (I \ ρ.image (grade ℕ)).card = 1)
  obtain ⟨hkI, hk_not⟩ := Finset.mem_sdiff.mp (hk_eq ▸ Finset.mem_singleton_self k)
  obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hkI
  have hmem_of_ne : ∀ m ∈ I, m ≠ k → ∃ z ∈ ρ, grade ℕ z = m := fun m hm hmk ↦
    Finset.mem_image.mp (by_contra fun hnot ↦
      hmk (Finset.mem_singleton.mp (hk_eq ▸ Finset.mem_sdiff.mpr ⟨hm, hnot⟩)))
  have hfacet_char : ∀ σ : Finset P,
      σ ∈ (orderComplex P).toPreAbstractSimplicialComplex.incidentFacets d ρ →
      ∃ u : P, u ∉ ρ ∧ grade ℕ u = k ∧ σ = insert u ρ ∧
        IsChain (· ≤ ·) ((insert u ρ : Finset P) : Set P) := by
    intro σ hσ_inc
    obtain ⟨hσ, hρσ, hσcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ_inc
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hρσ, hσcard, hρcard]; omega : (σ \ ρ).card = 1)
    obtain ⟨huσ, huρ⟩ := Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)
    have hσ_eq : σ = insert u ρ := by
      ext v; simp only [Finset.mem_insert]
      exact ⟨fun hvσ ↦ if hvρ : v ∈ ρ then Or.inr hvρ
        else Or.inl (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_sdiff.mpr ⟨hvσ, hvρ⟩)),
        fun hv ↦ hv.elim (· ▸ huσ) (hρσ ·)⟩
    have hσch : IsChain (· ≤ ·) (σ : Set P) := (mem_orderComplex_iff.mp hσ).2
    have hgu_not : grade ℕ u ∉ ρ.image (grade ℕ) := fun hm ↦ by
      obtain ⟨v, hvρ, hgv⟩ := Finset.mem_image.mp hm
      exact huρ ((injOn_grade_of_isChain hσch huσ (hρσ hvρ) hgv.symm) ▸ hvρ)
    exact ⟨u, huρ, Finset.mem_singleton.mp (hk_eq ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨grade_mono bot_le, grade_mono le_top⟩, hgu_not⟩), hσ_eq, hσ_eq ▸ hσch⟩
  have hsingleton : ∀ e : P, e ∉ ρ → (∀ x ∈ ρ, e ≤ x ∨ x ≤ e) →
      (∀ u : P, grade ℕ u = grade ℕ e → u = e) → grade ℕ e ∈ I →
      ((orderComplex P).toPreAbstractSimplicialComplex.incidentFacets d ρ).encard = 1 := by
    intro e he_not he_cmp he_uniq heI
    have hk_e : k = grade ℕ e := by_contra fun hne ↦ by
      obtain ⟨z, hzρ, hgz⟩ := hmem_of_ne (grade ℕ e) heI (Ne.symm hne)
      exact he_not (he_uniq z hgz ▸ hzρ)
    suffices hinc : (orderComplex P).toPreAbstractSimplicialComplex.incidentFacets d ρ =
        {insert e ρ} by rw [hinc, Set.encard_singleton]
    ext σ; simp only [Set.mem_singleton_iff]
    exact ⟨fun hσ ↦ let ⟨u, _, hguk, heq, _⟩ := hfacet_char σ hσ
        heq ▸ congrArg (fun z ↦ insert z ρ) (he_uniq u (hguk.trans hk_e)),
      fun hEq ↦ hEq ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
        ⟨mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, insert_extreme_isChain hρch he_cmp⟩,
          Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem he_not, hρcard]⟩⟩
  constructor
  · rintro ⟨hbot, htop⟩
    have hk_gt : grade ℕ (⊥ : P) < k := lt_of_le_of_ne hk_lo fun heq ↦
      hk_not (heq ▸ Finset.mem_image_of_mem _ hbot)
    have hk_lt : k < grade ℕ (⊤ : P) := lt_of_le_of_ne hk_hi fun heq ↦
      hk_not (heq ▸ Finset.mem_image_of_mem _ htop)
    obtain ⟨a, haρ, hga⟩ := hmem_of_ne (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    obtain ⟨b, hbρ, hgb⟩ := hmem_of_ne (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    obtain ⟨u₁, u₂, hu12, hoo⟩ := (isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) a b
      (chain_lt_of_grade_lt hρch haρ hbρ (by omega)).le (by omega)
    have hno : ∀ w ∈ ρ, grade ℕ w ≤ grade ℕ a ∨ grade ℕ b ≤ grade ℕ w := fun w hw ↦ by
      have : grade ℕ w ≠ k := fun heq ↦ hk_not (heq ▸ Finset.mem_image_of_mem _ hw); omega
    have hu_not : ∀ u ∈ Set.Ioo a b, u ∉ ρ := fun u ⟨hau, hub⟩ huρ ↦ by
      have := grade_strictMono (𝕆 := ℕ) hau; have := grade_strictMono (𝕆 := ℕ) hub
      exact hk_not ((show grade ℕ u = k by omega) ▸ Finset.mem_image_of_mem _ huρ)
    have hmem_inc : ∀ u ∈ Set.Ioo a b,
        insert u ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex.incidentFacets d ρ :=
      fun u hu ↦ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
        ⟨mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
            insert_isChain_of_grade_between hρch haρ hbρ hu.1 hu.2 hno⟩,
          Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem (hu_not u hu), hρcard]⟩
    suffices hinc : (orderComplex P).toPreAbstractSimplicialComplex.incidentFacets d ρ =
        {insert u₁ ρ, insert u₂ ρ} by
      rw [hinc, Set.encard_pair]; intro heq
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self u₁ ρ) with rfl | h1ρ
      · exact hu12 rfl
      · exact hu_not u₁ (hoo ▸ Set.mem_insert u₁ {u₂}) h1ρ
    ext σ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hσ ↦ ?_, fun h ↦ h.elim (fun hEq ↦ hEq ▸ hmem_inc u₁ (hoo ▸ Set.mem_insert u₁ {u₂}))
      (fun hEq ↦ hEq ▸ hmem_inc u₂ (hoo ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂)))⟩
    obtain ⟨u, _, hguk, rfl, hch⟩ := hfacet_char σ hσ
    have hau := chain_lt_of_grade_lt hch (Finset.mem_insert_of_mem haρ)
      (Finset.mem_insert_self u ρ) (by omega)
    have hub := chain_lt_of_grade_lt hch (Finset.mem_insert_self u ρ)
      (Finset.mem_insert_of_mem hbρ) (by omega)
    have hu_ab : u = u₁ ∨ u = u₂ := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (hoo ▸ ⟨hau, hub⟩ : u ∈ ({u₁, u₂} : Set P))
    exact hu_ab.elim (fun h ↦ Or.inl (h ▸ rfl)) (fun h ↦ Or.inr (h ▸ rfl))
  · rintro (hbot | htop)
    · exact hsingleton ⊥ hbot (fun _ _ ↦ Or.inl bot_le)
        (fun u hgu ↦ ((bot_le : (⊥ : P) ≤ u).eq_of_not_lt fun hlt ↦
          (grade_strictMono (𝕆 := ℕ) hlt).ne hgu.symm).symm)
        (Finset.mem_Icc.mpr ⟨le_rfl, grade_mono bot_le⟩)
    · exact hsingleton ⊤ htop (fun _ _ ↦ Or.inr le_top)
        (fun u hgu ↦ (le_top : u ≤ ⊤).eq_of_not_lt fun hlt ↦
          (grade_strictMono (𝕆 := ℕ) hlt).ne hgu)
        (Finset.mem_Icc.mpr ⟨grade_mono bot_le, le_rfl⟩)

/-- In a bounded thin `ℕ`-graded poset, any ridge of `orderComplex P` containing both `⊥` and `⊤`
has exact incident facet degree `2` (an interior ridge). -/
theorem IsThinPoset.encard_incidentFacets_orderComplex_of_mem [BoundedOrder P] [GradeOrder ℕ P]
    (hThin : IsThinPoset P) {ρ : Finset P}
    (hρ : (orderComplex P).toPreAbstractSimplicialComplex.IsRidge
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ)
    (hbot : ⊥ ∈ ρ) (htop : ⊤ ∈ ρ) :
    ((orderComplex P).toPreAbstractSimplicialComplex.incidentFacets
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ).encard = 2 :=
  (encard_incidentFacets_orderComplex_bounded_aux hThin hρ).1 ⟨hbot, htop⟩

/-- In a bounded thin `ℕ`-graded poset, any ridge of `orderComplex P` missing `⊥` or `⊤` has exact
incident facet degree `1` (a boundary ridge). -/
theorem IsThinPoset.encard_incidentFacets_orderComplex_of_notMem [BoundedOrder P] [GradeOrder ℕ P]
    (hThin : IsThinPoset P) {ρ : Finset P}
    (hρ : (orderComplex P).toPreAbstractSimplicialComplex.IsRidge
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ)
    (hmiss : ⊥ ∉ ρ ∨ ⊤ ∉ ρ) :
    ((orderComplex P).toPreAbstractSimplicialComplex.incidentFacets
      (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) ρ).encard = 1 :=
  (encard_incidentFacets_orderComplex_bounded_aux hThin hρ).2 hmiss

/-- The order complex of any bounded thin `ℕ`-graded poset is a weak
`(grade ℕ ⊤ - grade ℕ ⊥)`-pseudomanifold. -/
theorem IsThinPoset.isWeakPseudomanifold_orderComplex [BoundedOrder P] [GradeOrder ℕ P]
    (hThin : IsThinPoset P) :
    (orderComplex P).IsWeakPseudomanifold (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) := by
  refine _root_.AbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
    (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
      ⟨isPure_orderComplex_of_boundedOrder, fun ρ hρ ↦ ?_⟩)
  by_cases h : ⊥ ∈ ρ ∧ ⊤ ∈ ρ
  · rw [hThin.encard_incidentFacets_orderComplex_of_mem hρ h.1 h.2]
  · rw [not_and_or] at h; rw [hThin.encard_incidentFacets_orderComplex_of_notMem hρ h]; decide

/-- The order complex of any closed interval `Set.Icc x y` in a thin `ℕ`-graded poset is a weak
`(grade ℕ y - grade ℕ x)`-pseudomanifold. -/
theorem IsThinPoset.isWeakPseudomanifold_orderComplex_Icc [GradeOrder ℕ P] (hThin : IsThinPoset P)
    (x y : P) :
    (orderComplex (Set.Icc x y)).IsWeakPseudomanifold (grade ℕ y - grade ℕ x) := by
  by_cases hxy : x ≤ y
  · let _ : Fact (x ≤ y) := ⟨hxy⟩
    let _ : GradeOrder ℕ (Set.Icc x y) := gradeOrderOrdConnected Set.ordConnected_Icc
    exact (hThin.Icc x y).isWeakPseudomanifold_orderComplex
  · refine _root_.AbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
      (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
        ⟨isPure_orderComplex_Icc x y, fun ρ hρ ↦ ?_⟩)
    obtain ⟨⟨z, hz⟩, _⟩ := (mem_orderComplex_iff.mp
      (PreAbstractSimplicialComplex.isRidge_iff.mp hρ).1).1
    exact (hxy (hz.1.trans hz.2)).elim

/-- In a thin `ℕ`-graded poset, every ridge of the open-interval order complex
`orderComplex (Set.Ioo x y)` has exact incident facet degree `2`. -/
theorem IsThinPoset.encard_incidentFacets_orderComplex_Ioo [GradeOrder ℕ P] (hThin : IsThinPoset P)
    (x y : P) {ρ : Finset (Set.Ioo x y)}
    (hρ : (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex.IsRidge
      (grade ℕ y - grade ℕ x - 2) ρ) :
    ((orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex.incidentFacets
      (grade ℕ y - grade ℕ x - 2) ρ).encard = 2 := by
  classical
  set d := grade ℕ y - grade ℕ x - 2
  have hd_pos : 1 ≤ d := hρ.one_le
  obtain ⟨hρK, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  obtain ⟨z₀, _⟩ := (mem_orderComplex_iff.mp hρK).1
  have hxy : x ≤ y := z₀.property.1.le.trans z₀.property.2.le
  have := grade_strictMono (𝕆 := ℕ) z₀.property.1; have := grade_strictMono (𝕆 := ℕ) z₀.property.2
  let _ : Fact (x ≤ y) := ⟨hxy⟩
  let _ : GradeOrder ℕ (Set.Icc x y) := gradeOrderOrdConnected Set.ordConnected_Icc
  let emb : Set.Ioo x y ↪o Set.Icc x y :=
    OrderEmbedding.ofMapLEIff (fun u ↦ ⟨u.val, u.property.1.le, u.property.2.le⟩) fun _ _ ↦ Iff.rfl
  have hbot_not : ∀ τ : Finset (Set.Ioo x y), (⊥ : Set.Icc x y) ∉ τ.image emb := fun τ hm ↦
    let ⟨u, _, hu⟩ := Finset.mem_image.mp hm; u.property.1.ne' (congrArg Subtype.val hu)
  have htop_not : ∀ τ : Finset (Set.Ioo x y), (⊤ : Set.Icc x y) ∉ τ.image emb := fun τ hm ↦
    let ⟨u, _, hu⟩ := Finset.mem_image.mp hm; u.property.2.ne (congrArg Subtype.val hu)
  have hbt_ne : (⊥ : Set.Icc x y) ≠ ⊤ := fun h ↦ by
    have : x = y := congrArg Subtype.val h; subst this; omega
  let lift : Finset (Set.Ioo x y) → Finset (Set.Icc x y) := fun τ ↦
    insert (⊥ : Set.Icc x y) (insert (⊤ : Set.Icc x y) (τ.image emb))
  have hlift_card : ∀ τ : Finset (Set.Ioo x y), (lift τ).card = τ.card + 2 := fun τ ↦ by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim hbt_ne (hbot_not τ)),
      Finset.card_insert_of_notMem (htop_not τ), Finset.card_image_of_injective _ emb.injective]
  have hlift_mem : ∀ {τ : Finset (Set.Ioo x y)}, τ ∈ orderComplex (Set.Ioo x y) →
      lift τ ∈ orderComplex (Set.Icc x y) := fun hτ ↦
    mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
      insert_extreme_isChain (insert_extreme_isChain
        (by simpa only [Finset.coe_image] using
          (emb.monotone.isChain_image (mem_orderComplex_iff.mp hτ).2))
        fun _ _ ↦ Or.inr le_top) fun _ _ ↦ Or.inl bot_le⟩
  have hlift_inj : Function.Injective lift := fun τ₁ τ₂ heq ↦ by
    have her := congrArg (fun s : Finset (Set.Icc x y) ↦ (s.erase ⊥).erase ⊤) heq
    simp only [lift,
      Finset.erase_insert (fun h ↦ (Finset.mem_insert.mp h).elim hbt_ne (hbot_not τ₁)),
      Finset.erase_insert (fun h ↦ (Finset.mem_insert.mp h).elim hbt_ne (hbot_not τ₂)),
      Finset.erase_insert (htop_not τ₁), Finset.erase_insert (htop_not τ₂)] at her
    exact Finset.image_injective emb.injective her
  have hρ'_ridge : (orderComplex (Set.Icc x y)).toPreAbstractSimplicialComplex.IsRidge
      (grade ℕ y - grade ℕ x) (lift ρ) :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hlift_mem hρK, by rw [hlift_card, hρcard]; omega⟩
  have hbij : lift ''
      (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex.incidentFacets d ρ =
      (orderComplex (Set.Icc x y)).toPreAbstractSimplicialComplex.incidentFacets
        (grade ℕ y - grade ℕ x) (lift ρ) := by
    ext σ'; simp only [Set.mem_image, PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    refine ⟨fun ⟨σ, ⟨hσ, hρσ, hσcard⟩, hEq⟩ ↦ hEq ▸
      ⟨hlift_mem hσ, Finset.insert_subset_insert _ (Finset.insert_subset_insert _
        (Finset.image_subset_image hρσ)), by rw [hlift_card, hσcard]; omega⟩,
      fun ⟨hσ', hρσ', hσ'card⟩ ↦ ?_⟩
    let σ₀ : Finset P := ((σ'.erase ⊥).erase ⊤).image Subtype.val
    obtain ⟨σ, hρσ, hσch, _, hσ_val⟩ := lift_chain_to_subtype (s := Set.Ioo x y) (σ := ρ)
      (τ₀ := σ₀)
      (fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hat, hu'⟩ := Finset.mem_erase.mp hu; obtain ⟨hab, _⟩ := Finset.mem_erase.mp hu'
        exact ⟨u.property.1.lt_of_ne fun h ↦ hab (Subtype.ext h.symm),
          u.property.2.lt_of_ne fun h ↦ hat (Subtype.ext h)⟩)
      (fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        have hu' := hρσ' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem emb hu)))
        exact Finset.mem_image.mpr ⟨emb u, Finset.mem_erase.mpr ⟨fun h ↦ u.property.2.ne
          (congrArg Subtype.val h), Finset.mem_erase.mpr
            ⟨fun h ↦ u.property.1.ne' (congrArg Subtype.val h), hu'⟩⟩, rfl⟩)
      (by simpa only [σ₀, Finset.coe_image] using ((Subtype.val_monotone _).isChain_image
        ((mem_orderComplex_iff.mp hσ').2.mono fun _ ha ↦
          Finset.erase_subset ⊥ σ' (Finset.erase_subset ⊤ _ ha))))
    have hσ_emb : σ.image emb = (σ'.erase ⊥).erase ⊤ :=
      Finset.image_injective (f := (Subtype.val : Set.Icc x y → P)) Subtype.val_injective
        (by rw [Finset.image_image]; exact hσ_val)
    have hlift_eq : lift σ = σ' := by
      ext a; simp only [lift, hσ_emb, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (· ▸ hρσ' (Finset.mem_insert_self _ _)) fun h' ↦ h'.elim
          (· ▸ hρσ' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (·.2.2),
        fun ha ↦ if h1 : a = ⊥ then Or.inl h1
          else if h2 : a = ⊤ then Or.inr (Or.inl h2) else Or.inr (Or.inr ⟨h2, h1, ha⟩)⟩
    have hσcard : σ.card = d + 1 := by
      have := hlift_card σ; rw [hlift_eq, hσ'card] at this; omega
    exact ⟨σ, ⟨mem_orderComplex_iff.mpr ⟨Finset.card_pos.mp (by omega), hσch⟩, hρσ, hσcard⟩,
      hlift_eq⟩
  rw [← hlift_inj.injOn.encard_image, hbij]
  exact (hThin.Icc x y).encard_incidentFacets_orderComplex_of_mem hρ'_ridge
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- The open-interval order complex `orderComplex (Set.Ioo x y)` of any thin `ℕ`-graded poset is
a closed weak `(grade ℕ y - grade ℕ x - 2)`-pseudomanifold (zero boundary ridges). -/
theorem IsThinPoset.isClosedWeakPseudomanifold_orderComplex_Ioo [GradeOrder ℕ P]
    (hThin : IsThinPoset P) (x y : P) :
    (orderComplex (Set.Ioo x y)).IsClosedWeakPseudomanifold (grade ℕ y - grade ℕ x - 2) :=
  (_root_.AbstractSimplicialComplex.isClosedWeakPseudomanifold_def _ _).mpr
    (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mpr
      ⟨PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
        ⟨isPure_orderComplex_Ioo x y, fun ρ hρ ↦ by
          rw [hThin.encard_incidentFacets_orderComplex_Ioo x y hρ]⟩,
       PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦
        let ⟨hρR, hρ1⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
        absurd (hρ1.symm.trans (hThin.encard_incidentFacets_orderComplex_Ioo x y hρR)) (by decide)⟩)

/-- Björner's combinatorial pseudomanifold theorem: if `P` is a thin `ℕ`-graded poset and
`orderComplex (Set.Ioo x y)` is shellable of dimension `grade ℕ y - grade ℕ x - 2`, then it is
a closed strong `(grade ℕ y - grade ℕ x - 2)`-pseudomanifold. -/
theorem IsThinPoset.isPseudomanifold_orderComplex_Ioo_of_isShellable [GradeOrder ℕ P]
    (hThin : IsThinPoset P) (x y : P)
    (hshell : (orderComplex (Set.Ioo x y)).IsShellable (grade ℕ y - grade ℕ x - 2)) :
    (orderComplex (Set.Ioo x y)).IsPseudomanifold (grade ℕ y - grade ℕ x - 2) ∧
      (orderComplex (Set.Ioo x y)).IsClosedWeakPseudomanifold (grade ℕ y - grade ℕ x - 2) :=
  let hclosed := hThin.isClosedWeakPseudomanifold_orderComplex_Ioo x y
  ⟨hshell.isPseudomanifold_of_isWeakPseudomanifold
    (_root_.AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed).1, hclosed⟩

/-- For a thin `ℕ`-graded poset with top element `⊤`, the upper link order complex
`orderComplex (Set.Ioi x)` is a weak `(grade ℕ ⊤ - grade ℕ x - 1)`-pseudomanifold. -/
theorem IsThinPoset.isWeakPseudomanifold_orderComplex_Ioi [OrderTop P] [GradeOrder ℕ P]
    (hThin : IsThinPoset P) (x : P) :
    (orderComplex (Set.Ioi x)).IsWeakPseudomanifold (grade ℕ (⊤ : P) - grade ℕ x - 1) := by
  classical
  set d := grade ℕ (⊤ : P) - grade ℕ x - 1
  refine _root_.AbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
    (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
      ⟨isPure_orderComplex_Ioi x, fun ρ hρ ↦ ?_⟩)
  obtain ⟨hρK, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  obtain ⟨z₀, _⟩ := (mem_orderComplex_iff.mp hρK).1
  have := grade_strictMono (𝕆 := ℕ) z₀.property; have := grade_mono (𝕆 := ℕ) (le_top : z₀.val ≤ ⊤)
  let _ : Fact (x ≤ (⊤ : P)) := ⟨le_top⟩
  let _ : GradeOrder ℕ (Set.Icc x ⊤) := gradeOrderOrdConnected Set.ordConnected_Icc
  let emb : Set.Ioi x ↪o Set.Icc x ⊤ :=
    OrderEmbedding.ofMapLEIff (fun u ↦ ⟨u.val, u.property.le, le_top⟩) fun _ _ ↦ Iff.rfl
  have hbot_not : ∀ τ : Finset (Set.Ioi x), (⊥ : Set.Icc x ⊤) ∉ τ.image emb := fun τ hm ↦
    let ⟨u, _, hu⟩ := Finset.mem_image.mp hm; u.property.ne' (congrArg Subtype.val hu)
  let lift : Finset (Set.Ioi x) → Finset (Set.Icc x ⊤) := fun τ ↦ insert ⊥ (τ.image emb)
  have hlift_inj : Function.Injective lift := fun τ₁ τ₂ heq ↦ by
    have her := congrArg (fun s : Finset (Set.Icc x ⊤) ↦ s.erase ⊥) heq
    simp only [lift, Finset.erase_insert (hbot_not τ₁), Finset.erase_insert (hbot_not τ₂)] at her
    exact Finset.image_injective emb.injective her
  have hlift_mem : ∀ {τ : Finset (Set.Ioi x)}, τ ∈ orderComplex (Set.Ioi x) →
      lift τ ∈ orderComplex (Set.Icc x ⊤) := fun hτ ↦
    mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, insert_extreme_isChain
      (by simpa only [Finset.coe_image] using
        (emb.monotone.isChain_image (mem_orderComplex_iff.mp hτ).2)) fun _ _ ↦ Or.inl bot_le⟩
  have hcard_lift : ∀ τ : Finset (Set.Ioi x), (lift τ).card = τ.card + 1 := fun τ ↦ by
    rw [Finset.card_insert_of_notMem (hbot_not τ), Finset.card_image_of_injective _ emb.injective]
  rw [← hlift_inj.injOn.encard_image]
  refine (Set.encard_mono (b :=
      (orderComplex (Set.Icc x ⊤)).toPreAbstractSimplicialComplex.incidentFacets
        (grade ℕ (⊤ : P) - grade ℕ x) (lift ρ)) ?_).trans
    ((PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
      (_root_.AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
        (hThin.isWeakPseudomanifold_orderComplex_Icc x ⊤))).2
      (PreAbstractSimplicialComplex.isRidge_iff.mpr
        ⟨hlift_mem hρK, by rw [hcard_lift, hρcard]; omega⟩))
  rintro _ ⟨σ, hσ_inc, rfl⟩
  obtain ⟨hσ, hρσ, hσcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ_inc
  exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
    ⟨hlift_mem hσ, Finset.insert_subset_insert _ (Finset.image_subset_image hρσ),
     by rw [hcard_lift, hσcard]; omega⟩

/-- If `P` is a bounded thin `ℕ`-graded poset and `orderComplex P` is shellable of dimension
`grade ℕ ⊤ - grade ℕ ⊥`, then `orderComplex P` is a strong
`(grade ℕ ⊤ - grade ℕ ⊥)`-pseudomanifold. -/
theorem IsThinPoset.isPseudomanifold_orderComplex_of_isShellable [BoundedOrder P] [GradeOrder ℕ P]
    (hThin : IsThinPoset P)
    (hshell : (orderComplex P).IsShellable (grade ℕ (⊤ : P) - grade ℕ (⊥ : P))) :
    (orderComplex P).IsPseudomanifold (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) :=
  hshell.isPseudomanifold_of_isWeakPseudomanifold hThin.isWeakPseudomanifold_orderComplex

end ThinPseudomanifold

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The Boolean lattice `Finset (Fin 2)` has a shellable `2`-dimensional order complex. -/
theorem isShellable_orderComplex_finset_fin_two :
    (orderComplex (Finset (Fin 2))).IsShellable 2 := by
  let F : Fin 2 → Finset (Finset (Fin 2)) := ![{∅, {0}, {0, 1}}, {∅, {1}, {0, 1}}]
  have hF : PreAbstractSimplicialComplex.IsShellingOrder 2 F := by
    refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr ⟨by decide, fun i j hij ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    obtain rfl : j = 1 := Fin.ext (by have := j.isLt; omega)
    exact ⟨0, {1}, by decide, by decide, Finset.Subset.rfl, by decide⟩
  have hFch : ∀ j : Fin 2, ∀ a ∈ F j, ∀ b ∈ F j, a ≤ b ∨ b ≤ a := by decide
  refine _root_.AbstractSimplicialComplex.isShellable_iff.mpr ⟨2, F, hF, SetLike.ext fun σ ↦ ?_⟩
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff',
    PreAbstractSimplicialComplex.mem_ofFacets_iff]
  refine ⟨fun ⟨hσne, hσch⟩ ↦ ⟨hσne, ?_⟩,
    fun ⟨hσne, j, hσj⟩ ↦ ⟨hσne, fun a ha b hb ↦ hFch j a (hσj ha) b (hσj hb)⟩⟩
  by_cases h0 : ({0} : Finset (Fin 2)) ∈ σ
  · exact ⟨0, fun s hs ↦ by have h := hσch s hs {0} h0; revert h; fin_cases s <;> decide⟩
  · exact ⟨1, fun s hs ↦ by
      have h : s ≠ {0} := fun e ↦ h0 (e ▸ hs); revert h; fin_cases s <;> decide⟩

/-- The open interval `Set.Ioo (⊥ : Finset (Fin 3)) ⊤` has a shellable `1`-dimensional order
complex (a hexagon), providing a `[Nontrivial]` shellable closed strong `1`-pseudomanifold. -/
theorem isShellable_orderComplex_Ioo_finset_fin_three :
    (orderComplex (Set.Ioo (⊥ : Finset (Fin 3)) ⊤)).IsShellable 1 := by
  let f : Fin 6 → Set.Ioo (⊥ : Finset (Fin 3)) ⊤ :=
    ![⟨{0}, by decide, by decide⟩, ⟨{0, 1}, by decide, by decide⟩, ⟨{1}, by decide, by decide⟩,
      ⟨{1, 2}, by decide, by decide⟩, ⟨{2}, by decide, by decide⟩, ⟨{0, 2}, by decide, by decide⟩]
  let idx : Finset (Fin 3) → Fin 6 := fun s ↦
    if (0 : Fin 3) ∈ s then if (1 : Fin 3) ∈ s then 1 else if (2 : Fin 3) ∈ s then 5 else 0
    else if (1 : Fin 3) ∈ s then if (2 : Fin 3) ∈ s then 3 else 2 else 4
  have hidx : ∀ u : Set.Ioo (⊥ : Finset (Fin 3)) ⊤, f (idx u.val) = u := by
    rintro ⟨s, hs1, hs2⟩; apply Subtype.ext
    by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
      by_cases h2 : (2 : Fin 3) ∈ s
    all_goals first
      | (exfalso; apply hs2.ne; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
      | (exfalso; apply hs1.ne'; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
      | (ext i; fin_cases i <;> simp [f, idx, h0, h1, h2])
  have hf_inj : Function.Injective f := fun i j h ↦
    (by decide : ∀ i j : Fin 6, (f i).val = (f j).val → i = j) i j (congrArg Subtype.val h)
  let G : Fin 6 → Finset (Fin 6) := ![{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}]
  have hG : PreAbstractSimplicialComplex.IsShellingOrder 1 G := by
    refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr ⟨by decide, fun i j hij ↦ ?_⟩
    refine ⟨if j = 5 ∧ i = 0 then 0 else ⟨j.val - 1, by omega⟩, match j.val with
      | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => if i = 0 then 5 else 0 | _ => 0, ?_, ?_, ?_, ?_⟩
    all_goals (revert hij; fin_cases i <;> fin_cases j <;> decide)
  have hGch : ∀ j : Fin 6, ∀ i ∈ G j, ∀ k ∈ G j, (f i).val ⊆ (f k).val ∨
      (f k).val ⊆ (f i).val := by decide
  have hex : ∀ i : Fin 6, ∃ j : Fin 6, i ∈ G j := by decide
  have hpair : ∀ i k : Fin 6, i ≠ k → ((f i).val ⊆ (f k).val ∨ (f k).val ⊆ (f i).val) →
      ∃ j : Fin 6, i ∈ G j ∧ k ∈ G j := by decide
  refine _root_.AbstractSimplicialComplex.isShellable_iff.mpr
    ⟨6, fun j ↦ (G j).image f, hG.image hf_inj, SetLike.ext fun σ ↦ ?_⟩
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff',
    PreAbstractSimplicialComplex.mem_ofFacets_iff]
  refine ⟨fun ⟨hσne, hσch⟩ ↦ ⟨hσne, ?_⟩, fun ⟨hσne, j, hσj⟩ ↦ ⟨hσne, fun a ha b hb ↦
    let ⟨i, hi, hae⟩ := Finset.mem_image.mp (hσj ha)
    let ⟨k, hk, hbe⟩ := Finset.mem_image.mp (hσj hb); hae ▸ hbe ▸ hGch j i hi k hk⟩⟩
  have hcard : σ.card ≤ 2 := (isPure_orderComplex_Ioo (⊥ : Finset (Fin 3)) ⊤).card_le
    (mem_orderComplex_iff'.mpr ⟨hσne, hσch⟩)
  obtain ⟨u, hu⟩ := hσne
  by_cases hsub : σ ⊆ {u}
  · obtain ⟨j, hj⟩ := hex (idx u.val)
    exact ⟨j, hsub.trans (Finset.singleton_subset_iff.mpr (hidx u ▸ Finset.mem_image_of_mem f hj))⟩
  · obtain ⟨v, hv, hvu⟩ := Finset.not_subset.mp hsub
    have hvne : v ≠ u := fun h ↦ hvu (h ▸ Finset.mem_singleton_self u)
    have hσeq : σ = {u, v} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (by rw [Finset.card_pair hvne.symm]; omega)).symm
    obtain ⟨j, hi, hk⟩ := hpair (idx u.val) (idx v.val)
      (fun h ↦ hvne (by rw [← hidx v, ← hidx u, h])) (by rw [hidx u, hidx v]; exact hσch u hu v hv)
    exact ⟨j, hσeq ▸ Finset.insert_subset (hidx u ▸ Finset.mem_image_of_mem f hi)
      (Finset.singleton_subset_iff.mpr (hidx v ▸ Finset.mem_image_of_mem f hk))⟩

/-- Down-set bitmask encoding of the 5-element 3-diamond poset `M_3` (`0 < 1, 2, 3 < 4`). -/
def threeDiamondMask (j : Fin 5) : ℕ :=
  match j.val with | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 9 | _ => 31

/-- Boolean order relation of the 5-element 3-diamond poset `M_3`. -/
def threeDiamondRel : Fin 5 → Fin 5 → Bool := BitPoset.relOfMask threeDiamondMask

/-- `PartialOrder` instance on the 3-diamond poset `BitPoset threeDiamondRel`. -/
instance instPartialOrderThreeDiamond : PartialOrder (BitPoset threeDiamondRel) :=
  BitPoset.partialOrder threeDiamondRel (by decide) (by decide) (by decide)

/-- `BoundedOrder` instance on the 3-diamond poset `BitPoset threeDiamondRel`. -/
instance instBoundedOrderThreeDiamond : BoundedOrder (BitPoset threeDiamondRel) :=
  BitPoset.boundedOrder threeDiamondRel (fun _ _ ↦ Iff.rfl) 0 4 (by decide) (by decide)

/-- Decidable order relation on `BitPoset threeDiamondRel`. -/
instance instDecidableLEThreeDiamond :
    DecidableRel ((· ≤ ·) : BitPoset threeDiamondRel → BitPoset threeDiamondRel → Prop) :=
  BitPoset.decidableLE threeDiamondRel (fun _ _ ↦ Iff.rfl)

/-- `BitPoset threeDiamondRel` is nontrivial (`⟨0⟩ ≠ ⟨4⟩`). -/
instance instNontrivialThreeDiamond : Nontrivial (BitPoset threeDiamondRel) :=
  ⟨⟨⟨0⟩, ⟨4⟩, by decide⟩⟩

/-- Canonical rank-`2` `ℕ`-grading on the 3-diamond poset `BitPoset threeDiamondRel`. -/
@[instance_reducible]
def gradeOrderThreeDiamond : GradeOrder ℕ (BitPoset threeDiamondRel) where
  grade x := if x.val = 0 then 0 else if x.val = 4 then 2 else 1
  grade_strictMono := fun ⟨a⟩ ⟨b⟩ h ↦ by
    have hlt : threeDiamondRel a b = true ∧ threeDiamondRel b a = false :=
      let h' := lt_iff_le_not_ge.mp h; ⟨h'.1, Bool.eq_false_iff.mpr h'.2⟩
    revert hlt; fin_cases a <;> fin_cases b <;> decide
  covBy_grade := fun ⟨a⟩ ⟨b⟩ h ↦ by
    have hlt : threeDiamondRel a b = true ∧ threeDiamondRel b a = false :=
      let h' := lt_iff_le_not_ge.mp h.lt; ⟨h'.1, Bool.eq_false_iff.mpr h'.2⟩
    rw [Nat.covBy_iff_add_one_eq]; fin_cases a <;> fin_cases b
    all_goals first
      | (exfalso; revert hlt; decide)
      | (exfalso; exact h.2
          (lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩ : (⟨0⟩ : BitPoset threeDiamondRel) < ⟨1⟩)
          (lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩ : (⟨1⟩ : BitPoset threeDiamondRel) < ⟨4⟩))
      | decide

/-- Negative witness: the 3-diamond poset `BitPoset threeDiamondRel` is not thin
(`|Set.Icc ⊥ ⊤| = 5 ≠ 4`). -/
theorem not_isThinPoset_threeDiamond :
    ¬ @IsThinPoset (BitPoset threeDiamondRel) _ gradeOrderThreeDiamond := by
  intro hThin; let _ : GradeOrder ℕ (BitPoset threeDiamondRel) := gradeOrderThreeDiamond
  have h4 := hThin (⊥ : BitPoset threeDiamondRel) ⊤ bot_le rfl
  have hIcc : Set.Icc (⊥ : BitPoset threeDiamondRel) ⊤ = Set.univ := by ext x; simp
  have heq : Nat.card (BitPoset threeDiamondRel) = 5 := by
    rw [Nat.card_congr (BitPoset.equivFin threeDiamondRel), Nat.card_fin]
  rw [hIcc, Nat.card_coe_set_eq, Set.ncard_univ, heq] at h4; omega

/-- Sharpness witness: the order complex of the 3-diamond poset `BitPoset threeDiamondRel` is not
a weak `2`-pseudomanifold (the `2`-ridge `{⊥, ⊤}` lies in three `2`-simplices). -/
theorem not_isWeakPseudomanifold_orderComplex_threeDiamond :
    ¬ (orderComplex (BitPoset threeDiamondRel)).IsWeakPseudomanifold 2 := by
  intro hweak
  let K := (orderComplex (BitPoset threeDiamondRel)).toPreAbstractSimplicialComplex
  let ρ : Finset (BitPoset threeDiamondRel) := {⟨0⟩, ⟨4⟩}
  have hρ : K.IsRidge 2 ρ := PreAbstractSimplicialComplex.isRidge_iff.mpr
    ⟨mem_orderComplex_iff'.mpr ⟨by simp [ρ], by decide⟩, by decide⟩
  let S : Finset (Finset (BitPoset threeDiamondRel)) :=
    {{⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨2⟩, ⟨4⟩}, {⟨0⟩, ⟨3⟩, ⟨4⟩}}
  have hsub : (S : Set (Finset (BitPoset threeDiamondRel))) ⊆ K.incidentFacets 2 ρ := by
    intro σ hσ; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl <;> exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      ⟨mem_orderComplex_iff'.mpr ⟨by simp, by decide⟩, by decide, by decide⟩
  have h3 : (S : Set (Finset (BitPoset threeDiamondRel))).encard = 3 := by
    rw [← (Finset.finite_toSet S).cast_ncard_eq, Set.ncard_coe_finset]; decide
  exact absurd (h3 ▸ (Set.encard_mono hsub).trans
    ((PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
      (_root_.AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweak)).2 hρ)) (by decide)

/-- Non-shellability witness: the disjoint union `Bool ⊕ Bool` of two `2`-element chains has an
order complex isomorphic to `PreAbstractSimplicialComplex.disjointTwoEdges`, hence is not
shellable of dimension `1`. -/
theorem not_isShellable_orderComplex_bool_sum :
    ¬ (orderComplex (Bool ⊕ Bool)).IsShellable 1 := by
  let e : Bool ⊕ Bool ≃ Fin 4 :=
    { toFun := fun | Sum.inl false => 0 | Sum.inl true => 1
                   | Sum.inr false => 2 | Sum.inr true => 3
      invFun := fun i ↦ match i.val with
        | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true
      left_inv := fun x ↦ by rcases x with a | a <;> cases a <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hmap : (orderComplex (Bool ⊕ Bool)).toPreAbstractSimplicialComplex.map e =
      PreAbstractSimplicialComplex.disjointTwoEdges := by
    refine SetLike.ext fun τ ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_disjointTwoEdges]
    refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_,
      fun ⟨hτne, hsub⟩ ↦ ⟨τ.image e.symm, ?_, by simp [Finset.image_image]⟩⟩
    · subst hEq; rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_orderComplex_iff'] at hσ
      refine ⟨hσ.1.image e, ?_⟩; obtain ⟨x₀, hx₀⟩ := hσ.1
      rcases x₀ with a | a
      · refine Or.inl fun _ hy ↦ ?_; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases x with b | b
        · cases b <;> decide
        · exfalso; rcases hσ.2 (Sum.inl a) hx₀ (Sum.inr b) hx with h | h <;> simp at h
      · refine Or.inr fun _ hy ↦ ?_; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases x with b | b
        · exfalso; rcases hσ.2 (Sum.inr a) hx₀ (Sum.inl b) hx with h | h <;> simp at h
        · cases b <;> decide
    · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_orderComplex_iff']
      refine ⟨hτne.image e.symm, fun x hx y hy ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rcases hsub with h | h <;>
        · have hi' := h hi; have hj' := h hj; fin_cases i <;> fin_cases j <;> simp [e] at hi' hj' ⊢
  exact fun hshell ↦ PreAbstractSimplicialComplex.not_isShellable_disjointTwoEdges
    (hmap ▸ (PreAbstractSimplicialComplex.isShellable_map_iff e.injective).mpr
      (_root_.AbstractSimplicialComplex.isShellable_def _ 1 |>.mp hshell))

end Witnesses

end Order
