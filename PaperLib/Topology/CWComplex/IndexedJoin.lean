module

public import PaperLib.Topology.CWComplex.Join
public import PaperLib.Topology.CWComplex.JoinCW
public import Mathlib.Analysis.Convex.StdSimplex

import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.Topology.Homotopy.Quotient

/-!
# Symmetric Multi-Factor Topological Join
Defines `IndexedTopJoin X` as the quotient of `Σ s : {s : Finset ι // s.Nonempty},`
`StdSimplex ℝ s.1 × (∀ i : s.1, X i)` by weights `ι → [0, 1]` and positive-weight coords.

## Main declarations
`IndexedTopJoin` (`mk`, `ind`, `desc`, `weight`, `coordOption`, `coord`, `support`, `inl`),
functoriality (`map`, `homotopyEquivCongr`), splitting, `subjoin`, and CW complex structure.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Metric Set Topology unitInterval
open Convexity (StdSimplex)
open CWComplex (Subcomplex)
open scoped ContinuousMap
universe u v w u'
private abbrev NFin (ι : Type*) := {s : Finset ι // s.Nonempty}
private abbrev JFam {ι : Type*} (X : ι → Type*) (s : Finset ι) := StdSimplex ℝ s × (∀ i : s, X i)
private abbrev JRaw {ι : Type w} (X : ι → Type u) : Type (max u w) := Σ s : NFin ι, JFam X s.val
private def iwf {ι : Type w} {X : ι → Type u} (a : JRaw X) (i : ι) : ℝ := by
  classical exact if h : i ∈ a.1.val then a.2.1.weights ⟨i, h⟩ else 0
private def icf {ι : Type w} {X : ι → Type u} (a : JRaw X) (i : ι) : Option (X i) := by
  classical exact if h : i ∈ a.1.val then
    (if a.2.1.weights ⟨i, h⟩ ≠ 0 then some (a.2.2 ⟨i, h⟩) else none) else none
private def inorm {ι : Type w} {X : ι → Type u} (a : JRaw X) :
    (ι → ℝ) × (∀ i : ι, Option (X i)) := (iwf a, icf a)
/-- The **symmetric multi-factor topological join** `*_{i : ι} X_i` of an indexed family of
topological spaces `X : ι → Type u`, realized as the quotient of finite nonempty simplex-indexed
coordinate products identifying tuples with identical weights and positive-weight coordinates. -/
def IndexedTopJoin {ι : Type w} (X : ι → Type u) : Type (max u w) :=
  Quotient (Setoid.ker (@inorm ι X))
namespace IndexedTopJoin

/-! ### 1. Carrier, Point-Set Topology, Coordinates, Separation, and Compactness -/
section Algebraic
variable {ι : Type w} {X : ι → Type u}
/-- Construct a point in `IndexedTopJoin X` from a nonempty finite index subset, simplex, and
coordinates. -/
def mk (s : {s : Finset ι // s.Nonempty}) (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) :
    IndexedTopJoin X := Quotient.mk (Setoid.ker (@inorm ι X)) ⟨s, w, x⟩
/-- Induction principle for `IndexedTopJoin X` into representatives `mk s w x`. -/
@[elab_as_elim] theorem ind {motive : IndexedTopJoin X → Prop}
    (h : ∀ (s : {s : Finset ι // s.Nonempty}) (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i),
      motive (mk s w x)) (z : IndexedTopJoin X) : motive z :=
  Quotient.ind (fun ⟨s, w, x⟩ ↦ h s w x) z
private lemma iwf_nonneg (a : JRaw X) (i : ι) : 0 ≤ iwf a i := by
  classical dsimp [iwf]; split_ifs; exacts [a.2.1.weights_nonneg _, le_rfl]
private lemma iwf_le_one (a : JRaw X) (i : ι) : iwf a i ≤ 1 := by
  classical dsimp [iwf]; split_ifs; exacts [a.2.1.weights_apply_le_one _, zero_le_one]
private lemma iwf_mem {a : JRaw X} {i : ι} (hi : i ∈ a.1.val) : iwf a i = a.2.1.weights ⟨i, hi⟩ :=
  by classical dsimp [iwf]; split_ifs; rfl
private lemma iwf_nmem {a : JRaw X} {i : ι} (hi : i ∉ a.1.val) : iwf a i = 0 := by
  classical dsimp [iwf]; split_ifs; rfl
private lemma iwf_sum (a : JRaw X) : ∑ i ∈ a.1.val, iwf a i = 1 := by
  rw [← Finset.sum_attach a.1.val (iwf a), Finset.sum_congr rfl fun i _ ↦ iwf_mem i.property]
  exact a.2.1.total_of_fintype
/-- Optional coordinate of `z : IndexedTopJoin X` at index `i : ι`: `some` iff weight > 0. -/
def coordOption (z : IndexedTopJoin X) (i : ι) : Option (X i) :=
  Quotient.lift (fun a ↦ icf a i) (fun _ _ h ↦ congrFun (congrArg Prod.snd h) i) z
@[simp, grind =] theorem coordOption_mk_of_mem_of_ne_zero {i : ι}
    {s : {s : Finset ι // s.Nonempty}} (hi : i ∈ s.val) {w : StdSimplex ℝ s.val}
    (hw : w.weights ⟨i, hi⟩ ≠ 0) (x : ∀ j : s.val, X j) :
    coordOption (mk s w x) i = some (x ⟨i, hi⟩) := by
  classical change icf ⟨s, w, x⟩ i = _; dsimp [icf]; split_ifs; rfl
@[simp, grind =] theorem coordOption_mk_of_notMem {i : ι} {s : {s : Finset ι // s.Nonempty}}
    (hi : i ∉ s.val) (w : StdSimplex ℝ s.val) (x : ∀ j : s.val, X j) :
    coordOption (mk s w x) i = none := by
  classical change icf ⟨s, w, x⟩ i = _; dsimp [icf]; split_ifs; rfl
private def ptRaw (i : ι) (x : X i) : JRaw X :=
  ⟨⟨{i}, Finset.singleton_nonempty i⟩, StdSimplex.single ⟨i, Finset.mem_singleton_self i⟩,
    fun j ↦ (Finset.mem_singleton.1 j.property).symm ▸ x⟩
/-- When the index type `ι` is empty, `IndexedTopJoin X` is empty. -/
instance instIsEmpty [IsEmpty ι] : IsEmpty (IndexedTopJoin X) :=
  ⟨fun z ↦ z.ind fun s _ _ ↦ isEmptyElim s.property.choose⟩
/-- When every factor `X i` is empty, `IndexedTopJoin X` is empty. -/
theorem isEmpty_of_forall (h : ∀ i, IsEmpty (X i)) : IsEmpty (IndexedTopJoin X) :=
  ⟨fun z ↦ z.ind fun s _ x ↦
    (h s.property.choose).false (x ⟨s.property.choose, s.property.choose_spec⟩)⟩
/-- `IndexedTopJoin X` is empty if and only if every factor `X i` is empty. -/
theorem isEmpty_iff : IsEmpty (IndexedTopJoin X) ↔ ∀ i, IsEmpty (X i) :=
  ⟨fun h i ↦ ⟨fun x ↦ h.false (Quotient.mk _ (ptRaw i x))⟩, isEmpty_of_forall⟩
/-- `IndexedTopJoin X` is nonempty if and only if at least one factor `X i` is nonempty. -/
theorem nonempty_iff : Nonempty (IndexedTopJoin X) ↔ ∃ i, Nonempty (X i) := by
  rw [← not_isEmpty_iff, isEmpty_iff]; push Not; rfl
/-- If two distinct indices `i ≠ j` have nonempty fibers, `IndexedTopJoin X` is nontrivial. -/
theorem nontrivial_of_ne {i j : ι} (hij : i ≠ j) [Nonempty (X i)] [Nonempty (X j)] :
    Nontrivial (IndexedTopJoin X) := by
  let ⟨x⟩ := ‹Nonempty (X i)›; let ⟨y⟩ := ‹Nonempty (X j)›
  refine ⟨⟨Quotient.mk _ (ptRaw i x), Quotient.mk _ (ptRaw j y), fun h ↦ one_ne_zero (α := ℝ)
    ?_⟩⟩
  have hw : iwf (ptRaw i x) i = iwf (ptRaw j y) i :=
    congrFun (congrArg Prod.fst (Quotient.exact h)) i
  rwa [(iwf_mem (a := ptRaw i x) (Finset.mem_singleton_self i)).trans Finsupp.single_eq_same,
    iwf_nmem (by simp [ptRaw, hij])] at hw
/-- If some fiber `X i` is nontrivial, `IndexedTopJoin X` is nontrivial. -/
theorem nontrivial_of_nontrivial (i : ι) [Nontrivial (X i)] : Nontrivial (IndexedTopJoin X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X i)
  refine ⟨⟨Quotient.mk _ (ptRaw i x), Quotient.mk _ (ptRaw i y), fun h ↦ hxy ?_⟩⟩
  have hc := congrFun (congrArg Prod.snd (Quotient.exact h)) i
  change icf _ i = icf _ i at hc; classical dsimp [icf, ptRaw] at hc; simp_all [StdSimplex.single]
/-- If `ι` is nontrivial and every fiber `X i` is nonempty, `IndexedTopJoin X` is nontrivial. -/
instance instNontrivial [Nontrivial ι] [∀ i, Nonempty (X i)] : Nontrivial (IndexedTopJoin X) :=
  let ⟨_, _, hij⟩ := exists_pair_ne ι; nontrivial_of_ne hij
private noncomputable def neFin (X : ι → Type u) [Fintype ι] : Finset ι :=
  @Finset.filter _ (fun i ↦ Nonempty (X i)) (Classical.decPred _) Finset.univ
private lemma mem_neFin [Fintype ι] {i : ι} : i ∈ neFin X ↔ Nonempty (X i) := by simp [neFin]
private lemma icf_map {Z : ι → Type u'} (f : ∀ i, X i → Z i) (s : NFin ι)
    (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) (i : ι) :
    icf ⟨s, w, fun j ↦ f j.val (x j)⟩ i = (icf ⟨s, w, x⟩ i).map (f i) := by
  classical dsimp [icf]; split_ifs <;> rfl
end Algebraic
section Topological
variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
/-- Quotient topology on `IndexedTopJoin X`. -/
@[no_expose] instance instTopologicalSpace : TopologicalSpace (IndexedTopJoin X) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (@inorm ι X))))
private lemma qmRaw : @IsQuotientMap (JRaw X) (IndexedTopJoin X) inferInstance
    instTopologicalSpace (Quotient.mk (Setoid.ker (@inorm ι X))) := isQuotientMap_quot_mk
private lemma cont_wt {s : Finset ι} (i : s) : Continuous (fun p : JFam X s ↦ p.1.weights i) :=
  (StdSimplex.continuous_weights_apply (R := ℝ) (M := s) i).comp continuous_fst
private lemma cont_pt {s : Finset ι} (i : s) : Continuous (fun p : JFam X s ↦ p.2 i) :=
  (continuous_apply i).comp continuous_snd
/-- Continuity of `IndexedTopJoin.mk` on each finite simplex summand. -/
theorem continuous_mk (s : {s : Finset ι // s.Nonempty}) :
    Continuous (fun p : StdSimplex ℝ s.val × (∀ i : s.val, X i) ↦ mk (X := X) s p.1 p.2) :=
  continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_fst.prodMk continuous_snd))
/-- A subset of `IndexedTopJoin X` is open iff its preimage on each simplex summand is open. -/
theorem isOpen_iff {U : Set (IndexedTopJoin X)} : IsOpen U ↔ ∀ s : {s : Finset ι // s.Nonempty},
    IsOpen ((fun p : StdSimplex ℝ s.val × (∀ i : s.val, X i) ↦ mk (X := X) s p.1 p.2) ⁻¹' U) := by
  rw [← (qmRaw (X := X)).isOpen_preimage, isOpen_sigma_iff]; rfl
/-- A subset of `IndexedTopJoin X` is closed iff its preimage on each summand is closed. -/
theorem isClosed_iff {C : Set (IndexedTopJoin X)} :
    IsClosed C ↔ ∀ s : {s : Finset ι // s.Nonempty},
      IsClosed ((fun p : StdSimplex ℝ s.val × (∀ i : s.val, X i) ↦
        mk (X := X) s p.1 p.2) ⁻¹' C) := by
  rw [← (qmRaw (X := X)).isClosed_preimage, isClosed_sigma_iff]; rfl
/-- Continuous coordinate weight function `IndexedTopJoin X → [0, 1]` at index `i : ι`. -/
def weight (i : ι) : C(IndexedTopJoin X, I) where
  toFun := Quotient.lift (fun a ↦ ⟨iwf a i, iwf_nonneg a i, iwf_le_one a i⟩)
    (fun _ _ hab ↦ Subtype.ext (congrFun (congrArg Prod.fst hab) i))
  continuous_toFun := Continuous.quotient_lift (by
    classical refine continuous_sigma_iff.2 fun s ↦ .subtype_mk (if h : i ∈ s.val then
      (cont_wt ⟨i, h⟩).congr fun p ↦ (iwf_mem (a := ⟨s, p.1, p.2⟩) h).symm else
      continuous_const.congr fun p ↦ (iwf_nmem (a := ⟨s, p.1, p.2⟩) h).symm) _) _
@[simp, grind =] theorem weight_mk_of_mem {i : ι} {s : {s : Finset ι // s.Nonempty}}
    (hi : i ∈ s.val) (w : StdSimplex ℝ s.val) (x : ∀ j : s.val, X j) :
    (weight i (mk s w x) : ℝ) = w.weights ⟨i, hi⟩ := iwf_mem hi
@[simp, grind =] theorem weight_mk_of_notMem {i : ι} {s : {s : Finset ι // s.Nonempty}}
    (hi : i ∉ s.val) (w : StdSimplex ℝ s.val) (x : ∀ j : s.val, X j) :
    weight i (mk s w x) = 0 := Subtype.ext (iwf_nmem hi)
/-- Positivity of `weight i z` in `ℝ` is equivalent to `weight i z ≠ 0`. -/
theorem weight_pos_iff {i : ι} {z : IndexedTopJoin X} : 0 < (weight i z : ℝ) ↔ weight i z ≠ 0 :=
  ⟨fun h0 h ↦ h0.ne' (congrArg Subtype.val h),
    fun h ↦ lt_of_le_of_ne (weight i z).property.1 fun h0 ↦ h (Subtype.ext h0.symm)⟩
/-- On a finite index type `[Fintype ι]`, the coordinate weights sum to `1`. -/
theorem sum_weight [Fintype ι] (z : IndexedTopJoin X) : ∑ i : ι, (weight i z : ℝ) = 1 :=
  z.ind fun s w x ↦ by classical rw [← Finset.sum_subset (Finset.subset_univ s.val)
    fun i _ hi ↦ by simp [weight_mk_of_notMem hi]]; exact iwf_sum ⟨s, w, x⟩
/-- Every point of `IndexedTopJoin X` has at least one index with nonzero weight. -/
theorem exists_weight_ne_zero (z : IndexedTopJoin X) : ∃ i : ι, weight i z ≠ 0 :=
  z.ind fun s w _ ↦ let ⟨⟨i, hi⟩, hwi⟩ := w.support_weights_nonempty; ⟨i, fun h ↦
    (Finsupp.mem_support_iff.1 hwi) (by simpa [weight_mk_of_mem hi] using congrArg Subtype.val h)⟩
/-- Every point of `IndexedTopJoin X` has at least one index with strictly positive weight. -/
theorem exists_weight_pos (z : IndexedTopJoin X) : ∃ i : ι, 0 < (weight i z : ℝ) :=
  let ⟨i, hi⟩ := exists_weight_ne_zero z; ⟨i, weight_pos_iff.2 hi⟩
@[simp, grind =] theorem coordOption_eq_none_iff {z : IndexedTopJoin X} {i : ι} :
    coordOption z i = none ↔ weight i z = 0 := z.ind fun s w x ↦ by
  change icf ⟨s, w, x⟩ i = none ↔ _; rw [Subtype.ext_iff]
  classical dsimp [icf, iwf]; split_ifs <;> simp_all
@[simp, grind =] theorem isSome_coordOption_iff {z : IndexedTopJoin X} {i : ι} :
    (coordOption z i).isSome ↔ weight i z ≠ 0 := by
  rw [← Option.ne_none_iff_isSome, ne_eq, ne_eq, not_iff_not, coordOption_eq_none_iff]
/-- Coordinate of `z : IndexedTopJoin X` at index `i : ι` when `weight i z ≠ 0`. -/
def coord (z : IndexedTopJoin X) (i : ι) (hi : weight i z ≠ 0) : X i :=
  (coordOption z i).get (isSome_coordOption_iff.2 hi)
@[grind =] theorem coordOption_eq_some_coord {z : IndexedTopJoin X} {i : ι}
    (hi : weight i z ≠ 0) : coordOption z i = some (coord z i hi) :=
  (Option.some_get (isSome_coordOption_iff.2 hi)).symm
@[simp, grind =] theorem coord_mk {i : ι} {s : {s : Finset ι // s.Nonempty}} (hi : i ∈ s.val)
    {w : StdSimplex ℝ s.val} {x : ∀ j : s.val, X j} (hw : weight i (mk s w x) ≠ 0) :
    coord (mk s w x) i hw = x ⟨i, hi⟩ := Option.some.inj <| by
  rw [← coordOption_eq_some_coord hw, coordOption_mk_of_mem_of_ne_zero hi
    fun h ↦ hw (Subtype.ext (by simp [weight_mk_of_mem hi, h]))]
/-- Extensionality via `weight` and `coordOption`. -/
theorem ext_weight_coordOption {z₁ z₂ : IndexedTopJoin X} (hw : ∀ i, weight i z₁ = weight i z₂)
    (hc : ∀ i, coordOption z₁ i = coordOption z₂ i) : z₁ = z₂ := by
  induction z₁ using Quotient.ind with | _ a => induction z₂ using Quotient.ind with | _ b =>
    exact Quotient.sound (Prod.ext (funext fun i ↦ congrArg Subtype.val (hw i)) (funext hc))
/-- Extensionality for `IndexedTopJoin X`: via weights and positive-weight coordinates. -/
@[ext] theorem ext {z₁ z₂ : IndexedTopJoin X} (hw : ∀ i, weight i z₁ = weight i z₂)
    (hc : ∀ (i : ι) (h₁ : weight i z₁ ≠ 0) (h₂ : weight i z₂ ≠ 0),
      coord z₁ i h₁ = coord z₂ i h₂) : z₁ = z₂ := ext_weight_coordOption hw fun i ↦ by
  by_cases h₁ : weight i z₁ = 0
  · rw [coordOption_eq_none_iff.2 h₁, coordOption_eq_none_iff.2 ((hw i).symm.trans h₁)]
  · rw [coordOption_eq_some_coord h₁,
      coordOption_eq_some_coord (fun h ↦ h₁ ((hw i).trans h)), hc i h₁ _]
private def rawSupp {ι : Type w} {X : ι → Type u} (a : JRaw X) : Finset ι :=
  let _ := Classical.propDecidable; a.1.val.filter (fun i ↦ iwf a i ≠ 0)
/-- Canonical finite support `{i : ι | weight i z ≠ 0}` of a point `z : IndexedTopJoin X`. -/
def support (z : IndexedTopJoin X) : Finset ι :=
  Quotient.lift rawSupp (fun _ _ hab ↦ by
    classical ext i; simp only [rawSupp, Finset.mem_filter]
    have hw : iwf _ i = iwf _ i := congrFun (congrArg Prod.fst hab) i
    refine ⟨fun ⟨_, ha⟩ ↦ ⟨?_, hw ▸ ha⟩, fun ⟨_, hb⟩ ↦ ⟨?_, hw.symm ▸ hb⟩⟩ <;> by_contra hn
    exacts [ha (hw.trans (iwf_nmem hn)), hb (hw.symm.trans (iwf_nmem hn))]) z
@[simp, grind =] theorem mem_support_iff {z : IndexedTopJoin X} {i : ι} :
    i ∈ support z ↔ weight i z ≠ 0 := z.ind fun s w x ↦ by
  classical change i ∈ rawSupp ⟨s, w, x⟩ ↔ _; simp only [rawSupp, Finset.mem_filter, ne_eq]
  exact ⟨fun h h0 ↦ h.2 (congrArg Subtype.val h0),
    fun h ↦ ⟨by_contra fun hi ↦ h (weight_mk_of_notMem hi w x), fun h0 ↦ h (Subtype.ext h0)⟩⟩
/-- The support of every point in `IndexedTopJoin X` is nonempty. -/
theorem support_nonempty (z : IndexedTopJoin X) : (support z).Nonempty :=
  let ⟨i, hi⟩ := exists_weight_ne_zero z; ⟨i, mem_support_iff.2 hi⟩
/-- The weights of `z : IndexedTopJoin X` over its finite support `support z` sum to `1`. -/
theorem sum_weight_support (z : IndexedTopJoin X) : ∑ i ∈ support z, (weight i z : ℝ) = 1 :=
  z.ind fun s w x ↦ by classical rw [Finset.sum_subset (fun i hi ↦ by_contra fun h ↦
    mem_support_iff.1 hi (weight_mk_of_notMem h w x)) fun i _ hi ↦ congrArg Subtype.val
    (not_not.1 (mem_support_iff.not.1 hi))]; exact iwf_sum ⟨s, w, x⟩
/-- Universal property of `IndexedTopJoin X`: compatible maps on finite simplex summands descend
to `C(IndexedTopJoin X, Z)`. -/
def desc {Z : Type v} [TopologicalSpace Z]
    (f : ∀ s : {s : Finset ι // s.Nonempty}, C(StdSimplex ℝ s.val × (∀ i : s.val, X i), Z))
    (hf : ∀ (s₁ s₂ : {s : Finset ι // s.Nonempty}) (w₁ w₂) (x₁ x₂),
      mk s₁ w₁ x₁ = mk s₂ w₂ x₂ → f s₁ (w₁, x₁) = f s₂ (w₂, x₂)) : C(IndexedTopJoin X, Z) where
  toFun := Quotient.lift (fun a ↦ f a.1 a.2)
    (fun ⟨s₁, w₁, x₁⟩ ⟨s₂, w₂, x₂⟩ hab ↦ hf s₁ s₂ w₁ w₂ x₁ x₂ (Quotient.sound hab))
  continuous_toFun := Continuous.quotient_lift (continuous_sigma fun s ↦ (f s).continuous) _
@[simp, grind =] theorem desc_mk {Z : Type v} [TopologicalSpace Z]
    (f : ∀ s : {s : Finset ι // s.Nonempty}, C(StdSimplex ℝ s.val × (∀ i : s.val, X i), Z))
    (hf : ∀ (s₁ s₂ : {s : Finset ι // s.Nonempty}) (w₁ w₂) (x₁ x₂),
      mk s₁ w₁ x₁ = mk s₂ w₂ x₂ → f s₁ (w₁, x₁) = f s₂ (w₂, x₂))
    (s : {s : Finset ι // s.Nonempty}) (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) :
    desc f hf (mk s w x) = f s (w, x) := by rfl
/-- Canonical factor inclusion `X i → IndexedTopJoin X` concentrating weight `1` at `i`. -/
def inl (i : ι) : C(X i, IndexedTopJoin X) where
  toFun x := mk ⟨{i}, Finset.singleton_nonempty i⟩
    (StdSimplex.single ⟨i, Finset.mem_singleton_self i⟩)
    (fun j ↦ (Finset.mem_singleton.1 j.property).symm ▸ x)
  continuous_toFun := (continuous_mk _).comp (continuous_const.prodMk (continuous_pi fun ⟨_, hj⟩ ↦
    by obtain rfl := Finset.mem_singleton.1 hj; exact continuous_id))
theorem inl_def (i : ι) : (inl i : X i → IndexedTopJoin X) = fun x ↦
    mk ⟨{i}, Finset.singleton_nonempty i⟩ (StdSimplex.single ⟨i, Finset.mem_singleton_self i⟩)
      (fun j ↦ (Finset.mem_singleton.1 j.property).symm ▸ x) := by rfl
@[simp, grind =] theorem weight_inl_self (i : ι) (x : X i) : weight i (inl i x) = 1 := by
  ext; rw [inl_def]; simp
@[simp, grind =] theorem weight_inl_of_ne {i j : ι} (hij : i ≠ j) (x : X j) :
    weight i (inl j x) = 0 := by rw [inl_def]; exact weight_mk_of_notMem (by simp [hij]) _ _
@[simp, grind =] theorem coordOption_inl_self (i : ι) (x : X i) :
    coordOption (inl i x) i = some x := by
  rw [inl_def]; dsimp; rw [coordOption_mk_of_mem_of_ne_zero (by simp) (by simp)]
@[simp, grind =] theorem coordOption_inl_of_ne {i j : ι} (hij : i ≠ j) (x : X j) :
    coordOption (inl j x) i = none := by
  rw [inl_def]; exact coordOption_mk_of_notMem (by simp [hij]) _ _
@[simp, grind =] theorem coord_inl_self (i : ι) (x : X i) (h : weight i (inl i x) ≠ 0) :
    coord (inl i x) i h = x :=
  Option.some.inj (by rw [← coordOption_eq_some_coord h, coordOption_inl_self])
/-- Every factor inclusion `IndexedTopJoin.inl i` is injective. -/
theorem inl_injective (i : ι) : Function.Injective (@inl ι X _ i) := fun _ _ h ↦ by
  simpa using congrArg (fun z ↦ coordOption z i) h
@[simp, grind =] theorem inl_inj {i : ι} {x y : X i} :
    inl i x = inl i y ↔ x = y := (inl_injective i).eq_iff
/-- Endpoints from distinct factors are always distinct. -/
theorem inl_ne_inl {i j : ι} (hij : i ≠ j) (x : X i) (y : X j) : inl i x ≠ inl j y := fun h ↦ by
  simpa [weight_inl_self, weight_inl_of_ne hij] using congrArg (fun z ↦ (weight i z : ℝ)) h
private lemma simp_eq_single {s : Finset ι} {i : ι} (hi : i ∈ s) {w : StdSimplex ℝ s}
    (hw : w.weights ⟨i, hi⟩ = 1) {j : s} (hj : j ≠ ⟨i, hi⟩) : w.weights j = 0 := by
  classical
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := {⟨i, hi⟩, j}) fun k ↦ w.weights_nonneg k
  rw [Finset.sum_pair hj.symm, w.total_of_fintype, hw] at hle
  exact le_antisymm (by linarith) (w.weights_nonneg j)
/-- Each factor inclusion `IndexedTopJoin.inl i : X i → IndexedTopJoin X` is a closed embedding,
without requiring compactness or Hausdorff separation. -/
theorem isClosedEmbedding_inl (i : ι) : IsClosedEmbedding (@inl ι X _ i) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (inl i).continuous (inl_injective i) fun C hC ↦ isClosed_iff.2 fun s ↦ ?_
  let g : JFam X s.val → IndexedTopJoin X := fun p ↦ mk s p.1 p.2
  by_cases hi : i ∈ s.val
  · rw [show g ⁻¹' (inl i '' C) = {p | p.1.weights ⟨i, hi⟩ = 1} ∩ {p | p.2 ⟨i, hi⟩ ∈ C} from by
      ext ⟨w, x⟩; simp only [g, mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨a, haC, ha⟩ ↦ ?_, fun ⟨hw1, hxC⟩ ↦ ⟨x ⟨i, hi⟩, hxC, ext (fun k ↦ ?_)
        fun k h₁ h₂ ↦ ?_⟩⟩
      · have hw1 : w.weights ⟨i, hi⟩ = 1 := by
          simpa [weight_mk_of_mem hi] using (congrArg (fun z ↦ (weight i z : ℝ)) ha).symm
        have h := congrArg (coordOption · i) ha
        rw [coordOption_mk_of_mem_of_ne_zero hi (by simp [hw1]), coordOption_inl_self,
          Option.some.injEq, eq_comm] at h; exact ⟨hw1, h ▸ haC⟩
      · ext; by_cases hk : k = i
        · subst hk; simp [weight_mk_of_mem hi, hw1]
        · by_cases hks : k ∈ s.val <;> simp [weight_inl_of_ne hk, weight_mk_of_mem,
            weight_mk_of_notMem, hks, fun h ↦ simp_eq_single hi hw1 (j := ⟨k, h⟩) (by simpa)]
      · obtain rfl : k = i := by by_contra hk; exact h₁ (weight_inl_of_ne hk _)
        rw [coord_inl_self, coord_mk hi h₂]]
    exact (isClosed_eq (cont_wt ⟨i, hi⟩) continuous_const).inter (hC.preimage (cont_pt ⟨i, hi⟩))
  · exact (show g ⁻¹' (inl i '' C) = ∅ from eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, ha⟩ ↦ by
      simpa [g, weight_inl_self, weight_mk_of_notMem hi] using
        congrArg (fun z ↦ (weight i z : ℝ)) ha).symm ▸ isClosed_empty
private def satOpen (i : ι) (U : Set (X i)) : Set (IndexedTopJoin X) :=
  {z | ∃ h : weight i z ≠ 0, coord z i h ∈ U}
private lemma isOpen_satOpen {i : ι} {U : Set (X i)} (hU : IsOpen U) :
    IsOpen (satOpen (X := X) i U) := by
  rw [isOpen_iff]; intro s; let g : JFam X s.val → IndexedTopJoin X := fun p ↦ mk s p.1 p.2
  by_cases hi : i ∈ s.val
  · rw [show g ⁻¹' satOpen i U = {p | 0 < p.1.weights ⟨i, hi⟩} ∩ {p | p.2 ⟨i, hi⟩ ∈ U} from by
      ext ⟨w, x⟩; simp only [g, satOpen, mem_preimage, mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun ⟨hw, hx⟩ ↦ ⟨by simpa [weight_mk_of_mem hi] using weight_pos_iff.2 hw,
        by rwa [coord_mk hi hw] at hx⟩, fun ⟨hpos, hx⟩ ↦ ?_⟩
      have hw : weight i (mk s w x) ≠ 0 := weight_pos_iff.1 (by simpa [weight_mk_of_mem hi])
      exact ⟨hw, by simpa [coord_mk hi hw] using hx⟩]
    exact (isOpen_lt continuous_const (cont_wt ⟨i, hi⟩)).inter (hU.preimage (cont_pt ⟨i, hi⟩))
  · exact (show g ⁻¹' satOpen i U = ∅ from eq_empty_iff_forall_notMem.2 fun _ ⟨hw, _⟩ ↦
      hw (weight_mk_of_notMem hi _ _)).symm ▸ isOpen_empty
/-- The symmetric multi-factor topological join of Hausdorff (`T2Space`) spaces is Hausdorff. -/
instance instT2Space [∀ i, T2Space (X i)] : T2Space (IndexedTopJoin X) := by
  rw [t2Space_iff]; intro z₁ z₂ hz
  by_cases hw : ∃ i : ι, weight i z₁ ≠ weight i z₂
  · obtain ⟨i, hi⟩ := hw; obtain ⟨U, V, hU, hV, hmU, hmV, hd⟩ := t2_separation hi
    exact ⟨weight i ⁻¹' U, weight i ⁻¹' V, hU.preimage (weight i).continuous,
      hV.preimage (weight i).continuous, hmU, hmV, hd.preimage (weight i)⟩
  · push Not at hw; obtain ⟨i, hi⟩ : ∃ i : ι, coordOption z₁ i ≠ coordOption z₂ i := by
      by_contra hnc; push Not at hnc; exact hz (ext_weight_coordOption hw hnc)
    have h1 : weight i z₁ ≠ 0 := fun h0 ↦ hi ((coordOption_eq_none_iff.2 h0).trans
      (coordOption_eq_none_iff.2 ((hw i).symm.trans h0)).symm)
    have h2 : weight i z₂ ≠ 0 := fun h0 ↦ h1 ((hw i).trans h0)
    obtain ⟨U, V, hU, hV, hmU, hmV, hd⟩ := t2_separation (show coord z₁ i h1 ≠ coord z₂ i h2 from
      fun heq ↦ hi (by rw [coordOption_eq_some_coord h1, coordOption_eq_some_coord h2, heq]))
    exact ⟨satOpen i U, satOpen i V, isOpen_satOpen hU, isOpen_satOpen hV, ⟨h1, hmU⟩, ⟨h2, hmV⟩,
      Set.disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ Set.disjoint_left.1 hd ha hb⟩
private def mkSimp {κ : Type*} [Fintype κ] (f : κ → ℝ) (h0 : ∀ k, 0 ≤ f k)
    (hs : ∑ k, f k = 1) : StdSimplex ℝ κ :=
  { weights := Finsupp.equivFunOnFinite.symm f
    nonneg := fun k ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]; exact h0 k
    total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp [hs] }
private lemma exists_mk_of_subset {z : IndexedTopJoin X} {t : Finset ι} (ht : t.Nonempty)
    (hsub : support z ⊆ t) (hx : ∀ i ∈ t, Nonempty (X i)) :
    ∃ (w : StdSimplex ℝ t) (y : ∀ i : t, X i), mk ⟨t, ht⟩ w y = z := by
  classical refine ⟨mkSimp _ (fun i ↦ (weight i.val z).property.1) (by
      rw [Finset.univ_eq_attach, Finset.sum_attach t (fun i ↦ (weight i z : ℝ)),
        ← Finset.sum_subset hsub fun _ _ hi ↦ congrArg Subtype.val
          (not_not.1 (mem_support_iff.not.1 hi)), sum_weight_support]),
    fun i ↦ if h : weight i.val z ≠ 0 then coord z i.val h
      else Classical.choice (hx i.val i.property),
    ext (fun i ↦ Subtype.ext <| by by_cases hit : i ∈ t <;> [(rw [weight_mk_of_mem hit]; rfl);
      (rw [weight_mk_of_notMem hit]; exact (congrArg Subtype.val
        (not_not.1 (mem_support_iff.not.1 fun h ↦ hit (hsub h)))).symm)])
    fun i h₁ h₂ ↦ by rw [coord_mk (hsub (mem_support_iff.2 h₂)) h₁]; dsimp; split_ifs <;> rfl⟩
private lemma surj_neFin [Fintype ι] (ht : (neFin X).Nonempty) :
    Function.Surjective (fun p : JFam X (neFin X) ↦ mk ⟨neFin X, ht⟩ p.1 p.2) := fun z ↦
  let ⟨w, y, hy⟩ := exists_mk_of_subset ht (fun _ hi ↦ mem_neFin.2 ⟨coord z _
    (mem_support_iff.1 hi)⟩) (fun _ hi ↦ mem_neFin.1 hi); ⟨(w, y), hy⟩
/-- The symmetric multi-factor topological join of finitely many compact spaces is compact
(handling empty index types, all-empty factors, and mixed nonempty/empty factors uniformly). -/
instance compactSpace [Finite ι] [∀ i, CompactSpace (X i)] : CompactSpace (IndexedTopJoin X) := by
  classical have := Fintype.ofFinite ι
  by_cases ht : (neFin X).Nonempty
  · rw [← isCompact_univ_iff, ← (surj_neFin (X := X) ht).range_eq, ← Set.image_univ]
    exact isCompact_univ.image (continuous_mk (X := X) ⟨neFin X, ht⟩)
  · let _ := isEmpty_of_forall fun i ↦ not_nonempty_iff.1 fun hne ↦ ht ⟨i, mem_neFin.2 hne⟩
    infer_instance
end Topological

/-! ### 2. Functoriality, Homotopy Congruence, and Structural Homeomorphisms -/
private lemma cont_cast {κ : Type v} (Y : κ → Type u) [∀ k, TopologicalSpace (Y k)]
    {k₁ k₂ : κ} (h : k₁ = k₂) : Continuous (cast (congrArg Y h)) := by
  subst h; exact continuous_id
private lemma ext_raw {ι : Type w} {X : ι → Type u} {a b : JRaw X} (hw : ∀ i, iwf a i = iwf b i)
    (hc : ∀ i, icf a i = icf b i) : Quotient.mk (Setoid.ker (@inorm ι X)) a = Quotient.mk _ b :=
  Quotient.sound (Prod.ext (funext hw) (funext hc))
section Emb
variable {ι : Type w} {κ : Type v} {X : ι → Type u} {Y : κ → Type u'}
  [∀ i, TopologicalSpace (X i)] [∀ k, TopologicalSpace (Y k)]
private def embEqv (e : ι → κ) (he : Function.Injective e) (s : Finset ι) :
    s ≃ (s.map ⟨e, he⟩ : Finset κ) where
  toFun i := ⟨e i.val, Finset.mem_map_of_mem ⟨e, he⟩ i.property⟩
  invFun j := ⟨(Finset.mem_map.1 j.property).choose, (Finset.mem_map.1 j.property).choose_spec.1⟩
  left_inv i :=
    Subtype.ext <| he (Finset.mem_map.1 (Finset.mem_map_of_mem ⟨e, he⟩ i.property)).choose_spec.2
  right_inv j := Subtype.ext (Finset.mem_map.1 j.property).choose_spec.2
private def embSum (e : ι → κ) (he : Function.Injective e) (f : ∀ i, C(X i, Y (e i)))
    (s : NFin ι) : C(JFam X s.val, IndexedTopJoin Y) :=
  let es := embEqv e he s.val
  ⟨fun p ↦ mk ⟨s.val.map ⟨e, he⟩, Finset.map_nonempty.2 s.property⟩ (p.1.map es)
      (fun j ↦ cast (congrArg Y (congrArg Subtype.val (es.apply_symm_apply j)))
        (f (es.symm j).val (p.2 (es.symm j)))),
    (continuous_mk (X := Y) ⟨s.val.map ⟨e, he⟩, Finset.map_nonempty.2 s.property⟩).comp
      (((StdSimplex.continuous_map (R := ℝ) (es : s.val → _)).comp continuous_fst).prodMk
        (continuous_pi fun j ↦ (cont_cast Y (congrArg Subtype.val (es.apply_symm_apply j))).comp
          ((f (es.symm j).val).continuous.comp
            ((continuous_apply (es.symm j)).comp continuous_snd))))⟩
private lemma w_embS {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    (s : NFin ι) (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) (i : ι) :
    weight (e i) (embSum e he f s (w, x)) = weight i (mk s w x) := by
  by_cases hi : i ∈ s.val <;> dsimp [embSum]
  · ext; rw [weight_mk_of_mem (Finset.mem_map_of_mem ⟨e, he⟩ hi), weight_mk_of_mem hi]
    exact Finsupp.mapDomain_apply_of_injective (embEqv e he s.val).injective _ ⟨i, hi⟩
  · rw [weight_mk_of_notMem (by simp [hi]), weight_mk_of_notMem hi]
private lemma w_embS_nm {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    {s : NFin ι} {w : StdSimplex ℝ s.val} {x : ∀ i : s.val, X i} {k : κ}
    (hk : k ∉ Set.range e) : weight k (embSum e he f s (w, x)) = 0 :=
  weight_mk_of_notMem (X := Y) (fun h ↦ let ⟨i, _, hi⟩ := Finset.mem_map.1 h; hk ⟨i, hi⟩) _ _
private lemma co_embS {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    (s : NFin ι) (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) (i : ι) :
    coordOption (embSum e he f s (w, x)) (e i) = (coordOption (mk s w x) i).map (f i) := by
  by_cases hi : i ∈ s.val
  · have hw := w_embS (e := e) (he := he) (f := f) s w x i
    by_cases hw0 : weight i (mk s w x) = 0
    · simp [coordOption_eq_none_iff.2 hw0, coordOption_eq_none_iff.2 (hw.trans hw0)]
    have hw2 : weight (e i) (embSum e he f s (w, x)) ≠ 0 := hw.symm ▸ hw0
    rw [coordOption_eq_some_coord hw2, coordOption_eq_some_coord hw0, Option.map_some]; congr 1
    dsimp [embSum]; rw [coord_mk (X := Y) (by simp [hi]) hw2, coord_mk hi hw0]
    have key : ∀ k : s.val, k = ⟨i, hi⟩ → f k.val ((w, x).2 k) ≍ f i (x ⟨i, hi⟩) :=
      fun k h ↦ by subst h; rfl
    exact eq_of_heq ((cast_heq _ _).trans (key _ ((embEqv e he s.val).symm_apply_apply ⟨i, hi⟩)))
  · dsimp [embSum]; rw [coordOption_mk_of_notMem (by simp [hi]), coordOption_mk_of_notMem hi]; rfl
private def embMap (e : ι → κ) (he : Function.Injective e) (f : ∀ i, C(X i, Y (e i))) :
    C(IndexedTopJoin X, IndexedTopJoin Y) :=
  desc (embSum e he f) fun _ _ _ _ _ _ h ↦ ext_weight_coordOption
    (fun k ↦ by obtain ⟨i, rfl⟩ | hk := em (∃ i, e i = k) <;>
      [rw [w_embS, w_embS, h]; simp [w_embS_nm hk]])
    (fun k ↦ by obtain ⟨i, rfl⟩ | hk := em (∃ i, e i = k) <;>
      [rw [co_embS, co_embS, h]; simp [coordOption_eq_none_iff.2 (w_embS_nm hk)]])
private lemma w_emb {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    (z : IndexedTopJoin X) (i : ι) : weight (e i) (embMap e he f z) = weight i z :=
  z.ind fun s w x ↦ w_embS s w x i
private lemma w_emb_nm {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    {z : IndexedTopJoin X} {k : κ} (hk : k ∉ Set.range e) :
    weight k (embMap e he f z) = 0 := z.ind fun _ _ _ ↦ w_embS_nm hk
private lemma co_emb {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))} (z) (i) :
    coordOption (embMap e he f z) (e i) = (coordOption z i).map (f i) :=
  z.ind fun _ _ _ ↦ co_embS ..
private lemma co_emb_nm {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    {z : IndexedTopJoin X} {k : κ} (hk : k ∉ Set.range e) :
    coordOption (embMap e he f z) k = none := coordOption_eq_none_iff.2 (w_emb_nm hk)
private lemma emb_inl {e : ι → κ} {he : Function.Injective e} {f : ∀ i, C(X i, Y (e i))}
    (i : ι) (x : X i) : embMap e he f (inl i x) = inl (e i) (f i x) := by
  refine ext_weight_coordOption (fun k ↦ ?_) fun k ↦ ?_ <;>
    obtain ⟨j, rfl⟩ | hk := em (∃ j, e j = k)
  · rw [w_emb]; by_cases hj : j = i <;> simp [hj, he.eq_iff]
  · rw [w_emb_nm hk, weight_inl_of_ne (fun h ↦ hk ⟨i, h.symm⟩)]
  · rw [co_emb]; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, he.ne]
  · rw [co_emb_nm hk, coordOption_inl_of_ne (fun h ↦ hk ⟨i, h.symm⟩)]
private lemma emb_inj {e : ι → κ} (he : Function.Injective e) {f : ∀ i, C(X i, Y (e i))}
    (hf : ∀ i, Function.Injective (f i)) : Function.Injective (embMap e he f) := fun _ _ h ↦
  ext_weight_coordOption (fun i ↦ by simpa only [w_emb] using congrArg (weight (e i)) h) fun i ↦
    Option.map_injective (hf i) (by simpa only [co_emb] using congrArg (coordOption · (e i)) h)
private abbrev embId {ι : Type w} {κ : Type v} {Y : κ → Type u} [∀ k, TopologicalSpace (Y k)]
    (e : ι → κ) (he : Function.Injective e) :
    C(IndexedTopJoin (fun i ↦ Y (e i)), IndexedTopJoin Y) :=
  embMap e he (fun i ↦ ContinuousMap.id (Y (e i)))
end Emb
section Map
variable {ι : Type w} {X : ι → Type u} {Y : ι → Type v}
  [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
/-- Functorial action of `IndexedTopJoin` on fiberwise continuous maps `f : ∀ i, C(X i, Y i)`. -/
def map (f : ∀ i : ι, C(X i, Y i)) : C(IndexedTopJoin X, IndexedTopJoin Y) :=
  desc (fun s ↦ ⟨fun p ↦ mk s p.1 (fun i ↦ f i.val (p.2 i)), (continuous_mk s).comp
      (continuous_fst.prodMk (continuous_pi fun i ↦ (f i.val).continuous.comp (cont_pt i)))⟩)
    (fun _ _ _ _ _ _ h ↦ ext_raw (fun i ↦ congrFun (congrArg Prod.fst (Quotient.exact h)) i)
      fun i ↦ by
        simp_rw [icf_map (fun j ↦ ⇑(f j))]
        exact congrArg (Option.map _) (congrFun (congrArg Prod.snd (Quotient.exact h)) i))
@[simp, grind =] theorem map_mk (f : ∀ i : ι, C(X i, Y i)) (s : {s : Finset ι // s.Nonempty})
    (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) :
    map f (mk s w x) = mk s w (fun i ↦ f i.val (x i)) := by rfl
@[simp, grind =] theorem weight_map (f : ∀ i : ι, C(X i, Y i)) (i : ι) (z : IndexedTopJoin X) :
    weight i (map f z) = weight i z := z.ind fun s w x ↦ by
  by_cases hi : i ∈ s.val <;> [ext; skip] <;> simp [weight_mk_of_mem, weight_mk_of_notMem, hi]
@[simp, grind =] theorem coordOption_map (f : ∀ i : ι, C(X i, Y i)) (i : ι)
    (z : IndexedTopJoin X) : coordOption (map f z) i = (coordOption z i).map (f i) :=
  z.ind fun s w x ↦ icf_map (fun j ↦ ⇑(f j)) s w x i
@[simp, grind =] theorem coord_map (f : ∀ i : ι, C(X i, Y i)) (i : ι) (z : IndexedTopJoin X)
    (h : weight i (map f z) ≠ 0) :
    coord (map f z) i h = f i (coord z i (by simpa [weight_map] using h)) := Option.some.inj <| by
  rw [← coordOption_eq_some_coord h, coordOption_map,
    coordOption_eq_some_coord (by simpa [weight_map] using h)]; rfl
@[simp, grind =] theorem map_inl (f : ∀ i : ι, C(X i, Y i)) (i : ι) (x : X i) :
    map f (inl i x) = inl i (f i x) := by
  refine ext_weight_coordOption (fun j ↦ ?_) (fun j ↦ ?_) <;>
    by_cases hj : j = i <;> [subst hj; skip; subst hj; skip] <;> simp [*]
@[simp, grind =] theorem map_id :
    map (fun i : ι ↦ ContinuousMap.id (X i)) = ContinuousMap.id (IndexedTopJoin X) :=
  ContinuousMap.ext fun _ ↦ ext_weight_coordOption (fun _ ↦ by simp) (fun _ ↦ by simp)
theorem map_comp {Z : ι → Type u'} [∀ i, TopologicalSpace (Z i)]
    (g : ∀ i, C(Y i, Z i)) (f : ∀ i, C(X i, Y i)) :
    map (fun i ↦ (g i).comp (f i)) = (map g).comp (map f) := ContinuousMap.ext fun _ ↦
  ext_weight_coordOption (fun _ ↦ by simp) (fun _ ↦ by simp [Option.map_map])
/-- If every fiberwise map `f i` is injective, then `IndexedTopJoin.map f` is injective. -/
theorem map_injective {f : ∀ i : ι, C(X i, Y i)} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (map f) := fun _ _ h ↦ ext_weight_coordOption
  (fun i ↦ by simpa [weight_map] using congrArg (weight i) h) (fun i ↦ Option.map_injective
    (hf i) (by simpa [coordOption_map] using congrArg (coordOption · i) h))
/-- For finitely many compact domains and Hausdorff codomains, `IndexedTopJoin.map f` is a
closed embedding whenever each `f i` is injective. -/
theorem isClosedEmbedding_map [Finite ι] [∀ i, CompactSpace (X i)] [∀ i, T2Space (Y i)]
    {f : ∀ i : ι, C(X i, Y i)} (hf : ∀ i, Function.Injective (f i)) : IsClosedEmbedding (map f) :=
  (map f).continuous.isClosedEmbedding (map_injective hf)
/-- Congruence homeomorphism `IndexedTopJoin X ≃ₜ IndexedTopJoin Y` via `e i : X i ≃ₜ Y i`. -/
def congrHomeomorph (e : ∀ i : ι, X i ≃ₜ Y i) : IndexedTopJoin X ≃ₜ IndexedTopJoin Y where
  toFun := map (fun i ↦ (e i).toContinuousMap)
  invFun := map (fun i ↦ (e i).symm.toContinuousMap)
  left_inv _ := ext_weight_coordOption (fun _ ↦ by simp) (fun _ ↦ by simp [Option.map_map])
  right_inv _ := ext_weight_coordOption (fun _ ↦ by simp) (fun _ ↦ by simp [Option.map_map])
  continuous_toFun := (map _).continuous; continuous_invFun := (map _).continuous
theorem congrHomeomorph_apply (e : ∀ i : ι, X i ≃ₜ Y i) (z : IndexedTopJoin X) :
    congrHomeomorph e z = map (fun i ↦ (e i).toContinuousMap) z := by rfl
@[simp, grind =] theorem congrHomeomorph_inl (e : ∀ i : ι, X i ≃ₜ Y i) (i : ι) (x : X i) :
    congrHomeomorph e (inl i x) = inl i (e i x) := by simp [congrHomeomorph_apply]
@[simp, grind =] theorem congrHomeomorph_symm (e : ∀ i : ι, X i ≃ₜ Y i) :
    (congrHomeomorph e).symm = congrHomeomorph (fun i ↦ (e i).symm) := by rfl
/-- Functorial action of `IndexedTopJoin` on fiberwise homotopies `H : ∀ i, (f₀ i).Homotopy
(f₁ i)`. -/
def homotopyCongr {f₀ f₁ : ∀ i : ι, C(X i, Y i)} (H : ∀ i, (f₀ i).Homotopy (f₁ i)) :
    (map f₀).Homotopy (map f₁) :=
  let q : C(JRaw X, IndexedTopJoin X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hg : Continuous (fun p : Σ s : NFin ι, JFam X s.val × I ↦
      mk p.1 p.2.1.1 (fun i ↦ H i.val (p.2.2, p.2.1.2 i))) := continuous_sigma fun s ↦
    (continuous_mk s).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦
      (H i.val).continuous.comp (continuous_snd.prodMk ((cont_pt i).comp continuous_fst))))
  isQuotientMap_quot_mk.liftHomotopy (f₀ := (map f₀).comp q) (f₁ := (map f₁).comp q)
    { toContinuousMap := ⟨_, hg.comp
        ((Homeomorph.prodComm I (JRaw X)).trans Homeomorph.sigmaProdDistrib).continuous⟩
      map_zero_left := fun ⟨s, w, x⟩ ↦
        show mk s w (fun i ↦ H i.val (0, x i)) = map f₀ (mk s w x) by simp
      map_one_left := fun ⟨s, w, x⟩ ↦
        show mk s w (fun i ↦ H i.val (1, x i)) = map f₁ (mk s w x) by simp }
    (fun s ⟨s₁, w₁, x₁⟩ ⟨s₂, w₂, x₂⟩ hab ↦ ext_raw (fun i ↦ congrFun (congrArg Prod.fst
      (Quotient.exact hab)) i) fun i ↦ by
      change icf ⟨s₁, w₁, fun j ↦ H j.val (s, x₁ j)⟩ i = icf ⟨s₂, w₂, fun j ↦ H j.val (s, x₂ j)⟩ i
      simp_rw [icf_map (fun j x ↦ H j (s, x))]
      exact congrArg (Option.map _) (congrFun (congrArg Prod.snd (Quotient.exact hab)) i))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp, grind =] theorem homotopyCongr_mk {f₀ f₁ : ∀ i : ι, C(X i, Y i)}
    (H : ∀ i, (f₀ i).Homotopy (f₁ i)) (t : I) (s : {s : Finset ι // s.Nonempty})
    (w : StdSimplex ℝ s.val) (x : ∀ i : s.val, X i) :
    homotopyCongr H (t, mk s w x) = mk s w (fun i ↦ H i.val (t, x i)) :=
  isQuotientMap_quot_mk.liftHomotopy_apply _ _ _ _ t (⟨s, w, x⟩ : JRaw X)
@[simp, grind =] theorem homotopyCongr_inl {f₀ f₁ : ∀ i : ι, C(X i, Y i)}
    (H : ∀ i, (f₀ i).Homotopy (f₁ i)) (t : I) (i : ι) (x : X i) :
    homotopyCongr H (t, inl i x) = inl i (H i (t, x)) := by
  rw [inl_def]; dsimp; rw [homotopyCongr_mk]
  refine ext_weight_coordOption (fun j ↦ ?_) (fun j ↦ ?_) <;> by_cases hj : j = i
  · subst hj; ext; simp
  · rw [weight_inl_of_ne hj, weight_mk_of_notMem (by simp [hj])]
  · subst hj; rw [coordOption_inl_self, coordOption_mk_of_mem_of_ne_zero (by simp) (by simp)]
  · rw [coordOption_inl_of_ne hj, coordOption_mk_of_notMem (by simp [hj])]
/-- Homotopy equivalence congruence `IndexedTopJoin X ≃ₕ IndexedTopJoin Y` via
`e : ∀ i, X i ≃ₕ Y i`. -/
def homotopyEquivCongr (e : ∀ i : ι, X i ≃ₕ Y i) : IndexedTopJoin X ≃ₕ IndexedTopJoin Y where
  toFun := map (fun i ↦ (e i).toFun); invFun := map (fun i ↦ (e i).invFun)
  left_inv := ⟨by rw [← map_comp, ← map_id]; exact homotopyCongr fun i ↦ (e i).left_inv.some⟩
  right_inv := ⟨by rw [← map_comp, ← map_id]; exact homotopyCongr fun i ↦ (e i).right_inv.some⟩
@[simp, grind =] theorem homotopyEquivCongr_apply (e : ∀ i : ι, X i ≃ₕ Y i)
    (z : IndexedTopJoin X) : homotopyEquivCongr e z = map (fun i ↦ (e i).toFun) z := by rfl
@[simp, grind =] theorem homotopyEquivCongr_symm (e : ∀ i : ι, X i ≃ₕ Y i) :
    (homotopyEquivCongr e).symm = homotopyEquivCongr (fun i ↦ (e i).symm) := by rfl
end Map
private lemma w_cast {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    {i j : ι} (h : i = j) (z : IndexedTopJoin X) : weight i z = weight j z := by subst h; rfl
private lemma co_cast {ι : Type w} {X : ι → Type u} {i j : ι} (h : i = j) (z : IndexedTopJoin X) :
    coordOption z j = (coordOption z i).map (cast (congrArg X h)) := by
  subst h; cases coordOption z i <;> rfl
section Equiv
variable {ι : Type w} {κ : Type v} {Y : κ → Type u} [∀ k, TopologicalSpace (Y k)]
/-- Reindexing homeomorphism `IndexedTopJoin (fun i ↦ Y (e i)) ≃ₜ IndexedTopJoin Y` via `e`. -/
def equivHomeomorph (e : ι ≃ κ) : IndexedTopJoin (fun i ↦ Y (e i)) ≃ₜ IndexedTopJoin Y :=
  let toF := embId e e.injective; let invF := embMap e.symm e.symm.injective fun k ↦
    ⟨cast (congrArg Y (e.apply_symm_apply k).symm), cont_cast Y (e.apply_symm_apply k).symm⟩
  { toFun := toF, invFun := invF,
    continuous_toFun := toF.continuous_toFun, continuous_invFun := invF.continuous_toFun
    left_inv z := ext_weight_coordOption
      (fun i ↦ by rw [← w_cast (e.symm_apply_apply i) _]; dsimp [invF, toF]; rw [w_emb, w_emb])
      (fun i ↦ by rw [co_cast (e.symm_apply_apply i) _]; dsimp [invF, toF]
                  rw [co_emb, co_emb, Option.map_map]; cases coordOption z i <;> simp [cast_cast])
    right_inv z := ext_weight_coordOption
      (fun k ↦ by rw [← w_cast (e.apply_symm_apply k) _]; dsimp [toF, invF]; rw [w_emb, w_emb])
      (fun k ↦ by rw [co_cast (e.apply_symm_apply k) _]; dsimp [toF, invF]; rw [co_emb, co_emb]
                  rw [Option.map_map]; cases coordOption z k <;> simp [cast_cast]) }
@[simp, grind =] theorem weight_equivHomeomorph (e : ι ≃ κ)
    (z : IndexedTopJoin (fun i ↦ Y (e i))) (i : ι) :
    weight (e i) (equivHomeomorph e z) = weight i z := w_emb z i
@[simp, grind =] theorem coordOption_equivHomeomorph (e : ι ≃ κ)
    (z : IndexedTopJoin (fun i ↦ Y (e i))) (i : ι) :
    coordOption (equivHomeomorph e z) (e i) = coordOption z i := by
  dsimp [equivHomeomorph]; simpa using co_emb (e := e) (f := fun _ ↦ ContinuousMap.id _) z i
@[simp, grind =] theorem equivHomeomorph_inl (e : ι ≃ κ) (i : ι) (x : Y (e i)) :
    equivHomeomorph e (inl i x) = inl (e i) x := by
  dsimp [equivHomeomorph]; exact emb_inl (X := fun j ↦ Y (e j)) (Y := Y) (e := e) i x
end Equiv
section EquivCongr
variable {ι : Type w} {κ : Type v} {X : ι → Type u} {Y : κ → Type u'}
  [∀ i, TopologicalSpace (X i)] [∀ k, TopologicalSpace (Y k)]
/-- Transport homeomorphism along `e : ι ≃ κ` and fiberwise homeomorphisms `X i ≃ₜ Y (e i)`. -/
def equivCongrHomeomorph (e : ι ≃ κ) (h : ∀ i, X i ≃ₜ Y (e i)) :
    IndexedTopJoin X ≃ₜ IndexedTopJoin Y := (congrHomeomorph h).trans (equivHomeomorph e)
@[simp, grind =] theorem weight_equivCongrHomeomorph (e : ι ≃ κ) (h : ∀ i, X i ≃ₜ Y (e i))
    (z : IndexedTopJoin X) (i : ι) :
    weight (e i) (equivCongrHomeomorph e h z) = weight i z := by
  simp [equivCongrHomeomorph, congrHomeomorph_apply]
@[simp, grind =] theorem coordOption_equivCongrHomeomorph (e : ι ≃ κ) (h : ∀ i, X i ≃ₜ Y (e i))
    (z : IndexedTopJoin X) (i : ι) :
    coordOption (equivCongrHomeomorph e h z) (e i) = (coordOption z i).map (h i) := by
  simp [equivCongrHomeomorph, congrHomeomorph_apply]
@[simp, grind =] theorem equivCongrHomeomorph_inl (e : ι ≃ κ) (h : ∀ i, X i ≃ₜ Y (e i))
    (i : ι) (x : X i) : equivCongrHomeomorph e h (inl i x) = inl (e i) (h i x) := by
  simp [equivCongrHomeomorph]
end EquivCongr
section Unique
variable {ι : Type w} [Unique ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
/-- Over a `[Unique ι]` index type, `IndexedTopJoin X ≃ₜ X default`. -/
def uniqueHomeomorph : IndexedTopJoin X ≃ₜ X default :=
  let hmem (s : NFin ι) : default ∈ s.val :=
    Unique.eq_default s.property.choose ▸ s.property.choose_spec
  let hw1 (s : NFin ι) (w : StdSimplex ℝ s.val) : w.weights ⟨default, hmem s⟩ = 1 :=
    StdSimplex.weights_apply_eq_one (R := ℝ) (X := s.val) _ _
  let toF : C(IndexedTopJoin X, X default) :=
    desc (fun s ↦ ⟨fun p ↦ p.2 ⟨default, hmem s⟩, cont_pt _⟩) fun s₁ s₂ _ _ _ _ h ↦
      Option.some.inj <| by
        simpa [coordOption_mk_of_mem_of_ne_zero (hmem s₁) (by simp [hw1]),
          coordOption_mk_of_mem_of_ne_zero (hmem s₂) (by simp [hw1])] using
            congrArg (coordOption · default) h
  { toFun := toF, invFun := inl default, right_inv _ := by rw [inl_def]; rfl
    left_inv z := z.ind fun s _ _ ↦ ext_weight_coordOption
      (fun i ↦ by rw [Unique.eq_default i]; ext; simp [weight_mk_of_mem (hmem s), hw1])
      (fun i ↦ by rw [Unique.eq_default i]; simp [hw1, hmem s]; rfl)
    continuous_toFun := toF.continuous, continuous_invFun := (inl default).continuous }
@[simp, grind =] theorem uniqueHomeomorph_inl (x : X default) :
    uniqueHomeomorph (inl default x : IndexedTopJoin X) = x := uniqueHomeomorph.right_inv x
@[simp, grind =] theorem uniqueHomeomorph_symm_apply (x : X default) :
    (uniqueHomeomorph (X := X)).symm x = inl default x := by rfl
end Unique
private abbrev J₁ {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*) := IndexedTopJoin (fun i ↦ X (.inl i))
private abbrev J₂ {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*) := IndexedTopJoin (fun j ↦ X (.inr j))
section Restrict
variable {ι' ι : Type w} {X : ι → Type u} [∀ k, TopologicalSpace (X k)] (e : ι' → ι)
private lemma co_ite_mul (i : ι') {z' : IndexedTopJoin (fun a ↦ X (e a))}
    {z : IndexedTopJoin X} {c : ℝ} (hw : (weight (e i) z : ℝ) = c * (weight i z' : ℝ))
    (hc : ∀ (h' : weight i z' ≠ 0) (h : weight (e i) z ≠ 0), coord z (e i) h = coord z' i h') :
    coordOption z (e i) = if c = 0 then none else coordOption z' i := by
  by_cases hc0 : c = 0
  · simp [hc0, coordOption_eq_none_iff, Subtype.ext_iff, hw]
  simp only [hc0, ↓reduceIte]; by_cases h' : weight i z' = 0
  · rw [coordOption_eq_none_iff.2 h', coordOption_eq_none_iff.2 (Subtype.ext (by simp [hw, h']))]
  have h0 : weight (e i) z ≠ 0 := fun h ↦
    mul_ne_zero hc0 (Subtype.coe_ne_coe.mpr h') (by rw [← hw, h]; rfl)
  rw [coordOption_eq_some_coord h0, coordOption_eq_some_coord h', hc h' h0]
variable [Fintype ι']
private def restEmb (z : IndexedTopJoin X) (hs : ∑ i : ι', (weight (e i) z : ℝ) ≠ 0) :
    IndexedTopJoin (fun i ↦ X (e i)) := by
  classical let s := Finset.univ.filter fun i : ι' ↦ weight (e i) z ≠ 0
  have hne : s.Nonempty := by_contra fun h ↦ hs <| Finset.sum_eq_zero fun i _ ↦
    congrArg Subtype.val (not_not.1 fun hn ↦ h ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hn⟩⟩)
  let d := ∑ i : ι', (weight (e i) z : ℝ)
  have hsub : ∑ i ∈ s, (weight (e i) z : ℝ) = d := Finset.sum_subset (Finset.subset_univ s)
    fun i _ hi ↦ congrArg Subtype.val (not_not.1 fun hn ↦ hi (Finset.mem_filter.2 ⟨by simp, hn⟩))
  exact mk ⟨s, hne⟩ (mkSimp _ (fun i ↦ mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun j _ ↦
    (weight (e j) z).property.1)) (weight (e i.val) z).property.1) (by
      rw [Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ d⁻¹ * (weight (e i) z : ℝ)),
        ← Finset.mul_sum, hsub, inv_mul_cancel₀ hs]))
    fun i ↦ coord z (e i.val) (Finset.mem_filter.1 i.property).2
private lemma w_rest (z : IndexedTopJoin X) (hs : ∑ i : ι', (weight (e i) z : ℝ) ≠ 0) (i : ι') :
    (weight i (restEmb e z hs) : ℝ) = (∑ j, (weight (e j) z : ℝ))⁻¹ * (weight (e i) z : ℝ) := by
  classical dsimp [restEmb]; by_cases hi : weight (e i) z = 0 <;> simp [hi, mkSimp]
private lemma co_rest (z : IndexedTopJoin X) (hs : ∑ i : ι', (weight (e i) z : ℝ) ≠ 0) (i : ι') :
    coordOption (restEmb e z hs) i = coordOption z (e i) := by
  by_cases hi : weight (e i) z = 0
  · rw [coordOption_eq_none_iff.2 (Subtype.ext (by rw [w_rest]; simp [hi])),
      coordOption_eq_none_iff.2 hi]
  · have hwne : weight i (restEmb e z hs) ≠ 0 := fun h0 ↦ mul_ne_zero (inv_ne_zero hs)
      (Subtype.coe_ne_coe.2 hi) ((w_rest e z hs i).symm.trans (congrArg _ h0))
    classical rw [coordOption_eq_some_coord hwne, coordOption_eq_some_coord hi]; congr 1
    exact coord_mk (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hwne
private lemma emb_rest_id (he : Function.Injective e) (z : IndexedTopJoin X)
    (hz0 : ∀ k ∉ Set.range e, weight k z = 0) (hs1 : ∑ i : ι', (weight (e i) z : ℝ) = 1) :
    embId e he (restEmb e z (by simp [hs1])) = z :=
  ext_weight_coordOption (fun k ↦ by obtain ⟨i, rfl⟩ | hk := em (∃ i, e i = k) <;>
      [(ext; rw [w_emb, w_rest, hs1]; simp); rw [w_emb_nm hk, hz0 k hk]])
    fun k ↦ by obtain ⟨i, rfl⟩ | hk := em (∃ i, e i = k) <;>
      [(rw [co_emb, co_rest]; simp); rw [co_emb_nm hk, coordOption_eq_none_iff.2 (hz0 k hk)]]
private def embEmptyHomeo [Finite ι] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
    (he : Function.Injective e) (hc : ∀ k ∉ Set.range e, IsEmpty (X k)) :
    IndexedTopJoin (fun i ↦ X (e i)) ≃ₜ IndexedTopJoin X :=
  (embId (Y := X) e he).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨emb_inj he fun _ ↦ Function.injective_id, fun z ↦ by
      classical let _ := Fintype.ofFinite ι
      have hz0 : ∀ k ∉ Set.range e, weight k z = 0 :=
        fun k hk ↦ by_contra fun hw ↦ (hc k hk).false (coord z k hw)
      have hs1 : ∑ i : ι', (weight (e i) z : ℝ) = 1 := by
        simpa [Finset.sum_map] using (Finset.sum_subset
          (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)) fun k _ hk ↦ congrArg Subtype.val
          (hz0 k fun ⟨i, hi⟩ ↦ hk (Finset.mem_map.2 ⟨i, by simp, hi⟩))).trans (sum_weight z)
      exact ⟨restEmb e z (by simp [hs1]), emb_rest_id e he z hz0 hs1⟩⟩)
end Restrict
private def dsEqv {ι₁ ι₂} (t₁ : Finset ι₁) (t₂ : Finset ι₂) : t₁.disjSum t₂ ≃ t₁ ⊕ t₂ where
  toFun | ⟨.inl i, hk⟩ => .inl ⟨i, Finset.inl_mem_disjSum.1 hk⟩
        | ⟨.inr j, hk⟩ => .inr ⟨j, Finset.inr_mem_disjSum.1 hk⟩
  invFun := Sum.elim (fun i ↦ ⟨.inl i.val, Finset.inl_mem_disjSum.2 i.property⟩)
    (fun j ↦ ⟨.inr j.val, Finset.inr_mem_disjSum.2 j.property⟩)
  left_inv := fun ⟨k, _⟩ ↦ by cases k <;> rfl
  right_inv k := by cases k <;> rfl
private def sjSimp {ι₁ ι₂ : Type w} (t₁ : Finset ι₁) (t₂ : Finset ι₂) (s : I)
    (w₁ : StdSimplex ℝ t₁) (w₂ : StdSimplex ℝ t₂) : StdSimplex ℝ (t₁.disjSum t₂) :=
  let g := Sum.elim (fun i ↦ (1 - (s : ℝ)) * w₁.weights i) (fun j ↦ (s : ℝ) * w₂.weights j)
  mkSimp (g ∘ dsEqv t₁ t₂) (fun ⟨k, _⟩ ↦ by cases k <;> simp [g, dsEqv, mul_nonneg, sub_nonneg,
    s.property.1, s.property.2, w₁.weights_nonneg, w₂.weights_nonneg]) (by
    change ∑ k, g (dsEqv t₁ t₂ k) = 1
    rw [Fintype.sum_equiv (dsEqv t₁ t₂) _ g (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      w₁.total_of_fintype, w₂.total_of_fintype]; ring)
private lemma cont_sj {ι₁ ι₂ : Type w} (t₁ : Finset ι₁) (t₂ : Finset ι₂) :
    Continuous fun p : I × StdSimplex ℝ t₁ × StdSimplex ℝ t₂ ↦ sjSimp t₁ t₂ p.1 p.2.1 p.2.2 := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (t₁.disjSum t₂)).continuous_iff]
  refine continuous_pi fun ⟨k, hk⟩ ↦ match k, hk with
    | .inl i, hk => (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply (R := ℝ) (M := t₁)
        ⟨i, Finset.inl_mem_disjSum.1 hk⟩).comp (continuous_fst.comp continuous_snd))
    | .inr j, hk => (continuous_subtypeVal.comp continuous_fst).mul
      ((StdSimplex.continuous_weights_apply (R := ℝ) (M := t₂)
        ⟨j, Finset.inr_mem_disjSum.1 hk⟩).comp (continuous_snd.comp continuous_snd))
private abbrev TJProps {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u} [∀ k, TopologicalSpace (X k)]
    (f : TopJoin (J₁ X) (J₂ X) → IndexedTopJoin X) : Prop :=
  (∀ z₁, f (TopJoin.inl z₁) = embId Sum.inl Sum.inl_injective z₁) ∧
  (∀ z₂, f (TopJoin.inr z₂) = embId Sum.inr Sum.inr_injective z₂) ∧ ∀ s z₁ z₂,
  (∀ i, (weight (.inl i) (f (TopJoin.seg s z₁ z₂)) : ℝ) = (1 - (s : ℝ)) * (weight i z₁ : ℝ)) ∧
  (∀ j, (weight (.inr j) (f (TopJoin.seg s z₁ z₂)) : ℝ) = (s : ℝ) * (weight j z₂ : ℝ)) ∧
  (∀ i, coordOption (f (TopJoin.seg s z₁ z₂)) (.inl i) =
    if (1 - (s : ℝ)) = 0 then none else coordOption z₁ i) ∧
  (∀ j, coordOption (f (TopJoin.seg s z₁ z₂)) (.inr j) =
    if (s : ℝ) = 0 then none else coordOption z₂ j)
private def tjSumNe {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u} [∀ k, TopologicalSpace (X k)]
    [Fintype ι₁] [Fintype ι₂] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
    (hL : Nonempty (J₁ X)) (hR : Nonempty (J₂ X)) :
    { e : TopJoin (J₁ X) (J₂ X) ≃ₜ IndexedTopJoin X // TJProps e } := by
  classical have : CompactSpace (TopJoin (J₁ X) (J₂ X)) := TopJoin.compactSpace
  let eL := embId (Y := X) Sum.inl Sum.inl_injective
  let eR := embId (Y := X) Sum.inr Sum.inr_injective
  let t₁ := neFin (fun i ↦ X (.inl i)); let t₂ := neFin (fun j ↦ X (.inr j))
  have ht₁ : t₁.Nonempty := let ⟨i, hi⟩ := nonempty_iff.1 hL; ⟨i, mem_neFin.2 hi⟩
  have ht₂ : t₂.Nonempty := let ⟨j, hj⟩ := nonempty_iff.1 hR; ⟨j, mem_neFin.2 hj⟩
  let t : NFin (ι₁ ⊕ ι₂) := ⟨t₁.disjSum t₂, ⟨.inl ht₁.choose, by simp [ht₁.choose_spec]⟩⟩
  let D₁ := JFam (fun i ↦ X (.inl i)) t₁; let D₂ := JFam (fun j ↦ X (.inr j)) t₂
  let q₁ : D₁ → J₁ X := fun p ↦ mk ⟨t₁, ht₁⟩ p.1 p.2
  let q₂ : D₂ → J₂ X := fun p ↦ mk ⟨t₂, ht₂⟩ p.1 p.2
  have hq₁ : Function.Surjective q₁ := surj_neFin ht₁
  have hq₂ : Function.Surjective q₂ := surj_neFin ht₂
  have hcL : Continuous (fun p : I × D₁ × D₂ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hcR : Continuous (fun p : I × D₁ × D₂ ↦ p.2.2) := continuous_snd.comp continuous_snd
  let Q : C(I × D₁ × D₂, I × J₁ X × J₂ X) := ⟨fun p ↦ (p.1, q₁ p.2.1, q₂ p.2.2),
    continuous_fst.prodMk (((continuous_mk _).comp hcL).prodMk ((continuous_mk _).comp hcR))⟩
  have hQ : IsQuotientMap Q := .of_surjective_continuous (fun ⟨s, z₁, z₂⟩ ↦
    let ⟨p₁, hp₁⟩ := hq₁ z₁; let ⟨p₂, hp₂⟩ := hq₂ z₂
    ⟨(s, p₁, p₂), Prod.ext rfl (Prod.ext hp₁ hp₂)⟩) Q.continuous
  let rawSeg : C(I × D₁ × D₂, IndexedTopJoin X) :=
    ⟨fun ⟨s, p₁, p₂⟩ ↦ mk t (sjSimp t₁ t₂ s p₁.1 p₂.1) fun ⟨k, hk⟩ ↦ match k with
        | .inl i => p₁.2 ⟨i, Finset.inl_mem_disjSum.1 hk⟩
        | .inr j => p₂.2 ⟨j, Finset.inr_mem_disjSum.1 hk⟩,
      (continuous_mk t).comp (((cont_sj t₁ t₂).comp (continuous_fst.prodMk ((continuous_fst.comp
        hcL).prodMk (continuous_fst.comp hcR)))).prodMk (continuous_pi fun ⟨k, _⟩ ↦ match k with
        | .inl _ => (continuous_apply _).comp (continuous_snd.comp hcL)
        | .inr _ => (continuous_apply _).comp (continuous_snd.comp hcR)))⟩
  have hw_inl (s p₁ p₂ i) : (weight (.inl i) (rawSeg (s, p₁, p₂)) : ℝ) =
      (1 - (s : ℝ)) * (weight i (q₁ p₁) : ℝ) := by
    by_cases hi : i ∈ t₁ <;> dsimp [rawSeg, q₁] <;> [rw [weight_mk_of_mem
      (Finset.inl_mem_disjSum.2 hi), weight_mk_of_mem hi]; rw [weight_mk_of_notMem
      (Finset.inl_mem_disjSum.not.2 hi), weight_mk_of_notMem hi]] <;> simp [sjSimp, mkSimp, dsEqv]
  have hw_inr (s p₁ p₂ j) : (weight (.inr j) (rawSeg (s, p₁, p₂)) : ℝ) =
      (s : ℝ) * (weight j (q₂ p₂) : ℝ) := by
    by_cases hj : j ∈ t₂ <;> dsimp [rawSeg, q₂] <;> [rw [weight_mk_of_mem
      (Finset.inr_mem_disjSum.2 hj), weight_mk_of_mem hj]; rw [weight_mk_of_notMem
      (Finset.inr_mem_disjSum.not.2 hj), weight_mk_of_notMem hj]] <;> simp [sjSimp, mkSimp, dsEqv]
  have hc_inl (s p₁ p₂ i) : coordOption (rawSeg (s, p₁, p₂)) (.inl i) =
      if (1 - (s : ℝ)) = 0 then none else coordOption (q₁ p₁) i :=
    co_ite_mul Sum.inl i (hw_inl s p₁ p₂ i) fun h' h ↦ by
      have hi₁ := mem_neFin.2 ⟨coord _ i h'⟩; dsimp [rawSeg, q₁]
      rw [coord_mk (Finset.inl_mem_disjSum.2 hi₁) h, coord_mk hi₁ h']
  have hc_inr (s p₁ p₂ j) : coordOption (rawSeg (s, p₁, p₂)) (.inr j) =
      if (s : ℝ) = 0 then none else coordOption (q₂ p₂) j :=
    co_ite_mul Sum.inr j (hw_inr s p₁ p₂ j) fun h' h ↦ by
      have hj₂ := mem_neFin.2 ⟨coord _ j h'⟩; dsimp [rawSeg, q₂]
      rw [coord_mk (Finset.inr_mem_disjSum.2 hj₂) h, coord_mk hj₂ h']
  have hfac : Function.FactorsThrough rawSeg Q := fun ⟨s, p₁, p₂⟩ ⟨s', p₁', p₂'⟩ h ↦ by
    obtain ⟨rfl, h1, h2⟩ : s = s' ∧ q₁ p₁ = q₁ p₁' ∧ q₂ p₂ = q₂ p₂' := by simpa [Q] using h
    exact ext_weight_coordOption (fun k ↦ Subtype.ext <| by
      rcases k with i | j <;> [rw [hw_inl, hw_inl, h1]; rw [hw_inr, hw_inr, h2]])
      fun k ↦ by rcases k with i | j <;> [rw [hc_inl, hc_inl, h1]; rw [hc_inr, hc_inr, h2]]
  let fs := hQ.lift rawSeg hfac
  have hfs (s p₁ p₂) : fs (s, q₁ p₁, q₂ p₂) = rawSeg (s, p₁, p₂) :=
    DFunLike.congr_fun (hQ.lift_comp rawSeg hfac) (s, p₁, p₂)
  have hfs_0 (z₁ z₂) : fs (0, z₁, z₂) = eL z₁ := by
    obtain ⟨p₁, rfl⟩ := hq₁ z₁; obtain ⟨p₂, rfl⟩ := hq₂ z₂; rw [hfs]
    exact ext_weight_coordOption
      (fun | .inl i => Subtype.ext (by simp [eL, hw_inl, w_emb])
           | .inr j => Subtype.ext (by simp [eL, hw_inr, w_emb_nm]))
      (fun | .inl i => by simp [eL, hc_inl, co_emb]
           | .inr j => by simp [eL, hc_inr, co_emb_nm])
  have hfs_1 (z₁ z₂) : fs (1, z₁, z₂) = eR z₂ := by
    obtain ⟨p₁, rfl⟩ := hq₁ z₁; obtain ⟨p₂, rfl⟩ := hq₂ z₂; rw [hfs]
    exact ext_weight_coordOption
      (fun | .inl i => Subtype.ext (by simp [eR, hw_inl, w_emb_nm])
           | .inr j => Subtype.ext (by simp [eR, hw_inr, w_emb]))
      (fun | .inl i => by simp [eR, hc_inl, co_emb_nm]
           | .inr j => by simp [eR, hc_inr, co_emb])
  let f := TopJoin.desc eL eR fs hfs_0 hfs_1
  have hprop : TJProps f := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun s z₁ z₂ ↦ by
    obtain ⟨p₁, rfl⟩ := hq₁ z₁; obtain ⟨p₂, rfl⟩ := hq₂ z₂; dsimp only [f]
    rw [TopJoin.desc_seg, hfs]
    exact ⟨hw_inl s p₁ p₂, hw_inr s p₁ p₂, hc_inl s p₁ p₂, hc_inr s p₁ p₂⟩⟩
  have hsumR (w) : ∑ j : ι₂, (weight (.inr j) (f w) : ℝ) = (TopJoin.height w : ℝ) := by
    induction w using TopJoin.ind with
    | hinl z₁ => rw [hprop.1, TopJoin.height_inl]; simp [w_emb_nm]
    | hinr z₂ => rw [hprop.2.1, TopJoin.height_inr]; simp_rw [w_emb]; exact sum_weight z₂
    | hseg s z₁ z₂ => simp_rw [(hprop.2.2 s z₁ z₂).2.1, ← Finset.mul_sum, sum_weight z₂]; simp
  have hseg_ne (w : TopJoin (J₁ X) (J₂ X)) (h0 : TopJoin.height w ≠ 0)
      (h1 : TopJoin.height w ≠ 1) :
      ∃ s : I, ∃ z₁ z₂, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ w = TopJoin.seg s z₁ z₂ := by
    induction w using TopJoin.ind with
    | hinl _ => exact absurd (TopJoin.height_inl _) h0
    | hinr _ => exact absurd (TopJoin.height_inr _) h1
    | hseg s z₁ z₂ => exact ⟨s, z₁, z₂,
      lt_of_le_of_ne s.property.1 fun h ↦ h0 (by ext; simpa using h.symm),
      lt_of_le_of_ne s.property.2 fun h ↦ h1 (by ext; simpa using h), rfl⟩
  have hinj : Function.Injective f := fun w₁ w₂ heq ↦ by
    have hht : TopJoin.height w₁ = TopJoin.height w₂ :=
      Subtype.ext (by rw [← hsumR w₁, ← hsumR w₂, heq])
    by_cases h0 : TopJoin.height w₁ = 0
    · obtain ⟨z₁, rfl⟩ := TopJoin.height_eq_zero_iff.1 h0
      obtain ⟨z₁', rfl⟩ := TopJoin.height_eq_zero_iff.1 (hht.symm.trans h0)
      exact congrArg TopJoin.inl (emb_inj Sum.inl_injective (f := fun _ ↦ ContinuousMap.id _)
        (fun _ _ _ ↦ id) (by simpa [hprop.1] using heq))
    · by_cases h1 : TopJoin.height w₁ = 1
      · obtain ⟨z₂, rfl⟩ := TopJoin.height_eq_one_iff.1 h1
        obtain ⟨z₂', rfl⟩ := TopJoin.height_eq_one_iff.1 (hht.symm.trans h1)
        exact congrArg TopJoin.inr (emb_inj Sum.inr_injective (f := fun _ ↦ ContinuousMap.id _)
          (fun _ _ _ ↦ id) (by simpa [hprop.2.1] using heq))
      · obtain ⟨s, z₁, z₂, hs0, hs1, rfl⟩ := hseg_ne w₁ h0 h1
        obtain ⟨s', z₁', z₂', _, _, rfl⟩ := hseg_ne w₂ (hht ▸ h0) (hht ▸ h1)
        obtain rfl : s = s' := by simpa using hht
        have hp := hprop.2.2 s z₁ z₂; have hp' := hprop.2.2 s z₁' z₂'
        have h1s : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.2 hs1.ne'; have hc := congrArg coordOption heq
        exact congrArg₂ (TopJoin.seg s) (ext_weight_coordOption (z₁ := z₁) (z₂ := z₁')
          (fun i ↦ Subtype.ext <| mul_left_cancel₀ h1s <| by rw [← hp.1, ← hp'.1, heq])
          (fun i ↦ by simpa [hp.2.2.1, hp'.2.2.1, h1s] using congrFun hc (.inl i)))
          (ext_weight_coordOption (z₁ := z₂) (z₂ := z₂')
          (fun j ↦ Subtype.ext <| mul_left_cancel₀ hs0.ne' <| by rw [← hp.2.1, ← hp'.2.1, heq])
          (fun j ↦ by simpa [hp.2.2.2, hp'.2.2.2, hs0.ne'] using congrFun hc (.inr j)))
  have hsurj : Function.Surjective f := fun z ↦ by
    have htot := sum_weight z; rw [Fintype.sum_sum_type] at htot
    set sL := ∑ i : ι₁, (weight (.inl i) z : ℝ); set sR := ∑ j : ι₂, (weight (.inr j) z : ℝ)
    have h0s {κ : Type w} [Fintype κ] (g : κ → I) (h : ∑ k, (g k : ℝ) = 0) (k) : g k = 0 :=
      Subtype.ext ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ (g m).property.1).1 h k (by simp))
    by_cases hsR : sR = 0
    · exact ⟨TopJoin.inl (restEmb Sum.inl z (by linarith)), (hprop.1 _).trans (emb_rest_id Sum.inl
        Sum.inl_injective z (fun | .inl i, hk => (hk ⟨i, rfl⟩).elim | .inr j, _ => h0s _ hsR j)
        (by linarith))⟩
    · by_cases hsL : sL = 0
      · exact ⟨TopJoin.inr (restEmb Sum.inr z hsR), (hprop.2.1 _).trans (emb_rest_id Sum.inr
          Sum.inr_injective z (fun | .inl i, _ => h0s _ hsL i | .inr j, hk => (hk ⟨j, rfl⟩).elim)
          (by linarith))⟩
      · let s : I := ⟨sR, Finset.sum_nonneg fun j _ ↦ (weight (.inr j) z).property.1,
          by linarith [show 0 ≤ sL from Finset.sum_nonneg fun _ _ ↦ (weight _ z).property.1]⟩
        have h1s : 1 - (s : ℝ) = sL := by change 1 - sR = sL; linarith
        refine ⟨TopJoin.seg s (restEmb Sum.inl z hsL) (restEmb Sum.inr z hsR),
          let hp := hprop.2.2 s (restEmb Sum.inl z hsL) (restEmb Sum.inr z hsR)
          ext_weight_coordOption (fun k ↦ Subtype.ext <| by rcases k with i | j <;>
            [rw [hp.1, w_rest, h1s]; rw [hp.2.1, w_rest]] <;> exact mul_inv_cancel_left₀ ‹_› _)
            fun k ↦ by rcases k with i | j <;> [rw [hp.2.2.1, ite_eq_right_iff.mpr fun h ↦
              (hsL (h1s ▸ h)).elim, co_rest]; rw [hp.2.2.2, ite_eq_right_iff.mpr fun h ↦
              (hsR h).elim, co_rest]]⟩
  exact ⟨f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), hprop⟩
private def tjSumAux {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u} [∀ k, TopologicalSpace (X k)]
    [Fintype ι₁] [Fintype ι₂] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)] :
    { e : TopJoin (J₁ X) (J₂ X) ≃ₜ IndexedTopJoin X // TJProps e } := by
  classical exact if hL : IsEmpty (J₁ X) then
    ⟨TopJoin.homeomorphEmptyLeft.trans (embEmptyHomeo Sum.inr Sum.inr_injective fun
      | .inl i, _ => isEmpty_iff.1 hL i | .inr j, hk => (hk ⟨j, rfl⟩).elim), isEmptyElim,
      fun _ ↦ by rw [Homeomorph.trans_apply, TopJoin.homeomorphEmptyLeft_inr]; rfl,
      fun _ ↦ isEmptyElim⟩
  else if hR : IsEmpty (J₂ X) then
    ⟨TopJoin.homeomorphEmptyRight.trans (embEmptyHomeo Sum.inl Sum.inl_injective fun
      | .inl i, hk => (hk ⟨i, rfl⟩).elim | .inr j, _ => isEmpty_iff.1 hR j), fun _ ↦ by
      rw [Homeomorph.trans_apply, TopJoin.homeomorphEmptyRight_inl]; rfl, isEmptyElim,
      fun _ _ ↦ isEmptyElim⟩
  else tjSumNe (not_isEmpty_iff.1 hL) (not_isEmpty_iff.1 hR)
section SumSplit
variable {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u} [∀ k, TopologicalSpace (X k)]
  [Finite ι₁] [Finite ι₂] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
/-- Binary associativity / splitting homeomorphism for `IndexedTopJoin` over `ι₁ ⊕ ι₂`
(handling empty and mixed nonempty/empty sides uniformly). -/
def topJoinSumHomeomorph :
    TopJoin (IndexedTopJoin (fun i ↦ X (.inl i))) (IndexedTopJoin (fun j ↦ X (.inr j))) ≃ₜ
      IndexedTopJoin X :=
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂; (tjSumAux (X := X)).val
private lemma tjSum_prop : TJProps (topJoinSumHomeomorph (X := X)) :=
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂; (tjSumAux (X := X)).property
@[simp, grind =] theorem topJoinSumHomeomorph_inl_inl (i : ι₁) (x : X (.inl i)) :
    topJoinSumHomeomorph (TopJoin.inl (Y := IndexedTopJoin (fun b ↦ X (.inr b))) (inl i x)) =
      inl (.inl i) x := by rw [tjSum_prop.1, emb_inl]; rfl
@[simp, grind =] theorem topJoinSumHomeomorph_inr_inl (j : ι₂) (y : X (.inr j)) :
    topJoinSumHomeomorph (TopJoin.inr (X := IndexedTopJoin (fun a ↦ X (.inl a))) (inl j y)) =
      inl (.inr j) y := by rw [tjSum_prop.2.1, emb_inl]; rfl
end SumSplit
section PUnitSplit
variable {ι : Type w} {ι' : Type v} {X : ι → Type u} [∀ k, TopologicalSpace (X k)]
  [Finite ι'] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
private def sumPUnitHomeomorph (e : ι' ⊕ PUnit.{v + 1} ≃ ι) :
    TopJoin (IndexedTopJoin (fun i ↦ X (e (.inl i))))
      (ULift.{v} (X (e (.inr PUnit.unit)))) ≃ₜ IndexedTopJoin X :=
  let hR : IndexedTopJoin (fun _ : PUnit.{v + 1} ↦ X (e (.inr PUnit.unit))) ≃ₜ
      ULift.{v} (X (e (.inr PUnit.unit))) := uniqueHomeomorph.trans Homeomorph.ulift.symm
  (TopJoin.congrHomeomorph (Homeomorph.refl _) hR.symm).trans
    ((topJoinSumHomeomorph (X := fun k ↦ X (e k))).trans (equivHomeomorph e))
private lemma spu_inl_inl (e : ι' ⊕ PUnit.{v + 1} ≃ ι) (i : ι') (x : X (e (.inl i))) :
    sumPUnitHomeomorph e (TopJoin.inl (Y := ULift.{v} (X (e (.inr PUnit.unit)))) (inl i x)) =
      inl (e (.inl i)) x := by simp [sumPUnitHomeomorph]
private lemma spu_inr (e : ι' ⊕ PUnit.{v + 1} ≃ ι) (x : ULift.{v} (X (e (.inr PUnit.unit)))) :
    sumPUnitHomeomorph e (TopJoin.inr (X := IndexedTopJoin (fun j ↦ X (e (.inl j)))) x) =
      inl (e (.inr PUnit.unit)) x.down := by
  dsimp [sumPUnitHomeomorph]; simp [uniqueHomeomorph_symm_apply]; rfl
end PUnitSplit
private abbrev optEqv (ι : Type w) : ι ⊕ PUnit.{w + 1} ≃ Option ι where
  toFun := Sum.elim some (fun _ ↦ none); invFun := Option.elim' (Sum.inr PUnit.unit) Sum.inl
  left_inv k := by rcases k with i | ⟨⟩ <;> rfl
  right_inv k := by rcases k with _ | i <;> rfl
section OptionSplit
variable {ι : Type w} {X : Option ι → Type u} [∀ k, TopologicalSpace (X k)]
  [Finite ι] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
/-- Splitting homeomorphism for `Option ι`, separating `X none` (universe-lifted). -/
def topJoinOptionHomeomorph :
    TopJoin (IndexedTopJoin (fun i ↦ X (some i))) (ULift.{w} (X none)) ≃ₜ IndexedTopJoin X :=
  sumPUnitHomeomorph (optEqv ι)
@[simp, grind =] theorem topJoinOptionHomeomorph_inl_inl (i : ι) (x : X (some i)) :
    topJoinOptionHomeomorph (TopJoin.inl (Y := ULift.{w} (X none)) (inl i x)) =
      inl (some i) x := spu_inl_inl (X := X) (optEqv ι) i x
@[simp, grind =] theorem topJoinOptionHomeomorph_inr (x : ULift.{w} (X none)) :
    topJoinOptionHomeomorph (TopJoin.inr (X := IndexedTopJoin (fun j ↦ X (some j))) x) =
      inl none x.down := spu_inr (X := X) (optEqv ι) x
end OptionSplit
private abbrev subNeEqv {ι : Type w} [DecidableEq ι] (v : ι) :
    {i : ι // i ≠ v} ⊕ PUnit.{w + 1} ≃ ι where
  toFun := Sum.elim Subtype.val (fun _ ↦ v)
  invFun i := if h : i = v then Sum.inr PUnit.unit else Sum.inl ⟨i, h⟩
  left_inv k := by rcases k with ⟨_, hi⟩ | ⟨⟩ <;> simp [*]
  right_inv i := by by_cases hi : i = v <;> simp [hi]
section SubtypeNeSplit
variable {ι : Type w} [Finite ι] [DecidableEq ι] {X : ι → Type u}
  [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
/-- Splitting a single index `v : ι` off a finite index type `ι`. -/
def topJoinSubtypeNeHomeomorph (v : ι) :
    TopJoin (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.val)) (ULift.{w} (X v)) ≃ₜ
      IndexedTopJoin X := sumPUnitHomeomorph (subNeEqv v)
@[simp, grind =] theorem topJoinSubtypeNeHomeomorph_inl_inl (v : ι) (i : {i : ι // i ≠ v})
    (x : X i.val) : topJoinSubtypeNeHomeomorph v
      (TopJoin.inl (Y := ULift.{w} (X v)) (inl i x)) = inl i.val x :=
  spu_inl_inl (X := X) (subNeEqv v) i x
@[simp, grind =] theorem topJoinSubtypeNeHomeomorph_inr (v : ι) (x : ULift.{w} (X v)) :
    topJoinSubtypeNeHomeomorph v
      (TopJoin.inr (X := IndexedTopJoin (fun j : {j : ι // j ≠ v} ↦ X j.val)) x) = inl v x.down :=
  spu_inr (X := X) (subNeEqv v) x
end SubtypeNeSplit
/-- Splitting `v ∉ s` off `insert v s`. -/
def topJoinInsertHomeomorph {ι : Type w} [DecidableEq ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {s : Finset ι} {v : ι} (hv : v ∉ s) :
    TopJoin (IndexedTopJoin (fun i : s ↦ X i.val)) (ULift.{w} (X v)) ≃ₜ
      IndexedTopJoin (fun i : (insert v s : Finset ι) ↦ X i.val) :=
  let v' : (insert v s : Finset ι) := ⟨v, Finset.mem_insert_self v s⟩
  let e : s ≃ {j : (insert v s : Finset ι) // j ≠ v'} :=
    { toFun i := ⟨⟨i.val, Finset.mem_insert_of_mem i.property⟩,
        fun h ↦ by have h' : i.val = v := congrArg Subtype.val h; exact hv (h' ▸ i.property)⟩
      invFun j := ⟨j.val.val,
        (Finset.mem_insert.1 j.val.property).resolve_left fun h ↦ j.property (Subtype.ext h)⟩
      left_inv _ := Subtype.ext rfl, right_inv _ := Subtype.ext (Subtype.ext rfl) }
  (TopJoin.congrHomeomorph (equivHomeomorph e) (Homeomorph.refl _)).trans
    (topJoinSubtypeNeHomeomorph (X := fun j : (insert v s : Finset ι) ↦ X j.val) v')
private abbrev finSuccSumEquiv (n : ℕ) : Fin n ⊕ PUnit.{1} ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun k := (finSuccEquivLast k).elim (Sum.inr PUnit.unit) Sum.inl
  left_inv := fun | .inl i => by simp | .inr ⟨⟩ => by simp
  right_inv k := by
    cases h : finSuccEquivLast k <;> exact (finSuccEquivLast.injective (by simp [h])).symm
section FinSuccSplit
variable {n : ℕ} {X : Fin (n + 1) → Type u}
  [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
/-- Inductive `Fin (n + 1)` splitting homeomorphism separating `Fin.castSucc` from `Fin.last n`.
-/
def topJoinFinSuccHomeomorph :
    TopJoin (IndexedTopJoin (fun i : Fin n ↦ X i.castSucc)) (X (Fin.last n)) ≃ₜ
      IndexedTopJoin X :=
  (TopJoin.congrHomeomorph (Homeomorph.refl _) Homeomorph.ulift.{0}.symm).trans
    (sumPUnitHomeomorph (finSuccSumEquiv n))
@[simp, grind =] theorem topJoinFinSuccHomeomorph_inl_inl (i : Fin n) (x : X i.castSucc) :
    topJoinFinSuccHomeomorph (TopJoin.inl (Y := X (Fin.last n)) (inl i x)) =
      inl i.castSucc x := by
  change sumPUnitHomeomorph (finSuccSumEquiv n) (TopJoin.congrHomeomorph (Homeomorph.refl _)
    Homeomorph.ulift.{0}.symm (TopJoin.inl (inl i x))) = _
  rw [TopJoin.congrHomeomorph_inl, Homeomorph.refl_apply]
  exact spu_inl_inl (X := X) (finSuccSumEquiv n) i x
@[simp, grind =] theorem topJoinFinSuccHomeomorph_inr (x : X (Fin.last n)) :
    topJoinFinSuccHomeomorph (TopJoin.inr
      (X := IndexedTopJoin (fun j : Fin n ↦ X j.castSucc)) x) = inl (Fin.last n) x :=
  (congrArg (sumPUnitHomeomorph (finSuccSumEquiv n)) (TopJoin.congrHomeomorph_inr
    (Homeomorph.refl (IndexedTopJoin fun i : Fin n ↦ X i.castSucc))
    Homeomorph.ulift.{0}.symm x)).trans
    (spu_inr (X := X) (finSuccSumEquiv n) (ULift.up x))
end FinSuccSplit

/-! ### 3. Subjoin Subsets and Homeomorphisms -/
section Subjoin
variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
/-- The **subjoin** `*_{i : ι} A_i ⊆ *_{i : ι} X_i` of a family of subsets `A : ∀ i, Set (X i)`,
defined as the range of `IndexedTopJoin.map` applied to `A i → X i`. -/
def subjoin (A : ∀ i : ι, Set (X i)) : Set (IndexedTopJoin X) :=
  range (map (fun i ↦ ContinuousMap.subtypeVal (A i)))
theorem subjoin_def (A : ∀ i : ι, Set (X i)) :
    subjoin A = range (map (fun i ↦ ContinuousMap.subtypeVal (A i))) := by rfl
/-- Explicit membership characterization of `IndexedTopJoin.subjoin A` via nonzero weights and
coordinates. -/
theorem mem_subjoin_iff {A : ∀ i : ι, Set (X i)} {z : IndexedTopJoin X} :
    z ∈ subjoin A ↔ ∀ (i : ι) (h : weight i z ≠ 0), coord z i h ∈ A i := by
  classical refine ⟨fun ⟨w, hw⟩ i hi ↦ ?_, fun hz ↦ ?_⟩
  · subst hw; have hwi : weight i w ≠ 0 := by simpa [weight_map] using hi
    rw [coord_map]; exact (coord w i hwi).property
  · let t := support z
    have hni {i} (hit : i ∉ t) : weight i z = 0 := not_not.1 (mem_support_iff.not.1 hit)
    refine ⟨mk (X := fun i ↦ A i) ⟨t, support_nonempty z⟩ (mkSimp _
        (fun i ↦ (weight i.val z).property.1) (by
          simpa using
            (Finset.sum_attach t fun i ↦ (weight i z : ℝ)).trans (sum_weight_support z)))
        fun i ↦ ⟨coord z i.val (mem_support_iff.1 i.property),
          hz i.val (mem_support_iff.1 i.property)⟩,
      ext_weight_coordOption (fun i ↦ Subtype.ext <| by
        rw [weight_map]; by_cases hit : i ∈ t <;>
          [rw [weight_mk_of_mem hit]; rw [weight_mk_of_notMem hit, hni hit]]; rfl)
      fun i ↦ by
        rw [coordOption_map]; by_cases hit : i ∈ t
        · rw [coordOption_mk_of_mem_of_ne_zero hit (Subtype.coe_ne_coe.2 (mem_support_iff.1 hit)),
            coordOption_eq_some_coord (mem_support_iff.1 hit)]; rfl
        · rw [coordOption_mk_of_notMem hit, coordOption_eq_none_iff.2 (hni hit)]; rfl⟩
/-- Membership characterization of `IndexedTopJoin.subjoin A` via `coordOption`. -/
theorem mem_subjoin_iff_coordOption {A : ∀ i : ι, Set (X i)} {z : IndexedTopJoin X} :
    z ∈ subjoin A ↔ ∀ (i : ι) (x : X i), coordOption z i = some x → x ∈ A i := by
  rw [mem_subjoin_iff]
  refine ⟨fun h i x hx ↦ ?_, fun h i hi ↦ h i _ (coordOption_eq_some_coord hi)⟩
  have hw : weight i z ≠ 0 := isSome_coordOption_iff.1 (by simp [hx])
  rw [coordOption_eq_some_coord hw, Option.some.injEq] at hx; exact hx ▸ h i hw
@[simp, grind =] theorem inl_mem_subjoin_iff {A : ∀ i : ι, Set (X i)} {i : ι} {x : X i} :
    inl i x ∈ subjoin A ↔ x ∈ A i := by
  rw [mem_subjoin_iff]; refine ⟨fun h ↦ by simpa using h i (by simp), fun hx j hj ↦ ?_⟩
  by_cases hji : j = i <;> [(subst hji; simpa using hx); exact absurd (weight_inl_of_ne hji x) hj]
@[simp, grind =] theorem subjoin_empty : subjoin (fun i : ι ↦ (∅ : Set (X i))) = ∅ := by
  ext z; rw [mem_subjoin_iff]; obtain ⟨i, hi⟩ := exists_weight_ne_zero z
  simp only [mem_empty_iff_false, iff_false, not_forall]; exact ⟨i, hi, id⟩
@[simp, grind =] theorem subjoin_univ : subjoin (fun i : ι ↦ (univ : Set (X i))) = univ := by
  ext z; simp [mem_subjoin_iff]
theorem subjoin_mono {A B : ∀ i : ι, Set (X i)} (h : ∀ i, A i ⊆ B i) : subjoin A ⊆ subjoin B :=
  fun _ hz ↦ mem_subjoin_iff.2 fun i hi ↦ h i (mem_subjoin_iff.1 hz i hi)
theorem subjoin_inter (A B : ∀ i : ι, Set (X i)) :
    subjoin (fun i ↦ A i ∩ B i) = subjoin A ∩ subjoin B := by
  ext z; simp only [mem_inter_iff, mem_subjoin_iff]; exact ⟨fun h ↦ ⟨(h · · |>.1), (h · · |>.2)⟩,
    fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩
@[simp, grind =] theorem subjoin_union_at [DecidableEq ι] (A : ∀ i : ι, Set (X i)) (i : ι)
    (B₁ B₂ : Set (X i)) : subjoin (Function.update A i (B₁ ∪ B₂)) =
      subjoin (Function.update A i B₁) ∪ subjoin (Function.update A i B₂) := by
  ext z; simp only [mem_union, mem_subjoin_iff]; refine ⟨fun hz ↦ ?_, fun h j hj ↦ ?_⟩
  · by_cases hw : weight i z = 0
    · exact Or.inl fun j hj ↦ by
        simpa [Function.update_of_ne (show j ≠ i from fun h ↦ hj (h.symm ▸ hw))] using hz j hj
    · rcases (by simpa using hz i hw : coord z i hw ∈ B₁ ∪ B₂) with h1 | h2 <;> [left; right] <;>
        intro j hj <;> have hzj := hz j hj <;> (by_cases hji : j = i <;> [subst hji; skip]) <;>
          simp_all [Function.update_of_ne]
  · rcases h with h | h <;> have h0 := h j hj <;>
      (by_cases hji : j = i <;> [subst hji; skip]) <;> simp_all [Function.update_of_ne]
/-- If every `A i` is closed in `X i`, then `IndexedTopJoin.subjoin A` is closed in
`IndexedTopJoin X` (without requiring `[Finite ι]`, compactness, or `T2Space`). -/
theorem isClosed_subjoin {A : ∀ i : ι, Set (X i)} (hA : ∀ i, IsClosed (A i)) :
    IsClosed (subjoin A) := by
  rw [isClosed_iff]; intro s; rw [show (fun p : JFam X s.val ↦ mk s p.1 p.2) ⁻¹' subjoin A =
      ⋂ i : s.val, ({p : JFam X s.val | p.1.weights i = 0} ∪ {p | p.2 i ∈ A i.val}) from by
    ext ⟨w, x⟩; simp only [mem_preimage, mem_subjoin_iff, mem_iInter, mem_union, mem_ofPred_eq]
    refine ⟨fun hz i ↦ or_iff_not_imp_left.2 fun hw ↦ ?_, fun hz j hj ↦ ?_⟩
    · have hwi : weight i.val (mk s w x) ≠ 0 :=
        by simpa [Subtype.ext_iff, weight_mk_of_mem i.property] using hw
      simpa [coord_mk i.property hwi] using hz i.val hwi
    · have hjs : j ∈ s.val := by by_contra hns; exact hj (weight_mk_of_notMem hns w x)
      rcases hz ⟨j, hjs⟩ with hw0 | hmem <;> [exact absurd (Subtype.ext (by
        simp [weight_mk_of_mem hjs, hw0])) hj; simpa [coord_mk hjs hj] using hmem]]
  exact isClosed_iInter fun i ↦
    (isClosed_eq (cont_wt i) continuous_const).union ((hA i.val).preimage (cont_pt i))
/-- If `ι` is finite, each `X i` is Hausdorff, and each `A i` is compact, then `subjoin A` is
closed in `IndexedTopJoin X`. -/
theorem isClosed_subjoin_of_compact [Finite ι] [∀ i, T2Space (X i)] (A : ∀ i : ι, Set (X i))
    [∀ i, CompactSpace (A i)] : IsClosed (subjoin A) :=
  (isClosedEmbedding_map (f := fun i ↦ ContinuousMap.subtypeVal (A i))
    fun _ ↦ Subtype.coe_injective).isClosed_range
/-- Canonical homeomorphism `IndexedTopJoin (fun i ↦ A i) ≃ₜ IndexedTopJoin.subjoin A`. -/
def subjoinHomeomorph [Finite ι] [∀ i, T2Space (X i)] (A : ∀ i : ι, Set (X i))
    [∀ i, CompactSpace (A i)] : IndexedTopJoin (fun i ↦ A i) ≃ₜ subjoin A :=
  (isClosedEmbedding_map (f := fun i ↦ ContinuousMap.subtypeVal (A i))
    fun _ ↦ Subtype.coe_injective).isEmbedding.toHomeomorph
@[simp, grind =] theorem coe_subjoinHomeomorph_apply [Finite ι] [∀ i, T2Space (X i)]
    (A : ∀ i : ι, Set (X i)) [∀ i, CompactSpace (A i)] (w : IndexedTopJoin (fun i ↦ A i)) :
    (subjoinHomeomorph A w : IndexedTopJoin X) =
      map (fun i ↦ ContinuousMap.subtypeVal (A i)) w := by rfl
@[simp, grind =] theorem subjoinHomeomorph_symm_inl [Finite ι] [∀ i, T2Space (X i)]
    (A : ∀ i : ι, Set (X i)) [∀ i, CompactSpace (A i)] (i : ι) (x : A i) :
    (subjoinHomeomorph A).symm ⟨inl i (x : X i), inl_mem_subjoin_iff.2 x.property⟩ = inl i x := by
  apply (subjoinHomeomorph A).injective; apply Subtype.ext; simp
end Subjoin
private lemma embId_mem_sub {ι' : Type v} {ι : Type w} {X : ι → Type u}
    [∀ k, TopologicalSpace (X k)] (e : ι' → ι) (he : Function.Injective e)
    (A : ∀ k, Set (X k)) (z : IndexedTopJoin (fun i ↦ X (e i))) :
    embId e he z ∈ subjoin A ↔ z ∈ subjoin (fun i ↦ A (e i)) := by
  simp only [mem_subjoin_iff_coordOption]
  refine ⟨fun h i x hx ↦ h (e i) x (by simp [co_emb, hx]), fun h k x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ | hk := em (∃ i, e i = k)
  exacts [h i x (by simpa [co_emb] using hx), by rw [co_emb_nm hk] at hx; cases hx]
private lemma equiv_mem_sub {ι' : Type v} {ι : Type w} {X : ι → Type u}
    [∀ k, TopologicalSpace (X k)] (e : ι' ≃ ι) (A : ∀ k, Set (X k))
    (z : IndexedTopJoin (fun i ↦ X (e i))) :
    equivHomeomorph e z ∈ subjoin A ↔ z ∈ subjoin (fun i ↦ A (e i)) :=
  embId_mem_sub e e.injective A z
private lemma tjCongr_mem_sub {A B A' B' : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] (e₁ : A ≃ₜ A') (e₂ : B ≃ₜ B')
    (S : Set A') (T : Set B') (w : TopJoin A B) : TopJoin.congrHomeomorph e₁ e₂ w ∈
      TopJoin.subjoin S T ↔ w ∈ TopJoin.subjoin (e₁ ⁻¹' S) (e₂ ⁻¹' T) := by
  induction w using TopJoin.ind with
  | hinl x => simp [TopJoin.congrHomeomorph_inl]
  | hinr y => simp [TopJoin.congrHomeomorph_inr]
  | hseg t x y =>
    by_cases h0 : t = 0; · subst h0; simp [TopJoin.congrHomeomorph_inl]
    by_cases h1 : t = 1; · subst h1; simp [TopJoin.congrHomeomorph_inr]
    simp [TopJoin.congrHomeomorph_seg, TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one
      (lt_of_le_of_ne t.property.1 (Subtype.coe_ne_coe.2 h0).symm)
      (lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.2 h1))]
theorem topJoinSumHomeomorph_mem_subjoin_iff {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂] [∀ k, CompactSpace (X k)]
    [∀ k, T2Space (X k)] (A : ∀ k, Set (X k))
    (w : TopJoin (IndexedTopJoin (fun i ↦ X (.inl i))) (IndexedTopJoin (fun j ↦ X (.inr j)))) :
    topJoinSumHomeomorph w ∈ subjoin A ↔
      w ∈ TopJoin.subjoin (subjoin fun i ↦ A (.inl i)) (subjoin fun j ↦ A (.inr j)) := by
  induction w using TopJoin.ind with
  | hinl _ => rw [tjSum_prop.1, embId_mem_sub, TopJoin.inl_mem_subjoin_iff]
  | hinr _ => rw [tjSum_prop.2.1, embId_mem_sub, TopJoin.inr_mem_subjoin_iff]
  | hseg s z₁ z₂ =>
    by_cases hs0 : s = 0; · subst hs0; simp [tjSum_prop.1, embId_mem_sub]
    by_cases hs1 : s = 1; · subst hs1; simp [tjSum_prop.2.1, embId_mem_sub]
    have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Subtype.coe_ne_coe.2 hs0).symm
    have hq : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (Subtype.coe_ne_coe.2 hs1)
    rw [TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one hp hq]
    simp only [mem_subjoin_iff_coordOption]
    have hseg := tjSum_prop.2.2 s z₁ z₂
    have hc1 (i) := (hseg.2.2.1 i).trans
      (ite_eq_right_iff.mpr fun h0 ↦ (sub_ne_zero.2 hq.ne' h0).elim)
    have hc2 (j) := (hseg.2.2.2 j).trans (ite_eq_right_iff.mpr fun h0 ↦ (hp.ne' h0).elim)
    refine ⟨fun h ↦ ⟨fun i x hx ↦ h (.inl i) x (by rwa [hc1]), fun j y hy ↦ h (.inr j) y
      (by rwa [hc2])⟩, fun ⟨h₁, h₂⟩ k x hx ↦ by
      rcases k with i | j <;> [exact h₁ i x (by rwa [← hc1]); exact h₂ j x (by rwa [← hc2])]⟩
theorem topJoinSumHomeomorph_image_subjoin {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂] [∀ k, CompactSpace (X k)]
    [∀ k, T2Space (X k)] (A : ∀ k, Set (X k)) : topJoinSumHomeomorph ''
      TopJoin.subjoin (subjoin fun i ↦ A (.inl i)) (subjoin fun j ↦ A (.inr j)) = subjoin A := by
  ext z; rw [← (topJoinSumHomeomorph (X := X)).apply_symm_apply z,
    (topJoinSumHomeomorph (X := X)).injective.mem_set_image, topJoinSumHomeomorph_mem_subjoin_iff]
private lemma spu_mem_sub {ι : Type w} {ι' : Type v} {X : ι → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι'] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
    (e : ι' ⊕ PUnit.{v + 1} ≃ ι) (A : ∀ k, Set (X k)) (w : TopJoin
      (IndexedTopJoin (fun i ↦ X (e (.inl i)))) (ULift.{v} (X (e (.inr PUnit.unit))))) :
    sumPUnitHomeomorph e w ∈ subjoin A ↔
      w ∈ TopJoin.subjoin (subjoin fun i ↦ A (e (.inl i)))
        (ULift.down ⁻¹' A (e (.inr PUnit.unit))) := by
  rw [sumPUnitHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, equiv_mem_sub,
    topJoinSumHomeomorph_mem_subjoin_iff, tjCongr_mem_sub]
  exact iff_of_eq (congrArg (w ∈ TopJoin.subjoin _ ·)
    (Set.ext fun x ↦ by simp [inl_mem_subjoin_iff]; rfl))
private lemma finSucc_mem_sub {n : ℕ} {X : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (A : ∀ i, Set (X i))
    (w : TopJoin (IndexedTopJoin (fun i : Fin n ↦ X i.castSucc)) (X (Fin.last n))) :
    topJoinFinSuccHomeomorph w ∈ subjoin A ↔
      w ∈ TopJoin.subjoin (subjoin (fun i : Fin n ↦ A i.castSucc)) (A (Fin.last n)) :=
  (spu_mem_sub (finSuccSumEquiv n) A _).trans
    ((tjCongr_mem_sub (Homeomorph.refl _) Homeomorph.ulift.{0}.symm _ _ w).trans Iff.rfl)

/-! ### 4. Finite CW Complex Structure and Subcomplexes -/
private noncomputable def idxFin (ι : Type w) [Finite ι] : Σ n : ℕ, Fin n ≃ ι :=
  let _ := Fintype.ofFinite ι; ⟨Fintype.card ι, (Fintype.equivFin ι).symm⟩
private structure FinJoinCW {n : ℕ} (Y : Fin n → Type u) [∀ i, TopologicalSpace (Y i)]
    [∀ i, CWComplex (univ : Set (Y i))] where
  carrier : Type u
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [cw : CWComplex (univ : Set carrier)]
  [fin : RelCWComplex.Finite (univ : Set carrier)]
  homeo : carrier ≃ₜ IndexedTopJoin Y
  sub : (∀ i, Subcomplex (univ : Set (Y i))) → Subcomplex (univ : Set carrier)
  sub_img : ∀ B, homeo '' (sub B : Set carrier) = subjoin (fun i ↦ (B i : Set (Y i)))
private noncomputable def finJoinCW : (n : ℕ) → (Y : Fin n → Type u) →
    [∀ i, TopologicalSpace (Y i)] → [∀ i, T2Space (Y i)] →
    [∀ i, CWComplex (univ : Set (Y i))] → [∀ i, RelCWComplex.Finite (univ : Set (Y i))] →
    FinJoinCW Y
  | 0, _, _, _, _, _ =>
    { carrier := PEmpty.{u + 1}, top := inferInstance, t2 := inferInstance,
      cw := CWComplex.ofDiscreteTopology, fin := TauCeti.finite_univ_of_discreteTopology,
      homeo := ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology,
        continuous_def.2 fun _ _ ↦ isOpen_discrete _⟩, sub := fun _ ↦ ⊥,
      sub_img := fun _ ↦ by rw [Subcomplex.coe_bot, image_empty]; ext z; exact isEmptyElim z }
  | n + 1, Y, _, _, _, _ =>
    let _ : ∀ i, CompactSpace (Y i) := fun i ↦
      isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (Y i))))
    let ih := finJoinCW n (fun i ↦ Y i.castSucc)
    let _ := ih.top; let _ := ih.t2; let _ := ih.cw; let _ := ih.fin
    let c := TopJoin.congrHomeomorph ih.homeo (Homeomorph.refl (Y (Fin.last n)))
    { carrier := TopJoin ih.carrier (Y (Fin.last n)), top := inferInstance,
      t2 := TopJoin.instT2Space, cw := TopJoin.cwComplexUniv, fin := TopJoin.finite_cwComplexUniv,
      homeo := c.trans topJoinFinSuccHomeomorph,
      sub := fun B ↦ TopJoin.subjoinSubcomplex (ih.sub fun i ↦ B i.castSucc) (B (Fin.last n)),
      sub_img := fun B ↦ by
        change (topJoinFinSuccHomeomorph ∘ c) '' _ = _
        rw [image_comp, TopJoin.coe_subjoinSubcomplex]; ext z
        rw [← (topJoinFinSuccHomeomorph (X := Y)).apply_symm_apply z,
          topJoinFinSuccHomeomorph.injective.mem_set_image, finSucc_mem_sub, ← c.apply_symm_apply
          (topJoinFinSuccHomeomorph.symm z), c.injective.mem_set_image, tjCongr_mem_sub,
          ← ih.sub_img, preimage_image_eq _ ih.homeo.injective]; rfl }
private lemma ev_ulift {A : Type u} [TopologicalSpace A] [CWComplex (univ : Set A)]
    (hFinA : RelCWComplex.Finite (univ : Set A)) : Filter.Eventually
      (fun n ↦ IsEmpty (ULift.{w} (RelCWComplex.cell (univ : Set A) n))) Filter.atTop :=
  let _ := hFinA.toFiniteDimensional; (CWComplex.FiniteDimensional.eventually_isEmpty_cell
    (C := (univ : Set A))).mono fun _ hn ↦ ⟨fun x ↦ hn.false x.down⟩
@[instance_reducible] private def cwOfHomeo {A : Type u} {B : Type (max u w)}
    [TopologicalSpace A] [TopologicalSpace B] [hA : CWComplex (univ : Set A)]
    [hFinA : RelCWComplex.Finite (univ : Set A)] (e : A ≃ₜ B) : CWComplex (univ : Set B) :=
  let m (n : ℕ) (i : RelCWComplex.cell (univ : Set A) n) :=
    (RelCWComplex.map (C := (univ : Set A)) n i).trans e.toEquiv.toPartialEquiv
  have hm {n i T} : m n i '' T = e '' (RelCWComplex.map (C := (univ : Set A)) n i '' T) := by
    simp only [m, PartialEquiv.coe_trans, image_comp]; rfl
  CWComplex.mkFinite (univ : Set B) (fun n ↦ ULift.{w} (RelCWComplex.cell (univ : Set A) n))
    (fun n i ↦ m n i.down) (ev_ulift hFinA)
    (fun n ↦ @Finite.of_equiv _ _ (hFinA.finite_cell n) Equiv.ulift.symm)
    (fun n i ↦ by simp [m, PartialEquiv.trans_source, RelCWComplex.source_eq])
    (fun n i ↦ e.continuous.comp_continuousOn (RelCWComplex.continuousOn n i.down))
    (fun n i ↦ by dsimp only [m]; rw [PartialEquiv.coe_trans_symm, PartialEquiv.trans_target]
                  exact (RelCWComplex.continuousOn_symm n i.down).comp
                    e.symm.continuous.continuousOn fun _ hy ↦ hy.2)
    (fun ⟨n, i⟩ _ ⟨p, j⟩ _ hne ↦ by
      change Disjoint (m n i.down '' ball 0 1) (m p j.down '' ball 0 1); rw [hm, hm]
      refine (disjoint_image_iff e.injective).2 (RelCWComplex.disjoint_openCell_of_ne fun h ↦ ?_)
      obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 h
      exact hne (congrArg _ (ULift.down_injective (eq_of_heq hij))))
    (fun n i x hx ↦ by
      obtain ⟨_, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell n i.down
      obtain ⟨k, hk, j, _, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hJ ⟨x, hx, rfl⟩
      exact mem_iUnion₂.2 ⟨k, hk, mem_iUnion.2 ⟨⟨j⟩, hm ▸ mem_image_of_mem e hxj⟩⟩)
    (eq_univ_of_forall fun y ↦ by
      obtain ⟨n, i, hxi⟩ :=
        mem_iUnion₂.1 (CWComplex.union (C := (univ : Set A)) ▸ mem_univ (e.symm y))
      exact mem_iUnion₂.2 ⟨n, ⟨i⟩, hm ▸ ⟨e.symm y, hxi, e.apply_symm_apply y⟩⟩)
private lemma finCwOfHomeo {A : Type u} {B : Type (max u w)} [TopologicalSpace A]
    [TopologicalSpace B] [hA : CWComplex (univ : Set A)]
    [hFinA : RelCWComplex.Finite (univ : Set A)] (e : A ≃ₜ B) :
    let _ := cwOfHomeo e; RelCWComplex.Finite (univ : Set B) :=
  let _ := cwOfHomeo e
  { eventually_isEmpty_cell := ev_ulift hFinA
    finite_cell := fun n ↦ @Finite.of_equiv _ _ (hFinA.finite_cell n) Equiv.ulift.symm }
section FiniteCWOps
variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [Finite ι]
  [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
  [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
/-- Any finite `IndexedTopJoin` of finite Hausdorff CW complexes is compact. -/
instance instCompactSpaceOfCW : CompactSpace (IndexedTopJoin X) :=
  let _ : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X i))))
  compactSpace
/-- Canonical finite CW-complex structure on `univ : Set (IndexedTopJoin X)` for a finite family
of finite Hausdorff CW complexes. -/
@[instance_reducible] noncomputable def cwComplexUniv :
    CWComplex (univ : Set (IndexedTopJoin X)) :=
  let ne := idxFin ι; let P := finJoinCW ne.1 (fun i ↦ X (ne.2 i))
  let _ := P.top; let _ := P.cw; let _ := P.fin
  cwOfHomeo.{u, w} (P.homeo.trans (equivHomeomorph ne.2))
attribute [instance] cwComplexUniv
/-- The canonical CW-complex structure `IndexedTopJoin.cwComplexUniv` on `IndexedTopJoin X` is
finite. -/
instance finite_cwComplexUniv : RelCWComplex.Finite (univ : Set (IndexedTopJoin X)) :=
  let ne := idxFin ι; let P := finJoinCW ne.1 (fun i ↦ X (ne.2 i))
  let _ := P.top; let _ := P.cw; let _ := P.fin
  finCwOfHomeo.{u, w} (P.homeo.trans (equivHomeomorph ne.2))
/-- Any finite indexed join of finite Hausdorff CW complexes has finite CW type. -/
theorem finiteCWType_of_cwComplex : TauCeti.FiniteCWType (IndexedTopJoin X) :=
  (Homeomorph.Set.univ (IndexedTopJoin X)).symm.finiteCWType
end FiniteCWOps
/-- Any finite indexed join of spaces of finite CW type has finite CW type. -/
instance instFiniteCWType {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    [Finite ι] [∀ i, TauCeti.FiniteCWType (X i)] : TauCeti.FiniteCWType (IndexedTopJoin X) := by
  classical
  choose Y _ _ C _ _ he using fun i : ι ↦ TauCeti.FiniteCWType.exists_homotopyEquiv (X := X i)
  let _ (i : ι) := CWComplex.univOfSubtype (C i)
  let _ (i : ι) := CWComplex.finite_univOfSubtype (C i)
  have _ := (Homeomorph.Set.univ (IndexedTopJoin fun i ↦ C i)).symm.finiteCWType
  exact (homotopyEquivCongr fun i ↦ Classical.choice (he i)).finiteCWType
section Subcomplex
variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [Finite ι]
  [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
  [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
private noncomputable def subOfHomeo {A : Type u} {B : Type (max u w)}
    [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
    [hA : CWComplex (univ : Set A)] [hFinA : RelCWComplex.Finite (univ : Set A)]
    (e : A ≃ₜ B) (E : Subcomplex (univ : Set A)) (S : Set B) (hS : e '' (E : Set A) = S) :
    let _ := cwOfHomeo.{u, w} e; Subcomplex (univ : Set B) :=
  let _ := cwOfHomeo.{u, w} e
  have hm {m} {c : RelCWComplex.cell (univ : Set B) m} {T : Set (Fin m → ℝ)} :
      RelCWComplex.map (C := (univ : Set B)) m c '' T =
        e '' (RelCWComplex.map (C := (univ : Set A)) m c.down '' T) := by
    change ((RelCWComplex.map m c.down).trans e.toEquiv.toPartialEquiv) '' T = _
    rw [PartialEquiv.coe_trans, image_comp]; rfl
  CWComplex.Subcomplex.mk' (univ : Set B) S
    (fun m ↦ {c : RelCWComplex.cell (univ : Set B) m | c.down ∈ E.I m})
    (fun m ⟨c, hc⟩ ↦ by rw [← hS]; change RelCWComplex.map (C := (univ : Set B)) m c '' _ ⊆ _
                        rw [hm]; exact image_mono (E.closedCell_subset_of_mem hc))
    (by rw [← hS]; ext z; refine ⟨fun hz ↦ ?_, fun ⟨x, hxE, hxz⟩ ↦ ?_⟩
        · obtain ⟨m, ⟨c, hc⟩, hzc⟩ := mem_iUnion₂.1 hz
          change z ∈ RelCWComplex.map (C := (univ : Set B)) m c '' _ at hzc
          rw [hm] at hzc; obtain ⟨y, hy, rfl⟩ := hzc
          exact mem_image_of_mem e (E.openCell_subset_of_mem hc hy)
        · obtain ⟨m, ⟨i, hi⟩, hxi⟩ := mem_iUnion₂.1 (CWComplex.Subcomplex.union (E := E) ▸ hxE)
          exact mem_iUnion₂.2 ⟨m, ⟨⟨i⟩, hi⟩, hxz ▸ by
            change e x ∈ RelCWComplex.map (C := (univ : Set B)) m ⟨i⟩ '' _
            rw [hm]; exact mem_image_of_mem e hxi⟩)
/-- The **subjoin subcomplex** `*_{i : ι} A_i` of `IndexedTopJoin X` associated to a family of
subcomplexes `A : ∀ i, CWComplex.Subcomplex (univ : Set (X i))`, with underlying set
`IndexedTopJoin.subjoin (fun i ↦ (A i : Set (X i)))`. -/
noncomputable def subjoinSubcomplex (A : ∀ i : ι, Subcomplex (univ : Set (X i))) :
    Subcomplex (univ : Set (IndexedTopJoin X)) :=
  let ne := idxFin ι; let P := finJoinCW ne.1 (fun i ↦ X (ne.2 i))
  let _ := P.top; let _ := P.t2; let _ := P.cw; let _ := P.fin
  subOfHomeo (P.homeo.trans (equivHomeomorph ne.2)) (P.sub fun i ↦ A (ne.2 i))
    (subjoin fun i ↦ (A i : Set (X i))) (by
      change ((equivHomeomorph ne.2) ∘ P.homeo) '' _ = _; rw [image_comp, P.sub_img]
      ext z; rw [← (equivHomeomorph ne.2).apply_symm_apply z,
        (equivHomeomorph ne.2).injective.mem_set_image, equiv_mem_sub])
@[simp, norm_cast, grind =] theorem coe_subjoinSubcomplex
    (A : ∀ i : ι, Subcomplex (univ : Set (X i))) :
    (subjoinSubcomplex A : Set (IndexedTopJoin X)) = subjoin (fun i ↦ (A i : Set (X i))) := by rfl
@[simp, grind =] theorem subjoinSubcomplex_bot :
    subjoinSubcomplex (fun i : ι ↦ (⊥ : Subcomplex (univ : Set (X i)))) = ⊥ :=
  SetLike.coe_injective (by simp)
@[simp, grind =] theorem subjoinSubcomplex_top :
    subjoinSubcomplex (fun i : ι ↦ (⊤ : Subcomplex (univ : Set (X i)))) = ⊤ :=
  SetLike.coe_injective (by simp)
theorem subjoinSubcomplex_mono {A B : ∀ i : ι, Subcomplex (univ : Set (X i))}
    (h : ∀ i, A i ≤ B i) : subjoinSubcomplex A ≤ subjoinSubcomplex B :=
  SetLike.coe_subset_coe.1 (subjoin_mono h)
theorem subjoinSubcomplex_inf (A B : ∀ i : ι, Subcomplex (univ : Set (X i))) :
    subjoinSubcomplex (fun i ↦ A i ⊓ B i) = subjoinSubcomplex A ⊓ subjoinSubcomplex B :=
  SetLike.coe_injective (by simp [subjoin_inter])
@[simp, grind =] theorem subjoinSubcomplex_sup_at [DecidableEq ι]
    (A : ∀ i : ι, Subcomplex (univ : Set (X i))) (i : ι)
    (B₁ B₂ : Subcomplex (univ : Set (X i))) :
    subjoinSubcomplex (Function.update A i (B₁ ⊔ B₂)) =
      subjoinSubcomplex (Function.update A i B₁) ⊔
        subjoinSubcomplex (Function.update A i B₂) := by
  exact SetLike.coe_injective <| by
    have hcoe (S : Subcomplex (univ : Set (X i))) : (fun j ↦ (Function.update A i S j :
        Set (X j))) = Function.update (fun j ↦ (A j : Set (X j))) i (S : Set (X i)) :=
      funext fun j ↦ by by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
    simp [hcoe]
/-- Canonical homeomorphism
`IndexedTopJoin (fun i ↦ A i) ≃ₜ (subjoinSubcomplex A : Set (IndexedTopJoin X))`. -/
def subjoinSubcomplexHomeomorph (A : ∀ i : ι, Subcomplex (univ : Set (X i))) :
    IndexedTopJoin (fun i ↦ A i) ≃ₜ (subjoinSubcomplex A : Set (IndexedTopJoin X)) :=
  have : ∀ i, CompactSpace (A i) := fun i ↦
    isCompact_iff_compactSpace.mp (CWComplex.isCompact_of_finite (C := (A i : Set (X i))))
  (subjoinHomeomorph (fun i ↦ (A i : Set (X i)))).trans
    (Homeomorph.setCongr (coe_subjoinSubcomplex A).symm)
theorem coe_subjoinSubcomplexHomeomorph_apply (A : ∀ i : ι, Subcomplex (univ : Set (X i)))
    (w : IndexedTopJoin (fun i ↦ A i)) : (subjoinSubcomplexHomeomorph A w : IndexedTopJoin X) =
      map (fun i ↦ ContinuousMap.subtypeVal (A i : Set (X i))) w := by rfl
end Subcomplex

/-! ### 5. Domain-Authentic Non-Vacuity and Empty-Factor Boundary Witnesses -/
/-- Positive `[Nontrivial]` non-vacuity witness on `*_{i : Fin 3} S¹` (with `S¹` equipped with
`TauCeti.sphereCWComplex`): `IndexedTopJoin (fun _ : Fin 3 ↦ S¹)` is nontrivial, homeomorphic to
`S⁵`, carries `cwComplexUniv` and `TauCeti.FiniteCWType`, and admits `⊥ < E < ⊤`. -/
theorem nontrivial_cwComplex_circle_join_witness :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := TauCeti.sphereCWComplex h2
    have _ : RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.finite_sphereCWComplex h2
    let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let _ : CWComplex (univ : Set S1) := CWComplex.univOfSubtype S1
    have _ : RelCWComplex.Finite (univ : Set S1) := CWComplex.finite_univOfSubtype S1
    let E₀ : Subcomplex (univ : Set S1) := RelCWComplex.skeletonLT (univ : Set S1) 1
    let topS : Fin 3 → Subcomplex (univ : Set S1) := fun _ ↦ ⊤
    let F : Fin 3 → Subcomplex (univ : Set S1) := Function.update topS 0 E₀
    Nontrivial (IndexedTopJoin (fun _ : Fin 3 ↦ S1)) ∧
      Nonempty (IndexedTopJoin (fun _ : Fin 3 ↦ S1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) ∧
      RelCWComplex.Finite (univ : Set (IndexedTopJoin (fun _ : Fin 3 ↦ S1))) ∧
      TauCeti.FiniteCWType (IndexedTopJoin (fun _ : Fin 3 ↦ S1)) ∧
      (⊥ < subjoinSubcomplex F ∧ subjoinSubcomplex F < ⊤) ∧
      (subjoinSubcomplex (Function.update topS (0 : Fin 3) (E₀ ⊔ ⊤)) =
          subjoinSubcomplex (Function.update topS (0 : Fin 3) E₀) ⊔
            subjoinSubcomplex (Function.update topS (0 : Fin 3) ⊤) ∧
        subjoinSubcomplex (fun i ↦ F i ⊓ topS i) =
          subjoinSubcomplex F ⊓ subjoinSubcomplex topS) := by
  intro h2 _ _ S1 _ _ E₀ topS F
  let p := TauCeti.spherePole h2; have hp := TauCeti.spherePole_mem_sphere h2
  have : Nonempty S1 := ⟨⟨p, hp⟩⟩
  have hbot_lt : ⊥ < subjoinSubcomplex F := lt_of_le_of_ne bot_le fun h ↦ by
    obtain ⟨x, hx⟩ := CWComplex.exists_mem_skeletonLT_one (C := (univ : Set S1)) ⟨⟨p, hp⟩, ⟨⟩⟩
    have hx' : (inl 0 x : IndexedTopJoin fun _ : Fin 3 ↦ S1) ∈ subjoin fun i ↦ (F i : Set S1) :=
      inl_mem_subjoin_iff.2 (by simpa [F, topS] using hx)
    rw [← coe_subjoinSubcomplex, ← h] at hx'; simp at hx'
  have hlt_top : subjoinSubcomplex F < ⊤ := lt_of_le_of_ne le_top fun h ↦ by
    have hin : (inl 0 (⟨-p, by simpa [S1, mem_sphere_zero_iff_norm] using hp⟩ : S1) :
        IndexedTopJoin fun _ : Fin 3 ↦ S1) ∈ (subjoinSubcomplex F : Set _) := h ▸ mem_univ _
    rw [coe_subjoinSubcomplex, inl_mem_subjoin_iff] at hin
    obtain ⟨m, hm, j, hzm⟩ := CWComplex.mem_skeletonLT_iff.1 (by simpa [F, topS] using hin)
    rw [← (CWComplex.univOfSubtypeCellEquiv S1 m).symm_apply_apply j,
      CWComplex.openCell_univOfSubtype] at hzm
    have hmem : -p ∈ (RelCWComplex.skeletonLT S1 1 : Set _) :=
      CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, _, hzm⟩
    rw [TauCeti.skeletonLT_sphereCWComplex h2 (k := 1) le_rfl (by norm_num),
      mem_singleton_iff] at hmem; change -p = p at hmem
    have hp0 : TauCeti.spherePole h2 = 0 := (smul_eq_zero.1 (show (2 : ℝ) • p = 0 by
      rw [two_smul]; nth_rw 1 [← hmem]; exact neg_add_cancel p)).resolve_left two_ne_zero
    simp [hp0] at hp
  exact ⟨inferInstance, ⟨topJoinFinSuccHomeomorph.symm.trans ((TopJoin.congrHomeomorph
    (topJoinFinSuccHomeomorph.symm.trans (TopJoin.congrHomeomorph (uniqueHomeomorph
      (X := fun _ : Fin 1 ↦ S1)) (Homeomorph.refl _))) (Homeomorph.refl _)).trans
    ((TopJoin.congrHomeomorph (Metric.sphereJoinHomeomorph 2 2) (Homeomorph.refl _)).trans
      (Metric.sphereJoinHomeomorph 4 2)))⟩, finite_cwComplexUniv, inferInstance,
    ⟨hbot_lt, hlt_top⟩, ⟨subjoinSubcomplex_sup_at topS 0 E₀ ⊤, subjoinSubcomplex_inf F topS⟩⟩
/-- Boundary witness covering empty index types, all-empty factor families, and mixed
nonempty/empty factor families (`Bool → Type` with `X false = PEmpty` and `X true = S¹`). -/
theorem empty_and_mixed_empty_join_witness :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := TauCeti.sphereCWComplex h2
    have _ : RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.finite_sphereCWComplex h2
    let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let cwS1 : CWComplex (univ : Set S1) := CWComplex.univOfSubtype S1
    have finS1 : RelCWComplex.Finite (univ : Set S1) := CWComplex.finite_univOfSubtype S1
    let Y : Bool → Type := fun | false => PEmpty | true => S1
    let _ : ∀ b, TopologicalSpace (Y b) := fun | false => inferInstance | true => inferInstance
    let _ : ∀ b, T2Space (Y b) := fun | false => inferInstance | true => inferInstance
    let _ : ∀ b, CWComplex (univ : Set (Y b)) :=
      fun | false => CWComplex.ofDiscreteTopology | true => cwS1
    have _ : ∀ b, RelCWComplex.Finite (univ : Set (Y b)) :=
      fun | false => TauCeti.finite_univ_of_discreteTopology | true => finS1
    IsEmpty (IndexedTopJoin (fun _ : Fin 0 ↦ S1)) ∧
      IsEmpty (IndexedTopJoin (fun _ : Fin 3 ↦ PEmpty.{u + 1})) ∧
      Nonempty (IndexedTopJoin Y) ∧ CompactSpace (IndexedTopJoin Y) ∧
      Nonempty (IndexedTopJoin Y ≃ₜ S1) ∧
      RelCWComplex.Finite (univ : Set (IndexedTopJoin Y)) ∧
      TauCeti.FiniteCWType (IndexedTopJoin Y) := by
  intro h2 _ _ S1 cwS1 finS1 Y topY _ cwY finY
  have _ (b) : CompactSpace (Y b) := let _ := cwY b; have _ := finY b
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (Y b))))
  let _ (b : {b : Bool // b ≠ true}) : TopologicalSpace (Y b.val) := topY b.val
  have _ : IsEmpty (IndexedTopJoin fun b : {b : Bool // b ≠ true} ↦ Y b.val) :=
    isEmpty_of_forall fun ⟨b, hb⟩ ↦ by cases b <;> [exact inferInstance; exact absurd rfl hb]
  exact ⟨inferInstance, isEmpty_of_forall (fun _ ↦ inferInstance), nonempty_iff.2 ⟨true,
    ⟨⟨TauCeti.spherePole h2, TauCeti.spherePole_mem_sphere h2⟩⟩⟩, instCompactSpaceOfCW,
    ⟨(topJoinSubtypeNeHomeomorph (X := Y) true).symm.trans (TopJoin.homeomorphEmptyLeft.trans
      Homeomorph.ulift.{0})⟩, finite_cwComplexUniv, finiteCWType_of_cwComplex⟩
end IndexedTopJoin
end
