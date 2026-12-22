/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.CellExhaustion
public import PaperLib.Analysis.AnalyticOMinimality.RolleTransversality

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Khovanskii–Rolle Uniform Fiber Finiteness

Proves the uniform Khovanskii–Rolle connected-component finiteness theorem for intersections of
definable families in an o-minimal structure `D : Real.OMinimalStructure` with finitely many
`D`-definable `C¹` nowhere-vanishing Rolle leaves:

1. `HasBoundedComponents N S`: finite connected-component bound predicate and closure lemmas.
2. `gramMatrix`, `gramDet`: Gram-matrix determinant characterization of linear independence and
   span membership in `Fin m → ℝ`, making rank and critical loci first-order definable.
3. `exists_morse_perturbation`: Fubini / Haar-measure Morse perturbation lemma producing a linear
   perturbation `v` whose critical locus has empty interior.
4. `khovanskii_rolle_uniform_fibers`: uniform bound `N` on the number of connected components of
   the fibers `{y : Fin n → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}` across all
   parameters `w : Fin p → ℝ`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

/-! ### Bounded Connected Components -/

/-- A subset `S` of a topological space has at most `N` connected components, witnessed by a
hitting `Finset` of cardinality `≤ N`. -/
def HasBoundedComponents {E : Type*} [TopologicalSpace E] (N : ℕ) (S : Set E) : Prop :=
  ∃ s : Finset E, s.card ≤ N ∧ (s : Set E) ⊆ S ∧
    ∀ x ∈ S, ∃ y ∈ s, y ∈ connectedComponentIn S x

@[simp]
theorem hasBoundedComponents_empty {E : Type*} [TopologicalSpace E] (N : ℕ) :
    HasBoundedComponents N (∅ : Set E) :=
  ⟨∅, Nat.zero_le N, by simp, fun _ hx ↦ False.elim hx⟩

@[simp]
theorem hasBoundedComponents_zero_iff {E : Type*} [TopologicalSpace E] {S : Set E} :
    HasBoundedComponents 0 S ↔ S = ∅ := by
  constructor
  · rintro ⟨s, hcard, -, hcov⟩
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨y, hy, -⟩ := hcov x hx
    simp [hs] at hy
  · rintro rfl; exact hasBoundedComponents_empty 0

theorem HasBoundedComponents.mono_nat {E : Type*} [TopologicalSpace E] {N M : ℕ} {S : Set E}
    (hNM : N ≤ M) (h : HasBoundedComponents N S) : HasBoundedComponents M S := by
  obtain ⟨s, hcard, hsub, hcov⟩ := h
  exact ⟨s, hcard.trans hNM, hsub, hcov⟩

theorem hasBoundedComponents_one_of_isPreconnected {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsPreconnected S) : HasBoundedComponents 1 S := by
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy⟩ := hne
    refine ⟨{y}, by simp, by simpa using hy, fun x hx ↦ ⟨y, by simp, ?_⟩⟩
    exact hS.subset_connectedComponentIn hx Subset.rfl hy
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact hasBoundedComponents_empty 1

theorem hasBoundedComponents_one_of_subsingleton {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : S.Subsingleton) : HasBoundedComponents 1 S :=
  hasBoundedComponents_one_of_isPreconnected hS.isPreconnected

theorem HasBoundedComponents.union {E : Type*} [TopologicalSpace E] {N₁ N₂ : ℕ} {S₁ S₂ : Set E}
    (h₁ : HasBoundedComponents N₁ S₁) (h₂ : HasBoundedComponents N₂ S₂) :
    HasBoundedComponents (N₁ + N₂) (S₁ ∪ S₂) := by
  classical
  obtain ⟨s₁, hc₁, hsub₁, hcov₁⟩ := h₁
  obtain ⟨s₂, hc₂, hsub₂, hcov₂⟩ := h₂
  refine ⟨s₁ ∪ s₂, (Finset.card_union_le s₁ s₂).trans (Nat.add_le_add hc₁ hc₂), ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset_union hsub₁ hsub₂
  · intro x hx
    rcases hx with hx₁ | hx₂
    · obtain ⟨y, hy, hconn⟩ := hcov₁ x hx₁
      exact ⟨y, Finset.mem_union_left s₂ hy,
        connectedComponentIn_mono x Set.subset_union_left hconn⟩
    · obtain ⟨y, hy, hconn⟩ := hcov₂ x hx₂
      exact ⟨y, Finset.mem_union_right s₁ hy,
        connectedComponentIn_mono x Set.subset_union_right hconn⟩

theorem HasBoundedComponents.biUnion_finset {E ι : Type*} [TopologicalSpace E]
    (t : Finset ι) {f : ι → Set E} {N : ι → ℕ}
    (hf : ∀ i ∈ t, HasBoundedComponents (N i) (f i)) :
    HasBoundedComponents (∑ i ∈ t, N i) (⋃ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem HasBoundedComponents.iUnion_fin {E : Type*} [TopologicalSpace E] {r : ℕ}
    {f : Fin r → Set E} {N : Fin r → ℕ} (hf : ∀ i, HasBoundedComponents (N i) (f i)) :
    HasBoundedComponents (∑ i : Fin r, N i) (⋃ i : Fin r, f i) := by
  have h := HasBoundedComponents.biUnion_finset (Finset.univ : Finset (Fin r)) (fun i _ ↦ hf i)
  simpa using h

theorem HasBoundedComponents.image {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} {S : Set E} {N : ℕ} (hS : HasBoundedComponents N S)
    (hf : ContinuousOn f S) : HasBoundedComponents N (f '' S) := by
  classical
  obtain ⟨s, hc, hsub, hcov⟩ := hS
  refine ⟨s.image f, Finset.card_image_le.trans hc, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono hsub
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hconn⟩ := hcov x hx
    refine ⟨f y, Finset.mem_image_of_mem f hy, ?_⟩
    have hpc : IsPreconnected (f '' connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn.image f (hf.mono (connectedComponentIn_subset S x))
    have hsub' : f '' connectedComponentIn S x ⊆ f '' S :=
      Set.image_mono (connectedComponentIn_subset S x)
    exact hpc.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩ hsub'
      ⟨y, hconn, rfl⟩

theorem HasBoundedComponents.closure {E : Type*} [TopologicalSpace E] {S : Set E} {N : ℕ}
    (hS : HasBoundedComponents N S) : HasBoundedComponents N (_root_.closure S) := by
  obtain ⟨s, hc, hsub, hcov⟩ := hS
  have hS_eq : S = ⋃ y ∈ s, connectedComponentIn S y := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hconn⟩ := hcov x hx
      refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
      rw [← connectedComponentIn_eq hconn]
      exact mem_connectedComponentIn hx
    · intro hx
      obtain ⟨y, -, hxy⟩ := Set.mem_iUnion₂.mp hx
      exact connectedComponentIn_subset S y hxy
  have hcl_eq : _root_.closure S = ⋃ y ∈ s, _root_.closure (connectedComponentIn S y) := by
    classical
    have hbi : ∀ t : Finset E,
        _root_.closure (⋃ y ∈ t, connectedComponentIn S y) =
        ⋃ y ∈ t, _root_.closure (connectedComponentIn S y) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t _ ih =>
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, closure_union, ih]
    conv_lhs => rw [hS_eq]
    exact hbi s
  refine ⟨s, hc, hsub.trans subset_closure, fun x hx ↦ ?_⟩
  rw [hcl_eq] at hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  have hpc : IsPreconnected (_root_.closure (connectedComponentIn S y)) :=
    isPreconnected_connectedComponentIn.closure
  have hsub_cl : _root_.closure (connectedComponentIn S y) ⊆ _root_.closure S :=
    closure_mono (connectedComponentIn_subset S y)
  have hy_mem : y ∈ _root_.closure (connectedComponentIn S y) :=
    subset_closure (mem_connectedComponentIn (hsub hy))
  exact ⟨y, hy, hpc.subset_connectedComponentIn hxy hsub_cl hy_mem⟩

theorem HasBoundedComponents.of_hitting {E : Type*} [TopologicalSpace E] {S A : Set E} {N : ℕ}
    (hA : HasBoundedComponents N A) (hAS : A ⊆ S)
    (hhit : ∀ x ∈ S, (connectedComponentIn S x ∩ A).Nonempty) :
    HasBoundedComponents N S := by
  obtain ⟨s, hc, hsub, hcov⟩ := hA
  refine ⟨s, hc, hsub.trans hAS, fun x hx ↦ ?_⟩
  obtain ⟨a, ha_conn, haA⟩ := hhit x hx
  obtain ⟨y, hy, hy_conn⟩ := hcov a haA
  refine ⟨y, hy, ?_⟩
  have h1 : y ∈ connectedComponentIn S a := connectedComponentIn_mono a hAS hy_conn
  rwa [← connectedComponentIn_eq ha_conn] at h1

theorem HasBoundedComponents.of_connectedComponentIn_eq {E : Type*} [TopologicalSpace E]
    {S T : Set E} {N : ℕ} (hT : HasBoundedComponents N T) (hST : S ⊆ T)
    (heq : ∀ x ∈ S, connectedComponentIn S x = connectedComponentIn T x) :
    HasBoundedComponents N S := by
  classical
  obtain ⟨s, hc, hsub, hcov⟩ := hT
  let hit : E → Prop := fun y ↦ (connectedComponentIn T y ∩ S).Nonempty
  let pick : E → E := fun y ↦ if h : hit y then h.choose else y
  let s' : Finset E := (s.filter hit).image pick
  refine ⟨s', (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hc, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    have hyh : hit y := (Finset.mem_filter.mp hy).2
    simpa [pick, hyh] using hyh.choose_spec.2
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hcov x (hST hx)
    have hxy : x ∈ connectedComponentIn T y := by
      rw [← connectedComponentIn_eq hyx]; exact mem_connectedComponentIn (hST hx)
    have hyh : hit y := ⟨x, hxy, hx⟩
    refine ⟨pick y, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hy, hyh⟩), ?_⟩
    rw [heq x hx, connectedComponentIn_eq hyx]
    simpa [pick, hyh] using hyh.choose_spec.1

theorem HasBoundedComponents.inter_of_subsingleton {E : Type*} [TopologicalSpace E]
    {S T : Set E} {N : ℕ} (hS : HasBoundedComponents N S)
    (hsub_sing : ∀ x ∈ S, (connectedComponentIn S x ∩ T).Subsingleton) :
    HasBoundedComponents N (S ∩ T) := by
  classical
  obtain ⟨s, hc, hsub, hcov⟩ := hS
  let hit : E → Prop := fun y ↦ (connectedComponentIn S y ∩ T).Nonempty
  let pick : E → E := fun y ↦ if h : hit y then h.choose else y
  let s' : Finset E := (s.filter hit).image pick
  refine ⟨s', (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hc, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    have hyh : hit y := (Finset.mem_filter.mp hy).2
    have hspec := hyh.choose_spec
    have hpy : pick y = hyh.choose := by simp [pick, hyh]
    rw [hpy]
    exact ⟨connectedComponentIn_subset S y hspec.1, hspec.2⟩
  · intro x ⟨hxS, hxT⟩
    obtain ⟨y, hy, hyx⟩ := hcov x hxS
    have hxy : x ∈ connectedComponentIn S y := by
      rw [← connectedComponentIn_eq hyx]; exact mem_connectedComponentIn hxS
    have hyh : hit y := ⟨x, hxy, hxT⟩
    have hpick_eq : pick y = x := by
      have hspec := hyh.choose_spec
      have hpy : pick y = hyh.choose := by simp [pick, hyh]
      rw [hpy]
      exact hsub_sing y (hsub hy) hspec ⟨hxy, hxT⟩
    refine ⟨pick y, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hy, hyh⟩), ?_⟩
    rw [hpick_eq]
    exact mem_connectedComponentIn ⟨hxS, hxT⟩

theorem HasBoundedComponents.finite_connectedComponents {E : Type*} [TopologicalSpace E]
    {S : Set E} {N : ℕ} (hS : HasBoundedComponents N S) :
    (connectedComponentIn S '' S).Finite := by
  obtain ⟨s, -, -, hcov⟩ := hS
  refine (s.finite_toSet.image (connectedComponentIn S)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hcov x hx
  exact ⟨y, hy, (connectedComponentIn_eq hyx).symm⟩

/-! ### Gram Matrix and Linear Independence / Span Characterization -/

/-- Gram matrix `G_{a,b} = ⟨v a, v b⟩` of a family `v : Fin r → Fin m → ℝ`. -/
def gramMatrix {r m : ℕ} (v : Fin r → Fin m → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin m, v a i * v b i

/-- Gram determinant `det (gramMatrix v)` of a family `v : Fin r → Fin m → ℝ`. -/
noncomputable def gramDet {r m : ℕ} (v : Fin r → Fin m → ℝ) : ℝ :=
  (gramMatrix v).det

@[simp]
theorem gramMatrix_apply {r m : ℕ} (v : Fin r → Fin m → ℝ) (a b : Fin r) :
    gramMatrix v a b = ∑ i : Fin m, v a i * v b i := rfl

@[simp]
theorem gramDet_fin_zero {m : ℕ} (v : Fin 0 → Fin m → ℝ) : gramDet v = 1 := by
  simp [gramDet]

private lemma dotProduct_gramMatrix_mulVec {r m : ℕ} (v : Fin r → Fin m → ℝ) (c : Fin r → ℝ) :
    c ⬝ᵥ (gramMatrix v).mulVec c = ∑ i : Fin m, (∑ a : Fin r, c a * v a i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply]
  have h1 : ∀ a : Fin r, c a * ∑ b : Fin r, (∑ i : Fin m, v a i * v b i) * c b =
      ∑ i : Fin m, ∑ b : Fin r, (c a * v a i) * (c b * v b i) := fun a ↦ by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro b _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]

private lemma gramMatrix_mulVec_eq_zero_iff {r m : ℕ} (v : Fin r → Fin m → ℝ) (c : Fin r → ℝ) :
    (gramMatrix v).mulVec c = 0 ↔ ∑ a : Fin r, c a • v a = 0 := by
  constructor
  · intro h
    have hdot : ∑ i : Fin m, (∑ a : Fin r, c a * v a i) ^ 2 = 0 := by
      rw [← dotProduct_gramMatrix_mulVec, h, dotProduct_zero]
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hdot
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
  · intro h
    ext a
    simp only [Matrix.mulVec, dotProduct, gramMatrix_apply, Pi.zero_apply]
    calc ∑ b : Fin r, (∑ i : Fin m, v a i * v b i) * c b
      _ = ∑ i : Fin m, v a i * ∑ b : Fin r, c b * v b i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          ring
      _ = ∑ i : Fin m, v a i * 0 := by
          apply Finset.sum_congr rfl; intro i _
          have hi := congrFun h i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          rw [hi]
      _ = 0 := by simp

/-- A finite family of vectors in `Fin m → ℝ` is linearly independent iff its Gram determinant
is nonzero. -/
theorem linearIndependent_iff_gramDet_ne_zero {r m : ℕ} (v : Fin r → Fin m → ℝ) :
    LinearIndependent ℝ v ↔ gramDet v ≠ 0 := by
  have h1 : gramDet v = 0 ↔ ∃ c : Fin r → ℝ, c ≠ 0 ∧ ∑ a : Fin r, c a • v a = 0 := by
    rw [gramDet, ← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun c ↦ and_congr_right fun _ ↦ gramMatrix_mulVec_eq_zero_iff v c
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet
    obtain ⟨c, hcne, hsum⟩ := h1.mp hdet
    exact hcne (funext (hli c hsum))
  · intro hne c hsum
    by_contra hc
    have hcne : c ≠ 0 := fun h0 ↦ hc fun i ↦ congrFun h0 i
    exact hne (h1.mpr ⟨c, hcne, hsum⟩)

/-- For a linearly independent family `v : Fin r → Fin m → ℝ`, a vector `w` lies in `span(range v)`
iff the Gram determinant of `Fin.snoc v w` vanishes. -/
theorem mem_span_iff_gramDet_snoc_eq_zero {r m : ℕ} {v : Fin r → Fin m → ℝ}
    (hv : LinearIndependent ℝ v) (w : Fin m → ℝ) :
    w ∈ Submodule.span ℝ (Set.range v) ↔ gramDet (Fin.snoc v w) = 0 := by
  have hnot_li : gramDet (Fin.snoc v w) = 0 ↔ ¬ LinearIndependent ℝ (Fin.snoc v w) := by
    rw [linearIndependent_iff_gramDet_ne_zero, not_not]
  rw [hnot_li, Submodule.mem_span_range_iff_exists_fun ℝ]
  constructor
  · rintro ⟨c, hc⟩ hli
    have h0 := Fintype.linearIndependent_iff.mp hli (Fin.snoc c (-1)) (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul, hc, add_neg_cancel])
      (Fin.last r)
    simp at h0
  · intro hnot
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨d, hdsum, i₀, hi₀⟩ := hnot
    rw [Fin.sum_univ_castSucc] at hdsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hdsum
    have hlast : d (Fin.last r) ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hdsum
      have hcast := Fintype.linearIndependent_iff.mp hv (fun a ↦ d a.castSucc) hdsum
      refine Fin.lastCases ?_ (fun a ↦ hcast a) i₀ |> hi₀
      exact h0
    refine ⟨fun a ↦ -(d (Fin.last r))⁻¹ * d a.castSucc, ?_⟩
    ext j
    have hj := congrFun hdsum j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    have hmul : d (Fin.last r) * ∑ a : Fin r, (-(d (Fin.last r))⁻¹ * d a.castSucc) * v a j =
        d (Fin.last r) * w j := by
      rw [Finset.mul_sum]
      have hterm : ∀ a : Fin r, d (Fin.last r) * ((-(d (Fin.last r))⁻¹ * d a.castSucc) * v a j) =
          -(d a.castSucc * v a j) := fun a ↦ by
        have : d (Fin.last r) * (d (Fin.last r))⁻¹ = 1 := mul_inv_cancel₀ hlast
        calc d (Fin.last r) * ((-(d (Fin.last r))⁻¹ * d a.castSucc) * v a j)
          _ = -((d (Fin.last r) * (d (Fin.last r))⁻¹) * (d a.castSucc * v a j)) := by ring
          _ = -(d a.castSucc * v a j) := by rw [this, one_mul]
      simp_rw [hterm, Finset.sum_neg_distrib]
      linarith
    exact mul_left_cancel₀ hlast hmul

/-- For a square family `v : Fin m → Fin m → ℝ`, linear independence is equivalent to
`(Matrix.of v).det ≠ 0`. -/
theorem linearIndependent_iff_matrix_det_ne_zero {m : ℕ} (v : Fin m → Fin m → ℝ) :
    LinearIndependent ℝ v ↔ (Matrix.of v).det ≠ 0 := by
  rw [linearIndependent_iff_gramDet_ne_zero]
  have hG : gramMatrix v = Matrix.of v * (Matrix.of v).transpose := by
    ext a b; simp [gramMatrix, Matrix.mul_apply]
  rw [gramDet, hG, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact pow_ne_zero_iff two_ne_zero

/-! ### Definability of Determinants, Pullback 1-Forms, and Fiber Gradients -/

namespace OMinimalStructure

private lemma isDefinableFun_finset_sum {D : OMinimalStructure} {ι : Type*} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const hU 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma isDefinableFun_finset_prod {D : OMinimalStructure} {ι : Type*} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const hU 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ by simp [Finset.prod_insert ha]

private lemma isDefinableFun_det {D : OMinimalStructure} {n r : ℕ} {U : Set (Fin n → ℝ)}
    (hU : D.IsDefinable U) {M : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    (hM : ∀ a b, D.IsDefinableFun U (fun x ↦ M x a b)) :
    D.IsDefinableFun U (fun x ↦ (M x).det) := by
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))),
      D.IsDefinableFun U (fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin r, M x (σ a) a) :=
    fun σ _ ↦ (IsDefinableFun.const hU _).mul
      (isDefinableFun_finset_prod hU Finset.univ fun a _ ↦ hM (σ a) a)
  exact (isDefinableFun_finset_sum hU Finset.univ hterm).congr fun x _ ↦ by
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    simp [Units.smul_def, zsmul_eq_mul]

private lemma isDefinableFun_gramDet {D : OMinimalStructure} {n r m : ℕ} {U : Set (Fin n → ℝ)}
    (hU : D.IsDefinable U) {v : Fin r → (Fin n → ℝ) → Fin m → ℝ}
    (hv : ∀ a i, D.IsDefinableFun U (fun x ↦ v a x i)) :
    D.IsDefinableFun U (fun x ↦ gramDet (fun a ↦ v a x)) := by
  refine isDefinableFun_det hU fun a b ↦ ?_
  exact isDefinableFun_finset_sum hU Finset.univ fun i _ ↦ (hv a i).mul (hv b i)

private lemma update_append_natAdd {p m : ℕ} (z : Fin (p + m) → ℝ) (i : Fin m) (t : ℝ) :
    Function.update z (Fin.natAdd p i) t =
      Fin.append (splitLeft (p := p) (n := m) z)
        (Function.update (splitRight (p := p) (n := m) z) i t) := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · have hne : Fin.castAdd m a ≠ Fin.natAdd p i := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp only [Function.update_of_ne hne, Fin.append_left]; rfl
  · by_cases hb : b = i
    · subst hb; simp [Fin.append_right]
    · have hne : Fin.natAdd p b ≠ Fin.natAdd p i := by
        intro h; apply hb; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv; omega
      simp only [Function.update_of_ne hne, Function.update_of_ne hb, Fin.append_right]; rfl

private lemma hasDerivAt_update_single_coord {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ Function.update u i t) (Pi.single i (1 : ℝ)) (u i) := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h; simpa using hasDerivAt_id' (u j)
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const (u i) (u j)

private lemma partialDeriv_right_eq_fderiv_single {p m : ℕ} {V : Set (Fin (p + m) → ℝ)}
    {f : (Fin (p + m) → ℝ) → ℝ}
    (hVo : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ V})
    (hfc : ∀ w : Fin p → ℝ, ContDiffOn ℝ 1 (fun u ↦ f (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ V})
    {z : Fin (p + m) → ℝ} (hz : z ∈ V) (i : Fin m) :
    OMinimalStructure.partialDeriv (Fin.natAdd p i) f z =
      fderiv ℝ (fun u ↦ f (Fin.append (splitLeft (p := p) (n := m) z) u))
        (splitRight (p := p) (n := m) z) (Pi.single i 1) := by
  let w := splitLeft (p := p) (n := m) z
  let u := splitRight (p := p) (n := m) z
  have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by
    simpa [w, u, append_splitLeft_splitRight] using hz
  have hdiff : DifferentiableAt ℝ (fun u' ↦ f (Fin.append w u')) (Function.update u i (u i)) := by
    rw [Function.update_eq_self]
    exact ((hfc w).contDiffAt ((hVo w).mem_nhds huV)).differentiableAt one_ne_zero
  have hhd := hdiff.hasFDerivAt.comp_hasDerivAt (u i) (hasDerivAt_update_single_coord u i)
  have hEq : (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) =
      (fun t : ℝ ↦ f (Fin.append w (Function.update u i t))) :=
    funext fun t ↦ congrArg f (update_append_natAdd z i t)
  change deriv (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) (z (Fin.natAdd p i)) = _
  rw [hEq]
  have hzi : z (Fin.natAdd p i) = u i := rfl
  rw [hzi]
  simpa [Function.comp_def, Function.update_eq_self, u] using hhd.deriv

private lemma isDefinableFun_fderiv_single_right {D : OMinimalStructure} {p m : ℕ}
    {V : Set (Fin (p + m) → ℝ)} {f : (Fin (p + m) → ℝ) → ℝ}
    (hVo : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ V})
    (hf : D.IsDefinableFun V f)
    (hfc : ∀ w : Fin p → ℝ, ContDiffOn ℝ 1 (fun u ↦ f (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ V})
    (i : Fin m) :
    D.IsDefinableFun V (fun z ↦
      fderiv ℝ (fun u ↦ f (Fin.append (splitLeft (p := p) (n := m) z) u))
        (splitRight (p := p) (n := m) z) (Pi.single i 1)) := by
  have hdiff : ∀ z ∈ V, DifferentiableAt ℝ
      (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) (z (Fin.natAdd p i)) := by
    intro z hz
    let w := splitLeft (p := p) (n := m) z
    let u := splitRight (p := p) (n := m) z
    have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by
      simpa [w, u, append_splitLeft_splitRight] using hz
    have hd : DifferentiableAt ℝ (fun u' ↦ f (Fin.append w u')) (Function.update u i (u i)) := by
      rw [Function.update_eq_self]
      exact ((hfc w).contDiffAt ((hVo w).mem_nhds huV)).differentiableAt one_ne_zero
    have hEq : (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) =
        (fun t : ℝ ↦ f (Fin.append w (Function.update u i t))) :=
      funext fun t ↦ congrArg f (update_append_natAdd z i t)
    rw [hEq]
    exact (hd.hasFDerivAt.comp_hasDerivAt (u i)
      (hasDerivAt_update_single_coord u i)).differentiableAt
  exact (hf.partialDeriv_right hVo i hdiff).congr fun z hz ↦
    partialDeriv_right_eq_fderiv_single hVo hfc hz i

private lemma isDefinableFun_pullbackForm {D : OMinimalStructure} {p m n : ℕ}
    {V : Set (Fin (p + m) → ℝ)} {Ψ : (Fin (p + m) → ℝ) → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hVo : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ V})
    (hΨ_def : D.IsDefinableMap V Ψ)
    (hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ V})
    (ha_def : D.IsDefinableMap U a)
    (hmaps : ∀ z ∈ V, Ψ z ∈ U) (i : Fin m) :
    D.IsDefinableFun V (fun z ↦
      pullbackForm (fun u ↦ Ψ (Fin.append (splitLeft (p := p) (n := m) z) u)) a
        (splitRight (p := p) (n := m) z) i) := by
  have hcomp : ∀ l : Fin n, D.IsDefinableFun V (fun z ↦ a (Ψ z) l) :=
    fun l ↦ (ha_def.2 l).comp_map hΨ_def hmaps
  have hfd : ∀ l : Fin n, D.IsDefinableFun V (fun z ↦
      fderiv ℝ (fun u ↦ Ψ (Fin.append (splitLeft (p := p) (n := m) z) u))
        (splitRight (p := p) (n := m) z) (Pi.single i 1) l) := by
    intro l
    have hfl_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 1 (fun u ↦ Ψ (Fin.append w u) l)
        {u : Fin m → ℝ | Fin.append w u ∈ V} :=
      fun w ↦ (contDiffOn_pi.mp ((hΨ_cd w).of_le (by norm_num)) l)
    refine (isDefinableFun_fderiv_single_right hVo (hΨ_def.2 l) hfl_cd i).congr fun z hz ↦ ?_
    let w := splitLeft (p := p) (n := m) z
    let u := splitRight (p := p) (n := m) z
    have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by
      simpa [w, u, append_splitLeft_splitRight] using hz
    have hd : DifferentiableAt ℝ (fun u' ↦ Ψ (Fin.append w u')) u :=
      (((hΨ_cd w).of_le (by norm_num)).contDiffAt ((hVo w).mem_nhds huV)).differentiableAt
        one_ne_zero
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      l).hasFDerivAt.comp u hd.hasFDerivAt
    have hclm := congrArg (fun L ↦ L (Pi.single i (1 : ℝ))) hproj.fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      using hclm
  refine (isDefinableFun_finset_sum hΨ_def.1 Finset.univ fun l _ ↦
    (hcomp l).mul (hfd l)).congr fun z _ ↦ ?_
  simp only [pullbackForm_apply, append_splitLeft_splitRight]

/-! ### Morse Perturbation Lemma (Fubini + Haar Measure) -/

/-- **Morse Perturbation Lemma**: if `k < m`, `V ⊆ Fin m → ℝ` is open, `b j` are continuous
vector fields on `V` linearly independent at every point of `V`, and `g` is continuous on `V`,
then there exists `v : Fin m → ℝ` such that `{u ∈ V | g u + v ∈ span(range (b · u))}` has empty
interior. -/
theorem exists_morse_perturbation {m k : ℕ} (hkm : k < m) {V : Set (Fin m → ℝ)} (hV : IsOpen V)
    {b : Fin k → (Fin m → ℝ) → Fin m → ℝ} {g : (Fin m → ℝ) → Fin m → ℝ}
    (hb_cont : ∀ j, ContinuousOn (b j) V)
    (hb_lin : ∀ u ∈ V, LinearIndependent ℝ (fun j : Fin k ↦ b j u))
    (hg_cont : ContinuousOn g V) :
    ∃ v : Fin m → ℝ,
      interior {u ∈ V | g u + v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ b j u)} = ∅ := by
  let W : Set ((Fin m → ℝ) × (Fin m → ℝ)) := V ×ˢ Set.univ
  have hW_open : IsOpen W := hV.prod isOpen_univ
  let Φ : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦
    gramDet (Fin.snoc (fun j : Fin k ↦ b j p.1) (g p.1 + p.2))
  have hΦ_cont : ContinuousOn Φ W := by
    have hentry : ∀ a c : Fin (k + 1), ContinuousOn
        (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
          gramMatrix (Fin.snoc (fun j : Fin k ↦ b j p.1) (g p.1 + p.2)) a c) W := by
      have hvec : ∀ a : Fin (k + 1), ∀ i : Fin m, ContinuousOn
          (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
            Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j : Fin k ↦ b j p.1) (g p.1 + p.2) a i) W :=
        fun a i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) a
          · simp only [Fin.snoc_last, Pi.add_apply]
            have h1 : ContinuousOn (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ g p.1 i) W :=
              ((continuous_apply i).comp_continuousOn hg_cont).comp continuous_fst.continuousOn
                (fun _ hp ↦ hp.1)
            have h2 : ContinuousOn (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 i) W :=
              ((continuous_apply i).comp continuous_snd).continuousOn
            exact h1.add h2
          · simp only [Fin.snoc_castSucc]
            exact ((continuous_apply i).comp_continuousOn (hb_cont j)).comp
              continuous_fst.continuousOn (fun _ hp ↦ hp.1)
      intro a c
      simp only [gramMatrix_apply]
      exact continuousOn_finsetSum Finset.univ fun i _ ↦ (hvec a i).mul (hvec c i)
    simp only [Φ, gramDet]
    have hdet : ∀ p : (Fin m → ℝ) × (Fin m → ℝ),
        (gramMatrix (Fin.snoc (fun j : Fin k ↦ b j p.1) (g p.1 + p.2))).det =
        ∑ σ : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ a : Fin (k + 1),
            gramMatrix (Fin.snoc (fun j : Fin k ↦ b j p.1) (g p.1 + p.2)) (σ a) a := fun p ↦ by
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _; simp [Units.smul_def, zsmul_eq_mul]
    simp_rw [hdet]
    exact continuousOn_finsetSum Finset.univ fun σ _ ↦
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun a _ ↦ hentry (σ a) a)
  let E : Set ((Fin m → ℝ) × (Fin m → ℝ)) := {p ∈ W | Φ p = 0}
  have hE_meas : MeasurableSet E := by
    have hW_diff_open : IsOpen {p ∈ W | Φ p ≠ 0} :=
      hΦ_cont.isOpen_inter_preimage hW_open isOpen_ne
    have hEq : E = W \ {p ∈ W | Φ p ≠ 0} := by
      ext p; simp only [E, Set.mem_sdiff, mem_ofPred_eq, ne_eq, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩
    rw [hEq]
    exact hW_open.measurableSet.diff hW_diff_open.measurableSet
  have hae_u : ∀ᵐ u ∂(volume : Measure (Fin m → ℝ)),
      ∀ᵐ v ∂(volume : Measure (Fin m → ℝ)), (u, v) ∉ E := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [ae_iff]
    by_cases hu : u ∈ V
    · let S : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun j : Fin k ↦ b j u)
      have hS_ne_top : S ≠ ⊤ := by
        intro htop
        have hcard : (Set.range fun j : Fin k ↦ b j u).toFinset.card ≤ k := by
          classical
          have hsub : (Set.range fun j : Fin k ↦ b j u).toFinset ⊆
              Finset.univ.image (fun j : Fin k ↦ b j u) := by
            intro x hx
            rw [Set.mem_toFinset] at hx
            obtain ⟨j, rfl⟩ := hx
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          exact (Finset.card_le_card hsub).trans
            (Finset.card_image_le.trans (by simp))
        have hle : Module.finrank ℝ S ≤ k :=
          (finrank_span_le_card (Set.range fun j : Fin k ↦ b j u)).trans hcard
        rw [htop, finrank_top, Module.finrank_fin_fun] at hle
        omega
      have hvolS : (volume : Measure (Fin m → ℝ)) (S : Set (Fin m → ℝ)) = 0 :=
        Measure.addHaar_submodule volume S hS_ne_top
      have hslice : {v : Fin m → ℝ | ¬ (u, v) ∉ E} =
          (fun v ↦ g u + v) ⁻¹' (S : Set (Fin m → ℝ)) := by
        ext v
        simp only [not_not, mem_ofPred_eq, E, W, mem_prod, mem_univ, and_true, hu, true_and,
          mem_preimage, SetLike.mem_coe, S, Φ]
        exact (mem_span_iff_gramDet_snoc_eq_zero (hb_lin u hu) (g u + v)).symm
      rw [hslice, measure_preimage_add volume (g u) (S : Set (Fin m → ℝ)), hvolS]
    · have hslice : {v : Fin m → ℝ | ¬ (u, v) ∉ E} = ∅ := by
        ext v; simp [E, W, hu]
      rw [hslice, measure_empty]
  have hae_v : ∀ᵐ v ∂(volume : Measure (Fin m → ℝ)),
      ∀ᵐ u ∂(volume : Measure (Fin m → ℝ)), (u, v) ∉ E :=
    (Measure.ae_ae_comm hE_meas.compl).mp hae_u
  have hneBot : (ae (volume : Measure (Fin m → ℝ))).NeBot := by
    rw [MeasureTheory.ae_neBot]
    intro h0
    have hpos : (0 : ENNReal) < (volume : Measure (Fin m → ℝ)) Set.univ :=
      isOpen_univ.measure_pos volume Set.univ_nonempty
    simp [h0] at hpos
  obtain ⟨v, hv⟩ := hae_v.exists
  refine ⟨v, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hzero : (volume : Measure (Fin m → ℝ))
      {u ∈ V | g u + v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ b j u)} = 0 := by
    rw [ae_iff] at hv
    have hEq : {u ∈ V | g u + v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ b j u)} =
        {u : Fin m → ℝ | ¬ (u, v) ∉ E} := by
      ext u
      simp only [not_not, mem_ofPred_eq, E, W, mem_prod, mem_univ, and_true, Φ]
      exact and_congr_right fun hu ↦ mem_span_iff_gramDet_snoc_eq_zero (hb_lin u hu) (g u + v)
    rw [hEq]
    exact hv
  have hpos :=
    Measure.measure_pos_of_nonempty_interior (μ := (volume : Measure (Fin m → ℝ))) ⟨x, hx⟩
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Full-Dimensional Fiber Cell Exhaustion Helper -/

private lemma open_fiber_and_proper_of_dim_eq {D : OMinimalStructure} {p m : ℕ}
    {τ : CellType (p + m)} {C : Set (Fin (p + m) → ℝ)} (hC : D.IsSmoothCell 2 τ C)
    (hdim : (CellType.rightSuffix (p := p) (n := m) τ).dim = m) :
    (∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ C}) ∧
    ∃ ρ : (Fin (p + m) → ℝ) → ℝ,
      D.IsDefinableFun C ρ ∧
      (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρ (Fin.append w u))
        {u : Fin m → ℝ | Fin.append w u ∈ C}) ∧
      (∀ w : Fin p → ℝ, ∀ (v : Fin m → ℝ) (M : ℝ),
        IsCompact {u : Fin m → ℝ | Fin.append w u ∈ C ∧
          ρ (Fin.append w u) + ∑ i : Fin m, v i * u i ≤ M}) := by
  have hopen : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ C} := fun w ↦ by
    by_cases hne : {u : Fin m → ℝ | Fin.append w u ∈ C}.Nonempty
    · exact (hC.fiber_left w hne).isOpen_of_dim_eq hdim
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty
  obtain ⟨Vfam, -, ρ₀, -, -, hρ₀_def, hV_eq, -, -, -, -, hρ₀_cd, hρ₀_comp⟩ :=
    hC.exists_fiber_param_and_proper
  let σ := CellType.rightSuffix (p := p) (n := m) τ
  have hopenProj_cast : ∀ (y : Fin m → ℝ) (j : Fin σ.dim),
      σ.openProj y j = y (Fin.cast hdim j) := fun y j ↦ by
    have hidx : ∀ (σ' : CellType m) (h : σ'.dim = m) (i : Fin σ'.dim),
        σ'.coordIdx i = Fin.cast h i := fun σ' h i ↦ by
      obtain rfl := CellType.eq_allBand_of_dim_eq σ' h
      exact CellType.coordIdx_allBand m i
    exact congrArg y (hidx σ hdim j)
  let castMap : (Fin (p + m) → ℝ) → Fin (p + σ.dim) → ℝ := fun z ↦
    Fin.append (splitLeft (p := p) (n := m) z) (σ.openProj (splitRight (p := p) (n := m) z))
  have hcast_maps : ∀ z ∈ C, castMap z ∈ Vfam := fun z hz ↦ by
    have hz' : splitRight (p := p) (n := m) z ∈
        {y : Fin m → ℝ | Fin.append (splitLeft (p := p) (n := m) z) y ∈ C} := by
      simpa [append_splitLeft_splitRight] using hz
    have hmem : σ.openProj (splitRight (p := p) (n := m) z) ∈
        {u : Fin σ.dim → ℝ | Fin.append (splitLeft (p := p) (n := m) z) u ∈ Vfam} := by
      rw [hV_eq]; exact ⟨_, hz', rfl⟩
    exact hmem
  have hcast_def : D.IsDefinableMap C castMap := by
    refine ⟨hC.isDefinable, fun k ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k⟩
    · exact (IsDefinableFun.proj hC.isDefinable (Fin.castAdd m a)).congr fun z _ ↦ by
        simp only [castMap, Fin.append_left]; rfl
    · exact (IsDefinableFun.proj hC.isDefinable (Fin.natAdd p (Fin.cast hdim b))).congr fun z _ ↦ by
        simp only [castMap, Fin.append_right, hopenProj_cast]; rfl
  let ρ : (Fin (p + m) → ℝ) → ℝ := fun z ↦ ρ₀ (castMap z)
  refine ⟨hopen, ρ, hρ₀_def.comp_map hcast_def hcast_maps, ?_, ?_⟩
  · intro w
    have h1 : ContDiffOn ℝ 2 (fun u : Fin m → ℝ ↦ σ.openProj u)
        {u : Fin m → ℝ | Fin.append w u ∈ C} := (σ.contDiff_openProj.of_le le_top).contDiffOn
    have hcomp := (hρ₀_cd w).comp h1 fun u hu ↦ by
      rw [hV_eq w]; exact ⟨u, hu, rfl⟩
    exact hcomp.congr fun u _ ↦ by simp [ρ, castMap]
  · intro w v M
    let v' : Fin σ.dim → ℝ := fun j ↦ v (Fin.cast hdim j)
    let K : Set (Fin σ.dim → ℝ) :=
      {u : Fin σ.dim → ℝ | Fin.append w u ∈ Vfam ∧ ρ₀ (Fin.append w u) + ∑ j, v' j * u j ≤ M}
    have hK_comp : IsCompact K := hρ₀_comp w v' M
    let back : (Fin σ.dim → ℝ) → Fin m → ℝ := fun u i ↦ u (Fin.cast hdim.symm i)
    have hback_cont : Continuous back :=
      continuous_pi fun i ↦ continuous_apply (Fin.cast hdim.symm i)
    have hEq : {u : Fin m → ℝ | Fin.append w u ∈ C ∧
        ρ (Fin.append w u) + ∑ i : Fin m, v i * u i ≤ M} = back '' K := by
      ext y
      constructor
      · rintro ⟨hyC, hle⟩
        refine ⟨σ.openProj y, ⟨?_, ?_⟩, ?_⟩
        · change σ.openProj y ∈ {u | Fin.append w u ∈ Vfam}
          rw [hV_eq w]; exact ⟨y, hyC, rfl⟩
        · have hsum : ∑ j : Fin σ.dim, v' j * σ.openProj y j = ∑ i : Fin m, v i * y i := by
            refine Fintype.sum_equiv (finCongr hdim) _ _ fun j ↦ ?_
            simp [v', hopenProj_cast]
          simpa [ρ, castMap, hsum] using hle
        · ext i; simp [back, hopenProj_cast]
      · rintro ⟨u, ⟨huV, hle⟩, rfl⟩
        have hu_img : u ∈ σ.openProj '' {y : Fin m → ℝ | Fin.append w y ∈ C} := by
          rw [← hV_eq w]; exact huV
        obtain ⟨y, hyC, rfl⟩ := hu_img
        have hby : back (σ.openProj y) = y := by ext i; simp [back, hopenProj_cast]
        rw [hby]
        refine ⟨hyC, ?_⟩
        have hsum : ∑ j : Fin σ.dim, v' j * σ.openProj y j = ∑ i : Fin m, v i * y i := by
          refine Fintype.sum_equiv (finCongr hdim) _ _ fun j ↦ ?_
          simp [v', hopenProj_cast]
        simpa [ρ, castMap, hsum] using hle
    rw [hEq]
    exact hK_comp.image hback_cont

private lemma isClosed_connectedComponentIn_inter_leaves {m n k : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ} {U : Fin k → Set (Fin n → ℝ)}
    {a : Fin k → (Fin n → ℝ) → Fin n → ℝ} {L : Fin k → Set (Fin n → ℝ)}
    (hΨ : ContinuousOn Ψ V) (hmaps : ∀ j, MapsTo Ψ V (U j))
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j)) (p₀ : Fin m → ℝ) :
    IsClosed (((↑) : V → Fin m → ℝ) ⁻¹'
      connectedComponentIn {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j} p₀) := by
  let Z : Set (Fin m → ℝ) := {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j}
  have hZ_cl : IsClosed (((↑) : V → Fin m → ℝ) ⁻¹' Z) := by
    have hEq : ((↑) : V → Fin m → ℝ) ⁻¹' Z =
        ⋂ j : Fin k, (fun x : V ↦ (⟨Ψ x.val, hmaps j x.property⟩ : U j)) ⁻¹'
          (((↑) : U j → Fin n → ℝ) ⁻¹' L j) := by
      ext ⟨u, hu⟩; simp [Z]
    rw [hEq]
    refine isClosed_iInter fun j ↦ ?_
    have hcont_j : Continuous (fun x : V ↦ (⟨Ψ x.val, hmaps j x.property⟩ : U j)) :=
      (continuousOn_iff_continuous_domRestrict.mp hΨ).subtype_mk fun x ↦ hmaps j x.property
    exact (hL j).2.2.1.preimage hcont_j
  by_cases hp₀ : p₀ ∈ Z
  · have hcc_cl : IsClosed (((↑) : Z → Fin m → ℝ) ⁻¹' connectedComponentIn Z p₀) := by
      have hEq : ((↑) : Z → Fin m → ℝ) ⁻¹' connectedComponentIn Z p₀ =
          connectedComponent (⟨p₀, hp₀⟩ : Z) := by
        ext ⟨u, hu⟩
        rw [mem_preimage, connectedComponentIn_eq_image hp₀]
        exact ⟨fun ⟨y, hy, hyu⟩ ↦ (Subtype.ext hyu) ▸ hy, fun hu' ↦ ⟨⟨u, hu⟩, hu', rfl⟩⟩
      rw [hEq]
      exact isClosed_connectedComponent
    obtain ⟨F, hF_cl, hF_eq⟩ := isClosed_induced_iff.mp hcc_cl
    have hEq : ((↑) : V → Fin m → ℝ) ⁻¹' connectedComponentIn Z p₀ =
        (((↑) : V → Fin m → ℝ) ⁻¹' Z) ∩ (((↑) : V → Fin m → ℝ) ⁻¹' F) := by
      ext ⟨u, hu⟩
      simp only [mem_preimage, mem_inter_iff]
      constructor
      · intro hucc
        have huZ : u ∈ Z := connectedComponentIn_subset Z p₀ hucc
        have hmem : (⟨u, huZ⟩ : Z) ∈ ((↑) : Z → Fin m → ℝ) ⁻¹' connectedComponentIn Z p₀ := hucc
        rw [← hF_eq] at hmem
        exact ⟨huZ, hmem⟩
      · rintro ⟨huZ, huF⟩
        have hmem : (⟨u, huZ⟩ : Z) ∈ ((↑) : Z → Fin m → ℝ) ⁻¹' F := huF
        rw [hF_eq] at hmem
        exact hmem
    rw [hEq]
    exact hZ_cl.inter (hF_cl.preimage continuous_subtypeVal)
  · have hEq : ((↑) : V → Fin m → ℝ) ⁻¹' connectedComponentIn Z p₀ = ∅ := by
      rw [connectedComponentIn_eq_empty hp₀, preimage_empty]
    rw [hEq]
    exact isClosed_empty

/-! ### Lexicographic Induction for Khovanskii–Rolle Finiteness -/

/-- Master induction predicate `KH(m, k)`: uniform connected-component bound for `m`-dimensional
definable families pulled back through `C²` definable maps into `k` Rolle leaves. -/
private def KH (D : OMinimalStructure) (m k : ℕ) : Prop :=
  ∀ {p n : ℕ} {S Vfam : Set (Fin (p + m) → ℝ)}
    {Ψ : (Fin (p + m) → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)},
    D.IsDefinable S →
    D.IsDefinable Vfam →
    S ⊆ Vfam →
    (∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) →
    D.IsDefinableMap Vfam Ψ →
    (∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ Vfam}) →
    (∀ j, D.IsDefinable (U j)) →
    (∀ j, IsOpen (U j)) →
    (∀ j, D.IsDefinableMap (U j) (a j)) →
    (∀ j, ContDiffOn ℝ 1 (a j) (U j)) →
    (∀ j, ∀ y ∈ U j, a j y ≠ 0) →
    (∀ j, IsRolleLeaf (U j) (a j) (L j)) →
    (∀ j, ∀ z ∈ Vfam, Ψ z ∈ U j) →
    ∃ N : ℕ, ∀ w : Fin p → ℝ,
      HasBoundedComponents N
        {u : Fin m → ℝ | Fin.append w u ∈ S ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j}

/-- Helper: reduce a single `C²` cell `C ⊆ Vfam` of fiber dimension `d < m` to `KH D d k`. -/
private lemma kh_of_cell_dim_lt {D : OMinimalStructure} {m k p n : ℕ}
    (ih_m : ∀ m' < m, ∀ k', KH D m' k')
    {Vfam : Set (Fin (p + m) → ℝ)} {Ψ : (Fin (p + m) → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)}
    {τ : CellType (p + m)} {C : Set (Fin (p + m) → ℝ)}
    (hC : D.IsSmoothCell 2 τ C) (hCV : C ⊆ Vfam)
    (hdim_lt : (CellType.rightSuffix (p := p) (n := m) τ).dim < m)
    (hΨ_def : D.IsDefinableMap Vfam Ψ)
    (hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ Vfam})
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hmaps : ∀ j, ∀ z ∈ Vfam, Ψ z ∈ U j) :
    ∃ N : ℕ, ∀ w : Fin p → ℝ,
      HasBoundedComponents N
        {u : Fin m → ℝ | Fin.append w u ∈ C ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j} := by
  let d := (CellType.rightSuffix (p := p) (n := m) τ).dim
  obtain ⟨VfamC, Φ, -, hVC_def, hΦ_def, -, hVC_eq, hVC_open, hΦ_cd, hΦ_in, hΦ_inv, -, -⟩ :=
    hC.exists_fiber_param_and_proper
  let pairMap : (Fin (p + d) → ℝ) → Fin (p + m) → ℝ := fun z ↦
    Fin.append (splitLeft (p := p) (n := d) z) (Φ z)
  have hpair_maps : ∀ z ∈ VfamC, pairMap z ∈ Vfam := fun z hz ↦ by
    have hz' : Fin.append (splitLeft (p := p) (n := d) z)
        (splitRight (p := p) (n := d) z) ∈ VfamC := by simpa using hz
    have hmemC := (hΦ_in (splitLeft z) (splitRight z) hz').1
    exact hCV (by simpa [pairMap] using hmemC)
  have hpair_def : D.IsDefinableMap VfamC pairMap := by
    refine ⟨hVC_def, fun idx ↦ Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) idx⟩
    · exact (IsDefinableFun.proj hVC_def (Fin.castAdd d a')).congr fun z _ ↦ by
        simp only [pairMap, Fin.append_left]; rfl
    · exact (hΦ_def.2 b').congr fun z _ ↦ by simp [pairMap, Fin.append_right]
  let Ψ' : (Fin (p + d) → ℝ) → Fin n → ℝ := fun z ↦ Ψ (pairMap z)
  have hΨ'_def : D.IsDefinableMap VfamC Ψ' := hΨ_def.comp hpair_def hpair_maps
  have hΨ'_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ' (Fin.append w u))
      {u : Fin d → ℝ | Fin.append w u ∈ VfamC} := fun w ↦ by
    have hcomp := (hΨ_cd w).comp (hΦ_cd w) fun u hu ↦ hCV (hΦ_in w u hu).1
    exact hcomp.congr fun u _ ↦ by simp [Ψ', pairMap]
  obtain ⟨N, hN⟩ := ih_m d hdim_lt k hVC_def hVC_def subset_rfl hVC_open hΨ'_def hΨ'_cd
    hU_def hU_open ha_def ha_cd ha_nz hL (fun j z hz ↦ hmaps j _ (hpair_maps z hz))
  refine ⟨N, fun w ↦ ?_⟩
  have hEq : {x : Fin m → ℝ | Fin.append w x ∈ C ∧ ∀ j : Fin k, Ψ (Fin.append w x) ∈ L j} =
      (fun u ↦ Φ (Fin.append w u)) ''
        {u : Fin d → ℝ | Fin.append w u ∈ VfamC ∧ ∀ j : Fin k, Ψ' (Fin.append w u) ∈ L j} := by
    ext x
    constructor
    · rintro ⟨hxC, hxL⟩
      let u := (CellType.rightSuffix (p := p) (n := m) τ).openProj x
      have hΦu : Φ (Fin.append w u) = x := hΦ_inv w x hxC
      have huV : Fin.append w u ∈ VfamC := by
        change u ∈ {u' : Fin d → ℝ | Fin.append w u' ∈ VfamC}
        rw [hVC_eq w]
        exact ⟨x, hxC, rfl⟩
      exact ⟨u, ⟨huV, by simpa [Ψ', pairMap, hΦu] using hxL⟩, hΦu⟩
    · rintro ⟨u, ⟨huV, huL⟩, rfl⟩
      exact ⟨(hΦ_in w u huV).1, by simpa [Ψ', pairMap] using huL⟩
  rw [hEq]
  exact (hN w).image ((hΦ_cd w).continuousOn.mono fun _ hu ↦ hu.1)

/-- Helper: reduce a definable set `A ⊆ Vfam` to cells using `exists_cellPartition_smooth`,
handling lower-dimensional cells via `ih_m` and full-dimensional cells via `hfull`. -/
private lemma kh_of_cells_split {D : OMinimalStructure} {m k p n : ℕ}
    (ih_m : ∀ m' < m, ∀ k', KH D m' k')
    {A Vfam : Set (Fin (p + m) → ℝ)} {Ψ : (Fin (p + m) → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)}
    (hA_def : D.IsDefinable A) (hAV : A ⊆ Vfam)
    (hΨ_def : D.IsDefinableMap Vfam Ψ)
    (hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ Vfam})
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hmaps : ∀ j, ∀ z ∈ Vfam, Ψ z ∈ U j)
    (hfull : ∀ (τ : CellType (p + m)) (C : Set (Fin (p + m) → ℝ)),
      D.IsSmoothCell 2 τ C → C ⊆ A →
      (CellType.rightSuffix (p := p) (n := m) τ).dim = m →
      ∃ N : ℕ, ∀ w : Fin p → ℝ,
        HasBoundedComponents N
          {u : Fin m → ℝ | Fin.append w u ∈ C ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j}) :
    ∃ N : ℕ, ∀ w : Fin p → ℝ,
      HasBoundedComponents N
        {u : Fin m → ℝ | Fin.append w u ∈ A ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j} := by
  classical
  obtain ⟨𝒟, h𝒟_part, h𝒟_compat⟩ := exists_cellPartition_smooth (D := D) (k := 2) le_rfl {A}
    (fun X hX ↦ by simp only [Finset.mem_singleton] at hX; subst hX; exact hA_def)
  let 𝒟A : Finset (Set (Fin (p + m) → ℝ)) := 𝒟.filter fun C ↦ C ⊆ A
  have hcell_bound : ∀ C ∈ 𝒟A, ∃ N : ℕ, ∀ w : Fin p → ℝ,
      HasBoundedComponents N
        {u : Fin m → ℝ | Fin.append w u ∈ C ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j} := by
    intro C hC_mem
    have hC𝒟 : C ∈ 𝒟 := (Finset.mem_filter.mp hC_mem).1
    have hCA : C ⊆ A := (Finset.mem_filter.mp hC_mem).2
    obtain ⟨τ, hτ⟩ := h𝒟_part.1 C hC𝒟
    have hle : (CellType.rightSuffix (p := p) (n := m) τ).dim ≤ m := CellType.dim_le _
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact kh_of_cell_dim_lt ih_m hτ (hCA.trans hAV) hlt hΨ_def hΨ_cd
        hU_def hU_open ha_def ha_cd ha_nz hL hmaps
    · exact hfull τ C hτ hCA heq
  choose Nfun hNfun using hcell_bound
  refine ⟨∑ C ∈ 𝒟A.attach, Nfun C.val C.property, fun w ↦ ?_⟩
  have hEq : {u : Fin m → ℝ | Fin.append w u ∈ A ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j} =
      ⋃ C ∈ 𝒟A.attach,
        {u : Fin m → ℝ | Fin.append w u ∈ C.val ∧ ∀ j : Fin k, Ψ (Fin.append w u) ∈ L j} := by
    ext u
    constructor
    · rintro ⟨huA, huL⟩
      have hcov : Fin.append w u ∈ ⋃ C ∈ 𝒟, C := h𝒟_part.2.2 ▸ Set.mem_univ _
      obtain ⟨C, hC𝒟, huC⟩ := Set.mem_iUnion₂.mp hcov
      have hCA : C ⊆ A := (h𝒟_compat C hC𝒟 A (Finset.mem_singleton_self A)).resolve_right
        fun hdisj ↦ Set.disjoint_left.mp hdisj huC huA
      exact Set.mem_iUnion₂.mpr ⟨⟨C, Finset.mem_filter.mpr ⟨hC𝒟, hCA⟩⟩, Finset.mem_attach _ _,
        huC, huL⟩
    · intro hu
      obtain ⟨C, -, huC, huL⟩ := Set.mem_iUnion₂.mp hu
      exact ⟨(Finset.mem_filter.mp C.property).2 huC, huL⟩
  rw [hEq]
  exact HasBoundedComponents.biUnion_finset 𝒟A.attach fun C _ ↦ hNfun C.val C.property w

/-- Proof of `KH D m k` by strong induction on `m` and `k`. -/
private lemma kh_all (D : OMinimalStructure) : ∀ m k, KH D m k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_m =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_k =>
      intro p n S Vfam Ψ U a L hS_def hV_def hSV hV_open hΨ_def hΨ_cd
        hU_def hU_open ha_def ha_cd ha_nz hL hmaps
      cases m with
      | zero =>
        exact ⟨1, fun _ ↦ hasBoundedComponents_one_of_subsingleton Set.subsingleton_of_subsingleton⟩
      | succ m' =>
        cases k with
        | zero =>
          refine kh_of_cells_split ih_m hS_def hSV hΨ_def hΨ_cd
            hU_def hU_open ha_def ha_cd ha_nz hL hmaps fun τ C hC _ _ ↦ ⟨1, fun w ↦ ?_⟩
          have hEq : {u : Fin (m' + 1) → ℝ |
              Fin.append w u ∈ C ∧ ∀ j : Fin 0, Ψ (Fin.append w u) ∈ L j} =
              {u : Fin (m' + 1) → ℝ | Fin.append w u ∈ C} := by ext u; simp
          rw [hEq]
          by_cases hne : {u : Fin (m' + 1) → ℝ | Fin.append w u ∈ C}.Nonempty
          · exact hasBoundedComponents_one_of_isPreconnected (hC.fiber_left w hne).isConnected.2
          · rw [Set.not_nonempty_iff_eq_empty.mp hne]
            exact hasBoundedComponents_empty 1
        | succ k' =>
          let b : Fin (k' + 1) → (Fin (p + (m' + 1)) → ℝ) → Fin (m' + 1) → ℝ := fun j z ↦
            pullbackForm (fun u ↦ Ψ (Fin.append (splitLeft (p := p) (n := m' + 1) z) u)) (a j)
              (splitRight (p := p) (n := m' + 1) z)
          have hb_def : ∀ j i, D.IsDefinableFun Vfam (fun z ↦ b j z i) := fun j i ↦
            isDefinableFun_pullbackForm hV_open hΨ_def hΨ_cd (ha_def j) (hmaps j) i
          have hgd_def : D.IsDefinableFun Vfam (fun z ↦ gramDet (fun j ↦ b j z)) :=
            isDefinableFun_gramDet hV_def hb_def
          let S_ind : Set (Fin (p + (m' + 1)) → ℝ) := {z ∈ S | gramDet (fun j ↦ b j z) ≠ 0}
          let S_dep : Set (Fin (p + (m' + 1)) → ℝ) := {z ∈ S | gramDet (fun j ↦ b j z) = 0}
          have hSind_def : D.IsDefinable S_ind := by
            have heq := IsDefinable.eq_fun hgd_def (IsDefinableFun.const hV_def 0)
            exact (hS_def.inter heq.compl).of_eq (by
              ext z; simp only [S_ind, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_and]
              exact ⟨fun ⟨hzS, hnot⟩ ↦ ⟨hzS, hnot (hSV hzS)⟩,
                fun ⟨hzS, hne⟩ ↦ ⟨hzS, fun _ ↦ hne⟩⟩)
          have hSdep_def : D.IsDefinable S_dep := by
            have heq := IsDefinable.eq_fun hgd_def (IsDefinableFun.const hV_def 0)
            exact (hS_def.inter heq).of_eq (by
              ext z; simp only [S_dep, mem_inter_iff, mem_ofPred_eq]
              exact ⟨fun ⟨hzS, _, h0⟩ ↦ ⟨hzS, h0⟩, fun ⟨hzS, h0⟩ ↦ ⟨hzS, hSV hzS, h0⟩⟩)
          have hbound_dep : ∃ N_dep : ℕ, ∀ w : Fin p → ℝ,
              HasBoundedComponents N_dep
                {u : Fin (m' + 1) → ℝ |
                  Fin.append w u ∈ S_dep ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} := by
            let pref (s : ℕ) (hs : s ≤ k' + 1) (z : Fin (p + (m' + 1)) → ℝ) :
                Fin s → Fin (m' + 1) → ℝ :=
              fun j ↦ b (Fin.castLE hs j) z
            let S_dep_r : Fin (k' + 1) → Set (Fin (p + (m' + 1)) → ℝ) := fun r ↦
              {z ∈ S | gramDet (pref r.val r.isLt.le z) ≠ 0 ∧
                  gramDet (pref (r.val + 1) r.isLt z) = 0}
            have hSdepr_def : ∀ r : Fin (k' + 1), D.IsDefinable (S_dep_r r) := fun r ↦ by
              have h1 := isDefinableFun_gramDet hV_def fun j i ↦ hb_def (Fin.castLE r.isLt.le j) i
              have h2 := isDefinableFun_gramDet hV_def fun j i ↦ hb_def (Fin.castLE r.isLt j) i
              have heq1 := IsDefinable.eq_fun h1 (IsDefinableFun.const hV_def 0)
              have heq2 := IsDefinable.eq_fun h2 (IsDefinableFun.const hV_def 0)
              exact ((hS_def.inter heq1.compl).inter heq2).of_eq (by
                ext z; simp only [S_dep_r, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_and]
                exact ⟨fun ⟨⟨hzS, h1'⟩, _, h2'⟩ ↦ ⟨hzS, h1' (hSV hzS), h2'⟩,
                  fun ⟨hzS, h1', h2'⟩ ↦ ⟨⟨hzS, fun _ ↦ h1'⟩, hSV hzS, h2'⟩⟩)
            have hbound_r : ∀ r : Fin (k' + 1), ∃ N : ℕ, ∀ w : Fin p → ℝ,
                HasBoundedComponents N
                  {u : Fin (m' + 1) → ℝ |
                    Fin.append w u ∈ S_dep_r r ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} := by
              intro r
              refine kh_of_cells_split ih_m (hSdepr_def r) (fun _ hz ↦ hSV hz.1) hΨ_def hΨ_cd
                hU_def hU_open ha_def ha_cd ha_nz hL hmaps fun τ C hC hCr hdim ↦ ?_
              have hC_open : ∀ w : Fin p → ℝ, IsOpen {u : Fin (m' + 1) → ℝ | Fin.append w u ∈ C} :=
                (open_fiber_and_proper_of_dim_eq hC hdim).1
              have hCV : C ⊆ Vfam := hCr.trans (fun _ hz ↦ hSV hz.1)
              let U' : Fin k' → Set (Fin n → ℝ) := fun j ↦ U (r.succAbove j)
              let a' : Fin k' → (Fin n → ℝ) → Fin n → ℝ := fun j ↦ a (r.succAbove j)
              let L' : Fin k' → Set (Fin n → ℝ) := fun j ↦ L (r.succAbove j)
              obtain ⟨N, hN⟩ := ih_k k' (Nat.lt_succ_self k') (U := U') (a := a') (L := L')
                hC.isDefinable hV_def hCV hV_open hΨ_def hΨ_cd
                (fun j ↦ hU_def (r.succAbove j)) (fun j ↦ hU_open (r.succAbove j))
                (fun j ↦ ha_def (r.succAbove j)) (fun j ↦ ha_cd (r.succAbove j))
                (fun j ↦ ha_nz (r.succAbove j)) (fun j ↦ hL (r.succAbove j))
                (fun j ↦ hmaps (r.succAbove j))
              refine ⟨N, fun w ↦ ?_⟩
              let Cw := {u : Fin (m' + 1) → ℝ | Fin.append w u ∈ C}
              let Ψw : (Fin (m' + 1) → ℝ) → Fin n → ℝ := fun u ↦ Ψ (Fin.append w u)
              let A : Set (Fin (m' + 1) → ℝ) :=
                {u | ∀ j : Fin (k' + 1), r.val < j.val → Ψw u ∈ L j}
              let Zfull : Set (Fin (m' + 1) → ℝ) :=
                {u ∈ Cw | ∀ j : Fin (k' + 1), Ψw u ∈ L j}
              let Zdrop : Set (Fin (m' + 1) → ℝ) :=
                {u ∈ Cw | ∀ j : Fin k', Ψw u ∈ L' j}
              have hsub_ZD : Zfull ⊆ Zdrop := fun u ⟨huC, huL⟩ ↦ ⟨huC, fun j ↦ huL (r.succAbove j)⟩
              have hZfull_eq : Zfull =
                  {u ∈ Cw | (∀ j : Fin r.val, Ψw u ∈ L (Fin.castLE r.isLt.le j)) ∧
                      Ψw u ∈ L r} ∩ A := by
                ext u; simp only [Zfull, A, mem_inter_iff, mem_ofPred_eq]
                constructor
                · rintro ⟨huC, huL⟩; exact ⟨⟨huC, fun j ↦ huL _, huL r⟩, fun j _ ↦ huL j⟩
                · rintro ⟨⟨huC, hlt, heq⟩, hgt⟩
                  refine ⟨huC, fun j ↦ ?_⟩
                  rcases lt_trichotomy j.val r.val with hjlt | hjeq | hjgt
                  · exact hlt ⟨j.val, hjlt⟩
                  · have : j = r := Fin.ext hjeq; exact this ▸ heq
                  · exact hgt j hjgt
              have hZdrop_eq : Zdrop =
                  {u ∈ Cw | ∀ j : Fin r.val, Ψw u ∈ L (Fin.castLE r.isLt.le j)} ∩ A := by
                ext u; simp only [Zdrop, A, L', mem_inter_iff, mem_ofPred_eq]
                constructor
                · rintro ⟨huC, huL⟩
                  refine ⟨⟨huC, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩
                  · have hne : Fin.castLE r.isLt.le j ≠ r := fun h ↦ by
                      have := congrArg Fin.val h; simp at this; omega
                    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne; exact hj' ▸ huL j'
                  · have hne : j ≠ r := fun h ↦ by subst h; exact lt_irrefl _ hj
                    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne; exact hj' ▸ huL j'
                · rintro ⟨⟨huC, hlt⟩, hgt⟩
                  refine ⟨huC, fun j ↦ ?_⟩
                  have hne : r.succAbove j ≠ r := Fin.succAbove_ne r j
                  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hjlt | hjgt
                  · exact hlt ⟨(r.succAbove j).val, hjlt⟩
                  · exact hgt (r.succAbove j) hjgt
              refine (hN w).of_connectedComponentIn_eq hsub_ZD fun p₀ hp₀ ↦ ?_
              have hlin : ∀ u ∈ Cw, LinearIndependent ℝ
                  (fun j : Fin r.val ↦ pullbackForm Ψw (a (Fin.castLE r.isLt.le j)) u) :=
                      fun u hu ↦ by
                have hpf : (fun j : Fin r.val ↦ pullbackForm Ψw (a (Fin.castLE r.isLt.le j)) u) =
                    pref r.val r.isLt.le (Fin.append w u) := funext fun j ↦ by simp [pref, b, Ψw]
                rw [hpf]
                exact (linearIndependent_iff_gramDet_ne_zero _).mpr (hCr hu).2.1
              have hspan : ∀ u ∈ Cw, pullbackForm Ψw (a r) u ∈
                  Submodule.span ℝ (Set.range fun j : Fin r.val ↦
                    pullbackForm Ψw (a (Fin.castLE r.isLt.le j)) u) := fun u hu ↦ by
                rw [mem_span_iff_gramDet_snoc_eq_zero (hlin u hu)]
                have hsnoc : Fin.snoc
                    (fun j : Fin r.val ↦ pullbackForm Ψw (a (Fin.castLE r.isLt.le j)) u)
                    (pullbackForm Ψw (a r) u) = pref (r.val + 1) r.isLt (Fin.append w u) := by
                  funext j
                  refine Fin.lastCases ?_ (fun i ↦ ?_) j
                  · simp only [Fin.snoc_last, pref, b, Ψw, splitLeft_append, splitRight_append]
                    rw [show Fin.castLE r.isLt (Fin.last r.val) = r from Fin.ext rfl]
                  · simp only [Fin.snoc_castSucc, pref, b, Ψw, splitLeft_append, splitRight_append]
                    rw [show Fin.castLE r.isLt i.castSucc = Fin.castLE r.isLt.le i from Fin.ext rfl]
                rw [hsnoc]
                exact (hCr hu).2.2
              have hp₀' : p₀ ∈ {u ∈ Cw | (∀ j : Fin r.val, Ψw u ∈ L (Fin.castLE r.isLt.le j)) ∧
                  Ψw u ∈ L r} ∩ A := hZfull_eq ▸ hp₀
              change connectedComponentIn Zfull p₀ = connectedComponentIn Zdrop p₀
              rw [hZfull_eq, hZdrop_eq]
              exact connectedComponentIn_inter_eq_of_mem_span_pullbackForm
                (hC_open w) (((hΨ_cd w).of_le (by norm_num)).mono fun _ hu ↦ hCV hu)
                (fun j ↦ hL (Fin.castLE r.isLt.le j)) (hU_open r)
                (fun u hu ↦ hmaps r _ (hCV hu)) (ha_cd r) (ha_nz r) (hL r)
                hlin hspan A hp₀'.1.1 hp₀'.1.2.1 hp₀'.1.2.2 hp₀'.2
            choose Nr hNr using hbound_r
            refine ⟨∑ r : Fin (k' + 1), Nr r, fun w ↦ ?_⟩
            have hEq : {u : Fin (m' + 1) → ℝ |
                Fin.append w u ∈ S_dep ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} =
                ⋃ r : Fin (k' + 1), {u : Fin (m' + 1) → ℝ |
                  Fin.append w u ∈ S_dep_r r ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} := by
              ext u; simp only [mem_ofPred_eq, mem_iUnion, S_dep, S_dep_r]
              constructor
              · rintro ⟨⟨huS, hgd0⟩, huL⟩
                have hex : ∃ s : ℕ, ∃ hs : s ≤ k' + 1,
                    gramDet (pref s hs (Fin.append w u)) = 0 := ⟨k' + 1, le_rfl, hgd0⟩
                classical
                have hs₀_spec := Nat.find_spec hex
                have hs₀_min : ∀ s < Nat.find hex, ¬ ∃ hs : s ≤ k' + 1,
                    gramDet (pref s hs (Fin.append w u)) = 0 := fun s hs ↦ Nat.find_min hex hs
                generalize Nat.find hex = s₀ at hs₀_spec hs₀_min
                obtain ⟨hs₀_le, hs₀_zero⟩ := hs₀_spec
                have hs₀_pos : 0 < s₀ := by
                  by_contra h0
                  have hs0 : s₀ = 0 := Nat.eq_zero_of_not_pos h0
                  subst hs0
                  exact one_ne_zero ((gramDet_fin_zero _).symm.trans hs₀_zero)
                let r : Fin (k' + 1) := ⟨s₀ - 1, by omega⟩
                have hr_prev : gramDet (pref r.val r.isLt.le (Fin.append w u)) ≠ 0 :=
                  fun h0 ↦ hs₀_min r.val (by dsimp [r]; omega) ⟨r.isLt.le, h0⟩
                have hr_eq : r.val + 1 = s₀ := by dsimp [r]; omega
                have hr_zero : gramDet (pref (r.val + 1) r.isLt (Fin.append w u)) = 0 := by
                  rw [← hs₀_zero]
                  have hmat : gramMatrix (pref (r.val + 1) r.isLt (Fin.append w u)) =
                      Matrix.reindex (finCongr hr_eq.symm) (finCongr hr_eq.symm)
                        (gramMatrix (pref s₀ hs₀_le (Fin.append w u))) := by
                    ext a₁ b₁
                    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, gramMatrix_apply, pref]
                    have ha₁ : Fin.castLE r.isLt a₁ =
                        Fin.castLE hs₀_le ((finCongr hr_eq.symm).symm a₁) := Fin.ext rfl
                    have hb₁ : Fin.castLE r.isLt b₁ =
                        Fin.castLE hs₀_le ((finCongr hr_eq.symm).symm b₁) := Fin.ext rfl
                    rw [ha₁, hb₁]
                  rw [gramDet, gramDet, hmat, Matrix.det_reindex_self]
                exact ⟨r, ⟨huS, hr_prev, hr_zero⟩, huL⟩
              · rintro ⟨r, ⟨huS, -, hzero⟩, huL⟩
                refine ⟨⟨huS, ?_⟩, huL⟩
                rw [← not_ne_iff, ← linearIndependent_iff_gramDet_ne_zero]
                intro hli
                have hli_sub : LinearIndependent ℝ (pref (r.val + 1) r.isLt (Fin.append w u)) :=
                  hli.comp (Fin.castLE r.isLt) (Fin.castLE_injective r.isLt)
                exact (linearIndependent_iff_gramDet_ne_zero _).mp hli_sub hzero
            rw [hEq]
            exact HasBoundedComponents.iUnion_fin fun r ↦ hNr r w
          have hbound_ind : ∃ N_ind : ℕ, ∀ w : Fin p → ℝ,
              HasBoundedComponents N_ind
                {u : Fin (m' + 1) → ℝ |
                  Fin.append w u ∈ S_ind ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} := by
            by_cases hgt : m' + 1 < k' + 1
            · refine ⟨0, fun w ↦ ?_⟩
              rw [hasBoundedComponents_zero_iff]
              ext u
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro hu_ind _
              have hli := (linearIndependent_iff_gramDet_ne_zero _).mpr hu_ind.2
              have hle := hli.fintype_card_le_finrank
              simp only [Fintype.card_fin, Module.finrank_fin_fun] at hle
              omega
            · refine kh_of_cells_split ih_m hSind_def (fun _ hz ↦ hSV hz.1) hΨ_def hΨ_cd
                hU_def hU_open ha_def ha_cd ha_nz hL hmaps fun τ C hC hCind hdim ↦ ?_
              have hCV : C ⊆ Vfam := hCind.trans (fun _ hz ↦ hSV hz.1)
              obtain ⟨hC_open, ρ, hρ_def, hρ_cd, hρ_comp⟩ :=
                open_fiber_and_proper_of_dim_eq hC hdim
              rcases Nat.lt_or_eq_of_le (show k' + 1 ≤ m' + 1 by omega) with hlt | heq
              · let g : (Fin (p + (m' + 1)) → ℝ) → Fin (m' + 1) → ℝ := fun z i ↦
                  fderiv ℝ (fun u ↦ ρ (Fin.append (splitLeft (p := p) (n := m' + 1) z) u))
                    (splitRight (p := p) (n := m' + 1) z) (Pi.single i 1)
                have hg_def : ∀ i : Fin (m' + 1), D.IsDefinableFun C (fun z ↦ g z i) := fun i ↦
                  isDefinableFun_fderiv_single_right hC_open hρ_def
                    (fun w ↦ (hρ_cd w).of_le (by norm_num)) i
                let projWU : (Fin ((p + (m' + 1)) + (m' + 1)) → ℝ) → Fin (p + (m' + 1)) → ℝ :=
                  fun q ↦ Fin.append (splitLeft (splitLeft q)) (splitRight q)
                let domRel : Set (Fin ((p + (m' + 1)) + (m' + 1)) → ℝ) := {q | projWU q ∈ C}
                have hprojWU_def : D.IsDefinableMap Set.univ projWU := by
                  refine ⟨IsDefinable.univ D _, fun idx ↦ ?_⟩
                  refine Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) idx
                  · exact (IsDefinableFun.proj (IsDefinable.univ D _)
                        (Fin.castAdd (m' + 1) (Fin.castAdd (m' + 1) a'))).congr fun q _ ↦ by
                      simp only [projWU, Fin.append_left]; rfl
                  · exact (IsDefinableFun.proj (IsDefinable.univ D _)
                        (Fin.natAdd (p + (m' + 1)) b')).congr fun q _ ↦ by
                      simp only [projWU, Fin.append_right]; rfl
                have hdomRel_def : D.IsDefinable domRel :=
                  (IsDefinable.preimage_map hprojWU_def hC.isDefinable).of_eq
                    (by ext q; simp [domRel])
                have hprojWU_dom : D.IsDefinableMap domRel projWU :=
                  ⟨hdomRel_def, fun idx ↦ (hprojWU_def.2 idx).mono hdomRel_def (Set.subset_univ _)⟩
                let vRel : Fin (k' + 1 + 1) → (Fin ((p + (m' + 1)) + (m' + 1)) → ℝ) →
                    Fin (m' + 1) → ℝ := fun idx q ↦
                  Fin.snoc (α := fun _ ↦ Fin (m' + 1) → ℝ)
                    (fun j : Fin (k' + 1) ↦ b j (projWU q))
                    (g (projWU q) + splitRight (splitLeft q)) idx
                have hvRel_def : ∀ idx i, D.IsDefinableFun domRel (fun q ↦ vRel idx q i) := by
                  intro idx i
                  refine Fin.lastCases ?_ (fun j ↦ ?_) idx
                  · have h1 := (hg_def i).comp_map hprojWU_dom (fun _ hq ↦ hq)
                    have h2 := (IsDefinableFun.proj hdomRel_def
                        (Fin.castAdd (m' + 1) (Fin.natAdd p i))).congr fun q _ ↦ rfl
                    exact (h1.add h2).congr fun q _ ↦ by
                      simp only [vRel, Fin.snoc_last, Pi.add_apply]; rfl
                  · exact ((hb_def j i).mono hC.isDefinable hCV).comp_map hprojWU_dom
                      (fun _ hq ↦ hq) |>.congr fun q _ ↦ by simp [vRel]
                have hgdRel_def : D.IsDefinableFun domRel
                    (fun q ↦ gramDet (fun idx ↦ vRel idx q)) :=
                  isDefinableFun_gramDet hdomRel_def hvRel_def
                let CritRel : Set (Fin ((p + (m' + 1)) + (m' + 1)) → ℝ) :=
                  {q | q ∈ domRel ∧ gramDet (fun idx ↦ vRel idx q) = 0}
                have hCritRel_def : D.IsDefinable CritRel :=
                  IsDefinable.eq_fun hgdRel_def (IsDefinableFun.const hdomRel_def 0)
                let GoodV : Set (Fin (p + (m' + 1)) → ℝ) :=
                  {wv | ∀ u : Fin (m' + 1) → ℝ,
                    u ∉ interior {u' : Fin (m' + 1) → ℝ | Fin.append wv u' ∈ CritRel}}
                have hGoodV_def : D.IsDefinable GoodV :=
                  (hCritRel_def.interior_fiber.compl.forall_append).of_eq (by ext wv; simp [GoodV])
                -- Every `w` has a good perturbation `v` via `exists_morse_perturbation`.
                have hex_v : ∀ w : Fin p → ℝ, ∃ v : Fin (m' + 1) → ℝ, Fin.append w v ∈ GoodV := by
                  intro w
                  let Cw := {u : Fin (m' + 1) → ℝ | Fin.append w u ∈ C}
                  have hbw_cont :
                      ∀ j : Fin (k' + 1), ContinuousOn (fun u ↦ b j (Fin.append w u)) Cw :=
                    fun j ↦ (contDiffOn_pullbackForm (hC_open w)
                      ((hΨ_cd w).mono fun _ hu ↦ hCV hu) (hU_open j) (ha_cd j)
                      (fun _ hu ↦ hmaps j _ (hCV hu))).continuousOn.congr fun u _ ↦ by simp [b]
                  have hbw_lin : ∀ u ∈ Cw,
                      LinearIndependent ℝ (fun j : Fin (k' + 1) ↦ b j (Fin.append w u)) :=
                    fun u hu ↦ (linearIndependent_iff_gramDet_ne_zero _).mpr (hCind hu).2
                  have hgw_cont : ContinuousOn (fun u ↦ g (Fin.append w u)) Cw := by
                    rw [continuousOn_pi]; intro i
                    have hfdW : ContinuousOn
                        (fun u ↦ fderivWithin ℝ (fun x ↦ ρ (Fin.append w x)) Cw u) Cw :=
                      ((hρ_cd w).fderivWithin (hC_open w).uniqueDiffOn
                        (m := 1) (by norm_num)).continuousOn
                    have hfd : ContinuousOn
                        (fun u ↦ fderiv ℝ (fun x ↦ ρ (Fin.append w x)) u) Cw :=
                      hfdW.congr fun u hu ↦ (fderivWithin_of_isOpen (hC_open w) hu).symm
                    exact (hfd.clm_apply (continuousOn_const (c := Pi.single i (1 : ℝ)))).congr
                      fun u _ ↦ by simp [g]
                  obtain ⟨v, hv_int⟩ := exists_morse_perturbation hlt (hC_open w)
                    hbw_cont hbw_lin hgw_cont
                  refine ⟨v, fun u hu ↦ ?_⟩
                  have hEq : {u' : Fin (m' + 1) → ℝ | Fin.append (Fin.append w v) u' ∈ CritRel} =
                      {u' ∈ Cw | g (Fin.append w u') + v ∈ Submodule.span ℝ
                        (Set.range fun j : Fin (k' + 1) ↦ b j (Fin.append w u'))} := by
                    ext u'
                    simp only [CritRel, domRel, projWU, vRel, Cw, mem_ofPred_eq,
                      splitLeft_append, splitRight_append]
                    exact and_congr_right fun hu' ↦
                      (mem_span_iff_gramDet_snoc_eq_zero (hbw_lin u' hu') _).symm
                  rw [hEq, hv_int] at hu; exact hu
                -- Skolemize `v` as a `D`-definable map `vSel : (Fin p → ℝ) → Fin (m' + 1) → ℝ`.
                obtain ⟨vSel, hvSel_def, hvSel_good⟩ := exists_definableMap_skolem hGoodV_def
                let embedSel : (Fin (p + (m' + 1)) → ℝ) → Fin ((p + (m' + 1)) + (m' + 1)) → ℝ :=
                  fun z ↦ Fin.append (Fin.append (splitLeft z) (vSel (splitLeft z))) (splitRight z)
                have hembed_def : D.IsDefinableMap C embedSel := by
                  have hleft_def : D.IsDefinableMap C (splitLeft (p := p) (n := m' + 1)) :=
                    ⟨hC.isDefinable, fun a' ↦
                      IsDefinableFun.proj hC.isDefinable (Fin.castAdd (m' + 1) a')⟩
                  have hv_comp : D.IsDefinableMap C (fun z ↦ vSel (splitLeft z)) :=
                    hvSel_def.comp hleft_def (fun _ _ ↦ Set.mem_univ _)
                  refine ⟨hC.isDefinable, fun idx ↦ ?_⟩
                  refine Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) idx
                  · refine Fin.addCases (fun a₁ ↦ ?_) (fun a₂ ↦ ?_) a'
                    · exact (IsDefinableFun.proj hC.isDefinable (Fin.castAdd (m' + 1) a₁)).congr
                        fun z _ ↦ by
                          dsimp only [embedSel]; rw [Fin.append_left, Fin.append_left]; rfl
                    · exact (hv_comp.2 a₂).congr fun z _ ↦ by
                        dsimp only [embedSel]; rw [Fin.append_left, Fin.append_right]
                  · exact (IsDefinableFun.proj hC.isDefinable (Fin.natAdd p b')).congr
                      fun z _ ↦ by dsimp only [embedSel]; rw [Fin.append_right]; rfl
                let Crit : Set (Fin (p + (m' + 1)) → ℝ) := {z ∈ C | embedSel z ∈ CritRel}
                have hCrit_def : D.IsDefinable Crit :=
                  IsDefinable.preimage_map hembed_def hCritRel_def
                -- Every `C²` cell inside `Crit` has fiber dimension `< m' + 1`!
                obtain ⟨N_crit, hN_crit⟩ := kh_of_cells_split ih_m hCrit_def
                  (fun _ hz ↦ hCV hz.1) hΨ_def hΨ_cd hU_def hU_open ha_def ha_cd ha_nz hL hmaps
                  fun τF F hF hFCrit hFdim ↦ by
                    exfalso; obtain ⟨z₀, hz₀⟩ := hF.nonempty
                    let w₀ := splitLeft (p := p) (n := m' + 1) z₀
                    let u₀ := splitRight (p := p) (n := m' + 1) z₀
                    have hu₀F : u₀ ∈ {u : Fin (m' + 1) → ℝ | Fin.append w₀ u ∈ F} := by
                      simpa [w₀, u₀, append_splitLeft_splitRight] using hz₀
                    have hFw₀_open : IsOpen {u : Fin (m' + 1) → ℝ | Fin.append w₀ u ∈ F} :=
                      (open_fiber_and_proper_of_dim_eq hF hFdim).1 w₀
                    have hFw₀_sub : {u : Fin (m' + 1) → ℝ | Fin.append w₀ u ∈ F} ⊆
                        {u' : Fin (m' + 1) → ℝ |
                          Fin.append (Fin.append w₀ (vSel w₀)) u' ∈ CritRel} := fun u hu ↦ by
                      have hmem := (hFCrit hu).2
                      simpa [embedSel, splitLeft_append, splitRight_append] using hmem
                    exact hvSel_good w₀ (hex_v w₀) u₀
                      (interior_maximal hFw₀_sub hFw₀_open hu₀F)
                -- `Crit_w` hits every connected component of `Z_w` via exhaustion + Lagrange.
                refine ⟨N_crit, fun w ↦ ?_⟩
                let Cw := {u : Fin (m' + 1) → ℝ | Fin.append w u ∈ C}
                let Ψw : (Fin (m' + 1) → ℝ) → Fin n → ℝ := fun u ↦ Ψ (Fin.append w u)
                let Zw := {u : Fin (m' + 1) → ℝ |
                  Fin.append w u ∈ C ∧ ∀ j : Fin (k' + 1), Ψw u ∈ L j}
                refine (hN_crit w).of_hitting (fun _ hu ↦ ⟨hu.1.1, hu.2⟩) fun p₀ hp₀ ↦ ?_
                let Γ := connectedComponentIn Zw p₀
                have hΓ_sub : Γ ⊆ Cw := (connectedComponentIn_subset Zw p₀).trans (fun _ hu ↦ hu.1)
                have hΓ_cl : IsClosed (((↑) : Cw → Fin (m' + 1) → ℝ) ⁻¹' Γ) :=
                  isClosed_connectedComponentIn_inter_leaves
                    ((hΨ_cd w).continuousOn.mono fun _ hu ↦ hCV hu)
                    (fun j _ hu ↦ hmaps j _ (hCV hu)) hL p₀
                let hfun : (Fin (m' + 1) → ℝ) → ℝ := fun u ↦
                  ρ (Fin.append w u) + ∑ i : Fin (m' + 1), vSel w i * u i
                have hh_cont : ContinuousOn hfun Cw :=
                  (hρ_cd w).continuousOn.add
                    (continuousOn_finsetSum Finset.univ fun i _ ↦
                      continuousOn_const.mul (continuous_apply i).continuousOn)
                obtain ⟨u₀, hu₀Γ, hu₀min⟩ := exists_isMinOn_of_compact_sublevel hΓ_sub
                  ⟨p₀, mem_connectedComponentIn hp₀⟩ hΓ_cl hh_cont (hρ_comp w (vSel w))
                have hu₀Z : u₀ ∈ Zw := connectedComponentIn_subset Zw p₀ hu₀Γ
                have hu₀C : u₀ ∈ Cw := hu₀Z.1
                have hlin₀ : LinearIndependent ℝ
                    (fun j : Fin (k' + 1) ↦ pullbackForm Ψw (a j) u₀) := by
                  have hEq : (fun j : Fin (k' + 1) ↦ pullbackForm Ψw (a j) u₀) =
                      (fun j : Fin (k' + 1) ↦ b j (Fin.append w u₀)) := by
                    funext j; simp [b, Ψw]
                  rw [hEq]
                  exact (linearIndependent_iff_gramDet_ne_zero _).mpr (hCind hu₀C).2
                have hρ_diff : DifferentiableAt ℝ (fun u ↦ ρ (Fin.append w u)) u₀ :=
                  (((hρ_cd w).of_le (by norm_num)).contDiffAt
                    ((hC_open w).mem_nhds hu₀C)).differentiableAt one_ne_zero
                have hlin_diff : DifferentiableAt ℝ
                    (fun u : Fin (m' + 1) → ℝ ↦ ∑ i : Fin (m' + 1), vSel w i * u i) u₀ := by
                  have hclm : (fun u : Fin (m' + 1) → ℝ ↦ ∑ i : Fin (m' + 1), vSel w i * u i) =
                      formCLM (vSel w) := by ext u; simp [formCLM_apply]
                  rw [hclm]
                  exact (formCLM (vSel w)).differentiableAt
                have hh_diff : DifferentiableAt ℝ hfun u₀ := hρ_diff.add hlin_diff
                have hlag := lagrange_multipliers_of_isMinOn_connectedComponent
                  (hC_open w) (((hΨ_cd w).of_le (by norm_num)).mono fun _ hu ↦ hCV hu) hL
                  hu₀Γ hlin₀ hh_diff hu₀min
                have hgrad_eq : (fun i : Fin (m' + 1) ↦ fderiv ℝ hfun u₀ (Pi.single i 1)) =
                    g (Fin.append w u₀) + vSel w := by
                  ext i
                  have hhd : HasFDerivAt hfun
                      (fderiv ℝ (fun u ↦ ρ (Fin.append w u)) u₀ + formCLM (vSel w)) u₀ := by
                    have hlin_hfd : HasFDerivAt
                        (fun u : Fin (m' + 1) → ℝ ↦ ∑ j : Fin (m' + 1), vSel w j * u j)
                        (formCLM (vSel w)) u₀ := by
                      have hclm : (fun u : Fin (m' + 1) → ℝ ↦
                          ∑ j : Fin (m' + 1), vSel w j * u j) = formCLM (vSel w) := by
                        ext u; simp [formCLM_apply]
                      rw [hclm]
                      exact (formCLM (vSel w)).hasFDerivAt
                    exact hρ_diff.hasFDerivAt.add hlin_hfd
                  rw [hhd.fderiv, add_apply, formCLM_apply]
                  simp only [Pi.add_apply, g, splitLeft_append, splitRight_append]
                  congr 1
                  simp [Pi.single_apply]
                rw [hgrad_eq] at hlag
                have hgd0 := (mem_span_iff_gramDet_snoc_eq_zero hlin₀ _).mp hlag
                have hu₀Crit : Fin.append w u₀ ∈ Crit := by
                  refine ⟨hu₀C, ?_⟩
                  refine ⟨by simpa [domRel, projWU, embedSel, Cw] using hu₀C, ?_⟩
                  have hsnoc_eq : (fun idx ↦ vRel idx (embedSel (Fin.append w u₀))) =
                      Fin.snoc (fun j : Fin (k' + 1) ↦ pullbackForm Ψw (a j) u₀)
                        (g (Fin.append w u₀) + vSel w) := by
                    funext idx
                    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
                    · simp [vRel, embedSel, projWU]
                    · simp [vRel, embedSel, projWU, b, Ψw]
                  rw [hsnoc_eq]
                  exact hgd0
                exact ⟨u₀, hu₀Γ, hu₀Crit, hu₀Z.2⟩
              · -- Case `k = m` (`k' = m'`): `subsingleton_inter_of_det_ne_zero` + `ih_k k'`!
                have hkm : k' = m' := Nat.succ.inj heq
                subst hkm
                let U' : Fin k' → Set (Fin n → ℝ) := fun j ↦ U j.castSucc
                let a' : Fin k' → (Fin n → ℝ) → Fin n → ℝ := fun j ↦ a j.castSucc
                let L' : Fin k' → Set (Fin n → ℝ) := fun j ↦ L j.castSucc
                obtain ⟨N, hN⟩ := ih_k k' (Nat.lt_succ_self k') hC.isDefinable hV_def hCV hV_open
                  hΨ_def hΨ_cd (U := U') (a := a') (L := L')
                  (fun j ↦ hU_def _) (fun j ↦ hU_open _) (fun j ↦ ha_def _)
                  (fun j ↦ ha_cd _) (fun j ↦ ha_nz _) (fun j ↦ hL _) (fun j ↦ hmaps _)
                refine ⟨N, fun w ↦ ?_⟩
                let Cw := {u : Fin (k' + 1) → ℝ | Fin.append w u ∈ C}
                let Ψw : (Fin (k' + 1) → ℝ) → Fin n → ℝ := fun u ↦ Ψ (Fin.append w u)
                let Tw := {u : Fin (k' + 1) → ℝ |
                  Fin.append w u ∈ C ∧ ∀ j : Fin k', Ψw u ∈ L j.castSucc}
                have hEq : {u : Fin (k' + 1) → ℝ |
                    Fin.append w u ∈ C ∧ ∀ j : Fin (k' + 1), Ψw u ∈ L j} =
                    Tw ∩ {u | Ψw u ∈ L (Fin.last k')} := by
                  ext u
                  simp only [Tw, mem_inter_iff, mem_ofPred_eq]
                  constructor
                  · rintro ⟨huC, huL⟩; exact ⟨⟨huC, fun j ↦ huL j.castSucc⟩, huL (Fin.last k')⟩
                  · rintro ⟨⟨huC, huL⟩, hlast⟩
                    exact ⟨huC, fun j ↦ Fin.lastCases hlast huL j⟩
                rw [hEq]
                refine (hN w).inter_of_subsingleton fun p₀ _ ↦ ?_
                have hdet : ∀ u ∈ Cw, (Matrix.of fun r c : Fin (k' + 1) ↦
                    pullbackForm Ψw (a r) u c).det ≠ 0 := fun u hu ↦ by
                  have hli : LinearIndependent ℝ
                      (fun r : Fin (k' + 1) ↦ pullbackForm Ψw (a r) u) := by
                    have hpf : (fun r : Fin (k' + 1) ↦ pullbackForm Ψw (a r) u) =
                        (fun r : Fin (k' + 1) ↦ b r (Fin.append w u)) := by
                      funext r; simp [b, Ψw]
                    rw [hpf]
                    exact (linearIndependent_iff_gramDet_ne_zero _).mpr (hCind hu).2
                  exact (linearIndependent_iff_matrix_det_ne_zero _).mp hli
                exact subsingleton_inter_of_det_ne_zero (hC_open w)
                  ((hΨ_cd w).mono fun _ hu ↦ hCV hu) hU_open
                  (fun j _ hu ↦ hmaps j _ (hCV hu)) ha_cd ha_nz hL hdet
          -- Combine `S_ind` and `S_dep`.
          obtain ⟨N_ind, hN_ind⟩ := hbound_ind
          obtain ⟨N_dep, hN_dep⟩ := hbound_dep
          refine ⟨N_ind + N_dep, fun w ↦ ?_⟩
          have hEq : {u : Fin (m' + 1) → ℝ |
              Fin.append w u ∈ S ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} =
              {u : Fin (m' + 1) → ℝ |
                Fin.append w u ∈ S_ind ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} ∪
              {u : Fin (m' + 1) → ℝ |
                Fin.append w u ∈ S_dep ∧ ∀ j : Fin (k' + 1), Ψ (Fin.append w u) ∈ L j} := by
            ext u
            simp only [mem_union, mem_ofPred_eq, S_ind, S_dep]
            constructor
            · rintro ⟨huS, huL⟩
              by_cases h0 : gramDet (fun j ↦ b j (Fin.append w u)) = 0
              · exact Or.inr ⟨⟨huS, h0⟩, huL⟩
              · exact Or.inl ⟨⟨huS, h0⟩, huL⟩
            · rintro (⟨⟨huS, _⟩, huL⟩ | ⟨⟨huS, _⟩, huL⟩) <;> exact ⟨huS, huL⟩
          rw [hEq]
          exact (hN_ind w).union (hN_dep w)

end OMinimalStructure

/-! ### Main Khovanskii–Rolle Uniform Fiber Cutting Theorem -/

/-- **Khovanskii–Rolle Uniform Fiber Finiteness**: given a `D`-definable family
`S ⊆ Fin (p + n) → ℝ` and finitely many `D`-definable `C¹` nowhere-vanishing Rolle leaves
`(U j, a j, L j)` in `Fin n → ℝ`, there exists `N : ℕ` such that for every `w : Fin p → ℝ`,
`{y : Fin n → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}` has at most `N` connected
components. -/
theorem khovanskii_rolle_uniform_fibers {D : OMinimalStructure} {p n k : ℕ}
    {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S)
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)}
    (hU_def : ∀ j, D.IsDefinable (U j))
    (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j))
    (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j)) :
    ∃ N : ℕ, ∀ w : Fin p → ℝ,
      HasBoundedComponents N
        {y : Fin n → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j} := by
  let Vfam : Set (Fin (p + n) → ℝ) :=
    {z | ∀ j : Fin k, OMinimalStructure.splitRight (p := p) (n := n) z ∈ U j}
  have hV_def : D.IsDefinable Vfam :=
    (OMinimalStructure.IsDefinable.iInter_fin fun j ↦ (hU_def j).preimage_splitRight).of_eq
      (by ext z; simp [Vfam])
  have hV_open : ∀ w : Fin p → ℝ, IsOpen {y : Fin n → ℝ | Fin.append w y ∈ Vfam} := fun w ↦ by
    rw [show {y : Fin n → ℝ | Fin.append w y ∈ Vfam} = ⋂ j : Fin k, U j by ext y; simp [Vfam]]
    exact isOpen_iInter_of_finite hU_open
  let Ψ : (Fin (p + n) → ℝ) → Fin n → ℝ := OMinimalStructure.splitRight (p := p) (n := n)
  have hΨ_def : D.IsDefinableMap Vfam Ψ :=
    ⟨hV_def, fun i ↦ OMinimalStructure.IsDefinableFun.proj hV_def (Fin.natAdd p i)⟩
  have hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun y ↦ Ψ (Fin.append w y))
      {y : Fin n → ℝ | Fin.append w y ∈ Vfam} := fun w ↦
    (contDiff_id.contDiffOn).congr fun y _ ↦ by simp [Ψ]
  let S' : Set (Fin (p + n) → ℝ) := S ∩ Vfam
  obtain ⟨N, hN⟩ := OMinimalStructure.kh_all D n k (hS.inter hV_def) hV_def Set.inter_subset_right
    hV_open hΨ_def hΨ_cd hU_def hU_open ha_def ha_cd ha_nz hL (fun j z hz ↦ hz j)
  refine ⟨N, fun w ↦ ?_⟩
  have hEq : {y : Fin n → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j} =
      {y : Fin n → ℝ | Fin.append w y ∈ S' ∧ ∀ j : Fin k, Ψ (Fin.append w y) ∈ L j} := by
    ext y
    simp only [S', Vfam, Ψ, mem_inter_iff, mem_ofPred_eq, OMinimalStructure.splitRight_append]
    exact ⟨fun ⟨hyS, hyL⟩ ↦ ⟨⟨hyS, fun j ↦ (hL j).1 (hyL j)⟩, hyL⟩,
      fun ⟨⟨hyS, _⟩, hyL⟩ ↦ ⟨hyS, hyL⟩⟩
  rw [hEq]; exact hN w

end Real
