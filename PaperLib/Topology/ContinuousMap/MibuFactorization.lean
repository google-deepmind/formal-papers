/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Mibu's Coordinate Factorization Theorem for Compact Hausdorff Products

Every continuous real-valued function on a product $\prod_{a \in A} F_a$ of compact Hausdorff
spaces depends on at most countably many coordinates and factors continuously through the
corresponding countable subproduct projection. By Tietze extension on compact Hausdorff products
and separation of points by countable dense subsets, the same countable coordinate factorization
extends to continuous maps from closed subsets $P \subseteq \prod_{a \in A} F_a$ into arbitrary
separable metric spaces and countable subproducts of compact metric factors. All results are
proved under standard Lean axioms.

## References

- Y. Mibu, *On Baire functions on infinite product spaces*, Proc. Imp. Acad. Tokyo 20 (1944),
  661–663.
- R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989.
* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).

## Main declarations

- `TopologicalSpace.exists_countable_factor_real`: Mibu's theorem for continuous real-valued
  functions on arbitrary products of compact Hausdorff spaces.
- `TopologicalSpace.exists_countable_factor_of_isClosed_metric`: countable coordinate
  factorization for continuous maps from closed subsets of compact Hausdorff products into
  separable metric spaces.
- `TopologicalSpace.exists_countable_factor_pi_countable`: countable coordinate factorization
  into countable subproducts for closed subsets of products of compact metric spaces.
- `TopologicalSpace.exists_nontrivial_countable_factor_witness`: non-degenerate witness on the
  uncountable Cantor cube `Set ℕ → Bool`.
-/

public section

open Set

namespace TopologicalSpace

private lemma exists_factor_of_compact_t2 {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (φ : C(X, Z))
    (hfib : ∀ x₁ x₂ : X, π x₁ = π x₂ → φ x₁ = φ x₂) :
    ∃ ψ : C(Y, Z), ∀ x : X, ψ (π x) = φ x := by
  have hquot : Topology.IsQuotientMap π :=
    Topology.IsQuotientMap.of_surjective_continuous hπ_surj hπ_cont
  let ψfun : Y → Z := fun y ↦ φ (Function.surjInv hπ_surj y)
  have hcomp : ψfun ∘ π = φ := by
    ext x
    exact hfib _ _ (Function.surjInv_eq hπ_surj (π x))
  have hcont : Continuous ψfun := by
    rw [hquot.continuous_iff, hcomp]
    exact φ.continuous
  exact ⟨⟨ψfun, hcont⟩, fun x ↦ congrArg (fun g : X → Z ↦ g x) hcomp⟩

private lemma exists_countable_factor_real_nonempty {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    (x₀ : ∀ a : A, F a) (φ : C(∀ a : A, F a, ℝ)) :
    ∃ B : Set A, B.Countable ∧ ∃ ψ : C(∀ b : B, F b, ℝ),
      ∀ x : ∀ a : A, F a, φ x = ψ (B.domRestrict x) := by
  classical
  let X := ∀ a : A, F a
  let S : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {f : C(X, ℝ) |
        ∃ (J : Finset A) (g : C(∀ j : J, F j, ℝ)), ∀ x : X, f x = g (J.restrict x)}
      mul_mem' := by
        rintro f₁ f₂ ⟨J₁, g₁, hg₁⟩ ⟨J₂, g₂, hg₂⟩
        refine ⟨J₁ ∪ J₂,
          (g₁.comp ⟨Finset.restrict₂ Finset.subset_union_left, Finset.continuous_restrict₂ _⟩) *
          (g₂.comp ⟨Finset.restrict₂ Finset.subset_union_right, Finset.continuous_restrict₂ _⟩),
          fun x ↦ ?_⟩
        change f₁ x * f₂ x =
          g₁ (Finset.restrict₂ Finset.subset_union_left ((J₁ ∪ J₂).restrict x)) *
          g₂ (Finset.restrict₂ Finset.subset_union_right ((J₁ ∪ J₂).restrict x))
        rw [hg₁ x, hg₂ x]
        rfl
      add_mem' := by
        rintro f₁ f₂ ⟨J₁, g₁, hg₁⟩ ⟨J₂, g₂, hg₂⟩
        refine ⟨J₁ ∪ J₂,
          (g₁.comp ⟨Finset.restrict₂ Finset.subset_union_left, Finset.continuous_restrict₂ _⟩) +
          (g₂.comp ⟨Finset.restrict₂ Finset.subset_union_right, Finset.continuous_restrict₂ _⟩),
          fun x ↦ ?_⟩
        change f₁ x + f₂ x =
          g₁ (Finset.restrict₂ Finset.subset_union_left ((J₁ ∪ J₂).restrict x)) +
          g₂ (Finset.restrict₂ Finset.subset_union_right ((J₁ ∪ J₂).restrict x))
        rw [hg₁ x, hg₂ x]
        rfl
      algebraMap_mem' := fun r ↦ ⟨∅, ContinuousMap.const _ r, fun x ↦ by
        simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hsep : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hxy
    obtain ⟨h, hx0, hy1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x a)) (isClosed_singleton (x := y a))
      (Set.disjoint_singleton.mpr ha)
    let J : Finset A := {a}
    let g : C(∀ j : J, F j, ℝ) :=
      h.comp ⟨fun z ↦ z ⟨a, Finset.mem_singleton_self a⟩, continuous_apply _⟩
    let f : C(X, ℝ) := g.comp ⟨J.restrict, J.continuous_restrict⟩
    refine ⟨f, ⟨f, ⟨J, g, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    have hfx : f x = 0 := hx0 (Set.mem_singleton (x a))
    have hfy : f y = 1 := hy1 (Set.mem_singleton (y a))
    rw [hfx, hfy]
    norm_num
  have happrox : ∀ n : ℕ, ∃ f : S, ‖(f : C(X, ℝ)) - φ‖ < 1 / (n + 1 : ℝ) := fun n ↦
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      S hsep φ (1 / (n + 1 : ℝ)) (by positivity)
  choose fn hfn using happrox
  have hfac : ∀ n : ℕ, ∃ (J : Finset A) (g : C(∀ j : J, F j, ℝ)),
      ∀ x : X, (fn n : C(X, ℝ)) x = g (J.restrict x) := fun n ↦ (fn n).property
  choose J g hg using hfac
  let B : Set A := ⋃ n : ℕ, (J n : Set A)
  have hBcnt : B.Countable := Set.countable_iUnion fun n ↦ (J n).finite_toSet.countable
  have hfib : ∀ x y : X, B.domRestrict x = B.domRestrict y → φ x = φ y := by
    intro x y hxy
    have hdist_le : ∀ n : ℕ, dist (φ x) (φ y) < 2 / (n + 1 : ℝ) := by
      intro n
      have hJn_eq : (J n).restrict x = (J n).restrict y := by
        ext ⟨a, ha⟩
        have haB : a ∈ B := Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr ha⟩
        exact congr_fun hxy ⟨a, haB⟩
      have hfn_eq : (fn n : C(X, ℝ)) x = (fn n : C(X, ℝ)) y := by
        rw [hg n x, hg n y, hJn_eq]
      have hx_le : dist (φ x) ((fn n : C(X, ℝ)) x) < 1 / (n + 1 : ℝ) := by
        rw [dist_comm, Real.dist_eq, ← sub_apply]
        exact (abs_le.mpr ⟨by simpa using ((fn n : C(X, ℝ)) - φ).neg_norm_le_apply x,
          by simpa using ((fn n : C(X, ℝ)) - φ).apply_le_norm x⟩).trans_lt (hfn n)
      have hy_le : dist ((fn n : C(X, ℝ)) y) (φ y) < 1 / (n + 1 : ℝ) := by
        rw [Real.dist_eq, ← sub_apply]
        exact (abs_le.mpr ⟨by simpa using ((fn n : C(X, ℝ)) - φ).neg_norm_le_apply y,
          by simpa using ((fn n : C(X, ℝ)) - φ).apply_le_norm y⟩).trans_lt (hfn n)
      calc dist (φ x) (φ y)
          ≤ dist (φ x) ((fn n : C(X, ℝ)) x) + dist ((fn n : C(X, ℝ)) y) (φ y) := by
            rw [← hfn_eq]; exact dist_triangle _ _ _
        _ < 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := add_lt_add hx_le hy_le
        _ = 2 / (n + 1 : ℝ) := by ring
    have hzero : dist (φ x) (φ y) ≤ 0 := by
      by_contra! hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < dist (φ x) (φ y) / 2)
      have hlt : dist (φ x) (φ y) < 2 * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div]
        exact hdist_le n
      linarith
    exact dist_le_zero.mp hzero
  let sec : (∀ b : B, F b) → X := fun z a ↦ if h : a ∈ B then z ⟨a, h⟩ else x₀ a
  have hsec_cont : Continuous sec := continuous_pi fun a ↦ by
    by_cases h : a ∈ B
    · simp only [sec, h, ↓reduceDIte]
      exact continuous_apply (⟨a, h⟩ : B)
    · simp only [sec, h, ↓reduceDIte]
      exact continuous_const
  let ψ : C(∀ b : B, F b, ℝ) := φ.comp ⟨sec, hsec_cont⟩
  refine ⟨B, hBcnt, ψ, fun x ↦ hfib x (sec (B.domRestrict x)) ?_⟩
  ext ⟨b, hb⟩
  simp [sec, hb]

/-- **Mibu's Theorem (1944)**: every continuous real-valued function `φ` on an arbitrary product
`∀ a : A, F a` of compact Hausdorff spaces factors continuously through the restriction
`B.domRestrict` to a countable coordinate set `B : Set A`. -/
theorem exists_countable_factor_real {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    (φ : C(∀ a : A, F a, ℝ)) :
    ∃ B : Set A, B.Countable ∧ ∃ ψ : C(∀ b : B, F b, ℝ),
      ∀ x : ∀ a : A, F a, φ x = ψ (B.domRestrict x) := by
  rcases isEmpty_or_nonempty (∀ a : A, F a) with hEmpty | hne
  · exact ⟨∅, Set.countable_empty, ContinuousMap.const _ 0, fun x ↦ (IsEmpty.false x).elim⟩
  · exact hne.elim fun x₀ ↦ exists_countable_factor_real_nonempty x₀ φ

private lemma exists_countable_factor_of_isClosed_real {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {P : Set (∀ a : A, F a)} (hP : IsClosed P) (φ : C(P, ℝ)) :
    ∃ B : Set A, B.Countable ∧ ∃ ψ : C(B.domRestrict '' P, ℝ),
      ∀ x : P, φ x = ψ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩ := by
  obtain ⟨Φ, hΦ⟩ := φ.exists_restrict_eq hP
  obtain ⟨B, hBcnt, Ψ, hΨ⟩ := exists_countable_factor_real Φ
  refine ⟨B, hBcnt, Ψ.comp ⟨Subtype.val, continuous_subtypeVal⟩, fun x ↦ ?_⟩
  have h1 : φ x = Φ x.val := by
    have := DFunLike.congr_fun hΦ x
    simpa [ContinuousMap.restrict_apply] using this.symm
  rw [h1, hΨ x.val]
  rfl

/-- Countable coordinate factorization on closed subsets of compact Hausdorff products into
separable metric spaces: for any closed subset `P` of `∀ a : A, F a` and continuous map
`φ : C(P, Y)` into a separable metric space `Y`, there exist a countable coordinate set
`B : Set A` and a continuous map `ψ : C(B.domRestrict '' P, Y)` factoring `φ`. -/
theorem exists_countable_factor_of_isClosed_metric {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {Y : Type*} [MetricSpace Y] [SeparableSpace Y]
    {P : Set (∀ a : A, F a)} (hP : IsClosed P) (φ : C(P, Y)) :
    ∃ B : Set A, B.Countable ∧ ∃ ψ : C(B.domRestrict '' P, Y),
      ∀ x : P, φ x = ψ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩ := by
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense Y
  have : Countable ↥D := hDcnt.to_subtype
  have hfac : ∀ y : D, ∃ B : Set A, B.Countable ∧ ∃ ψ : C(B.domRestrict '' P, ℝ),
      ∀ x : P, dist (φ x) y.val = ψ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩ := fun y ↦
    exists_countable_factor_of_isClosed_real hP
      ⟨fun x ↦ dist (φ x) y.val, φ.continuous.dist continuous_const⟩
  choose B_of hB_cnt ψ_of hψ_of using hfac
  let B : Set A := ⋃ y : D, B_of y
  have hBcnt : B.Countable := Set.countable_iUnion hB_cnt
  let π : P → (B.domRestrict '' P) := fun x ↦ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩
  have hπ_cont : Continuous π :=
    Continuous.subtype_mk ((Pi.continuous_domRestrict B).comp continuous_subtypeVal) _
  have hπ_surj : Function.Surjective π := by
    rintro ⟨z, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hfib : ∀ x₁ x₂ : P, π x₁ = π x₂ → φ x₁ = φ x₂ := by
    intro x₁ x₂ hπeq
    have hBeq : B.domRestrict x₁.val = B.domRestrict x₂.val := congrArg Subtype.val hπeq
    have hdist_eq : ∀ y : D, dist (φ x₁) y.val = dist (φ x₂) y.val := by
      intro y
      have hBy_eq : (B_of y).domRestrict x₁.val = (B_of y).domRestrict x₂.val := by
        ext ⟨a, ha⟩
        exact congr_fun hBeq ⟨a, Set.mem_iUnion.mpr ⟨y, ha⟩⟩
      rw [hψ_of y x₁, hψ_of y x₂]
      exact congrArg (ψ_of y) (Subtype.ext hBy_eq)
    have hzero : dist (φ x₁) (φ x₂) ≤ 0 := by
      by_contra! hpos
      obtain ⟨y, hyD, hyB⟩ := hDdense.exists_mem_open Metric.isOpen_ball
        ⟨φ x₁, Metric.mem_ball_self (by positivity : 0 < dist (φ x₁) (φ x₂) / 2)⟩
      have h1 : dist y (φ x₁) < dist (φ x₁) (φ x₂) / 2 := Metric.mem_ball.mp hyB
      have h2 : dist y (φ x₂) = dist y (φ x₁) := by
        rw [dist_comm y (φ x₂), dist_comm y (φ x₁)]
        exact (hdist_eq ⟨y, hyD⟩).symm
      have htri : dist (φ x₁) (φ x₂) ≤ dist y (φ x₁) + dist y (φ x₂) := by
        rw [dist_comm y (φ x₁)]
        exact dist_triangle _ _ _
      linarith
    exact dist_le_zero.mp hzero
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  obtain ⟨ψ, hψ⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj φ hfib
  exact ⟨B, hBcnt, ψ, fun x ↦ (hψ x).symm⟩

/-- Countable coordinate factorization into countable subproducts: for any closed subset `P` of
a product `∀ a : A, F a` of compact metric spaces, countable coordinate set `C : Set A`, and
continuous map `φ : C(P, ∀ c : C, F c)`, there exist a countable superset `B : Set A` with
`C ⊆ B` and a continuous map `ψ : C(B.domRestrict '' P, ∀ c : C, F c)` factoring `φ`. -/
theorem exists_countable_factor_pi_countable {A : Type*} {F : A → Type*}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)]
    {P : Set (∀ a : A, F a)} (hP : IsClosed P) {C : Set A} (hC : C.Countable)
    (φ : C(P, ∀ c : C, F c)) :
    ∃ B : Set A, B.Countable ∧ C ⊆ B ∧ ∃ ψ : C(B.domRestrict '' P, ∀ c : C, F c),
      ∀ x : P, φ x = ψ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩ := by
  have : Countable ↥C := hC.to_subtype
  have hfac : ∀ c : C, ∃ B : Set A, B.Countable ∧ ∃ ψ : C(B.domRestrict '' P, F c),
      ∀ x : P, φ x c = ψ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩ := fun c ↦
    exists_countable_factor_of_isClosed_metric hP
      ⟨fun x ↦ φ x c, (continuous_apply c).comp φ.continuous⟩
  choose B_of hB_cnt ψ_of hψ_of using hfac
  let B : Set A := C ∪ ⋃ c : C, B_of c
  have hBcnt : B.Countable := hC.union (Set.countable_iUnion hB_cnt)
  let π : P → (B.domRestrict '' P) := fun x ↦ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩
  have hπ_cont : Continuous π :=
    Continuous.subtype_mk ((Pi.continuous_domRestrict B).comp continuous_subtypeVal) _
  have hπ_surj : Function.Surjective π := by
    rintro ⟨z, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hfib : ∀ x₁ x₂ : P, π x₁ = π x₂ → φ x₁ = φ x₂ := by
    intro x₁ x₂ hπeq
    have hBeq : B.domRestrict x₁.val = B.domRestrict x₂.val := congrArg Subtype.val hπeq
    ext c
    have hBc_eq : (B_of c).domRestrict x₁.val = (B_of c).domRestrict x₂.val := by
      ext ⟨a, ha⟩
      exact congr_fun hBeq ⟨a, Set.mem_union_right C (Set.mem_iUnion.mpr ⟨c, ha⟩)⟩
    rw [hψ_of c x₁, hψ_of c x₂]
    exact congrArg (ψ_of c) (Subtype.ext hBc_eq)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  obtain ⟨ψ, hψ⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj φ hfib
  exact ⟨B, hBcnt, Set.subset_union_left, ψ, fun x ↦ (hψ x).symm⟩

/-- Non-degenerate witness for Mibu's coordinate factorization on the uncountable Cantor cube
`Set ℕ → Bool`: there exist a nonconstant continuous real-valued map `φ : C(Set ℕ → Bool, ℝ)`,
a nonempty countable coordinate set `B : Set (Set ℕ)` whose complement `Bᶜ` is uncountable, and
a continuous map `ψ : C(B → Bool, ℝ)` factoring `φ` through `B.domRestrict`. -/
theorem exists_nontrivial_countable_factor_witness :
    ∃ (φ : C(Set ℕ → Bool, ℝ)) (B : Set (Set ℕ)) (ψ : C(B → Bool, ℝ)),
      (∃ x₁ x₂ : Set ℕ → Bool, φ x₁ ≠ φ x₂) ∧
      B.Nonempty ∧ B.Countable ∧ ¬ Bᶜ.Countable ∧
      ∀ x : Set ℕ → Bool, φ x = ψ (B.domRestrict x) := by
  let φ : C(Set ℕ → Bool, ℝ) :=
    ⟨fun x ↦ if x ∅ then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (continuous_apply (∅ : Set ℕ))⟩
  obtain ⟨B, hBcnt, ψ, hψ⟩ := exists_countable_factor_real φ
  have hne_val : φ (fun _ ↦ false) ≠ φ (fun _ ↦ true) := by
    change (if false then (1 : ℝ) else 0) ≠ (if true then (1 : ℝ) else 0)
    norm_num
  have hBne : B.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    apply hne_val
    rw [hψ (fun _ ↦ false), hψ (fun _ ↦ true)]
    congr 1
    ext ⟨_, hb⟩
    exact False.elim hb
  have hBc_unc : ¬ Bᶜ.Countable := by
    intro hBc
    have huniv : (Set.univ : Set (Set ℕ)).Countable := by
      rw [← Set.union_compl_self B]
      exact hBcnt.union hBc
    have hcnt : Countable (Set ℕ) := Set.countable_univ_iff.mp huniv
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    obtain ⟨n, hn⟩ := hf {m : ℕ | m ∉ f m}
    have hiff : n ∈ f n ↔ n ∉ f n := by
      conv_lhs => rw [hn]
      rfl
    exact not_iff_self hiff.symm
  exact ⟨φ, B, ψ, ⟨fun _ ↦ false, fun _ ↦ true, hne_val⟩, hBne, hBcnt, hBc_unc, hψ⟩

end TopologicalSpace
