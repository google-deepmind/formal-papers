/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.RealClosure.PuiseuxHahnSeries
public import Mathlib.Algebra.Order.Module.HahnEmbedding

import Mathlib.Algebra.Order.Ring.Archimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Analysis.Real.Cardinality

/-!
# Archimedean Representative Sets, Truncation-Closed Hahn Embeddings, and Archimedean Completeness

This module develops four interconnected foundational results on linearly ordered additive groups,
linearly ordered real vector spaces, and lexicographically ordered Hahn series fields:

1. **Archimedean representative sets** (`PaperLib.ArchimedeanClass.IsRepSet`,
   `PaperLib.ArchimedeanClass.IsPosRepSet`): selections `A : Set V` picking a unique nonzero
   (respectively positive) representative from each finite Archimedean class of a linearly ordered
   abelian group `V`, their canonical equivalence
   `PaperLib.ArchimedeanClass.IsRepSet.finiteArchimedeanClassEquiv : A ≃ FiniteArchimedeanClass V`,
   the existence of positive representative sets (`PaperLib.ArchimedeanClass.exists_isPosRepSet`),
   and the shifted order embedding `PaperLib.ArchimedeanClass.IsPosRepSet.negSubOrderEmbedding`
   mapping `c ↦ u - rep c` inside `V`.
2. **Truncation-closed Hausner–Wendel Hahn embedding and Hölder's theorem**
   (`PaperLib.LinearMap.exists_hahnEmbedding_of_isPosRepSet`,
   `PaperLib.LinearMap.exists_hahnEmbedding_of_orderEmbedding`,
   `PaperLib.LinearMap.exists_bijective_strictMono_real_of_archimedean`): explicit
   `HahnEmbedding.Seed ℝ V ℝ` from a positive representative set `A`, producing a strictly monotone
   `ℝ`-linear embedding `F : V →ₗ[ℝ] Lex ℝ⟦FiniteArchimedeanClass V⟧` mapping each `v ∈ A` to the
   unit monomial `toLex (HahnSeries.single (FiniteArchimedeanClass.mk v hv) 1)` and closed under
   all lower truncations `HahnSeries.truncLTLinearMap`; its lift along any order embedding
   `ι : FiniteArchimedeanClass V ↪o Γ` into a linearly ordered type `Γ`; and Hölder's order-linear
   isomorphism theorem onto `ℝ` for nontrivial Archimedean ordered `ℝ`-vector spaces.
3. **Archimedean completeness** (`PaperLib.Field.IsArchimedeanComplete`,
   `PaperLib.HahnSeries.surjective_of_archimedeanEquiv`,
   `PaperLib.HahnSeries.isArchimedeanComplete_lex`): a strictly ordered field `K : Type u` is
   Archimedean-complete when every strictly monotone ring homomorphism `K →+* K'` into a
   same-universe strictly ordered field hitting all Archimedean classes is surjective; every
   `Lex ℝ⟦Γ⟧` satisfies the universe-polymorphic Archimedean surjectivity property and hence
   `PaperLib.Field.IsArchimedeanComplete (Lex ℝ⟦Γ⟧)`.
4. **Concrete witnesses and sharpness**: `ℝ` is Archimedean-complete
   (`PaperLib.Field.isArchimedeanComplete_real`), whereas `ℚ`
   (`PaperLib.Field.not_isArchimedeanComplete_rat`) and the real Puiseux series field
   `TauCeti.puiseuxField ℝ` (`PaperLib.HahnSeries.not_isArchimedeanComplete_puiseuxField_real`)
   fail Archimedean completeness.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ArchimedeanClass.IsRepSet`, `PaperLib.ArchimedeanClass.IsRepSet.rep`,
  `PaperLib.ArchimedeanClass.IsRepSet.finiteArchimedeanClassEquiv`
- `PaperLib.ArchimedeanClass.IsPosRepSet`,
  `PaperLib.ArchimedeanClass.IsPosRepSet.negSubOrderEmbedding`,
  `PaperLib.ArchimedeanClass.IsPosRepSet.hahnSeed`
- `PaperLib.Field.IsArchimedeanComplete`

## Main results

- `PaperLib.ArchimedeanClass.exists_isPosRepSet`
- `PaperLib.FiniteArchimedeanClass.ball_sup_span_singleton_eq_closedBall`
- `PaperLib.LinearMap.exists_hahnEmbedding_of_isPosRepSet`,
  `PaperLib.LinearMap.exists_hahnEmbedding_of_orderEmbedding`,
  `PaperLib.LinearMap.exists_bijective_strictMono_real_of_archimedean`
- `PaperLib.Field.isArchimedeanComplete_real`, `PaperLib.Field.not_isArchimedeanComplete_rat`
- `PaperLib.HahnSeries.surjective_of_archimedeanEquiv`,
  `PaperLib.HahnSeries.isArchimedeanComplete_lex`,
  `PaperLib.HahnSeries.not_isArchimedeanComplete_puiseuxField_real`

## References

* [L. Fuchs, *Partially Ordered Algebraic Systems*][fuchs1963] (1963), Pergamon Press, Oxford,
  MR171864, Zbl 0137.02001.
* [M. Hausner and J. G. Wendel, *Ordered vector spaces*][hausnerwendel1952] (1952), Proc. Amer.
  Math. Soc. 3, 977–982, doi:10.2307/2031746, MR52045.
* [H. Hahn, *Über die nichtarchimedischen Größensysteme*][hahn1995] (1995), in *Hans Hahn
  Gesammelte Abhandlungen*, Springer-Verlag, Vienna, 445–499, doi:10.1007/978-3-7091-6601-7_18.
* [A. Bigard, K. Keimel, and S. Wolfenstein, *Groupes et Anneaux Réticulés*][bigard1977] (1977),
  Springer-Verlag, Berlin, doi:10.1007/bfb0067004.
* [A. M. W. Glass, *Partially Ordered Groups*][glass1999] (1999), World Scientific, Singapore,
  doi:10.1142/3811.
* Arthur Paul Pedersen, Samuel Allen Alexander, *Formal Power Series Representations in
  Probability and Expected Utility Theory*, arXiv:2508.00294 (2025) (source licensed under CC BY
  4.0).

## Tags

Archimedean class, representative set, Hahn embedding theorem, Hausner-Wendel, Hölder theorem,
Archimedean completeness, Hahn series, Puiseux series
-/

public section

open scoped HahnSeries
open ArchimedeanClass

namespace PaperLib

universe u v

/-! ### Section 1: Archimedean Representative Sets -/

namespace ArchimedeanClass

section RepSet

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

/-- A subset `A : Set V` is a **set of Archimedean representatives** if every element of `A` is
nonzero and every finite Archimedean class of `V` contains a unique element of `A`. -/
@[expose]
def IsRepSet (A : Set V) : Prop :=
  (∀ v ∈ A, v ≠ 0) ∧ ∀ c : FiniteArchimedeanClass V, ∃! v, v ∈ A ∧ mk v = c.val

/-- Definitional unfolding of `ArchimedeanClass.IsRepSet`. -/
theorem isRepSet_def (A : Set V) :
    IsRepSet A ↔
      (∀ v ∈ A, v ≠ 0) ∧ ∀ c : FiniteArchimedeanClass V, ∃! v, v ∈ A ∧ mk v = c.val :=
  Iff.rfl

namespace IsRepSet

/-- Every element of a representative set is nonzero. -/
theorem ne_zero {A : Set V} (hA : IsRepSet A) {v : V} (hv : v ∈ A) : v ≠ 0 := hA.1 v hv

/-- Every finite Archimedean class contains a unique element of `A`. -/
theorem existsUnique {A : Set V} (hA : IsRepSet A) (c : FiniteArchimedeanClass V) :
    ∃! v, v ∈ A ∧ mk v = c.val := hA.2 c

/-- The unique representative in `A` of a finite Archimedean class `c`. -/
@[expose]
noncomputable def rep {A : Set V} (hA : IsRepSet A) (c : FiniteArchimedeanClass V) : V :=
  (hA.2 c).exists.choose

/-- The representative `hA.rep c` belongs to `A`. -/
theorem rep_mem {A : Set V} (hA : IsRepSet A) (c : FiniteArchimedeanClass V) : hA.rep c ∈ A :=
  (hA.2 c).exists.choose_spec.1

/-- The Archimedean class of `hA.rep c` is `c`. -/
@[simp]
theorem mk_rep {A : Set V} (hA : IsRepSet A) (c : FiniteArchimedeanClass V) :
    mk (hA.rep c) = c.val :=
  (hA.2 c).exists.choose_spec.2

/-- Every representative `hA.rep c` is nonzero. -/
theorem rep_ne_zero {A : Set V} (hA : IsRepSet A) (c : FiniteArchimedeanClass V) :
    hA.rep c ≠ 0 :=
  hA.ne_zero (hA.rep_mem c)

/-- The finite Archimedean class of `hA.rep c` equals `c`. -/
@[simp]
theorem finiteArchimedeanClassMk_rep {A : Set V} (hA : IsRepSet A)
    (c : FiniteArchimedeanClass V) :
    FiniteArchimedeanClass.mk (hA.rep c) (hA.rep_ne_zero c) = c :=
  Subtype.ext (hA.mk_rep c)

/-- Uniqueness characterization of `hA.rep c` among elements of `A`. -/
theorem rep_eq_of_mem {A : Set V} (hA : IsRepSet A) {c : FiniteArchimedeanClass V} {v : V}
    (hv : v ∈ A) (hc : mk v = c.val) : hA.rep c = v :=
  (hA.2 c).unique ⟨hA.rep_mem c, hA.mk_rep c⟩ ⟨hv, hc⟩

/-- Taking `hA.rep` of the finite Archimedean class of `v ∈ A` recovers `v`. -/
@[simp]
theorem rep_finiteArchimedeanClassMk {A : Set V} (hA : IsRepSet A) {v : V} (hv : v ∈ A) :
    hA.rep (FiniteArchimedeanClass.mk v (hA.ne_zero hv)) = v :=
  hA.rep_eq_of_mem hv rfl

/-- The representative selector `hA.rep` is injective. -/
theorem rep_injective {A : Set V} (hA : IsRepSet A) : Function.Injective hA.rep := by
  intro c₁ c₂ h
  have hmk : mk (hA.rep c₁) = mk (hA.rep c₂) := congrArg mk h
  rw [hA.mk_rep c₁, hA.mk_rep c₂] at hmk
  exact Subtype.ext hmk

/-- Equality of representatives `hA.rep c₁ = hA.rep c₂` reduces to `c₁ = c₂`. -/
@[simp]
theorem rep_inj {A : Set V} (hA : IsRepSet A) {c₁ c₂ : FiniteArchimedeanClass V} :
    hA.rep c₁ = hA.rep c₂ ↔ c₁ = c₂ :=
  hA.rep_injective.eq_iff

/-- Canonical bijection between a representative set `A` and `FiniteArchimedeanClass V`. -/
@[expose]
noncomputable def finiteArchimedeanClassEquiv {A : Set V} (hA : IsRepSet A) :
    A ≃ FiniteArchimedeanClass V where
  toFun v := FiniteArchimedeanClass.mk v.val (hA.ne_zero v.property)
  invFun c := ⟨hA.rep c, hA.rep_mem c⟩
  left_inv v := Subtype.ext (hA.rep_finiteArchimedeanClassMk v.property)
  right_inv c := hA.finiteArchimedeanClassMk_rep c

/-- Forward evaluation of `IsRepSet.finiteArchimedeanClassEquiv`. -/
@[simp]
theorem finiteArchimedeanClassEquiv_apply {A : Set V} (hA : IsRepSet A) (v : A) :
    hA.finiteArchimedeanClassEquiv v =
      FiniteArchimedeanClass.mk v.val (hA.ne_zero v.property) := rfl

/-- Inverse evaluation of `IsRepSet.finiteArchimedeanClassEquiv`. -/
@[simp]
theorem finiteArchimedeanClassEquiv_symm_apply {A : Set V} (hA : IsRepSet A)
    (c : FiniteArchimedeanClass V) :
    hA.finiteArchimedeanClassEquiv.symm c = ⟨hA.rep c, hA.rep_mem c⟩ := rfl

end IsRepSet

/-- A subset `A : Set V` is a **positive Archimedean representative set** if it is a set of
Archimedean representatives whose elements are all strictly positive. -/
@[expose]
def IsPosRepSet (A : Set V) : Prop :=
  IsRepSet A ∧ ∀ v ∈ A, 0 < v

/-- Definitional unfolding of `ArchimedeanClass.IsPosRepSet`. -/
theorem isPosRepSet_def (A : Set V) :
    IsPosRepSet A ↔ IsRepSet A ∧ ∀ v ∈ A, 0 < v :=
  Iff.rfl

/-- Characterization of `ArchimedeanClass.IsPosRepSet` in terms of positivity and unique
representation of every finite Archimedean class. -/
theorem isPosRepSet_iff {A : Set V} :
    IsPosRepSet A ↔
      (∀ v ∈ A, 0 < v) ∧ ∀ c : FiniteArchimedeanClass V, ∃! v, v ∈ A ∧ mk v = c.val :=
  ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨fun v hv ↦ (h.1 v hv).ne', h.2⟩, h.1⟩⟩

namespace IsPosRepSet

/-- Every positive representative set is a representative set. -/
theorem isRepSet {A : Set V} (hA : IsPosRepSet A) : IsRepSet A := hA.1

/-- Every element of a positive representative set is strictly positive. -/
theorem pos {A : Set V} (hA : IsPosRepSet A) {v : V} (hv : v ∈ A) : 0 < v := hA.2 v hv

/-- Every chosen representative `hA.isRepSet.rep c` is strictly positive. -/
theorem rep_pos {A : Set V} (hA : IsPosRepSet A) (c : FiniteArchimedeanClass V) :
    0 < hA.isRepSet.rep c :=
  hA.pos (hA.isRepSet.rep_mem c)

/-- On a positive representative set, larger Archimedean classes correspond to smaller
representatives (`≤`). -/
@[simp]
theorem rep_le_rep_iff {A : Set V} (hA : IsPosRepSet A) {c₁ c₂ : FiniteArchimedeanClass V} :
    hA.isRepSet.rep c₂ ≤ hA.isRepSet.rep c₁ ↔ c₁ ≤ c₂ := by
  constructor
  · intro h
    have hmk := mk_antitoneOn (hA.rep_pos c₂).le (hA.rep_pos c₁).le h
    rw [hA.isRepSet.mk_rep c₁, hA.isRepSet.mk_rep c₂] at hmk
    exact Subtype.coe_le_coe.mp hmk
  · intro h
    rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hmk : mk (hA.isRepSet.rep c₁) < mk (hA.isRepSet.rep c₂) := by
        rw [hA.isRepSet.mk_rep c₁, hA.isRepSet.mk_rep c₂]
        exact Subtype.coe_lt_coe.mpr hlt
      exact (lt_of_mk_lt_mk_of_nonneg hmk (hA.rep_pos c₁).le).le

/-- On a positive representative set, strictly larger Archimedean classes correspond to strictly
smaller representatives (`<`). -/
@[simp]
theorem rep_lt_rep_iff {A : Set V} (hA : IsPosRepSet A) {c₁ c₂ : FiniteArchimedeanClass V} :
    hA.isRepSet.rep c₂ < hA.isRepSet.rep c₁ ↔ c₁ < c₂ :=
  lt_iff_lt_of_le_iff_le hA.rep_le_rep_iff

/-- Order embedding `FiniteArchimedeanClass V ↪o V` sending `c` to `u - rep c` for a fixed shift
`u : V` (in particular for `u ∈ A`, mapping the Archimedean class of `u` to `0`). -/
@[expose]
noncomputable def negSubOrderEmbedding {A : Set V} (hA : IsPosRepSet A) (u : V) :
    FiniteArchimedeanClass V ↪o V where
  toFun c := u - hA.isRepSet.rep c
  inj' _ _ h := hA.isRepSet.rep_injective (sub_right_inj.mp h)
  map_rel_iff' {_ _} := (sub_le_sub_iff_left u).trans hA.rep_le_rep_iff

/-- Evaluation of `IsPosRepSet.negSubOrderEmbedding`. -/
@[simp]
theorem negSubOrderEmbedding_apply {A : Set V} (hA : IsPosRepSet A) (u : V)
    (c : FiniteArchimedeanClass V) :
    hA.negSubOrderEmbedding u c = u - hA.isRepSet.rep c := rfl

/-- Shifting by `u ∈ A` sends the finite Archimedean class of `u` to `0 : V`. -/
theorem negSubOrderEmbedding_mk_self {A : Set V} (hA : IsPosRepSet A) {u : V} (hu : u ∈ A) :
    hA.negSubOrderEmbedding u (FiniteArchimedeanClass.mk u (hA.isRepSet.ne_zero hu)) = 0 := by
  rw [negSubOrderEmbedding_apply, IsRepSet.rep_finiteArchimedeanClassMk hA.isRepSet hu, sub_self]

end IsPosRepSet

end RepSet

/-- Every linearly ordered abelian group admits a positive Archimedean representative set. -/
theorem exists_isPosRepSet (V : Type*) [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] :
    ∃ A : Set V, IsPosRepSet A := by
  refine ⟨Set.range fun c : FiniteArchimedeanClass V ↦ |c.val.out|, isPosRepSet_iff.mpr ⟨?_, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩
    rw [abs_pos]
    intro hzero
    have hmk : mk c.val.out = c.val := mk_out c.val
    rw [hzero, mk_zero] at hmk
    exact c.property hmk.symm
  · intro c
    refine ⟨|c.val.out|, ⟨⟨c, rfl⟩, by rw [mk_abs, mk_out]⟩, ?_⟩
    rintro y ⟨⟨d, rfl⟩, hy⟩
    have hdc : d = c := Subtype.ext (by rw [mk_abs, mk_out] at hy; exact hy)
    rw [hdc]

end ArchimedeanClass

/-! ### Section 2: Truncation-Closed Hausner–Wendel Hahn Embedding and Hölder's Theorem -/

section OrderedRealModule

private lemma smul_lt_smul_of_pos_right_real {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] [Module ℝ V] [IsOrderedModule ℝ V] {r : V} (hr : 0 < r)
    {a b : ℝ} (hab : a < b) : a • r < b • r := by
  have hdiff : 0 < b - a := sub_pos.mpr hab
  refine sub_pos.mp ?_
  rw [← sub_smul]
  refine lt_of_le_of_ne (smul_nonneg hdiff.le hr.le) fun hzero ↦ hr.ne' ?_
  have hinv := congrArg (fun x ↦ (b - a)⁻¹ • x) hzero.symm
  simpa only [smul_smul, inv_mul_cancel₀ hdiff.ne', one_smul, smul_zero] using hinv

private lemma smul_lt_smul_of_pos_left_real {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] [Module ℝ V] [IsOrderedModule ℝ V] {a : ℝ} (ha : 0 < a)
    {x y : V} (hxy : x < y) : a • x < a • y := by
  have hdiff : 0 < y - x := sub_pos.mpr hxy
  refine sub_pos.mp ?_
  rw [← smul_sub]
  refine lt_of_le_of_ne (smul_nonneg ha.le hdiff.le) fun hzero ↦ hdiff.ne' ?_
  have hinv := congrArg (fun z ↦ a⁻¹ • z) hzero.symm
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_zero] using hinv

private lemma smul_pos_iff_of_pos_real {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] [Module ℝ V] [IsOrderedModule ℝ V] {r : V} (hr : 0 < r)
    {a : ℝ} : 0 < a • r ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ by
    simpa only [zero_smul] using smul_lt_smul_of_pos_right_real hr ha⟩
  by_contra! ha
  exact h.not_ge (by simpa only [zero_smul] using smul_le_smul_of_nonneg_right ha hr.le)

/-- In a linearly ordered `ℝ`-vector space `V`, any strictly positive element `r` of finite
Archimedean class `c` spans a complement of `FiniteArchimedeanClass.ball ℝ c` inside
`FiniteArchimedeanClass.closedBall ℝ c`. -/
theorem FiniteArchimedeanClass.ball_sup_span_singleton_eq_closedBall
    {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    [Module ℝ V] [IsOrderedModule ℝ V] {c : FiniteArchimedeanClass V} {r : V}
    (hr : 0 < r) (hrc : ArchimedeanClass.mk r = c.val) :
    FiniteArchimedeanClass.ball ℝ c ⊔ Submodule.span ℝ {r} =
      FiniteArchimedeanClass.closedBall ℝ c := by
  refine le_antisymm ?_ ?_
  · refine sup_le (FiniteArchimedeanClass.ball_lt_closedBall (K := ℝ)).le ?_
    rw [Submodule.span_singleton_le_iff_mem, FiniteArchimedeanClass.mem_closedBall_iff]
    intro _
    rw [← Subtype.coe_le_coe, FiniteArchimedeanClass.val_mk, hrc]
  · intro x hx
    rw [FiniteArchimedeanClass.mem_closedBall_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    have hmk : ArchimedeanClass.mk r ≤ ArchimedeanClass.mk x := by
      rw [hrc, ← FiniteArchimedeanClass.val_mk hx0, Subtype.coe_le_coe]
      exact hx hx0
    obtain ⟨n, hn⟩ := hmk
    have hnr : |x| ≤ (n : ℝ) • r := by
      simpa only [ArchimedeanOrder.val_of, abs_of_pos hr, Nat.cast_smul_eq_nsmul] using hn
    let S : Set ℝ := {t : ℝ | t • r ≤ x}
    have hS_ne : S.Nonempty := ⟨-(n : ℝ), by
      change (-(n : ℝ)) • r ≤ x
      rw [neg_smul]
      exact (neg_le_neg hnr).trans (neg_abs_le x)⟩
    have hS_bdd : BddAbove S := ⟨n, fun t ht ↦ by
      change t • r ≤ x at ht
      by_contra! hgt
      exact (ht.trans ((le_abs_self x).trans hnr)).not_gt
        (smul_lt_smul_of_pos_right_real hr hgt)⟩
    let t₀ : ℝ := sSup S
    have hrem_closed : x - t₀ • r ∈ FiniteArchimedeanClass.closedBall ℝ c := by
      refine Submodule.sub_mem _
        (by simpa only [FiniteArchimedeanClass.mem_closedBall_iff] using hx)
        (Submodule.smul_mem _ t₀ ?_)
      rw [FiniteArchimedeanClass.mem_closedBall_iff]
      intro _
      rw [← Subtype.coe_le_coe, FiniteArchimedeanClass.val_mk, hrc]
    have hrem_ball : x - t₀ • r ∈ FiniteArchimedeanClass.ball ℝ c := by
      rw [FiniteArchimedeanClass.mem_ball_iff]
      intro hne
      by_contra! hge
      have heq_cls : ArchimedeanClass.mk (x - t₀ • r) = ArchimedeanClass.mk r := by
        rw [hrc]
        rw [FiniteArchimedeanClass.mem_closedBall_iff] at hrem_closed
        exact le_antisymm
          (by simpa only [← Subtype.coe_le_coe, FiniteArchimedeanClass.val_mk] using hge)
          (by simpa only [← Subtype.coe_le_coe, FiniteArchimedeanClass.val_mk] using
            hrem_closed hne)
      obtain ⟨m, hm⟩ := (ArchimedeanClass.mk_eq_mk.mp heq_cls).1
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hstep : (1 / (m + 1 : ℝ)) • r < |x - t₀ • r| := by
        have hm1 : r < (m + 1 : ℝ) • |x - t₀ • r| := by
          have hle_m : r ≤ (m : ℝ) • |x - t₀ • r| := by
            simpa only [ArchimedeanOrder.val_of, abs_of_pos hr, Nat.cast_smul_eq_nsmul] using hm
          have hlt_one : (0 : V) < (1 : ℝ) • |x - t₀ • r| := by
            simpa only [one_smul, abs_pos] using hne
          calc r ≤ (m : ℝ) • |x - t₀ • r| := hle_m
            _ < (m : ℝ) • |x - t₀ • r| + (1 : ℝ) • |x - t₀ • r| := lt_add_of_pos_right _ hlt_one
            _ = (m + 1 : ℝ) • |x - t₀ • r| := by rw [add_smul]
        have hlt := smul_lt_smul_of_pos_left_real (inv_pos.mpr hm_pos) hm1
        simpa only [one_div, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul] using hlt
      rcases lt_trichotomy (x - t₀ • r) 0 with hneg | hzero | hpos
      · have hlt_x : x < (t₀ - 1 / (m + 1 : ℝ)) • r := by
          rw [abs_of_neg hneg, neg_sub] at hstep
          rw [sub_smul]
          exact lt_sub_iff_add_lt.mpr (by rwa [add_comm, ← lt_sub_iff_add_lt])
        obtain ⟨t, htS, htl⟩ :=
          (lt_csSup_iff hS_bdd hS_ne).mp (sub_lt_self t₀ (one_div_pos.mpr hm_pos))
        exact hlt_x.not_ge ((smul_lt_smul_of_pos_right_real hr htl).le.trans htS)
      · exact hne hzero
      · have hle_S : t₀ + 1 / (m + 1 : ℝ) ∈ S := by
          change (t₀ + 1 / (m + 1 : ℝ)) • r ≤ x
          rw [abs_of_pos hpos] at hstep
          rw [add_smul]
          have hlt := lt_sub_iff_add_lt.mp hstep
          rw [add_comm] at hlt
          exact hlt.le
        exact (le_csSup hS_bdd hle_S).not_gt (lt_add_of_pos_right t₀ (one_div_pos.mpr hm_pos))
    have hdecomp : x = (x - t₀ • r) + t₀ • r := by abel
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hrem_ball)
      (Submodule.mem_sup_right (Submodule.smul_mem _ t₀ (Submodule.mem_span_singleton_self r)))

namespace ArchimedeanClass.IsPosRepSet

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
  [Module ℝ V] [IsOrderedModule ℝ V]

/-- Explicit `HahnEmbedding.Seed ℝ V ℝ` attached to a positive Archimedean representative set
`A : Set V`, with `stratum c = Submodule.span ℝ {rep c}` and `coeff c (rep c) = 1`. -/
@[expose]
noncomputable def hahnSeed {A : Set V} (hA : IsPosRepSet A) : HahnEmbedding.Seed ℝ V ℝ where
  stratum c := Submodule.span ℝ {hA.isRepSet.rep c}
  disjoint_ball_stratum c := by
    rw [Submodule.disjoint_def]
    intro x hx_ball hx_span
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
    by_cases ht : t = 0
    · simp only [ht, zero_smul]
    · exfalso
      have hr_ball : hA.isRepSet.rep c ∈ FiniteArchimedeanClass.ball ℝ c := by
        simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
          Submodule.smul_mem _ t⁻¹ hx_ball
      rw [FiniteArchimedeanClass.mem_ball_iff] at hr_ball
      have hlt := hr_ball (hA.isRepSet.rep_ne_zero c)
      rw [hA.isRepSet.finiteArchimedeanClassMk_rep] at hlt
      exact lt_irrefl c hlt
  ball_sup_stratum_eq c :=
    FiniteArchimedeanClass.ball_sup_span_singleton_eq_closedBall
      (hA.rep_pos c) (hA.isRepSet.mk_rep c)
  coeff c := (LinearEquiv.coord ℝ V (hA.isRepSet.rep c) (hA.isRepSet.rep_ne_zero c)).toLinearMap
  strictMono_coeff c := by
    intro x y hxy
    let e := LinearEquiv.coord ℝ V (hA.isRepSet.rep c) (hA.isRepSet.rep_ne_zero c)
    have hsub_pos : (0 : V) < (e y - e x) • hA.isRepSet.rep c := by
      rw [sub_smul, LinearEquiv.coord_apply_smul, LinearEquiv.coord_apply_smul]
      exact sub_pos.mpr hxy
    refine sub_pos.mp ?_
    by_contra! hle
    have hle0 := smul_le_smul_of_nonneg_right hle (hA.rep_pos c).le
    rw [zero_smul] at hle0
    exact hsub_pos.not_ge hle0

/-- Each stratum of `hA.hahnSeed` is the one-dimensional span of `hA.isRepSet.rep c`. -/
@[simp]
theorem hahnSeed_stratum {A : Set V} (hA : IsPosRepSet A) (c : FiniteArchimedeanClass V) :
    hA.hahnSeed.stratum c = Submodule.span ℝ {hA.isRepSet.rep c} := rfl

/-- The coefficient linear map of `hA.hahnSeed` sends `hA.isRepSet.rep c` to `1`. -/
theorem hahnSeed_coeff_rep {A : Set V} (hA : IsPosRepSet A) (c : FiniteArchimedeanClass V) :
    hA.hahnSeed.coeff c ⟨hA.isRepSet.rep c, Submodule.mem_span_singleton_self _⟩ = 1 :=
  LinearEquiv.coord_self ℝ V (hA.isRepSet.rep c) (hA.isRepSet.rep_ne_zero c)

end ArchimedeanClass.IsPosRepSet

namespace LinearMap

section HahnEmbedding

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
  [Module ℝ V] [IsOrderedModule ℝ V]

/-- **Truncation-closed Hausner–Wendel Hahn Embedding**: given a positive Archimedean
representative set `A : Set V` in a linearly ordered `ℝ`-vector space `V`, there exists a
strictly monotone `ℝ`-linear map `F : V →ₗ[ℝ] Lex ℝ⟦FiniteArchimedeanClass V⟧` sending every
`v ∈ A` to the unit monomial at its Archimedean class and whose image is closed under all lower
truncations `HahnSeries.truncLTLinearMap ℝ c`. -/
theorem exists_hahnEmbedding_of_isPosRepSet
    {A : Set V} (hA : ArchimedeanClass.IsPosRepSet A) :
    ∃ F : V →ₗ[ℝ] Lex ℝ⟦FiniteArchimedeanClass V⟧,
      StrictMono F ∧
      (∀ v ∈ A, ∀ hv : v ≠ 0,
        F v = toLex (HahnSeries.single (FiniteArchimedeanClass.mk v hv) 1)) ∧
      (∀ (x : V) (c : FiniteArchimedeanClass V),
        toLex (HahnSeries.truncLTLinearMap ℝ c (ofLex (F x))) ∈ LinearMap.range F) := by
  obtain ⟨e, hdomain⟩ := HahnEmbedding.Partial.exists_domain_eq_top hA.hahnSeed
  obtain ⟨⟨fdomain, f⟩, hpartial⟩ := e
  change fdomain = ⊤ at hdomain
  subst hdomain
  let F : V →ₗ[ℝ] Lex ℝ⟦FiniteArchimedeanClass V⟧ := f ∘ₗ LinearMap.id.codRestrict ⊤ (by simp)
  refine ⟨F, ?_, ?_, ?_⟩
  · refine hpartial.strictMono.comp fun _ _ h ↦ ?_
    simpa only [LinearMap.codRestrict_apply, LinearMap.id_apply, ← Subtype.coe_lt_coe] using h
  · intro v hvA hv0
    let c := FiniteArchimedeanClass.mk v hv0
    have hv_stratum : v ∈ hA.hahnSeed.stratum c := by
      rw [hA.hahnSeed_stratum, ← hA.isRepSet.rep_finiteArchimedeanClassMk hvA]
      exact Submodule.mem_span_singleton_self _
    have hmem := HahnEmbedding.Partial.apply_of_mem_stratum
      ⟨⟨⊤, f⟩, hpartial⟩ (x := ⟨v, trivial⟩) hv_stratum
    change F v = toLex (HahnSeries.single c 1)
    change f ⟨v, trivial⟩ = _ at hmem
    rw [show F v = f ⟨v, trivial⟩ from rfl, hmem]
    congr 2
    have hrep_eq : (⟨v, hv_stratum⟩ : hA.hahnSeed.stratum c) =
        ⟨hA.isRepSet.rep c, Submodule.mem_span_singleton_self _⟩ :=
      Subtype.ext (hA.isRepSet.rep_finiteArchimedeanClassMk hvA).symm
    rw [hrep_eq]
    exact hA.hahnSeed_coeff_rep c
  · intro x c
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := LinearMap.mem_range.mp (hpartial.truncLT_mem_range ⟨x, trivial⟩ c)
    exact ⟨y, hy_eq⟩

/-- **Order-embedding lift of the truncation-closed Hahn embedding**: along any order embedding
`ι : FiniteArchimedeanClass V ↪o Γ` into a linearly ordered type `Γ`, the Hausner–Wendel
embedding lifts to a strictly monotone `ℝ`-linear map `ψ : V →ₗ[ℝ] Lex ℝ⟦Γ⟧` mapping `v ∈ A` to
`toLex (HahnSeries.single (ι (FiniteArchimedeanClass.mk v hv)) 1)` and closed under all lower
truncations `HahnSeries.truncLTLinearMap ℝ γ`. -/
theorem exists_hahnEmbedding_of_orderEmbedding
    {A : Set V} (hA : ArchimedeanClass.IsPosRepSet A)
    {Γ : Type*} [LinearOrder Γ]
    (ι : FiniteArchimedeanClass V ↪o Γ) :
    ∃ ψ : V →ₗ[ℝ] Lex ℝ⟦Γ⟧,
      StrictMono ψ ∧
      (∀ v ∈ A, ∀ hv : v ≠ 0,
        ψ v = toLex (HahnSeries.single (ι (FiniteArchimedeanClass.mk v hv)) 1)) ∧
      (∀ (x : V) (γ : Γ),
        toLex (HahnSeries.truncLTLinearMap ℝ γ (ofLex (ψ x))) ∈ LinearMap.range ψ) := by
  obtain ⟨F, hF_mono, hF_single, hF_trunc⟩ := exists_hahnEmbedding_of_isPosRepSet hA
  let liftMap : Lex ℝ⟦FiniteArchimedeanClass V⟧ →ₗ[ℝ] Lex ℝ⟦Γ⟧ :=
    (toLexLinearEquiv ℝ (HahnSeries Γ ℝ)).toLinearMap ∘ₗ
      HahnSeries.embDomainLinearMap ι ∘ₗ
      (ofLexLinearEquiv ℝ (HahnSeries (FiniteArchimedeanClass V) ℝ)).toLinearMap
  let ψ : V →ₗ[ℝ] Lex ℝ⟦Γ⟧ := liftMap ∘ₗ F
  have hψ_apply (x : V) : ψ x = toLex (HahnSeries.embDomain ι (ofLex (F x))) := rfl
  refine ⟨ψ, (HahnSeries.embDomainOrderEmbedding ι).strictMono.comp hF_mono, ?_, ?_⟩
  · intro v hv hv0
    rw [hψ_apply, hF_single v hv hv0, ofLex_toLex, HahnSeries.embDomain_single]
  · intro x γ
    let T : Set (FiniteArchimedeanClass V) := {c ∈ (ofLex (F x)).support | γ ≤ ι c}
    by_cases hT : T.Nonempty
    · have hT_wf : T.IsWF := (ofLex (F x)).isWF_support.mono (Set.sep_subset _ _)
      let c₀ : FiniteArchimedeanClass V := hT_wf.min hT
      obtain ⟨y, hy⟩ := hF_trunc x c₀
      refine ⟨y, ?_⟩
      apply_fun ofLex
      rw [hψ_apply, hy]
      ext δ
      simp_rw [ofLex_toLex, HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
      by_cases hδ_range : δ ∈ Set.range ι
      · obtain ⟨c, rfl⟩ := hδ_range
        simp_rw [hψ_apply, ofLex_toLex, HahnSeries.embDomain_coeff, HahnSeries.coeff_truncLT]
        split_ifs with hlt hγ hγ
        · rfl
        · by_contra hne
          have hsupp : c ∈ (ofLex (F x)).support := (HahnSeries.mem_support _ _).mpr hne
          exact (hT_wf.not_lt_min hT ⟨hsupp, not_lt.mp hγ⟩) hlt
        · exfalso
          exact ((hT_wf.min_mem hT).2.trans (ι.monotone (not_lt.mp hlt))).not_gt hγ
        · rfl
      · rw [HahnSeries.embDomain_of_notMem_range hδ_range, hψ_apply, ofLex_toLex,
          HahnSeries.embDomain_of_notMem_range hδ_range]
        split_ifs <;> rfl
    · refine ⟨x, ?_⟩
      apply_fun ofLex
      rw [hψ_apply]
      ext δ
      simp_rw [ofLex_toLex, HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
      split_ifs with hlt
      · rfl
      · symm
        by_cases hδ_range : δ ∈ Set.range ι
        · obtain ⟨c, rfl⟩ := hδ_range
          rw [HahnSeries.embDomain_coeff]
          by_contra hc0
          exact hT ⟨c, (HahnSeries.mem_support _ _).mpr (Ne.symm hc0), not_lt.mp hlt⟩
        · exact (HahnSeries.embDomain_of_notMem_range hδ_range).symm

end HahnEmbedding

/-- **Hölder's Theorem for Archimedean ordered `ℝ`-vector spaces**: every nontrivial Archimedean
linearly ordered `ℝ`-vector space is order-linearly isomorphic to `ℝ`. -/
theorem exists_bijective_strictMono_real_of_archimedean
    (V : Type*) [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    [Module ℝ V] [IsOrderedModule ℝ V] [Nontrivial V] [Archimedean V] :
    ∃ e : V →ₗ[ℝ] ℝ, StrictMono e ∧ Function.Bijective e := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let u : V := |v|
  have hu_pos : 0 < u := abs_pos.mpr hv
  let c : FiniteArchimedeanClass V := FiniteArchimedeanClass.mk u hu_pos.ne'
  have hball : FiniteArchimedeanClass.ball ℝ c = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [FiniteArchimedeanClass.mem_ball_iff] at hy
    rw [Submodule.mem_bot]
    by_contra hy0
    have hlt := hy hy0
    rw [Subsingleton.elim c (FiniteArchimedeanClass.mk y hy0)] at hlt
    exact lt_irrefl _ hlt
  have hclosed : FiniteArchimedeanClass.closedBall ℝ c = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [FiniteArchimedeanClass.mem_closedBall_iff]
    intro hx0
    exact (Subsingleton.elim c (FiniteArchimedeanClass.mk x hx0)).le
  have hspan : Submodule.span ℝ {u} = ⊤ := by
    have hsup := FiniteArchimedeanClass.ball_sup_span_singleton_eq_closedBall hu_pos
      (FiniteArchimedeanClass.val_mk hu_pos.ne').symm
    rw [hball, bot_sup_eq, hclosed] at hsup
    exact hsup
  let e_equiv : V ≃ₗ[ℝ] ℝ := (LinearEquiv.ofTop (Submodule.span ℝ {u}) hspan).symm.trans
    (LinearEquiv.coord ℝ V u hu_pos.ne')
  refine ⟨e_equiv.toLinearMap, ?_, e_equiv.bijective⟩
  have hrepr (x : V) : e_equiv x • u = x :=
    LinearEquiv.coord_apply_smul ℝ V u hu_pos.ne' _
  intro x y hxy
  have hsub : 0 < (e_equiv y - e_equiv x) • u := by
    rw [sub_smul, hrepr y, hrepr x]
    exact sub_pos.mpr hxy
  exact sub_pos.mp ((smul_pos_iff_of_pos_real hu_pos).mp hsub)

end LinearMap

end OrderedRealModule

/-! ### Section 3: Archimedean Completeness and Concrete Witnesses -/

namespace Field

/-- A strictly ordered field `K : Type u` is **Archimedean-complete** if every strictly monotone
ring homomorphism `f : K →+* K'` into a same-universe strictly ordered field `K'` whose image hits
every Archimedean class of `K'` is surjective. -/
class IsArchimedeanComplete (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Prop where
  /-- Every strictly monotone ring homomorphism into a same-universe strictly ordered field whose
  image meets every Archimedean class of the target is surjective. -/
  surjective_of_archimedeanEquiv :
    ∀ {K' : Type u} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
      (f : K →+* K'), StrictMono f →
        (∀ x : K', ∃ a : K, ArchimedeanClass.mk x = ArchimedeanClass.mk (f a)) →
        Function.Surjective f

/-- Definitional unfolding of `Field.IsArchimedeanComplete`. -/
theorem isArchimedeanComplete_def (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsArchimedeanComplete K ↔
      ∀ {K' : Type u} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
        (f : K →+* K'), StrictMono f →
          (∀ x : K', ∃ a : K, ArchimedeanClass.mk x = ArchimedeanClass.mk (f a)) →
          Function.Surjective f :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Field.IsArchimedeanComplete`. -/
@[grind =]
theorem isArchimedeanComplete_iff {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsArchimedeanComplete K ↔
      ∀ {K' : Type u} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
        (f : K →+* K'), StrictMono f →
          (∀ x : K', ∃ a : K, ArchimedeanClass.mk x = ArchimedeanClass.mk (f a)) →
          Function.Surjective f :=
  isArchimedeanComplete_def K

/-- The field of real numbers `ℝ` is Archimedean-complete. -/
theorem isArchimedeanComplete_real : IsArchimedeanComplete ℝ := by
  rw [isArchimedeanComplete_iff]
  intro K' _ _ _ f hf harch x
  obtain ⟨a, ha⟩ := harch x
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨0, ?_⟩
    rw [map_zero, ArchimedeanClass.mk_zero, ArchimedeanClass.mk_eq_top_iff] at ha
    rw [map_zero, ha]
  · let fo : ℝ →+*o K' := ⟨f, hf.monotone⟩
    have hmk_x : ArchimedeanClass.mk x = 0 := by
      rw [ha]
      exact ArchimedeanClass.mk_map_of_archimedean' fo ha0
    let r : ℝ := ArchimedeanClass.stdPart x
    have hpos_diff : 0 < ArchimedeanClass.mk (x - f r) :=
      ArchimedeanClass.mk_sub_stdPart_pos fo hmk_x.ge
    obtain ⟨b, hb⟩ := harch (x - f r)
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [map_zero, ArchimedeanClass.mk_zero, ArchimedeanClass.mk_eq_top_iff] at hb
      exact ⟨r, (sub_eq_zero.mp hb).symm⟩
    · exfalso
      rw [hb] at hpos_diff
      change 0 < ArchimedeanClass.mk (fo b) at hpos_diff
      rw [ArchimedeanClass.mk_map_of_archimedean' fo hb0] at hpos_diff
      exact lt_irrefl 0 hpos_diff

/-- The rational field `ℚ` is not Archimedean-complete, witnessed by `ℚ ↪ ℝ`. -/
theorem not_isArchimedeanComplete_rat : ¬ IsArchimedeanComplete ℚ := by
  intro hQ
  have hsurj : Function.Surjective (Rat.castHom ℝ) := by
    refine hQ.surjective_of_archimedeanEquiv (Rat.castHom ℝ) Rat.cast_strictMono fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [ArchimedeanClass.mk_eq_zero_of_archimedean hx]⟩
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hsurj.countable)

end Field

namespace HahnSeries

section ArchimedeanCompleteness

private noncomputable def lexRealHom (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : ℝ →+* Lex ℝ⟦Γ⟧ where
  toFun r := toLex (HahnSeries.C r)
  map_one' := by apply_fun ofLex; simp only [ofLex_toLex, map_one, ofLex_one]
  map_mul' _ _ := by apply_fun ofLex; simp only [ofLex_toLex, map_mul, ofLex_mul]
  map_zero' := by apply_fun ofLex; simp only [ofLex_toLex, map_zero, ofLex_zero]
  map_add' _ _ := by apply_fun ofLex; simp only [ofLex_toLex, map_add, ofLex_add]

private lemma lexRealHom_strictMono (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : StrictMono (lexRealHom Γ) := by
  intro r s hrs
  rw [HahnSeries.lt_iff]
  refine ⟨0, fun j hj ↦ ?_, ?_⟩
  · change (HahnSeries.C r).coeff j = (HahnSeries.C s).coeff j
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hj.ne]
  · change (HahnSeries.C r).coeff 0 < (HahnSeries.C s).coeff 0
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, hrs]

private lemma mk_single_lt_mk_single_iff {Γ : Type u} [LinearOrder Γ]
    {γ δ : Γ} :
    ArchimedeanClass.mk (toLex (HahnSeries.single γ (1 : ℝ))) <
        ArchimedeanClass.mk (toLex (HahnSeries.single δ (1 : ℝ))) ↔ γ < δ := by
  rw [← (HahnSeries.archimedeanClassOrderIsoWithTop Γ ℝ).lt_iff_lt,
    HahnSeries.archimedeanClassOrderIsoWithTop_apply,
    HahnSeries.archimedeanClassOrderIsoWithTop_apply,
    ofLex_toLex, ofLex_toLex, HahnSeries.orderTop_single one_ne_zero,
    HahnSeries.orderTop_single one_ne_zero, WithTop.coe_lt_coe]

private lemma mk_lex_eq_mk_single_order {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    {a : Lex ℝ⟦Γ⟧} (ha : a ≠ 0) :
    ArchimedeanClass.mk a =
      ArchimedeanClass.mk (toLex (HahnSeries.single (ofLex a).order (1 : ℝ))) := by
  rw [HahnSeries.archimedeanClassMk_eq_archimedeanClassMk_iff]
  refine ⟨?_, ?_⟩
  · have hof : ofLex a ≠ 0 := ha
    rw [ofLex_toLex, HahnSeries.orderTop_single one_ne_zero,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hof]
  · have hlc : (ofLex a).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr ha
    rw [ofLex_toLex, HahnSeries.leadingCoeff_of_single,
      ArchimedeanClass.mk_eq_zero_of_archimedean hlc, ArchimedeanClass.mk_one]

/-- **Universe-polymorphic Archimedean completeness of `Lex ℝ⟦Γ⟧`**: every strictly monotone ring
homomorphism `f : Lex ℝ⟦Γ⟧ →+* K'` into any strictly ordered field `K'` whose image hits every
Archimedean class of `K'` is surjective. -/
theorem surjective_of_archimedeanEquiv
    {Γ : Type u} {K' : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
    (f : Lex ℝ⟦Γ⟧ →+* K') (hf : StrictMono f)
    (harch : ∀ x : K', ∃ a : Lex ℝ⟦Γ⟧, ArchimedeanClass.mk x = ArchimedeanClass.mk (f a)) :
    Function.Surjective f := by
  let fadd : Lex ℝ⟦Γ⟧ →+o K' := ⟨f.toAddMonoidHom, hf.monotone⟩
  have hfadd_apply (z : Lex ℝ⟦Γ⟧) : f z = fadd z := rfl
  have hf_class_strict : StrictMono (ArchimedeanClass.orderHom fadd) :=
    (OrderHomClass.monotone _).strictMono_of_injective
      (ArchimedeanClass.orderHom_injective hf.injective)
  have hf_class_eq {u v : Lex ℝ⟦Γ⟧} (huv : ArchimedeanClass.mk u = ArchimedeanClass.mk v) :
      ArchimedeanClass.mk (f u) = ArchimedeanClass.mk (f v) := by
    rw [hfadd_apply u, hfadd_apply v, ← ArchimedeanClass.orderHom_mk fadd,
      ← ArchimedeanClass.orderHom_mk fadd, huv]
  have hf_single_lt {γ δ : Γ} :
      ArchimedeanClass.mk (f (toLex (HahnSeries.single γ (1 : ℝ)))) <
        ArchimedeanClass.mk (f (toLex (HahnSeries.single δ (1 : ℝ)))) ↔ γ < δ := by
    rw [hfadd_apply, hfadd_apply, ← ArchimedeanClass.orderHom_mk fadd,
      ← ArchimedeanClass.orderHom_mk fadd, hf_class_strict.lt_iff_lt, mk_single_lt_mk_single_iff]
  have hf_diff_mk {a b : HahnSeries Γ ℝ} (hab : a ≠ b) :
      ArchimedeanClass.mk (f (toLex a) - f (toLex b)) =
        ArchimedeanClass.mk (f (toLex (HahnSeries.single (a - b).order (1 : ℝ)))) := by
    rw [← map_sub]
    exact hf_class_eq (mk_lex_eq_mk_single_order (sub_ne_zero.mpr hab))
  intro x
  -- Step 1: Define valid initial approximations and prove prefix compatibility.
  let IsValid (a : HahnSeries Γ ℝ) : Prop :=
    ∀ γ ∈ a.support,
      ArchimedeanClass.mk (f (toLex (HahnSeries.single γ (1 : ℝ)))) <
        ArchimedeanClass.mk (x - f (toLex a))
  have hcompat : ∀ {a b : HahnSeries Γ ℝ}, IsValid a → IsValid b →
      ∀ {γ δ : Γ}, γ ∈ a.support → δ ∈ b.support → δ ≤ γ →
        δ ∈ a.support ∧ a.coeff δ = b.coeff δ := by
    intro a b ha hb γ δ hγ hδ hle
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨hδ, rfl⟩
    · let γ₀ : Γ := (a - b).order
      have hdiff := hf_diff_mk hab
      have hnot_both : ¬ (γ₀ ∈ a.support ∧ γ₀ ∈ b.support) := by
        rintro ⟨ha₀, hb₀⟩
        have hmin := ArchimedeanClass.min_le_mk_sub (x - f (toLex b)) (x - f (toLex a))
        have heq_sub : (x - f (toLex b)) - (x - f (toLex a)) = f (toLex a) - f (toLex b) := by
          abel
        rw [heq_sub, hdiff] at hmin
        exact (lt_min (hb γ₀ hb₀) (ha γ₀ ha₀)).not_ge hmin
      have hlt_side : ∀ {p q : HahnSeries Γ ℝ} {α : Γ}, IsValid p → IsValid q →
          p ≠ q → α ∈ p.support → (p - q).order ∉ p.support →
          α < (p - q).order := by
        intro p q α hp hq hpq hα hnot
        have hp₀ : p.coeff (p - q).order = 0 := by rwa [HahnSeries.mem_support, not_not] at hnot
        have hq₀ : (p - q).order ∈ q.support := by
          rw [HahnSeries.mem_support]
          intro hzero
          exact (sub_ne_zero.mpr hpq) (HahnSeries.coeff_order_eq_zero.mp
            (by rw [HahnSeries.coeff_sub, hp₀, hzero, sub_zero]))
        have hdiff_qp : ArchimedeanClass.mk (f (toLex q) - f (toLex p)) =
            ArchimedeanClass.mk (f (toLex (HahnSeries.single (p - q).order (1 : ℝ)))) := by
          rw [← ArchimedeanClass.mk_neg, neg_sub, hf_diff_mk hpq]
        have hsum_eq : x - f (toLex p) = (x - f (toLex q)) + (f (toLex q) - f (toLex p)) := by
          abel
        have hlt_xp : ArchimedeanClass.mk (x - f (toLex p)) =
            ArchimedeanClass.mk (f (toLex (HahnSeries.single (p - q).order (1 : ℝ)))) := by
          rw [hsum_eq, ArchimedeanClass.mk_add_eq_mk_right (hdiff_qp.symm ▸ hq _ hq₀), hdiff_qp]
        have hlt_α := hp α hα
        rwa [hlt_xp, hf_single_lt] at hlt_α
      have hδ_lt_γ₀ : δ < γ₀ := by
        by_cases hna : γ₀ ∈ a.support
        · have hnb : γ₀ ∉ b.support := fun hmem ↦ hnot_both ⟨hna, hmem⟩
          have hγ₀_eq : (b - a).order = γ₀ := by rw [← neg_sub a b, HahnSeries.order_neg]
          rw [← hγ₀_eq] at hnb ⊢
          exact hlt_side hb ha hab.symm hδ hnb
        · exact hle.trans_lt (hlt_side ha hb hab hγ hna)
      have hcoeff_eq : a.coeff δ = b.coeff δ := by
        have hzero : (a - b).coeff δ = 0 := HahnSeries.coeff_eq_zero_of_lt_order hδ_lt_γ₀
        rwa [HahnSeries.coeff_sub, sub_eq_zero] at hzero
      exact ⟨by rwa [HahnSeries.mem_support, hcoeff_eq], hcoeff_eq⟩
  classical
  -- Step 2: Assemble the union support `S` and glue the maximal valid series `u`.
  let S : Set Γ := {γ : Γ | ∃ a : HahnSeries Γ ℝ, IsValid a ∧ γ ∈ a.support}
  have hS_wf : S.IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro seq hanti hmem
    obtain ⟨a, ha, ha0⟩ := hmem 0
    have hmem_a : ∀ n : ℕ, seq n ∈ a.support := fun n ↦
      let ⟨_, hb, hbn⟩ := hmem n
      (hcompat ha hb ha0 hbn (hanti.antitone (Nat.zero_le n))).1
    have hwf_a := a.isWF_support
    rw [Set.isWF_iff_no_descending_seq] at hwf_a
    exact hwf_a seq hanti hmem_a
  let u : HahnSeries Γ ℝ :=
    { coeff := fun γ ↦ if h : ∃ a : HahnSeries Γ ℝ, IsValid a ∧ γ ∈ a.support then
        h.choose.coeff γ else 0
      isPWO_support' := hS_wf.isPWO.mono fun γ hγ ↦ by
        rw [Function.mem_support] at hγ
        by_contra hnot
        exact hγ (dite_eq_right hnot) }
  have hu_supp (γ : Γ) : γ ∈ u.support ↔ ∃ a : HahnSeries Γ ℝ, IsValid a ∧ γ ∈ a.support := by
    rw [HahnSeries.mem_support]
    change (if h : ∃ a, IsValid a ∧ γ ∈ a.support then h.choose.coeff γ else 0) ≠ 0 ↔ _
    exact ⟨fun hne ↦ by by_contra hnot; exact hne (dite_eq_right hnot),
      fun h ↦ by rw [dite_eq_left h]; exact h.choose_spec.2⟩
  have hu_coeff {a : HahnSeries Γ ℝ} (ha : IsValid a) {γ : Γ} (hγ : γ ∈ a.support) :
      u.coeff γ = a.coeff γ := by
    have hex : ∃ b : HahnSeries Γ ℝ, IsValid b ∧ γ ∈ b.support := ⟨a, ha, hγ⟩
    change (if h : ∃ b, IsValid b ∧ γ ∈ b.support then h.choose.coeff γ else 0) = a.coeff γ
    rw [dite_eq_left hex]
    exact (hcompat hex.choose_spec.1 ha hex.choose_spec.2 hγ le_rfl).2
  -- Step 3: Verify that `u` itself is a valid initial approximation.
  have hu_valid : IsValid u := by
    intro γ hγ
    obtain ⟨a, ha, hγa⟩ := (hu_supp γ).mp hγ
    rcases eq_or_ne u a with rfl | hua
    · exact ha γ hγa
    · let δ₀ : Γ := (u - a).order
      have hδ₀_supp : δ₀ ∈ (u - a).support :=
        (HahnSeries.mem_support _ _).mpr
          (HahnSeries.coeff_order_eq_zero.not.mpr (sub_ne_zero.mpr hua))
      have hδ₀_not_a : δ₀ ∉ a.support := fun hmem ↦
        hδ₀_supp (by rw [HahnSeries.coeff_sub, hu_coeff ha hmem, sub_self])
      have hδ₀_u : δ₀ ∈ u.support := by
        rw [HahnSeries.mem_support]
        intro hu0
        have ha0 : a.coeff δ₀ = 0 := by rwa [HahnSeries.mem_support, not_not] at hδ₀_not_a
        exact hδ₀_supp (by rw [HahnSeries.coeff_sub, hu0, ha0, sub_zero])
      obtain ⟨b, hb, hδ₀_b⟩ := (hu_supp δ₀).mp hδ₀_u
      have hγ_lt_δ₀ : γ < δ₀ := by
        by_contra! hle
        exact hδ₀_not_a (hcompat ha hb hγa hδ₀_b hle).1
      have hlt_diff : ArchimedeanClass.mk (f (toLex (HahnSeries.single γ (1 : ℝ)))) <
          ArchimedeanClass.mk (f (toLex u) - f (toLex a)) := by
        rw [hf_diff_mk hua, hf_single_lt]
        exact hγ_lt_δ₀
      have heq_xu : x - f (toLex u) = (x - f (toLex a)) - (f (toLex u) - f (toLex a)) := by abel
      rw [heq_xu]
      exact (lt_min (ha γ hγa) hlt_diff).trans_le (ArchimedeanClass.min_le_mk_sub _ _)
  -- Step 4: If `f (toLex u) ≠ x`, append a leading term via `stdPart`, contradicting maximality.
  by_cases hx : f (toLex u) = x
  · exact ⟨toLex u, hx⟩
  · exfalso
    let y : K' := x - f (toLex u)
    have hy0 : y ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    obtain ⟨b, hb⟩ := harch y
    have hfb0 : f b ≠ 0 := fun hzero ↦
      hy0 (by rwa [hzero, ArchimedeanClass.mk_zero, ArchimedeanClass.mk_eq_top_iff] at hb)
    have hb0 : b ≠ 0 := fun hzero ↦ hfb0 (by rw [hzero, map_zero])
    let β : Γ := (ofLex b).order
    let tβ : Lex ℝ⟦Γ⟧ := toLex (HahnSeries.single β (1 : ℝ))
    have htβ0 : tβ ≠ 0 := fun hzero ↦
      one_ne_zero (HahnSeries.single_eq_zero_iff.mp (congrArg ofLex hzero))
    have hftβ0 : f tβ ≠ 0 := fun hzero ↦ htβ0 (hf.injective (hzero.trans (map_zero f).symm))
    have hne_top : ArchimedeanClass.mk (f tβ) ≠ ⊤ :=
      ArchimedeanClass.mk_eq_top_iff.not.mpr hftβ0
    have hy_mk : ArchimedeanClass.mk y = ArchimedeanClass.mk (f tβ) :=
      hb.trans (hf_class_eq (mk_lex_eq_mk_single_order hb0))
    have hz_mk : ArchimedeanClass.mk (y / f tβ) = 0 := by
      apply ArchimedeanClass.add_right_cancel_of_ne_top hne_top
      rw [← ArchimedeanClass.mk_mul, div_mul_cancel₀ _ hftβ0, zero_add, hy_mk]
    let fo : ℝ →+*o K' := ⟨f.comp (lexRealHom Γ), (hf.comp (lexRealHom_strictMono Γ)).monotone⟩
    let r : ℝ := ArchimedeanClass.stdPart (y / f tβ)
    have hr0 : r ≠ 0 := fun hr_zero ↦
      (ArchimedeanClass.stdPart_eq_zero.mp hr_zero) hz_mk
    have hrem_pos : 0 < ArchimedeanClass.mk (y / f tβ - fo r) :=
      ArchimedeanClass.mk_sub_stdPart_pos fo hz_mk.ge
    let u' : HahnSeries Γ ℝ := u + HahnSeries.single β r
    have hprod_eq : (y / f tβ - fo r) * f tβ = x - f (toLex u') := by
      have hC_mul : lexRealHom Γ r * tβ = toLex (HahnSeries.single β r) := by
        apply_fun ofLex
        change HahnSeries.C r * HahnSeries.single β (1 : ℝ) = HahnSeries.single β r
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      rw [sub_mul, div_mul_cancel₀ _ hftβ0]
      change y - f (lexRealHom Γ r) * f tβ = x - f (toLex (u + HahnSeries.single β r))
      rw [← map_mul, hC_mul, show toLex (u + HahnSeries.single β r) = toLex u +
        toLex (HahnSeries.single β r) from rfl, map_add]
      change x - f (toLex u) - _ = _
      abel
    have hmk_u' : ArchimedeanClass.mk (f tβ) < ArchimedeanClass.mk (x - f (toLex u')) := by
      rw [← hprod_eq, ArchimedeanClass.mk_mul]
      refine lt_of_le_of_ne ?_ fun heq ↦ hrem_pos.ne'
          (ArchimedeanClass.add_right_cancel_of_ne_top hne_top ((zero_add _).trans heq)).symm
      calc ArchimedeanClass.mk (f tβ) = 0 + ArchimedeanClass.mk (f tβ) := (zero_add _).symm
        _ ≤ ArchimedeanClass.mk (y / f tβ - fo r) + ArchimedeanClass.mk (f tβ) := by gcongr
    have hu'_valid : IsValid u' := by
      intro γ hγ
      rcases HahnSeries.support_add_subset u (HahnSeries.single β r) hγ with hγu | hγs
      · exact (hu_valid γ hγu).trans (hy_mk.symm ▸ hmk_u')
      · obtain rfl := HahnSeries.eq_of_mem_support_single hγs
        exact hmk_u'
    have hβ_not_u : β ∉ u.support := fun hmem ↦
      lt_irrefl (ArchimedeanClass.mk (f tβ)) (hy_mk ▸ hu_valid β hmem)
    have hβ_u' : β ∈ u'.support := by
      rw [HahnSeries.mem_support, HahnSeries.coeff_add, HahnSeries.coeff_single_same]
      have huβ : u.coeff β = 0 := by rwa [HahnSeries.mem_support, not_not] at hβ_not_u
      rw [huβ, zero_add]
      exact hr0
    exact hβ_not_u ((hu_supp β).mpr ⟨u', hu'_valid, hβ_u'⟩)

/-- Every lexicographically ordered real Hahn series field `Lex ℝ⟦Γ⟧` is
Archimedean-complete. -/
theorem isArchimedeanComplete_lex (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : Field.IsArchimedeanComplete (Lex ℝ⟦Γ⟧) :=
  ⟨fun f hf harch ↦ surjective_of_archimedeanEquiv f hf harch⟩

/-- The ordered real Puiseux series field `TauCeti.puiseuxField ℝ` is not Archimedean-complete,
witnessed by its canonical inclusion into `Lex (HahnSeries ℚ ℝ)`. -/
theorem not_isArchimedeanComplete_puiseuxField_real :
    ¬ Field.IsArchimedeanComplete (TauCeti.puiseuxField ℝ) := by
  intro hP
  let toLexRingHom : HahnSeries ℚ ℝ →+* Lex (HahnSeries ℚ ℝ) :=
    { toFun := toLex
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let incl : TauCeti.puiseuxField ℝ →+* Lex (HahnSeries ℚ ℝ) :=
    toLexRingHom.comp (TauCeti.puiseuxField ℝ).val.toRingHom
  have hincl_strict : StrictMono incl := fun _ _ h ↦ h
  have harch : ∀ x : Lex (HahnSeries ℚ ℝ),
      ∃ a : TauCeti.puiseuxField ℝ, ArchimedeanClass.mk x = ArchimedeanClass.mk (incl a) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    · refine ⟨TauCeti.puiseuxField.single ℝ (ofLex x).order 1, ?_⟩
      have heq : incl (TauCeti.puiseuxField.single ℝ (ofLex x).order 1) =
          toLex (HahnSeries.single (ofLex x).order (1 : ℝ)) := by
        change toLex ((TauCeti.puiseuxField.single ℝ (ofLex x).order 1 : HahnSeries ℚ ℝ)) = _
        rw [TauCeti.puiseuxField.coe_single]
      rw [heq]
      exact mk_lex_eq_mk_single_order hx
  have hsurj : Function.Surjective incl :=
    hP.surjective_of_archimedeanEquiv incl hincl_strict harch
  have htop : TauCeti.puiseuxField ℝ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, ha⟩ := hsurj (toLex z)
    have ha_val : (a : HahnSeries ℚ ℝ) = z := toLex.injective ha
    exact ha_val ▸ a.property
  exact (TauCeti.puiseuxField_lt_top ℝ).ne htop

end ArchimedeanCompleteness

end HahnSeries

end PaperLib
