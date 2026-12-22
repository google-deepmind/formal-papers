/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Compactify

import PaperLib.ModelTheory.OMinimality.Basic

/-!
# Existential Definability Combinators and Frontier-Cover Complement Induction

Develops existential-definability combinators for `Real.FunctionFamily` expansions of `ℝ`,
establishes the Gabrielov–Wilkie inductive complement meta-theorem (recursing on dimension via
uniform fiber cardinality, uniform interval complexity, and the fiber dimension lemma), and
reduces global existential complement closure for `Real.finiteRestrictedPowerFamily` to covering
frontiers of projected `basicPowerSet`s inside `(-1, 1)^n`.

## Main declarations

* `Real.HasExistentialComplUpTo`: existential complement closure up to dimension `N`.
* `Real.isExistentialDefinableIn_compl_of_finite_fibers`,
  `Real.isExistentialDefinableIn_compl_of_finite_fiber_frontier`,
  `Real.isExistentialDefinableIn_compl_of_hasDimLe_lt`,
  `Real.isExistentialDefinableIn_compl_of_frontier_covered`: inductive complement engine.
* `Real.uncompactifyCoord`, `Real.uncompactifyVec`,
  `Real.frontier_compactifyVec_image`, `Real.empty_interior_compactifyVec_image`:
  topological homeomorphism properties of `Real.compactifyVec`.
* `Real.compl_closed_finiteRestrictedPowerFamily_of_frontier_cover`: reduction of complement
  closure to empty-interior frontier covers of `Prod.fst '' basicPowerSet`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Topology

namespace FirstOrder.Language

open Real

/-! ### 1. Combinators for `IsExistentialDefinableIn` -/

theorem IsExistentialDefinableIn.preimage_coord {F : FunctionFamily} {n k : ℕ}
    {S : Set (Fin k → ℝ)} (hS : IsExistentialDefinableIn F S) (σ : Fin k → Fin n) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x ∘ σ ∈ S} := by
  rcases hS with ⟨m, A, hA, rfl⟩
  let τ : Fin (k + m) → Fin (n + m) :=
    Fin.addCases (fun i ↦ Fin.castAdd m (σ i)) (fun j ↦ Fin.natAdd n j)
  refine ⟨m, {z : Fin (n + m) → ℝ | z ∘ τ ∈ A},
    hA.preimage_coord τ, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ ?_
  have hcomp : Fin.append x y ∘ τ = Fin.append (x ∘ σ) y := by
    ext u
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [τ]
  rw [hcomp]

theorem IsExistentialDefinableIn.biUnion_finset {F : FunctionFamily} {ι : Type*} {n : ℕ}
    (s : Finset ι) {S : ι → Set (Fin n → ℝ)}
    (hS : ∀ a ∈ s, IsExistentialDefinableIn F (S a)) :
    IsExistentialDefinableIn F (⋃ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.empty.of_eq (by simp)
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hS a (Finset.mem_insert_self a s)).union
      (ih fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))

theorem IsExistentialDefinableIn.iUnion_fin {F : FunctionFamily} {ι : Type*} [Finite ι] {n : ℕ}
    {S : ι → Set (Fin n → ℝ)} (hS : ∀ a, IsExistentialDefinableIn F (S a)) :
    IsExistentialDefinableIn F (⋃ a, S a) := by
  let hF : Fintype ι := Fintype.ofFinite ι
  exact (IsExistentialDefinableIn.biUnion_finset (@Finset.univ ι hF) fun a _ ↦ hS a).of_eq
    (by ext x; simp)

theorem IsExistentialDefinableIn.biInter_finset {F : FunctionFamily} {ι : Type*} {n : ℕ}
    (s : Finset ι) {S : ι → Set (Fin n → ℝ)}
    (hS : ∀ a ∈ s, IsExistentialDefinableIn F (S a)) :
    IsExistentialDefinableIn F (⋂ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.univ.of_eq (by simp)
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (hS a (Finset.mem_insert_self a s)).inter
      (ih fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))

theorem IsExistentialDefinableIn.iInter_fin {F : FunctionFamily} {ι : Type*} [Finite ι] {n : ℕ}
    {S : ι → Set (Fin n → ℝ)} (hS : ∀ a, IsExistentialDefinableIn F (S a)) :
    IsExistentialDefinableIn F (⋂ a, S a) := by
  let hF : Fintype ι := Fintype.ofFinite ι
  exact (IsExistentialDefinableIn.biInter_finset (@Finset.univ ι hF) fun a _ ↦ hS a).of_eq
    (by ext x; simp)

theorem IsExistentialDefinableIn.of_lt_coord {F : FunctionFamily} {n : ℕ} (i j : Fin n) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x i < x j} :=
  IsExistentialDefinableIn.of_isQFDefinableIn
    (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.proj j))

theorem IsExistentialDefinableIn.of_const_lt_coord {F : FunctionFamily} {n : ℕ}
    (c : ℝ) (i : Fin n) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | c < x i} :=
  IsExistentialDefinableIn.of_isQFDefinableIn
    (IsQFDefinableIn.ltLocus (IsTermFun.const c) (IsTermFun.proj i))

theorem IsExistentialDefinableIn.of_coord_lt_const {F : FunctionFamily} {n : ℕ}
    (i : Fin n) (c : ℝ) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x i < c} :=
  IsExistentialDefinableIn.of_isQFDefinableIn
    (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.const c))

theorem IsExistentialDefinableIn.of_eq_const {F : FunctionFamily} {n : ℕ}
    (i : Fin n) (c : ℝ) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x i = c} :=
  IsExistentialDefinableIn.of_isQFDefinableIn
    (IsQFDefinableIn.eqLocus (IsTermFun.proj i) (IsTermFun.const c))

theorem IsExistentialDefinableIn.of_ne_coord {F : FunctionFamily} {n : ℕ} (i j : Fin n) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x i ≠ x j} :=
  ((IsExistentialDefinableIn.of_lt_coord i j).union
    (IsExistentialDefinableIn.of_lt_coord j i)).of_eq (Set.ext fun x ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq]; exact ne_iff_lt_or_gt.symm)

theorem IsExistentialDefinableIn.proj_insertNth {F : FunctionFamily} {n : ℕ} (i : Fin (n + 1))
    {S : Set (Fin (n + 1) → ℝ)} (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | ∃ y : ℝ, Fin.insertNth i y x ∈ S} := by
  let τ : Fin (n + 1) → Fin (n + 1) := Fin.insertNth i (Fin.last n) Fin.castSucc
  refine (hS.preimage_coord τ).proj_snoc.of_eq (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ ?_
  have hcomp : Fin.snoc x y ∘ τ = Fin.insertNth i y x := by
    ext r
    by_cases hr : r = i
    · subst hr; simp [τ]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [τ]
  rw [hcomp]

theorem IsExistentialDefinableIn.of_finite_compl {F : FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : S.Finite) :
    IsExistentialDefinableIn F Sᶜ := by
  have hpt : ∀ p : Fin n → ℝ,
      IsExistentialDefinableIn F ({p}ᶜ : Set (Fin n → ℝ)) := fun p ↦ by
    refine (IsExistentialDefinableIn.iUnion_fin fun i : Fin n ↦
      (IsExistentialDefinableIn.of_coord_lt_const i (p i)).union
        (IsExistentialDefinableIn.of_const_lt_coord (p i) i)).of_eq (Set.ext fun x ↦ ?_)
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hlt | hgt⟩ hEq
      · exact hlt.ne (congrFun hEq i)
      · exact hgt.ne' (congrFun hEq i)
    · intro hne
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ p i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact ⟨i, ne_iff_lt_or_gt.mp hi⟩
  refine (IsExistentialDefinableIn.biInter_finset hS.toFinset fun p _ ↦ hpt p).of_eq
    (Set.ext fun x ↦ ?_)
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, Set.Finite.mem_toFinset]
  exact ⟨fun h hx ↦ h x hx rfl, fun h p hp heq ↦ h (heq ▸ hp)⟩

theorem IsExistentialDefinableIn.compl_fin_zero {F : FunctionFamily}
    (S : Set (Fin 0 → ℝ)) :
    IsExistentialDefinableIn F Sᶜ := by
  by_cases h : (default : Fin 0 → ℝ) ∈ S
  · refine IsExistentialDefinableIn.empty.of_eq (Set.ext fun x ↦ ?_)
    have hx : x = default := Subsingleton.elim x default
    exact ⟨False.elim, fun hc ↦ hc (hx ▸ h)⟩
  · refine IsExistentialDefinableIn.univ.of_eq (Set.ext fun x ↦ ?_)
    have hx : x = default := Subsingleton.elim x default
    exact ⟨fun _ ↦ hx ▸ h, fun _ ↦ Set.mem_univ x⟩

theorem IsExistentialDefinableIn.compl_fin_one {D : OMinimalStructure} {F : FunctionFamily}
    (hExp : D.IsExpansion F) {S : Set (Fin 1 → ℝ)} (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F Sᶜ := by
  have hSc : D.IsDefinable Sᶜ := (hS.isDefinable_of_isExpansion hExp).compl
  obtain ⟨P, ℐ, hP, hℐ, hopen, hEq⟩ := hSc.isFiniteUnionOfPointsAndIntervals_fin_one
  have hI_def : ∀ I ∈ ℐ,
      IsExistentialDefinableIn F {x : Fin 1 → ℝ | x 0 ∈ I} := fun I hI ↦ by
    rcases Set.isOpenIntervalOrRay_iff.mp (hopen I hI) with
      rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact IsExistentialDefinableIn.empty.of_eq (by ext; simp)
    · exact IsExistentialDefinableIn.univ.of_eq (by ext; simp)
    · exact IsExistentialDefinableIn.of_coord_lt_const 0 b
    · exact IsExistentialDefinableIn.of_const_lt_coord a 0
    · exact (IsExistentialDefinableIn.of_const_lt_coord a 0).inter
        (IsExistentialDefinableIn.of_coord_lt_const 0 b)
  have hP_def : IsExistentialDefinableIn F {x : Fin 1 → ℝ | x 0 ∈ P} :=
    (IsExistentialDefinableIn.biUnion_finset hP.toFinset fun p _ ↦
      IsExistentialDefinableIn.of_eq_const (F := F) (0 : Fin 1) p).of_eq (Set.ext fun x ↦ by
        simp [Set.Finite.mem_toFinset])
  have hℐ_def : IsExistentialDefinableIn F {x : Fin 1 → ℝ | x 0 ∈ ⋃₀ ℐ} :=
    (IsExistentialDefinableIn.biUnion_finset hℐ.toFinset fun I hI ↦
      hI_def I (hℐ.mem_toFinset.mp hI)).of_eq (Set.ext fun x ↦ by
        simp [Set.Finite.mem_toFinset])
  refine (hP_def.union hℐ_def).of_eq (Set.ext fun x ↦ ?_)
  have hx : x = ![x 0] := funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have hmem := Set.ext_iff.mp hEq (x 0)
  simpa only [Set.mem_union, Set.mem_ofPred_eq, ← hx] using hmem.symm

end FirstOrder.Language

namespace Real

/-! ### 2. Ordering & Gap Helpers for 1D Fibers -/

/-- `inGap k j y u` asserts that `u` lies in the `j`-th open gap of `y : Fin k → ℝ`. -/
def inGap (k : ℕ) (j : Fin (k + 1)) (y : Fin k → ℝ) (u : ℝ) : Prop :=
  (∀ a : Fin k, a.val < j.val → y a < u) ∧ (∀ a : Fin k, j.val ≤ a.val → u < y a)

lemma inGap_def (k : ℕ) (j : Fin (k + 1)) (y : Fin k → ℝ) (u : ℝ) :
    inGap k j y u =
      ((∀ a : Fin k, a.val < j.val → y a < u) ∧
        (∀ a : Fin k, j.val ≤ a.val → u < y a)) := rfl

private lemma isPreconnected_inGap (k : ℕ) (j : Fin (k + 1)) (y : Fin k → ℝ) :
    IsPreconnected {u : ℝ | inGap k j y u} := by
  refine Set.OrdConnected.isPreconnected ⟨fun u₁ hu₁ u₂ hu₂ w hw ↦ ?_⟩
  exact ⟨fun a ha ↦ (hu₁.1 a ha).trans_le hw.1, fun a ha ↦ hw.2.trans_lt (hu₂.2 a ha)⟩

private lemma exists_inGap_of_not_mem_range {k : ℕ} {y : Fin k → ℝ} (hy : StrictMono y)
    {u : ℝ} (hu : ∀ a : Fin k, u ≠ y a) :
    ∃ j : Fin (k + 1), inGap k j y u := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ y a < u
  let j : Fin (k + 1) := ⟨s.card, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using Finset.card_le_univ s)⟩
  have hlt_imp : ∀ a : Fin k, y a < u → a.val < s.card := fun a ha ↦ by
    let t : Finset (Fin k) := Finset.univ.filter fun b : Fin k ↦ b.val ≤ a.val
    have hts : t ⊆ s := fun b hb ↦ by
      have hba : b ≤ a := Fin.le_def.mpr (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hy.monotone hba).trans_lt ha⟩
    have ht_card : t.card = a.val + 1 := by
      have hbi : t = (Finset.range (a.val + 1)).attach.image
          (fun r ↦ (⟨r.val, Nat.lt_of_lt_of_le
              (Finset.mem_range.mp r.property) a.isLt⟩ : Fin k)) := by
        ext b
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨b.val, Nat.lt_succ_of_le h, Fin.ext rfl⟩,
          fun ⟨r, hr, heq⟩ ↦ by subst heq; exact Nat.lt_succ_iff.mp hr⟩
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq; exact Subtype.ext (congrArg Fin.val hEq)
    have hle := Finset.card_le_card hts
    omega
  have hgt_imp : ∀ a : Fin k, u < y a → s.card ≤ a.val := fun a ha ↦ by
    let t : Finset (Fin k) := Finset.univ.filter fun b : Fin k ↦ b.val < a.val
    have hst : s ⊆ t := fun b hb ↦ by
      have hlt : y b < y a := (Finset.mem_filter.mp hb).2.trans ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hy.lt_iff_lt.mp hlt⟩
    have ht_card : t.card = a.val := by
      have hbi : t = (Finset.range a.val).attach.image
          (fun r ↦ (⟨r.val, (Finset.mem_range.mp r.property).trans a.isLt⟩ : Fin k)) := by
        ext b
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨b.val, h, Fin.ext rfl⟩,
          fun ⟨r, hr, heq⟩ ↦ by subst heq; exact hr⟩
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq; exact Subtype.ext (congrArg Fin.val hEq)
    exact (Finset.card_le_card hst).trans_eq ht_card
  refine ⟨j, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases lt_or_gt_of_ne (hu a) with hgt | hlt
    · exact False.elim ((hgt_imp a hgt).not_gt ha)
    · exact hlt
  · rcases lt_or_gt_of_ne (hu a) with hgt | hlt
    · exact hgt
    · exact False.elim ((hlt_imp a hlt).not_ge ha)

private lemma strictMono_eq_of_range_eq {k : ℕ} {y₁ y₂ : Fin k → ℝ}
    (h₁ : StrictMono y₁) (h₂ : StrictMono y₂) (hr : Set.range y₁ = Set.range y₂) :
    y₁ = y₂ := by
  by_contra hne
  have hex : ∃ n : ℕ, ∃ hn : n < k, y₁ ⟨n, hn⟩ ≠ y₂ ⟨n, hn⟩ := by
    by_contra hall; push Not at hall
    exact hne (funext fun a ↦ hall a.val a.isLt)
  let m : ℕ := Nat.find hex
  obtain ⟨hm, hdiff⟩ := Nat.find_spec hex
  have hprev : ∀ b : Fin k, b.val < m → y₁ b = y₂ b := fun b hb ↦ by
    by_contra hnb
    exact Nat.find_min hex hb ⟨b.isLt, hnb⟩
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · have hmem : y₁ ⟨m, hm⟩ ∈ Set.range y₂ :=
      hr ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
    obtain ⟨b, hb⟩ := hmem
    by_cases hbm : b.val < m
    · have := h₁ (show b < (⟨m, hm⟩ : Fin k) from hbm)
      rw [hprev b hbm, hb] at this
      exact lt_irrefl _ this
    · have hle : (⟨m, hm⟩ : Fin k) ≤ b := Nat.le_of_not_lt hbm
      exact hlt.not_ge (hb ▸ h₂.monotone hle)
  · have hmem : y₂ ⟨m, hm⟩ ∈ Set.range y₁ :=
      hr.symm ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
    obtain ⟨b, hb⟩ := hmem
    by_cases hbm : b.val < m
    · have := h₂ (show b < (⟨m, hm⟩ : Fin k) from hbm)
      rw [← hprev b hbm, hb] at this
      exact lt_irrefl _ this
    · have hle : (⟨m, hm⟩ : Fin k) ≤ b := Nat.le_of_not_lt hbm
      exact hgt.not_ge (hb ▸ h₁.monotone hle)

private lemma range_eq_of_strictMono_of_no_succ {k : ℕ} {A : Set ℝ} {y : Fin k → ℝ}
    (hy : StrictMono y) (hyA : ∀ a : Fin k, y a ∈ A)
    (hno : ¬ ∃ z : Fin (k + 1) → ℝ, StrictMono z ∧ ∀ a : Fin (k + 1), z a ∈ A) :
    Set.range y = A := by
  classical
  apply Set.Subset.antisymm (Set.range_subset_iff.mpr hyA)
  intro w hwA
  by_contra hwR
  let s : Finset ℝ := insert w (Finset.univ.image y)
  have hw_not : w ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨a, ha⟩ ↦ hwR ⟨a, ha⟩
  have hcard : s.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_image_of_injective _ hy.injective,
      Finset.card_fin]
  let e : Fin (k + 1) ↪o ℝ := s.orderEmbOfFin hcard
  refine hno ⟨e, e.strictMono, fun a ↦ ?_⟩
  have ha : e a ∈ s := Finset.orderEmbOfFin_mem s hcard a
  rcases Finset.mem_insert.mp ha with hwa | himg
  · exact hwa ▸ hwA
  · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp himg
    exact hb ▸ hyA b

private lemma exists_strictMono_enum_of_finite {A : Set ℝ} (hfin : A.Finite) :
    ∃ y : Fin A.ncard → ℝ, StrictMono y ∧ Set.range y = A := by
  have hcard : hfin.toFinset.card = A.ncard := (Set.ncard_eq_toFinset_card A hfin).symm
  let e : Fin A.ncard ↪o ℝ := hfin.toFinset.orderEmbOfFin hcard
  refine ⟨e, e.strictMono, ?_⟩
  rw [Finset.range_orderEmbOfFin, hfin.coe_toFinset]

private lemma mem_of_isPreconnected_disjoint_frontier {I A : Set ℝ}
    (hI : IsPreconnected I) (hdisj : Disjoint I (frontier A))
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hvA : v ∈ A) : u ∈ A := by
  by_contra huA
  have hsub : I ⊆ interior A ∪ (closure A)ᶜ := fun w hw ↦ by
    have hnotfr : w ∉ frontier A := Set.disjoint_left.mp hdisj hw
    by_cases hwA : w ∈ A
    · refine Or.inl ?_
      by_contra hni
      exact hnotfr ⟨subset_closure hwA, hni⟩
    · refine Or.inr ?_
      intro hcl
      exact hnotfr ⟨hcl, fun hi ↦ hwA (interior_subset hi)⟩
  have hv_int : v ∈ interior A := by
    by_contra hni
    exact Set.disjoint_left.mp hdisj hv ⟨subset_closure hvA, hni⟩
  have hu_ext : u ∈ (closure A)ᶜ := by
    intro hcl
    exact Set.disjoint_left.mp hdisj hu ⟨hcl, fun hi ↦ huA (interior_subset hi)⟩
  obtain ⟨w, _, hw1, hw2⟩ := hI (interior A) (closure A)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl hsub ⟨v, hv, hv_int⟩ ⟨u, hu, hu_ext⟩
  exact hw2 (subset_closure (interior_subset hw1))

private lemma frontier_fiber_subset {n : ℕ} {S W : Set (Fin (n + 1) → ℝ)}
    (hfr : frontier S ⊆ W) (x : Fin n → ℝ) :
    frontier {y : ℝ | Fin.snoc x y ∈ S} ⊆ {y : ℝ | Fin.snoc x y ∈ W} := by
  intro y ⟨hcl, hni⟩
  let g : ℝ → Fin (n + 1) → ℝ := fun t ↦ Fin.snoc x t
  have hcont : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hfn : (fun t : ℝ ↦ g t (Fin.last n)) = id := funext fun t ↦ by simp [g]
      rw [hfn]; exact continuous_id
    · simpa only [g, Fin.snoc_castSucc] using continuous_const
  apply hfr
  refine ⟨?_, ?_⟩
  · have hmem := mem_closure_image hcont.continuousAt hcl
    refine closure_mono ?_ hmem
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  · intro hint
    apply hni
    have hpre : g ⁻¹' interior S ⊆ {t : ℝ | Fin.snoc x t ∈ S} :=
      fun t ht ↦ interior_subset (s := S) ht
    exact interior_maximal hpre (isOpen_interior.preimage hcont) hint

/-! ### 3. Existential Complement Induction Engine -/

/-- Existential complement closure for `F` in all ambient dimensions `≤ N`. -/
def HasExistentialComplUpTo (F : FunctionFamily) (N : ℕ) : Prop :=
  ∀ k ≤ N, ∀ S : Set (Fin k → ℝ),
    IsExistentialDefinableIn F S → IsExistentialDefinableIn F Sᶜ

lemma hasExistentialComplUpTo_def (F : FunctionFamily) (N : ℕ) :
    HasExistentialComplUpTo F N =
      (∀ k ≤ N, ∀ S : Set (Fin k → ℝ),
        IsExistentialDefinableIn F S → IsExistentialDefinableIn F Sᶜ) := rfl

private lemma isExistentialDefinableIn_strictMono_coords {F : FunctionFamily} {N k : ℕ}
    (idx : Fin k → Fin N) :
    IsExistentialDefinableIn F
      {z : Fin N → ℝ | ∀ a b : Fin k, a < b → z (idx a) < z (idx b)} :=
  (IsExistentialDefinableIn.iInter_fin fun p : {p : Fin k × Fin k // p.1 < p.2} ↦
    IsExistentialDefinableIn.of_lt_coord (F := F) (idx p.val.1) (idx p.val.2)).of_eq
    (Set.ext fun z ↦ by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall])

private lemma isExistentialDefinableIn_snoc_mem {F : FunctionFamily} {N n : ℕ}
    {X : Set (Fin (n + 1) → ℝ)} (hX : IsExistentialDefinableIn F X)
    (base : Fin n → Fin N) (u : Fin N) :
    IsExistentialDefinableIn F
      {z : Fin N → ℝ | Fin.snoc (fun r : Fin n ↦ z (base r)) (z u) ∈ X} :=
  (hX.preimage_coord (Fin.snoc base u)).of_eq (Set.ext fun z ↦ by
    have hc : z ∘ Fin.snoc base u = Fin.snoc (fun r : Fin n ↦ z (base r)) (z u) := by
      ext r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp
    simp only [Set.mem_ofPred_eq, hc])

private lemma isExistentialDefinableIn_forall_snoc_mem {F : FunctionFamily} {N n k : ℕ}
    {X : Set (Fin (n + 1) → ℝ)} (hX : IsExistentialDefinableIn F X)
    (base : Fin n → Fin N) (idx : Fin k → Fin N) :
    IsExistentialDefinableIn F
      {z : Fin N → ℝ | ∀ a : Fin k,
        Fin.snoc (fun r : Fin n ↦ z (base r)) (z (idx a)) ∈ X} :=
  (IsExistentialDefinableIn.iInter_fin fun a : Fin k ↦
    isExistentialDefinableIn_snoc_mem hX base (idx a)).of_eq (Set.ext fun z ↦ by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq])

private lemma isExistentialDefinableIn_preimage_init {F : FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F {z : Fin (n + 1) → ℝ | Fin.init z ∈ S} :=
  (hS.preimage_coord Fin.castSucc).of_eq (Set.ext fun _ ↦ Iff.rfl)

private lemma isExistentialDefinableIn_preimage_removeNth {F : FunctionFamily} {n : ℕ}
    (i : Fin (n + 1)) {S : Set (Fin n → ℝ)} (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F {z : Fin (n + 1) → ℝ | Fin.removeNth i z ∈ S} :=
  (hS.preimage_coord i.succAbove).of_eq (Set.ext fun _ ↦ Iff.rfl)

private lemma isExistentialDefinableIn_card_ge_snoc {F : FunctionFamily} {n : ℕ}
    {X : Set (Fin (n + 1) → ℝ)} (hX : IsExistentialDefinableIn F X) (k : ℕ) :
    IsExistentialDefinableIn F
      {x : Fin n → ℝ | ∃ y : Fin k → ℝ,
        StrictMono y ∧ ∀ a : Fin k, Fin.snoc x (y a) ∈ X} := by
  have hMono := isExistentialDefinableIn_strictMono_coords (F := F) (Fin.natAdd n : Fin k → _)
  have hMem := isExistentialDefinableIn_forall_snoc_mem hX (Fin.castAdd k) (Fin.natAdd n)
  refine (hMono.inter hMem).proj_append.of_eq (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.append_left, Fin.append_right]
  exact exists_congr fun _ ↦ Iff.rfl

/-- **Lemma 1 (Finite-Fiber Complement)**: if every `i`-fiber of an existentially definable set `X`
is finite, and `F` has existential complement closure up to dimension `n`, then `Xᶜ` is
existentially definable. -/
theorem isExistentialDefinableIn_compl_of_finite_fibers {D : OMinimalStructure}
    {F : FunctionFamily} (hExp : D.IsExpansion F) {n : ℕ}
    (hUp : HasExistentialComplUpTo F n) {X : Set (Fin (n + 1) → ℝ)}
    (hX : IsExistentialDefinableIn F X) (i : Fin (n + 1))
    (hfin : ∀ x : Fin n → ℝ, {y : ℝ | Fin.insertNth i y x ∈ X}.Finite) :
    IsExistentialDefinableIn F Xᶜ := by
  let τ : Fin (n + 1) → Fin (n + 1) := Fin.insertNth i (Fin.last n) Fin.castSucc
  let Y : Set (Fin (n + 1) → ℝ) := {w : Fin (n + 1) → ℝ | w ∘ τ ∈ X}
  have hY : IsExistentialDefinableIn F Y := hX.preimage_coord τ
  have hY_snoc : ∀ (x : Fin n → ℝ) (y : ℝ),
      Fin.snoc x y ∈ Y ↔ Fin.insertNth i y x ∈ X := by
    intro x y
    have hc : Fin.snoc x y ∘ τ = Fin.insertNth i y x := by
      ext r
      by_cases hr : r = i
      · subst hr; simp [τ]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [τ]
    simp only [Y, Set.mem_ofPred_eq, hc]
  have hY_def : D.IsDefinable Y := hY.isDefinable_of_isExpansion hExp
  have hY_fin : ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ Y}.Finite := fun x ↦ by
    simpa only [hY_snoc] using hfin x
  obtain ⟨K, hK⟩ := OMinimalStructure.exists_uniform_card_bound_one n hY_def hY_fin
  let G : ℕ → Set (Fin n → ℝ) := fun k ↦
    {x : Fin n → ℝ | ∃ y : Fin k → ℝ,
      StrictMono y ∧ ∀ a : Fin k, Fin.snoc x (y a) ∈ Y}
  have hG_def : ∀ k : ℕ, IsExistentialDefinableIn F (G k) :=
    fun k ↦ isExistentialDefinableIn_card_ge_snoc hY k
  have hG_compl : ∀ k : ℕ, IsExistentialDefinableIn F (G k)ᶜ :=
    fun k ↦ hUp n le_rfl (G k) (hG_def k)
  let piece : Fin (K + 1) → Set (Fin (n + 1) → ℝ) := fun k ↦
    {w : Fin (n + 1) → ℝ | Fin.init w ∉ G (k.val + 1) ∧
      ∃ y : Fin k.val → ℝ, StrictMono y ∧
        (∀ a : Fin k.val, Fin.snoc (Fin.init w) (y a) ∈ Y) ∧
        ∀ a : Fin k.val, w (Fin.last n) ≠ y a}
  have hpiece_def : ∀ k : Fin (K + 1), IsExistentialDefinableIn F (piece k) := fun k ↦ by
    have h1 : IsExistentialDefinableIn F {w : Fin (n + 1) → ℝ | Fin.init w ∉ G (k.val + 1)} :=
      isExistentialDefinableIn_preimage_init (hG_compl (k.val + 1))
    have hMono := isExistentialDefinableIn_strictMono_coords (F := F)
      (Fin.natAdd (n + 1) : Fin k.val → _)
    have hMem := isExistentialDefinableIn_forall_snoc_mem hY
      (fun j : Fin n ↦ Fin.castAdd k.val j.castSucc) (Fin.natAdd (n + 1))
    let hNe : IsExistentialDefinableIn F
        {z : Fin ((n + 1) + k.val) → ℝ | ∀ a : Fin k.val,
          z (Fin.castAdd k.val (Fin.last n)) ≠ z (Fin.natAdd (n + 1) a)} :=
      (IsExistentialDefinableIn.iInter_fin fun a : Fin k.val ↦
        IsExistentialDefinableIn.of_ne_coord (F := F)
          (Fin.castAdd k.val (Fin.last n)) (Fin.natAdd (n + 1) a)).of_eq
        (Set.ext fun _ ↦ by simp)
    have h2 : IsExistentialDefinableIn F {w : Fin (n + 1) → ℝ |
        ∃ y : Fin k.val → ℝ, StrictMono y ∧
          (∀ a : Fin k.val, Fin.snoc (Fin.init w) (y a) ∈ Y) ∧
          ∀ a : Fin k.val, w (Fin.last n) ≠ y a} := by
      refine ((hMono.inter hMem).inter hNe).proj_append.of_eq (Set.ext fun w ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.append_left, Fin.append_right,
        and_assoc]
      exact exists_congr fun _ ↦ Iff.rfl
    exact (h1.inter h2).of_eq (by ext w; rfl)
  have hYc : IsExistentialDefinableIn F Yᶜ := by
    refine (IsExistentialDefinableIn.iUnion_fin hpiece_def).of_eq (Set.ext fun w ↦ ?_)
    simp only [Set.mem_iUnion, Set.mem_compl_iff, piece, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hnotG, y, hy_mono, hyY, hne⟩ hwY
      have hrange := range_eq_of_strictMono_of_no_succ
        (A := {t : ℝ | Fin.snoc (Fin.init w) t ∈ Y}) hy_mono hyY hnotG
      have hmem : w (Fin.last n) ∈ Set.range y := by
        rw [hrange]
        simpa only [Set.mem_ofPred_eq, Fin.snoc_init_self] using hwY
      obtain ⟨a, ha⟩ := hmem
      exact hne a ha.symm
    · intro hwY
      let A : Set ℝ := {t : ℝ | Fin.snoc (Fin.init w) t ∈ Y}
      have hAfin : A.Finite := hY_fin (Fin.init w)
      have hAle : A.ncard ≤ K := hK (Fin.init w)
      obtain ⟨y, hy_mono, hy_range⟩ := exists_strictMono_enum_of_finite hAfin
      refine ⟨⟨A.ncard, Nat.lt_succ_of_le hAle⟩, ?_, y, hy_mono,
        fun a ↦ ?_, fun a heq ↦ ?_⟩
      · rintro ⟨z, hz_mono, hzA⟩
        have hsub : Set.range z ⊆ A := Set.range_subset_iff.mpr hzA
        have hcard : (Set.range z).ncard = A.ncard + 1 := by
          rw [Set.ncard_range_of_injective hz_mono.injective, Nat.card_fin]
        have hle := Set.ncard_le_ncard hsub hAfin
        omega
      · exact show y a ∈ A from hy_range ▸ Set.mem_range_self a
      · apply hwY
        have hmem : y a ∈ A := hy_range ▸ Set.mem_range_self a
        rw [← heq] at hmem
        simpa only [A, Set.mem_ofPred_eq, Fin.snoc_init_self] using hmem
  let σ : Fin (n + 1) → Fin (n + 1) := Fin.snoc i.succAbove i
  refine (hYc.preimage_coord σ).of_eq (Set.ext fun z ↦ ?_)
  have hc : (z ∘ σ) ∘ τ = z := by
    ext r
    by_cases hr : r = i
    · subst hr; simp [σ, τ]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [σ, τ]
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Y, hc]

/-- **Lemma 2 (Finite-Fiber Frontier Complement over a Base Set `G`)**: if `frontier S ⊆ W` and
every last-coordinate fiber of `W` over `x ∈ G` is finite, then
`Sᶜ ∩ {z | Fin.init z ∈ G}` is existentially definable. -/
theorem isExistentialDefinableIn_compl_of_finite_fiber_frontier {D : OMinimalStructure}
    {F : FunctionFamily} (hExp : D.IsExpansion F) {n : ℕ}
    (hUp : HasExistentialComplUpTo F n) {S W : Set (Fin (n + 1) → ℝ)} {G : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn F S) (hW : IsExistentialDefinableIn F W)
    (hG : IsExistentialDefinableIn F G) (hfr : frontier S ⊆ W)
    (hfin : ∀ x ∈ G, {y : ℝ | Fin.snoc x y ∈ W}.Finite) :
    IsExistentialDefinableIn F (Sᶜ ∩ {z : Fin (n + 1) → ℝ | Fin.init z ∈ G}) := by
  have hG_lift : IsExistentialDefinableIn F {z : Fin (n + 1) → ℝ | Fin.init z ∈ G} :=
    isExistentialDefinableIn_preimage_init hG
  let W' : Set (Fin (n + 1) → ℝ) := W ∩ {z : Fin (n + 1) → ℝ | Fin.init z ∈ G}
  have hW' : IsExistentialDefinableIn F W' := hW.inter hG_lift
  have hW'_fin : ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ W'}.Finite := fun x ↦ by
    by_cases hxG : x ∈ G
    · refine (hfin x hxG).subset fun y hy ↦ hy.1
    · suffices {y : ℝ | Fin.snoc x y ∈ W'} = ∅ by rw [this]; exact Set.finite_empty
      ext y; simp [W', hxG]
  have hW'_fin_ins : ∀ x : Fin n → ℝ,
      {y : ℝ | Fin.insertNth (Fin.last n) y x ∈ W'}.Finite := fun x ↦ by
    have heq : {y : ℝ | Fin.insertNth (Fin.last n) y x ∈ W'} =
        {y : ℝ | Fin.snoc x y ∈ W'} := by ext y; simp
    rw [heq]
    exact hW'_fin x
  have hWS_compl : IsExistentialDefinableIn F (W' ∩ S)ᶜ :=
    isExistentialDefinableIn_compl_of_finite_fibers hExp hUp (hW'.inter hS) (Fin.last n)
      fun x ↦ (hW'_fin_ins x).subset fun y hy ↦ hy.1
  have hPart1 : IsExistentialDefinableIn F (Sᶜ ∩ W') :=
    (hW'.inter hWS_compl).of_eq (Set.ext fun z ↦ by
      simp only [Set.mem_inter_iff, Set.mem_compl_iff]; tauto)
  obtain ⟨K, hK⟩ := OMinimalStructure.exists_uniform_card_bound_one n
    (hW'.isDefinable_of_isExpansion hExp) hW'_fin
  let C : ℕ → Set (Fin n → ℝ) := fun k ↦
    {x : Fin n → ℝ | ∃ y : Fin k → ℝ,
      StrictMono y ∧ ∀ a : Fin k, Fin.snoc x (y a) ∈ W'}
  have hC_compl : ∀ k : ℕ, IsExistentialDefinableIn F (C k)ᶜ :=
    fun k ↦ hUp n le_rfl (C k) (isExistentialDefinableIn_card_ge_snoc hW' k)
  let H : ∀ (k : ℕ), Fin (k + 1) → Set (Fin n → ℝ) := fun k j ↦
    {x : Fin n → ℝ | ∃ y : Fin k → ℝ, StrictMono y ∧
      (∀ a : Fin k, Fin.snoc x (y a) ∈ W') ∧
      ∃ v : ℝ, inGap k j y v ∧ Fin.snoc x v ∈ S}
  have hH_def : ∀ (k : ℕ) (j : Fin (k + 1)),
      IsExistentialDefinableIn F (H k j) := fun k j ↦ by
    let idxY (a : Fin k) : Fin (n + (k + 1)) := Fin.natAdd n a.castSucc
    let idxV : Fin (n + (k + 1)) := Fin.natAdd n (Fin.last k)
    have hMono := isExistentialDefinableIn_strictMono_coords (F := F) idxY
    have hMemW := isExistentialDefinableIn_forall_snoc_mem hW' (Fin.castAdd (k + 1)) idxY
    let hGapL : IsExistentialDefinableIn F
        {z : Fin (n + (k + 1)) → ℝ | ∀ a : Fin k, a.val < j.val → z (idxY a) < z idxV} :=
      (IsExistentialDefinableIn.iInter_fin fun a : {a : Fin k // a.val < j.val} ↦
        IsExistentialDefinableIn.of_lt_coord (F := F) (idxY a.val) idxV).of_eq
        (Set.ext fun _ ↦ by simp)
    let hGapR : IsExistentialDefinableIn F
        {z : Fin (n + (k + 1)) → ℝ | ∀ a : Fin k, j.val ≤ a.val → z idxV < z (idxY a)} :=
      (IsExistentialDefinableIn.iInter_fin fun a : {a : Fin k // j.val ≤ a.val} ↦
        IsExistentialDefinableIn.of_lt_coord (F := F) idxV (idxY a.val)).of_eq
        (Set.ext fun _ ↦ by simp)
    have hMemS := isExistentialDefinableIn_snoc_mem hS (Fin.castAdd (k + 1)) idxV
    refine ((((hMono.inter hMemW).inter hGapL).inter hGapR).inter hMemS).proj_append.of_eq
      (Set.ext fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, H, inGap]
    constructor
    · rintro ⟨w, ⟨⟨⟨⟨hm, hw⟩, hgl⟩, hgr⟩, hs⟩⟩
      have hfn : (fun r : Fin n ↦ Fin.append x w (Fin.castAdd (k + 1) r)) = x :=
        funext fun r ↦ Fin.append_left x w r
      refine ⟨Fin.init w, fun a b hab ↦ ?_, fun a ↦ ?_, w (Fin.last k),
        ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
      · simpa only [idxY, Fin.append_right, Fin.init] using hm a b hab
      · simpa only [hfn, idxY, Fin.append_right, Fin.init] using hw a
      · simpa only [idxY, idxV, Fin.append_right, Fin.init] using hgl a ha
      · simpa only [idxY, idxV, Fin.append_right, Fin.init] using hgr a ha
      · simpa only [hfn, idxV, Fin.append_right] using hs
    · rintro ⟨y, hy_mono, hyW, v, ⟨hgl, hgr⟩, hvS⟩
      refine ⟨Fin.snoc y v, ?_⟩
      have hfn : (fun r : Fin n ↦ Fin.append x (Fin.snoc y v) (Fin.castAdd (k + 1) r)) = x :=
        funext fun r ↦ Fin.append_left x _ r
      simp only [hfn, idxY, idxV, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨⟨⟨⟨fun a b hab ↦ hy_mono hab, hyW⟩, hgl⟩, hgr⟩, hvS⟩
  have hH_compl : ∀ (k : ℕ) (j : Fin (k + 1)), IsExistentialDefinableIn F (H k j)ᶜ :=
    fun k j ↦ hUp n le_rfl (H k j) (hH_def k j)
  let gapPiece : (k : Fin (K + 1)) → Fin (k.val + 1) → Set (Fin (n + 1) → ℝ) := fun k j ↦
    {z : Fin (n + 1) → ℝ | Fin.init z ∈ G ∧ Fin.init z ∉ C (k.val + 1) ∧
      Fin.init z ∉ H k.val j ∧
      ∃ y : Fin k.val → ℝ, StrictMono y ∧
        (∀ a : Fin k.val, Fin.snoc (Fin.init z) (y a) ∈ W') ∧
        inGap k.val j y (z (Fin.last n))}
  have hgap_def : ∀ (k : Fin (K + 1)) (j : Fin (k.val + 1)),
      IsExistentialDefinableIn F (gapPiece k j) := fun k j ↦ by
    have hC1 : IsExistentialDefinableIn F
        {z : Fin (n + 1) → ℝ | Fin.init z ∉ C (k.val + 1)} :=
      isExistentialDefinableIn_preimage_init (hC_compl (k.val + 1))
    have hH1 : IsExistentialDefinableIn F {z : Fin (n + 1) → ℝ | Fin.init z ∉ H k.val j} :=
      isExistentialDefinableIn_preimage_init (hH_compl k.val j)
    let idxY (a : Fin k.val) : Fin ((n + 1) + k.val) := Fin.natAdd (n + 1) a
    let idxU : Fin ((n + 1) + k.val) := Fin.castAdd k.val (Fin.last n)
    have hMono := isExistentialDefinableIn_strictMono_coords (F := F) idxY
    have hMemW := isExistentialDefinableIn_forall_snoc_mem hW'
      (fun r : Fin n ↦ Fin.castAdd k.val r.castSucc) idxY
    let hGapL : IsExistentialDefinableIn F
        {z : Fin ((n + 1) + k.val) → ℝ |
          ∀ a : Fin k.val, a.val < j.val → z (idxY a) < z idxU} :=
      (IsExistentialDefinableIn.iInter_fin fun a : {a : Fin k.val // a.val < j.val} ↦
        IsExistentialDefinableIn.of_lt_coord (F := F) (idxY a.val) idxU).of_eq
        (Set.ext fun _ ↦ by simp)
    let hGapR : IsExistentialDefinableIn F
        {z : Fin ((n + 1) + k.val) → ℝ |
          ∀ a : Fin k.val, j.val ≤ a.val → z idxU < z (idxY a)} :=
      (IsExistentialDefinableIn.iInter_fin fun a : {a : Fin k.val // j.val ≤ a.val} ↦
        IsExistentialDefinableIn.of_lt_coord (F := F) idxU (idxY a.val)).of_eq
        (Set.ext fun _ ↦ by simp)
    have hEx : IsExistentialDefinableIn F {z : Fin (n + 1) → ℝ |
        ∃ y : Fin k.val → ℝ, StrictMono y ∧
          (∀ a : Fin k.val, Fin.snoc (Fin.init z) (y a) ∈ W') ∧
          inGap k.val j y (z (Fin.last n))} := by
      refine (((hMono.inter hMemW).inter hGapL).inter hGapR).proj_append.of_eq
        (Set.ext fun z ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, inGap, idxY, idxU, Fin.append_left,
        Fin.append_right, and_assoc]
      exact exists_congr fun _ ↦ Iff.rfl
    exact (((hG_lift.inter hC1).inter hH1).inter hEx).of_eq (Set.ext fun z ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, gapPiece, and_assoc])
  have hPart2 : IsExistentialDefinableIn F
      (Sᶜ ∩ Wᶜ ∩ {z : Fin (n + 1) → ℝ | Fin.init z ∈ G}) := by
    refine (IsExistentialDefinableIn.iUnion_fin fun k : Fin (K + 1) ↦
      IsExistentialDefinableIn.iUnion_fin fun j : Fin (k.val + 1) ↦ hgap_def k j).of_eq
      (Set.ext fun z ↦ ?_)
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, gapPiece]
    constructor
    · rintro ⟨k, j, hzG, hnotC, hnotH, y, hy_mono, hyW, hgap⟩
      have hrange := range_eq_of_strictMono_of_no_succ
        (A := {t : ℝ | Fin.snoc (Fin.init z) t ∈ W'}) hy_mono hyW hnotC
      refine ⟨⟨fun hzS ↦ hnotH ⟨y, hy_mono, hyW, z (Fin.last n), hgap, ?_⟩,
        fun hzW ↦ ?_⟩, hzG⟩
      · simpa only [Fin.snoc_init_self] using hzS
      · have hzW' : z (Fin.last n) ∈ {t : ℝ | Fin.snoc (Fin.init z) t ∈ W'} := by
          simp only [Set.mem_ofPred_eq, Fin.snoc_init_self]
          exact ⟨hzW, hzG⟩
        obtain ⟨a, ha⟩ := hrange.symm ▸ hzW'
        by_cases hlt : a.val < j.val
        · exact (hgap.1 a hlt).ne ha
        · exact (hgap.2 a (Nat.le_of_not_lt hlt)).ne' ha
    · rintro ⟨⟨hzS, hzW⟩, hzG⟩
      let x := Fin.init z
      let u := z (Fin.last n)
      let A : Set ℝ := {t : ℝ | Fin.snoc x t ∈ W'}
      have hAfin : A.Finite := hW'_fin x
      have hAle : A.ncard ≤ K := hK x
      obtain ⟨y, hy_mono, hy_range⟩ := exists_strictMono_enum_of_finite hAfin
      have hu_ne : ∀ a : Fin A.ncard, u ≠ y a := fun a heq ↦ by
        have hmem : y a ∈ A := hy_range ▸ Set.mem_range_self a
        rw [← heq] at hmem
        have hzW' : z ∈ W' := by
          simpa only [A, x, u, Set.mem_ofPred_eq, Fin.snoc_init_self] using hmem
        exact hzW hzW'.1
      obtain ⟨j, hgap⟩ := exists_inGap_of_not_mem_range hy_mono hu_ne
      refine ⟨⟨A.ncard, Nat.lt_succ_of_le hAle⟩, j, hzG, ?_, ?_, y, hy_mono,
        fun a ↦ show y a ∈ A from hy_range ▸ Set.mem_range_self a, hgap⟩
      · rintro ⟨w, hw_mono, hwA⟩
        have hcard : (Set.range w).ncard = A.ncard + 1 := by
          rw [Set.ncard_range_of_injective hw_mono.injective, Nat.card_fin]
        have hle := Set.ncard_le_ncard (Set.range_subset_iff (s := A).mpr hwA) hAfin
        omega
      · rintro ⟨y', hy'_mono, hy'W, v, hv_gap, hvS⟩
        have hrange' : Set.range y' = A :=
          range_eq_of_strictMono_of_no_succ (A := A) hy'_mono hy'W fun ⟨w, hw_mono, hwA⟩ ↦ by
            have hcard : (Set.range w).ncard = A.ncard + 1 := by
              rw [Set.ncard_range_of_injective hw_mono.injective, Nat.card_fin]
            have hle := Set.ncard_le_ncard (Set.range_subset_iff (s := A).mpr hwA) hAfin
            omega
        have hy_eq : y' = y :=
          strictMono_eq_of_range_eq hy'_mono hy_mono (hrange'.trans hy_range.symm)
        rw [hy_eq] at hv_gap
        have hdisj : Disjoint {t : ℝ | inGap A.ncard j y t}
            (frontier {t : ℝ | Fin.snoc x t ∈ S}) := by
          rw [Set.disjoint_left]
          intro t ht htfr
          have htW : Fin.snoc x t ∈ W := frontier_fiber_subset hfr x htfr
          have htA : t ∈ A :=
            ⟨htW, by simpa only [Set.mem_ofPred_eq, Fin.init_snoc] using hzG⟩
          obtain ⟨a, ha⟩ := hy_range.symm ▸ htA
          by_cases hlt : a.val < j.val
          · exact (ht.1 a hlt).ne ha
          · exact (ht.2 a (Nat.le_of_not_lt hlt)).ne' ha
        have huS : u ∈ {t : ℝ | Fin.snoc x t ∈ S} :=
          mem_of_isPreconnected_disjoint_frontier (isPreconnected_inGap A.ncard j y) hdisj
            hgap hv_gap hvS
        exact hzS (by simpa only [x, u, Set.mem_ofPred_eq, Fin.snoc_init_self] using huS)
  refine (hPart1.union hPart2).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, W']
  tauto

/-- **Lemma 3 (Lower-Dimensional Complement)**: if `X ⊆ ℝ^{n+1}` is existentially definable with
`HasDimLe X d` and `d ≤ n`, and `F` has existential complement closure up to dimension `n`, then
`Xᶜ` is existentially definable. -/
theorem isExistentialDefinableIn_compl_of_hasDimLe_lt {D : OMinimalStructure}
    {F : FunctionFamily} (hExp : D.IsExpansion F) {n : ℕ}
    (hUp : HasExistentialComplUpTo F n) :
    ∀ d ≤ n, ∀ X : Set (Fin (n + 1) → ℝ),
      IsExistentialDefinableIn F X → HasDimLe X d → IsExistentialDefinableIn F Xᶜ := by
  intro d
  induction d with
  | zero =>
    intro _ X hX hdim
    have hfin : X.Finite :=
      (OMinimalStructure.hasDimLe_zero_iff_finite (hX.isDefinable_of_isExpansion hExp)).mp hdim
    exact IsExistentialDefinableIn.of_finite_compl hfin
  | succ d ih =>
    intro hdn X hX hdim
    have hX_def : D.IsDefinable X := hX.isDefinable_of_isExpansion hExp
    have hB_props : ∀ i : Fin (n + 1),
        let B : Set (Fin n → ℝ) := {x | {y : ℝ | Fin.insertNth i y x ∈ X}.Infinite}
        IsExistentialDefinableIn F B ∧ HasDimLe B d := by
      intro i
      let τ : Fin (n + 1) → Fin (n + 1) := Fin.insertNth i (Fin.last n) Fin.castSucc
      let Y : Set (Fin (n + 1) → ℝ) := {w : Fin (n + 1) → ℝ | w ∘ τ ∈ X}
      have hY : IsExistentialDefinableIn F Y := hX.preimage_coord τ
      have hY_snoc : ∀ (x : Fin n → ℝ) (y : ℝ),
          Fin.snoc x y ∈ Y ↔ Fin.insertNth i y x ∈ X := by
        intro x y
        have hc : Fin.snoc x y ∘ τ = Fin.insertNth i y x := by
          ext r
          by_cases hr : r = i
          · subst hr; simp [τ]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [τ]
        simp only [Y, Set.mem_ofPred_eq, hc]
      obtain ⟨K, hK⟩ := OMinimalStructure.exists_uniform_intervalComplexity
        (hY.isDefinable_of_isExpansion hExp)
      have hB_eq : {x : Fin n → ℝ | {y : ℝ | Fin.insertNth i y x ∈ X}.Infinite} =
          {x : Fin n → ℝ | ∃ y : Fin (K + 1) → ℝ, StrictMono y ∧
            ∀ a : Fin (K + 1), Fin.snoc x (y a) ∈ Y} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hinf
          have hinfY : {y : ℝ | Fin.snoc x y ∈ Y}.Infinite := by
            simpa only [hY_snoc] using hinf
          obtain ⟨t, ht_sub, ht_card⟩ := hinfY.exists_subset_card_eq (K + 1)
          let e : Fin (K + 1) ↪o ℝ := t.orderEmbOfFin ht_card
          exact ⟨e, e.strictMono, fun a ↦ ht_sub (Finset.orderEmbOfFin_mem t ht_card a)⟩
        · rintro ⟨y, hy_mono, hyY⟩ hfin
          have hfinY : {y : ℝ | Fin.snoc x y ∈ Y}.Finite := by
            simpa only [hY_snoc] using hfin
          have hle_e : ({y : ℝ | Fin.snoc x y ∈ Y}).encard ≤ K :=
            (hK x).encard_le_of_finite hfinY
          have hle : ({y : ℝ | Fin.snoc x y ∈ Y}).ncard ≤ K := by
            rw [← hfinY.cast_ncard_eq] at hle_e; exact Nat.cast_le.mp hle_e
          have hcard : (Set.range y).ncard = K + 1 := by
            rw [Set.ncard_range_of_injective hy_mono.injective, Nat.card_fin]
          have hge := Set.ncard_le_ncard
            (Set.range_subset_iff (s := {y : ℝ | Fin.snoc x y ∈ Y}).mpr hyY) hfinY
          omega
      exact ⟨(isExistentialDefinableIn_card_ge_snoc hY (K + 1)).of_eq hB_eq.symm,
        OMinimalStructure.hasDimLe_infinite_fibers hX_def hdim i⟩
    let B : Fin (n + 1) → Set (Fin n → ℝ) :=
      fun i ↦ {x | {y : ℝ | Fin.insertNth i y x ∈ X}.Infinite}
    have hXfin_compl : ∀ i : Fin (n + 1),
        IsExistentialDefinableIn F
          (X ∩ {z : Fin (n + 1) → ℝ | Fin.removeNth i z ∉ B i})ᶜ := by
      intro i
      have hBi_compl : IsExistentialDefinableIn F (B i)ᶜ := hUp n le_rfl (B i) (hB_props i).1
      have hlift : IsExistentialDefinableIn F
          {z : Fin (n + 1) → ℝ | Fin.removeNth i z ∉ B i} :=
        isExistentialDefinableIn_preimage_removeNth i hBi_compl
      refine isExistentialDefinableIn_compl_of_finite_fibers hExp hUp
        (hX.inter hlift) i fun x ↦ ?_
      by_cases hxB : x ∈ B i
      · suffices {y : ℝ | Fin.insertNth i y x ∈ X ∩
            {z : Fin (n + 1) → ℝ | Fin.removeNth i z ∉ B i}} = ∅ by
          rw [this]; exact Set.finite_empty
        ext y; simp [hxB]
      · exact (Set.not_infinite.mp hxB).subset fun y hy ↦ hy.1
    let X' : Set (Fin (n + 1) → ℝ) :=
      X ∩ ⋂ i : Fin (n + 1), {z : Fin (n + 1) → ℝ | Fin.removeNth i z ∈ B i}
    have hX'_def : IsExistentialDefinableIn F X' :=
      hX.inter (IsExistentialDefinableIn.iInter_fin fun i ↦
        isExistentialDefinableIn_preimage_removeNth i (hB_props i).1)
    have hX'_dim : HasDimLe X' d := by
      intro σ hσ
      have hnot_surj : ¬ Function.Surjective σ := by
        intro hsurj
        have hcard := Fintype.card_le_of_surjective σ hsurj
        simp only [Fintype.card_fin] at hcard
        omega
      obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), i ∉ Set.range σ := by
        by_contra hall; push Not at hall; exact hnot_surj hall
      have hne : ∀ j : Fin (d + 1), σ j ≠ i := fun j heq ↦ hi ⟨j, heq⟩
      choose τ hσ_eq using fun j : Fin (d + 1) ↦ Fin.exists_succAbove_eq (hne j)
      have hτ_inj : Function.Injective τ := fun j₁ j₂ heq ↦
        hσ (by rw [← hσ_eq j₁, ← hσ_eq j₂, heq])
      have hsub : (fun z : Fin (n + 1) → ℝ ↦ z ∘ σ) '' X' ⊆
          (fun x : Fin n → ℝ ↦ x ∘ τ) '' B i := by
        rintro _ ⟨z, ⟨_, hzB⟩, rfl⟩
        have hzBi : Fin.removeNth i z ∈ B i := by
          simpa only [Set.mem_ofPred_eq] using Set.mem_iInter.mp hzB i
        refine ⟨Fin.removeNth i z, hzBi, funext fun j ↦ ?_⟩
        simp only [Function.comp_apply, Fin.removeNth, hσ_eq j]
      exact Set.eq_empty_of_subset (interior_mono hsub) ((hB_props i).2 τ hτ_inj)
    have hX'_compl : IsExistentialDefinableIn F X'ᶜ :=
      ih (Nat.le_of_succ_le hdn) X' hX'_def hX'_dim
    refine (hX'_compl.inter (IsExistentialDefinableIn.iInter_fin hXfin_compl)).of_eq
      (Set.ext fun z ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, X']
    constructor
    · intro ⟨h1, h2⟩ hzX
      exact h1 ⟨hzX, fun i ↦ by by_contra hni; exact h2 i ⟨hzX, hni⟩⟩
    · intro hzX
      exact ⟨fun h ↦ hzX h.1, fun i h ↦ hzX h.1⟩

/-- **Lemma 4 (Frontier-Covered Complement Step)**: if `frontier S ⊆ W` with `interior W = ∅`,
both `S` and `W` are existentially definable, and `F` has existential complement closure up to
dimension `n`, then `Sᶜ` is existentially definable in dimension `n + 1`. -/
theorem isExistentialDefinableIn_compl_of_frontier_covered {D : OMinimalStructure}
    {F : FunctionFamily} (hExp : D.IsExpansion F) {n : ℕ}
    (hUp : HasExistentialComplUpTo F n) {S W : Set (Fin (n + 1) → ℝ)}
    (hS : IsExistentialDefinableIn F S) (hW : IsExistentialDefinableIn F W)
    (hfr : frontier S ⊆ W) (hint : interior W = ∅) :
    IsExistentialDefinableIn F Sᶜ := by
  cases n with
  | zero => exact IsExistentialDefinableIn.compl_fin_one hExp hS
  | succ m =>
    have hW_def : D.IsDefinable W := hW.isDefinable_of_isExpansion hExp
    have hW_dim : HasDimLe W (m + 1) := hasDimLe_pred_iff_empty_interior.mpr hint
    obtain ⟨K, hK⟩ := OMinimalStructure.exists_uniform_intervalComplexity hW_def
    let B : Set (Fin (m + 1) → ℝ) := {x | {y : ℝ | Fin.snoc x y ∈ W}.Infinite}
    have hB_eq : B = {x : Fin (m + 1) → ℝ | ∃ y : Fin (K + 1) → ℝ, StrictMono y ∧
        ∀ a : Fin (K + 1), Fin.snoc x (y a) ∈ W} := by
      ext x
      simp only [B, Set.mem_ofPred_eq]
      constructor
      · intro hinf
        obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq (K + 1)
        let e : Fin (K + 1) ↪o ℝ := t.orderEmbOfFin ht_card
        exact ⟨e, e.strictMono, fun a ↦ ht_sub (Finset.orderEmbOfFin_mem t ht_card a)⟩
      · rintro ⟨y, hy_mono, hyW⟩ hfin
        have hle_e : ({y : ℝ | Fin.snoc x y ∈ W}).encard ≤ K :=
          (hK x).encard_le_of_finite hfin
        have hle : ({y : ℝ | Fin.snoc x y ∈ W}).ncard ≤ K := by
          rw [← hfin.cast_ncard_eq] at hle_e; exact Nat.cast_le.mp hle_e
        have hcard : (Set.range y).ncard = K + 1 := by
          rw [Set.ncard_range_of_injective hy_mono.injective, Nat.card_fin]
        have hge := Set.ncard_le_ncard
          (Set.range_subset_iff (s := {y : ℝ | Fin.snoc x y ∈ W}).mpr hyW) hfin
        omega
    have hB_def : IsExistentialDefinableIn F B :=
      (isExistentialDefinableIn_card_ge_snoc hW (K + 1)).of_eq hB_eq.symm
    have hBc_def : IsExistentialDefinableIn F Bᶜ := hUp (m + 1) le_rfl B hB_def
    have hB_dim : HasDimLe B m := by
      have hEq : {x : Fin (m + 1) → ℝ |
          {y : ℝ | Fin.insertNth (Fin.last (m + 1)) y x ∈ W}.Infinite} = B := by
        ext x; simp [B]
      rw [← hEq]
      exact OMinimalStructure.hasDimLe_infinite_fibers hW_def hW_dim (Fin.last (m + 1))
    have hB_int : interior B = ∅ := hasDimLe_pred_iff_empty_interior.mp hB_dim
    let U_bad : Set (Fin (m + 2) → ℝ) := {z | Fin.init z ∈ B}
    have hU_bad_def : IsExistentialDefinableIn F U_bad :=
      isExistentialDefinableIn_preimage_init hB_def
    have hU_bad_int : interior U_bad = ∅ := by
      by_contra hne
      obtain ⟨a, b, hab, hbox⟩ := nonempty_interior_iff_exists_openBox.mp
        (Set.ne_empty_iff_nonempty.mp hne)
      have hsubB : OpenBox (Fin.init a) (Fin.init b) ⊆ B := fun x hx ↦ by
        have hmid : a (Fin.last (m + 1)) < (a (Fin.last (m + 1)) + b (Fin.last (m + 1))) / 2 ∧
            (a (Fin.last (m + 1)) + b (Fin.last (m + 1))) / 2 < b (Fin.last (m + 1)) :=
          ⟨by linarith [hab (Fin.last (m + 1))], by linarith [hab (Fin.last (m + 1))]⟩
        have hz : Fin.snoc x
            ((a (Fin.last (m + 1)) + b (Fin.last (m + 1))) / 2) ∈ OpenBox a b := by
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa only [Fin.snoc_last] using hmid
          · simpa only [Fin.snoc_castSucc] using ⟨(hx j).1, (hx j).2⟩
        simpa only [U_bad, Set.mem_ofPred_eq, Fin.init_snoc] using hbox hz
      have hneB : (interior B).Nonempty :=
        nonempty_interior_iff_exists_openBox.mpr ⟨Fin.init a, Fin.init b,
          fun j ↦ hab j.castSucc, hsubB⟩
      rw [hB_int] at hneB
      exact Set.not_nonempty_empty hneB
    have hSbad_dim : HasDimLe (S ∩ U_bad) (m + 1) :=
      hasDimLe_pred_iff_empty_interior.mpr
        (Set.eq_empty_of_subset (interior_mono Set.inter_subset_right) hU_bad_int)
    have hSbad_compl : IsExistentialDefinableIn F (S ∩ U_bad)ᶜ :=
      isExistentialDefinableIn_compl_of_hasDimLe_lt hExp hUp (m + 1) le_rfl (S ∩ U_bad)
        (hS.inter hU_bad_def) hSbad_dim
    have hBad : IsExistentialDefinableIn F (Sᶜ ∩ U_bad) :=
      (hU_bad_def.inter hSbad_compl).of_eq (Set.ext fun z ↦ by
        simp only [Set.mem_inter_iff, Set.mem_compl_iff]; tauto)
    have hGood : IsExistentialDefinableIn F
        (Sᶜ ∩ {z : Fin (m + 2) → ℝ | Fin.init z ∈ Bᶜ}) :=
      isExistentialDefinableIn_compl_of_finite_fiber_frontier hExp hUp hS hW hBc_def hfr
        fun x hx ↦ Set.not_infinite.mp hx
    refine (hBad.union hGood).of_eq (Set.ext fun z ↦ ?_)
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, U_bad]
    tauto

/-! ### 4. Homeomorphism Properties of `compactifyVec` and Reduction to `basicPowerSet` -/

/-- Inverse rational map `x ↦ 2x / (1 + √(1 + 4x²))` from `ℝ` onto `(-1, 1)`. -/
noncomputable def uncompactifyCoord (x : ℝ) : ℝ :=
  2 * x / (1 + Real.sqrt (1 + 4 * x ^ 2))

lemma uncompactifyCoord_def (x : ℝ) :
    uncompactifyCoord x = 2 * x / (1 + Real.sqrt (1 + 4 * x ^ 2)) := rfl

lemma uncompactifyCoord_mem_Ioo (x : ℝ) : uncompactifyCoord x ∈ Set.Ioo (-1 : ℝ) 1 := by
  let d : ℝ := Real.sqrt (1 + 4 * x ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
  have hdenom : 0 < 1 + d := by linarith
  have habs : |uncompactifyCoord x| < 1 := by
    rw [uncompactifyCoord_def, abs_div, abs_of_pos hdenom, div_lt_one hdenom, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : (2 * |x|) ^ 2 < (1 + d) ^ 2 := by
      have h4 : 4 * x ^ 2 = (2 * |x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      nlinarith
    nlinarith [abs_nonneg x]
  exact abs_lt.mp habs

lemma compactifyCoord_uncompactifyCoord (x : ℝ) :
    compactifyCoord (uncompactifyCoord x) = x := by
  have hd_pos : 0 < Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : (Real.sqrt (1 + 4 * x ^ 2)) ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
  have hdenom : 0 < 1 + Real.sqrt (1 + 4 * x ^ 2) := by linarith
  have h1mt2 : 1 - (uncompactifyCoord x) ^ 2 = 2 / (1 + Real.sqrt (1 + 4 * x ^ 2)) := by
    rw [uncompactifyCoord_def, div_pow, one_sub_div (pow_ne_zero 2 hdenom.ne')]
    have hnum : (1 + Real.sqrt (1 + 4 * x ^ 2)) ^ 2 - (2 * x) ^ 2 =
        2 * (1 + Real.sqrt (1 + 4 * x ^ 2)) := by linear_combination hd_sq
    rw [hnum]
    field_simp [hdenom.ne']
  rw [compactifyCoord_def, h1mt2, uncompactifyCoord_def]
  field_simp [hdenom.ne']

lemma uncompactifyCoord_compactifyCoord {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    uncompactifyCoord (compactifyCoord t) = t :=
  compactifyCoord_bijective_Ioo.injOn (uncompactifyCoord_mem_Ioo _) ht
    (compactifyCoord_uncompactifyCoord (compactifyCoord t))

lemma continuous_uncompactifyCoord : Continuous uncompactifyCoord := by
  refine Continuous.div (continuous_const.mul continuous_id)
    (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))) fun x ↦ ?_
  have hd : 0 ≤ Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_nonneg _
  linarith

lemma continuousOn_compactifyCoord : ContinuousOn compactifyCoord (Set.Ioo (-1 : ℝ) 1) := by
  refine ContinuousOn.div continuousOn_id
    (continuousOn_const.sub (continuousOn_id.pow 2)) fun t ht ↦ ?_
  have h : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact h.ne'

/-- Coordinate-wise inverse `ℝ^n → (-1, 1)^n` of `compactifyVec`. -/
noncomputable def uncompactifyVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ uncompactifyCoord (x i)

lemma uncompactifyVec_def {n : ℕ} (x : Fin n → ℝ) :
    uncompactifyVec x = fun i ↦ uncompactifyCoord (x i) := rfl

lemma uncompactifyVec_mem_openUnitCube {n : ℕ} (x : Fin n → ℝ) :
    uncompactifyVec x ∈ openUnitCube n :=
  fun i ↦ uncompactifyCoord_mem_Ioo (x i)

@[simp] lemma compactifyVec_uncompactifyVec {n : ℕ} (x : Fin n → ℝ) :
    compactifyVec (uncompactifyVec x) = x :=
  funext fun i ↦ compactifyCoord_uncompactifyCoord (x i)

lemma uncompactifyVec_compactifyVec {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ openUnitCube n) :
    uncompactifyVec (compactifyVec t) = t :=
  funext fun i ↦ uncompactifyCoord_compactifyCoord (ht i)

lemma continuous_uncompactifyVec {n : ℕ} : Continuous (uncompactifyVec (n := n)) :=
  continuous_pi fun i ↦ continuous_uncompactifyCoord.comp (continuous_apply i)

lemma isOpen_openUnitCube (n : ℕ) : IsOpen (openUnitCube n) := by
  have heq : openUnitCube n = Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1 := by
    ext x; rw [openUnitCube_def]; simp
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

lemma continuousOn_compactifyVec {n : ℕ} :
    ContinuousOn (compactifyVec (n := n)) (openUnitCube n) :=
  continuousOn_pi.mpr fun i ↦
    continuousOn_compactifyCoord.comp (continuous_apply i).continuousOn fun _ ht ↦ ht i

lemma frontier_compactifyVec_image {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A ⊆ openUnitCube n) :
    frontier (compactifyVec '' A) = compactifyVec '' (frontier A ∩ openUnitCube n) := by
  have hcl_iff : ∀ t ∈ openUnitCube n,
      compactifyVec t ∈ closure (compactifyVec '' A) ↔ t ∈ closure A := fun t ht ↦ by
    constructor
    · intro hmem
      have h1 := mem_closure_image continuous_uncompactifyVec.continuousAt hmem
      rw [uncompactifyVec_compactifyVec ht] at h1
      refine closure_mono ?_ h1
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rwa [uncompactifyVec_compactifyVec (hA ha)]
    · intro hmem
      exact mem_closure_image
        (continuousOn_compactifyVec.continuousAt ((isOpen_openUnitCube n).mem_nhds ht)) hmem
  have hint_iff : ∀ t ∈ openUnitCube n,
      compactifyVec t ∈ interior (compactifyVec '' A) ↔ t ∈ interior A := fun t ht ↦ by
    constructor
    · intro hmem
      let U : Set (Fin n → ℝ) :=
        openUnitCube n ∩ compactifyVec ⁻¹' interior (compactifyVec '' A)
      have hU_open : IsOpen U :=
        continuousOn_compactifyVec.isOpen_inter_preimage (isOpen_openUnitCube n) isOpen_interior
      have hU_sub : U ⊆ A := fun s ⟨hsCube, hsInt⟩ ↦ by
        obtain ⟨a, ha, hEq⟩ := interior_subset hsInt
        have : a = s := by
          rw [← uncompactifyVec_compactifyVec (hA ha),
            ← uncompactifyVec_compactifyVec hsCube, hEq]
        rwa [← this]
      exact interior_maximal hU_sub hU_open ⟨ht, hmem⟩
    · intro hmem
      let V : Set (Fin n → ℝ) := uncompactifyVec ⁻¹' interior A
      have hV_open : IsOpen V := isOpen_interior.preimage continuous_uncompactifyVec
      have hV_sub : V ⊆ compactifyVec '' A := fun x hx ↦
        ⟨uncompactifyVec x, interior_subset hx, compactifyVec_uncompactifyVec x⟩
      exact interior_maximal hV_sub hV_open (by
        simpa only [V, Set.mem_preimage, uncompactifyVec_compactifyVec ht] using hmem)
  ext x
  let t := uncompactifyVec x
  have ht : t ∈ openUnitCube n := uncompactifyVec_mem_openUnitCube x
  have htx : compactifyVec t = x := compactifyVec_uncompactifyVec x
  constructor
  · intro hxfr
    refine ⟨t, ⟨⟨(hcl_iff t ht).mp (htx.symm ▸ hxfr.1),
      fun hi ↦ hxfr.2 ((hint_iff t ht).mpr hi |> fun h ↦ htx ▸ h)⟩, ht⟩, htx⟩
  · rintro ⟨s, ⟨⟨hscl, hsni⟩, hsCube⟩, rfl⟩
    exact ⟨(hcl_iff s hsCube).mpr hscl, fun hi ↦ hsni ((hint_iff s hsCube).mp hi)⟩

lemma empty_interior_compactifyVec_image {n : ℕ} {W : Set (Fin n → ℝ)}
    (hW : interior W = ∅) :
    interior (compactifyVec '' (W ∩ openUnitCube n)) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  let U : Set (Fin n → ℝ) :=
    openUnitCube n ∩ compactifyVec ⁻¹' interior (compactifyVec '' (W ∩ openUnitCube n))
  have hU_open : IsOpen U :=
    continuousOn_compactifyVec.isOpen_inter_preimage (isOpen_openUnitCube n) isOpen_interior
  have hU_sub : U ⊆ W := fun s ⟨hsCube, hsInt⟩ ↦ by
    obtain ⟨a, ⟨haW, haCube⟩, hEq⟩ := interior_subset hsInt
    have : a = s := by
      rw [← uncompactifyVec_compactifyVec haCube, ← uncompactifyVec_compactifyVec hsCube, hEq]
    rwa [← this]
  have ht_mem : uncompactifyVec x ∈ U :=
    ⟨uncompactifyVec_mem_openUnitCube x, by
      simpa only [Set.mem_preimage, compactifyVec_uncompactifyVec] using hx⟩
  have hmemW : uncompactifyVec x ∈ interior W := interior_maximal hU_sub hU_open ht_mem
  rw [hW] at hmemW
  exact hmemW

private lemma frontier_iUnion_fin_subset {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X]
    (E : ι → Set X) :
    frontier (⋃ a : ι, E a) ⊆ ⋃ a : ι, frontier (E a) := by
  classical
  let hF : Fintype ι := Fintype.ofFinite ι
  have hbi : ∀ (s : Finset ι),
      frontier (⋃ a ∈ s, E a) ⊆ ⋃ a ∈ s, frontier (E a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, frontier_empty,
        Set.Subset.rfl]
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      exact (frontier_union_subset _ _).trans
        ((Set.union_subset_union Set.inter_subset_left Set.inter_subset_right).trans
          (Set.union_subset_union_right _ ih))
  have h1 : (⋃ a : ι, E a) = ⋃ a ∈ (@Finset.univ ι hF), E a := by ext x; simp
  have h2 : (⋃ a : ι, frontier (E a)) = ⋃ a ∈ (@Finset.univ ι hF), frontier (E a) := by
    ext x; simp
  rw [h1, h2]
  exact hbi (@Finset.univ ι hF)

/-- **Reduction to Basic Power-Set Frontier Covers**: if for every `n, m` and every bounded basic
power-ring set `basicPowerSet exps eqs ineqs ⊆ (-1, 1)^n × (1/2, 2)^m`, the frontier of its
projection inside `(-1, 1)^n` is covered by an empty-interior set whose `compactifyVec`-image is
existentially definable in `finiteRestrictedPowerFamily (univ.image exps)`, then
`finiteRestrictedPowerFamily (univ.image exps)` is closed under complements in all dimensions. -/
theorem compl_closed_finiteRestrictedPowerFamily_of_frontier_cover {s : ℕ} (exps : Fin s → ℝ)
    (hCover : ∀ (n m : ℕ) (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)),
      ∃ W : Set (Fin n → ℝ),
        frontier (Prod.fst '' basicPowerSet exps eqs ineqs) ∩ openUnitCube n ⊆ W ∧
        interior W = ∅ ∧
        IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps))
          (compactifyVec '' (W ∩ openUnitCube n))) :
    ∀ (n : ℕ) (E : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps)) E →
        IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps)) Eᶜ := by
  let F := finiteRestrictedPowerFamily (Finset.univ.image exps)
  have hExp : analyticOMinimalStructure.IsExpansion F :=
    analyticOMinimalStructure_isExpansion_finiteRestrictedPowerFamily _
  have hUpAll : ∀ N : ℕ, HasExistentialComplUpTo F N := fun N ↦ by
    induction N with
    | zero =>
      intro k hk E _
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact IsExistentialDefinableIn.compl_fin_zero E
    | succ N ih =>
      intro k hk E hE
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · obtain ⟨ι, hFin, m, eqs, ineqs, hPre⟩ :=
          exists_basicPowerSets_compactify_preimage exps hE
        let A : ι → Set (Fin (N + 1) → ℝ) := fun a ↦
          Prod.fst '' basicPowerSet exps (eqs a) (ineqs a)
        have hA_sub : ∀ a : ι, A a ⊆ openUnitCube (N + 1) := by
          rintro a _ ⟨p, hp, rfl⟩; exact hp.1
        have hE_eq : E = ⋃ a : ι, compactifyVec '' A a := by
          ext x
          have hx := Set.ext_iff.mp hPre (uncompactifyVec x)
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
            compactifyVec_uncompactifyVec, uncompactifyVec_mem_openUnitCube, and_true] at hx
          rw [hx]
          simp only [Set.mem_iUnion, Set.mem_image, A]
          exact exists_congr fun a ↦
            ⟨fun h ↦ ⟨uncompactifyVec x, h, compactifyVec_uncompactifyVec x⟩,
              fun ⟨t, ht, htx⟩ ↦ by
                have hts : uncompactifyVec x = t := by
                  rw [← htx, uncompactifyVec_compactifyVec (hA_sub a ht)]
                rwa [hts]⟩
        choose W hW_fr hW_int hW_def using fun a : ι ↦ hCover (N + 1) (m a) (eqs a) (ineqs a)
        let W_real : ι → Set (Fin (N + 1) → ℝ) := fun a ↦
          compactifyVec '' (W a ∩ openUnitCube (N + 1))
        let W_tot : Set (Fin (N + 1) → ℝ) := ⋃ a : ι, W_real a
        have hW_tot_def : IsExistentialDefinableIn F W_tot :=
          IsExistentialDefinableIn.iUnion_fin hW_def
        have hW_tot_fr : frontier E ⊆ W_tot := by
          rw [hE_eq]
          refine (frontier_iUnion_fin_subset _).trans (Set.iUnion_mono fun a ↦ ?_)
          rw [frontier_compactifyVec_image (hA_sub a)]
          exact Set.image_mono fun t ⟨htfr, htCube⟩ ↦ ⟨hW_fr a ⟨htfr, htCube⟩, htCube⟩
        have hW_tot_int : interior W_tot = ∅ := by
          have hdim : HasDimLe W_tot N := by
            have hbi : W_tot = ⋃ a ∈ (Finset.univ : Finset ι), W_real a := by
              ext x; simp [W_tot]
            rw [hbi]
            exact OMinimalStructure.hasDimLe_biUnion_finset Finset.univ
              (fun a _ ↦ (hW_def a).isDefinable_of_isExpansion hExp)
              (fun a _ ↦ hasDimLe_pred_iff_empty_interior.mpr
                (empty_interior_compactifyVec_image (hW_int a)))
          exact hasDimLe_pred_iff_empty_interior.mp hdim
        exact isExistentialDefinableIn_compl_of_frontier_covered hExp ih hE hW_tot_def
          hW_tot_fr hW_tot_int
      · exact ih k (Nat.lt_succ_iff.mp hlt) E hE
  exact fun n E hE ↦ hUpAll n n le_rfl E hE

end Real
