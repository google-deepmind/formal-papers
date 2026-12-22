/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.DefComb
public import PaperLib.Analysis.AnalyticOMinimality.StrongOMinimality
public import PaperLib.ModelTheory.OMinimality.Basic

/-!
# Uniform Finiteness and Strong O-Minimality for `Real.OMinimalStructure`

Derives `ncard`-based 1-dimensional and multi-dimensional Uniform Finiteness, Uniform Interval
Complexity, and Strong O-Minimality for expansions contained in a `Real.OMinimalStructure`
from the canonical uniform finiteness and frontier-complexity theorems in
`PaperLib.Analysis.AnalyticOMinimality.StrongOMinimality`:

1. `Real.OMinimalStructure.exists_uniform_card_bound_one`: uniform cardinality bound on finite
   1-dimensional fibers of any definable set `S ⊆ ℝ^{n+1}`.
2. `Real.OMinimalStructure.exists_uniform_card_bound`: uniform cardinality bound on finite
   `m`-dimensional fibers of any definable set `S ⊆ ℝ^{n+m}`.
3. `Real.OMinimalStructure.exists_uniform_intervalComplexity`: uniform interval-complexity bound
   on all 1-dimensional fibers.
4. `Real.isStronglyOMinimal_realExpansion_of_isExpansion`: every `Real.FunctionFamily` expanded by
   a `Real.OMinimalStructure` is strongly o-minimal, so every model of its complete theory is
   o-minimal.
-/

public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

/-! ### 1. Uniform Finiteness Theorems -/

/-- **1D-Fiber Uniform Finiteness for Any `Real.OMinimalStructure`**: if every 1-dimensional fiber
of a `D`-definable set `S ⊆ ℝ^{n+1}` is finite, then the fiber cardinalities are uniformly bounded.
-/
theorem OMinimalStructure.exists_uniform_card_bound_one {D : OMinimalStructure} :
    ∀ (n : ℕ) {S : Set (Fin (n + 1) → ℝ)}, D.IsDefinable S →
      (∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ S}.Finite) →
      ∃ L : ℕ, ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ S}.ncard ≤ L := by
  intro n S hS hfin
  obtain ⟨L, hL⟩ := D.exists_encard_le_of_forall_finite hS hfin
  refine ⟨L, fun x ↦ ?_⟩
  exact Nat.cast_le.mp ((Set.ncard_le_encard _).trans (hL x))

/-- **Multi-Dimensional Uniform Finiteness for Any `Real.OMinimalStructure`**: if every fiber
`{y : Fin m → ℝ | Fin.append x y ∈ S}` of a `D`-definable set `S ⊆ ℝ^{n+m}` is finite, then the
fiber cardinalities are uniformly bounded. -/
theorem OMinimalStructure.exists_uniform_card_bound {D : OMinimalStructure} :
    ∀ {n : ℕ} (m : ℕ) {S : Set (Fin (n + m) → ℝ)}, D.IsDefinable S →
      (∀ x : Fin n → ℝ, {y : Fin m → ℝ | Fin.append x y ∈ S}.Finite) →
      ∃ L : ℕ, ∀ x : Fin n → ℝ, {y : Fin m → ℝ | Fin.append x y ∈ S}.ncard ≤ L
  | n, 0, S, _, _ => ⟨1, fun x ↦ by
      have hsub : {y : Fin 0 → ℝ | Fin.append x y ∈ S}.Subsingleton :=
        fun a _ b _ ↦ Subsingleton.elim a b
      rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩ <;> simp [h]⟩
  | n, m + 1, S, hS, hfin => by
    let S₁ : Set (Fin (n + m) → ℝ) := {z | ∃ t : ℝ, Fin.snoc z t ∈ S}
    have hS₁ : D.IsDefinable S₁ := hS.exists_snoc
    have hfin₁ : ∀ x : Fin n → ℝ, {y : Fin m → ℝ | Fin.append x y ∈ S₁}.Finite := fun x ↦ by
      have hsub : {y : Fin m → ℝ | Fin.append x y ∈ S₁} ⊆
          Fin.init '' {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} := by
        rintro y ⟨t, ht⟩
        refine ⟨Fin.snoc y t, ?_, by simp⟩
        change Fin.append x (Fin.snoc y t) ∈ S
        rwa [fin_append_snoc]
      exact ((hfin x).image Fin.init).subset hsub
    have hfin₂ : ∀ z : Fin (n + m) → ℝ, {t : ℝ | Fin.snoc z t ∈ S}.Finite := fun z ↦ by
      let x : Fin n → ℝ := fun i ↦ z (Fin.castAdd m i)
      let y : Fin m → ℝ := fun j ↦ z (Fin.natAdd n j)
      have hz : Fin.append x y = z := by
        ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp [x, y]
      have hsub : {t : ℝ | Fin.snoc z t ∈ S} ⊆
          (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) ''
            {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} := by
        intro t ht
        refine ⟨Fin.snoc y t, ?_, by simp⟩
        change Fin.append x (Fin.snoc y t) ∈ S
        rw [fin_append_snoc, hz]; exact ht
      exact ((hfin x).image _).subset hsub
    obtain ⟨L₁, hL₁⟩ := OMinimalStructure.exists_uniform_card_bound m hS₁ hfin₁
    obtain ⟨L₂, hL₂⟩ := OMinimalStructure.exists_uniform_card_bound_one (n + m) hS hfin₂
    refine ⟨L₁ * L₂, fun x ↦ ?_⟩
    classical
    let fiberImg (y : Fin m → ℝ) : Set (Fin (m + 1) → ℝ) :=
      (fun t : ℝ ↦ Fin.snoc y t) '' {t : ℝ | Fin.snoc (Fin.append x y) t ∈ S}
    have hcov : {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} ⊆
        ⋃ y ∈ {y : Fin m → ℝ | Fin.append x y ∈ S₁}, fiberImg y := by
      intro w hw
      have hw' : Fin.snoc (Fin.append x (Fin.init w)) (w (Fin.last m)) ∈ S := by
        rw [← fin_append_snoc, Fin.snoc_init_self]; exact hw
      exact Set.mem_iUnion₂.mpr ⟨Fin.init w, ⟨w (Fin.last m), hw'⟩, w (Fin.last m), hw',
        Fin.snoc_init_self w⟩
    have hfinY := hfin₁ x
    let YF : Finset (Fin m → ℝ) := hfinY.toFinset
    have hcovF : {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} ⊆
        ⋃ y ∈ YF, fiberImg y :=
      fun w hw ↦ by
        obtain ⟨y, hy, hw'⟩ := Set.mem_iUnion₂.mp (hcov hw)
        exact Set.mem_iUnion₂.mpr ⟨y, hfinY.mem_toFinset.mpr hy, hw'⟩
    have hsum_le : ∀ (s : Finset (Fin m → ℝ)),
        (⋃ y ∈ s, fiberImg y).ncard ≤ ∑ y ∈ s, (fiberImg y).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hfinU : (⋃ y ∈ YF, fiberImg y).Finite :=
      YF.finite_toSet.biUnion fun y _ ↦ (hfin₂ (Fin.append x y)).image _
    calc {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S}.ncard
        ≤ (⋃ y ∈ YF, fiberImg y).ncard := Set.ncard_le_ncard hcovF hfinU
      _ ≤ ∑ y ∈ YF, (fiberImg y).ncard := hsum_le YF
      _ ≤ ∑ _y ∈ YF, L₂ := Finset.sum_le_sum fun y _ ↦
          (Set.ncard_image_le (hfin₂ (Fin.append x y))).trans (hL₂ (Fin.append x y))
      _ = YF.card * L₂ := by simp
      _ ≤ L₁ * L₂ := by
          apply Nat.mul_le_mul_right
          have hcard : YF.card = {y : Fin m → ℝ | Fin.append x y ∈ S₁}.ncard := by
            rw [← Set.ncard_coe_finset YF]; congr 1; ext y; exact hfinY.mem_toFinset
          exact hcard.symm ▸ hL₁ x

/-! ### 2. Uniform Interval Complexity and Strong O-Minimality -/

private lemma isDef_Ioo {D : OMinimalStructure} {k : ℕ} {fa fr fu : (Fin k → ℝ) → ℝ}
    (hfa : D.IsDefinableFun Set.univ fa) (hfr : D.IsDefinableFun Set.univ fr)
    (hfu : D.IsDefinableFun Set.univ fu) :
    D.IsDefinable {w : Fin k → ℝ | fa w - fr w < fu w ∧ fu w < fa w + fr w} :=
  OMinimalStructure.isDef_and
    (OMinimalStructure.isDef_fun_lt (hfa.sub hfr) hfu)
    (OMinimalStructure.isDef_fun_lt hfu (hfa.add hfr))

/-- **Uniform Interval Complexity** for any `Real.OMinimalStructure`: every definable parameter
family `S ⊆ ℝ^{n+1}` has uniformly bounded interval complexity on all 1-dimensional fibers. -/
theorem OMinimalStructure.exists_uniform_intervalComplexity {D : OMinimalStructure} {n : ℕ}
    {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S) :
    ∃ K : ℕ, ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ S}.HasIntervalComplexityLe K := by
  let Fr : Set (Fin (n + 1) → ℝ) := {p : Fin (n + 1) → ℝ |
    (∀ ε : ℝ, 0 < ε → ∃ y' : ℝ, (p (Fin.last n) - ε < y' ∧ y' < p (Fin.last n) + ε) ∧
      Fin.snoc (Fin.init p) y' ∈ S) ∧
    (∀ ε : ℝ, 0 < ε → ∃ y' : ℝ, (p (Fin.last n) - ε < y' ∧ y' < p (Fin.last n) + ε) ∧
      Fin.snoc (Fin.init p) y' ∉ S)}
  have hFr_def : D.IsDefinable Fr :=
    OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
        OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
          (isDef_Ioo
            (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
              OMinimalStructure.isDef_fun_last D n)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_init D n)
              (OMinimalStructure.isDef_fun_last D _)) hS))
      (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
        OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
          (isDef_Ioo
            (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
              OMinimalStructure.isDef_fun_last D n)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_not <| OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_init D n)
              (OMinimalStructure.isDef_fun_last D _)) hS))
  have hFr_eq : ∀ x : Fin n → ℝ,
      {y : ℝ | Fin.snoc x y ∈ Fr} = frontier {y : ℝ | Fin.snoc x y ∈ S} := by
    intro x; ext y
    simp only [Fr, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, frontier, Set.mem_sdiff,
      Metric.mem_closure_iff, Real.dist_eq, abs_lt, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun ε hε ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
      · obtain ⟨y', hy', hS'⟩ := h1 ε hε
        exact ⟨y', hS', by linarith [hy'.1], by linarith [hy'.2]⟩
      · obtain ⟨y', hy', hS'⟩ := h2 ε hε
        exact hS' (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩))
    · rintro ⟨hcl, hni⟩
      refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
      · obtain ⟨y', hS', hy'⟩ := hcl ε hε
        exact ⟨y', ⟨by linarith [hy'.2], by linarith [hy'.1]⟩, hS'⟩
      · by_contra hnone; push Not at hnone
        apply hni
        refine ⟨ε, hε, fun y' hy' ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
        exact hnone y' ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hFr_fin : ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ Fr}.Finite := fun x ↦ by
    rw [hFr_eq x]
    have h1 := (OMinimalStructure.isDef_fiber_const hS x).isFiniteUnionOfPointsAndIntervals_fin_one
    have hset : {t : ℝ | ![t] ∈ {v : Fin 1 → ℝ | Fin.snoc x (v 0) ∈ S}} =
        {y : ℝ | Fin.snoc x y ∈ S} := by ext t; simp
    rw [hset] at h1
    exact h1.finite_frontier
  obtain ⟨B, hB⟩ := D.exists_encard_le_of_forall_finite hFr_def hFr_fin
  refine ⟨B + 1, fun x ↦ hasIntervalComplexityLe_of_frontier_encard_le ?_⟩
  rw [← hFr_eq x]
  exact hB x

/-- **Strong O-Minimality for Any Real Expansion Contained in an `OMinimalStructure`**:
every `Real.FunctionFamily` expanded by a `Real.OMinimalStructure` `D` is strongly o-minimal, so
every linearly ordered model elementarily equivalent to `(ℝ, F)` is o-minimal. -/
theorem isStronglyOMinimal_realExpansion_of_isExpansion {D : OMinimalStructure}
    {F : FunctionFamily} (hExp : D.IsExpansion F) :
    (realExpansion F).IsStronglyOMinimal ℝ := by
  rw [FirstOrder.Language.isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn]
  intro n φ
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
      invFun := Fin.lastCases (Sum.inr 0) Sum.inl
      left_inv := fun p ↦ by
        rcases p with i | j
        · simp
        · obtain rfl : j = 0 := Subsingleton.elim j 0; simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  let S : Set (Fin (n + 1) → ℝ) := {w | φ.Realize (w ∘ e)}
  have hS_def : D.IsDefinable S := by
    have hdef : (∅ : Set ℝ).Definable (realExpansion F) S :=
      Set.empty_definable_iff.mpr ⟨φ.relabel e, Set.ext fun w ↦ by
        simp only [S, mem_ofPred_eq, Formula.realize_relabel]⟩
    exact isDefinable_of_definable_realExpansion
      (fun hQF ↦ OMinimalStructure.isDefinable_of_isQFDefinableIn hExp hQF) hdef
  obtain ⟨K, hK⟩ := OMinimalStructure.exists_uniform_intervalComplexity hS_def
  refine ⟨K, fun a ↦ ?_⟩
  have heq : {y : ℝ | φ.Realize (Sum.elim a ![y])} = {y : ℝ | Fin.snoc a y ∈ S} := by
    ext y
    simp only [S, mem_ofPred_eq]
    refine Eq.to_iff (congrArg φ.Realize (funext fun p ↦ ?_))
    rcases p with i | j
    · simp [e]
    · obtain rfl : j = 0 := Subsingleton.elim j 0; simp [e]
  rw [heq]
  exact hK a

end Real
