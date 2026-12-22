module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodularity Ratio of Set Functions

Foundational theory of the submodularity ratio $\gamma_{U, k}(f)$ of a real-valued set function
`f : Finset E → ℝ`, its multiplicative contraction inequality, range and antitonicity laws, and
exact equivalence with submodularity for monotone set functions:

1. **Active pairs and submodularity ratio (`activeSubmodularPairs`, `submodularityRatio`)**:
   defined over disjoint pairs `(L, S)` with `L ⊆ U`, `S.card ≤ k`, `Disjoint L S`, and
   `contractSetFn f L S ≠ 0` (defaulting to `1` when no active pair exists).
2. **Multiplicative and monotonicity laws**: `Monotone.submodularityRatio_mul_contractSetFn_le`,
   `0 ≤ submodularityRatio f U k ≤ 1` for `1 ≤ k`, antitonicity in `U` and `k`, and exact
   characterization `isSubmodular_iff_one_le_submodularityRatio` for monotone set functions, paired
   with a `[Nontrivial]` fractional witness `submodularityRatio = 1 / 2` on `Fin 2`.

## Main declarations

* `activeSubmodularPairs`, `submodularityRatio`: active disjoint `(L, S)` pairs and the
  submodularity ratio $\gamma_{U, k}(f)$.
* `Monotone.submodularityRatio_mul_contractSetFn_le`, `Monotone.submodularityRatio_nonneg`,
  `submodularityRatio_le_one`, `submodularityRatio_anti_set`, `submodularityRatio_anti_card`.
* `TauCeti.IsSubmodular.one_le_submodularityRatio_of_monotone`,
  `isSubmodular_iff_one_le_submodularityRatio_two`, `isSubmodular_iff_one_le_submodularityRatio`.
* `exists_nontrivial_monotone_submodularityRatio_eq_half`.
-/

@[expose] public section

/-! ### Active disjoint pairs and the submodularity ratio -/

section SubmodularityRatioDefs
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Active disjoint subset pairs `(L, S)` for the submodularity ratio of `f` with respect to `U`
and cardinality cap `k`: pairs with `L ⊆ U`, `S.card ≤ k`, `Disjoint L S`, and nonzero joint
increment `contractSetFn f L S ≠ 0`. -/
noncomputable def activeSubmodularPairs (f : Finset E → ℝ) (U : Finset E) (k : ℕ) :
    Finset (Finset E × Finset E) :=
  {p ∈ U.powerset ×ˢ (Finset.univ : Finset E).powerset |
    p.2.card ≤ k ∧ Disjoint p.1 p.2 ∧ contractSetFn f p.1 p.2 ≠ 0}

theorem activeSubmodularPairs_def (f : Finset E → ℝ) (U : Finset E) (k : ℕ) :
    activeSubmodularPairs f U k =
      {p ∈ U.powerset ×ˢ (Finset.univ : Finset E).powerset |
        p.2.card ≤ k ∧ Disjoint p.1 p.2 ∧ contractSetFn f p.1 p.2 ≠ 0} := rfl

@[simp, grind =]
theorem mem_activeSubmodularPairs_iff {f : Finset E → ℝ} {U : Finset E} {k : ℕ}
    {p : Finset E × Finset E} :
    p ∈ activeSubmodularPairs f U k ↔
      p.1 ⊆ U ∧ p.2.card ≤ k ∧ Disjoint p.1 p.2 ∧ contractSetFn f p.1 p.2 ≠ 0 := by
  simp [activeSubmodularPairs]

/-- The submodularity ratio $\gamma_{U, k}(f)$ of a set function `f : Finset E → ℝ` with respect to
a subset `U` and cardinality parameter `k`: the minimum ratio
`(∑ x ∈ S, marginalReturn f x L) / contractSetFn f L S` over all active disjoint pairs `(L, S)`
with `L ⊆ U`, `S.card ≤ k`, and `contractSetFn f L S ≠ 0`, defaulting to `1` when no active pair
exists. -/
noncomputable def submodularityRatio (f : Finset E → ℝ) (U : Finset E) (k : ℕ) : ℝ :=
  if h : (activeSubmodularPairs f U k).Nonempty then
    (activeSubmodularPairs f U k).inf' h
      (fun p ↦ (∑ x ∈ p.2, marginalReturn f x p.1) / contractSetFn f p.1 p.2)
  else
    1

theorem submodularityRatio_def (f : Finset E → ℝ) (U : Finset E) (k : ℕ) :
    submodularityRatio f U k =
      if h : (activeSubmodularPairs f U k).Nonempty then
        (activeSubmodularPairs f U k).inf' h
          (fun p ↦ (∑ x ∈ p.2, marginalReturn f x p.1) / contractSetFn f p.1 p.2)
      else
        1 := rfl

/-- When `activeSubmodularPairs f U k` is empty, `submodularityRatio f U k = 1`. -/
theorem submodularityRatio_of_active_empty {f : Finset E → ℝ} {U : Finset E} {k : ℕ}
    (h : activeSubmodularPairs f U k = ∅) : submodularityRatio f U k = 1 := by
  simp [submodularityRatio, h]

/-- Any active pair `(L, S)` upper-bounds `submodularityRatio f U k` by its gain ratio. -/
theorem submodularityRatio_le_div_of_mem {f : Finset E → ℝ} {U L S : Finset E} {k : ℕ}
    (h : (L, S) ∈ activeSubmodularPairs f U k) :
    submodularityRatio f U k ≤
      (∑ x ∈ S, marginalReturn f x L) / contractSetFn f L S := by
  have hne : (activeSubmodularPairs f U k).Nonempty := ⟨(L, S), h⟩
  simp only [submodularityRatio_def, hne, ↓reduceDIte]
  exact Finset.inf'_le _ h

/-- When active pairs exist, `c ≤ γ_{U, k}(f)` iff `c` bounds every active pair's ratio. -/
theorem le_submodularityRatio_iff_of_nonempty {f : Finset E → ℝ} {U : Finset E} {k : ℕ}
    (hne : (activeSubmodularPairs f U k).Nonempty) {c : ℝ} :
    c ≤ submodularityRatio f U k ↔
      ∀ L S : Finset E, L ⊆ U → S.card ≤ k → Disjoint L S → contractSetFn f L S ≠ 0 →
        c ≤ (∑ x ∈ S, marginalReturn f x L) / contractSetFn f L S := by
  simp only [submodularityRatio_def, hne, ↓reduceDIte, Finset.le_inf'_iff]
  constructor
  · intro hc L S hLU hSk hLS hne0
    exact hc (L, S) (mem_activeSubmodularPairs_iff.mpr ⟨hLU, hSk, hLS, hne0⟩)
  · intro hc p hp
    rcases mem_activeSubmodularPairs_iff.mp hp with ⟨hLU, hSk, hLS, hne0⟩
    exact hc p.1 p.2 hLU hSk hLS hne0

/-- Any `c ≤ 1` bounding all nonzero-gain disjoint pairs `(L, S)` satisfies `c ≤ γ_{U, k}(f)`. -/
theorem le_submodularityRatio_of_le_one {f : Finset E → ℝ} {U : Finset E} {k : ℕ} {c : ℝ}
    (hc1 : c ≤ 1)
    (h : ∀ L S : Finset E, L ⊆ U → S.card ≤ k → Disjoint L S → contractSetFn f L S ≠ 0 →
      c ≤ (∑ x ∈ S, marginalReturn f x L) / contractSetFn f L S) :
    c ≤ submodularityRatio f U k := by
  by_cases hne : (activeSubmodularPairs f U k).Nonempty
  · exact (le_submodularityRatio_iff_of_nonempty hne).mpr h
  · simp only [submodularityRatio_def, hne, ↓reduceDIte]
    exact hc1

/-! ### Monotone bounds and characterization of submodularity -/

/-- For any monotone set function `f`, the multiplicative submodularity-ratio inequality
`submodularityRatio f U k * (f (S ∪ L) - f L) ≤ ∑ x ∈ S, (f (insert x L) - f L)` holds
unconditionally for all `L ⊆ U` and `S` disjoint from `L` with `S.card ≤ k`, including when
`f (S ∪ L) = f L`. -/
theorem Monotone.submodularityRatio_mul_contractSetFn_le {f : Finset E → ℝ} (hf : Monotone f)
    {U L S : Finset E} {k : ℕ} (hLU : L ⊆ U) (hSk : S.card ≤ k) (hLS : Disjoint L S) :
    submodularityRatio f U k * _root_.contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L := by
  have hnonneg : 0 ≤ _root_.contractSetFn f L S := by
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf Finset.subset_union_right)
  by_cases hzero : _root_.contractSetFn f L S = 0
  · rw [hzero, mul_zero]
    exact Finset.sum_nonneg fun x _ ↦ hf.marginalReturn_nonneg x L
  · have hpos : 0 < _root_.contractSetFn f L S := lt_of_le_of_ne hnonneg (Ne.symm hzero)
    have hmem : (L, S) ∈ activeSubmodularPairs f U k :=
      mem_activeSubmodularPairs_iff.mpr ⟨hLU, hSk, hLS, hzero⟩
    exact (le_div_iff₀ hpos).mp (submodularityRatio_le_div_of_mem hmem)

/-- The submodularity ratio of any monotone set function is nonnegative. -/
theorem Monotone.submodularityRatio_nonneg {f : Finset E → ℝ} (hf : Monotone f)
    (U : Finset E) (k : ℕ) : 0 ≤ submodularityRatio f U k := by
  refine le_submodularityRatio_of_le_one zero_le_one fun L S _ _ _ _ ↦ ?_
  refine div_nonneg (Finset.sum_nonneg fun x _ ↦ hf.marginalReturn_nonneg x L) ?_
  rw [contractSetFn_def]
  exact sub_nonneg.mpr (hf Finset.subset_union_right)

/-- For any set function `f` and `1 ≤ k`, the submodularity ratio is at most `1`. -/
theorem submodularityRatio_le_one (f : Finset E → ℝ) (U : Finset E) {k : ℕ} (hk : 1 ≤ k) :
    submodularityRatio f U k ≤ 1 := by
  by_cases hne : (activeSubmodularPairs f U k).Nonempty
  · obtain ⟨⟨L, S⟩, hmem⟩ := hne
    rcases mem_activeSubmodularPairs_iff.mp hmem with ⟨hLU, _, hLS, _⟩
    by_cases hex : ∃ x ∈ S, marginalReturn f x L ≠ 0
    · obtain ⟨x, hxS, hx0⟩ := hex
      have hcx : contractSetFn f L {x} = marginalReturn f x L := by
        rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
      have hx_mem : (L, ({x} : Finset E)) ∈ activeSubmodularPairs f U k := by
        refine mem_activeSubmodularPairs_iff.mpr ⟨hLU, ?_, ?_, ?_⟩
        · simpa using hk
        · exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hLS hxS)
        · rwa [hcx]
      have hle := submodularityRatio_le_div_of_mem hx_mem
      simpa [hcx, div_self hx0] using hle
    · push Not at hex
      have hsum : ∑ x ∈ S, marginalReturn f x L = 0 := Finset.sum_eq_zero hex
      have hle := submodularityRatio_le_div_of_mem hmem
      rw [hsum, zero_div] at hle
      exact hle.trans zero_le_one
  · simp [submodularityRatio_def, hne]

/-- Enlarging `U` can only decrease the submodularity ratio when `1 ≤ k`. -/
theorem submodularityRatio_anti_set (f : Finset E → ℝ) {U₁ U₂ : Finset E} {k : ℕ} (hk : 1 ≤ k)
    (hU : U₁ ⊆ U₂) :
    submodularityRatio f U₂ k ≤ submodularityRatio f U₁ k := by
  by_cases hne₁ : (activeSubmodularPairs f U₁ k).Nonempty
  · refine (le_submodularityRatio_iff_of_nonempty hne₁).mpr fun L S hLU₁ hSk hLS hne0 ↦ ?_
    exact submodularityRatio_le_div_of_mem
      (mem_activeSubmodularPairs_iff.mpr ⟨hLU₁.trans hU, hSk, hLS, hne0⟩)
  · have h1 : submodularityRatio f U₁ k = 1 := by simp [submodularityRatio_def, hne₁]
    rw [h1]
    exact submodularityRatio_le_one f U₂ hk

/-- Increasing `k` can only decrease the submodularity ratio when `1 ≤ k₁`. -/
theorem submodularityRatio_anti_card (f : Finset E → ℝ) (U : Finset E) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk : k₁ ≤ k₂) :
    submodularityRatio f U k₂ ≤ submodularityRatio f U k₁ := by
  by_cases hne₁ : (activeSubmodularPairs f U k₁).Nonempty
  · refine (le_submodularityRatio_iff_of_nonempty hne₁).mpr fun L S hLU hSk₁ hLS hne0 ↦ ?_
    exact submodularityRatio_le_div_of_mem
      (mem_activeSubmodularPairs_iff.mpr ⟨hLU, hSk₁.trans hk, hLS, hne0⟩)
  · have h1 : submodularityRatio f U k₁ = 1 := by simp [submodularityRatio_def, hne₁]
    rw [h1]
    exact submodularityRatio_le_one f U (hk₁.trans hk)

/-- Every monotone submodular set function has submodularity ratio at least `1` for all `U` and
`k`. -/
theorem TauCeti.IsSubmodular.one_le_submodularityRatio_of_monotone {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) (U : Finset E) (k : ℕ) :
    1 ≤ submodularityRatio f U k := by
  refine le_submodularityRatio_of_le_one le_rfl fun L S _ _ _ hne0 ↦ ?_
  have hpos : 0 < _root_.contractSetFn f L S := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf_mono Finset.subset_union_right)
  have hsub_sum : _root_.contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L := by
    have h1 := submodular_le_sum_singleton (contractSetFn_empty_right f L)
      (hf_sub.contractSetFn L) S
    refine h1.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
  exact (one_le_div hpos).mpr hsub_sum

/-- Every monotone submodular set function has submodularity ratio exactly `1` whenever `1 ≤ k`. -/
theorem Monotone.submodularityRatio_eq_one_of_isSubmodular {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) (U : Finset E) {k : ℕ}
    (hk : 1 ≤ k) : submodularityRatio f U k = 1 :=
  le_antisymm (submodularityRatio_le_one f U hk)
    (hf_sub.one_le_submodularityRatio_of_monotone hf_mono U k)

/-- A monotone set function `f : Finset E → ℝ` is submodular if and only if
`1 ≤ submodularityRatio f U 2` for every subset `U`. -/
theorem isSubmodular_iff_one_le_submodularityRatio_two {f : Finset E → ℝ} (hf : Monotone f) :
    TauCeti.IsSubmodular f ↔ ∀ U : Finset E, 1 ≤ submodularityRatio f U 2 := by
  refine ⟨fun hsub U ↦ hsub.one_le_submodularityRatio_of_monotone hf U 2, fun h ↦ ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  have hstep : ∀ (A : Finset E) (d e : E), d ∉ A → e ∉ insert d A →
      marginalReturn f e (insert d A) ≤ marginalReturn f e A := by
    intro A d e hdA he_ins
    have hed : e ≠ d := fun heq ↦ he_ins (by simp [heq])
    have heA : e ∉ A := fun hmem ↦ he_ins (Finset.mem_insert_of_mem hmem)
    have hdisj : Disjoint A ({d, e} : Finset E) := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨hdA, heA⟩
    have hcard : ({d, e} : Finset E).card ≤ 2 := Finset.card_le_two
    have hmul := hf.submodularityRatio_mul_contractSetFn_le (U := A) subset_rfl hcard hdisj
    have hnonneg : 0 ≤ contractSetFn f A {d, e} := by
      rw [contractSetFn_def]
      exact sub_nonneg.mpr (hf Finset.subset_union_right)
    have hle1 : 1 * contractSetFn f A {d, e} ≤
        submodularityRatio f A 2 * contractSetFn f A {d, e} :=
      mul_le_mul_of_nonneg_right (h A) hnonneg
    have hsum : ∑ x ∈ ({d, e} : Finset E), marginalReturn f x A =
        marginalReturn f d A + marginalReturn f e A := Finset.sum_pair hed.symm
    have hcon : contractSetFn f A {d, e} =
        marginalReturn f e (insert d A) + marginalReturn f d A := by
      have hunion : ({d, e} : Finset E) ∪ A = insert e (insert d A) := by
        ext x; simp [or_left_comm]
      rw [contractSetFn_def, hunion, marginalReturn_def, marginalReturn_def]
      ring
    linarith
  intro A B hAB e heB
  have hdiff : ∀ D : Finset E, Disjoint A D → e ∉ A ∪ D →
      marginalReturn f e (A ∪ D) ≤ marginalReturn f e A := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert d D' hdD ih =>
      intro hAD heAD
      rw [Finset.disjoint_insert_right] at hAD
      have hdAD' : d ∉ A ∪ D' := by simp [hAD.1, hdD]
      have he_ins : e ∉ insert d (A ∪ D') := by
        simpa [Finset.union_insert] using heAD
      calc
        marginalReturn f e (A ∪ insert d D') = marginalReturn f e (insert d (A ∪ D')) := by
          rw [Finset.union_insert]
        _ ≤ marginalReturn f e (A ∪ D') := hstep (A ∪ D') d e hdAD' he_ins
        _ ≤ marginalReturn f e A := ih hAD.2 (fun hm ↦ he_ins (Finset.mem_insert_of_mem hm))
  have hBA : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hBA]
  exact hdiff (B \ A) Finset.disjoint_sdiff (by rwa [hBA])

/-- **Submodularity Ratio Characterization** (repaired with `Monotone f`): a monotone set function
`f : Finset E → ℝ` is submodular if and only if `1 ≤ submodularityRatio f U k` for every `U` and
every `k ≥ 1`. -/
theorem isSubmodular_iff_one_le_submodularityRatio {f : Finset E → ℝ} (hf : Monotone f) :
    TauCeti.IsSubmodular f ↔ ∀ (U : Finset E) (k : ℕ), 1 ≤ k → 1 ≤ submodularityRatio f U k := by
  refine ⟨fun hsub U k _ ↦ hsub.one_le_submodularityRatio_of_monotone hf U k, fun h ↦ ?_⟩
  exact (isSubmodular_iff_one_le_submodularityRatio_two hf).mpr fun U ↦ h U 2 (by norm_num)


/-- Nontrivial monotone non-submodular witness on `Fin 2` (`f S = (S.card : ℝ) ^ 2`) having
strictly fractional submodularity ratio `submodularityRatio f ∅ 2 = 1 / 2`. -/
theorem exists_nontrivial_monotone_submodularityRatio_eq_half :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nontrivial E) (f : Finset E → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ ¬ TauCeti.IsSubmodular f ∧ submodularityRatio f ∅ 2 = 1 / 2 := by
  let sqFn : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, sqFn, by simp [sqFn], ?_, ?_, ?_⟩
  · intro A B hAB
    have hle : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    dsimp [sqFn]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · intro hsub
    have h := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hu : (({0} : Finset (Fin 2)) ⊔ ({1} : Finset (Fin 2))).card = 2 := by decide
    have hi : (({0} : Finset (Fin 2)) ⊓ ({1} : Finset (Fin 2))).card = 0 := by decide
    simp only [sqFn, hu, hi, Finset.card_singleton, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one] at h
    norm_num at h
  · apply le_antisymm
    · have hmem : ((∅ : Finset (Fin 2)), (Finset.univ : Finset (Fin 2))) ∈
          activeSubmodularPairs sqFn ∅ 2 := by
        refine mem_activeSubmodularPairs_iff.mpr ⟨subset_rfl, by decide,
          Finset.disjoint_empty_left _, ?_⟩
        simp [sqFn, contractSetFn_def]
      have h := submodularityRatio_le_div_of_mem hmem
      have hnum : ∑ x ∈ (Finset.univ : Finset (Fin 2)), marginalReturn sqFn x ∅ = 2 := by
        rw [Fin.sum_univ_two]
        simp [sqFn, marginalReturn_def]
        norm_num
      have hden : contractSetFn sqFn ∅ Finset.univ = 4 := by
        simp [sqFn, contractSetFn_def]
        norm_num
      rw [hnum, hden] at h
      linarith
    · refine le_submodularityRatio_of_le_one (by norm_num) fun L S hL _ _ hne0 ↦ ?_
      have hL0 : L = ∅ := Finset.subset_empty.mp hL
      subst hL0
      have hSne : S.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hS0; subst hS0; exact hne0 (by simp [sqFn])
      have hcard_le : S.card ≤ 2 := le_trans (Finset.card_le_univ S) (by decide)
      have hsum : ∑ x ∈ S, marginalReturn sqFn x ∅ = (S.card : ℝ) := by
        have hmr : ∀ x ∈ S, marginalReturn sqFn x ∅ = 1 := by
          intro x _; simp [sqFn, marginalReturn_def]
        rw [Finset.sum_congr rfl hmr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcon : contractSetFn sqFn ∅ S = (S.card : ℝ) ^ 2 := by
        simp [sqFn, contractSetFn_def]
      rw [hsum, hcon]
      have hcpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have hc2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
      rw [le_div_iff₀ (sq_pos_of_pos hcpos)]
      nlinarith

end SubmodularityRatioDefs

/-! ### Unified candidate-pool greedy optimization and recurrence bounds -/
