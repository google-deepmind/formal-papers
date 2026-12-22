module

public import PaperLib.Combinatorics.OrderPolytope.Marked
public import PaperLib.Order.Lattice.WithBotTop

import Mathlib.Tactic.Linarith

/-!
# Marked Saturated Chains, Chain-Count Recursion, and Marked Star Weights

Marked saturated chains $\rightsquigarrow q$ terminating at $q \in P \setminus A$ of a marked
poset $(P, A, \lambda)$: insertion and deletion along cover relations, nonemptiness and
cover-sequence enumeration on finite marked posets, cover recursion for `markedSatChainCount`,
marked star elements and star weights, specialization to `WithBotTop P₀`, and concrete witnesses.

## Main declarations

- `Order.IsMarkedSatChain`, `Order.isMarkedSatChain_def`, `Order.isMarkedSatChain_iff`,
  `Order.IsMarkedSatChain.lt`, `Order.IsMarkedSatChain.mem_self`,
  `Order.IsMarkedSatChain.nonempty`, `Order.IsMarkedSatChain.mem_bounds`,
  `Order.IsMarkedSatChain.isChain`, `Order.IsMarkedSatChain.mem_u₂`
- `Order.isMarkedSatChain_singleton_iff`, `Order.isMarkedSatChain_insert_of_covBy`,
  `Order.isMarkedSatChain_erase_max`, `Order.exists_isMarkedSatChain_of_isMarkedPoset`,
  `Order.IsMarkedSatChain.exists_covBy_seq`
- `Order.markedSatChainCount`, `Order.markedSatChainCount_def`,
  `Order.one_le_markedSatChainCount`, `Order.markedSatChainCount_eq_sum_covBy`,
  `Order.markedUpperCoverCount`, `Order.markedUpperCoverCount_def`,
  `Order.one_le_markedUpperCoverCount`
- `Order.IsMarkedStarElement`, `Order.isMarkedStarElement_def`, `Order.isMarkedStarElement_iff`,
  `Order.markedStarElements`, `Order.markedStarElements_def`, `Order.mem_markedStarElements`,
  `Order.markedStarWeight`, `Order.markedStarWeight_def`, `Order.markedStarWeight_pos_iff`,
  `Order.markedStarWeight_eq_zero_iff`
- `Order.isMarkedSatChain_withBotTop_iff`, `Order.markedSatChainCount_withBotTop`,
  `Order.markedUpperCoverCount_withBotTop`
- `Order.markedUpperCoverCount_le_one_of_linearOrder`,
  `Order.not_isMarkedStarElement_of_linearOrder`,
  `Order.markedStarElements_eq_empty_of_linearOrder`, `Order.markedStarElements_fin_five`,
  `Order.markedStarWeight_fin_five`, `Order.isMarkedStarElement_withBotTop_posetX_c`,
  `Order.markedStarWeight_withBotTop_posetX_c`, `Order.isMarkedStarElement_withBotTop_posetX_iff`

## References

* Ghislain Fourier, *On facet gaps of order and chain polytopes*, arXiv:2608.19989 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Marked saturated chains -/

section MarkedSatChain
variable (P : Type*) [PartialOrder P]

/-- A pair `(a, C)` of a marked anchor `a : A` and a finite subset `C ⊆ P \ A` is a **marked
saturated chain** ending at `q : {p : P // p ∉ A}` if `(a : P) < q.1`, `q ∈ C`, every `z ∈ C`
satisfies `(a : P) < z.1 ≤ q.1`, `C` is a chain, and every `y : P` strictly between `a` and `q`
comparable to all elements of `C` lies in `C`. -/
def IsMarkedSatChain (A : Set P) (q : {p : P // p ∉ A}) (a : A)
    (C : Finset {p : P // p ∉ A}) : Prop :=
  (a : P) < q.val ∧ q ∈ C ∧ (∀ z ∈ C, (a : P) < z.val ∧ z.val ≤ q.val) ∧
    IsChain (· ≤ ·) (C : Set {p : P // p ∉ A}) ∧
    ∀ y : P, (a : P) < y → y < q.val → (∀ z ∈ C, y ≤ z.val ∨ z.val ≤ y) → ∃ z ∈ C, z.val = y

/-- Definitional unfolding of `Order.IsMarkedSatChain`. -/
theorem isMarkedSatChain_def (A : Set P) (q : {p : P // p ∉ A}) (a : A)
    (C : Finset {p : P // p ∉ A}) :
    IsMarkedSatChain P A q a C =
      ((a : P) < q.val ∧ q ∈ C ∧ (∀ z ∈ C, (a : P) < z.val ∧ z.val ≤ q.val) ∧
      IsChain (· ≤ ·) (C : Set {p : P // p ∉ A}) ∧
      ∀ y : P, (a : P) < y → y < q.val → (∀ z ∈ C, y ≤ z.val ∨ z.val ≤ y) →
        ∃ z ∈ C, z.val = y) := by
  rfl
variable {P}
@[simp, grind =] lemma isMarkedSatChain_iff {A : Set P} {q : {p : P // p ∉ A}} {a : A}
    {C : Finset {p : P // p ∉ A}} :
    IsMarkedSatChain P A q a C ↔
      (a : P) < q.val ∧ q ∈ C ∧ (∀ z ∈ C, (a : P) < z.val ∧ z.val ≤ q.val) ∧
      IsChain (· ≤ ·) (C : Set {p : P // p ∉ A}) ∧
      ∀ y : P, (a : P) < y → y < q.val → (∀ z ∈ C, y ≤ z.val ∨ z.val ≤ y) →
        ∃ z ∈ C, z.val = y := by
  rfl

namespace IsMarkedSatChain
variable {A : Set P} {q : {p : P // p ∉ A}} {a : A} {C : Finset {p : P // p ∉ A}}
/-- The anchor `a` of a marked saturated chain `(a, C)` ending at `q` lies strictly below `q`. -/
theorem lt (h : IsMarkedSatChain P A q a C) : (a : P) < q.val := h.1

/-- The terminal point `q` of a marked saturated chain `(a, C)` belongs to `C`. -/
theorem mem_self (h : IsMarkedSatChain P A q a C) : q ∈ C := h.2.1

/-- The underlying finset `C` of a marked saturated chain is nonempty. -/
theorem nonempty (h : IsMarkedSatChain P A q a C) : C.Nonempty := ⟨q, h.mem_self⟩

/-- Every `z ∈ C` in `(a, C)` ending at `q` satisfies `(a : P) < z.1 ≤ q.1`. -/
theorem mem_bounds (h : IsMarkedSatChain P A q a C) {z : {p : P // p ∉ A}} (hz : z ∈ C) :
    (a : P) < z.val ∧ z.val ≤ q.val := h.2.2.1 z hz

/-- The underlying finset `C` of a marked saturated chain is a chain. -/
theorem isChain (h : IsMarkedSatChain P A q a C) :
    IsChain (· ≤ ·) (C : Set {p : P // p ∉ A}) := h.2.2.2.1

/-- Under an admissible decomposition `(U₁, U₂)`, if `q.1 ∈ U₂` then `C ⊆ U₂`. -/
theorem mem_u₂ (h : IsMarkedSatChain P A q a C) {U₁ U₂ : Set P}
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (hq : q.val ∈ U₂) :
    ∀ z ∈ C, z.val ∈ U₂ := fun z hz ↦ hadm.2.2 z.property hq (h.mem_bounds hz).2
end IsMarkedSatChain

private lemma exists_max_of_chain_finset {Q : Type*} [PartialOrder Q] {K : Finset Q}
    (hK : IsChain (· ≤ ·) (K : Set Q)) (hKne : K.Nonempty) : ∃ m ∈ K, ∀ r ∈ K, r ≤ m := by
  obtain ⟨m, hmK, hmmax⟩ := K.exists_maximal hKne
  refine ⟨m, hmK, fun r hr ↦ ?_⟩
  by_cases hrm : r = m; exacts [hrm ▸ le_rfl, (hK hr hmK hrm).elim id (hmmax hr)]

/-- A singleton `{q}` forms a marked saturated chain with anchor `a : A` iff `(a : P) ⋖ q.1`. -/
theorem isMarkedSatChain_singleton_iff {A : Set P} {q : {p : P // p ∉ A}} {a : A} :
    IsMarkedSatChain P A q a {q} ↔ (a : P) ⋖ q.val := by
  refine ⟨fun h ↦ ⟨h.lt, fun y hay hyq ↦ ?_⟩, fun haq ↦ ?_⟩
  · obtain ⟨z, hz, hzy⟩ := h.2.2.2.2 y hay hyq fun z hz ↦ by
      rw [Finset.mem_singleton.mp hz]; exact Or.inl hyq.le
    exact hyq.ne ((Finset.mem_singleton.mp hz) ▸ hzy.symm)
  · refine ⟨haq.lt, Finset.mem_singleton_self q, fun z hz ↦ ?_, by simp, fun y hay hyq _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hz]; exact ⟨haq.lt, le_rfl⟩
    · exact False.elim (haq.2 hay hyq)

/-- Extending a marked saturated chain `(a, C')` ending at `s` along `s.1 ⋖ q.1` yields a
marked saturated chain `(a, insert q C')` ending at `q`. -/
theorem isMarkedSatChain_insert_of_covBy [DecidableEq P] {A : Set P}
    {s q : {p : P // p ∉ A}} {a : A} {C' : Finset {p : P // p ∉ A}}
    (hsq : s.val ⋖ q.val) (hC' : IsMarkedSatChain P A s a C') :
    IsMarkedSatChain P A q a (insert q C') := by
  refine ⟨hC'.lt.trans hsq.lt, Finset.mem_insert_self q C', fun z hz ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz'
    exacts [⟨hC'.lt.trans hsq.lt, le_rfl⟩,
      ⟨(hC'.mem_bounds hz').1, (hC'.mem_bounds hz').2.trans hsq.le⟩]
  · rw [Finset.coe_insert]
    exact hC'.isChain.insert fun z hz _ ↦ Or.inr ((hC'.mem_bounds hz).2.trans hsq.le)
  · intro y hay hyq hcomp
    rcases hcomp s (Finset.mem_insert_of_mem hC'.mem_self) with hys | hsy
    · rcases eq_or_lt_of_le hys with rfl | hlt
      · exact ⟨s, Finset.mem_insert_of_mem hC'.mem_self, rfl⟩
      · obtain ⟨z, hz, hzy⟩ := hC'.2.2.2.2 y hay hlt fun z hz' ↦
          hcomp z (Finset.mem_insert_of_mem hz')
        exact ⟨z, Finset.mem_insert_of_mem hz, hzy⟩
    · rcases eq_or_lt_of_le hsy with rfl | hlt
      exacts [⟨s, Finset.mem_insert_of_mem hC'.mem_self, rfl⟩, False.elim (hsq.2 hlt hyq)]

/-- Deleting `q` from a non-singleton marked saturated chain `(a, C)` leaves a nonempty chain
with maximum `s` satisfying `s.1 ⋖ q.1` and `IsMarkedSatChain P A s a (C.erase q)`. -/
theorem isMarkedSatChain_erase_max [DecidableEq P] {A : Set P} {q : {p : P // p ∉ A}}
    {a : A} {C : Finset {p : P // p ∉ A}}
    (hC : IsMarkedSatChain P A q a C) (hne : C ≠ {q}) :
    (C.erase q).Nonempty ∧
      ∃ s ∈ C.erase q, (∀ z ∈ C.erase q, z ≤ s) ∧ s.val ⋖ q.val ∧
        IsMarkedSatChain P A s a (C.erase q) := by
  have hne' : (C.erase q).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; rw [← Finset.insert_erase hC.mem_self, hemp]; rfl
  have hchain' : IsChain (· ≤ ·) ((C.erase q : Finset {p : P // p ∉ A}) : Set _) :=
    hC.isChain.mono (Finset.erase_subset q C)
  obtain ⟨s, hsE, hle_s⟩ := exists_max_of_chain_finset hchain' hne'
  have hsC : s ∈ C := Finset.mem_of_mem_erase hsE
  have hsq_lt : s.val < q.val := lt_of_le_of_ne (hC.mem_bounds hsC).2 fun heq ↦
    Finset.ne_of_mem_erase hsE (Subtype.ext heq)
  have hsq : s.val ⋖ q.val := ⟨hsq_lt, fun y hsy hyq ↦ by
    obtain ⟨z, hzC, hzy⟩ := hC.2.2.2.2 y ((hC.mem_bounds hsC).1.trans hsy) hyq fun z hz ↦ by
      by_cases hzq : z = q
      exacts [Or.inl (hzq ▸ hyq.le),
        Or.inr (le_trans (hle_s z (Finset.mem_erase.mpr ⟨hzq, hz⟩) : z.val ≤ s.val) hsy.le)]
    exact hsy.not_ge (hzy ▸ hle_s z (Finset.mem_erase.mpr
      ⟨fun h ↦ hyq.ne (hzy.symm.trans (congrArg Subtype.val h)), hzC⟩))⟩
  refine ⟨hne', s, hsE, hle_s, hsq, (hC.mem_bounds hsC).1, hsE, fun z hz ↦
    ⟨(hC.mem_bounds (Finset.mem_of_mem_erase hz)).1, hle_s z hz⟩, hchain', fun y hay hys hy ↦ ?_⟩
  obtain ⟨z, hzC, hzy⟩ := hC.2.2.2.2 y hay (hys.trans hsq_lt) fun z hz ↦ by
    by_cases hzq : z = q
    exacts [Or.inl (hzq ▸ (hys.trans hsq_lt).le), hy z (Finset.mem_erase.mpr ⟨hzq, hz⟩)]
  exact ⟨z, Finset.mem_erase.mpr ⟨fun h ↦ (hys.trans hsq_lt).ne
    (hzy.symm.trans (congrArg Subtype.val h)), hzC⟩, hzy⟩

/-- Every unmarked element of a finite marked poset admits at least one marked saturated chain. -/
theorem exists_isMarkedSatChain_of_isMarkedPoset [Finite P] {A : Set P} {lam : A → ℝ}
    (hmark : IsMarkedPoset P A lam) (q : {p : P // p ∉ A}) :
    ∃ a C, IsMarkedSatChain P A q a C := by
  classical
  refine WellFoundedLT.induction
    (motive := fun u : {p : P // p ∉ A} ↦ ∃ a C, IsMarkedSatChain P A u a C) q fun u ih ↦ ?_
  have hlt_ne : {p : P | p < u.val}.Nonempty := by
    by_contra hemp; exact u.property (hmark.1 u.val fun z hzu ↦ (eq_or_lt_of_le hzu).elim
      (fun h ↦ le_of_eq h.symm) fun hlt ↦ False.elim (hemp ⟨z, hlt⟩))
  obtain ⟨s, hs⟩ := (Finite.to_wellFoundedGT (α := P)).exists_maximal {p : P | p < u.val} hlt_ne
  have hcov : s ⋖ u.val := ⟨hs.prop, fun w hsw hwu ↦ hsw.not_ge (hs.le_of_ge hwu hsw.le)⟩
  by_cases hsA : s ∈ A
  · exact ⟨⟨s, hsA⟩, {u}, isMarkedSatChain_singleton_iff.mpr hcov⟩
  · obtain ⟨a, C', hC'⟩ := ih ⟨s, hsA⟩ hcov.lt
    exact ⟨a, insert u C', isMarkedSatChain_insert_of_covBy hcov hC'⟩

/-- Every marked saturated chain `(a, C)` ending at `q` can be enumerated as a strictly
increasing covering sequence `a = z 0 ⋖ z 1 ⋖ ... ⋖ z (m + 1) = q` whose elements beyond `0`
biject with `C`. -/
theorem IsMarkedSatChain.exists_covBy_seq {A : Set P} {q : {p : P // p ∉ A}} {a : A}
    {C : Finset {p : P // p ∉ A}} (h : IsMarkedSatChain P A q a C) :
    ∃ (m : ℕ) (z : Fin (m + 2) → P), z 0 = a.val ∧ z (Fin.last (m + 1)) = q.val ∧
      (∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) ∧
      (∀ i : Fin (m + 1), ∃ u ∈ C, u.val = z i.succ) ∧
      (∀ u ∈ C, ∃ i : Fin (m + 1), z i.succ = u.val) := by
  classical
  suffices ∀ n : ℕ, ∀ {s : {p : P // p ∉ A}} {K : Finset {p : P // p ∉ A}},
      K.card = n → IsMarkedSatChain P A s a K →
      ∃ (m : ℕ) (z : Fin (m + 2) → P), z 0 = a.val ∧ z (Fin.last (m + 1)) = s.val ∧
        (∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) ∧
        (∀ i : Fin (m + 1), ∃ u ∈ K, u.val = z i.succ) ∧
        (∀ u ∈ K, ∃ i : Fin (m + 1), z i.succ = u.val) from this C.card rfl h
  intro n; induction n with
  | zero =>
    intro s K hn hK; rw [Finset.card_eq_zero.mp hn] at hK
    exact False.elim (Finset.notMem_empty s hK.mem_self)
  | succ n ih =>
    intro s K hn hK; by_cases hsing : K = {s}
    · subst hsing
      refine ⟨0, fun i : Fin 2 ↦ if i = 0 then a.val else s.val, rfl, rfl, ?_, ?_, ?_⟩
      · intro i; fin_cases i; exact isMarkedSatChain_singleton_iff.mp hK
      · intro i; fin_cases i; exact ⟨s, Finset.mem_singleton_self s, rfl⟩
      · intro u hu; rw [Finset.mem_singleton.mp hu]; exact ⟨0, rfl⟩
    · obtain ⟨_, t, _, _, hts, hKt⟩ := isMarkedSatChain_erase_max hK hsing
      have hcard : (K.erase s).card = n := by rw [Finset.card_erase_of_mem hK.mem_self, hn]; rfl
      obtain ⟨m', z', hz0, hzlast, hcov, hmemK, hKmem⟩ := ih hcard hKt
      let z : Fin (m' + 3) → P := Fin.snoc (α := fun _ ↦ P) z' s.val
      have hzc : ∀ j : Fin (m' + 2), z j.castSucc = z' j :=
        Fin.snoc_castSucc (α := fun _ ↦ P) s.val z'
      have hzl : z (Fin.last (m' + 2)) = s.val := Fin.snoc_last (α := fun _ ↦ P) s.val z'
      have hsl : (Fin.last (m' + 1)).succ = Fin.last (m' + 2) := rfl
      have hsc : ∀ j : Fin (m' + 1), j.castSucc.succ = j.succ.castSucc := fun _ ↦ rfl
      refine ⟨m' + 1, z, ?_, hzl, ?_, ?_, ?_⟩
      · rw [show (0 : Fin (m' + 3)) = (0 : Fin (m' + 2)).castSucc from rfl, hzc, hz0]
      · exact Fin.lastCases (by rw [hsl, hzl, hzc, hzlast]; exact hts)
          fun j ↦ by rw [hsc, hzc, hzc]; exact hcov j
      · refine Fin.lastCases ⟨s, hK.mem_self, by rw [hsl, hzl]⟩ fun j ↦ ?_
        obtain ⟨u, huE, huEq⟩ := hmemK j
        exact ⟨u, Finset.mem_of_mem_erase huE, by rw [hsc, hzc]; exact huEq⟩
      · intro u hu; by_cases hus : u = s
        · exact ⟨Fin.last (m' + 1), by rw [hsl, hzl, hus]⟩
        · obtain ⟨j, hj⟩ := hKmem u (Finset.mem_erase.mpr ⟨hus, hu⟩)
          exact ⟨j.castSucc, by rw [hsc, hzc]; exact hj⟩

end MarkedSatChain

/-! ### Chain counts, cover recursion, marked star elements, and weights -/

section MarkedStarWeights
variable (P : Type*) [PartialOrder P]

/-- The number `markedSatChainCount P A q` of marked saturated chains terminating at `q`. -/
noncomputable def markedSatChainCount (A : Set P) (q : {p : P // p ∉ A}) : ℕ :=
  Nat.card {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2}

/-- Definitional unfolding of `Order.markedSatChainCount`. -/
theorem markedSatChainCount_def (A : Set P) (q : {p : P // p ∉ A}) :
    markedSatChainCount P A q =
      Nat.card {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2} := by
  rfl

/-- Every unmarked element of a finite marked poset has at least one marked saturated chain. -/
theorem one_le_markedSatChainCount [Finite P] {A : Set P} {lam : A → ℝ}
    (hmark : IsMarkedPoset P A lam) (q : {p : P // p ∉ A}) : 1 ≤ markedSatChainCount P A q := by
  obtain ⟨a, C, hC⟩ := exists_isMarkedSatChain_of_isMarkedPoset hmark q
  have : Nonempty {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2} :=
    ⟨⟨(a, C), hC⟩⟩
  exact Nat.card_pos

private lemma satChain_fiber_heq {Q : Type*} [PartialOrder Q] {A : Set Q} {q : {p : Q // p ∉ A}}
    {s₁ s₂ : {s : {p : Q // p ∉ A} // s.val ⋖ q.val}} (hs : s₁ = s₂) {a : A}
    {C₁ C₂ : Finset {p : Q // p ∉ A}} (hC : C₁ = C₂)
    {h₁ : IsMarkedSatChain Q A s₁.val a C₁} {h₂ : IsMarkedSatChain Q A s₂.val a C₂} :
    (⟨⟨a, C₁⟩, h₁⟩ :
      {ac : A × Finset {p : Q // p ∉ A} // IsMarkedSatChain Q A s₁.val ac.1 ac.2}) ≍
    (⟨⟨a, C₂⟩, h₂⟩ :
      {ac : A × Finset {p : Q // p ∉ A} // IsMarkedSatChain Q A s₂.val ac.1 ac.2}) := by
  subst hs hC; rfl

/-- Cover recursion for `Order.markedSatChainCount`: the number of marked saturated chains ending
at `q` equals the number of marked lower covers of `q` plus the sum of `markedSatChainCount`
over all unmarked lower covers of `q`. -/
theorem markedSatChainCount_eq_sum_covBy [Finite P] (A : Set P) (q : {p : P // p ∉ A}) :
    markedSatChainCount P A q = Nat.card {a : A // (a : P) ⋖ q.val} +
      ∑ᶠ s : {s : {p : P // p ∉ A} // s.val ⋖ q.val}, markedSatChainCount P A s := by
  classical
  let LHS := {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2}
  let Base := {a : A // (a : P) ⋖ q.val}
  let Cov := {s : {p : P // p ∉ A} // s.val ⋖ q.val}
  let Fiber (s : Cov) :=
    {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A s.val ac.1 ac.2}
  have he : Nonempty (LHS ≃ Base ⊕ Sigma Fiber) := ⟨{
    toFun := fun ⟨⟨a, C⟩, hC⟩ ↦
      if hsing : C = {q} then Sum.inl ⟨a, isMarkedSatChain_singleton_iff.mp (hsing ▸ hC)⟩
      else let hmax := (isMarkedSatChain_erase_max hC hsing).2
        Sum.inr ⟨⟨hmax.choose, hmax.choose_spec.2.2.1⟩, ⟨⟨a, C.erase q⟩, hmax.choose_spec.2.2.2⟩⟩
    invFun := fun
      | Sum.inl ⟨a, haq⟩ => ⟨⟨a, {q}⟩, isMarkedSatChain_singleton_iff.mpr haq⟩
      | Sum.inr ⟨⟨_, hsq⟩, ⟨⟨a, C'⟩, hC'⟩⟩ =>
          ⟨⟨a, insert q C'⟩, isMarkedSatChain_insert_of_covBy hsq hC'⟩
    left_inv := fun ⟨⟨a, C⟩, hC⟩ ↦ by
      by_cases hsing : C = {q} <;> simp only [hsing, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl (Finset.insert_erase hC.mem_self))
    right_inv := fun y ↦ by
      rcases y with ⟨a, haq⟩ | ⟨⟨s, hsq⟩, ⟨⟨a, C'⟩, hC'⟩⟩
      · simp
      · have hne : insert q C' ≠ {q} := fun h ↦ hsq.lt.ne (congrArg Subtype.val
          (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_of_mem hC'.mem_self)))
        have herase : (insert q C').erase q = C' :=
          Finset.erase_insert fun hq ↦ hsq.lt.not_ge (hC'.mem_bounds hq).2
        dsimp only; rw [dite_eq_right hne]
        let hmax := (isMarkedSatChain_erase_max
          (isMarkedSatChain_insert_of_covBy hsq hC') hne).2
        have hs_mem : hmax.choose ∈ C' :=
          (Finset.ext_iff.mp herase hmax.choose).mp hmax.choose_spec.1
        have hs_max : s ≤ hmax.choose :=
          hmax.choose_spec.2.1 s ((Finset.ext_iff.mp herase s).mpr hC'.mem_self)
        have hs_sub : (⟨hmax.choose, hmax.choose_spec.2.2.1⟩ : Cov) = ⟨s, hsq⟩ :=
          Subtype.ext (le_antisymm (hC'.mem_bounds hs_mem).2 hs_max)
        exact congrArg Sum.inr (Sigma.ext hs_sub (satChain_fiber_heq hs_sub herase)) }⟩
  obtain ⟨e⟩ := he
  have hCovFin : Fintype Cov := Fintype.ofFinite Cov
  have hFiberFin : ∀ s : Cov, Finite (Fiber s) := fun _ ↦ inferInstance
  rw [markedSatChainCount_def, Nat.card_congr e, Nat.card_sum, Nat.card_sigma,
    ← finsum_eq_sum_of_fintype]; rfl

/-- The number `markedUpperCoverCount P q` of upper covers `r : P` with `q.1 ⋖ r`. -/
noncomputable def markedUpperCoverCount {A : Set P} (q : {p : P // p ∉ A}) : ℕ :=
  Nat.card {r : P // q.val ⋖ r}

/-- Definitional unfolding of `Order.markedUpperCoverCount`. -/
theorem markedUpperCoverCount_def {A : Set P} (q : {p : P // p ∉ A}) :
    markedUpperCoverCount P q = Nat.card {r : P // q.val ⋖ r} := by rfl

/-- Every unmarked element of a finite marked poset has at least one upper cover. -/
theorem one_le_markedUpperCoverCount [Finite P] {A : Set P} {lam : A → ℝ}
    (hmark : IsMarkedPoset P A lam) (q : {p : P // p ∉ A}) : 1 ≤ markedUpperCoverCount P q := by
  have hgt_ne : {r : P | q.val < r}.Nonempty := by
    by_contra hemp; exact q.property (hmark.2.1 q.val fun z hqz ↦ (eq_or_lt_of_le hqz).elim
      (fun h ↦ le_of_eq h.symm) fun hlt ↦ False.elim (hemp ⟨z, hlt⟩))
  obtain ⟨r, hr⟩ := (Finite.to_wellFoundedLT (α := P)).exists_minimal {r : P | q.val < r} hgt_ne
  have : Nonempty {r : P // q.val ⋖ r} :=
    ⟨⟨r, hr.prop, fun _ hqw hwr ↦ hwr.not_ge (hr.le_of_le hqw hwr.le)⟩⟩
  exact Nat.card_pos

/-- An unmarked element `q : {p : P // p ∉ A}` is a **marked star element** if it admits at
least two marked saturated chains and at least two upper covers. -/
def IsMarkedStarElement (A : Set P) (q : {p : P // p ∉ A}) : Prop :=
  2 ≤ markedSatChainCount P A q ∧ 2 ≤ markedUpperCoverCount P q

/-- Definitional unfolding of `Order.IsMarkedStarElement`. -/
theorem isMarkedStarElement_def (A : Set P) (q : {p : P // p ∉ A}) :
    IsMarkedStarElement P A q =
      (2 ≤ markedSatChainCount P A q ∧ 2 ≤ markedUpperCoverCount P q) := by rfl

variable {P} in
@[simp, grind =] lemma isMarkedStarElement_iff {A : Set P} {q : {p : P // p ∉ A}} :
    IsMarkedStarElement P A q ↔
      2 ≤ markedSatChainCount P A q ∧ 2 ≤ markedUpperCoverCount P q := by rfl

/-- The finset of marked star elements of `(P, A)` when `{p : P // p ∉ A}` is finite. -/
noncomputable def markedStarElements (A : Set P) [Fintype {p : P // p ∉ A}] :
    Finset {p : P // p ∉ A} :=
  @Finset.filter _ (fun q ↦ IsMarkedStarElement P A q) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Order.markedStarElements`. -/
theorem markedStarElements_def (A : Set P) [Fintype {p : P // p ∉ A}] :
    markedStarElements P A = @Finset.filter {p : P // p ∉ A} (fun q ↦ IsMarkedStarElement P A q)
      (Classical.decPred _) Finset.univ := by rfl

variable {P} in
@[simp, grind =] lemma mem_markedStarElements {A : Set P} [Fintype {p : P // p ∉ A}]
    {q : {p : P // p ∉ A}} : q ∈ markedStarElements P A ↔ IsMarkedStarElement P A q := by
  classical
  simp [markedStarElements]

/-- The **marked star weight** `(markedSatChainCount P A q - 1) * (markedUpperCoverCount P q - 1)`
associated with an unmarked element `q : {p : P // p ∉ A}`. -/
noncomputable def markedStarWeight (A : Set P) (q : {p : P // p ∉ A}) : ℕ :=
  (markedSatChainCount P A q - 1) * (markedUpperCoverCount P q - 1)

/-- Definitional unfolding of `Order.markedStarWeight`. -/
theorem markedStarWeight_def (A : Set P) (q : {p : P // p ∉ A}) : markedStarWeight P A q =
    (markedSatChainCount P A q - 1) * (markedUpperCoverCount P q - 1) := by rfl
variable {P}
/-- The marked star weight at `q` is positive if and only if `q` is a marked star element. -/
theorem markedStarWeight_pos_iff {A : Set P} {q : {p : P // p ∉ A}} :
    0 < markedStarWeight P A q ↔ IsMarkedStarElement P A q := by
  rw [markedStarWeight_def, isMarkedStarElement_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Nat.mul_pos (by omega) (by omega)⟩
  have h1 : markedSatChainCount P A q - 1 ≠ 0 := fun h0 ↦ by simp [h0] at h
  have h2 : markedUpperCoverCount P q - 1 ≠ 0 := fun h0 ↦ by simp [h0] at h
  omega

/-- The marked star weight at `q` vanishes if and only if `q` is not a marked star element. -/
theorem markedStarWeight_eq_zero_iff {A : Set P} {q : {p : P // p ∉ A}} :
    markedStarWeight P A q = 0 ↔ ¬ IsMarkedStarElement P A q := by
  rw [← markedStarWeight_pos_iff]; omega

end MarkedStarWeights

/-! ### Bounded-extension specialization on `WithBotTop P₀` -/

section WithBotTopSpecialization

private lemma mem_icc_bot_of_isMaxChain {Q : Type*} [PartialOrder Q] [OrderBot Q] {u : Q}
    {K : Set (Set.Icc (⊥ : Q) u)} (hK : IsMaxChain (· ≤ ·) K) :
    (⟨⊥, bot_le, bot_le⟩ : Set.Icc (⊥ : Q) u) ∈ K := by
  have hch : IsChain (· ≤ ·) (insert (⟨⊥, bot_le, bot_le⟩ : Set.Icc (⊥ : Q) u) K) :=
    hK.1.insert fun x _ _ ↦ Or.inl (show (⊥ : Q) ≤ x.val from x.property.1)
  rw [hK.2 hch (Set.subset_insert _ _)]; exact Set.mem_insert _ _

private lemma mem_icc_top_of_isMaxChain {Q : Type*} [PartialOrder Q] [OrderBot Q] {u : Q}
    {K : Set (Set.Icc (⊥ : Q) u)} (hK : IsMaxChain (· ≤ ·) K) :
    (⟨u, bot_le, le_rfl⟩ : Set.Icc (⊥ : Q) u) ∈ K := by
  have hch : IsChain (· ≤ ·) (insert (⟨u, bot_le, le_rfl⟩ : Set.Icc (⊥ : Q) u) K) :=
    hK.1.insert fun x _ _ ↦ Or.inr (show x.val ≤ u from x.property.2)
  rw [hK.2 hch (Set.subset_insert _ _)]; exact Set.mem_insert _ _

/-- Characterization of marked saturated chains on `(WithBotTop P₀, {⊥, ⊤})`: `a` must be `⊥`,
every element of `C` is at most `q.1`, and `C ∪ {⊥}` is a maximal chain in
`Set.Icc (⊥ : WithBotTop P₀) q.1`. -/
theorem isMarkedSatChain_withBotTop_iff (P₀ : Type*) [PartialOrder P₀]
    {q : {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀}} {a : withBotTopMarkedSet P₀}
    {C : Finset {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀}} :
    IsMarkedSatChain (WithBotTop P₀) (withBotTopMarkedSet P₀) q a C ↔
      a.val = ⊥ ∧ (∀ z ∈ C, z.val ≤ q.val) ∧ IsMaxChain (· ≤ ·)
        ({x : Set.Icc (⊥ : WithBotTop P₀) q.val | x.val = ⊥ ∨ ∃ z ∈ C, z.val = x.val} :
          Set (Set.Icc (⊥ : WithBotTop P₀) q.val)) := by
  let I := Set.Icc (⊥ : WithBotTop P₀) q.val
  let S : Set I := {x | x.val = ⊥ ∨ ∃ z ∈ C, z.val = x.val}
  have mem_ne_bot : ∀ z : {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀}, z.val ≠ ⊥ :=
    fun z hz ↦ z.property (mem_withBotTopMarkedSet.mpr (Or.inl hz))
  refine ⟨fun h ↦ ?_, fun ⟨ha, hCle, hmax⟩ ↦ ?_⟩
  · have ha_bot : a.val = ⊥ := (mem_withBotTopMarkedSet.mp a.property).elim id fun htop ↦
      False.elim ((htop ▸ h.lt).not_ge le_top)
    have hS_chain : IsChain (· ≤ ·) S := by
      rintro x (hxbot | ⟨zx, hzx, hzxEq⟩) y (hybot | ⟨zy, hzy, hzyEq⟩) hne
      exacts [Or.inl (show x.val ≤ y.val from hxbot.symm ▸ y.property.1),
        Or.inl (show x.val ≤ y.val from hxbot.symm ▸ y.property.1),
        Or.inr (show y.val ≤ x.val from hybot.symm ▸ x.property.1),
        (h.isChain hzx hzy fun hxy ↦ hne (Subtype.ext
          (hzxEq.symm.trans ((congrArg Subtype.val hxy).trans hzyEq)))).imp
          (fun hle ↦ show x.val ≤ y.val from hzxEq ▸ hzyEq ▸ hle)
          (fun hle ↦ show y.val ≤ x.val from hzxEq ▸ hzyEq ▸ hle)]
    refine ⟨ha_bot, fun z hz ↦ (h.mem_bounds hz).2, hS_chain, fun T hT hST ↦
      Set.Subset.antisymm hST fun ⟨y, hy⟩ hyT ↦ ?_⟩
    by_cases hybot : y = ⊥; · exact Or.inl hybot
    by_cases hyq : y = q.val; · exact Or.inr ⟨q, h.mem_self, hyq.symm⟩
    obtain ⟨z, hzC, hzy⟩ := h.2.2.2.2 y (ha_bot ▸ bot_lt_iff_ne_bot.mpr hybot)
      (lt_of_le_of_ne hy.2 hyq) fun z hz ↦ by
        let z' : I := ⟨z.val, bot_le, (h.mem_bounds hz).2⟩
        by_cases hzeq : (⟨y, hy⟩ : I) = z'
        exacts [Or.inl (congrArg Subtype.val hzeq).le, hT hyT (hST (Or.inr ⟨z, hz, rfl⟩)) hzeq]
    exact Or.inr ⟨z, hzC, hzy⟩
  · have hqC : q ∈ C := (mem_icc_top_of_isMaxChain hmax).elim
      (fun h ↦ False.elim (mem_ne_bot q h))
      fun ⟨z, hzC, hzq⟩ ↦ (Subtype.ext hzq) ▸ hzC
    refine ⟨ha ▸ bot_lt_iff_ne_bot.mpr (mem_ne_bot q), hqC,
      fun z hz ↦ ⟨ha ▸ bot_lt_iff_ne_bot.mpr (mem_ne_bot z), hCle z hz⟩,
      fun z₁ hz₁ z₂ hz₂ hne ↦ hmax.1 (Or.inr ⟨z₁, hz₁, rfl⟩ :
        (⟨z₁.val, bot_le, hCle z₁ hz₁⟩ : I) ∈ S) (Or.inr ⟨z₂, hz₂, rfl⟩ :
        (⟨z₂.val, bot_le, hCle z₂ hz₂⟩ : I) ∈ S) fun h ↦
        hne (Subtype.ext (congrArg (fun x : I ↦ x.val) h)), fun y hay hyq hycomp ↦ ?_⟩
    let y' : I := ⟨y, bot_le, hyq.le⟩
    have hch : IsChain (· ≤ ·) (insert y' S) := hmax.1.insert fun x hx _ ↦ by
      change y ≤ x.val ∨ x.val ≤ y
      rcases hx with hxbot | ⟨z, hzC, hzx⟩
      exacts [Or.inr (by rw [hxbot]; exact bot_le), by rw [← hzx]; exact hycomp z hzC]
    have hyS : y' ∈ S := by
      have hEq := hmax.2 hch (Set.subset_insert _ _); dsimp only [S]; rw [hEq]
      exact Set.mem_insert _ _
    exact hyS.elim (fun hybot ↦ False.elim ((ha ▸ hay).ne' hybot)) id

/-- On `(WithBotTop P₀, {⊥, ⊤})`, the number of marked saturated chains ending at `p : P₀` equals
the number of maximal chains in `Set.Icc (⊥ : WithBotTop P₀) (p : WithBotTop P₀)`. -/
theorem markedSatChainCount_withBotTop (P₀ : Type*) [PartialOrder P₀] (p : P₀) :
    markedSatChainCount (WithBotTop P₀) (withBotTopMarkedSet P₀)
        ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩ =
      Nat.card {C : Finset (Set.Icc (⊥ : WithBotTop P₀) (p : WithBotTop P₀)) //
        IsMaxChain (· ≤ ·) (C : Set (Set.Icc (⊥ : WithBotTop P₀) (p : WithBotTop P₀)))} := by
  classical
  let U := {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀}
  let q : U := ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩
  let I := Set.Icc (⊥ : WithBotTop P₀) (p : WithBotTop P₀)
  let toI (z : U) : I :=
    if hz : z.val ≤ (p : WithBotTop P₀) then ⟨z.val, bot_le, hz⟩ else ⟨⊥, bot_le, bot_le⟩
  let fromI (x : I) : U := if hx : x.val ∈ withBotTopMarkedSet P₀ then q else ⟨x.val, hx⟩
  have toI_eq : ∀ {z : U}, z.val ≤ (p : WithBotTop P₀) → (toI z).val = z.val := fun hz ↦
    congrArg Subtype.val (dite_eq_left hz)
  have fromI_eq : ∀ {x : I}, x.val ≠ ⊥ → (fromI x).val = x.val := fun {x} hxbot ↦
    congrArg Subtype.val (dite_eq_right fun hx ↦
      (mem_withBotTopMarkedSet.mp hx).elim hxbot fun htop ↦
        WithBotTop.not_top_le_coe p (htop ▸ x.property.2))
  have he : Nonempty ({ac : withBotTopMarkedSet P₀ × Finset U //
      IsMarkedSatChain (WithBotTop P₀) (withBotTopMarkedSet P₀) q ac.1 ac.2} ≃
      {K : Finset I // IsMaxChain (· ≤ ·) (K : Set I)}) := ⟨{
    toFun := fun ⟨⟨a, C⟩, hC⟩ ↦
      let hiff := (isMarkedSatChain_withBotTop_iff P₀).mp hC
      let K : Finset I := insert ⟨⊥, bot_le, bot_le⟩ (C.image toI)
      have hKS : (K : Set I) = {x : I | x.val = ⊥ ∨ ∃ z ∈ C, z.val = x.val} := by
        ext x
        simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | ⟨z, hzC, rfl⟩)
          exacts [Or.inl rfl, Or.inr ⟨z, hzC, (toI_eq (hiff.2.1 z hzC)).symm⟩]
        · rintro (hxbot | ⟨z, hzC, hzx⟩)
          exacts [Or.inl (Subtype.ext hxbot),
            Or.inr ⟨z, hzC, Subtype.ext ((toI_eq (hiff.2.1 z hzC)).trans hzx)⟩]
      ⟨K, hKS ▸ hiff.2.2⟩
    invFun := fun ⟨K, hKmax⟩ ↦
      let C : Finset U := (K.filter fun x : I ↦ x.val ≠ ⊥).image fromI
      have hSK : ({x : I | x.val = ⊥ ∨ ∃ z ∈ C, z.val = x.val} : Set I) = (K : Set I) := by
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, C, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (hxbot | ⟨z, ⟨y, ⟨hyK, hyne⟩, rfl⟩, hzx⟩)
          · exact (Subtype.ext hxbot : x = ⟨⊥, bot_le, bot_le⟩) ▸ mem_icc_bot_of_isMaxChain hKmax
          · exact (Subtype.ext ((fromI_eq hyne).symm.trans hzx) : y = x) ▸ hyK
        · intro hxK; by_cases hxbot : x.val = ⊥
          exacts [Or.inl hxbot, Or.inr ⟨fromI x, ⟨x, ⟨hxK, hxbot⟩, rfl⟩, fromI_eq hxbot⟩]
      have hCle : ∀ z ∈ C, z.val ≤ q.val := by
        rintro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [fromI_eq (Finset.mem_filter.mp hx).2]; exact x.property.2
      ⟨(⟨⊥, bot_mem_withBotTopMarkedSet P₀⟩, C),
        (isMarkedSatChain_withBotTop_iff P₀).mpr ⟨rfl, hCle, hSK ▸ hKmax⟩⟩
    left_inv := fun ⟨⟨a, C⟩, hC⟩ ↦ by
      have hiff := (isMarkedSatChain_withBotTop_iff P₀).mp hC
      refine Subtype.ext (Prod.ext (Subtype.ext hiff.1.symm) (Finset.ext fun z ↦ ?_))
      have hzbot : z.val ≠ ⊥ := fun h ↦ z.property (mem_withBotTopMarkedSet.mpr (Or.inl h))
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨x, ⟨rfl | ⟨w, hwC, rfl⟩, hxne⟩, hxz⟩
        · exact False.elim (hxne rfl)
        · have hwx : (toI w).val ≠ ⊥ := (toI_eq (hiff.2.1 w hwC)).symm ▸ fun h ↦
            w.property (mem_withBotTopMarkedSet.mpr (Or.inl h))
          exact (Subtype.ext (by rw [← hxz, fromI_eq hwx, toI_eq (hiff.2.1 w hwC)]) : z = w) ▸ hwC
      · intro hzC
        have hzx : (toI z).val ≠ ⊥ := (toI_eq (hiff.2.1 z hzC)).symm ▸ hzbot
        exact ⟨toI z, ⟨Or.inr ⟨z, hzC, rfl⟩, hzx⟩,
          Subtype.ext ((fromI_eq hzx).trans (toI_eq (hiff.2.1 z hzC)))⟩
    right_inv := fun ⟨K, hKmax⟩ ↦ by
      refine Subtype.ext (Finset.coe_inj.mp ?_); ext x
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun hxK ↦ if hxbot : x.val = ⊥ then Or.inl (Subtype.ext hxbot)
        else Or.inr ⟨fromI x, ⟨x, ⟨hxK, hxbot⟩, rfl⟩, Subtype.ext ((toI_eq
          ((fromI_eq hxbot).symm ▸ x.property.2)).trans (fromI_eq hxbot))⟩⟩
      rintro (rfl | ⟨z, ⟨y, ⟨hyK, hyne⟩, rfl⟩, hzx⟩)
      · exact Finset.mem_coe.mp (mem_icc_bot_of_isMaxChain hKmax)
      · exact (Subtype.ext (by
          rw [← hzx, toI_eq ((fromI_eq hyne).symm ▸ y.property.2), fromI_eq hyne]) : y = x) ▸ hyK }⟩
  obtain ⟨e⟩ := he
  exact (markedSatChainCount_def (WithBotTop P₀) (withBotTopMarkedSet P₀) q).trans
    (Nat.card_congr e)

/-- On `(WithBotTop P₀, {⊥, ⊤})`, the upper cover count at `p : P₀` equals the number of covers
of `(p : WithBotTop P₀)` in `WithBotTop P₀`. -/
theorem markedUpperCoverCount_withBotTop (P₀ : Type*) [PartialOrder P₀] (p : P₀) :
    markedUpperCoverCount (WithBotTop P₀)
        ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩ =
      Nat.card {x : WithBotTop P₀ // (p : WithBotTop P₀) ⋖ x} := by rfl

end WithBotTopSpecialization

/-! ### Concrete negative and positive marked star witnesses -/

section ConcreteWitnesses

private lemma nat_card_le_one_of_subsingleton {α : Type*} [Subsingleton α] : Nat.card α ≤ 1 := by
  by_cases h : Nonempty α
  · exact Nat.card_unique.le
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))]; exact zero_le_one

/-- In any linear order, every unmarked element has at most one upper cover. -/
theorem markedUpperCoverCount_le_one_of_linearOrder (P : Type*) [LinearOrder P]
    {A : Set P} (q : {p : P // p ∉ A}) : markedUpperCoverCount P q ≤ 1 := by
  have : Subsingleton {r : P // q.val ⋖ r} := ⟨fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ Subtype.ext <|
    (le_total r₁ r₂).elim
      (fun h ↦ (eq_or_lt_of_le h).elim id fun hlt ↦ False.elim (hr₂.2 hr₁.lt hlt))
      (fun h ↦ (eq_or_lt_of_le h).elim Eq.symm fun hlt ↦ False.elim (hr₁.2 hr₂.lt hlt))⟩
  rw [markedUpperCoverCount_def]; exact nat_card_le_one_of_subsingleton

/-- A linear order has no marked star elements. -/
theorem not_isMarkedStarElement_of_linearOrder (P : Type*) [LinearOrder P]
    {A : Set P} (q : {p : P // p ∉ A}) : ¬ IsMarkedStarElement P A q := fun h ↦ by
  have := markedUpperCoverCount_le_one_of_linearOrder P q; have := h.2; omega

/-- Every linear order has an empty finset of marked star elements. -/
theorem markedStarElements_eq_empty_of_linearOrder (P : Type*) [LinearOrder P]
    (A : Set P) [Fintype {p : P // p ∉ A}] : markedStarElements P A = ∅ := by
  ext q; simp only [mem_markedStarElements, Finset.notMem_empty, iff_false]
  exact not_isMarkedStarElement_of_linearOrder P q

/-- Negative witness on `Fin 5`: `finFiveInteriorMarkedSet` has no marked star elements. -/
theorem markedStarElements_fin_five :
    @markedStarElements (Fin 5) _ finFiveInteriorMarkedSet (Fintype.ofFinite _) = ∅ :=
  @markedStarElements_eq_empty_of_linearOrder (Fin 5) _ finFiveInteriorMarkedSet
    (Fintype.ofFinite _)

/-- Negative witness on `Fin 5`: every unmarked element of `(Fin 5, {0, 2, 4})` has zero marked
star weight. -/
theorem markedStarWeight_fin_five (q : {p : Fin 5 // p ∉ finFiveInteriorMarkedSet}) :
    markedStarWeight (Fin 5) finFiveInteriorMarkedSet q = 0 :=
  markedStarWeight_eq_zero_iff.mpr (not_isMarkedStarElement_of_linearOrder (Fin 5) q)

private lemma posetX_c_covBy_of_lt {w : PosetX} (hcw : PosetX.c < w) :
    (PosetX.c : WithBotTop PosetX) ⋖ (w : WithBotTop PosetX) :=
  ⟨WithBotTop.coe_lt_coe.mpr hcw, fun z hcz hzw ↦ by
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨u, rfl⟩
    · exact absurd hcz not_lt_bot
    · exact absurd hzw not_top_lt
    · rw [WithBotTop.coe_lt_coe] at hcz hzw
      cases w <;> cases u <;> exact absurd (And.intro hcw (And.intro hcz hzw)) (by decide)⟩

private lemma posetX_upperCoverCount_c :
    markedUpperCoverCount (WithBotTop PosetX)
      ⟨(PosetX.c : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet PosetX.c⟩ = 2 := by
  rw [markedUpperCoverCount_withBotTop]
  let e : {x : WithBotTop PosetX // (PosetX.c : WithBotTop PosetX) ⋖ x} ≃ Bool :=
    { toFun := fun ⟨x, _⟩ ↦ decide (x = (PosetX.g : WithBotTop PosetX))
      invFun := fun b ↦
        if b then ⟨(PosetX.g : WithBotTop PosetX), posetX_c_covBy_of_lt (by decide)⟩
        else ⟨(PosetX.h : WithBotTop PosetX), posetX_c_covBy_of_lt (by decide)⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe x with rfl | rfl | ⟨w, rfl⟩
        · exact False.elim (not_lt_bot hx.lt)
        · exact False.elim (hx.2 (posetX_c_covBy_of_lt (by decide)).lt
            (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top PosetX.g)))
        · cases w <;> first
            | exact False.elim (absurd (WithBotTop.coe_lt_coe.mp hx.lt) (by decide))
            | simp [WithBotTop.coe_inj]
      right_inv := fun b ↦ by cases b <;> simp [WithBotTop.coe_inj] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma posetX_satChainCount_c :
    markedSatChainCount (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
      ⟨(PosetX.c : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet PosetX.c⟩ = 2 := by
  classical
  rw [markedSatChainCount_withBotTop]
  let I := Set.Icc (⊥ : WithBotTop PosetX) (PosetX.c : WithBotTop PosetX)
  let xBot : I := ⟨⊥, bot_le, bot_le⟩
  let xA : I := ⟨(PosetX.a : WithBotTop PosetX), bot_le, WithBotTop.coe_le_coe.mpr (by decide)⟩
  let xB : I := ⟨(PosetX.b : WithBotTop PosetX), bot_le, WithBotTop.coe_le_coe.mpr (by decide)⟩
  let xC : I := ⟨(PosetX.c : WithBotTop PosetX), bot_le, le_rfl⟩
  have hI_cases : ∀ x : I, x = xBot ∨ x = xA ∨ x = xB ∨ x = xC := fun x ↦ by
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe x.val with h | h | ⟨w, hw⟩
    · exact Or.inl (Subtype.ext h)
    · exact False.elim (WithBotTop.not_top_le_coe PosetX.c (h ▸ x.property.2))
    · have hwc : w ≤ PosetX.c := WithBotTop.coe_le_coe.mp (hw ▸ x.property.2)
      cases w
      exacts [Or.inr (Or.inl (Subtype.ext hw)), Or.inr (Or.inr (Or.inl (Subtype.ext hw))),
        Or.inr (Or.inr (Or.inr (Subtype.ext hw))),
        False.elim (absurd hwc (by decide)), False.elim (absurd hwc (by decide))]
  have hAB : ¬ (xA ≤ xB ∨ xB ≤ xA) := by
    rintro (h | h) <;> exact absurd (WithBotTop.coe_le_coe.mp h) (by decide)
  have hA_ne_B : xA ≠ xB := fun h ↦
    absurd (WithBotTop.coe_injective (congrArg (fun x : I ↦ x.val) h)) (by decide)
  let Ka : Finset I := {xBot, xA, xC}; let Kb : Finset I := {xBot, xB, xC}
  have mk_max : ∀ {M O : I}, (∀ x, x = xBot ∨ x = M ∨ x = O ∨ x = xC) →
      xBot ≤ M → M ≤ xC → O ≠ M → ¬ (M ≤ O ∨ O ≤ M) →
      IsMaxChain (· ≤ ·) (({xBot, M, xC} : Finset I) : Set I) := fun hI' hbm hmc hne hnc ↦ by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    refine ⟨fun u hu v hv huv ↦ ?_, fun T hT hsub ↦ Set.Subset.antisymm hsub fun x hxT ↦ ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      exacts [absurd rfl huv, Or.inl hbm, Or.inl (hbm.trans hmc), Or.inr hbm, absurd rfl huv,
        Or.inl hmc, Or.inr (hbm.trans hmc), Or.inr hmc, absurd rfl huv]
    · rcases hI' x with rfl | rfl | rfl | rfl
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
        False.elim (hnc (hT (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          hxT hne.symm)),
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  have hI_swap : ∀ x : I, x = xBot ∨ x = xB ∨ x = xA ∨ x = xC := fun x ↦ by
    rcases hI_cases x with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]
  have hKa_max : IsMaxChain (· ≤ ·) (Ka : Set I) := mk_max hI_cases
    (show (⊥ : WithBotTop PosetX) ≤ PosetX.a from bot_le)
    (WithBotTop.coe_le_coe.mpr (by decide)) hA_ne_B.symm hAB
  have hKb_max : IsMaxChain (· ≤ ·) (Kb : Set I) := mk_max hI_swap
    (show (⊥ : WithBotTop PosetX) ≤ PosetX.b from bot_le)
    (WithBotTop.coe_le_coe.mpr (by decide)) hA_ne_B (fun h ↦ hAB (Or.symm h))
  have hclass : ∀ K : Finset I, IsMaxChain (· ≤ ·) (K : Set I) → K = Ka ∨ K = Kb := by
    intro K hKmax
    have hbotK : xBot ∈ K := Finset.mem_coe.mp (mem_icc_bot_of_isMaxChain hKmax)
    have hcK : xC ∈ K := Finset.mem_coe.mp (mem_icc_top_of_isMaxChain hKmax)
    have hnot_both : ¬ (xA ∈ K ∧ xB ∈ K) := fun ⟨hA, hB⟩ ↦ hAB (hKmax.1 hA hB hA_ne_B)
    have hcases : xA ∈ K ∨ xB ∈ K := by
      by_contra hn; push Not at hn
      have hch : IsChain (· ≤ ·) (insert xA (K : Set I)) := hKmax.1.insert fun x hx _ ↦ by
        rcases hI_cases x with rfl | rfl | rfl | rfl
        exacts [Or.inr (bot_le : (⊥ : WithBotTop PosetX) ≤ xA.val), False.elim (hn.1 hx),
          False.elim (hn.2 hx), Or.inl (WithBotTop.coe_le_coe.mpr (by decide))]
      exact hn.1 <| by
        rw [← Finset.mem_coe, hKmax.2 hch (Set.subset_insert _ _)]
        exact Set.mem_insert _ _
    have h_eq : ∀ {M O : I}, M ∈ K → O ∉ K →
        (∀ x : I, x = xBot ∨ x = M ∨ x = O ∨ x = xC) → K = {xBot, M, xC} := by
      intro M O hM hO hI'; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ (hI' x).elim Or.inl
          (·.elim (Or.inr ∘ Or.inl) (·.elim (fun h ↦ absurd (h ▸ hx) hO) (Or.inr ∘ Or.inr))),
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    rcases hcases with hA | hB
    · exact Or.inl (h_eq hA (fun hB ↦ hnot_both ⟨hA, hB⟩) hI_cases)
    · exact Or.inr (h_eq hB (fun hA ↦ hnot_both ⟨hA, hB⟩) hI_swap)
  have hxA_not_Kb : xA ∉ Kb := by
    simp only [Kb, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, hA_ne_B, ?_⟩ <;> intro h <;>
      exact absurd (congrArg (fun x : I ↦ x.val) h) (by decide)
  let e : {K : Finset I // IsMaxChain (· ≤ ·) (K : Set I)} ≃ Bool :=
    { toFun := fun K ↦ decide (xA ∈ K.val)
      invFun := fun b ↦ if b then ⟨Ka, hKa_max⟩ else ⟨Kb, hKb_max⟩
      left_inv := fun ⟨K, hKmax⟩ ↦ Subtype.ext <| by
        rcases hclass K hKmax with rfl | rfl <;> simp [Ka, hxA_not_Kb]
      right_inv := fun b ↦ by cases b <;> simp [Ka, hxA_not_Kb] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Positive witness on `WithBotTop PosetX`: `PosetX.c` is a marked star element. -/
theorem isMarkedStarElement_withBotTop_posetX_c :
    IsMarkedStarElement (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
      ⟨(PosetX.c : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet PosetX.c⟩ :=
  ⟨by rw [posetX_satChainCount_c], by rw [posetX_upperCoverCount_c]⟩

/-- Positive witness on `WithBotTop PosetX`: `PosetX.c` has marked star weight `1`. -/
theorem markedStarWeight_withBotTop_posetX_c :
    markedStarWeight (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
      ⟨(PosetX.c : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet PosetX.c⟩ = 1 := by
  rw [markedStarWeight_def, posetX_satChainCount_c, posetX_upperCoverCount_c]

private lemma posetX_not_star_min (p : PosetX) (hp : ∀ w : PosetX, w ≤ p → w = p) :
    ¬ IsMarkedStarElement (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
      ⟨(p : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet p⟩ := fun hq ↦ by
  let I := Set.Icc (⊥ : WithBotTop PosetX) (p : WithBotTop PosetX)
  have : Subsingleton {C : Finset I // IsMaxChain (· ≤ ·) (C : Set I)} :=
    ⟨fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ Subtype.ext <| Finset.ext fun x ↦ by
      have hall : ∀ C : Finset I, IsMaxChain (· ≤ ·) (C : Set I) → ∀ y : I, y ∈ C :=
        fun C hC y ↦ by
          rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe y.val with hy | hy | ⟨w, hy⟩
          · exact (Subtype.ext hy : y = ⟨⊥, bot_le, bot_le⟩) ▸
              Finset.mem_coe.mp (mem_icc_bot_of_isMaxChain hC)
          · exact False.elim (WithBotTop.not_top_le_coe p (hy ▸ y.property.2))
          · have hwp : w = p := hp w (WithBotTop.coe_le_coe.mp (hy ▸ y.property.2))
            exact (Subtype.ext (hy.trans (congrArg WithBotTop.coe hwp)) :
                y = ⟨(p : WithBotTop PosetX), bot_le, le_rfl⟩) ▸
              Finset.mem_coe.mp (mem_icc_top_of_isMaxChain hC)
      exact ⟨fun _ ↦ hall C₂ h₂ x, fun _ ↦ hall C₁ h₁ x⟩⟩
  have hle1 : markedSatChainCount (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
      ⟨(p : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet p⟩ ≤ 1 :=
    (markedSatChainCount_withBotTop PosetX p).symm ▸ nat_card_le_one_of_subsingleton
  have := hq.1; omega

private lemma posetX_not_star_max (p : PosetX) (hp : ∀ w : PosetX, ¬ p < w) :
    ¬ IsMarkedStarElement (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
      ⟨(p : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet p⟩ := fun hq ↦ by
  have : Subsingleton {x : WithBotTop PosetX // (p : WithBotTop PosetX) ⋖ x} :=
    ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext <| by
      have htop : ∀ x : WithBotTop PosetX, (p : WithBotTop PosetX) ⋖ x → x = ⊤ :=
        fun x hx ↦ by
          rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe x with rfl | rfl | ⟨w, rfl⟩
          · exact False.elim (not_lt_bot hx.lt)
          · rfl
          · exact False.elim (hp w (WithBotTop.coe_lt_coe.mp hx.lt))
      exact (htop x₁ hx₁).trans (htop x₂ hx₂).symm⟩
  have hle1 : markedUpperCoverCount (WithBotTop PosetX)
      ⟨(p : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet p⟩ ≤ 1 :=
    (markedUpperCoverCount_withBotTop PosetX p).symm ▸ nat_card_le_one_of_subsingleton
  have := hq.2; omega

/-- Classification of marked star elements on `WithBotTop PosetX`: `PosetX.c` is the unique
marked star element. -/
theorem isMarkedStarElement_withBotTop_posetX_iff
    (q : {z : WithBotTop PosetX // z ∉ withBotTopMarkedSet PosetX}) :
    IsMarkedStarElement (WithBotTop PosetX) (withBotTopMarkedSet PosetX) q ↔
      q.val = (PosetX.c : WithBotTop PosetX) := by
  refine ⟨fun hq ↦ ?_, fun hqc ↦ ?_⟩
  · rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe q.val with h | h | ⟨p, hp⟩
    · exact False.elim (q.property (mem_withBotTopMarkedSet.mpr (Or.inl h)))
    · exact False.elim (q.property (mem_withBotTopMarkedSet.mpr (Or.inr h)))
    · have hq' : IsMarkedStarElement (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
          ⟨(p : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet p⟩ :=
        (show q = ⟨_, _⟩ from Subtype.ext hp) ▸ hq
      cases p with
      | c => exact hp
      | a | b => exact False.elim (posetX_not_star_min _
          (fun w hw ↦ by cases w <;> first | rfl | exact absurd hw (by decide)) hq')
      | g | h => exact False.elim (posetX_not_star_max _
          (fun w hw ↦ by cases w <;> exact absurd hw (by decide)) hq')
  · exact (show q = ⟨(PosetX.c : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet PosetX.c⟩
      from Subtype.ext hqc) ▸ isMarkedStarElement_withBotTop_posetX_c

end ConcreteWitnesses

end Order
