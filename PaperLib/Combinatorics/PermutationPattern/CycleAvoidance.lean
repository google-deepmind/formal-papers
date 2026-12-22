module

public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.GroupTheory.Sequenceable.ZModPerm
public import Mathlib.GroupTheory.Perm.Fin

import TauCeti.GroupTheory.Perm.Partition

/-!
# Cycle Permutations and Cycle-Form Pattern Avoidance

Foundational theory of full-cycle permutations on `Fin n` (`Equiv.Perm.fullCycles`) built on the
canonical `Equiv.Perm.IsFullCycle` predicate from `PaperLib.GroupTheory.Sequenceable.ZModPerm`,
cycle forms and their conjugacy relation to `finRotate` (`Equiv.Perm.cycleFormPerm`,
`Equiv.Perm.standardCycleForm`, `Equiv.Perm.fullCyclesEquivPermZero`,
`Equiv.Perm.card_fullCycles`), explicit 4-index characterizations of `perm1324` and `perm2431` on
`PatternPerm` and `Equiv.Perm (Fin n)`, and Archer–Borsh–Bridges–Graves–Jeske's pattern avoidance
classes for one-line and standard / all cycle forms (`Equiv.Perm.IsCycleAvoidingStd`,
`Equiv.Perm.IsCycleAvoidingAll`, `Equiv.Perm.cyclicAvoidsFinset`).

## Main declarations

- **Canonical patterns `perm1324` and `perm2431`**: `PatternPerm.perm1324`,
  `PatternPerm.size_perm1324`, `PatternPerm.val_perm_perm1324`,
  `PatternPerm.revComplement_perm1324`, `PatternPerm.inv_perm1324`, `PatternPerm.inv_perm2431`,
  `PatternPerm.perm1324_le_iff`, `PatternPerm.avoids_perm1324_iff`, `PatternPerm.perm2431_le_iff`,
  `PatternPerm.avoids_perm2431_iff`, `Equiv.Perm.containsPattern_perm1324_iff`,
  `Equiv.Perm.avoidsPattern_perm1324_iff`, `Equiv.Perm.containsPattern_perm2431_iff`, and
  `Equiv.Perm.avoidsPattern_perm2431_iff`.
- **Full-cycle bridges and enumeration**: `Equiv.Perm.isFullCycle_conj_iff`,
  `Equiv.Perm.isFullCycle_inv_iff`,
  `Equiv.Perm.two_le_card_and_isFullCycle_iff_isCycle_and_forall_ne`,
  `Equiv.Perm.two_le_card_and_isFullCycle_iff_cycleType_eq_singleton`,
  `Equiv.Perm.instDecidablePredIsFullCycle`, `Equiv.Perm.isFullCycle_finRotate`,
  `Equiv.Perm.fullCycles`, `Equiv.Perm.fullCycles_def`, `Equiv.Perm.mem_fullCycles`,
  `Equiv.Perm.fullCycles_zero`, `Equiv.Perm.fullCycles_one`, and
  `Equiv.Perm.finRotate_mem_fullCycles`.
- **Cycle-form representations and conjugacy**: `Equiv.Perm.cycleFormPerm`,
  `Equiv.Perm.cycleFormPerm_apply`, `Equiv.Perm.cycleFormPerm_mul_finRotate`,
  `Equiv.Perm.cycleFormPerm_conj_finRotate`, `Equiv.Perm.standardCycleForm`,
  `Equiv.Perm.standardCycleForm_apply`, `Equiv.Perm.standardCycleForm_zero`,
  `Equiv.Perm.standardCycleForm_conj_finRotate`, `Equiv.Perm.cycleFormPerm_apply_standardCycleForm`,
  `Equiv.Perm.mul_finRotate_pow_apply`, `Equiv.Perm.fullCyclesEquivPermZero`,
  `Equiv.Perm.fullCyclesEquivPerm`, and `Equiv.Perm.card_fullCycles`.
- **Cycle-form pattern avoidance**: `Equiv.Perm.IsCycleAvoidingStd`,
  `Equiv.Perm.isCycleAvoidingStd_def`, `Equiv.Perm.IsCycleAvoidingAll`,
  `Equiv.Perm.isCycleAvoidingAll_def`, `Equiv.Perm.isCycleAvoidingAll_iff_forall_shift`,
  `Equiv.Perm.cyclicAvoidsFinset`, `Equiv.Perm.cyclicAvoidsFinset_def`,
  `Equiv.Perm.mem_cyclicAvoidsFinset`, `Equiv.Perm.cyclicAvoidsFinset_zero`,
  `Equiv.Perm.cyclicAvoidsFinset_one`, `Equiv.Perm.card_cyclicAvoidsFinset_le_factorial`, and
  concrete separation witnesses on `Fin 3`, `Fin 4`, and `Fin 5`.

## References

* Junyao Pan, *On a conjecture about pattern avoidance of cycle permutations*, arXiv:2409.17482
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

namespace PatternPerm

section Pattern1324And2431

/-- The length-4 pattern `1324` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def perm1324 : PatternPerm := ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1324 : perm1324.size = 4 := rfl

/-- Entry values of the pattern `perm1324`. -/
theorem val_perm_perm1324 (i : Fin 4) :
    (perm1324.perm i).val = ([0, 2, 1, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

@[simp, grind =] theorem revComplement_perm1324 : perm1324.revComplement = perm1324 := by decide

@[simp, grind =] theorem inv_perm1324 : perm1324.inv = perm1324 := by decide

@[simp, grind =] theorem inv_perm2431 : perm2431.inv = perm4132 := by decide

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
      π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
      π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ π.perm (pos4 i j k l (p.symm x))) :=
        (strictMono_fin4_iff _).mpr
          ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩⟩
      simpa only [OrderEmbedding.coe_ofStrictMono, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p u) (b := p v)

/-- `1324` is contained in `π` iff there exist `i < j < k < l` with
`π(i) < π(k) < π(j) < π(l)`. -/
theorem perm1324_le_iff (π : PatternPerm) :
    perm1324 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm l :=
  le_iff_quad size_perm1324 0 2 1 3 rfl rfl rfl rfl

theorem avoids_perm1324_iff (π : PatternPerm) :
    π.Avoids perm1324 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm l) :=
  (avoids_iff.trans (perm1324_le_iff π).not).trans not_exists_quad

/-- `2431` is contained in `π` iff there exist `i < j < k < l` with
`π(l) < π(i) < π(k) < π(j)`. -/
theorem perm2431_le_iff (π : PatternPerm) :
    perm2431 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm l < π.perm i ∧ π.perm i < π.perm k ∧ π.perm k < π.perm j :=
  le_iff_quad size_perm2431 3 0 2 1 rfl rfl rfl rfl

theorem avoids_perm2431_iff (π : PatternPerm) :
    π.Avoids perm2431 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm l < π.perm i ∧ π.perm i < π.perm k ∧ π.perm k < π.perm j) :=
  (avoids_iff.trans (perm2431_le_iff π).not).trans not_exists_quad

end Pattern1324And2431

end PatternPerm

namespace Equiv.Perm

section Pattern1324And2431Equiv

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

/-- `ω : Perm (Fin n)` contains `1324` iff there exist `i < j < k < l` with
`ω i < ω k < ω j < ω l`. -/
theorem containsPattern_perm1324_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm1324 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω k ∧ ω k < ω j ∧ ω j < ω l :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm1324_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `1324` iff no quadruple `i < j < k < l` satisfies
`ω i < ω k < ω j < ω l`. -/
theorem avoidsPattern_perm1324_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm1324 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω k ∧ ω k < ω j ∧ ω j < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1324_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `2431` iff there exist `i < j < k < l` with
`ω l < ω i < ω k < ω j`. -/
theorem containsPattern_perm2431_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm2431 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω i ∧ ω i < ω k ∧ ω k < ω j :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm2431_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `2431` iff no quadruple `i < j < k < l` satisfies
`ω l < ω i < ω k < ω j`. -/
theorem avoidsPattern_perm2431_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm2431 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω i ∧ ω i < ω k ∧ ω k < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2431_iff ω).not.trans not_exists_quad)

end Pattern1324And2431Equiv

section FullCycles

section FintypeFullCycles

variable {α : Type*} [Fintype α]

/-- Conjugating preserves `Equiv.Perm.IsFullCycle`. -/
theorem isFullCycle_conj_iff (g π : Perm α) :
    (g * π * g⁻¹).IsFullCycle ↔ π.IsFullCycle :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj (g := g⁻¹), fun h ↦ h.conj⟩

/-- Inverting preserves `Equiv.Perm.IsFullCycle`. -/
theorem isFullCycle_inv_iff (π : Perm α) :
    π⁻¹.IsFullCycle ↔ π.IsFullCycle := by
  rw [isFullCycle_iff_forall_exists_pow_apply_eq, isFullCycle_iff_forall_exists_pow_apply_eq]
  constructor
  · intro h x y
    obtain ⟨k, hk⟩ := h y x
    refine ⟨k, ?_⟩
    rw [inv_pow] at hk
    exact (Perm.inv_eq_iff_eq.mp hk).symm
  · intro h x y
    obtain ⟨k, hk⟩ := h y x
    refine ⟨k, ?_⟩
    rw [inv_pow, Perm.inv_eq_iff_eq]
    exact hk.symm

/-- On a finite type `α`, `2 ≤ Fintype.card α ∧ π.IsFullCycle` holds iff `π` is a single cycle
without fixed points. -/
theorem two_le_card_and_isFullCycle_iff_isCycle_and_forall_ne {π : Perm α} :
    (2 ≤ Fintype.card α ∧ π.IsFullCycle) ↔ π.IsCycle ∧ ∀ x, π x ≠ x := by
  constructor
  · rintro ⟨hcard, hπ⟩
    have hne : ∀ x, π x ≠ x := hπ.ne_of_one_lt_card hcard
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by omega) hcard)
    exact ⟨⟨x, hne x, fun y _ ↦ isFullCycle_iff_forall_sameCycle.mp hπ x y⟩, hne⟩
  · rintro ⟨hcyc, hne⟩
    have hcard : 2 ≤ Fintype.card α := by
      classical
      exact hcyc.two_le_card_supportFinset.trans (Finset.card_le_univ _)
    refine ⟨hcard, isFullCycle_iff_forall_sameCycle.mpr fun x y ↦ ?_⟩
    exact (hcyc.sameCycle (hne x) (hne y))

/-- On a finite type `α`, `2 ≤ Fintype.card α ∧ π.IsFullCycle` holds iff the cycle type of `π`
is `{Fintype.card α}`. -/
theorem two_le_card_and_isFullCycle_iff_cycleType_eq_singleton [DecidableEq α] {π : Perm α} :
    (2 ≤ Fintype.card α ∧ π.IsFullCycle) ↔ π.cycleType = {Fintype.card α} := by
  rw [two_le_card_and_isFullCycle_iff_isCycle_and_forall_ne, cycleType_eq_singleton_iff]
  refine ⟨fun ⟨hcyc, hne⟩ ↦ ⟨hcyc, ?_⟩, fun ⟨hcyc, hcard⟩ ↦ ⟨hcyc, fun x hx ↦ ?_⟩⟩
  · rw [Finset.eq_univ_iff_forall.mpr fun x ↦ mem_supportFinset_iff.mpr (hne x), Finset.card_univ]
  · have huniv : π.supportFinset = Finset.univ := Finset.eq_univ_of_card π.supportFinset hcard
    exact (mem_supportFinset_iff.mp (huniv ▸ Finset.mem_univ x)) hx

/-- Computable decidability of `Equiv.Perm.IsFullCycle` on finite types. -/
instance instDecidablePredIsFullCycle [DecidableEq α] :
    DecidablePred (IsFullCycle : Perm α → Prop) := fun π ↦
  decidable_of_iff
    (∀ x : α, Function.Injective (fun k : Fin (Fintype.card α) ↦ (π ^ (k : ℕ)) x))
    isFullCycle_iff_injective.symm

end FintypeFullCycles

section FinFullCycles

/-- For every `n : ℕ`, `finRotate n` satisfies `Equiv.Perm.IsFullCycle`. -/
theorem isFullCycle_finRotate (n : ℕ) : (finRotate n).IsFullCycle := by
  by_cases hn : 2 ≤ n
  · exact (two_le_card_and_isFullCycle_iff_cycleType_eq_singleton.mpr
      (by simpa using cycleType_finRotate_of_le hn)).2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact fun x ↦ Fin.elim0 x
    · intro x
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, rfl⟩

/-- The finset of all single-`n`-cycle permutations (`n ≥ 2`) in `Perm (Fin n)`. -/
def fullCycles (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ 2 ≤ n ∧ π.IsFullCycle

theorem fullCycles_def (n : ℕ) :
    fullCycles n = Finset.univ.filter (fun π ↦ 2 ≤ n ∧ π.IsFullCycle) := rfl

@[simp, grind =] theorem mem_fullCycles {n : ℕ} {π : Perm (Fin n)} :
    π ∈ fullCycles n ↔ 2 ≤ n ∧ π.IsFullCycle := by
  simp [fullCycles]

@[simp] theorem fullCycles_zero : fullCycles 0 = ∅ := by
  ext π; simp

@[simp] theorem fullCycles_one : fullCycles 1 = ∅ := by
  ext π; simp

theorem finRotate_mem_fullCycles {n : ℕ} : finRotate n ∈ fullCycles n ↔ 2 ≤ n := by
  rw [mem_fullCycles]
  exact and_iff_left (isFullCycle_finRotate n)

end FinFullCycles

end FullCycles

section CycleForms

private lemma IsFullCycle.pow_card_fin {n : ℕ} {π : Perm (Fin n)} (hπ : π.IsFullCycle) :
    π ^ n = 1 := by
  simpa using hπ.pow_card_eq_one

/-- Given a full cycle `π : Perm (Fin n)` and a starting point `a : Fin n`,
`cycleFormPerm π hπ a` is the one-line permutation `(a, π a, π^2 a, ..., π^{n-1} a)`.
Computable so small instances reduce by `decide`. -/
def cycleFormPerm {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle) (a : Fin n) : Perm (Fin n) :=
  have hinj : Function.Injective (fun k : Fin n ↦ (π ^ (k : ℕ)) a) := fun i j hij ↦
    Fin.ext <| by
      simpa using congrArg Fin.val <|
        hπ.injective_pow_apply a
          (a₁ := i.cast (Fintype.card_fin n).symm)
          (a₂ := j.cast (Fintype.card_fin n).symm) hij
  have hfilt : ∀ x : Fin n,
      0 < ((List.finRange n).filter (fun k : Fin n ↦ decide ((π ^ (k : ℕ)) a = x))).length :=
    fun x ↦ by
      obtain ⟨k, hk⟩ := hπ.surjective_pow_apply a x
      exact List.length_pos_of_mem
        (List.mem_filter.mpr ⟨List.mem_finRange (k.cast (Fintype.card_fin n)),
          decide_eq_true hk⟩)
  { toFun := fun k ↦ (π ^ (k : ℕ)) a
    invFun := fun x ↦
      ((List.finRange n).filter (fun k : Fin n ↦ decide ((π ^ (k : ℕ)) a = x)))[0]'(hfilt x)
    left_inv := fun k ↦ hinj <|
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt ((π ^ (k : ℕ)) a)))).2
    right_inv := fun x ↦
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt x))).2 }

@[simp, grind =] theorem cycleFormPerm_apply {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (a k : Fin n) : π.cycleFormPerm hπ a k = (π ^ (k : ℕ)) a := rfl

theorem cycleFormPerm_zero {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle) (a : Fin n) :
    π.cycleFormPerm hπ a ⟨0, a.pos⟩ = a := by simp

theorem cycleFormPerm_apply_finRotate {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (a k : Fin n) : π.cycleFormPerm hπ a (finRotate n k) = π (π.cycleFormPerm hπ a k) := by
  rw [cycleFormPerm_apply, cycleFormPerm_apply, ← mul_apply, ← pow_succ']
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
  rcases Fin.eq_or_lt_of_le k.le_last with rfl | hlt
  · rw [finRotate_last, Fin.val_zero, pow_zero, Fin.val_last, one_apply, hπ.pow_card_fin,
      one_apply]
  · have hval : (finRotate (m + 1) k).val = k.val + 1 :=
      coe_finRotate_of_ne_last (Fin.ne_of_lt hlt)
    rw [hval]

theorem cycleFormPerm_mul_finRotate {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (a : Fin n) : π.cycleFormPerm hπ a * finRotate n = π * π.cycleFormPerm hπ a := by
  ext k; simp only [mul_apply, cycleFormPerm_apply_finRotate]

theorem cycleFormPerm_conj_finRotate {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (a : Fin n) : π.cycleFormPerm hπ a * finRotate n * (π.cycleFormPerm hπ a)⁻¹ = π := by
  rw [cycleFormPerm_mul_finRotate, mul_assoc, mul_inv_cancel, mul_one]

/-- The *standard cycle form* of a full cycle `π : Perm (Fin n)` (`0 < n`), starting at `0`
(`1` in 1-indexed notation). -/
def standardCycleForm {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle) (hn : 0 < n) :
    Perm (Fin n) :=
  π.cycleFormPerm hπ ⟨0, hn⟩

theorem standardCycleForm_def {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle) (hn : 0 < n) :
    π.standardCycleForm hπ hn = π.cycleFormPerm hπ ⟨0, hn⟩ := rfl

@[simp, grind =] theorem standardCycleForm_apply {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (hn : 0 < n) (k : Fin n) : π.standardCycleForm hπ hn k = (π ^ (k : ℕ)) ⟨0, hn⟩ := rfl

theorem standardCycleForm_mk_zero {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle) (hn : 0 < n) :
    π.standardCycleForm hπ hn ⟨0, hn⟩ = ⟨0, hn⟩ := by simp

theorem standardCycleForm_zero {n : ℕ} [NeZero n] (π : Perm (Fin n)) (hπ : π.IsFullCycle) :
    π.standardCycleForm hπ (Nat.pos_of_neZero n) 0 = 0 := by simp

theorem standardCycleForm_conj_finRotate {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (hn : 0 < n) :
    π.standardCycleForm hπ hn * finRotate n * (π.standardCycleForm hπ hn)⁻¹ = π :=
  cycleFormPerm_conj_finRotate π hπ ⟨0, hn⟩

theorem cycleFormPerm_apply_standardCycleForm {n : ℕ} (π : Perm (Fin n)) (hπ : π.IsFullCycle)
    (hn : 0 < n) (s : Fin n) :
    π.cycleFormPerm hπ (π.standardCycleForm hπ hn s) =
      π.standardCycleForm hπ hn * finRotate n ^ (s : ℕ) := by
  ext k
  have hord : π ^ n = 1 := hπ.pow_card_fin
  have hf : (finRotate n ^ (s : ℕ)) k = k + s := by
    rw [coe_pow, ← _root_.finCycle_eq_finRotate_iterate (k := s), _root_.finCycle_apply]
  have hmod : (k + s).val = (k.val + s.val) % n := by
    rw [Fin.val_add]
  have hpow : π ^ ((k.val + s.val) % n) = π ^ (k.val + s.val) := by
    have hdiv := Nat.div_add_mod (k.val + s.val) n
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hord, one_pow, one_mul]
  rw [cycleFormPerm_apply, standardCycleForm_apply, mul_apply, hf, standardCycleForm_apply,
    hmod, hpow, pow_add, mul_apply]

/-- Right-multiplication by `finRotate n ^ (s : ℕ)` shifts arguments modularly by `s`. -/
theorem mul_finRotate_pow_apply {n : ℕ} (w : Perm (Fin n)) (s k : Fin n) :
    (w * finRotate n ^ (s : ℕ)) k = w (k + s) := by
  rw [mul_apply, coe_pow, ← _root_.finCycle_eq_finRotate_iterate (k := s), _root_.finCycle_apply]

theorem standardCycleForm_conj_finRotate_self {n : ℕ} (hn : 2 ≤ n) (w : Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    (w * finRotate n * w⁻¹).standardCycleForm
      ((isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)) (by omega) = w := by
  ext k
  rw [standardCycleForm_apply]
  have hconj : (w * finRotate n * w⁻¹) ^ (k : ℕ) = w * (finRotate n ^ (k : ℕ)) * w⁻¹ := by
    simp [conj_pow]
  have h0 : w⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    conv_lhs => rw [← hw]
    exact w.symm_apply_apply _
  have hmk : (⟨0, by omega⟩ : Fin n) + k = k := by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt k.isLt]
  rw [hconj, mul_apply, mul_apply, h0, coe_pow,
    ← _root_.finCycle_eq_finRotate_iterate (k := k), _root_.finCycle_apply, hmk]

/-- Canonical bijection between full cycles of `Fin n` (`2 ≤ n`) and permutations fixing `0`,
via `π ↦ π.standardCycleForm` and `w ↦ w * finRotate n * w⁻¹`. -/
def fullCyclesEquivPermZero {n : ℕ} (hn : 2 ≤ n) :
    fullCycles n ≃ {w : Perm (Fin n) // w ⟨0, by omega⟩ = ⟨0, by omega⟩} where
  toFun π := ⟨π.val.standardCycleForm (mem_fullCycles.mp π.property).2 (by omega),
    standardCycleForm_mk_zero π.val (mem_fullCycles.mp π.property).2 (by omega)⟩
  invFun w := ⟨w.val * finRotate n * w.val⁻¹, mem_fullCycles.mpr
    ⟨hn, (isFullCycle_conj_iff w.val (finRotate n)).mpr (isFullCycle_finRotate n)⟩⟩
  left_inv π := Subtype.ext
    (standardCycleForm_conj_finRotate π.val (mem_fullCycles.mp π.property).2 (by omega))
  right_inv w := Subtype.ext (standardCycleForm_conj_finRotate_self hn w.val w.property)

@[simp] theorem fullCyclesEquivPermZero_apply {n : ℕ} (hn : 2 ≤ n) (π : fullCycles n) :
    (fullCyclesEquivPermZero hn π : Perm (Fin n)) =
      π.val.standardCycleForm (mem_fullCycles.mp π.property).2 (by omega) := rfl

@[simp] theorem fullCyclesEquivPermZero_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (w : {w : Perm (Fin n) // w ⟨0, by omega⟩ = ⟨0, by omega⟩}) :
    ((fullCyclesEquivPermZero hn).symm w : Perm (Fin n)) = w.val * finRotate n * w.val⁻¹ := rfl

/-- Canonical bijection `fullCycles (m + 2) ≃ Perm (Fin (m + 1))`. -/
def fullCyclesEquivPerm (m : ℕ) : fullCycles (m + 2) ≃ Perm (Fin (m + 1)) :=
  (fullCyclesEquivPermZero (by omega)).trans
    { toFun := fun w ↦ (decomposeFin w.val).2
      invFun := fun e ↦ ⟨decomposeFin.symm (0, e), decomposeFin_symm_apply_zero 0 e⟩
      left_inv := fun w ↦ Subtype.ext <| by
        have hfst : (decomposeFin w.val).1 = 0 := by
          have h := congrArg (· 0) (decomposeFin.symm_apply_apply w.val)
          rw [decomposeFin_symm_apply_zero] at h
          exact h.trans w.property
        calc
          decomposeFin.symm (0, (decomposeFin w.val).2) =
              decomposeFin.symm ((decomposeFin w.val).1, (decomposeFin w.val).2) := by rw [hfst]
          _ = w.val := decomposeFin.symm_apply_apply w.val
      right_inv := fun e ↦ by simp }

@[simp] theorem fullCyclesEquivPerm_symm_apply (m : ℕ) (e : Perm (Fin (m + 1))) :
    ((fullCyclesEquivPerm m).symm e : Perm (Fin (m + 2))) =
      decomposeFin.symm (0, e) * finRotate (m + 2) * (decomposeFin.symm (0, e))⁻¹ := rfl

/-- There are `(n - 1)!` full-cycle permutations in `Perm (Fin n)` for `n ≥ 2`, and `0` for
`n < 2`. -/
@[simp] theorem card_fullCycles (n : ℕ) :
    (fullCycles n).card = if 2 ≤ n then (n - 1).factorial else 0 := by
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [← Fintype.card_coe, Fintype.card_congr (fullCyclesEquivPerm m), Fintype.card_perm,
      Fintype.card_fin]
    simp
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp

end CycleForms

section CycleAvoidance

/-- Archer–Borsh–Bridges–Graves–Jeske avoidance in one-line and standard cycle form:
`π` is a single `n`-cycle (`n ≥ 2`) avoiding `σ` in one-line notation and avoiding `τ` in its
standard cycle form starting at `0` (`1` in 1-indexed notation). -/
def IsCycleAvoidingStd {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) : Prop :=
  ∃ hn : 2 ≤ n, ∃ hπ : π.IsFullCycle,
    π.AvoidsPattern σ ∧
      (π.standardCycleForm hπ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)).AvoidsPattern τ

theorem isCycleAvoidingStd_def {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) :
    π.IsCycleAvoidingStd σ τ ↔
      ∃ hn : 2 ≤ n, ∃ hπ : π.IsFullCycle,
        π.AvoidsPattern σ ∧
          (π.standardCycleForm hπ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)).AvoidsPattern τ :=
  Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsCycleAvoidingStd`. -/
instance instDecidableIsCycleAvoidingStd {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) :
    Decidable (π.IsCycleAvoidingStd σ τ) :=
  if hn : 2 ≤ n then
    if hπ : π.IsFullCycle then
      decidable_of_iff
        (π.AvoidsPattern σ ∧
          (π.standardCycleForm hπ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)).AvoidsPattern τ)
        ⟨fun h ↦ ⟨hn, hπ, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h, _⟩ ↦ hπ h
  else isFalse fun ⟨h, _⟩ ↦ hn h

/-- Archer–Borsh–Bridges–Graves–Jeske avoidance in one-line and all cycle forms:
`π` is a single `n`-cycle (`n ≥ 2`) avoiding `σ` in one-line notation and avoiding `τ` in every
cyclic form `π.cycleFormPerm hπ a`. -/
def IsCycleAvoidingAll {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) : Prop :=
  2 ≤ n ∧ ∃ hπ : π.IsFullCycle,
    π.AvoidsPattern σ ∧ ∀ a : Fin n, (π.cycleFormPerm hπ a).AvoidsPattern τ

theorem isCycleAvoidingAll_def {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) :
    π.IsCycleAvoidingAll σ τ ↔
      2 ≤ n ∧ ∃ hπ : π.IsFullCycle,
        π.AvoidsPattern σ ∧ ∀ a : Fin n, (π.cycleFormPerm hπ a).AvoidsPattern τ := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsCycleAvoidingAll`. -/
instance instDecidableIsCycleAvoidingAll {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) :
    Decidable (π.IsCycleAvoidingAll σ τ) :=
  if hn : 2 ≤ n then
    if hπ : π.IsFullCycle then
      decidable_of_iff
        (π.AvoidsPattern σ ∧ ∀ a : Fin n, (π.cycleFormPerm hπ a).AvoidsPattern τ)
        ⟨fun h ↦ ⟨hn, hπ, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h, _⟩ ↦ hπ h
  else isFalse fun ⟨h, _⟩ ↦ hn h

theorem IsCycleAvoidingAll.two_le {n : ℕ} {π : Perm (Fin n)} {σ τ : PatternPerm}
    (h : π.IsCycleAvoidingAll σ τ) : 2 ≤ n := h.1

theorem IsCycleAvoidingAll.pos {n : ℕ} {π : Perm (Fin n)} {σ τ : PatternPerm}
    (h : π.IsCycleAvoidingAll σ τ) : 0 < n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two h.1

theorem IsCycleAvoidingAll.isFullCycle {n : ℕ} {π : Perm (Fin n)} {σ τ : PatternPerm}
    (h : π.IsCycleAvoidingAll σ τ) : π.IsFullCycle :=
  let ⟨hπ, _⟩ := h.2
  hπ

theorem IsCycleAvoidingAll.avoidsPattern {n : ℕ} {π : Perm (Fin n)} {σ τ : PatternPerm}
    (h : π.IsCycleAvoidingAll σ τ) : π.AvoidsPattern σ :=
  let ⟨_, hσ, _⟩ := h.2
  hσ

theorem IsCycleAvoidingAll.isCycleAvoidingStd {n : ℕ} {π : Perm (Fin n)} {σ τ : PatternPerm}
    (h : π.IsCycleAvoidingAll σ τ) : π.IsCycleAvoidingStd σ τ :=
  let ⟨hn, hπ, hσ, hall⟩ := h
  ⟨hn, hπ, hσ, hall ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩⟩

/-- Avoiding `τ` across all cycle forms `π.cycleFormPerm hπ a` is equivalent to avoiding `τ` across
all cyclic shifts `π.standardCycleForm hπ hn * finRotate n ^ s`. -/
theorem isCycleAvoidingAll_iff_forall_shift {n : ℕ} (π : Perm (Fin n)) (σ τ : PatternPerm) :
    π.IsCycleAvoidingAll σ τ ↔
      ∃ hn : 2 ≤ n, ∃ hπ : π.IsFullCycle, π.AvoidsPattern σ ∧
        ∀ s : Fin n,
          (π.standardCycleForm hπ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) *
            finRotate n ^ (s : ℕ)).AvoidsPattern τ := by
  refine ⟨fun ⟨hn, hπ, hσ, hall⟩ ↦ ⟨hn, hπ, hσ, fun s ↦ ?_⟩,
      fun ⟨hn, hπ, hσ, hsh⟩ ↦ ⟨hn, hπ, hσ, fun a ↦ ?_⟩⟩
  · simpa only [cycleFormPerm_apply_standardCycleForm] using
      hall (π.standardCycleForm hπ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) s)
  · obtain ⟨s, rfl⟩ :=
      (π.standardCycleForm hπ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)).surjective a
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s

/-- The finite set $\mathcal{A}^\circ_n(\sigma; \tau)$ of full-cycle permutations in
`Perm (Fin n)` avoiding `σ` in one-line form and `τ` in all cycle forms. -/
def cyclicAvoidsFinset (n : ℕ) (σ τ : PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun π ↦ π.IsCycleAvoidingAll σ τ)

theorem cyclicAvoidsFinset_def (n : ℕ) (σ τ : PatternPerm) :
    cyclicAvoidsFinset n σ τ = Finset.univ.filter (fun π ↦ π.IsCycleAvoidingAll σ τ) := rfl

@[simp, grind =] theorem mem_cyclicAvoidsFinset {n : ℕ} {σ τ : PatternPerm} {π : Perm (Fin n)} :
    π ∈ cyclicAvoidsFinset n σ τ ↔ π.IsCycleAvoidingAll σ τ := by
  simp [cyclicAvoidsFinset]

@[simp] theorem cyclicAvoidsFinset_zero (σ τ : PatternPerm) :
    cyclicAvoidsFinset 0 σ τ = ∅ := by
  ext π; simp [isCycleAvoidingAll_def]

@[simp] theorem cyclicAvoidsFinset_one (σ τ : PatternPerm) :
    cyclicAvoidsFinset 1 σ τ = ∅ := by
  ext π; simp [isCycleAvoidingAll_def]

theorem cyclicAvoidsFinset_subset_fullCycles (n : ℕ) (σ τ : PatternPerm) :
    cyclicAvoidsFinset n σ τ ⊆ fullCycles n := fun _ h ↦
  let hm := mem_cyclicAvoidsFinset.mp h
  mem_fullCycles.mpr ⟨hm.two_le, hm.isFullCycle⟩

theorem cyclicAvoidsFinset_subset_avoidsFinset (n : ℕ) (σ τ : PatternPerm) :
    cyclicAvoidsFinset n σ τ ⊆ avoidsFinset n σ := fun _ h ↦
  mem_avoidsFinset.mpr (mem_cyclicAvoidsFinset.mp h).avoidsPattern

theorem card_cyclicAvoidsFinset_le_factorial {n : ℕ} (hn : 2 ≤ n) (σ τ : PatternPerm) :
    (cyclicAvoidsFinset n σ τ).card ≤ (n - 1).factorial := by
  calc
    (cyclicAvoidsFinset n σ τ).card ≤ (fullCycles n).card :=
      Finset.card_le_card (cyclicAvoidsFinset_subset_fullCycles n σ τ)
    _ = (n - 1).factorial := by simp [card_fullCycles, hn]

end CycleAvoidance

section CycleAvoidanceWitnesses

/-- The 4-cycle `finRotate 4` (`(1, 2, 3, 4)`) avoids `2431` in one-line form and `1324` in all
cycle forms. -/
theorem finRotate_four_mem_cyclicAvoidsFinset :
    finRotate 4 ∈ cyclicAvoidsFinset 4 PatternPerm.perm2431 PatternPerm.perm1324 := by
  rw [mem_cyclicAvoidsFinset]
  refine ⟨by omega, isFullCycle_finRotate 4, ?_, fun a ↦ ?_⟩
  · rw [avoidsPattern_perm2431_iff]
    decide
  · rw [avoidsPattern_perm1324_iff]
    intro i j k l hij hjk hkl ⟨h1, h2, h3⟩
    have ha : ∀ b : Fin 4, ∀ p q r s : Fin 4, p < q → q < r → r < s →
        ¬ ((finRotate 4 ^ (b : ℕ)) p < (finRotate 4 ^ (b : ℕ)) r ∧
          (finRotate 4 ^ (b : ℕ)) r < (finRotate 4 ^ (b : ℕ)) q ∧
          (finRotate 4 ^ (b : ℕ)) q < (finRotate 4 ^ (b : ℕ)) s) := by decide
    have heq : ∀ x y : Fin 4, (finRotate 4 ^ (x : ℕ)) y = (finRotate 4 ^ (y : ℕ)) x := by decide
    simp only [cycleFormPerm_apply] at h1 h2 h3
    rw [heq i a, heq k a] at h1
    rw [heq k a, heq j a] at h2
    rw [heq j a, heq l a] at h3
    exact ha a i j k l hij hjk hkl ⟨h1, h2, h3⟩

/-- On `Fin 5`, the full cycle `(0, 4, 1, 3, 2)` (`(1, 5, 2, 4, 3)` in 1-indexed notation) avoids
`2431` in one-line form and `1324` in its standard cycle form, yet fails `IsCycleAvoidingAll` (its
cycle form starting at `1` is `13204`, containing `1324`). -/
theorem cycleAvoidance_std_not_all_witness :
    let π : Perm (Fin 5) := ([0, 4, 1, 3, 2] : List (Fin 5)).formPerm
    π.IsCycleAvoidingStd PatternPerm.perm2431 PatternPerm.perm1324 ∧
      ¬ π.IsCycleAvoidingAll PatternPerm.perm2431 PatternPerm.perm1324 := by
  intro π
  have hcyc : π.IsFullCycle := by decide
  refine ⟨⟨by omega, hcyc, ?_, ?_⟩, fun ⟨_, _, _, hall⟩ ↦ ?_⟩
  · rw [avoidsPattern_perm2431_iff]
    decide
  · rw [avoidsPattern_perm1324_iff]
    intro i j k l hij hjk hkl ⟨h1, h2, h3⟩
    have hpow : ∀ p q r s : Fin 5, p < q → q < r → r < s →
        ¬ ((π ^ (p : ℕ)) 0 < (π ^ (r : ℕ)) 0 ∧
          (π ^ (r : ℕ)) 0 < (π ^ (q : ℕ)) 0 ∧
          (π ^ (q : ℕ)) 0 < (π ^ (s : ℕ)) 0) := by decide
    exact hpow i j k l hij hjk hkl ⟨h1, h2, h3⟩
  · have h1 := hall 1
    rw [avoidsPattern_perm1324_iff] at h1
    apply h1 0 1 2 4 (by decide) (by decide) (by decide)
    simp only [cycleFormPerm_apply]
    decide

/-- Concrete positive/negative witnesses for `perm1324` on `Fin 4`. -/
theorem perm1324_witness_fin4 :
    (Equiv.swap (1 : Fin 4) 2 : Perm (Fin 4)).ContainsPattern PatternPerm.perm1324 ∧
      (finRotate 4 : Perm (Fin 4)).AvoidsPattern PatternPerm.perm1324 := by
  refine ⟨?_, ?_⟩
  · rw [containsPattern_perm1324_iff]
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, ?_⟩
    decide
  · rw [avoidsPattern_perm1324_iff]
    decide

/-- Concrete positive/negative witnesses for `perm2431` on `Fin 4`. -/
theorem perm2431_witness_fin4 :
    (([0, 1, 3] : List (Fin 4)).formPerm : Perm (Fin 4)).ContainsPattern PatternPerm.perm2431 ∧
      (finRotate 4 : Perm (Fin 4)).AvoidsPattern PatternPerm.perm2431 := by
  refine ⟨?_, ?_⟩
  · rw [containsPattern_perm2431_iff]
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, ?_⟩
    decide
  · rw [avoidsPattern_perm2431_iff]
    decide

end CycleAvoidanceWitnesses

end Equiv.Perm
