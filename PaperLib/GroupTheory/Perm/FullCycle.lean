module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete

import Mathlib.GroupTheory.Perm.Fin

/-!
# Full Cycle Decompositions of Permutations on Finite Types

In combinatorics and invariant theory, cycle formulas over the symmetric group index products over
*all* cycles of a permutation $\sigma \in \mathrm{Perm}(\alpha)$, counting fixed points of $\sigma$
as $1$-cycles so that the cycles of $\sigma$ partition $\alpha$. Whereas `Equiv.Perm.cycleOf` and
`Equiv.Perm.cycleFactorsFinset` omit fixed points, this module equips every permutation $\sigma$ on
a finite decidable type $\alpha$ with its full cycle map `Equiv.Perm.fullCycleOf` and its finset of
all cycles `Equiv.Perm.allCycles`, together with cyclic indexings, conjugation invariance,
deletion-contraction decompositions on `Option α`, and block-diagonal decompositions on `α ⊕ β`.

## Main declarations

- `Cycle.map_injective`, `Cycle.map_comp`, `Cycle.exists_cons_eq_of_mem_nodup`: injectivity,
  functoriality, and canonical head-representative extraction for `Cycle`.
- `Equiv.Perm.fullCycleOf`, `Equiv.Perm.allCycles`, `Equiv.Perm.mem_fullCycleOf_iff`,
  `Equiv.Perm.fullCycleOf_eq_iff`, `Equiv.Perm.nodup_fullCycleOf`,
  `Equiv.Perm.existsUnique_mem_allCycles`: full cycle containing `x` (including $1$-cycles for fixed
  points) and the finset of all cycles partitioning `α`.
- `Equiv.Perm.exists_finEquiv_of_mem_allCycles`: cyclic `Fin (m + 1)`-indexing of any cycle in
  `σ.allCycles`.
- `Equiv.Perm.fullCycleOf_permCongr`, `Equiv.Perm.allCycles_permCongr`, `Equiv.Perm.allCycles_one`:
  conjugation covariance and cycles of the identity permutation.
- `Equiv.Perm.decomposePermOption`, `Equiv.Perm.allCycles_optionCongr`,
  `Equiv.Perm.exists_optionSwap_fullCycleOf_some`, `Equiv.Perm.allCycles_optionSwap`:
  preimage-of-`none` decomposition of `Equiv.Perm (Option α)` and its effect on `allCycles`.
- `Equiv.Perm.allCycles_sumCongr`: disjoint-union cycle decomposition on `α ⊕ β`.

## References

* Darij Grinberg, *Compositions of $n$-homomorphisms*, arXiv:2604.13619 (2026) (source licensed
  under CC0 1.0).
-/

public section

namespace Cycle

/-- Mapping an injective function across `Cycle` is injective. -/
theorem map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Cycle.map f) := by
  intro c₁ c₂ h
  induction c₁ using Quot.inductionOn with | _ l₁
  induction c₂ using Quot.inductionOn with | _ l₂
  simp only [Cycle.mk_eq_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h ⊢
  obtain ⟨k, hk⟩ := h
  rw [← List.map_rotate] at hk
  exact ⟨k, List.map_injective_iff.mpr hf hk⟩

/-- `Cycle.map` commutes with function composition. -/
theorem map_comp {α β γ : Type*} (f : β → γ) (g : α → β) (c : Cycle α) :
    (c.map g).map f = c.map (f ∘ g) := by
  induction c using Quot.inductionOn with | _ l
  simp [List.map_map]

/-- Every duplicate-free cycle containing `i` admits a list representative starting with `i` whose
tail avoids `i`. -/
theorem exists_cons_eq_of_mem_nodup {α : Type*} {c : Cycle α} {i : α}
    (hc : c.Nodup) (hi : i ∈ c) :
    ∃ r : List α, ((i :: r : List α) : Cycle α) = c ∧ i ∉ r := by
  classical
  induction c using Quot.inductionOn with | _ l
  simp only [Cycle.mk_eq_coe, Cycle.nodup_coe_iff, Cycle.mem_coe_iff] at hc hi
  have hrot_rel : l ~r l.rotate (l.idxOf i) := (List.IsRotated.forall l _).symm
  have hl : (l.rotate (l.idxOf i)).Nodup := hrot_rel.nodup_iff.mp hc
  have hrot : ((l.rotate (l.idxOf i) : List α) : Cycle α) = (l : Cycle α) :=
    Cycle.coe_eq_coe.mpr hrot_rel.symm
  cases hr : l.rotate (l.idxOf i) with
  | nil =>
    have hlen := congrArg List.length hr
    simp only [List.length_rotate, List.length_nil] at hlen
    exact absurd (List.eq_nil_of_length_eq_zero hlen ▸ hi) List.not_mem_nil
  | cons a r =>
    have hlt : l.idxOf i < l.length := List.idxOf_lt_length_of_mem hi
    have h0 : (l.rotate (l.idxOf i))[0]'(by rw [hr]; simp) = a := by simp [hr]
    have hget : l[l.idxOf i]'hlt = a := by
      simpa [List.getElem_rotate, Nat.mod_eq_of_lt hlt] using h0
    have ha : i = a := (List.getElem_idxOf hlt).symm.trans hget
    subst ha
    rw [hr, List.nodup_cons] at hl
    exact ⟨r, hr ▸ hrot, hl.1⟩

end Cycle

namespace Equiv.Perm

section FullCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The full cycle of a permutation `σ` containing `x`, represented as the `1`-cycle `[x]` when
`x` is fixed by `σ` and by `(σ.toList x : Cycle α)` when `x ∈ σ.support`. -/
def fullCycleOf (σ : Equiv.Perm α) (x : α) : Cycle α :=
  if x ∈ σ.supportFinset then (σ.toList x : Cycle α) else (([x] : List α) : Cycle α)

theorem fullCycleOf_def (σ : Equiv.Perm α) (x : α) :
    σ.fullCycleOf x =
      if x ∈ σ.supportFinset then (σ.toList x : Cycle α) else (([x] : List α) : Cycle α) := by
  rfl

@[simp]
theorem fullCycleOf_of_mem_support {σ : Equiv.Perm α} {x : α} (hx : x ∈ σ.supportFinset) :
    σ.fullCycleOf x = (σ.toList x : Cycle α) := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem fullCycleOf_of_notMem_support {σ : Equiv.Perm α} {x : α} (hx : x ∉ σ.supportFinset) :
    σ.fullCycleOf x = (([x] : List α) : Cycle α) := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- `fullCycleOf σ x` equals the coercion of `List.iterate σ x (max 1 (σ.cycleOf x).support.card)`.
-/
theorem fullCycleOf_eq_coe_iterate (σ : Equiv.Perm α) (x : α) :
    σ.fullCycleOf x = (List.iterate σ x (max 1 (σ.cycleOf x).supportFinset.card) : Cycle α) := by
  by_cases hx : x ∈ σ.supportFinset
  · have h2 : 2 ≤ (σ.cycleOf x).supportFinset.card :=
      two_le_card_supportFinset_cycleOf_iff.mpr (mem_supportFinset_iff.mp hx)
    rw [fullCycleOf_of_mem_support hx, max_eq_right (by omega), toList]
  · have h0 : (σ.cycleOf x).supportFinset.card = 0 := by simp [notMem_supportFinset_iff.mp hx]
    rw [fullCycleOf_of_notMem_support hx, h0]
    rfl

/-- Every element's full cycle under the identity permutation is a `1`-cycle. -/
theorem fullCycleOf_one (x : α) :
    (1 : Equiv.Perm α).fullCycleOf x = (([x] : List α) : Cycle α) :=
  fullCycleOf_of_notMem_support (by simp)

/-- An element `y` lies in `σ.fullCycleOf x` if and only if `σ` sends `x` and `y` in the same
cycle. -/
@[simp]
theorem mem_fullCycleOf_iff {σ : Equiv.Perm α} {x y : α} :
    y ∈ σ.fullCycleOf x ↔ σ.SameCycle x y := by
  by_cases hx : x ∈ σ.supportFinset
  · rw [fullCycleOf_of_mem_support hx, Cycle.mem_coe_iff, mem_toList_iff, and_iff_left hx]
  · rw [fullCycleOf_of_notMem_support hx, Cycle.mem_coe_iff, List.mem_singleton]
    have hfix : σ x = x := notMem_supportFinset_iff.mp hx
    exact ⟨fun hy ↦ hy ▸ SameCycle.rfl, fun h ↦ (h.eq_of_left hfix).symm⟩

/-- `σ.fullCycleOf x` has no duplicate elements. -/
theorem nodup_fullCycleOf (σ : Equiv.Perm α) (x : α) : (σ.fullCycleOf x).Nodup := by
  by_cases hx : x ∈ σ.supportFinset
  · rw [fullCycleOf_of_mem_support hx, Cycle.nodup_coe_iff]
    exact σ.nodup_toList x
  · rw [fullCycleOf_of_notMem_support hx, Cycle.nodup_coe_iff]
    exact List.nodup_singleton x

/-- Two elements generate the same full cycle of `σ` if and only if they lie in the same `σ`-orbit.
-/
theorem fullCycleOf_eq_iff {σ : Equiv.Perm α} {x y : α} :
    σ.fullCycleOf x = σ.fullCycleOf y ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∈ σ.fullCycleOf x := mem_fullCycleOf_iff.mpr SameCycle.rfl
    rw [h, mem_fullCycleOf_iff] at hx
    exact hx.symm
  · by_cases hx : x ∈ σ.supportFinset
    · rw [fullCycleOf_of_mem_support hx, fullCycleOf_of_mem_support (h.mem_supportFinset_iff.mp hx),
        Cycle.coe_eq_coe]
      exact h.toList_isRotated
    · rw [h.eq_of_left (notMem_supportFinset_iff.mp hx)]

/-- Applying `σ` preserves the full cycle `σ.fullCycleOf x`. -/
@[simp]
theorem fullCycleOf_apply (σ : Equiv.Perm α) (x : α) :
    σ.fullCycleOf (σ x) = σ.fullCycleOf x :=
  fullCycleOf_eq_iff.mpr (sameCycle_apply_left.mpr SameCycle.rfl)

private lemma fullCycleOf_of_comm {β : Type*} [Fintype β] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (σ : Equiv.Perm α) (τ : Equiv.Perm β) (x : α)
    (hcomm : ∀ w : α, σ.SameCycle x w → τ (e w) = e (σ w)) :
    τ.fullCycleOf (e x) = (σ.fullCycleOf x).map e := by
  have hpow : ∀ k : ℕ, (τ ^ k) (e x) = e ((σ ^ k) x) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply, hcomm _ SameCycle.rfl.pow_right]
  have hinv : ∀ w : α, σ.SameCycle x w → τ.symm (e w) = e (σ.symm w) := fun w hw ↦
    τ.injective (by
      rw [apply_symm_apply, hcomm _ (sameCycle_symm_apply_right.mpr hw), apply_symm_apply])
  have hpow_neg : ∀ k : ℕ, (τ⁻¹ ^ k) (e x) = e ((σ⁻¹ ^ k) x) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      exact hinv _ (by simpa [inv_def] using (SameCycle.rfl.pow_right (n := k) (f := σ⁻¹)).inv)
  have hzpow : ∀ i : ℤ, (τ ^ i) (e x) = e ((σ ^ i) x) := fun i ↦ by
    cases i with
    | ofNat k => exact hpow k
    | negSucc k => rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, hpow_neg]
  have hsc : ∀ y : β, τ.SameCycle (e x) y ↔ ∃ w : α, y = e w ∧ σ.SameCycle x w := fun y ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨(σ ^ i) x, (hzpow i ▸ hi).symm, ⟨i, rfl⟩⟩,
     fun ⟨w, hy, ⟨i, hi⟩⟩ ↦ ⟨i, (hzpow i).trans (hi ▸ hy.symm)⟩⟩
  have hmem : e x ∈ τ.supportFinset ↔ x ∈ σ.supportFinset := by
    simp [mem_supportFinset_iff, hcomm x SameCycle.rfl, he.eq_iff]
  by_cases hx : x ∈ σ.supportFinset
  · have hsupp : (τ.cycleOf (e x)).supportFinset = (σ.cycleOf x).supportFinset.image e := by
      ext y
      simp only [mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp (hmem.mpr hx)),
        mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hx), Finset.mem_image]
      rw [hsc y]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, h, hw.symm⟩, fun ⟨w, h, hw⟩ ↦ ⟨w, hw.symm, h⟩⟩
    have hcard : (τ.cycleOf (e x)).supportFinset.card = (σ.cycleOf x).supportFinset.card := by
      rw [hsupp, Finset.card_image_of_injective _ he]
    rw [fullCycleOf_of_mem_support (hmem.mpr hx), fullCycleOf_of_mem_support hx, Cycle.map_coe,
      Cycle.coe_eq_coe]
    have hlist : τ.toList (e x) = (σ.toList x).map e := by
      apply List.ext_getElem
      · simp [hcard]
      · intro k hk _
        rw [getElem_toList, List.getElem_map, getElem_toList, hpow]
    rw [hlist]
  · rw [fullCycleOf_of_notMem_support (mt hmem.mp hx), fullCycleOf_of_notMem_support hx,
      Cycle.map_coe, List.map_singleton]

/-- Conjugating a permutation by an equivalence `e : α ≃ β` maps `fullCycleOf` via `Cycle.map e`.
-/
theorem fullCycleOf_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    (e.permCongr σ).fullCycleOf (e x) = (σ.fullCycleOf x).map e :=
  fullCycleOf_of_comm e.injective σ (e.permCongr σ) x fun _ _ ↦ by simp

/-- The finset of all cycles of a permutation `σ`, including `1`-cycles for fixed points. -/
def allCycles (σ : Equiv.Perm α) : Finset (Cycle α) :=
  Finset.univ.image (fullCycleOf σ)

theorem allCycles_def (σ : Equiv.Perm α) : σ.allCycles = Finset.univ.image σ.fullCycleOf := by
  rfl

@[simp]
theorem mem_allCycles_iff {σ : Equiv.Perm α} {c : Cycle α} :
    c ∈ σ.allCycles ↔ ∃ x : α, σ.fullCycleOf x = c := by
  simp [allCycles]

/-- For every `x : α`, `σ.fullCycleOf x` belongs to `σ.allCycles`. -/
theorem fullCycleOf_mem_allCycles (σ : Equiv.Perm α) (x : α) : σ.fullCycleOf x ∈ σ.allCycles :=
  mem_allCycles_iff.mpr ⟨x, rfl⟩

/-- Every cycle in `σ.allCycles` has no duplicate elements. -/
theorem nodup_of_mem_allCycles {σ : Equiv.Perm α} {c : Cycle α} (hc : c ∈ σ.allCycles) :
    c.Nodup := by
  obtain ⟨x, rfl⟩ := mem_allCycles_iff.mp hc
  exact σ.nodup_fullCycleOf x

/-- Every element `x : α` belongs to a unique cycle in `σ.allCycles`, namely `σ.fullCycleOf x`. -/
theorem existsUnique_mem_allCycles (σ : Equiv.Perm α) (x : α) :
    ∃! c ∈ σ.allCycles, x ∈ c := by
  refine ⟨σ.fullCycleOf x, ⟨σ.fullCycleOf_mem_allCycles x, mem_fullCycleOf_iff.mpr SameCycle.rfl⟩,
    ?_⟩
  rintro c ⟨hc, hxc⟩
  obtain ⟨y, rfl⟩ := mem_allCycles_iff.mp hc
  exact fullCycleOf_eq_iff.mpr (mem_fullCycleOf_iff.mp hxc)

/-- Every cycle `c ∈ σ.allCycles` admits a cyclic enumeration `e : Fin (m + 1) ≃ { y : α // y ∈ c }`
presenting `c` as `List.ofFn (fun j ↦ (e j).1)` with `σ (e j.castSucc).1 = (e j.succ).1` and
`σ (e (Fin.last m)).1 = (e 0).1`. -/
theorem exists_finEquiv_of_mem_allCycles {σ : Equiv.Perm α} {c : Cycle α} (hc : c ∈ σ.allCycles) :
    ∃ (m : ℕ) (e : Fin (m + 1) ≃ { y : α // y ∈ c }),
      c = ((List.ofFn fun j : Fin (m + 1) ↦ (e j).val) : Cycle α) ∧
        (∀ j : Fin m, σ (e j.castSucc).val = (e j.succ).val) ∧
        σ (e (Fin.last m)).val = (e 0).val := by
  obtain ⟨x, rfl⟩ := mem_allCycles_iff.mp hc
  by_cases hx : x ∈ σ.supportFinset
  · set l := σ.toList x
    have hl_len : 2 ≤ l.length := two_le_length_toList_iff_mem_supportFinset.mpr hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, l.length = m + 1 := ⟨l.length - 1, by omega⟩
    have hnd : l.Nodup := σ.nodup_toList x
    have hmem_iff : ∀ y : α, y ∈ σ.fullCycleOf x ↔ y ∈ l := fun y ↦ by
      rw [fullCycleOf_of_mem_support hx, Cycle.mem_coe_iff]
    let e : Fin (m + 1) ≃ { y : α // y ∈ σ.fullCycleOf x } :=
      { toFun := fun j ↦ ⟨l[j.val]'(by omega), (hmem_iff _).mpr (List.getElem_mem _)⟩
        invFun := fun y ↦ ⟨l.idxOf y.val, by
          have := List.idxOf_lt_length_of_mem ((hmem_iff y.val).mp y.property); omega⟩
        left_inv := fun j ↦ Fin.ext (hnd.idxOf_getElem j.val (by omega))
        right_inv := fun y ↦ Subtype.ext (List.getElem_idxOf _) }
    refine ⟨m, e, ?_, ?_, ?_⟩
    · refine (fullCycleOf_of_mem_support hx).trans ?_
      congr 1
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hm
      · intro k hk₁ hk₂
        rw [List.getElem_ofFn]; rfl
    · intro j
      change σ (l[j.castSucc.val]'(by omega)) = l[j.succ.val]'(by omega)
      rw [getElem_toList, getElem_toList, Fin.val_succ, pow_succ', mul_apply, Fin.val_castSucc]
    · change σ (l[(Fin.last m).val]'(by omega)) = l[(0 : Fin (m + 1)).val]'(by omega)
      rw [getElem_toList, getElem_toList, Fin.val_last, Fin.val_zero, pow_zero, coe_one, id_eq,
        ← mul_apply, ← pow_succ']
      have hord : orderOf (σ.cycleOf x) = m + 1 := by
        rw [(σ.isCycle_cycleOf (mem_supportFinset_iff.mp hx)).orderOf, ← length_toList, hm]
      rw [← cycleOf_pow_apply_self σ x (m + 1), ← hord, pow_orderOf_eq_one, coe_one, id_eq]
  · have hfix : σ x = x := notMem_supportFinset_iff.mp hx
    have hmem_iff : ∀ y : α, y ∈ σ.fullCycleOf x ↔ y = x := fun y ↦ by
      rw [fullCycleOf_of_notMem_support hx, Cycle.mem_coe_iff, List.mem_singleton]
    let e : Fin 1 ≃ { y : α // y ∈ σ.fullCycleOf x } :=
      { toFun := fun _ ↦ ⟨x, (hmem_iff x).mpr rfl⟩
        invFun := fun _ ↦ 0
        left_inv := fun j ↦ Subsingleton.elim 0 j
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext ((hmem_iff y).mp hy).symm }
    exact ⟨0, e, (fullCycleOf_of_notMem_support hx).trans rfl, fun j ↦ Fin.elim0 j,
      by simp [e, hfix]⟩

/-- Conjugating a permutation by `e : α ≃ β` transforms `allCycles` via `Cycle.map e`. -/
theorem allCycles_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).allCycles = σ.allCycles.image (Cycle.map e) := by
  ext c
  simp only [mem_allCycles_iff, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨σ.fullCycleOf x, ⟨x, rfl⟩, (fullCycleOf_permCongr e σ x).symm⟩
  · rintro ⟨d, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, fullCycleOf_permCongr e σ x⟩

end FullCycles

/-- The cycles of the identity permutation on `α` are the `1`-cycles `[x]` for `x : α`. -/
theorem allCycles_one (α : Type*) [Fintype α] [DecidableEq α] :
    (1 : Equiv.Perm α).allCycles = Finset.univ.image (fun x ↦ (([x] : List α) : Cycle α)) := by
  ext c
  simp [allCycles]

section OptionCycles

/-- Equivalence decomposing `σ : Equiv.Perm (Option α)` into `(σ.symm none, τ)` with
`σ = τ.optionCongr * Equiv.swap (σ.symm none) none`. -/
noncomputable def decomposePermOption (α : Type*) [DecidableEq α] :
    Equiv.Perm (Option α) ≃ Option α × Equiv.Perm α where
  toFun σ := (σ.symm none, Equiv.removeNone (σ * Equiv.swap none (σ.symm none)))
  invFun p := p.2.optionCongr * Equiv.swap p.1 none
  left_inv σ := by
    set x := σ.symm none
    have hnone : (σ * Equiv.swap none x) none = none := by simp [x]
    have hrem := map_equiv_removeNone (σ * Equiv.swap none x)
    rw [hnone, Equiv.swap_self] at hrem
    change (Equiv.removeNone (σ * Equiv.swap none x)).optionCongr * Equiv.swap x none = σ
    rw [hrem, show Equiv.refl (Option α) = (1 : Equiv.Perm (Option α)) from rfl, one_mul,
      Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]
  right_inv p := by
    rcases p with ⟨x, τ⟩
    have hsym : (τ.optionCongr * Equiv.swap x none).symm none = x := by
      apply (τ.optionCongr * Equiv.swap x none).injective
      rw [Equiv.apply_symm_apply, mul_apply, Equiv.swap_apply_left,
        Equiv.optionCongr_apply, Option.map_none]
    change ((τ.optionCongr * Equiv.swap x none).symm none,
      Equiv.removeNone (τ.optionCongr * Equiv.swap x none *
        Equiv.swap none ((τ.optionCongr * Equiv.swap x none).symm none))) = (x, τ)
    rw [hsym, Equiv.swap_comm none x, mul_assoc, Equiv.swap_mul_self, mul_one]
    exact Prod.ext rfl (Equiv.optionCongr_injective (by simp))

@[simp]
theorem decomposePermOption_symm_apply {α : Type*} [DecidableEq α]
    (p : Option α × Equiv.Perm α) :
    (decomposePermOption α).symm p = p.2.optionCongr * Equiv.swap p.1 none := by
  rfl

private lemma optionSwap_pow_from_toList {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (i : α) :
    let σ : Equiv.Perm (Option α) := τ.optionCongr * Equiv.swap (some i) none
    ∀ k : ℕ, 1 ≤ k → k < (τ.toList i).length → (σ ^ (k + 1)) (some i) = some ((τ ^ k) i) := by
  intro σ k hk hkl
  have hne : ∀ m : ℕ, 1 ≤ m → m < (τ.toList i).length → (τ ^ m) i ≠ i := by
    intro m hm hml hmi
    have hget : (τ.toList i)[m] = (τ.toList i)[0]'(Nat.lt_trans hm hml) := by
      rw [getElem_toList, getElem_toList, pow_zero, coe_one, id_eq, hmi]
    have hinj := (τ.nodup_toList i).getElem_inj_iff.mp hget
    omega
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk1
    · simp [σ, sq, mul_apply]
    · have hklt : k < (τ.toList i).length := Nat.lt_of_succ_lt hkl
      have hσ_ne : ∀ w : α, w ≠ i → σ (some w) = some (τ w) := fun w hw ↦ by
        simp [σ, Equiv.swap_apply_of_ne_of_ne (Option.some_injective α |>.ne hw)
          (Option.some_ne_none w)]
      rw [pow_succ', mul_apply, ih hk1 hklt, hσ_ne _ (hne k hk1 hklt), ← mul_apply, ← pow_succ']

private lemma optionSwap_sameCycle_some_iff {α : Type*} [Finite α] [DecidableEq α]
    (τ : Equiv.Perm α) (i : α) :
    let σ : Equiv.Perm (Option α) := τ.optionCongr * Equiv.swap (some i) none
    ∀ x : α, σ.SameCycle (some i) (some x) ↔ τ.SameCycle i x := by
  let _ : Fintype α := Fintype.ofFinite α
  intro σ x
  have hσ_none : σ none = some (τ i) := by simp [σ]
  have hσ_i : σ (some i) = none := by simp [σ]
  have hσ_ne : ∀ w : α, w ≠ i → σ (some w) = some (τ w) := fun w hw ↦ by
    simp [σ, Equiv.swap_apply_of_ne_of_ne (Option.some_injective α |>.ne hw)
      (Option.some_ne_none w)]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := SameCycle.exists_nat_pow_eq ⟨k, hk⟩
    suffices ∀ n : ℕ, ∀ y : Option α, (σ ^ n) (some i) = y →
        y = none ∨ ∃ w : α, y = some w ∧ τ.SameCycle i w by
      rcases this m (some x) hm with h | ⟨w, hw, htw⟩
      · cases h
      · cases hw; exact htw
    intro n
    induction n with
    | zero =>
      intro y hy
      simp only [pow_zero, coe_one, id_eq] at hy
      exact Or.inr ⟨i, hy.symm, SameCycle.rfl⟩
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_apply] at hy
      rcases ih ((σ ^ n) (some i)) rfl with hn | ⟨w, hw, htw⟩
      · rw [hn, hσ_none] at hy
        exact Or.inr ⟨τ i, hy.symm, sameCycle_apply_right.mpr SameCycle.rfl⟩
      · rw [hw] at hy
        by_cases hwi : w = i
        · subst hwi; rw [hσ_i] at hy; exact Or.inl hy.symm
        · rw [hσ_ne w hwi] at hy
          exact Or.inr ⟨τ w, hy.symm, sameCycle_apply_right.mpr htw⟩
  · intro hix
    by_cases hxi : x = i
    · subst hxi; exact SameCycle.rfl
    · have hi : i ∈ τ.supportFinset := by
        rw [mem_supportFinset_iff]
        intro hfix
        exact hxi (hix.eq_of_left hfix).symm
      have hx_mem : x ∈ τ.toList i := mem_toList_iff.mpr ⟨hix, hi⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx_mem
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦
        hxi (by subst hk0; simp [getElem_toList])
      rw [getElem_toList]
      exact ⟨(k + 1 : ℕ), optionSwap_pow_from_toList τ i k hk1 hk⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Extending `τ : Equiv.Perm α` to `Option α` by fixing `none` adjoins the `1`-cycle `[none]` to
the mapped cycles of `τ`. -/
theorem allCycles_optionCongr (τ : Equiv.Perm α) :
    Equiv.Perm.allCycles (τ.optionCongr : Equiv.Perm (Option α)) =
      insert (([none] : List (Option α)) : Cycle (Option α))
        (τ.allCycles.image (Cycle.map some)) := by
  let τ' : Equiv.Perm (Option α) := τ.optionCongr
  have hnone : τ'.fullCycleOf none = (([none] : List (Option α)) : Cycle (Option α)) :=
    fullCycleOf_of_notMem_support (by simp [τ'])
  have hsome : ∀ x : α, τ'.fullCycleOf (some x) = (τ.fullCycleOf x).map some := fun x ↦
    fullCycleOf_of_comm (Option.some_injective α) τ τ' x fun _ _ ↦ rfl
  ext c
  simp only [mem_allCycles_iff, Finset.mem_insert, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨(_ | x), rfl⟩
    · exact Or.inl hnone
    · exact Or.inr ⟨τ.fullCycleOf x, ⟨x, rfl⟩, (hsome x).symm⟩
  · rintro (rfl | ⟨d, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨none, hnone⟩
    · exact ⟨some x, hsome x⟩

/-- Splicing `none` after `some i` via `τ.optionCongr * Equiv.swap (some i) none` inserts `none`
immediately after `some i` in the cycle of `τ` containing `i`. -/
theorem exists_optionSwap_fullCycleOf_some (τ : Equiv.Perm α) (i : α) :
    ∃ r : List α, i ∉ r ∧ ((i :: r : List α) : Cycle α) = τ.fullCycleOf i ∧
      Equiv.Perm.fullCycleOf
          (τ.optionCongr * Equiv.swap (some i) none : Equiv.Perm (Option α)) (some i) =
        ((some i :: none :: r.map some : List (Option α)) : Cycle (Option α)) := by
  set σ : Equiv.Perm (Option α) := τ.optionCongr * Equiv.swap (some i) none
  have hσ_i : σ (some i) = none := by simp [σ]
  have hmem_si : some i ∈ σ.supportFinset := by simp [mem_supportFinset_iff, hσ_i]
  by_cases hi : i ∈ τ.supportFinset
  · have hsupp_σ : (σ.cycleOf (some i)).supportFinset =
        insert none ((τ.cycleOf i).supportFinset.image some) := by
      ext (_ | a)
      · simp only [mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hmem_si),
          Finset.mem_insert, Finset.mem_image, Option.some_ne_none, and_false,
          exists_false, or_false, iff_true]
        exact ⟨1, by simp [σ]⟩
      · simp only [mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hmem_si),
          Finset.mem_insert, Finset.mem_image, Option.some.injEq, Option.some_ne_none,
          false_or, exists_eq_right]
        rw [optionSwap_sameCycle_some_iff τ i a,
          mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hi)]
    cases hl : τ.toList i with
    | nil => exact absurd (toList_eq_nil_iff.mp hl) (not_not.mpr hi)
    | cons head r =>
      have hhead : head = i := by
        have hlen : 0 < (τ.toList i).length := by
          have := two_le_length_toList_iff_mem_supportFinset.mpr hi; omega
        have h0 : (τ.toList i)[0]'hlen = i := by simp [getElem_toList]
        simpa [hl] using h0
      subst hhead
      have hnd : (head :: r).Nodup := hl ▸ τ.nodup_toList head
      have hir : head ∉ r := (List.nodup_cons.mp hnd).1
      have hcard : (σ.cycleOf (some head)).supportFinset.card = (head :: r).length + 1 := by
        rw [hsupp_σ, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (Option.some_injective α), ← length_toList, hl]
      have hlist : σ.toList (some head) = some head :: none :: r.map some := by
        apply List.ext_getElem
        · simp [hcard]
        · intro k hk _
          rw [getElem_toList]
          rcases k with _ | _ | k
          · simp
          · simpa using hσ_i
          · have hk' : k + 1 < (τ.toList head).length := by
              rw [hl]; simpa [hcard] using hk
            have hpow := optionSwap_pow_from_toList τ head (k + 1) (by omega) hk'
            rw [show k + 1 + 1 = k + 2 from rfl] at hpow
            rw [hpow]
            have hget : (τ.toList head)[k + 1] = (τ ^ (k + 1)) head :=
              getElem_toList τ head _ hk'
            simp [hl, ← hget]
      refine ⟨r, hir, ?_, ?_⟩
      · rw [fullCycleOf_of_mem_support hi, hl]
      · rw [fullCycleOf_of_mem_support hmem_si, hlist]
  · have hsupp2 : (σ.cycleOf (some i)).supportFinset = {some i, none} := by
      ext (_ | a)
      · simp only [mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hmem_si),
          Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
        exact ⟨1, by simp [σ]⟩
      · simp only [mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hmem_si),
          Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Option.some_ne_none,
          or_false]
        rw [optionSwap_sameCycle_some_iff τ i a]
        have hfix : τ i = i := notMem_supportFinset_iff.mp hi
        exact ⟨fun h ↦ (h.eq_of_left hfix).symm, fun h ↦ h ▸ SameCycle.rfl⟩
    have hcard2 : (σ.cycleOf (some i)).supportFinset.card = 2 := by
      rw [hsupp2, Finset.card_pair (Option.some_ne_none i)]
    have hlist : σ.toList (some i) = [some i, none] := by
      apply List.ext_getElem
      · rw [length_toList, hcard2]; rfl
      · intro k hk _
        rw [getElem_toList]
        have hk2 : k < 2 := by simpa [hcard2] using hk
        rcases k with _ | _ | _ <;> simp [hσ_i]; omega
    exact ⟨[], List.not_mem_nil, (fullCycleOf_of_notMem_support hi).symm, by
      rw [fullCycleOf_of_mem_support hmem_si, hlist]; rfl⟩

/-- The cycles of `τ.optionCongr * Equiv.swap (some i) none` consist of the merged cycle containing
`some i` and `none` together with all cycles of `τ` distinct from `τ.fullCycleOf i`. -/
theorem allCycles_optionSwap (τ : Equiv.Perm α) (i : α) :
    let σ : Equiv.Perm (Option α) := τ.optionCongr * Equiv.swap (some i) none
    σ.allCycles = insert (σ.fullCycleOf (some i))
      ((τ.allCycles.erase (τ.fullCycleOf i)).image (Cycle.map some)) := by
  intro σ
  have hsi_none : σ.SameCycle (some i) none := ⟨1, by simp [σ]⟩
  have hnot : ∀ x : α, ¬τ.SameCycle i x → σ.fullCycleOf (some x) = (τ.fullCycleOf x).map some :=
    fun x hix ↦ fullCycleOf_of_comm (Option.some_injective α) τ σ x fun w hxw ↦ by
      have hwi : w ≠ i := fun h ↦ hix (h ▸ hxw).symm
      simp [σ, Equiv.swap_apply_of_ne_of_ne (Option.some_injective α |>.ne hwi)
        (Option.some_ne_none w)]
  ext c
  simp only [mem_allCycles_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨(_ | x), rfl⟩
    · exact Or.inl (fullCycleOf_eq_iff.mpr hsi_none.symm)
    · by_cases hix : τ.SameCycle i x
      · exact Or.inl (fullCycleOf_eq_iff.mpr ((optionSwap_sameCycle_some_iff τ i x).mpr hix).symm)
      · exact Or.inr ⟨τ.fullCycleOf x, ⟨fun h ↦ hix (fullCycleOf_eq_iff.mp h).symm, x, rfl⟩,
          (hnot x hix).symm⟩
  · rintro (rfl | ⟨d, ⟨hd_ne, x, rfl⟩, rfl⟩)
    · exact ⟨some i, rfl⟩
    · exact ⟨some x, hnot x fun h ↦ hd_ne (fullCycleOf_eq_iff.mpr h.symm)⟩

end OptionCycles

section SumCycles

/-- The cycles of a block-diagonal permutation `Equiv.sumCongr τ₁ τ₂` on `α ⊕ β` are the disjoint
union of the `Sum.inl`-mapped cycles of `τ₁` and the `Sum.inr`-mapped cycles of `τ₂`. -/
theorem allCycles_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β) :
    Equiv.Perm.allCycles (Equiv.sumCongr τ₁ τ₂ : Equiv.Perm (α ⊕ β)) =
      τ₁.allCycles.image (Cycle.map Sum.inl) ∪ τ₂.allCycles.image (Cycle.map Sum.inr) := by
  let τ : Equiv.Perm (α ⊕ β) := Equiv.sumCongr τ₁ τ₂
  have hinl : ∀ a : α, τ.fullCycleOf (Sum.inl a) = (τ₁.fullCycleOf a).map Sum.inl := fun a ↦
    fullCycleOf_of_comm Sum.inl_injective τ₁ τ a fun _ _ ↦ rfl
  have hinr : ∀ b : β, τ.fullCycleOf (Sum.inr b) = (τ₂.fullCycleOf b).map Sum.inr := fun b ↦
    fullCycleOf_of_comm Sum.inr_injective τ₂ τ b fun _ _ ↦ rfl
  ext c
  simp only [mem_allCycles_iff, Finset.mem_union, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨(a | b), rfl⟩
    · exact Or.inl ⟨τ₁.fullCycleOf a, ⟨a, rfl⟩, (hinl a).symm⟩
    · exact Or.inr ⟨τ₂.fullCycleOf b, ⟨b, rfl⟩, (hinr b).symm⟩
  · rintro (⟨d, ⟨a, rfl⟩, rfl⟩ | ⟨d, ⟨b, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl a, hinl a⟩
    · exact ⟨Sum.inr b, hinr b⟩

end SumCycles

end Equiv.Perm
