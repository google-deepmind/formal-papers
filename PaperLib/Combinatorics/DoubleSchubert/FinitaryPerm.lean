module

public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import Mathlib.Data.List.Intervals
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import PaperLib.GroupTheory.Perm.BruhatCover

/-!
# Finitary Permutations of $\mathbb{N}_0$, Coxeter Structure, Right Weak Order, and Lehmer Codes

This module develops the Coxeter-combinatorial foundation for `SymmInf := Equiv.Perm.finitary ℕ` on
$\mathbb{N}_0$: finite symmetric subgroups `symmSubgroup n` (`Equiv.Perm (Fin n)` via
`TauCeti.permCoxeterSystem n`), longest elements $w_0(n)$, inversions, Coxeter length, cover laws,
the right weak partial order $\le_R$ with simple-reflection cover chains and lower-set finiteness,
and the Lehmer code bijection $S_\infty \simeq (\mathbb{N}_0 \to_0 \mathbb{N}_0)$.

## Main declarations

- `SymmInf`, `swapPerm`, `simpleReflection`, `wordProd`, `symmSubgroup`, `ofPermFin`,
  `symmSubgroupEquivPermFin`, `longestPerm`, `longestPerm_mul_longestPerm_succ`.
- `inversionFinset`, `coxeterLength`, `exists_reduced_word`, `coxeterLength_ofPermFin`,
  `coxeterLength_eq_permCoxeterSystem_length`, `coxeterLength_inv_mul_longestPerm_add`,
  `coxeterLength_mul_simpleReflection_of_lt`, `coxeterLength_mul_simpleReflection_of_gt`,
  `coxeterLength_mul_swapPerm_eq_add_one_iff`.
- `RightWeakLE`, `rightWeakPartialOrder`, `rightWeakLE_iff_reflTransGen`,
  `mem_of_wordProd_eq_of_reduced`, `mem_symmSubgroup_of_rightWeakLE`, `finite_setOf_rightWeakLE`.
- `lehmerCode`, `lehmerCodeEquiv`, `lehmerCode_mul_simpleReflection_of_lt`,
  `coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le`,
  `lehmerCode_longestPerm_of_le`, `lehmerCode_longestPerm_of_gt`.

## References

* Matthew J. Samuel, *A Molev-Sagan type formula for double Schubert polynomials*,
  arXiv:2401.11060 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

open TauCeti

/-- The finitary symmetric group $S_\infty$ on $\mathbb{N}_0$. -/
abbrev SymmInf : Type := Equiv.Perm.finitary ℕ

section GeneratorsAndSubgroups

/-- The transposition $t_{a, b} \in S_\infty$ exchanging $a$ and $b$. -/
def swapPerm (a b : ℕ) : SymmInf :=
  ⟨Equiv.swap a b, Equiv.Perm.mem_finitary.mpr <|
    TauCeti.finite_compl_fixedBy_of_eventually_eq_self
      ⟨max a b + 1, fun _ hi ↦ Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩⟩

theorem swapPerm_def (a b : ℕ) : swapPerm a b = ⟨Equiv.swap a b, (swapPerm a b).property⟩ := rfl

@[simp, grind =] theorem coe_swapPerm (a b : ℕ) : (swapPerm a b : Equiv.Perm ℕ) = Equiv.swap a b :=
  rfl

@[simp, grind =] theorem swapPerm_self (a : ℕ) : swapPerm a a = 1 := Subtype.ext (Equiv.swap_self a)

/-- Commutativity of transpositions $t_{a,b} = t_{b,a}$. -/
theorem swapPerm_comm (a b : ℕ) : swapPerm a b = swapPerm b a := Subtype.ext (Equiv.swap_comm a b)

@[simp] theorem swapPerm_mul_self (a b : ℕ) : swapPerm a b * swapPerm a b = 1 :=
  Subtype.ext (Equiv.swap_mul_self a b)

@[simp] theorem swapPerm_inv (a b : ℕ) : (swapPerm a b)⁻¹ = swapPerm a b :=
  Subtype.ext (Equiv.swap_inv a b)

/-- Evaluation of $t_{a,b}$ at $a$ gives $b$. -/
theorem swapPerm_apply_left (a b : ℕ) : (swapPerm a b : Equiv.Perm ℕ) a = b :=
  Equiv.swap_apply_left a b

/-- Evaluation of $t_{a,b}$ at $b$ gives $a$. -/
theorem swapPerm_apply_right (a b : ℕ) : (swapPerm a b : Equiv.Perm ℕ) b = a :=
  Equiv.swap_apply_right a b

/-- A transposition $t_{a,b}$ fixes every $i \notin \{a, b\}$. -/
theorem swapPerm_apply_of_ne_of_ne {a b i : ℕ} (ha : i ≠ a) (hb : i ≠ b) :
    (swapPerm a b : Equiv.Perm ℕ) i = i := Equiv.swap_apply_of_ne_of_ne ha hb

/-- The adjacent simple reflection $s_i = t_{i, i+1} \in S_\infty$. -/
def simpleReflection (i : ℕ) : SymmInf := swapPerm i (i + 1)

theorem simpleReflection_def (i : ℕ) : simpleReflection i = swapPerm i (i + 1) := rfl

@[simp, grind =] theorem coe_simpleReflection (i : ℕ) :
    (simpleReflection i : Equiv.Perm ℕ) = Equiv.swap i (i + 1) := rfl

@[simp] theorem simpleReflection_mul_self (i : ℕ) : simpleReflection i * simpleReflection i = 1 :=
  swapPerm_mul_self i (i + 1)

@[simp] theorem simpleReflection_inv (i : ℕ) : (simpleReflection i)⁻¹ = simpleReflection i :=
  swapPerm_inv i (i + 1)

/-- Evaluation of $s_i$ at $i$ gives $i + 1$. -/
theorem simpleReflection_apply_self (i : ℕ) : (simpleReflection i : Equiv.Perm ℕ) i = i + 1 :=
  Equiv.swap_apply_left i (i + 1)

/-- Evaluation of $s_i$ at $i + 1$ gives $i$. -/
theorem simpleReflection_apply_succ (i : ℕ) : (simpleReflection i : Equiv.Perm ℕ) (i + 1) = i :=
  Equiv.swap_apply_right i (i + 1)

/-- A simple reflection $s_i$ fixes every $k \notin \{i, i + 1\}$. -/
theorem simpleReflection_apply_of_ne {i k : ℕ} (h₁ : k ≠ i) (h₂ : k ≠ i + 1) :
    (simpleReflection i : Equiv.Perm ℕ) k = k := Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- The finitary symmetric group $S_\infty$ is nontrivial. -/
instance instNontrivialSymmInf : Nontrivial SymmInf :=
  ⟨⟨1, simpleReflection 0, fun h ↦ by
    have := congrArg (fun w : SymmInf ↦ (w : Equiv.Perm ℕ) 0) h; simp at this⟩⟩

/-- Distant simple reflections with $|i - j| \ge 2$ commute. -/
theorem simpleReflection_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    simpleReflection i * simpleReflection j = simpleReflection j * simpleReflection i := by
  ext x; simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    coe_simpleReflection, Equiv.swap_apply_def]; split_ifs <;> omega

/-- Adjacent simple reflections satisfy $s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}$. -/
theorem simpleReflection_braid (i : ℕ) :
    simpleReflection i * simpleReflection (i + 1) * simpleReflection i =
      simpleReflection (i + 1) * simpleReflection i * simpleReflection (i + 1) := by
  ext x; simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    coe_simpleReflection, Equiv.swap_apply_def]; split_ifs <;> omega

/-- The product in $S_\infty$ of the simple reflections indexed by a list $L$. -/
def wordProd (L : List ℕ) : SymmInf := (L.map simpleReflection).prod

theorem wordProd_def (L : List ℕ) : wordProd L = (L.map simpleReflection).prod := rfl

@[simp, grind =] theorem wordProd_nil : wordProd [] = 1 := rfl

@[simp, grind =] theorem wordProd_cons (i : ℕ) (L : List ℕ) :
    wordProd (i :: L) = simpleReflection i * wordProd L := rfl

/-- Word product of a singleton `[i]` is $s_i$. -/
theorem wordProd_singleton (i : ℕ) : wordProd [i] = simpleReflection i := by simp

@[simp, grind =] theorem wordProd_append (L₁ L₂ : List ℕ) :
    wordProd (L₁ ++ L₂) = wordProd L₁ * wordProd L₂ := by simp [wordProd]

@[simp] theorem wordProd_reverse (L : List ℕ) : wordProd L.reverse = (wordProd L)⁻¹ := by
  induction L with | nil => simp | cons _ _ ih => simp [ih, mul_inv_rev]

/-- Action of the rising-index simple-reflection product $s_a s_{a+1} \cdots s_{a+d-1}$. -/
theorem wordProd_Ico_add_apply (a d i : ℕ) :
    (wordProd (List.Ico a (a + d)) : Equiv.Perm ℕ) i =
      if i < a then i else if i < a + d then i + 1 else if i = a + d then a else i := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.add_zero, List.Ico.self_empty, wordProd_nil, Subgroup.coe_one,
      Equiv.Perm.coe_one, id_eq]; split_ifs <;> omega
  | succ d ih =>
    rw [Nat.add_succ, List.Ico.succ_top (Nat.le_add_right a d), wordProd_append,
      wordProd_singleton, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      coe_simpleReflection, Equiv.swap_apply_def]
    by_cases h1 : i = a + d
    · rw [ite_eq_left h1, ih (a + d + 1)]; split_ifs <;> omega
    · rw [ite_eq_right h1]; by_cases h2 : i = a + d + 1
      · rw [ite_eq_left h2, ih (a + d)]; split_ifs <;> omega
      · rw [ite_eq_right h2, ih i]; split_ifs <;> omega

/-- The finite symmetric subgroup $S_n \le S_\infty$ of permutations fixing all $i \ge n$. -/
def symmSubgroup (n : ℕ) : Subgroup SymmInf where
  carrier := {w : SymmInf | ∀ i ≥ n, (w : Equiv.Perm ℕ) i = i}
  one_mem' _ _ := rfl
  mul_mem' {u v} hu hv i hi := by simp [hv i hi, hu i hi]
  inv_mem' {u} hu i hi := ((u : Equiv.Perm ℕ).inv_eq_iff_eq).mpr (hu i hi).symm

@[simp, grind =] theorem mem_symmSubgroup_iff {n : ℕ} {w : SymmInf} :
    w ∈ symmSubgroup n ↔ ∀ i ≥ n, (w : Equiv.Perm ℕ) i = i := Iff.rfl

/-- Monotonicity of finite symmetric subgroups $S_m \le S_n$ for $m \le n$. -/
theorem symmSubgroup_mono {m n : ℕ} (h : m ≤ n) : symmSubgroup m ≤ symmSubgroup n :=
  fun _ hw i hi ↦ hw i (le_trans h hi)

/-- Every $w \in S_n$ preserves the initial segment $\{0, \dots, n - 1\}$. -/
theorem apply_lt_of_mem_symmSubgroup {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    {i : ℕ} (hi : i < n) : (w : Equiv.Perm ℕ) i < n := by
  by_contra! hge; exact absurd ((w : Equiv.Perm ℕ).injective (hw _ hge)) (by omega)

/-- Every finitary permutation belongs to $S_n$ for some $n$. -/
theorem exists_mem_symmSubgroup (w : SymmInf) : ∃ n, w ∈ symmSubgroup n :=
  TauCeti.eventually_eq_self_of_finite_compl_fixedBy (Equiv.Perm.mem_finitary.mp w.property)

/-- Every finite subset of $S_\infty$ lies in $S_n$ for some $n \in \mathbb{N}_0$. -/
theorem exists_finset_subset_symmSubgroup (S : Finset SymmInf) :
    ∃ n, ∀ w ∈ S, w ∈ symmSubgroup n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert w S _ ih =>
    obtain ⟨n₁, hn₁⟩ := exists_mem_symmSubgroup w; obtain ⟨n₂, hn₂⟩ := ih
    exact ⟨max n₁ n₂, fun u hu ↦ (Finset.mem_insert.mp hu).elim
      (fun h ↦ h ▸ symmSubgroup_mono (le_max_left n₁ n₂) hn₁)
      (fun huS ↦ symmSubgroup_mono (le_max_right n₁ n₂) (hn₂ u huS))⟩

/-- Membership criterion $s_i \in S_n \iff i + 1 < n$. -/
theorem simpleReflection_mem_symmSubgroup_iff (i n : ℕ) :
    simpleReflection i ∈ symmSubgroup n ↔ i + 1 < n := by
  rw [mem_symmSubgroup_iff]; refine ⟨fun h ↦ by_contra fun _ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · have := h (i + 1) (by omega); rw [simpleReflection_apply_succ] at this; omega
  · exact simpleReflection_apply_of_ne (by omega) (by omega)

/-- Transpositions $t_{a, b}$ with $a, b < n$ belong to $S_n$. -/
theorem swapPerm_mem_symmSubgroup {a b n : ℕ} (ha : a < n) (hb : b < n) :
    swapPerm a b ∈ symmSubgroup n := fun _ hi ↦ swapPerm_apply_of_ne_of_ne (by omega) (by omega)

/-- Word products of letters with $i + 1 < n$ belong to $S_n$. -/
theorem wordProd_mem_symmSubgroup {L : List ℕ} {n : ℕ} (hL : ∀ i ∈ L, i + 1 < n) :
    wordProd L ∈ symmSubgroup n := Subgroup.list_prod_mem _ fun w hw ↦ by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact (simpleReflection_mem_symmSubgroup_iff i n).mpr (hL i hi)

/-- The canonical embedding $\mathrm{Perm}(\mathrm{Fin}\,n) \to^* S_\infty$ extending by the
identity on $\{n, n + 1, \dots\}$. -/
def ofPermFin (n : ℕ) : Equiv.Perm (Fin n) →* SymmInf where
  toFun σ :=
    ⟨{ toFun := fun i ↦ if h : i < n then (σ ⟨i, h⟩).val else i
       invFun := fun i ↦ if h : i < n then (σ⁻¹ ⟨i, h⟩).val else i
       left_inv := fun i ↦ by by_cases hi : i < n <;> simp [hi]
       right_inv := fun i ↦ by by_cases hi : i < n <;> simp [hi] },
      Equiv.Perm.mem_finitary.mpr <| TauCeti.finite_compl_fixedBy_of_eventually_eq_self
        ⟨n, fun _ hi ↦ dite_eq_right (Nat.not_lt.mpr hi)⟩⟩
  map_one' := Subtype.ext <| Equiv.ext fun i ↦ by
    change (if h : i < n then ((1 : Equiv.Perm (Fin n)) ⟨i, h⟩).val else i) = i; split_ifs <;> rfl
  map_mul' σ τ := Subtype.ext <| Equiv.ext fun i ↦ by
    change (if h : i < n then ((σ * τ) ⟨i, h⟩).val else i) =
      if h : (if h' : i < n then (τ ⟨i, h'⟩).val else i) < n then
        (σ ⟨if h' : i < n then (τ ⟨i, h'⟩).val else i, h⟩).val
      else if h' : i < n then (τ ⟨i, h'⟩).val else i
    by_cases hi : i < n <;> simp [hi]

@[simp, grind =] theorem coe_ofPermFin (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    (ofPermFin n σ : Equiv.Perm ℕ) i = if h : i < n then (σ ⟨i, h⟩).val else i := rfl

/-- The image of `ofPermFin n` lands inside `symmSubgroup n`. -/
theorem ofPermFin_mem_symmSubgroup (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ofPermFin n σ ∈ symmSubgroup n := fun _ hi ↦ by simp [Nat.not_lt.mpr hi]

/-- Injectivity of `ofPermFin n`. -/
theorem ofPermFin_injective (n : ℕ) : Function.Injective (ofPermFin n) := fun _ _ h ↦ by
  ext ⟨i, hi⟩; simpa [hi] using congrArg (fun w : SymmInf ↦ (w : Equiv.Perm ℕ) i) h

/-- `ofPermFin n` sends the Coxeter simple generator `r` to `simpleReflection r.val`. -/
theorem ofPermFin_simple (n : ℕ) (r : Fin (n - 1)) :
    ofPermFin n ((TauCeti.permCoxeterSystem n).simple r) = simpleReflection r.val := by
  ext i; rw [coe_ofPermFin, TauCeti.permCoxeterSystem_simple, coe_simpleReflection]
  split_ifs with hi
  · exact TauCeti.BraidGroup.val_transposition_apply r ⟨i, hi⟩
  · exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm

@[simp] theorem ofPermFin_swap (n : ℕ) (a b : Fin n) :
    ofPermFin n (Equiv.swap a b) = swapPerm a.val b.val := by
  ext i; rw [coe_ofPermFin, coe_swapPerm]; split_ifs with hi
  · rw [Equiv.swap_apply_def, Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]
  · exact (Equiv.swap_apply_of_ne_of_ne (by have := a.isLt; omega) (by have := b.isLt; omega)).symm

/-- Compatibility of `ofPermFin n` with Coxeter word products. -/
theorem ofPermFin_wordProd (n : ℕ) (ω : List (Fin (n - 1))) :
    ofPermFin n ((TauCeti.permCoxeterSystem n).wordProd ω) = wordProd (ω.map Fin.val) := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map, wordProd, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun r _ ↦ ofPermFin_simple n r)

/-- The canonical group isomorphism $S_n \simeq^* \mathrm{Perm}(\mathrm{Fin}\,n)$ by restriction. -/
def symmSubgroupEquivPermFin (n : ℕ) : symmSubgroup n ≃* Equiv.Perm (Fin n) where
  toFun w :=
    { toFun := fun i ↦ ⟨(w.val : Equiv.Perm ℕ) i.val, apply_lt_of_mem_symmSubgroup w.property
        i.isLt⟩
      invFun := fun i ↦ ⟨((w.val⁻¹ : SymmInf) : Equiv.Perm ℕ) i.val,
        apply_lt_of_mem_symmSubgroup (inv_mem w.property) i.isLt⟩
      left_inv := fun _ ↦ Fin.ext (by simp)
      right_inv := fun _ ↦ Fin.ext (by simp) }
  invFun σ := ⟨ofPermFin n σ, ofPermFin_mem_symmSubgroup n σ⟩
  left_inv w := Subtype.ext <| Subtype.ext <| Equiv.ext fun i ↦ by
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, w.property i (Nat.le_of_not_lt hi)]
  right_inv _ := by ext ⟨_, _⟩; simp
  map_mul' _ _ := by ext ⟨_, _⟩; simp

@[simp, grind =] theorem symmSubgroupEquivPermFin_apply_val (n : ℕ) (w : symmSubgroup n)
    (i : Fin n) : (symmSubgroupEquivPermFin n w i).val = (w.val : Equiv.Perm ℕ) i.val := rfl

@[simp, grind =] theorem symmSubgroupEquivPermFin_symm_apply_coe (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((symmSubgroupEquivPermFin n).symm σ : SymmInf) = ofPermFin n σ := rfl

@[simp] theorem ofPermFin_symmSubgroupEquivPermFin (n : ℕ) (w : symmSubgroup n) :
    ofPermFin n (symmSubgroupEquivPermFin n w) = w.val :=
  congrArg Subtype.val ((symmSubgroupEquivPermFin n).left_inv w)

@[simp] theorem symmSubgroupEquivPermFin_ofPermFin (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    symmSubgroupEquivPermFin n ⟨ofPermFin n σ, ofPermFin_mem_symmSubgroup n σ⟩ = σ :=
  (symmSubgroupEquivPermFin n).right_inv σ

/-- The longest permutation $w_0(n) \in S_{n+1}$ reversing $\{0, \dots, n\}$. -/
def longestPerm (n : ℕ) : SymmInf := ofPermFin (n + 1) Fin.revPerm

theorem longestPerm_def (n : ℕ) : longestPerm n = ofPermFin (n + 1) Fin.revPerm := rfl

/-- The longest element $w_0(n)$ belongs to $S_{n+1}$. -/
theorem longestPerm_mem_symmSubgroup (n : ℕ) : longestPerm n ∈ symmSubgroup (n + 1) :=
  ofPermFin_mem_symmSubgroup (n + 1) Fin.revPerm

@[simp, grind =] theorem longestPerm_apply_of_le {n i : ℕ} (hi : i ≤ n) :
    (longestPerm n : Equiv.Perm ℕ) i = n - i := by simp [longestPerm, Nat.lt_succ_of_le hi]

@[simp, grind =] theorem longestPerm_apply_of_gt {n i : ℕ} (hi : n < i) :
    (longestPerm n : Equiv.Perm ℕ) i = i := by simp [longestPerm, Nat.not_lt.mpr hi]

@[simp] theorem longestPerm_mul_self (n : ℕ) : longestPerm n * longestPerm n = 1 := by
  ext i; by_cases hi : i ≤ n
  · simp [hi, show n - i ≤ n by omega]; omega
  · simp [Nat.lt_of_not_ge hi]

@[simp] theorem longestPerm_inv (n : ℕ) : (longestPerm n)⁻¹ = longestPerm n :=
  inv_eq_of_mul_eq_one_right (longestPerm_mul_self n)

@[simp] theorem longestPerm_zero : longestPerm 0 = 1 := by
  ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [Nat.pos_of_ne_zero, *]

/-- The longest element $w_0(1)$ equals $s_0$. -/
theorem longestPerm_one : longestPerm 1 = simpleReflection 0 := by
  ext i; by_cases hi : i ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> simp
  · rw [longestPerm_apply_of_gt (by omega), simpleReflection_apply_of_ne (by omega) (by omega)]

/-- The ratio $w_0(n) w_0(n + 1) = s_n s_{n-1} \cdots s_0$. -/
theorem longestPerm_mul_longestPerm_succ (n : ℕ) :
    longestPerm n * longestPerm (n + 1) = wordProd ((List.range (n + 1)).reverse) := by
  rw [eq_comm, ← inv_inj, ← wordProd_reverse, List.reverse_reverse, mul_inv_rev,
    longestPerm_inv, longestPerm_inv, ← List.Ico.zero_bot]
  ext i; have hIco := wordProd_Ico_add_apply 0 (n + 1) i; simp only [Nat.zero_add] at hIco
  rw [hIco, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hi : i ≤ n
  · have hni : (longestPerm n : Equiv.Perm ℕ) i = n - i := longestPerm_apply_of_le hi
    rw [hni, longestPerm_apply_of_le (by omega)]; split_ifs <;> omega
  · rcases eq_or_ne i (n + 1) with rfl | hne
    · have hni : (longestPerm n : Equiv.Perm ℕ) (n + 1) = n + 1 :=
        longestPerm_apply_of_gt (Nat.lt_succ_self n)
      rw [hni, longestPerm_apply_of_le le_rfl]; split_ifs <;> omega
    · have hni : (longestPerm n : Equiv.Perm ℕ) i = i := longestPerm_apply_of_gt (by omega)
      rw [hni, longestPerm_apply_of_gt (by omega)]; split_ifs <;> omega

end GeneratorsAndSubgroups

section InversionsAndCoxeterLength

private noncomputable def permBound (w : SymmInf) : ℕ :=
  @Nat.find (fun n ↦ w ∈ symmSubgroup n) (Classical.decPred _) (exists_mem_symmSubgroup w)

private theorem mem_symmSubgroup_permBound (w : SymmInf) : w ∈ symmSubgroup (permBound w) :=
  @Nat.find_spec (fun n ↦ w ∈ symmSubgroup n) (Classical.decPred _) (exists_mem_symmSubgroup w)

private theorem inversion_lt_of_mem_symmSubgroup {n i j : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) (hij : i < j)
    (hinv : (w : Equiv.Perm ℕ) j < (w : Equiv.Perm ℕ) i) : j < n := by
  by_contra! hnj; rw [hw j hnj] at hinv; rcases lt_or_ge i n with hin | hin
  · exact absurd (apply_lt_of_mem_symmSubgroup hw hin) (by omega)
  · rw [hw i hin] at hinv; omega

/-- The finite set of inversions $\{(i, j) \in \mathbb{N}_0^2 \mid i < j \wedge w(j) < w(i)\}$. -/
@[no_expose] noncomputable def inversionFinset (w : SymmInf) : Finset (ℕ × ℕ) :=
  (Finset.range (permBound w) ×ˢ Finset.range (permBound w)).filter fun p ↦
    p.1 < p.2 ∧ (w : Equiv.Perm ℕ) p.2 < (w : Equiv.Perm ℕ) p.1

@[simp, grind =] theorem mem_inversionFinset_iff {w : SymmInf} {p : ℕ × ℕ} :
    p ∈ inversionFinset w ↔ p.1 < p.2 ∧ (w : Equiv.Perm ℕ) p.2 < (w : Equiv.Perm ℕ) p.1 := by
  simp only [inversionFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦
    ⟨⟨h1.trans (inversion_lt_of_mem_symmSubgroup (mem_symmSubgroup_permBound w) h1 h2),
      inversion_lt_of_mem_symmSubgroup (mem_symmSubgroup_permBound w) h1 h2⟩, h1, h2⟩⟩

/-- Restriction of `inversionFinset w` to $\{0, \dots, n - 1\}^2$ for $w \in S_n$. -/
theorem inversionFinset_eq_filter_range {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    inversionFinset w = (Finset.range n ×ˢ Finset.range n).filter fun p ↦
      p.1 < p.2 ∧ (w : Equiv.Perm ℕ) p.2 < (w : Equiv.Perm ℕ) p.1 := by
  ext ⟨i, j⟩; simp only [mem_inversionFinset_iff, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans (inversion_lt_of_mem_symmSubgroup hw h1 h2),
    inversion_lt_of_mem_symmSubgroup hw h1 h2⟩, h1, h2⟩, fun h ↦ h.2⟩

/-- The Coxeter length $\ell(w) = \#\mathrm{Inv}(w)$ of $w \in S_\infty$. -/
noncomputable def coxeterLength (w : SymmInf) : ℕ := (inversionFinset w).card

theorem coxeterLength_def (w : SymmInf) : coxeterLength w = (inversionFinset w).card := rfl

/-- Exact length bridge between `ofPermFin n` and `TauCeti.permCoxeterSystem n`. -/
theorem coxeterLength_ofPermFin (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    coxeterLength (ofPermFin n σ) = (TauCeti.permCoxeterSystem n).length σ := by
  rw [coxeterLength_def, inversionFinset_eq_filter_range (ofPermFin_mem_symmSubgroup n σ),
    TauCeti.permCoxeterSystem_length_eq_card_inversion]
  refine Finset.card_bij (fun p hp ↦
    (⟨p.1, Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
     ⟨p.2, Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
    (fun ⟨i, j⟩ hp ↦ ?_) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ ?_) (fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hp ↦ ?_)
  · rcases Finset.mem_filter.mp hp with ⟨hmem, hij, hinv⟩
    rcases Finset.mem_product.mp hmem with ⟨hi, hj⟩; rw [Finset.mem_range] at hi hj
    rw [coe_ofPermFin, coe_ofPermFin, dite_eq_left hj, dite_eq_left hi] at hinv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, Fin.lt_def.mpr hinv⟩
  · simp only [Prod.mk.injEq, Fin.ext_iff] at h; exact Prod.ext h.1 h.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hp.1, by simpa [hi, hj] using hp.2⟩, rfl⟩

/-- Exact length bridge for $w \in S_n$ via `symmSubgroupEquivPermFin n`. -/
theorem coxeterLength_eq_permCoxeterSystem_length {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    coxeterLength w =
      (TauCeti.permCoxeterSystem n).length (symmSubgroupEquivPermFin n ⟨w, hw⟩) := by
  rw [← coxeterLength_ofPermFin n, ofPermFin_symmSubgroupEquivPermFin]

private theorem exists_common_symmSubgroup_two (u v : SymmInf) :
    ∃ n, u ∈ symmSubgroup n ∧ v ∈ symmSubgroup n := by
  obtain ⟨n₁, hn₁⟩ := exists_mem_symmSubgroup u; obtain ⟨n₂, hn₂⟩ := exists_mem_symmSubgroup v
  exact ⟨max n₁ n₂, symmSubgroup_mono (le_max_left _ _) hn₁,
    symmSubgroup_mono (le_max_right _ _) hn₂⟩

@[simp] theorem coxeterLength_one : coxeterLength 1 = 0 := by
  rw [← (ofPermFin 0).map_one, coxeterLength_ofPermFin, CoxeterSystem.length_one]

@[simp] theorem coxeterLength_eq_zero_iff {w : SymmInf} : coxeterLength w = 0 ↔ w = 1 := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [coxeterLength_eq_permCoxeterSystem_length hw, CoxeterSystem.length_eq_zero_iff]
  exact ⟨fun h ↦ by simpa [h] using (ofPermFin_symmSubgroupEquivPermFin n ⟨w, hw⟩).symm,
    fun h ↦ by subst h; simp⟩

@[simp] theorem coxeterLength_inv (w : SymmInf) : coxeterLength w⁻¹ = coxeterLength w := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [coxeterLength_eq_permCoxeterSystem_length (inv_mem hw),
    coxeterLength_eq_permCoxeterSystem_length hw,
    show symmSubgroupEquivPermFin n ⟨w⁻¹, inv_mem hw⟩ =
      (symmSubgroupEquivPermFin n ⟨w, hw⟩)⁻¹ from (symmSubgroupEquivPermFin n).map_inv ⟨w, hw⟩,
    CoxeterSystem.length_inv]

@[simp] theorem coxeterLength_simpleReflection (i : ℕ) :
    coxeterLength (simpleReflection i) = 1 := by
  let r : Fin ((i + 2) - 1) := ⟨i, by omega⟩
  rw [show simpleReflection i = ofPermFin (i + 2) ((TauCeti.permCoxeterSystem (i + 2)).simple r)
    from (ofPermFin_simple (i + 2) r).symm, coxeterLength_ofPermFin, CoxeterSystem.length_simple]

/-- Coxeter length on $S_\infty$ is subadditive under multiplication. -/
theorem coxeterLength_mul_le (u v : SymmInf) :
    coxeterLength (u * v) ≤ coxeterLength u + coxeterLength v := by
  obtain ⟨n, hu, hv⟩ := exists_common_symmSubgroup_two u v
  rw [coxeterLength_eq_permCoxeterSystem_length (mul_mem hu hv),
    coxeterLength_eq_permCoxeterSystem_length hu, coxeterLength_eq_permCoxeterSystem_length hv,
    show (⟨u * v, mul_mem hu hv⟩ : symmSubgroup n) = ⟨u, hu⟩ * ⟨v, hv⟩ from rfl, map_mul]
  exact CoxeterSystem.length_mul_le _ _ _

/-- Length bound $\ell(\mathrm{wordProd}\,L) \le |L|$. -/
theorem coxeterLength_wordProd_le (L : List ℕ) : coxeterLength (wordProd L) ≤ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have := coxeterLength_mul_le (simpleReflection i) (wordProd L)
    rw [coxeterLength_simpleReflection] at this; rw [wordProd_cons, List.length_cons]; omega

/-- Every $w \in S_n$ admits a reduced word supported below $n$. -/
theorem exists_reduced_word_of_mem_symmSubgroup {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    ∃ L : List ℕ, wordProd L = w ∧ L.length = coxeterLength w ∧ ∀ r ∈ L, r + 1 < n := by
  obtain ⟨ω, hred, hω⟩ :=
    (TauCeti.permCoxeterSystem n).exists_isReduced (symmSubgroupEquivPermFin n ⟨w, hw⟩)
  refine ⟨ω.map Fin.val, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [← ofPermFin_wordProd, ← hω, ofPermFin_symmSubgroupEquivPermFin]
  · rw [List.length_map, ← hred.eq, ← hω, coxeterLength_eq_permCoxeterSystem_length hw]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; omega

/-- Every $w \in S_\infty$ admits a reduced word of length $\ell(w)$. -/
theorem exists_reduced_word (w : SymmInf) :
    ∃ L : List ℕ, wordProd L = w ∧ L.length = coxeterLength w := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  obtain ⟨L, hprod, hlen, _⟩ := exists_reduced_word_of_mem_symmSubgroup hw; exact ⟨L, hprod, hlen⟩

private theorem lift_swapPerm (w : SymmInf) {a b : ℕ} (hab : a < b) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)) (fa fb : Fin n),
      fa.val = a ∧ fb.val = b ∧ fa < fb ∧ (∀ x : Fin n, (σ x).val = (w : Equiv.Perm ℕ) x.val) ∧
      coxeterLength w = (TauCeti.permCoxeterSystem n).length σ ∧
      coxeterLength (w * swapPerm a b) =
        (TauCeti.permCoxeterSystem n).length (σ * Equiv.swap fa fb) := by
  obtain ⟨n₀, hw₀⟩ := exists_mem_symmSubgroup w; set n := max n₀ (b + 1)
  have hw : w ∈ symmSubgroup n := symmSubgroup_mono (le_max_left _ _) hw₀
  let fa : Fin n := ⟨a, by omega⟩; let fb : Fin n := ⟨b, by omega⟩
  let σ := symmSubgroupEquivPermFin n ⟨w, hw⟩
  have hof : ofPermFin n σ = w := ofPermFin_symmSubgroupEquivPermFin n ⟨w, hw⟩
  refine ⟨n, σ, fa, fb, rfl, rfl, hab, fun _ ↦ rfl, by rw [← hof, coxeterLength_ofPermFin], ?_⟩
  rw [← show ofPermFin n (σ * Equiv.swap fa fb) = w * swapPerm a b by
    rw [map_mul, hof, ofPermFin_swap], coxeterLength_ofPermFin]

/-- Right multiplication by $t_{a,b}$ ($a < b$) increases Coxeter length iff $w(a) < w(b)$. -/
theorem coxeterLength_lt_mul_swapPerm_iff {a b : ℕ} (hab : a < b) (w : SymmInf) :
    coxeterLength w < coxeterLength (w * swapPerm a b) ↔
      (w : Equiv.Perm ℕ) a < (w : Equiv.Perm ℕ) b := by
  obtain ⟨n, σ, fa, fb, rfl, rfl, hfab, hval, hl1, hl2⟩ := lift_swapPerm w hab
  rw [hl1, hl2, PaperLib.GroupTheory.Perm.permCoxeterSystem_length_lt_mul_swap_iff σ hfab,
    Fin.lt_def, hval, hval]

/-- Right multiplication by $t_{a,b}$ ($a < b$) increases Coxeter length by $1$ iff $w(a) < w(b)$
and no $k$ with $a < k < b$ satisfies $w(a) < w(k) < w(b)$. -/
theorem coxeterLength_mul_swapPerm_eq_add_one_iff {a b : ℕ} (hab : a < b) (w : SymmInf) :
    coxeterLength (w * swapPerm a b) = coxeterLength w + 1 ↔
      (w : Equiv.Perm ℕ) a < (w : Equiv.Perm ℕ) b ∧ ∀ k, a < k → k < b →
        ¬ ((w : Equiv.Perm ℕ) a < (w : Equiv.Perm ℕ) k ∧
          (w : Equiv.Perm ℕ) k < (w : Equiv.Perm ℕ) b) := by
  obtain ⟨n, σ, fa, fb, rfl, rfl, hfab, hval, hl1, hl2⟩ := lift_swapPerm w hab
  refine ⟨fun hlen ↦ ?_, fun ⟨hwlt, hnobet⟩ ↦ ?_⟩
  · have hlt := (coxeterLength_lt_mul_swapPerm_iff hab w).mp (by omega)
    have hshift := PaperLib.GroupTheory.Perm.permCoxeterSystem_length_mul_swap_of_lt σ hfab
      (by rwa [Fin.lt_def, hval, hval])
    rw [← hl1, ← hl2] at hshift
    have h0 : (Finset.univ.filter fun k : Fin n ↦
        fa < k ∧ k < fb ∧ σ fa < σ k ∧ σ k < σ fb).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    refine ⟨hlt, fun k hak hkb hk ↦ h0 (Finset.mem_univ ⟨k, lt_trans hkb fb.isLt⟩)
      ⟨hak, hkb, ?_, ?_⟩⟩ <;> rw [Fin.lt_def, hval, hval]
    exacts [hk.1, hk.2]
  · have hshift := PaperLib.GroupTheory.Perm.permCoxeterSystem_length_mul_swap_of_lt σ hfab
      (by rwa [Fin.lt_def, hval, hval])
    have h0 : (Finset.univ.filter fun k : Fin n ↦
        fa < k ∧ k < fb ∧ σ fa < σ k ∧ σ k < σ fb).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ⟨h1, h2, h3, h4⟩ ↦
        hnobet k.val h1 h2 ⟨by rwa [Fin.lt_def, hval, hval] at h3,
          by rwa [Fin.lt_def, hval, hval] at h4⟩)
    rw [hl1, hl2, hshift, h0, mul_zero, add_zero]

/-- Right multiplication by $s_i$ increases Coxeter length by $1$ when $w(i) < w(i + 1)$. -/
theorem coxeterLength_mul_simpleReflection_of_lt {w : SymmInf} {i : ℕ}
    (h : (w : Equiv.Perm ℕ) i < (w : Equiv.Perm ℕ) (i + 1)) :
    coxeterLength (w * simpleReflection i) = coxeterLength w + 1 :=
  (coxeterLength_mul_swapPerm_eq_add_one_iff (Nat.lt_succ_self i) w).mpr
    ⟨h, fun _ hk1 hk2 _ ↦ by omega⟩

/-- Addition form of `coxeterLength_mul_simpleReflection_of_gt`. -/
theorem coxeterLength_mul_simpleReflection_add_one_of_gt {w : SymmInf} {i : ℕ}
    (h : (w : Equiv.Perm ℕ) (i + 1) < (w : Equiv.Perm ℕ) i) :
    coxeterLength (w * simpleReflection i) + 1 = coxeterLength w := by
  have h' := coxeterLength_mul_simpleReflection_of_lt (w := w * simpleReflection i) (i := i)
    (by simpa [simpleReflection_apply_self, simpleReflection_apply_succ] using h)
  simpa [mul_assoc] using h'.symm

/-- Right multiplication by $s_i$ decreases Coxeter length by $1$ when $w(i + 1) < w(i)$. -/
theorem coxeterLength_mul_simpleReflection_of_gt {w : SymmInf} {i : ℕ}
    (h : (w : Equiv.Perm ℕ) (i + 1) < (w : Equiv.Perm ℕ) i) :
    coxeterLength (w * simpleReflection i) = coxeterLength w - 1 := by
  have := coxeterLength_mul_simpleReflection_add_one_of_gt h; omega

@[simp] theorem coxeterLength_lt_mul_simpleReflection_iff {w : SymmInf} {i : ℕ} :
    coxeterLength w < coxeterLength (w * simpleReflection i) ↔
      (w : Equiv.Perm ℕ) i < (w : Equiv.Perm ℕ) (i + 1) :=
  coxeterLength_lt_mul_swapPerm_iff (Nat.lt_succ_self i) w

@[simp] theorem coxeterLength_mul_simpleReflection_lt_iff {w : SymmInf} {i : ℕ} :
    coxeterLength (w * simpleReflection i) < coxeterLength w ↔
      (w : Equiv.Perm ℕ) (i + 1) < (w : Equiv.Perm ℕ) i := by
  simpa [mul_assoc] using
    (coxeterLength_lt_mul_simpleReflection_iff (w := w * simpleReflection i) (i := i))

/-- Every non-identity finitary permutation admits at least one right descent. -/
theorem exists_rightDescent_of_ne_one {w : SymmInf} (hw : w ≠ 1) :
    ∃ i : ℕ, coxeterLength (w * simpleReflection i) < coxeterLength w := by
  obtain ⟨n, hwn⟩ := exists_mem_symmSubgroup w
  have hσ : symmSubgroupEquivPermFin n ⟨w, hwn⟩ ≠ 1 := fun h ↦ hw <| by
    have h1 := ofPermFin_symmSubgroupEquivPermFin n ⟨w, hwn⟩; rw [h, map_one] at h1; exact h1.symm
  obtain ⟨r, hr⟩ := (TauCeti.permCoxeterSystem n).exists_rightDescent_of_ne_one hσ
  rw [TauCeti.isRightDescent_permCoxeterSystem_iff, Fin.lt_def, symmSubgroupEquivPermFin_apply_val,
    symmSubgroupEquivPermFin_apply_val, TauCeti.BraidGroup.val_strand,
    TauCeti.BraidGroup.val_strandSucc] at hr
  exact ⟨r.val, coxeterLength_mul_simpleReflection_lt_iff.mpr hr⟩

@[simp] theorem coxeterLength_longestPerm (n : ℕ) :
    coxeterLength (longestPerm n) = (n + 1).choose 2 := by
  rw [longestPerm, coxeterLength_ofPermFin, TauCeti.permCoxeterSystem_length_eq_card_inversion,
    show (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2 from
      Finset.filter_congr fun _ _ ↦ by simp,
    Fintype.card_product_filter_lt, Fintype.card_fin]

/-- For $w \in S_{n+1}$, $\ell(w^{-1} w_0(n)) + \ell(w) = \binom{n+1}{2}$. -/
theorem coxeterLength_inv_mul_longestPerm_add {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup (n + 1)) :
    coxeterLength (w⁻¹ * longestPerm n) + coxeterLength w = (n + 1).choose 2 := by
  have hw0 := longestPerm_mem_symmSubgroup n
  have hrev : symmSubgroupEquivPermFin (n + 1) ⟨longestPerm n, hw0⟩ = Fin.revPerm :=
    ofPermFin_injective (n + 1) (by simp [longestPerm])
  have hlong := (PaperLib.GroupTheory.Perm.isLongest_revPerm_permCoxeterSystem
    (n + 1)).length_mul_add_length (symmSubgroupEquivPermFin (n + 1) ⟨w⁻¹, inv_mem hw⟩)
  rwa [← hrev, ← map_mul,
    show (⟨w⁻¹, inv_mem hw⟩ * ⟨longestPerm n, hw0⟩ : symmSubgroup (n + 1)) =
      ⟨w⁻¹ * longestPerm n, mul_mem (inv_mem hw) hw0⟩ from rfl,
    ← coxeterLength_eq_permCoxeterSystem_length (mul_mem (inv_mem hw) hw0),
    ← coxeterLength_eq_permCoxeterSystem_length (inv_mem hw), coxeterLength_inv,
    ← coxeterLength_eq_permCoxeterSystem_length hw0, coxeterLength_longestPerm] at hlong

/-- The right weak order $u \le_R w$ on $S_\infty$ ($\ell(w) = \ell(u) + \ell(u^{-1} w)$). -/
def RightWeakLE (u w : SymmInf) : Prop :=
  coxeterLength w = coxeterLength u + coxeterLength (u⁻¹ * w)

theorem rightWeakLE_def (u w : SymmInf) :
    RightWeakLE u w ↔ coxeterLength w = coxeterLength u + coxeterLength (u⁻¹ * w) := Iff.rfl

@[simp] theorem rightWeakLE_refl (u : SymmInf) : RightWeakLE u u := by simp [RightWeakLE]

@[simp] theorem one_rightWeakLE (w : SymmInf) : RightWeakLE 1 w := by simp [RightWeakLE]

/-- Antisymmetry of right weak order $\le_R$. -/
theorem rightWeakLE_antisymm {u w : SymmInf} (huw : RightWeakLE u w) (hwu : RightWeakLE w u) :
    u = w := by
  rw [rightWeakLE_def] at huw hwu
  have hinv : coxeterLength (u⁻¹ * w) = coxeterLength (w⁻¹ * u) := by
    rw [← coxeterLength_inv (u⁻¹ * w), mul_inv_rev, inv_inv]
  have hlen : coxeterLength (u⁻¹ * w) = 0 := by omega
  rwa [coxeterLength_eq_zero_iff, inv_mul_eq_one] at hlen

/-- Transitivity of right weak order $\le_R$. -/
theorem rightWeakLE_trans {u v w : SymmInf} (huv : RightWeakLE u v) (hvw : RightWeakLE v w) :
    RightWeakLE u w := by
  rw [rightWeakLE_def] at huv hvw ⊢
  have h1 := coxeterLength_mul_le u (u⁻¹ * w); have h2 := coxeterLength_mul_le (u⁻¹ * v) (v⁻¹ * w)
  simp only [mul_inv_cancel_left, mul_assoc] at h1 h2; omega

/-- The right weak partial order on $S_\infty$. -/
@[instance_reducible] noncomputable def rightWeakPartialOrder : PartialOrder SymmInf where
  le := RightWeakLE
  le_refl := rightWeakLE_refl
  le_trans _ _ _ := rightWeakLE_trans
  le_antisymm _ _ := rightWeakLE_antisymm

private theorem reflTransGen_of_wordProd {L : List ℕ} :
    ∀ u : SymmInf, coxeterLength (u * wordProd L) = coxeterLength u + L.length →
      Relation.ReflTransGen
        (fun a b ↦ ∃ i : ℕ, b = a * simpleReflection i ∧ coxeterLength b = coxeterLength a + 1)
        u (u * wordProd L) := by
  induction L with
  | nil => intro u _; simpa using Relation.ReflTransGen.refl
  | cons i M ih =>
    intro u hlen; rw [wordProd_cons, ← mul_assoc] at hlen ⊢; rw [List.length_cons] at hlen
    have h1 := coxeterLength_mul_le u (simpleReflection i)
    have h2 := coxeterLength_mul_le (u * simpleReflection i) (wordProd M)
    have h3 := coxeterLength_wordProd_le M; rw [coxeterLength_simpleReflection] at h1
    exact Relation.ReflTransGen.head ⟨i, rfl, by omega⟩ (ih (u * simpleReflection i) (by omega))

/-- Right weak order $u \le_R w$ iff $w$ arises from $u$ by length-increasing right $s_i$-steps. -/
theorem rightWeakLE_iff_reflTransGen (u w : SymmInf) :
    RightWeakLE u w ↔ Relation.ReflTransGen
      (fun a b ↦ ∃ i : ℕ, b = a * simpleReflection i ∧ coxeterLength b = coxeterLength a + 1)
      u w := by
  refine ⟨fun huw ↦ ?_, fun hgen ↦ ?_⟩
  · obtain ⟨L, hprod, hlen⟩ := exists_reduced_word (u⁻¹ * w)
    have huL : u * wordProd L = w := by rw [hprod, mul_inv_cancel_left]
    rw [← huL]; exact reflTransGen_of_wordProd u (by rw [huL, hlen, ← rightWeakLE_def]; exact huw)
  · induction hgen with
    | refl => exact rightWeakLE_refl u
    | tail _ hstep ih =>
      obtain ⟨i, rfl, hlen⟩ := hstep
      exact rightWeakLE_trans ih
        (by rw [rightWeakLE_def, inv_mul_cancel_left, coxeterLength_simpleReflection]; exact hlen)

/-- Nontrivial positive witness for `RightWeakLE`: $s_0 \le_R s_0 s_1$. -/
theorem rightWeakLE_simpleReflection_zero_mul_one :
    RightWeakLE (simpleReflection 0) (simpleReflection 0 * simpleReflection 1) := by
  rw [rightWeakLE_def, coxeterLength_mul_simpleReflection_of_lt (by simp [Equiv.swap_apply_def]),
    inv_mul_cancel_left, coxeterLength_simpleReflection, coxeterLength_simpleReflection]

/-- Nontrivial negative witness for `RightWeakLE`: $s_1 \not\le_R s_0 s_1$. -/
theorem not_rightWeakLE_simpleReflection_one_mul :
    ¬ RightWeakLE (simpleReflection 1) (simpleReflection 0 * simpleReflection 1) := by
  have h01 : coxeterLength (simpleReflection 0 * simpleReflection 1) = 2 := by
    rw [coxeterLength_mul_simpleReflection_of_lt (by simp [Equiv.swap_apply_def]),
      coxeterLength_simpleReflection]
  have h10 : coxeterLength (simpleReflection 1 * simpleReflection 0) = 2 := by
    rw [coxeterLength_mul_simpleReflection_of_lt (by simp [Equiv.swap_apply_def]),
      coxeterLength_simpleReflection]
  have h101 : coxeterLength (simpleReflection 1 * simpleReflection 0 * simpleReflection 1) = 3 := by
    rw [coxeterLength_mul_simpleReflection_of_lt (by simp [Equiv.swap_apply_def]), h10]
  rw [rightWeakLE_def, simpleReflection_inv, ← mul_assoc, h01, h101, coxeterLength_simpleReflection]
  omega

private theorem map_val_pmap_fin {N : ℕ} (L : List ℕ) (hL : ∀ r ∈ L, r < N) :
    (L.pmap (fun r hr ↦ (⟨r, hr⟩ : Fin N)) hL).map Fin.val = L := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (a :: ·) (ih fun r hr ↦ hL r (List.mem_cons_of_mem a hr))

private theorem list_le_foldr_max (M : List ℕ) {a : ℕ} (ha : a ∈ M) : a ≤ M.foldr max 0 := by
  induction M with
  | nil => simp at ha
  | cons _ _ ih =>
    exact (List.mem_cons.mp ha).elim (fun h ↦ h ▸ le_max_left _ _)
      fun h ↦ (ih h).trans (le_max_right _ _)

/-- Parabolic support containment: letters of a reduced word $W$ appear in any word for the same
element. -/
theorem mem_of_wordProd_eq_of_reduced {W L : List ℕ}
    (hred : W.length = coxeterLength (wordProd W)) (hprod : wordProd L = wordProd W)
    {r : ℕ} (hr : r ∈ W) : r ∈ L := by
  by_contra hrL; set N := max (r + 2) (max (L.foldr max 0 + 2) (W.foldr max 0 + 2))
  have hLN : ∀ a ∈ L, a < N - 1 := fun a ha ↦ by have := list_le_foldr_max L ha; omega
  have hWN : ∀ a ∈ W, a < N - 1 := fun a ha ↦ by have := list_le_foldr_max W ha; omega
  let ωL : List (Fin (N - 1)) := L.pmap (fun a ha ↦ ⟨a, ha⟩) hLN
  let ωW : List (Fin (N - 1)) := W.pmap (fun a ha ↦ ⟨a, ha⟩) hWN
  have heq : (TauCeti.permCoxeterSystem N).wordProd ωW =
      (TauCeti.permCoxeterSystem N).wordProd ωL := ofPermFin_injective N (by
    rw [ofPermFin_wordProd, ofPermFin_wordProd, map_val_pmap_fin W hWN, map_val_pmap_fin L hLN,
      hprod])
  have hωW_red : (TauCeti.permCoxeterSystem N).IsReduced ωW := by
    rw [CoxeterSystem.IsReduced, ← coxeterLength_ofPermFin N, ofPermFin_wordProd,
      map_val_pmap_fin W hWN, ← hred, List.length_pmap]
  let J : Set (Fin (N - 1)) := {x | x.val ∈ L}
  have hpara : (TauCeti.permCoxeterSystem N).wordProd ωW ∈
      (TauCeti.permCoxeterSystem N).parabolic J := by
    rw [heq]; exact (TauCeti.permCoxeterSystem N).wordProd_mem_parabolic fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_pmap.mp hx; exact ha
  have hsr := (TauCeti.permCoxeterSystem N).simple_mem_parabolic_of_isReduced ωW hωW_red hpara
    ⟨r, by omega⟩ (List.mem_pmap.mpr ⟨r, hr, rfl⟩)
  let H : Subgroup (Equiv.Perm (Fin N)) :=
    { carrier := {σ | ∀ x : Fin N, x.val ≤ r ↔ (σ x).val ≤ r}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun hσ hτ x ↦ (hτ x).trans (hσ _)
      inv_mem' := fun {σ} hσ y ↦ by simpa using (hσ (σ⁻¹ y)).symm }
  have hJH : (TauCeti.permCoxeterSystem N).parabolic J ≤ H := by
    rw [CoxeterSystem.parabolic_le_iff]; intro j hj x
    have : j.val ≠ r := fun heq ↦ hrL (heq ▸ hj)
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  have hsrH := (hJH hsr ⟨r, by omega⟩).mp le_rfl
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply,
    ite_eq_left rfl] at hsrH; exact absurd hsrH (by simp)

/-- Every $u \le_R w$ with $w \in S_n$ also belongs to $S_n$. -/
theorem mem_symmSubgroup_of_rightWeakLE {n : ℕ} {u w : SymmInf}
    (hw : w ∈ symmSubgroup n) (huw : RightWeakLE u w) : u ∈ symmSubgroup n := by
  obtain ⟨L_w, hLw, _, hLbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  obtain ⟨L_u, hLu, hLu_len⟩ := exists_reduced_word u
  obtain ⟨L_v, hLv, hLv_len⟩ := exists_reduced_word (u⁻¹ * w)
  have hprod : wordProd (L_u ++ L_v) = w := by rw [wordProd_append, hLu, hLv, mul_inv_cancel_left]
  have hred : (L_u ++ L_v).length = coxeterLength (wordProd (L_u ++ L_v)) := by
    rw [List.length_append, hLu_len, hLv_len, hprod, huw]
  rw [← hLu]; exact wordProd_mem_symmSubgroup fun r hr ↦
    hLbd r (mem_of_wordProd_eq_of_reduced hred (hLw.trans hprod.symm) (List.mem_append_left _ hr))

/-- Every principal lower set $\{u \in S_\infty \mid u \le_R w\}$ in right weak order is finite. -/
theorem finite_setOf_rightWeakLE (w : SymmInf) : {u : SymmInf | RightWeakLE u w}.Finite := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  have : Finite (symmSubgroup n) := Finite.of_equiv _ (symmSubgroupEquivPermFin n).symm.toEquiv
  exact (Set.finite_range (fun x : symmSubgroup n ↦ (x : SymmInf))).subset fun u hu ↦
    ⟨⟨u, mem_symmSubgroup_of_rightWeakLE hw hu⟩, rfl⟩

end InversionsAndCoxeterLength

section LehmerCode

/-- The Lehmer code $\mathfrak{c}(w) : \mathbb{N}_0 \to_0 \mathbb{N}_0$ with
$\mathfrak{c}(w)_i = \#\{j > i \mid w(j) < w(i)\}$. -/
noncomputable def lehmerCode (w : SymmInf) : ℕ →₀ ℕ where
  support := (inversionFinset w).image Prod.fst
  toFun i := ((inversionFinset w).filter fun p ↦ p.1 = i).card
  mem_support_toFun i := by
    rw [Finset.mem_image, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; push Not; rfl

theorem lehmerCode_apply (w : SymmInf) (i : ℕ) :
    lehmerCode w i = ((inversionFinset w).filter fun p ↦ p.1 = i).card := rfl

/-- Explicit interval formula for $\mathfrak{c}(w)_i$ when $w \in S_n$. -/
theorem lehmerCode_apply_eq_card_Ioo {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) (i : ℕ) :
    lehmerCode w i = ((Finset.Ioo i n).filter fun j ↦
      (w : Equiv.Perm ℕ) j < (w : Equiv.Perm ℕ) i).card := by
  rw [lehmerCode_apply]; refine Finset.card_bij (fun p _ ↦ p.2)
    (fun ⟨a, b⟩ hp ↦ ?_) (fun _ h₁ _ h₂ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, mem_inversionFinset_iff] at hp; rcases hp with ⟨⟨hab, hinv⟩, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hab, inversion_lt_of_mem_symmSubgroup hw hab hinv⟩, hinv⟩
  · exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨mem_inversionFinset_iff.mpr ⟨hj.1.1, hj.2⟩, rfl⟩, rfl⟩

@[simp] theorem lehmerCode_one : lehmerCode 1 = 0 := by
  ext i; simp [lehmerCode_apply, inversionFinset_eq_filter_range (one_mem (symmSubgroup 0))]

/-- Vanishing of $\mathfrak{c}(w)_i$ for $w \in S_n$ and $i \ge n$. -/
theorem lehmerCode_eq_zero_of_mem_symmSubgroup {n i : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) (hi : n ≤ i) : lehmerCode w i = 0 := by
  rw [lehmerCode_apply_eq_card_Ioo hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj; simp only [Finset.mem_Ioo] at hj; omega

/-- Compatibility of `lehmerCode` with `ofPermFin n` and `Equiv.Perm.lehmerCode`. -/
theorem lehmerCode_ofPermFin {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    lehmerCode (ofPermFin n σ) i = if h : i < n then σ.lehmerCode ⟨i, h⟩ else 0 := by
  split_ifs with hi
  · rw [lehmerCode_apply_eq_card_Ioo (ofPermFin_mem_symmSubgroup n σ), Equiv.Perm.lehmerCode_def]
    refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1).2⟩)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun ⟨j, hj⟩ hmem ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1.1, by simpa [hi, hj.1.2] using hj.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hmem.1, hj⟩,
        by simpa [hi, hj] using hmem.2⟩, rfl⟩
  · exact lehmerCode_eq_zero_of_mem_symmSubgroup
      (ofPermFin_mem_symmSubgroup n σ) (Nat.le_of_not_lt hi)

/-- Upper bound $\mathfrak{c}(w)_i < n - i$ for $w \in S_n$ and $i < n$. -/
theorem lehmerCode_lt_of_mem_symmSubgroup {n i : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) (hi : i < n) : lehmerCode w i < n - i := by
  have hof : w = ofPermFin n (symmSubgroupEquivPermFin n ⟨w, hw⟩) :=
    (ofPermFin_symmSubgroupEquivPermFin n ⟨w, hw⟩).symm
  rw [hof, lehmerCode_ofPermFin, dite_eq_left hi]
  exact (symmSubgroupEquivPermFin n ⟨w, hw⟩).lehmerCode_lt ⟨i, hi⟩

/-- Vanishing of $\mathfrak{c}(w)_i$ iff $w(i) < w(j)$ for all $j > i$. -/
theorem lehmerCode_eq_zero_iff_forall_lt {w : SymmInf} {i : ℕ} :
    lehmerCode w i = 0 ↔ ∀ j, i < j → (w : Equiv.Perm ℕ) i < (w : Equiv.Perm ℕ) j := by
  rw [lehmerCode_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h j hij ↦ ?_, fun h ⟨a, b⟩ hab ha ↦ ?_⟩
  · have hnot : ¬ (w : Equiv.Perm ℕ) j < (w : Equiv.Perm ℕ) i := fun hlt ↦
      @h (i, j) (mem_inversionFinset_iff.mpr ⟨hij, hlt⟩) rfl
    exact lt_of_le_of_ne (not_lt.mp hnot) ((w : Equiv.Perm ℕ).injective.ne hij.ne)
  · subst ha; simp only [mem_inversionFinset_iff] at hab; exact lt_asymm hab.2 (h b hab.1)

/-- The sum of all Lehmer code entries of $w \in S_\infty$ equals $\ell(w)$. -/
theorem sum_lehmerCode_eq_coxeterLength (w : SymmInf) :
    (lehmerCode w).sum (fun _ c ↦ c) = coxeterLength w := by
  rw [Finsupp.sum, coxeterLength_def,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (lehmerCode w).support)
      fun p hp ↦ show p.1 ∈ (inversionFinset w).image Prod.fst from
        Finset.mem_image.mpr ⟨p, hp, rfl⟩]; rfl

/-- Finite-range sum of $\mathfrak{c}(w)_i$ for $w \in S_n$ equals $\ell(w)$. -/
theorem sum_range_lehmerCode_eq_coxeterLength {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    ∑ i ∈ Finset.range n, lehmerCode w i = coxeterLength w := by
  rw [← sum_lehmerCode_eq_coxeterLength w, Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ ↦ rfl)]
  intro i hi; by_contra hmem; exact (Finsupp.mem_support_iff.mp hi)
    (lehmerCode_eq_zero_of_mem_symmSubgroup hw (Nat.not_lt.mp (Finset.mem_range.not.mp hmem)))

/-- Lehmer code update under right multiplication by $s_i$ when $w(i) < w(i+1)$. -/
theorem lehmerCode_mul_simpleReflection_of_lt {w : SymmInf} {i : ℕ}
    (h : (w : Equiv.Perm ℕ) i < (w : Equiv.Perm ℕ) (i + 1)) (k : ℕ) :
    lehmerCode (w * simpleReflection i) k =
      if k = i then lehmerCode w (i + 1) + 1
      else if k = i + 1 then lehmerCode w i else lehmerCode w k := by
  obtain ⟨n₀, hw₀⟩ := exists_mem_symmSubgroup w; set n := max n₀ (max (i + 2) (k + 1))
  have hw : w ∈ symmSubgroup n := symmSubgroup_mono (le_max_left _ _) hw₀
  obtain ⟨hi, hk⟩ : i + 1 < n ∧ k < n := ⟨by omega, by omega⟩
  let r : Fin (n - 1) := ⟨i, by omega⟩; let σ := symmSubgroupEquivPermFin n ⟨w, hw⟩
  have hof : w = ofPermFin n σ := (ofPermFin_symmSubgroupEquivPermFin n ⟨w, hw⟩).symm
  have hlt : σ (TauCeti.BraidGroup.strand r) < σ (TauCeti.BraidGroup.strandSucc r) := by
    simpa [Fin.lt_def, σ, r, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
      using h
  rw [show w * simpleReflection i = ofPermFin n (σ * (TauCeti.permCoxeterSystem n).simple r) by
    rw [map_mul, ← hof, ofPermFin_simple],
    lehmerCode_ofPermFin, dite_eq_left hk, Equiv.Perm.lehmerCode_mul_simple_of_lt hlt,
    hof, lehmerCode_ofPermFin, lehmerCode_ofPermFin, lehmerCode_ofPermFin,
    dite_eq_left hi, dite_eq_left (show i < n by omega), dite_eq_left hk]
  have h1 : (⟨k, hk⟩ : Fin n) = TauCeti.BraidGroup.strand r ↔ k = i := by
    simp [Fin.ext_iff, TauCeti.BraidGroup.val_strand, r]
  have h2 : (⟨k, hk⟩ : Fin n) = TauCeti.BraidGroup.strandSucc r ↔ k = i + 1 := by
    simp [Fin.ext_iff, TauCeti.BraidGroup.val_strandSucc, r]
  by_cases hki : k = i
  · rw [ite_eq_left (h1.mpr hki), ite_eq_left hki]
    congr 2; exact Fin.ext (by simp [r, TauCeti.BraidGroup.val_strandSucc])
  · rw [ite_eq_right (mt h1.mp hki), ite_eq_right hki]; by_cases hki1 : k = i + 1
    · rw [ite_eq_left (h2.mpr hki1), ite_eq_left hki1]
      congr 1; exact Fin.ext (by simp [r, TauCeti.BraidGroup.val_strand])
    · rw [ite_eq_right (mt h2.mp hki1), ite_eq_right hki1]

private theorem lehmerCode_le_succ_of_lt {w : SymmInf} {i : ℕ}
    (hlt : (w : Equiv.Perm ℕ) i < (w : Equiv.Perm ℕ) (i + 1)) :
    lehmerCode w i ≤ lehmerCode w (i + 1) := by
  obtain ⟨n₀, hw₀⟩ := exists_mem_symmSubgroup w
  have hw : w ∈ symmSubgroup (max n₀ (i + 2)) := symmSubgroup_mono (le_max_left _ _) hw₀
  rw [lehmerCode_apply_eq_card_Ioo hw, lehmerCode_apply_eq_card_Ioo hw]
  refine Finset.card_le_card fun j hj ↦ ?_; simp only [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
  exact ⟨⟨lt_of_le_of_ne hj.1.1 fun heq ↦ lt_asymm hlt (heq ▸ hj.2), hj.1.2⟩, hj.2.trans hlt⟩

/-- Right multiplication by $s_i$ increases Coxeter length iff
$\mathfrak{c}(w)_i \le \mathfrak{c}(w)_{i+1}$. -/
theorem coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le (w : SymmInf) (i : ℕ) :
    coxeterLength (w * simpleReflection i) = coxeterLength w + 1 ↔
      lehmerCode w i ≤ lehmerCode w (i + 1) := by
  rcases lt_or_gt_of_ne ((w : Equiv.Perm ℕ).injective.ne (Nat.ne_of_lt (Nat.lt_succ_self i)))
    with hlt | hgt
  · exact ⟨fun _ ↦ lehmerCode_le_succ_of_lt hlt,
      fun _ ↦ coxeterLength_mul_simpleReflection_of_lt hlt⟩
  · have hlen := coxeterLength_mul_simpleReflection_add_one_of_gt hgt
    refine ⟨fun _ ↦ by omega, fun hle ↦ ?_⟩
    have hlt' : ((w * simpleReflection i : SymmInf) : Equiv.Perm ℕ) i <
        ((w * simpleReflection i : SymmInf) : Equiv.Perm ℕ) (i + 1) := by
      simpa [simpleReflection_apply_self, simpleReflection_apply_succ] using hgt
    have hle' := lehmerCode_le_succ_of_lt hlt'
    have hc1 := lehmerCode_mul_simpleReflection_of_lt hlt' i
    have hc2 := lehmerCode_mul_simpleReflection_of_lt hlt' (i + 1)
    rw [mul_assoc, simpleReflection_mul_self, mul_one, ite_eq_left rfl] at hc1
    rw [mul_assoc, simpleReflection_mul_self, mul_one, ite_eq_right (Nat.succ_ne_self i),
      ite_eq_left rfl] at hc2; omega

/-- The Lehmer code map on $S_\infty$ is injective. -/
theorem lehmerCode_injective : Function.Injective lehmerCode := fun u v h ↦ by
  obtain ⟨n, hu, hv⟩ := exists_common_symmSubgroup_two u v
  suffices symmSubgroupEquivPermFin n ⟨u, hu⟩ = symmSubgroupEquivPermFin n ⟨v, hv⟩ by
    simpa using congrArg (ofPermFin n) this
  refine Equiv.Perm.lehmerCode_injective (funext fun ⟨i, hi⟩ ↦ ?_)
  have hci := congrFun (congrArg DFunLike.coe h) i
  rw [show u = ofPermFin n (symmSubgroupEquivPermFin n ⟨u, hu⟩) from
      (ofPermFin_symmSubgroupEquivPermFin n ⟨u, hu⟩).symm,
    show v = ofPermFin n (symmSubgroupEquivPermFin n ⟨v, hv⟩) from
      (ofPermFin_symmSubgroupEquivPermFin n ⟨v, hv⟩).symm,
    lehmerCode_ofPermFin, lehmerCode_ofPermFin, dite_eq_left hi, dite_eq_left hi] at hci
  exact hci

@[simp] theorem lehmerCode_eq_iff {u v : SymmInf} : lehmerCode u = lehmerCode v ↔ u = v :=
  lehmerCode_injective.eq_iff

private theorem lt_lehmerBound_aux (c : ℕ →₀ ℕ) (i : Fin (c.support.sup (fun j ↦ j + c j) + 1)) :
    c i.val < c.support.sup (fun j ↦ j + c j) + 1 - i.val := by
  by_cases hmem : i.val ∈ c.support
  · have := Finset.le_sup (f := fun j ↦ j + c j) hmem; have := i.isLt; omega
  · have := Finsupp.notMem_support_iff.mp hmem; have := i.isLt; omega

/-- The canonical Lehmer code bijection $S_\infty \simeq (\mathbb{N}_0 \to_0 \mathbb{N}_0)$. -/
noncomputable def lehmerCodeEquiv : SymmInf ≃ (ℕ →₀ ℕ) :=
  Equiv.ofBijective lehmerCode ⟨lehmerCode_injective, fun c ↦ by
    let B := c.support.sup (fun j ↦ j + c j) + 1
    refine ⟨ofPermFin B ((Equiv.Perm.lehmerCodeEquiv B).symm
      ⟨fun i : Fin B ↦ c i.val, lt_lehmerBound_aux c⟩), ?_⟩
    ext i; rw [lehmerCode_ofPermFin]; split_ifs with hi
    · rw [Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm]
    · by_contra hne
      have := Finset.le_sup (f := fun j ↦ j + c j) (Finsupp.mem_support_iff.mpr (Ne.symm hne))
      change ¬ i < c.support.sup (fun j ↦ j + c j) + 1 at hi; omega⟩

@[simp, grind =] theorem lehmerCodeEquiv_apply (w : SymmInf) : lehmerCodeEquiv w = lehmerCode w :=
  rfl

@[simp, grind =] theorem lehmerCode_lehmerCodeEquiv_symm (c : ℕ →₀ ℕ) :
    lehmerCode (lehmerCodeEquiv.symm c) = c := lehmerCodeEquiv.apply_symm_apply c

/-- For $i \le n$, the Lehmer code of $w_0(n)$ at $i$ equals $n - i$. -/
theorem lehmerCode_longestPerm_of_le {n i : ℕ} (hi : i ≤ n) :
    lehmerCode (longestPerm n) i = n - i := by
  rw [lehmerCode_apply_eq_card_Ioo (longestPerm_mem_symmSubgroup n),
    Finset.filter_true_of_mem fun j hj ↦ by
      have := Finset.mem_Ioo.mp hj
      rw [longestPerm_apply_of_le hi, longestPerm_apply_of_le (by omega)]; omega,
    Nat.card_Ioo]; omega

/-- For $i > n$, the Lehmer code of $w_0(n)$ at $i$ vanishes. -/
theorem lehmerCode_longestPerm_of_gt {n i : ℕ} (hi : n < i) : lehmerCode (longestPerm n) i = 0 :=
  lehmerCode_eq_zero_of_mem_symmSubgroup (longestPerm_mem_symmSubgroup n) hi

end LehmerCode

end Combinatorics.DoubleSchubert
