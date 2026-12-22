module

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Polymatroid.Compression
public import PaperLib.Combinatorics.Polymatroid.Geometry
public import Mathlib.Algebra.Notation.Indicator

/-!
# Polymatroid Discrete Bases, Matroid Bridge, and Slice Projections

Discrete base sets `Polymatroid.bases` and independence sets `Polymatroid.discreteSet` of finite
integer polymatroids, their greedy realization and rank-supremum characterization, the minor,
connectedness, and base-indicator bridge from finite matroids via `Polymatroid.ofMatroid`, and the
slice-projection characterization of elementary `l`-compression bases above `Polymatroid.sliceMin`.

## Main declarations

- `Polymatroid.discreteSet`, `Polymatroid.bases`: the discrete polymatroid `P.discreteSet` and
  discrete base set `P.bases` in `α → ℕ`, with finiteness, nonemptiness, greedy subset-rank
  attainment (`Polymatroid.exists_mem_bases_sum_eq_rk`), `sSup` rank formula
  (`Polymatroid.rk_eq_sSup_bases`), and base-set extensionality (`Polymatroid.eq_of_bases_eq`).
- `Polymatroid.ofMatroid_delete`, `Polymatroid.ofMatroid_contract`,
  `Polymatroid.ofMatroid_connected_iff`, `Polymatroid.ofMatroid_bases_iff`: compatibility of
  `ofMatroid` with deletion, contraction, connectedness, and `0`/`1`-indicator bases.
- `Polymatroid.sliceMin`, `Polymatroid.mem_lCompress_bases_iff`,
  `Polymatroid.mem_lCompress_bases_iff_update`, `Polymatroid.lCompress_eq_delete_of_sliceMin`:
  minimum base-slice coordinate and bijective slice-projection characterization of `l`-compression
  bases.

## References

* Xiaxia Guan, Xian'an Jin, *Connectivity for slice-projections of connected polymatroids*,
  arXiv:2606.22819 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Matroid

namespace Polymatroid

/-! ### 1. Discrete Polymatroids and Bases -/

section Bases

variable {α : Type*} {P Q : Polymatroid α} {a : α → ℕ} {e : α}

/-- The discrete polymatroid `P.discreteSet` of integer vectors `a : α → ℕ` supported on `P.E`
satisfying `∑ i ∈ S, a i ≤ P.rk S` for every `S : Finset α`. -/
@[expose] def discreteSet (P : Polymatroid α) : Set (α → ℕ) :=
  {a | (∀ e ∉ P.E, a e = 0) ∧ ∀ S : Finset α, ∑ i ∈ S, a i ≤ P.rk (S : Set α)}

/-- Unfolded definition of `Polymatroid.discreteSet`. -/
lemma discreteSet_def (P : Polymatroid α) :
    P.discreteSet =
      {a | (∀ e ∉ P.E, a e = 0) ∧ ∀ S : Finset α, ∑ i ∈ S, a i ≤ P.rk (S : Set α)} := rfl

/-- Membership characterization for `Polymatroid.discreteSet`. -/
lemma mem_discreteSet_iff {P : Polymatroid α} {a : α → ℕ} :
    a ∈ P.discreteSet ↔
      (∀ e ∉ P.E, a e = 0) ∧ ∀ S : Finset α, ∑ i ∈ S, a i ≤ P.rk (S : Set α) := Iff.rfl

/-- Characterization of `Polymatroid.discreteSet` checking rank bounds only on ground subsets. -/
lemma mem_discreteSet_iff_subset {P : Polymatroid α} {a : α → ℕ} :
    a ∈ P.discreteSet ↔
      (∀ e ∉ P.E, a e = 0) ∧
        ∀ S : Finset α, (S : Set α) ⊆ P.E → ∑ i ∈ S, a i ≤ P.rk (S : Set α) := by
  classical
  refine ⟨fun ⟨hzero, hle⟩ ↦ ⟨hzero, fun S _ ↦ hle S⟩, fun ⟨hzero, hsub⟩ ↦ ⟨hzero, fun S ↦ ?_⟩⟩
  let S' : Finset α := S.filter (· ∈ P.E)
  have hS'sub : (S' : Set α) ⊆ P.E := by
    intro x hx
    simp only [S', Finset.coe_filter, mem_ofPred_eq] at hx
    exact hx.2
  have hsum : ∑ i ∈ S, a i = ∑ i ∈ S', a i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ P.E) a]
    have hzero_sum : ∑ i ∈ S.filter (fun x ↦ ¬ x ∈ P.E), a i = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_filter.mp hx).2
    rw [hzero_sum, add_zero]
  have hcoe : (S' : Set α) = (S : Set α) ∩ P.E := by
    ext x; simp [S']
  rw [hsum, ← P.rk_inter_ground (S : Set α), ← hcoe]
  exact hsub S' hS'sub

/-- The zero vector belongs to `P.discreteSet`. -/
lemma zero_mem_discreteSet (P : Polymatroid α) : (0 : α → ℕ) ∈ P.discreteSet :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Every coordinate `a e` of `a ∈ P.discreteSet` is bounded above by `P.rk {e}`. -/
lemma discreteSet_apply_le_rk_singleton {P : Polymatroid α} {a : α → ℕ}
    (ha : a ∈ P.discreteSet) (e : α) : a e ≤ P.rk {e} := by
  simpa using ha.2 {e}

/-- Every vector in `P.discreteSet` vanishes outside `P.E`. -/
lemma discreteSet_apply_eq_zero_of_notMem {P : Polymatroid α} {a : α → ℕ}
    (ha : a ∈ P.discreteSet) {e : α} (he : e ∉ P.E) : a e = 0 :=
  ha.1 e he

/-- The discrete base set `P.bases` of `P`, consisting of vectors `a ∈ P.discreteSet` whose total
coordinate sum over `P.E` equals `P.r`. -/
@[expose] def bases (P : Polymatroid α) : Set (α → ℕ) :=
  {a ∈ P.discreteSet | ∑ i ∈ P.finite_ground.toFinset, a i = P.r}

/-- Unfolded definition of `Polymatroid.bases`. -/
lemma bases_def (P : Polymatroid α) :
    P.bases = {a ∈ P.discreteSet | ∑ i ∈ P.finite_ground.toFinset, a i = P.r} := rfl

/-- Membership characterization for `Polymatroid.bases`. -/
lemma mem_bases_iff {P : Polymatroid α} {a : α → ℕ} :
    a ∈ P.bases ↔ a ∈ P.discreteSet ∧ ∑ i ∈ P.finite_ground.toFinset, a i = P.r := Iff.rfl

/-- Every base belongs to `P.discreteSet`. -/
lemma bases_subset_discreteSet (P : Polymatroid α) : P.bases ⊆ P.discreteSet := fun _ h ↦ h.1

/-- The discrete polymatroid `P.discreteSet` of any finite integer polymatroid is finite. -/
lemma discreteSet_finite (P : Polymatroid α) : P.discreteSet.Finite := by
  classical
  let f : P.discreteSet → (↥P.finite_ground.toFinset → Fin (P.r + 1)) := fun a x ↦
    ⟨a.val x.val, Nat.lt_succ_of_le ((discreteSet_apply_le_rk_singleton a.property x.val).trans
        (P.rk_le_r _))⟩
  have hinj : Injective f := by
    intro a b hab
    ext e
    by_cases he : e ∈ P.E
    · have hx := congr_arg Fin.val (congrFun hab ⟨e, P.finite_ground.mem_toFinset.mpr he⟩)
      exact hx
    · rw [discreteSet_apply_eq_zero_of_notMem a.property he,
        discreteSet_apply_eq_zero_of_notMem b.property he]
  have : Finite P.discreteSet := Finite.of_injective f hinj
  exact Set.finite_coe_iff.mp this

/-- The discrete base set `P.bases` of any finite integer polymatroid is finite. -/
lemma bases_finite (P : Polymatroid α) : P.bases.Finite :=
  (discreteSet_finite P).subset (bases_subset_discreteSet P)

private def greedyPrefix {α : Type*} {n : ℕ} (σ : Fin n → α) (k : ℕ) : Set α :=
  {x | ∃ i : Fin n, i.val < k ∧ σ i = x}

private lemma greedyPrefix_zero {α : Type*} {n : ℕ} (σ : Fin n → α) :
    greedyPrefix σ 0 = ∅ := by
  ext x; simp [greedyPrefix]

private lemma greedyPrefix_mono {α : Type*} {n : ℕ} (σ : Fin n → α) (k : ℕ) :
    greedyPrefix σ k ⊆ greedyPrefix σ (k + 1) :=
  fun _ ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hx⟩

private lemma greedyPrefix_succ {α : Type*} {n : ℕ} (σ : Fin n → α) {k : ℕ} (hk : k < n) :
    greedyPrefix σ (k + 1) = insert (σ ⟨k, hk⟩) (greedyPrefix σ k) := by
  ext x
  simp only [greedyPrefix, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact Or.inr ⟨i, hlt, rfl⟩
    · exact Or.inl (congrArg σ (Fin.ext heq))
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

private lemma greedy_prefix_sum_le [DecidableEq α] (P : Polymatroid α) {n : ℕ} (σ : Fin n → α)
    (S : Finset α) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ σ i ∈ S),
        (P.rk (greedyPrefix σ (i.val + 1)) - P.rk (greedyPrefix σ i.val)) ≤
      P.rk ((S : Set α) ∩ greedyPrefix σ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := hk
    have ihk := ih (Nat.le_of_lt hk')
    by_cases hmem : σ ⟨k, hk'⟩ ∈ S
    · have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1 ∧ σ i ∈ S) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ σ i ∈ S)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hi, hiS⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inr ⟨hlt, hiS⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hlt, hiS⟩)
          · refine ⟨by omega, ?_⟩
            have : i = ⟨k, hk'⟩ := Fin.ext heq
            simpa [this] using hmem
          · exact ⟨Nat.lt_succ_of_lt hlt, hiS⟩
      have hnotMem : (⟨k, hk'⟩ : Fin n) ∉
          Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ σ i ∈ S) := by simp
      rw [hfilt, Finset.sum_insert hnotMem]
      have hsubmod := P.rk_submod ((S : Set α) ∩ greedyPrefix σ (k + 1)) (greedyPrefix σ k)
      have hinter : ((S : Set α) ∩ greedyPrefix σ (k + 1)) ∩ greedyPrefix σ k =
          (S : Set α) ∩ greedyPrefix σ k := by
        ext x; simp only [mem_inter_iff]
        exact ⟨fun ⟨⟨hxS, _⟩, hpk⟩ ↦ ⟨hxS, hpk⟩,
          fun ⟨hxS, hpk⟩ ↦ ⟨⟨hxS, greedyPrefix_mono σ k hpk⟩, hpk⟩⟩
      have hunion : ((S : Set α) ∩ greedyPrefix σ (k + 1)) ∪ greedyPrefix σ k =
          greedyPrefix σ (k + 1) := by
        ext x
        rw [greedyPrefix_succ σ hk']
        simp only [mem_union, mem_inter_iff, mem_insert_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, hx⟩ ↦ hx) Or.inr,
          fun h ↦ h.elim (fun hxe ↦ Or.inl ⟨hxe ▸ hmem, Or.inl hxe⟩) Or.inr⟩
      rw [hinter, hunion] at hsubmod
      have hrk_le := P.rk_mono (greedyPrefix_mono σ k)
      dsimp only
      omega
    · have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1 ∧ σ i ∈ S) =
          Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ σ i ∈ S) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hi, hiS⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hi).resolve_right fun heq ↦
            hmem ((Fin.ext heq : i = ⟨k, hk'⟩) ▸ hiS), hiS⟩,
          fun ⟨hlt, hiS⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hiS⟩⟩
      have hcap : (S : Set α) ∩ greedyPrefix σ (k + 1) = (S : Set α) ∩ greedyPrefix σ k := by
        ext x
        rw [greedyPrefix_succ σ hk']
        simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hxS, hx⟩ ↦ ⟨hxS, hx.resolve_left fun heq ↦ hmem (heq ▸ hxS)⟩,
          fun ⟨hxS, hpk⟩ ↦ ⟨hxS, Or.inr hpk⟩⟩
      rw [hfilt, hcap]
      exact ihk

private lemma exists_base_of_enum (P : Polymatroid α) {n : ℕ} (σ : Fin n → α)
    (hσ_inj : Injective σ) (hσ_mem : ∀ i, σ i ∈ P.E)
    (hσ_full : greedyPrefix σ n = P.E) :
    ∃ a ∈ P.bases, ∀ k ≤ n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), a (σ i) =
        P.rk (greedyPrefix σ k) := by
  classical
  let val : Fin n → ℕ := fun i ↦ P.rk (greedyPrefix σ (i.val + 1)) - P.rk (greedyPrefix σ i.val)
  let a : α → ℕ := fun x ↦ if hx : ∃ i : Fin n, σ i = x then val hx.choose else 0
  have ha_sigma : ∀ i : Fin n, a (σ i) = val i := fun i ↦ by
    dsimp only [a]
    split_ifs with hex
    · exact congrArg val (hσ_inj hex.choose_spec)
    · exact False.elim (hex ⟨i, rfl⟩)
  have ha_zero : ∀ e ∉ P.E, a e = 0 := fun e he ↦ by
    dsimp only [a]
    split_ifs with hex
    · obtain ⟨i, rfl⟩ := hex
      exact False.elim (he (hσ_mem i))
    · rfl
  have ha_disc : a ∈ P.discreteSet := by
    refine ⟨ha_zero, fun S ↦ ?_⟩
    have hsum1 : ∑ x ∈ S, a x = ∑ x ∈ S.filter (· ∈ P.E), a x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ P.E) a]
      have hz : ∑ x ∈ S.filter (fun x ↦ ¬ x ∈ P.E), a x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ ha_zero x (Finset.mem_filter.mp hx).2
      rw [hz, add_zero]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n ∧ σ i ∈ S), val i =
        ∑ x ∈ S.filter (· ∈ P.E), a x := by
      refine Finset.sum_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2.2, hσ_mem i⟩)
        (fun _ _ _ _ h ↦ hσ_inj h) (fun x hx ↦ ?_) (fun i _ ↦ (ha_sigma i).symm)
      obtain ⟨hxS, hxE⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, hi, rfl⟩ := hσ_full ▸ hxE
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hxS⟩, rfl⟩
    have hle := greedy_prefix_sum_le P σ S n le_rfl
    rw [hσ_full, P.rk_inter_ground (S : Set α)] at hle
    rw [hsum1, ← hbij]
    exact hle
  have hsum_pref : ∀ k ≤ n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), a (σ i) = P.rk (greedyPrefix σ k) := by
    intro k hk
    induction k with
    | zero => simp [greedyPrefix_zero]
    | succ k ih =>
      have hk' : k < n := hk
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : (⟨k, hk'⟩ : Fin n) ∉
          Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by simp
      rw [hfilt, Finset.sum_insert hnotMem, ih (Nat.le_of_lt hk'), ha_sigma ⟨k, hk'⟩]
      have hrk_le := P.rk_mono (greedyPrefix_mono σ k)
      dsimp only [val]
      omega
  have ha_tot : ∑ x ∈ P.finite_ground.toFinset, a x = P.r := by
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n), a (σ i) =
        ∑ x ∈ P.finite_ground.toFinset, a x := by
      refine Finset.sum_bij (fun i _ ↦ σ i)
        (fun i _ ↦ P.finite_ground.mem_toFinset.mpr (hσ_mem i))
        (fun _ _ _ _ h ↦ hσ_inj h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨i, hi, rfl⟩ := hσ_full ▸ (P.finite_ground.mem_toFinset.mp hx)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    rw [← hbij, hsum_pref n le_rfl, hσ_full, rk_ground]
  exact ⟨a, ⟨ha_disc, ha_tot⟩, hsum_pref⟩

/-- For any ground subset `I ⊆ P.E`, there exists a base `a ∈ P.bases` attaining
`∑ i ∈ I, a i = P.rk I`. -/
theorem exists_mem_bases_sum_eq_rk (P : Polymatroid α) {I : Set α} (hI : I ⊆ P.E) :
    ∃ a ∈ P.bases, ∑ i ∈ (P.finite_ground.subset hI).toFinset, a i = P.rk I := by
  classical
  let Efin : Finset α := P.finite_ground.toFinset
  let Ifin : Finset α := (P.finite_ground.subset hI).toFinset
  have hIE : Ifin ⊆ Efin := fun x hx ↦ P.finite_ground.mem_toFinset.mpr
    (hI ((P.finite_ground.subset hI).mem_toFinset.mp hx))
  let Dfin : Finset α := Efin \ Ifin
  let m : ℕ := Ifin.card
  let d : ℕ := Dfin.card
  let e1 : Fin m ≃ ↥Ifin := (Fintype.equivFinOfCardEq (Fintype.card_coe Ifin)).symm
  let e2 : Fin d ≃ ↥Dfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Dfin)).symm
  let σ : Fin (m + d) → α := fun k ↦
    if hk : k.val < m then (e1 ⟨k.val, hk⟩).val else (e2 ⟨k.val - m, by omega⟩).val
  have hσ_mem : ∀ k, σ k ∈ P.E := fun k ↦ by
    dsimp only [σ]
    split_ifs with hk
    · exact P.finite_ground.mem_toFinset.mp (hIE (e1 ⟨k.val, hk⟩).property)
    · exact P.finite_ground.mem_toFinset.mp (Finset.mem_sdiff.mp (e2 ⟨k.val -
        m, by omega⟩).property).1
  have hσ_inj : Injective σ := by
    intro k₁ k₂ heq
    dsimp only [σ] at heq
    by_cases h1 : k₁.val < m <;> by_cases h2 : k₂.val < m
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ) (e1.injective (Subtype.ext heq)))
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm₁ : (e1 ⟨k₁.val, h1⟩).val ∈ Ifin := (e1 _).property
      rw [heq] at hm₁
      exact False.elim ((Finset.mem_sdiff.mp (e2 ⟨k₂.val - m, by omega⟩).property).2 hm₁)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm₁ : (e2 ⟨k₁.val - m, by omega⟩).val ∈ Dfin := (e2 _).property
      rw [heq] at hm₁
      exact False.elim ((Finset.mem_sdiff.mp hm₁).2 (e1 ⟨k₂.val, h2⟩).property)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hval := congr_arg (Fin.val : Fin d → ℕ) (e2.injective (Subtype.ext heq))
      dsimp only at hval
      exact Fin.ext (by omega)
  have hpref_m : greedyPrefix σ m = I := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hxI : σ i ∈ Ifin := by dsimp only [σ]; simp [hi, (e1 _).property]
      exact (P.finite_ground.subset hI).mem_toFinset.mp hxI
    · intro hxI
      let j := e1.symm ⟨x, (P.finite_ground.subset hI).mem_toFinset.mpr hxI⟩
      refine ⟨⟨j.val, by omega⟩, j.isLt, ?_⟩
      dsimp only [σ]; simp [j.isLt, j]
  have hpref_full : greedyPrefix σ (m + d) = P.E := by
    ext x
    refine ⟨fun ⟨i, _, heq⟩ ↦ heq ▸ hσ_mem i, fun hxE ↦ ?_⟩
    have hxEfin : x ∈ Efin := P.finite_ground.mem_toFinset.mpr hxE
    by_cases hxI : x ∈ Ifin
    · let j := e1.symm ⟨x, hxI⟩
      refine ⟨⟨j.val, by omega⟩, by omega, ?_⟩
      dsimp only [σ]; simp [j.isLt, j]
    · let j := e2.symm ⟨x, Finset.mem_sdiff.mpr ⟨hxEfin, hxI⟩⟩
      refine ⟨⟨m + j.val, by omega⟩, by omega, ?_⟩
      dsimp only [σ]; have hnot : ¬ (m + j.val < m) := by omega
      simp [hnot, j]
  obtain ⟨a, ha, hsum⟩ := exists_base_of_enum P σ hσ_inj hσ_mem hpref_full
  refine ⟨a, ha, ?_⟩
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) ↦ i.val < m), a (σ i) =
      ∑ x ∈ Ifin, a x := by
    refine Finset.sum_bij (fun i _ ↦ σ i)
      (fun i hi ↦ (P.finite_ground.subset hI).mem_toFinset.mpr
        (hpref_m ▸ (⟨i, (Finset.mem_filter.mp hi).2, rfl⟩ : σ i ∈ greedyPrefix σ m)))
      (fun _ _ _ _ h ↦ hσ_inj h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨i, hi, rfl⟩ := hpref_m ▸ ((P.finite_ground.subset hI).mem_toFinset.mp hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
  rw [← hbij, hsum m (Nat.le_add_right m d), hpref_m]

/-- Every finite integer polymatroid has at least one discrete base. -/
lemma bases_nonempty (P : Polymatroid α) : P.bases.Nonempty :=
  let ⟨a, ha, _⟩ := P.exists_mem_bases_sum_eq_rk (empty_subset P.E)
  ⟨a, ha⟩

/-- For every `S : Finset α`, the set of base coordinate sums `∑ i ∈ S, a i` over `a ∈ P.bases`
is bounded above. -/
lemma bddAbove_sum_bases (P : Polymatroid α) (S : Finset α) :
    BddAbove ((fun a : α → ℕ ↦ ∑ i ∈ S, a i) '' P.bases) :=
  ⟨P.rk (S : Set α), by rintro _ ⟨a, ha, rfl⟩; exact ha.1.2 S⟩

/-- Rank-supremum characterization on subsets `I ⊆ P.E`: `P.rk I` equals the supremum of
`∑ i ∈ I, a i` over all discrete bases `a ∈ P.bases`. -/
theorem rk_eq_sSup_bases (P : Polymatroid α) {I : Set α} (hI : I ⊆ P.E) :
    P.rk I =
      sSup ((fun a : α → ℕ ↦ ∑ i ∈ (P.finite_ground.subset hI).toFinset, a i) '' P.bases) := by
  let S : Finset α := (P.finite_ground.subset hI).toFinset
  have hS_coe : (S : Set α) = I := (P.finite_ground.subset hI).coe_toFinset
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hsum⟩ := P.exists_mem_bases_sum_eq_rk hI
    exact le_csSup (P.bddAbove_sum_bases S) ⟨a, ha, hsum⟩
  · refine csSup_le (P.bases_nonempty.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    simpa [hS_coe] using ha.1.2 S

/-- Base-set extensionality: two polymatroids on the same ground set with identical discrete base
sets are equal. -/
theorem eq_of_bases_eq {P Q : Polymatroid α} (hE : P.E = Q.E) (hB : P.bases = Q.bases) :
    P = Q := by
  refine Polymatroid.ext hE fun X hX ↦ ?_
  have hXQ : X ⊆ Q.E := hE ▸ hX
  rw [P.rk_eq_sSup_bases hX, Q.rk_eq_sSup_bases hXQ, hB]

end Bases

/-! ### 2. Matroid–Polymatroid Minor and Connectedness Bridge -/

section MatroidBridge

variable {α : Type*}

/-- Deletion in `ofMatroid M` agrees with `ofMatroid (M ＼ D)`. -/
theorem ofMatroid_delete (M : Matroid α) [M.Finite] (D : Set α) :
    (ofMatroid M).delete D = ofMatroid (M ＼ D) := by
  refine Polymatroid.ext (by simp) fun X _ ↦ ?_
  rw [delete_rk_eq_sdiff, ofMatroid_rk, ofMatroid_rk, Matroid.delete_rk_eq]

/-- Contraction in `ofMatroid M` agrees with `ofMatroid (M ／ C)`. -/
theorem ofMatroid_contract (M : Matroid α) [M.Finite] (C : Set α) :
    (ofMatroid M).contract C = ofMatroid (M ／ C) := by
  refine Polymatroid.ext (by simp) fun X _ ↦ ?_
  rw [contract_rk, ofMatroid_rk, ofMatroid_rk, ofMatroid_rk]
  have h := M.contract_rk_add_rk_eq C X
  omega

/-- A finite matroid `M` is connected iff its associated `1`-polymatroid `ofMatroid M` is
connected. -/
theorem ofMatroid_connected_iff (M : Matroid α) [M.Finite] :
    (ofMatroid M).Connected ↔ M.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl, Matroid.connected_iff_forall_tutteConn_pos]
  simp only [ofMatroid_ground, ofMatroid_r, ofMatroid_rk]
  constructor
  · intro h X hXE hXne hcompl
    have hXtop : X ≠ M.E := fun heq ↦ by
      rw [heq, sdiff_self] at hcompl
      exact not_nonempty_empty hcompl
    have hlt := h X hXE hXne hXtop
    have hadd := M.tutteConn_add_rank X
    omega
  · intro h X hXE hXne hXtop
    have hcompl : (M.E \ X).Nonempty :=
      sdiff_nonempty.mpr fun hsub ↦ hXtop (Subset.antisymm hXE hsub)
    have hpos := h hXE hXne hcompl
    have hadd := M.tutteConn_add_rank X
    omega

private lemma sum_finset_indicator_one (S : Finset α) (B : Set α) :
    ∑ i ∈ S, Set.indicator B (fun _ ↦ (1 : ℕ)) i = (B ∩ (S : Set α)).ncard := by
  classical
  have hfin : (B ∩ (S : Set α)).Finite := S.finite_toSet.subset inter_subset_right
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ B)]
  have h0 : ∑ i ∈ S.filter (fun x ↦ ¬ x ∈ B), Set.indicator B (fun _ ↦ (1 : ℕ)) i = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 _
  have h1 : ∑ i ∈ S.filter (· ∈ B), Set.indicator B (fun _ ↦ (1 : ℕ)) i =
      (S.filter (· ∈ B)).card := by
    rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_filter.mp hx).2 _,
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [h0, add_zero, h1, Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext x
  simp [and_comm]

/-- The discrete bases of `ofMatroid M` are precisely the `0`/`1`-indicator vectors of bases of
`M`. -/
theorem ofMatroid_bases_iff (M : Matroid α) [M.Finite] (a : α → ℕ) :
    a ∈ (ofMatroid M).bases ↔ ∃ B, M.IsBase B ∧ a = Set.indicator B (fun _ ↦ 1) := by
  classical
  constructor
  · intro ha
    let B : Set α := {e ∈ M.E | a e = 1}
    have hBE : B ⊆ M.E := fun _ h ↦ h.1
    have ha_le1 : ∀ e, a e ≤ 1 := fun e ↦
      (discreteSet_apply_le_rk_singleton ha.1 e).trans
        (ofMatroid_isKPolymatroid_one M |> fun hk ↦ (isKPolymatroid_iff 1 (ofMatroid M)).mp hk e)
    have ha_eq : a = Set.indicator B (fun _ ↦ 1) := by
      ext e
      by_cases he : e ∈ B
      · rw [Set.indicator_of_mem he]; exact he.2
      · rw [Set.indicator_of_notMem he]
        by_cases heE : e ∈ M.E
        · have hne1 : a e ≠ 1 := fun h1 ↦ he ⟨heE, h1⟩
          have hle1 := ha_le1 e
          omega
        · exact discreteSet_apply_eq_zero_of_notMem ha.1 heE
    refine ⟨B, ?_, ha_eq⟩
    let Bfin : Finset α := (M.ground_finite.subset hBE).toFinset
    have hBfin_coe : (Bfin : Set α) = B := (M.ground_finite.subset hBE).coe_toFinset
    have hsumB : ∑ i ∈ Bfin, a i = B.ncard := by
      rw [ha_eq, sum_finset_indicator_one, hBfin_coe, inter_self]
    have hrk_ge : B.ncard ≤ M.rk B := by
      rw [← hsumB, ← hBfin_coe]
      exact ha.1.2 Bfin
    have hrk_eq : M.rk B = B.ncard :=
      le_antisymm (Matroid.rk_le_ncard (M.ground_finite.subset hBE)) hrk_ge
    have hnull : M.nullity B = 0 := by
      rw [Matroid.nullity_def, inter_eq_self_of_subset_left hBE, hrk_eq, Nat.sub_self]
    have hInd : M.Indep B := (M.nullity_eq_zero_iff_indep hBE (M.ground_finite.subset hBE)).mp hnull
    have htot : B.ncard = M.rank := by
      have htot' := ha.2
      rw [ha_eq, sum_finset_indicator_one] at htot'
      have hinter : B ∩ ((ofMatroid M).finite_ground.toFinset : Set α) = B := by
        rw [(ofMatroid M).finite_ground.coe_toFinset, ofMatroid_ground]
        exact inter_eq_left.mpr hBE
      rwa [hinter, ofMatroid_r] at htot'
    obtain ⟨B', hB', hBB'⟩ := hInd.exists_isBase_superset
    have hEq : B = B' := eq_of_subset_of_ncard_le hBB'
      (by rw [htot, hB'.ncard_eq_rank]) (M.ground_finite.subset hB'.subset_ground)
    rwa [hEq]
  · rintro ⟨B, hB, rfl⟩
    refine ⟨⟨fun e he ↦ Set.indicator_of_notMem (fun h ↦ he (hB.subset_ground h)) _,
        fun S ↦ ?_⟩, ?_⟩
    · rw [sum_finset_indicator_one, ofMatroid_rk]
      have hInd : M.Indep (B ∩ (S : Set α)) := hB.indep.inter_right (S : Set α)
      rw [← hInd.rk_eq_ncard]
      exact M.rk_mono inter_subset_right
    · rw [sum_finset_indicator_one, (ofMatroid M).finite_ground.coe_toFinset, ofMatroid_ground,
        inter_eq_left.mpr hB.subset_ground, hB.ncard_eq_rank, ofMatroid_r]

end MatroidBridge

/-! ### 3. Slice-Projection Base Characterization -/

section SliceProjection

variable {α : Type*} {P : Polymatroid α} {e : α}

/-- Minimum coordinate value `P.r - P.rk (P.E \ {e})` achieved at element `e` across bases of
`P`. -/
@[expose] def sliceMin (P : Polymatroid α) (e : α) : ℕ := P.r - P.rk (P.E \ {e})

/-- Unfolded definition of `Polymatroid.sliceMin`. -/
lemma sliceMin_def (P : Polymatroid α) (e : α) : P.sliceMin e = P.r - P.rk (P.E \ {e}) := rfl

/-- Subtraction-free identity for `Polymatroid.sliceMin`:
`P.sliceMin e + P.rk (P.E \ {e}) = P.r`. -/
lemma sliceMin_add_rk_sdiff (P : Polymatroid α) (e : α) :
    P.sliceMin e + P.rk (P.E \ {e}) = P.r := by
  have := P.rk_le_r (P.E \ {e})
  rw [sliceMin_def]
  omega

/-- `P.sliceMin e` is bounded above by `P.rk {e}`. -/
lemma sliceMin_le_rk_singleton (P : Polymatroid α) (e : α) : P.sliceMin e ≤ P.rk {e} := by
  have hsub : P.E ⊆ (P.E \ {e}) ∪ {e} := fun x hx ↦
    (em (x = e)).elim Or.inr fun hne ↦ Or.inl ⟨hx, hne⟩
  have hle : P.r ≤ P.rk (P.E \ {e}) + P.rk {e} :=
    (P.rk_mono hsub).trans (P.rk_union_le_add (P.E \ {e}) {e})
  have hadd := P.sliceMin_add_rk_sdiff e
  omega

/-- Every base `a ∈ P.bases` satisfies `P.sliceMin e ≤ a e`. -/
lemma sliceMin_le_of_mem_bases {P : Polymatroid α} {a : α → ℕ} (ha : a ∈ P.bases) (e : α) :
    P.sliceMin e ≤ a e := by
  classical
  by_cases he : e ∈ P.E
  · let Efin : Finset α := P.finite_ground.toFinset
    have heE : e ∈ Efin := P.finite_ground.mem_toFinset.mpr he
    have hsplit : a e + ∑ i ∈ Efin.erase e, a i = P.r := by
      rw [Finset.add_sum_erase Efin a heE]
      exact ha.2
    have hcoe : ((Efin.erase e : Finset α) : Set α) = P.E \ {e} := by
      ext x; simp [Efin]
    have hle : ∑ i ∈ Efin.erase e, a i ≤ P.rk (P.E \ {e}) := by
      rw [← hcoe]
      exact ha.1.2 (Efin.erase e)
    have hadd := P.sliceMin_add_rk_sdiff e
    omega
  · have hsdiff : P.E \ {e} = P.E := sdiff_singleton_eq_self he
    have hadd := P.sliceMin_add_rk_sdiff e
    rw [hsdiff, rk_ground] at hadd
    omega

/-- Every base `a ∈ P.bases` satisfies `a e ≤ P.rk {e}`. -/
lemma apply_le_rk_singleton_of_mem_bases {P : Polymatroid α} {a : α → ℕ} (ha : a ∈ P.bases)
    (e : α) : a e ≤ P.rk {e} :=
  discreteSet_apply_le_rk_singleton ha.1 e

/-- **Slice-Projection Base Characterization**: for `e ∈ P.E` and `P.sliceMin e ≤ j ≤ P.rk {e}`,
the bases of the elementary compression `P.lCompress e j` are precisely the restrictions (with
coordinate `e` zeroed out) of bases `a ∈ P.bases` lying in the slice `a e = j`. -/
theorem mem_lCompress_bases_iff {P : Polymatroid α} {e : α} (he : e ∈ P.E) {j : ℕ}
    (hmin : P.sliceMin e ≤ j) (hmax : j ≤ P.rk {e}) (b : α → ℕ) :
    b ∈ (P.lCompress e j).bases ↔
      ∃ a ∈ P.bases, a e = j ∧ b e = 0 ∧ ∀ x ≠ e, b x = a x := by
  classical
  have hr_comp : (P.lCompress e j).r = P.r - j := by
    rw [lCompress_r_of_le P e hmax]
    have hadd := P.sliceMin_add_rk_sdiff e
    exact min_eq_right (by omega)
  have hj_le_r : j ≤ P.r := hmax.trans (P.rk_le_r {e})
  let Efin : Finset α := P.finite_ground.toFinset
  have heE : e ∈ Efin := P.finite_ground.mem_toFinset.mpr he
  have hE_comp : (P.lCompress e j).finite_ground.toFinset = Efin.erase e := by
    ext x
    simp only [Finite.mem_toFinset, lCompress_ground, mem_sdiff, mem_singleton_iff,
      Finset.mem_erase, Efin]
    exact and_comm
  constructor
  · intro hb
    let a : α → ℕ := fun x ↦ if x = e then j else b x
    have hae : a e = j := ite_eq_left rfl
    have hbe : b e = 0 :=
      discreteSet_apply_eq_zero_of_notMem hb.1 (by rw [lCompress_ground]; exact fun h ↦ h.2 rfl)
    have hne : ∀ x ≠ e, b x = a x := fun x hx ↦ (ite_eq_right hx).symm
    have ha_zero : ∀ x ∉ P.E, a x = 0 := fun x hx ↦ by
      have hne_e : x ≠ e := fun h ↦ hx (h ▸ he)
      rw [← hne x hne_e]
      exact discreteSet_apply_eq_zero_of_notMem hb.1
        (by rw [lCompress_ground]; exact fun h ↦ hx h.1)
    have ha_disc : a ∈ P.discreteSet := by
      refine ⟨ha_zero, fun S ↦ ?_⟩
      by_cases heS : e ∈ S
      · let S' := S.erase e
        have hsumS : ∑ i ∈ S, a i = j + ∑ i ∈ S', b i := by
          rw [← Finset.add_sum_erase S a heS, hae]
          congr 1
          exact Finset.sum_congr rfl fun x hx ↦ (hne x (Finset.ne_of_mem_erase hx)).symm
        have hsum_le : ∑ i ∈ S', b i ≤ (P.lCompress e j).rk (S' : Set α) := hb.1.2 S'
        have hrk_comp : (P.lCompress e j).rk (S' : Set α) ≤ P.rk (S : Set α) - j := by
          rw [lCompress_rk_eq_sdiff, min_eq_right hmax]
          have hins : insert e (S' : Set α) = (S : Set α) := by
            ext x; simp [S', heS]
          rw [hins]
          exact Nat.sub_le_sub_right (min_le_right _ _) j
        have hjS : j ≤ P.rk (S : Set α) :=
          hmax.trans (P.rk_mono (singleton_subset_iff.mpr heS))
        omega
      · have hsumS : ∑ i ∈ S, a i = ∑ i ∈ S, b i :=
          Finset.sum_congr rfl fun x hx ↦ (hne x (fun h ↦ heS (h ▸ hx))).symm
        rw [hsumS]
        exact (hb.1.2 S).trans (P.lCompress_rk_le e j (S : Set α))
    have ha_tot : ∑ i ∈ Efin, a i = P.r := by
      rw [← Finset.add_sum_erase Efin a heE, hae]
      have hsum_erase : ∑ i ∈ Efin.erase e, a i = ∑ i ∈ Efin.erase e, b i :=
        Finset.sum_congr rfl fun x hx ↦ (hne x (Finset.ne_of_mem_erase hx)).symm
      rw [hsum_erase, ← hE_comp, hb.2, hr_comp]
      omega
    exact ⟨a, ⟨ha_disc, ha_tot⟩, hae, hbe, hne⟩
  · rintro ⟨a, ha, hae, hbe, hne⟩
    have hb_zero : ∀ x ∉ (P.lCompress e j).E, b x = 0 := fun x hx ↦ by
      rw [lCompress_ground] at hx
      by_cases hxe : x = e
      · exact hxe ▸ hbe
      · have hxE : x ∉ P.E := fun hxP ↦ hx ⟨hxP, hxe⟩
        rw [hne x hxe]
        exact discreteSet_apply_eq_zero_of_notMem ha.1 hxE
    have hb_disc : b ∈ (P.lCompress e j).discreteSet := by
      rw [mem_discreteSet_iff_subset]
      refine ⟨hb_zero, fun S hSE ↦ ?_⟩
      rw [lCompress_ground] at hSE
      have heS : e ∉ S := fun h ↦ (hSE h).2 rfl
      have hsum_b : ∑ i ∈ S, b i = ∑ i ∈ S, a i :=
        Finset.sum_congr rfl fun x hx ↦ hne x (fun h ↦ heS (h ▸ hx))
      rw [lCompress_rk_of_le P e j hSE hmax, le_min_iff]
      refine ⟨?_, ?_⟩
      · rw [hsum_b]; exact ha.1.2 S
      · have hle_ins : ∑ i ∈ S, a i + j ≤ P.rk (insert e (S : Set α)) := by
          have hsum_ins : ∑ i ∈ insert e S, a i = j + ∑ i ∈ S, a i := by
            rw [Finset.sum_insert heS, hae]
          have hins_coe : ((insert e S : Finset α) : Set α) = insert e (S : Set α) := by simp
          rw [add_comm, ← hsum_ins, ← hins_coe]
          exact ha.1.2 (insert e S)
        omega
    have hb_tot : ∑ i ∈ (P.lCompress e j).finite_ground.toFinset, b i = (P.lCompress e j).r := by
      rw [hE_comp]
      have hsum_b : ∑ i ∈ Efin.erase e, b i = ∑ i ∈ Efin.erase e, a i :=
        Finset.sum_congr rfl fun x hx ↦ hne x (Finset.ne_of_mem_erase hx)
      have htot_a := ha.2
      rw [← Finset.add_sum_erase Efin a heE, hae] at htot_a
      rw [hsum_b, hr_comp]
      omega
    exact ⟨hb_disc, hb_tot⟩

/-- `Function.update` formulation of `mem_lCompress_bases_iff` under `[DecidableEq α]`. -/
theorem mem_lCompress_bases_iff_update [DecidableEq α] {P : Polymatroid α} {e : α} (he : e ∈ P.E)
    {j : ℕ} (hmin : P.sliceMin e ≤ j) (hmax : j ≤ P.rk {e}) (b : α → ℕ) :
    b ∈ (P.lCompress e j).bases ↔ ∃ a ∈ P.bases, a e = j ∧ b = Function.update a e 0 := by
  rw [mem_lCompress_bases_iff he hmin hmax b]
  refine ⟨fun ⟨a, ha, hae, hbe, hne⟩ ↦ ⟨a, ha, hae, ?_⟩,
    fun ⟨a, ha, hae, hup⟩ ↦ ⟨a, ha, hae, by simp [hup], fun x hx ↦ by simp [hup, hx]⟩⟩
  ext x
  by_cases hxe : x = e
  · subst hxe; simpa using hbe
  · simp [hne x hxe, hxe]

/-- Compressing `e` at level `P.sliceMin e` coincides with deleting `{e}`. -/
theorem lCompress_eq_delete_of_sliceMin (P : Polymatroid α) (e : α) :
    P.lCompress e (P.sliceMin e) = P.delete {e} := by
  by_cases he : e ∈ P.E
  · refine Polymatroid.ext (by simp) fun X hX ↦ ?_
    rw [lCompress_ground] at hX
    rw [lCompress_rk_of_le P e (P.sliceMin e) hX (P.sliceMin_le_rk_singleton e),
      delete_rk_of_subset P hX]
    have heX : e ∉ X := fun h ↦ (hX h).2 rfl
    have hsub : P.rk X + P.r ≤ P.rk (insert e X) + P.rk (P.E \ {e}) := by
      have h := P.rk_submod (insert e X) (P.E \ {e})
      have hinter : insert e X ∩ (P.E \ {e}) = X := by
        ext x
        simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨hx, hxE, hne⟩ ↦ hx.elim (fun h ↦ False.elim (hne h)) id,
          fun hxX ↦ ⟨Or.inr hxX, hX hxX⟩⟩
      have hunion : insert e X ∪ (P.E \ {e}) = P.E := by
        ext x
        simp only [mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx.elim (fun hxe ↦ hxe ▸ he) fun hxX ↦ (hX hxX).1)
            And.left,
          fun hxE ↦ (em (x = e)).elim (Or.inl ∘ Or.inl) fun hne ↦ Or.inr ⟨hxE, hne⟩⟩
      rwa [hinter, hunion, rk_ground] at h
    have hadd := P.sliceMin_add_rk_sdiff e
    exact min_eq_left (by omega)
  · have hzero : P.sliceMin e = 0 := by
      have hsdiff : P.E \ {e} = P.E := sdiff_singleton_eq_self he
      have hadd := P.sliceMin_add_rk_sdiff e
      rw [hsdiff, rk_ground] at hadd
      omega
    rw [hzero, P.lCompress_zero e]

end SliceProjection

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses for `Polymatroid.bases` and `Polymatroid.discreteSet`
on any nontrivial carrier `α`. -/
theorem exists_mem_bases_and_not_mem_bases (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (a b : α → ℕ),
      P.E.Nonempty ∧ a ∈ P.bases ∧ b ∈ P.discreteSet ∧ b ∉ P.bases := by
  classical
  obtain ⟨x, _, _⟩ := exists_pair_ne α
  let P := singleton x 2
  let a : α → ℕ := fun z ↦ if z = x then 2 else 0
  have ha_disc : a ∈ P.discreteSet := by
    refine ⟨fun z hz ↦ by
        dsimp only [a]; exact ite_eq_right (show z ≠ x from fun h ↦ hz (h ▸ mem_singleton x)),
      fun S ↦ ?_⟩
    by_cases hxS : x ∈ S
    · have hsum : ∑ i ∈ S, a i = 2 := by
        rw [← Finset.add_sum_erase S a hxS]
        have hzero : ∑ i ∈ S.erase x, a i = 0 := Finset.sum_eq_zero fun z hz ↦ by
          dsimp only [a]; exact ite_eq_right (Finset.ne_of_mem_erase hz)
        simp [a, hzero]
      rw [hsum, singleton_rk_of_mem (by simpa using hxS)]
    · have hsum : ∑ i ∈ S, a i = 0 := Finset.sum_eq_zero fun z hz ↦ by
        dsimp only [a]; exact ite_eq_right (show z ≠ x from fun h ↦ hxS (h ▸ hz))
      rw [hsum]
      exact Nat.zero_le _
  have ha_tot : ∑ i ∈ P.finite_ground.toFinset, a i = P.r := by
    have hto : P.finite_ground.toFinset = {x} := by ext z; simp [P]
    rw [hto]
    simp [a, P]
  refine ⟨P, a, 0, ⟨x, mem_singleton x⟩, ⟨ha_disc, ha_tot⟩, P.zero_mem_discreteSet, fun h0 ↦ ?_⟩
  have hsum0 : ∑ i ∈ P.finite_ground.toFinset, (0 : α → ℕ) i = 0 := by simp
  have hr : P.r = 2 := singleton_r x 2
  have := h0.2
  omega

/-- Non-vacuity witness for `mem_lCompress_bases_iff` at a proper intermediate slice
`0 < P.sliceMin e < j < P.rk {e}`, showing `(P.lCompress e j).bases` is nonempty while
`P.lCompress e j` differs from both `P.delete {e}` and `P.contract {e}`. -/
theorem exists_lCompress_proper_slice_bases (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e : α) (j : ℕ) (b : α → ℕ),
      e ∈ P.E ∧ 0 < P.sliceMin e ∧ P.sliceMin e < j ∧ j < P.rk {e} ∧
        b ∈ (P.lCompress e j).bases ∧
        P.lCompress e j ≠ P.delete {e} ∧ P.lCompress e j ≠ P.contract {e} := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hfin : ({x, y} : Set α).Finite := (finite_singleton y).insert x
  let P : Polymatroid α := uniformOn {x, y} hfin 3 4
  have hxE : x ∈ P.E := mem_insert x {y}
  have hrP : P.r = 4 := by
    rw [uniformOn_r, ncard_pair hxy]; rfl
  have hrkx : P.rk {x} = 3 := by
    rw [uniformOn_rk_of_subset hfin 3 4 (singleton_subset_iff.mpr hxE), ncard_singleton]; rfl
  have hsdiff : P.E \ {x} = {y} := by
    ext z; simp only [P, uniformOn_ground, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hz, hzx⟩ ↦ hz.resolve_left hzx, fun h ↦ ⟨Or.inr h, h ▸ hxy.symm⟩⟩
  have hrky : P.rk (P.E \ {x}) = 3 := by
    have hyE : y ∈ P.E := mem_insert_of_mem x rfl
    rw [hsdiff, uniformOn_rk_of_subset hfin 3 4 (singleton_subset_iff.mpr hyE), ncard_singleton]
    rfl
  have hmin_eq : P.sliceMin x = 1 := by
    rw [sliceMin_def, hrP, hrky]
  let a : α → ℕ := fun z ↦ if z = x then 2 else if z = y then 2 else 0
  let b : α → ℕ := fun z ↦ if z = y then 2 else 0
  have ha_disc : a ∈ P.discreteSet := by
    refine ⟨fun z hz ↦ ?_, fun S ↦ ?_⟩
    · have hzx : z ≠ x := fun h ↦ hz (h ▸ mem_insert x {y})
      have hzy : z ≠ y := fun h ↦ hz (h ▸ mem_insert_of_mem x (mem_singleton y))
      simp [a, hzx, hzy]
    · have hsum_le4 : ∑ i ∈ S, a i ≤ 4 := by
        have hsub_sum : ∑ i ∈ S, a i ≤ ∑ i ∈ (insert x ({y} : Finset α)), a i := by
          rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ ({x, y} : Set α))]
          have h0 : ∑ i ∈ S.filter (fun z ↦ ¬ z ∈ ({x, y} : Set α)), a i = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by
              have hnz := (Finset.mem_filter.mp hz).2
              simp [a, show z ≠ x from fun h ↦ hnz (h ▸ Or.inl rfl),
                show z ≠ y from fun h ↦ hnz (h ▸ Or.inr rfl)]
          rw [h0, add_zero]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
          rcases (Finset.mem_filter.mp hz).2 with hzx | hzy
          · exact Finset.mem_insert.mpr (Or.inl hzx)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzy)
        have hxy_sum : ∑ i ∈ insert x ({y} : Finset α), a i = 4 := by
          rw [Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          simp [a, hxy.symm]
        omega
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · have hcard2 : 2 ≤ ((S : Set α) ∩ {x, y}).ncard := by
          have hpair : ({x, y} : Set α) ⊆ (S : Set α) ∩ {x, y} :=
            subset_inter (pair_subset hxS hyS) Subset.rfl
          rw [← ncard_pair hxy]
          exact ncard_le_ncard hpair (hfin.subset inter_subset_right)
        rw [uniformOn_rk]
        exact hsum_le4.trans (le_min (by omega) le_rfl)
      · have hsum2 : ∑ i ∈ S, a i = 2 := by
          rw [← Finset.add_sum_erase S a hxS]
          have hz : ∑ i ∈ S.erase x, a i = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by
              have hne := Finset.ne_of_mem_erase hz
              have hny : z ≠ y := fun h ↦ hyS (h ▸ Finset.mem_of_mem_erase hz)
              simp [a, hne, hny]
          simp [a, hz]
        have hcard1 : 1 ≤ ((S : Set α) ∩ {x, y}).ncard :=
          Nat.pos_of_ne_zero (ncard_ne_zero_of_mem ⟨hxS, mem_insert x {y}⟩
            (hfin.subset inter_subset_right))
        rw [uniformOn_rk]
        exact hsum2.le.trans (le_min (by omega) (by omega))
      · have hsum2 : ∑ i ∈ S, a i = 2 := by
          rw [← Finset.add_sum_erase S a hyS]
          have hz : ∑ i ∈ S.erase y, a i = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by
              have hne := Finset.ne_of_mem_erase hz
              have hnx : z ≠ x := fun h ↦ hxS (h ▸ Finset.mem_of_mem_erase hz)
              simp [a, hne, hnx]
          simp [a, hxy.symm, hz]
        have hcard1 : 1 ≤ ((S : Set α) ∩ {x, y}).ncard :=
          Nat.pos_of_ne_zero (ncard_ne_zero_of_mem ⟨hyS, mem_insert_of_mem x rfl⟩
            (hfin.subset inter_subset_right))
        rw [uniformOn_rk]
        exact hsum2.le.trans (le_min (by omega) (by omega))
      · have hsum0 : ∑ i ∈ S, a i = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            simp [a, show z ≠ x from fun h ↦ hxS (h ▸ hz), show z ≠ y from fun h ↦ hyS (h ▸ hz)]
        rw [hsum0]
        exact Nat.zero_le _
  have ha_tot : ∑ i ∈ P.finite_ground.toFinset, a i = P.r := by
    have hto : P.finite_ground.toFinset = insert x ({y} : Finset α) := by
      ext z; simp [P]
    rw [hto, Finset.sum_insert (by simp [hxy]), Finset.sum_singleton, hrP]
    simp [a, hxy.symm]
  have hb_mem : b ∈ (P.lCompress x 2).bases := by
    rw [mem_lCompress_bases_iff hxE (by omega) (by omega) b]
    refine ⟨a, ⟨ha_disc, ha_tot⟩, by simp [a], by simp [b, hxy], fun z hz ↦ ?_⟩
    simp [a, b, hz]
  have hr_comp : (P.lCompress x 2).r = 2 := by
    rw [lCompress_r_of_le P x (by omega), hrky, hrP]
    rfl
  have hr_del : (P.delete {x}).r = 3 := by
    rw [r_def, delete_ground, delete_rk_of_subset P Subset.rfl, hrky]
  have hr_con : (P.contract {x}).r = 1 := by
    rw [r_def, contract_ground, contract_rk, hsdiff,
      show ({y} ∪ {x} : Set α) = P.E by ext z; simp [P], rk_ground, hrP, hrkx]
  refine ⟨P, x, 2, b, hxE, by omega, by omega, by omega, hb_mem,
    fun h ↦ by have := congr_arg Polymatroid.r h; omega,
    fun h ↦ by have := congr_arg Polymatroid.r h; omega⟩

/-- Non-vacuity and non-tautology witnesses for `Polymatroid.ofMatroid_connected_iff` on any
nontrivial carrier `α`. -/
theorem exists_ofMatroid_connected_and_not_connected (α : Type*) [Nontrivial α] :
    (∃ (M : Matroid α) (hM : M.Finite), 2 ≤ M.E.ncard ∧ (@ofMatroid α M hM).Connected) ∧
      (∃ (M : Matroid α) (hM : M.Finite), 2 ≤ M.E.ncard ∧ ¬ (@ofMatroid α M hM).Connected) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hfin : ({x, y} : Set α).Finite := (finite_singleton y).insert x
  refine ⟨⟨Matroid.unifOn {x, y} 1, ⟨hfin⟩, by rw [Matroid.unifOn_ground, ncard_pair hxy], ?_⟩,
    ⟨Matroid.freeOn {x, y}, ⟨hfin⟩, by rw [Matroid.freeOn_ground, ncard_pair hxy], ?_⟩⟩
  · rw [ofMatroid_connected_iff]
    exact Matroid.unifOn_connected_of_pos le_rfl (by rw [encard_pair hxy]; rfl)
  · rw [ofMatroid_connected_iff]
    intro hconn
    have hcol : (Matroid.freeOn {x, y}).IsColoop x :=
      (Matroid.isColoop_iff_forall_notMem_isCircuit (mem_insert x {y})).mpr fun C hC _ ↦
        hC.not_indep (Matroid.freeOn_indep_iff.mpr hC.subset_ground)
    have hE := hcol.eq_singleton_of_connected
    rw [Matroid.freeOn_ground] at hE
    exact hxy (mem_singleton_iff.mp (hE ▸ mem_insert_of_mem x (mem_singleton y))).symm

end Witnesses

end Polymatroid
