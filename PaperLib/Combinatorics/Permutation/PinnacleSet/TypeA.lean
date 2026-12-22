module

public import PaperLib.Combinatorics.Permutation.PinnacleSet.Basic

/-!
# Type-A Admissible Pinnacle Sets and Binomial Enumeration

Specialization of admissible pinnacle sets to the canonical `n`-element interval
`Finset.Icc 1 n : Finset ℕ` (`PaperLib.Combinatorics.apsIcc n`), recovering the type-$A$
Davis–Nelson–Petersen–Tenner characterization, the exact binomial formula
`pinnacleCountLe n d = (n - 1).choose d` for `1 ≤ n` and `d ≤ (n - 1) / 2`, and the central
binomial theorem `(apsIcc n).card = (n - 1).choose ((n - 1) / 2)`.

## Main declarations

- `PaperLib.Combinatorics.apsIcc`, `PaperLib.Combinatorics.apsIcc_def`,
  `PaperLib.Combinatorics.apsIcc_zero`, `PaperLib.Combinatorics.apsIcc_one`,
  `PaperLib.Combinatorics.empty_mem_apsIcc`, `PaperLib.Combinatorics.mem_apsIcc_iff_exists_perm`:
  type-$A$ admissible pinnacle sets on `[1, n]` and realization via `Equiv.Perm (Fin n)` under
  the 1-based shift `v.val + 1`.
- `PaperLib.Combinatorics.mem_apsIcc_iff`,
  `PaperLib.Combinatorics.two_mul_card_lt_max_of_mem_apsIcc`,
  `PaperLib.Combinatorics.two_mul_card_add_one_le_of_mem_apsIcc`,
  `PaperLib.Combinatorics.card_le_of_mem_apsIcc`, `PaperLib.Combinatorics.card_aps_eq_card_apsIcc`:
  type-$A$ characterization, cardinality upper bound `S.card ≤ (n - 1) / 2`, and generic transport
  bridge.
- `PaperLib.Combinatorics.mem_apsIcc_succ_of_notMem`,
  `PaperLib.Combinatorics.mem_apsIcc_erase_max`,
  `PaperLib.Combinatorics.insert_succ_mem_apsIcc_iff`: restriction and top-element adjunction.
- `PaperLib.Combinatorics.pinnacleCountLe`, `PaperLib.Combinatorics.pinnacleCountLe_def`,
  `PaperLib.Combinatorics.pinnacleCountLe_eq_choose`: exact binomial formula for admissible
  pinnacle sets of cardinality at most `d`.
- `PaperLib.Combinatorics.card_apsIcc`, `PaperLib.Combinatorics.card_apsIcc_two_mul_add_one`,
  `PaperLib.Combinatorics.card_apsIcc_two_mul`, `PaperLib.Combinatorics.card_apsIcc_zero`,
  `PaperLib.Combinatorics.card_aps_of_nonempty`: central binomial formula for `(apsIcc n).card`
  and arbitrary nonempty finite linear orders.

## References

- R. Davis, S. A. Nelson, T. K. Petersen, B. E. Tenner, *The pinnacle set of a permutation*,
  Discrete Math. 341 (2018), DOI `10.1016/j.disc.2018.08.011`.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Adv. Math. 209 (2007),
  DOI `10.1016/j.aim.2006.05.016`.
- T. K. Petersen, *Eulerian Numbers*, Birkhäuser, 2015,
  DOI `10.1007/978-1-4939-3091-3`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511805967`.
* Nicolle González, Pamela E. Harris, Gordon Rojas Kirby, Mariana Smit Vega Garcia, Bridget
  Eileen Tenner, *Pinnacle sets of signed permutations*, arXiv:2301.02628 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

section TypeABasic

/-- The finset of type-$A$ admissible pinnacle sets on `{1, ..., n}` (`Finset.Icc 1 n`). -/
def apsIcc (n : ℕ) : Finset (Finset ℕ) := PaperLib.Finset.aps (Finset.Icc 1 n)

theorem apsIcc_def (n : ℕ) : apsIcc n = PaperLib.Finset.aps (Finset.Icc 1 n) := by rfl

@[simp, grind =] theorem apsIcc_zero : apsIcc 0 = {∅} := by
  rw [apsIcc_def]
  simp

@[simp, grind =] theorem apsIcc_one : apsIcc 1 = {∅} := by
  rw [apsIcc_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, PaperLib.Finset.aps_singleton]

/-- The empty set is always a type-$A$ admissible pinnacle set. -/
theorem empty_mem_apsIcc (n : ℕ) : ∅ ∈ apsIcc n := by
  rw [apsIcc_def]
  exact PaperLib.Finset.empty_mem_aps _

/-- Every type-$A$ admissible pinnacle set in `apsIcc n` is a subset of `Finset.Icc 1 n`. -/
theorem subset_Icc_of_mem_apsIcc {n : ℕ} {S : Finset ℕ} (hS : S ∈ apsIcc n) :
    S ⊆ Finset.Icc 1 n := by
  rw [apsIcc_def] at hS
  exact PaperLib.Finset.subset_of_mem_aps hS

/-- Any subset of a set in `apsIcc n` also lies in `apsIcc n`. -/
theorem subset_mem_apsIcc_of_mem_apsIcc {n : ℕ} {S T : Finset ℕ} (hS : S ∈ apsIcc n)
    (hTS : T ⊆ S) : T ∈ apsIcc n := by
  rw [apsIcc_def] at hS ⊢
  exact PaperLib.Finset.subset_mem_aps_of_mem_aps hS hTS

/-- Realization of `apsIcc n` via permutations `σ : Equiv.Perm (Fin n)` shifted by `v ↦ v.val + 1`.
-/
theorem mem_apsIcc_iff_exists_perm (n : ℕ) (S : Finset ℕ) :
    S ∈ apsIcc n ↔
      ∃ σ : Equiv.Perm (Fin n), σ.peakValSet.image (fun v : Fin n ↦ v.val + 1) = S := by
  let f : Fin n ↪o ℕ :=
    ⟨⟨fun v ↦ v.val + 1, fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)⟩,
      fun {a b} ↦ Nat.add_le_add_iff_right.trans Fin.val_fin_le⟩
  have hIcc : (Finset.univ : Finset (Fin n)).map f.toEmbedding = Finset.Icc 1 n := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Nat.succ_pos _, v.isLt⟩
    · rintro ⟨hy1, hyn⟩
      exact ⟨⟨y - 1, by omega⟩, Nat.sub_add_cancel hy1⟩
  rw [apsIcc_def, ← hIcc, PaperLib.Finset.aps_map f Finset.univ, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rcases (PaperLib.Finset.aps_univ_fin n T).mp hT with ⟨σ, rfl⟩
    refine ⟨σ, ?_⟩
    rw [Finset.map_eq_image]
    rfl
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.peakValSet, (PaperLib.Finset.aps_univ_fin n _).mpr ⟨σ, rfl⟩, ?_⟩
    rw [Finset.map_eq_image]
    rfl

/-- Type-$A$ Davis–Nelson–Petersen–Tenner characterization: `S ∈ apsIcc n` iff `S ⊆ Finset.Icc 1 n`
and `2 * (S.filter (· ≤ s)).card < s` for every `s ∈ S`. -/
theorem mem_apsIcc_iff (n : ℕ) (S : Finset ℕ) :
    S ∈ apsIcc n ↔ S ⊆ Finset.Icc 1 n ∧ ∀ s ∈ S, 2 * (S.filter (· ≤ s)).card < s := by
  rw [apsIcc_def, PaperLib.Finset.mem_aps_iff]
  constructor
  · rintro ⟨hSX, hbound⟩
    refine ⟨hSX, fun s hs ↦ ?_⟩
    have hs_mem : s ∈ Finset.Icc 1 n := hSX hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
    have hsn : s ≤ n := (Finset.mem_Icc.mp hs_mem).2
    have hfilt : (Finset.Icc 1 n).filter (· ≤ s) = Finset.Icc 1 s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hb := hbound s hs
    rw [hfilt, Nat.card_Icc] at hb
    omega
  · rintro ⟨hSX, hbound⟩
    refine ⟨hSX, fun s hs ↦ ?_⟩
    have hs_mem : s ∈ Finset.Icc 1 n := hSX hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
    have hsn : s ≤ n := (Finset.mem_Icc.mp hs_mem).2
    have hfilt : (Finset.Icc 1 n).filter (· ≤ s) = Finset.Icc 1 s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hb := hbound s hs
    rw [hfilt, Nat.card_Icc]
    omega

/-- Any nonempty `S ∈ apsIcc n` satisfies `2 * S.card < S.max' hne`. -/
theorem two_mul_card_lt_max_of_mem_apsIcc {n : ℕ} {S : Finset ℕ} (hS : S ∈ apsIcc n)
    (hne : S.Nonempty) : 2 * S.card < S.max' hne := by
  have hmax_mem : S.max' hne ∈ S := S.max'_mem hne
  have hb := ((mem_apsIcc_iff n S).mp hS).2 (S.max' hne) hmax_mem
  have hfilt : S.filter (· ≤ S.max' hne) = S :=
    Finset.filter_eq_self.mpr fun x hx ↦ S.le_max' x hx
  simpa [hfilt] using hb

/-- Any `S ∈ apsIcc n` with `1 ≤ n` satisfies `2 * S.card + 1 ≤ n`. -/
theorem two_mul_card_add_one_le_of_mem_apsIcc {n : ℕ} {S : Finset ℕ} (hS : S ∈ apsIcc n)
    (hn : 1 ≤ n) : 2 * S.card + 1 ≤ n := by
  by_cases hne : S.Nonempty
  · have hlt := two_mul_card_lt_max_of_mem_apsIcc hS hne
    have hle : S.max' hne ≤ n :=
      (Finset.mem_Icc.mp (subset_Icc_of_mem_apsIcc hS (S.max'_mem hne))).2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simpa using hn

/-- Any `S ∈ apsIcc n` has cardinality at most `(n - 1) / 2`. -/
theorem card_le_of_mem_apsIcc {n : ℕ} {S : Finset ℕ} (hS : S ∈ apsIcc n) :
    S.card ≤ (n - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [apsIcc_zero, Finset.mem_singleton] at hS
    subst hS
    simp
  · have h := two_mul_card_add_one_le_of_mem_apsIcc hS hn
    omega

/-- The number of admissible pinnacle sets of any finite linearly ordered set `X` equals
`(apsIcc X.card).card`. -/
theorem card_aps_eq_card_apsIcc {α : Type*} [LinearOrder α] (X : Finset α) :
    (PaperLib.Finset.aps X).card = (apsIcc X.card).card := by
  rw [apsIcc_def]
  exact PaperLib.Finset.card_aps_eq_of_card_eq (by simp)

end TypeABasic

section DecompositionAndEnumeration

/-- If `n + 1 ∉ S`, admissibility of `S` in `[1, n + 1]` is equivalent to admissibility in
`[1, n]`. -/
theorem mem_apsIcc_succ_of_notMem {n : ℕ} {S : Finset ℕ} (hmem : n + 1 ∉ S) :
    S ∈ apsIcc (n + 1) ↔ S ∈ apsIcc n := by
  rw [mem_apsIcc_iff, mem_apsIcc_iff]
  have hsub : S ⊆ Finset.Icc 1 (n + 1) ↔ S ⊆ Finset.Icc 1 n := by
    constructor
    · intro h x hx
      have hx_icc := Finset.mem_Icc.mp (h hx)
      have hne : x ≠ n + 1 := fun heq ↦ hmem (heq ▸ hx)
      exact Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩
    · intro h x hx
      have hx_icc := Finset.mem_Icc.mp (h hx)
      exact Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩
  rw [hsub]

/-- Erasing `n + 1` from any set in `apsIcc (n + 1)` yields a set in `apsIcc n`. -/
theorem mem_apsIcc_erase_max {n : ℕ} {S : Finset ℕ} (hS : S ∈ apsIcc (n + 1)) :
    S.erase (n + 1) ∈ apsIcc n := by
  have h1 : S.erase (n + 1) ∈ apsIcc (n + 1) :=
    subset_mem_apsIcc_of_mem_apsIcc hS (Finset.erase_subset _ _)
  exact (mem_apsIcc_succ_of_notMem (Finset.notMem_erase (n + 1) S)).mp h1

/-- No set in `apsIcc n` can contain `n + 1`. -/
theorem notMem_succ_of_mem_apsIcc {n : ℕ} {T : Finset ℕ} (hT : T ∈ apsIcc n) :
    n + 1 ∉ T := fun hmem ↦ by
  have hle : n + 1 ≤ n := (Finset.mem_Icc.mp (subset_Icc_of_mem_apsIcc hT hmem)).2
  omega

/-- For `n + 1 ∉ T`, inserting `n + 1` into `T` produces a set in `apsIcc (n + 1)` iff
`T ∈ apsIcc n` and `T.card + 1 ≤ n / 2`. -/
theorem insert_succ_mem_apsIcc_iff {n : ℕ} {T : Finset ℕ} (hT : n + 1 ∉ T) :
    insert (n + 1) T ∈ apsIcc (n + 1) ↔ T ∈ apsIcc n ∧ T.card + 1 ≤ n / 2 := by
  constructor
  · intro h
    have hTn : T ∈ apsIcc n := by
      have h_er := mem_apsIcc_erase_max h
      simpa [Finset.erase_insert hT] using h_er
    have hcard : (insert (n + 1) T).card ≤ ((n + 1) - 1) / 2 := card_le_of_mem_apsIcc h
    rw [Finset.card_insert_of_notMem hT] at hcard
    exact ⟨hTn, by simpa using hcard⟩
  · rintro ⟨hTn, hcard⟩
    have hTIcc : T ⊆ Finset.Icc 1 n := subset_Icc_of_mem_apsIcc hTn
    have hTbound := ((mem_apsIcc_iff n T).mp hTn).2
    rw [mem_apsIcc_iff]
    refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩, ?_⟩, ?_⟩
    · intro x hx
      have hx_icc := Finset.mem_Icc.mp (hTIcc hx)
      exact Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hsT
      · have hfilt : (insert (n + 1) T).filter (· ≤ n + 1) = insert (n + 1) T := by
          refine Finset.filter_eq_self.mpr fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact le_rfl
          · have hxn := (Finset.mem_Icc.mp (hTIcc hxT)).2
            omega
        rw [hfilt, Finset.card_insert_of_notMem hT]
        omega
      · have hsn : s ≤ n := (Finset.mem_Icc.mp (hTIcc hsT)).2
        have hfilt : (insert (n + 1) T).filter (· ≤ s) = T.filter (· ≤ s) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxT, hle⟩
            · omega
            · exact ⟨hxT, hle⟩
          · rintro ⟨hxT, hle⟩
            exact ⟨Or.inr hxT, hle⟩
        rw [hfilt]
        exact hTbound s hsT

/-- The number `pinnacleCountLe n d` of type-$A$ admissible pinnacle sets in `apsIcc n` having
cardinality at most `d`. -/
def pinnacleCountLe (n d : ℕ) : ℕ :=
  ((apsIcc n).filter (fun S ↦ S.card ≤ d)).card

theorem pinnacleCountLe_def (n d : ℕ) :
    pinnacleCountLe n d = ((apsIcc n).filter (fun S ↦ S.card ≤ d)).card := by rfl

@[simp, grind =] theorem pinnacleCountLe_zero_right (n : ℕ) : pinnacleCountLe n 0 = 1 := by
  have hfilt : (apsIcc n).filter (fun S ↦ S.card ≤ 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.le_zero, Finset.card_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ empty_mem_apsIcc n, h⟩⟩
  rw [pinnacleCountLe_def, hfilt, Finset.card_singleton]

@[simp, grind =] theorem pinnacleCountLe_zero_left (d : ℕ) : pinnacleCountLe 0 d = 1 := by
  have hfilt : (apsIcc 0).filter (fun S ↦ S.card ≤ d) = {∅} := by
    ext S
    rw [apsIcc_zero, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [pinnacleCountLe_def, hfilt, Finset.card_singleton]

/-- Above the maximum admissible cardinality `(n - 1) / 2`, `pinnacleCountLe n d` equals
`(apsIcc n).card`. -/
theorem pinnacleCountLe_eq_card_apsIcc {n d : ℕ} (hd : (n - 1) / 2 ≤ d) :
    pinnacleCountLe n d = (apsIcc n).card := by
  rw [pinnacleCountLe_def, Finset.filter_eq_self.mpr]
  intro S hS
  exact (card_le_of_mem_apsIcc hS).trans hd

/-- Pascal recurrence for `pinnacleCountLe` in the admissible regime `d + 1 ≤ n / 2`. -/
theorem pinnacleCountLe_succ_succ {n d : ℕ} (hd : d + 1 ≤ n / 2) :
    pinnacleCountLe (n + 1) (d + 1) = pinnacleCountLe n (d + 1) + pinnacleCountLe n d := by
  rw [pinnacleCountLe_def, pinnacleCountLe_def, pinnacleCountLe_def]
  let F := (apsIcc (n + 1)).filter (fun S ↦ S.card ≤ d + 1)
  have hsplit := (Finset.card_filter_add_card_filter_not (fun S ↦ n + 1 ∈ S) (s := F)).symm
  have hF0 : F.filter (fun S ↦ ¬ n + 1 ∈ S) = (apsIcc n).filter (fun S ↦ S.card ≤ d + 1) := by
    ext S
    simp only [Finset.mem_filter, F]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hnot⟩
      exact ⟨(mem_apsIcc_succ_of_notMem hnot).mp hS, hcard⟩
    · rintro ⟨hS, hcard⟩
      have hnot := notMem_succ_of_mem_apsIcc hS
      exact ⟨⟨(mem_apsIcc_succ_of_notMem hnot).mpr hS, hcard⟩, hnot⟩
  have hF1 : (F.filter (fun S ↦ n + 1 ∈ S)).card =
      ((apsIcc n).filter (fun T ↦ T.card ≤ d)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase (n + 1)) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, F] at hS ⊢
      rcases hS with ⟨⟨hS_aps, hcard⟩, hmem⟩
      refine ⟨mem_apsIcc_erase_max hS_aps, ?_⟩
      rw [Finset.card_erase_of_mem hmem]
      omega
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : n + 1 ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : n + 1 ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro T hT
      simp only [Finset.mem_filter] at hT
      rcases hT with ⟨hTn, hcard⟩
      have hnot : n + 1 ∉ T := notMem_succ_of_mem_apsIcc hTn
      refine ⟨insert (n + 1) T, ?_, Finset.erase_insert hnot⟩
      simp only [Finset.mem_filter, Finset.mem_insert, true_or, and_true, F]
      refine ⟨(insert_succ_mem_apsIcc_iff hnot).mpr ⟨hTn, by omega⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hnot]
      omega
  rw [hF0, hF1] at hsplit
  rw [hsplit, Nat.add_comm]

/-- Exact binomial formula for the number of type-$A$ admissible pinnacle sets of size at most
`d`: for all `1 ≤ n` and `0 ≤ d ≤ (n - 1) / 2`, `pinnacleCountLe n d = (n - 1).choose d`. -/
theorem pinnacleCountLe_eq_choose {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ (n - 1) / 2) :
    pinnacleCountLe n d = (n - 1).choose d := by
  induction n, hn using Nat.le_induction generalizing d with
  | base =>
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  | succ n hn ih =>
    cases d with
    | zero => simp
    | succ d' =>
      have hd' : d' + 1 ≤ n / 2 := by simpa using hd
      rw [pinnacleCountLe_succ_succ hd']
      have h1 : pinnacleCountLe n d' = (n - 1).choose d' := ih (by omega)
      have h2 : pinnacleCountLe n (d' + 1) = (n - 1).choose (d' + 1) := by
        by_cases hle : d' + 1 ≤ (n - 1) / 2
        · exact ih hle
        · have hhalf : (n - 1) / 2 ≤ d' := by omega
          have hhalf1 : (n - 1) / 2 ≤ d' + 1 := by omega
          rw [pinnacleCountLe_eq_card_apsIcc hhalf1, ← pinnacleCountLe_eq_card_apsIcc hhalf, h1]
          have hsum : n - 1 = d' + (d' + 1) := by omega
          exact Nat.choose_symm_of_eq_add hsum
      rw [h1, h2]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simpa [Nat.add_comm] using (Nat.choose_succ_succ m d').symm

/-- Davis–Nelson–Petersen–Tenner central binomial formula: for every `n ≥ 1`,
`(apsIcc n).card = (n - 1).choose ((n - 1) / 2)`. -/
theorem card_apsIcc {n : ℕ} (hn : 1 ≤ n) :
    (apsIcc n).card = (n - 1).choose ((n - 1) / 2) := by
  rw [← pinnacleCountLe_eq_card_apsIcc (le_rfl : (n - 1) / 2 ≤ (n - 1) / 2)]
  exact pinnacleCountLe_eq_choose hn le_rfl

/-- Odd-index central binomial specialization: `(apsIcc (2 * k + 1)).card = (2 * k).choose k`. -/
theorem card_apsIcc_two_mul_add_one (k : ℕ) :
    (apsIcc (2 * k + 1)).card = (2 * k).choose k := by
  simpa [Nat.add_sub_cancel, show 2 * k / 2 = k by omega] using
    card_apsIcc (n := 2 * k + 1) (Nat.succ_pos _)

/-- Even-index specialization (`k ≥ 1`): `(apsIcc (2 * k)).card = (2 * k - 1).choose (k - 1)`. -/
theorem card_apsIcc_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (apsIcc (2 * k)).card = (2 * k - 1).choose (k - 1) := by
  have hn : 1 ≤ 2 * k := by omega
  have hdiv : (2 * k - 1) / 2 = k - 1 := by omega
  simpa [hdiv] using card_apsIcc hn

/-- At `n = 0`, `(apsIcc 0).card = 1`. -/
theorem card_apsIcc_zero : (apsIcc 0).card = 1 := by
  simp [apsIcc_zero]

/-- Central binomial enumeration of admissible pinnacle sets on an arbitrary nonempty finite
linearly ordered set `X`. -/
theorem card_aps_of_nonempty {α : Type*} [LinearOrder α] {X : Finset α} (hX : X.Nonempty) :
    (PaperLib.Finset.aps X).card = (X.card - 1).choose ((X.card - 1) / 2) := by
  rw [card_aps_eq_card_apsIcc, card_apsIcc (Finset.card_pos.mpr hX)]

end DecompositionAndEnumeration

/-! ### Non-vacuity and boundary-sharpness witnesses -/

section TypeAWitnesses

private theorem apsIcc_witnesses :
    ({3, 5} : Finset ℕ) ∈ apsIcc 5 ∧
      ({2, 4} : Finset ℕ) ∉ apsIcc 5 ∧
      ({3, 4} : Finset ℕ) ∉ apsIcc 5 ∧
      (apsIcc 5).card = 6 ∧
      pinnacleCountLe 5 1 = 4 ∧
      pinnacleCountLe 5 3 ≠ Nat.choose 4 3 ∧
      pinnacleCountLe 0 1 ≠ Nat.choose (0 - 1) 1 := by
  have h1 : ({3, 5} : Finset ℕ) ∈ apsIcc 5 := by
    rw [mem_apsIcc_iff]
    refine ⟨by decide, fun s hs ↦ ?_⟩
    fin_cases hs <;> decide
  have h2 : ({2, 4} : Finset ℕ) ∉ apsIcc 5 := by
    rw [mem_apsIcc_iff]
    rintro ⟨_, hb⟩
    have := hb 2 (by simp)
    revert this; decide
  have h3 : ({3, 4} : Finset ℕ) ∉ apsIcc 5 := by
    rw [mem_apsIcc_iff]
    rintro ⟨_, hb⟩
    have := hb 4 (by simp)
    revert this; decide
  have hcard5 : (apsIcc 5).card = 6 := by
    rw [card_apsIcc (by omega)]
    decide
  have hle51 : pinnacleCountLe 5 1 = 4 := by
    rw [pinnacleCountLe_eq_choose (by omega) (by omega)]
    decide
  have hsharp1 : pinnacleCountLe 5 3 ≠ Nat.choose 4 3 := by
    rw [pinnacleCountLe_eq_card_apsIcc (by omega), hcard5]
    decide
  have hsharp2 : pinnacleCountLe 0 1 ≠ Nat.choose (0 - 1) 1 := by
    rw [pinnacleCountLe_zero_left]
    decide
  exact ⟨h1, h2, h3, hcard5, hle51, hsharp1, hsharp2⟩

end TypeAWitnesses

end PaperLib.Combinatorics
