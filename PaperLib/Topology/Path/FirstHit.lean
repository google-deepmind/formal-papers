module

public import Mathlib.Topology.Subpath

/-!
# First-Entry and Last-Exit Stopping Parameters and Irreducible Bridges

Compactness of the unit interval `I = [0, 1]` equips every continuous path `γ : Path x y` in an
arbitrary topological space `X` (requiring no separation axioms on `X`) with canonical extremal
stopping parameters whenever `γ` meets a closed subset `F ⊆ X`:

1. **First-entry and last-exit parameters (`Path.firstHit`, `Path.lastExit`)**: defined on closed
   subsets `F` meeting `Set.range γ` and identified with `sInf (γ ⁻¹' F)` and `sSup (γ ⁻¹' F)` in
   the complete linear order `I`, with attainment, order characterizations, endpoint tests,
   singleton equality criterion, and exact reversal duality `γ.symm.firstHit = σ (γ.lastExit)`.
2. **Frontier hitting and prefix/suffix avoidance**: when `x ∉ F`,
   `γ (γ.firstHit hF h) ∈ frontier F` and the prefix subpath `γ.subpath 0 (γ.firstHit hF h)` meets
   `F` solely at `s = 1`; dually for `y ∉ F` and the suffix subpath
   `γ.subpath (γ.lastExit hF h) 1`.
3. **Frontier-crossing principle and first exit from an open set**: any path from `closure S` to
   `closure Sᶜ` meets `frontier S` for an arbitrary subset `S ⊆ X`; for an open set `U` with
   `x ∈ U` and `y ∉ U`, there is a unique first-exit parameter `t₀ > 0` with `γ t₀ ∈ frontier U`.
4. **Irreducible bridge subpaths between disjoint closed sets**: any path from `A` to `B` for
   disjoint closed `A, B ⊆ X` admits `a < b` in `I` with `γ a ∈ frontier A`, `γ b ∈ frontier B`,
   and `γ.subpath a b` strictly avoiding `A ∪ B` on `Set.Ioo (0 : I) 1`.
5. **Sharpness on `ℝ`**: explicit `[1/3, 2/3]` evaluation and non-attainment witness for `(1/2, 1]`.

## Main declarations

- `Path.firstHit`, `Path.lastExit`, `Path.firstHit_def`, `Path.lastExit_def`: canonical first-entry
  and last-exit stopping parameters in `I`.
- `Path.firstHit_mem`, `Path.firstHit_le_of_mem`, `Path.notMem_of_lt_firstHit`,
  `Path.firstHit_eq_iff`, `Path.firstHit_eq_zero_iff`, `Path.firstHit_pos_iff`,
  `Path.lastExit_mem`, `Path.le_lastExit_of_mem`, `Path.notMem_of_lastExit_lt`,
  `Path.lastExit_eq_iff`, `Path.lastExit_eq_one_iff`, `Path.lastExit_lt_one_iff`,
  `Path.firstHit_le_lastExit`, `Path.firstHit_eq_lastExit_iff_subsingleton`,
  `Path.symm_firstHit`, `Path.symm_lastExit`: stopping-parameter calculus and reversal duality.
- `Path.firstHit_mem_frontier`, `Path.subpath_zero_firstHit_mem_iff`,
  `Path.lastExit_mem_frontier`, `Path.subpath_lastExit_one_mem_iff`: frontier hitting and
  prefix/suffix avoidance.
- `Path.exists_mem_frontier_of_mem_closure`, `Path.exists_mem_frontier`,
  `Path.existsUnique_firstExit_of_isOpen`: frontier-crossing principle and unique open exit.
- `Path.exists_subpath_between_disjoint_isClosed`: irreducible bridge between disjoint closed sets.
- `Path.realUnitPath_firstHit_Icc_third_twoThirds`,
  `Path.realUnitPath_lastExit_Icc_third_twoThirds`,
  `Path.realUnitPath_sInf_Ioc_half_one_notMem`: `[Nontrivial ℝ]` calculation and closedness
  sharpness witnesses.
-/

public section

open Function Set
open scoped Topology unitInterval

namespace Path

section StoppingParameters

variable {X : Type*} [TopologicalSpace X] {x y : X}

private lemma preimage_nonempty_of_range_inter (γ : Path x y) {F : Set X}
    (h : (range γ ∩ F).Nonempty) : (γ ⁻¹' F).Nonempty := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h
  exact ⟨t, ht⟩

/-- The first-entry parameter `τ_min(γ, F) ∈ I` at which `γ : Path x y` enters a closed subset
`F ⊆ X` meeting `Set.range γ`, equal to `sInf (γ ⁻¹' F)` (`Path.firstHit_def`). -/
noncomputable def firstHit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : I :=
  ((hF.preimage γ.continuous).isCompact.exists_isLeast
    (preimage_nonempty_of_range_inter γ h)).choose

/-- The last-exit parameter `τ_max(γ, F) ∈ I` at which `γ : Path x y` leaves a closed subset
`F ⊆ X` meeting `Set.range γ`, equal to `sSup (γ ⁻¹' F)` (`Path.lastExit_def`). -/
noncomputable def lastExit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : I :=
  ((hF.preimage γ.continuous).isCompact.exists_isGreatest
    (preimage_nonempty_of_range_inter γ h)).choose

/-- `Path.firstHit` is the least element of `γ ⁻¹' F` in `I`. -/
theorem isLeast_firstHit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : IsLeast (γ ⁻¹' F) (γ.firstHit hF h) :=
  ((hF.preimage γ.continuous).isCompact.exists_isLeast
    (preimage_nonempty_of_range_inter γ h)).choose_spec

/-- `Path.lastExit` is the greatest element of `γ ⁻¹' F` in `I`. -/
theorem isGreatest_lastExit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : IsGreatest (γ ⁻¹' F) (γ.lastExit hF h) :=
  ((hF.preimage γ.continuous).isCompact.exists_isGreatest
    (preimage_nonempty_of_range_inter γ h)).choose_spec

/-- `Path.firstHit` equals the infimum `sInf (γ ⁻¹' F)` in the complete linear order `I`. -/
theorem firstHit_def (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ.firstHit hF h = sInf (γ ⁻¹' F) :=
  (γ.isLeast_firstHit hF h).isGLB.sInf_eq.symm

/-- `Path.lastExit` equals the supremum `sSup (γ ⁻¹' F)` in the complete linear order `I`. -/
theorem lastExit_def (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ.lastExit hF h = sSup (γ ⁻¹' F) :=
  (γ.isGreatest_lastExit hF h).isLUB.sSup_eq.symm

/-- `γ` lies in `F` at its first-entry parameter `γ.firstHit hF h`. -/
@[simp, grind .]
theorem firstHit_mem (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ (γ.firstHit hF h) ∈ F :=
  (γ.isLeast_firstHit hF h).1

/-- Every parameter `t ∈ I` with `γ t ∈ F` is at least `γ.firstHit hF h`. -/
theorem firstHit_le_of_mem (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) {t : I} (ht : γ t ∈ F) : γ.firstHit hF h ≤ t :=
  (γ.isLeast_firstHit hF h).2 ht

/-- For every parameter `s < γ.firstHit hF h`, `γ s ∉ F`. -/
theorem notMem_of_lt_firstHit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) {s : I} (hs : s < γ.firstHit hF h) : γ s ∉ F :=
  fun hsF ↦ hs.not_ge (γ.firstHit_le_of_mem hF h hsF)

/-- Unique characterization of `Path.firstHit`: `γ.firstHit hF h = t` if and only if `γ t ∈ F` and
`γ s ∉ F` for all `s < t`. -/
theorem firstHit_eq_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) {t : I} :
    γ.firstHit hF h = t ↔ γ t ∈ F ∧ ∀ s < t, γ s ∉ F := by
  constructor
  · rintro rfl
    exact ⟨γ.firstHit_mem hF h, fun s hs ↦ γ.notMem_of_lt_firstHit hF h hs⟩
  · rintro ⟨htF, hlt⟩
    refine le_antisymm (γ.firstHit_le_of_mem hF h htF) ?_
    by_contra! hgt
    exact hlt (γ.firstHit hF h) hgt (γ.firstHit_mem hF h)

/-- `γ.firstHit hF h = 0` if and only if the starting point `x` belongs to `F`. -/
@[simp, grind =]
theorem firstHit_eq_zero_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ.firstHit hF h = 0 ↔ x ∈ F := by
  rw [γ.firstHit_eq_iff hF h, γ.source]
  exact ⟨And.left, fun hx ↦ ⟨hx, fun s hs ↦ absurd hs (not_lt_of_ge s.property.1)⟩⟩

/-- `0 < γ.firstHit hF h` if and only if the starting point `x` does not belong to `F`. -/
theorem firstHit_pos_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : 0 < γ.firstHit hF h ↔ x ∉ F := by
  rw [unitInterval.pos_iff_ne_zero, Ne, γ.firstHit_eq_zero_iff hF h]

/-- `γ` lies in `F` at its last-exit parameter `γ.lastExit hF h`. -/
@[simp, grind .]
theorem lastExit_mem (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ (γ.lastExit hF h) ∈ F :=
  (γ.isGreatest_lastExit hF h).1

/-- Every parameter `t ∈ I` with `γ t ∈ F` is at most `γ.lastExit hF h`. -/
theorem le_lastExit_of_mem (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) {t : I} (ht : γ t ∈ F) : t ≤ γ.lastExit hF h :=
  (γ.isGreatest_lastExit hF h).2 ht

/-- For every parameter `s > γ.lastExit hF h`, `γ s ∉ F`. -/
theorem notMem_of_lastExit_lt (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) {s : I} (hs : γ.lastExit hF h < s) : γ s ∉ F :=
  fun hsF ↦ hs.not_ge (γ.le_lastExit_of_mem hF h hsF)

/-- Unique characterization of `Path.lastExit`: `γ.lastExit hF h = t` if and only if `γ t ∈ F` and
`γ s ∉ F` for all `s > t`. -/
theorem lastExit_eq_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) {t : I} :
    γ.lastExit hF h = t ↔ γ t ∈ F ∧ ∀ s, t < s → γ s ∉ F := by
  constructor
  · rintro rfl
    exact ⟨γ.lastExit_mem hF h, fun s hs ↦ γ.notMem_of_lastExit_lt hF h hs⟩
  · rintro ⟨htF, hgt⟩
    refine le_antisymm ?_ (γ.le_lastExit_of_mem hF h htF)
    by_contra! hlt
    exact hgt (γ.lastExit hF h) hlt (γ.lastExit_mem hF h)

/-- `γ.lastExit hF h = 1` if and only if the endpoint `y` belongs to `F`. -/
@[simp, grind =]
theorem lastExit_eq_one_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ.lastExit hF h = 1 ↔ y ∈ F := by
  rw [γ.lastExit_eq_iff hF h, γ.target]
  exact ⟨And.left, fun hy ↦ ⟨hy, fun s hs ↦ absurd hs (not_lt_of_ge s.property.2)⟩⟩

/-- `γ.lastExit hF h < 1` if and only if the endpoint `y` does not belong to `F`. -/
theorem lastExit_lt_one_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ.lastExit hF h < 1 ↔ y ∉ F := by
  rw [unitInterval.lt_one_iff_ne_one, Ne, γ.lastExit_eq_one_iff hF h]

/-- The first-entry parameter never exceeds the last-exit parameter. -/
theorem firstHit_le_lastExit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) : γ.firstHit hF h ≤ γ.lastExit hF h :=
  γ.firstHit_le_of_mem hF h (γ.lastExit_mem hF h)

/-- `γ.firstHit hF h = γ.lastExit hF h` if and only if `γ ⁻¹' F` is a subsingleton (hence a
singleton, since it is nonempty). -/
theorem firstHit_eq_lastExit_iff_subsingleton (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) :
    γ.firstHit hF h = γ.lastExit hF h ↔ (γ ⁻¹' F).Subsingleton := by
  constructor
  · intro heq t₁ ht₁ t₂ ht₂
    have h₁ : t₁ = γ.firstHit hF h :=
      le_antisymm ((γ.le_lastExit_of_mem hF h ht₁).trans_eq heq.symm)
        (γ.firstHit_le_of_mem hF h ht₁)
    have h₂ : t₂ = γ.firstHit hF h :=
      le_antisymm ((γ.le_lastExit_of_mem hF h ht₂).trans_eq heq.symm)
        (γ.firstHit_le_of_mem hF h ht₂)
    exact h₁.trans h₂.symm
  · intro hsub
    exact hsub (γ.firstHit_mem hF h) (γ.lastExit_mem hF h)

/-- Reversal duality: the first-entry parameter of `γ.symm` in `F` is `σ (γ.lastExit hF h)`. -/
theorem symm_firstHit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty)
    (h' : (range γ.symm ∩ F).Nonempty := by rwa [symm_range]) :
    γ.symm.firstHit hF h' = σ (γ.lastExit hF h) := by
  rw [γ.symm.firstHit_eq_iff hF h']
  refine ⟨by simp, fun s hs ↦ ?_⟩
  rw [symm_apply]
  exact γ.notMem_of_lastExit_lt hF h (unitInterval.lt_symm_comm.mp hs)

/-- Reversal duality: the last-exit parameter of `γ.symm` in `F` is `σ (γ.firstHit hF h)`. -/
theorem symm_lastExit (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty)
    (h' : (range γ.symm ∩ F).Nonempty := by rwa [symm_range]) :
    γ.symm.lastExit hF h' = σ (γ.firstHit hF h) := by
  have hsymm := γ.symm.symm_firstHit hF h' (by rwa [symm_symm])
  have h_eq : γ.symm.symm.firstHit hF (by rwa [symm_symm]) = γ.firstHit hF h := by
    rw [γ.symm.symm.firstHit_eq_iff hF]
    exact ⟨by simp, fun s hs ↦ by simpa using γ.notMem_of_lt_firstHit hF h hs⟩
  have hinv := congrArg σ (hsymm.symm.trans h_eq)
  rwa [unitInterval.symm_symm] at hinv

/-- When `x ∉ F`, `γ` hits `F` for the first time on its topological frontier `frontier F`. -/
theorem firstHit_mem_frontier (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) (hx : x ∉ F) :
    γ (γ.firstHit hF h) ∈ frontier F := by
  set t₀ := γ.firstHit hF h
  have ht₀_pos : (0 : ℝ) < t₀ := (γ.firstHit_pos_iff hF h).mpr hx
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (γ.firstHit_mem hF h), mem_closure_iff.mpr fun V hV ht₀V ↦ ?_⟩
  have hnhds : γ ⁻¹' V ∈ 𝓝 t₀ := (hV.preimage γ.continuous).mem_nhds ht₀V
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let s : I := ⟨max 0 ((t₀ : ℝ) - ε / 2), le_max_left _ _,
    max_le zero_le_one (by linarith [t₀.property.2])⟩
  have hs_lt : s < t₀ := Subtype.coe_lt_coe.mp (max_lt ht₀_pos (by linarith))
  have hs_ball : s ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      abs_of_neg (sub_neg.mpr (show (s : ℝ) < t₀ from hs_lt))]
    have hge : (t₀ : ℝ) - ε / 2 ≤ s := le_max_right _ _
    linarith
  exact ⟨γ s, hball hs_ball, γ.notMem_of_lt_firstHit hF h hs_lt⟩

/-- When `x ∉ F`, the prefix subpath `γ.subpath 0 (γ.firstHit hF h)` belongs to `F` at `s ∈ I` if
and only if `s = 1`. -/
theorem subpath_zero_firstHit_mem_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) (hx : x ∉ F) (s : I) :
    (γ.subpath 0 (γ.firstHit hF h)) s ∈ F ↔ s = 1 := by
  set t₀ := γ.firstHit hF h
  have ht₀_pos : (0 : ℝ) < t₀ := (γ.firstHit_pos_iff hF h).mpr hx
  constructor
  · intro hsF
    by_contra hs1
    have hs_lt : (s : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hs1
    have hcc_lt : Icc.convexComb 0 t₀ s < t₀ := by
      rw [← Subtype.coe_lt_coe, Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
      exact mul_lt_of_lt_one_left ht₀_pos hs_lt
    exact γ.notMem_of_lt_firstHit hF h hcc_lt hsF
  · rintro rfl
    simp [t₀]

/-- When `y ∉ F`, `γ` leaves `F` for the last time on its topological frontier `frontier F`. -/
theorem lastExit_mem_frontier (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) (hy : y ∉ F) :
    γ (γ.lastExit hF h) ∈ frontier F := by
  have h' : (range γ.symm ∩ F).Nonempty := by rwa [symm_range]
  have hmem := γ.symm.firstHit_mem_frontier hF h' hy
  simpa [γ.symm_firstHit hF h h'] using hmem

/-- When `y ∉ F`, the suffix subpath `γ.subpath (γ.lastExit hF h) 1` belongs to `F` at `s ∈ I` if
and only if `s = 0`. -/
theorem subpath_lastExit_one_mem_iff (γ : Path x y) {F : Set X} (hF : IsClosed F)
    (h : (range γ ∩ F).Nonempty) (hy : y ∉ F) (s : I) :
    (γ.subpath (γ.lastExit hF h) 1) s ∈ F ↔ s = 0 := by
  set t₁ := γ.lastExit hF h
  have ht₁_lt : (t₁ : ℝ) < 1 := (γ.lastExit_lt_one_iff hF h).mpr hy
  constructor
  · intro hsF
    by_contra hs0
    have hs_pos : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.mpr hs0
    have hcc_gt : t₁ < Icc.convexComb t₁ 1 s := by
      rw [← Subtype.coe_lt_coe, Icc.coe_convexComb, Icc.coe_one, mul_one]
      nlinarith
    exact γ.notMem_of_lastExit_lt hF h hcc_gt hsF
  · rintro rfl
    simp [t₁]

/-- Frontier-crossing principle: for any subset `S ⊆ X`, every path from `x ∈ closure S` to
`y ∈ closure Sᶜ` meets `frontier S`. -/
theorem exists_mem_frontier_of_mem_closure (γ : Path x y) {S : Set X}
    (hx : x ∈ closure S) (hy : y ∈ closure Sᶜ) :
    ∃ t : I, γ t ∈ frontier S := by
  by_contra! hno
  let A : Set I := γ ⁻¹' closure S
  let B : Set I := γ ⁻¹' closure Sᶜ
  have hA_closed : IsClosed A := isClosed_closure.preimage γ.continuous
  have hB_closed : IsClosed B := isClosed_closure.preimage γ.continuous
  have hAc : Aᶜ = B := by
    ext t
    simp only [A, B, mem_compl_iff, mem_preimage]
    constructor
    · intro htA
      have htS : γ t ∈ Sᶜ := fun htS ↦ htA (subset_closure htS)
      exact subset_closure htS
    · intro htB htA
      exact hno t ((frontier_eq_closure_inter_closure (s := S)).symm ▸ ⟨htA, htB⟩)
  have hA_clopen : IsClopen A := ⟨hA_closed, isClosed_compl_iff.mp (hAc.symm ▸ hB_closed)⟩
  rcases isClopen_iff.mp hA_clopen with hA_empty | hA_univ
  · have h0A : (0 : I) ∈ A := by simpa [A, γ.source] using hx
    exact absurd h0A (hA_empty ▸ notMem_empty 0)
  · have h1B : (1 : I) ∈ B := by simpa [B, γ.target] using hy
    have h1notA : (1 : I) ∉ A := by rwa [← hAc] at h1B
    exact h1notA (hA_univ ▸ mem_univ 1)

/-- Every path starting in an arbitrary set `S ⊆ X` and ending outside `S` meets `frontier S`. -/
theorem exists_mem_frontier (γ : Path x y) {S : Set X} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ t : I, γ t ∈ frontier S :=
  γ.exists_mem_frontier_of_mem_closure (subset_closure hx) (subset_closure hy)

/-- First exit from an open set: if `U ⊆ X` is open and `y ∉ U`, there exists a unique parameter
`t ∈ I` such that `γ t ∉ U` and `γ s ∈ U` for all `s < t`. -/
theorem existsUnique_firstExit_of_isOpen (γ : Path x y) {U : Set X} (hU : IsOpen U)
    (hy : y ∉ U) :
    ∃! t : I, γ t ∉ U ∧ ∀ s < t, γ s ∈ U := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  have hne : (range γ ∩ Uᶜ).Nonempty := ⟨y, γ.target_mem_range, hy⟩
  refine ⟨γ.firstHit hF hne, ?_, fun t ht ↦ ?_⟩
  · refine ⟨γ.firstHit_mem hF hne, fun s hs ↦ ?_⟩
    exact not_not.mp (γ.notMem_of_lt_firstHit hF hne hs)
  · symm
    rw [γ.firstHit_eq_iff hF hne]
    exact ⟨ht.1, fun s hs ↦ not_not.mpr (ht.2 s hs)⟩

/-- For an open set `U ⊆ X` with `x ∈ U` and `y ∉ U`, the first-exit parameter
`t₀ = γ.firstHit hU.isClosed_compl ⟨y, γ.target_mem_range, hy⟩` satisfies `0 < t₀` and
`γ t₀ ∈ frontier U`. -/
theorem firstExit_pos_and_mem_frontier_of_isOpen (γ : Path x y) {U : Set X} (hU : IsOpen U)
    (hx : x ∈ U) (hy : y ∉ U) :
    let t₀ := γ.firstHit hU.isClosed_compl ⟨y, γ.target_mem_range, hy⟩
    0 < t₀ ∧ γ t₀ ∈ frontier U := by
  intro t₀
  have hx' : x ∉ Uᶜ := not_not.mpr hx
  refine ⟨(γ.firstHit_pos_iff hU.isClosed_compl _).mpr hx', ?_⟩
  rw [← frontier_compl]
  exact γ.firstHit_mem_frontier hU.isClosed_compl _ hx'

/-- Irreducible bridge theorem: if `A, B ⊆ X` are disjoint closed sets and `γ : Path x y` runs
from `x ∈ A` to `y ∈ B`, there exist `a < b` in `I` such that `γ a ∈ frontier A`,
`γ b ∈ frontier B`, `γ t ∉ A ∪ B` for all `t ∈ Set.Ioo a b`, and the affine bridge subpath
`γ.subpath a b` avoids `A ∪ B` throughout `Set.Ioo (0 : I) 1`. -/
theorem exists_subpath_between_disjoint_isClosed (γ : Path x y) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hdj : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) :
    ∃ a b : I, a < b ∧ γ a ∈ frontier A ∧ γ b ∈ frontier B ∧
      (∀ t ∈ Ioo a b, γ t ∉ A ∪ B) ∧ ∀ s ∈ Ioo (0 : I) 1, γ.subpath a b s ∉ A ∪ B := by
  have hxB : x ∉ B := hdj.notMem_of_mem_left hx
  have hneB : (range γ ∩ B).Nonempty := ⟨y, γ.target_mem_range, hy⟩
  let b : I := γ.firstHit hB hneB
  have hb_pos : (0 : ℝ) < b := (γ.firstHit_pos_iff hB hneB).mpr hxB
  have hb_front : γ b ∈ frontier B := γ.firstHit_mem_frontier hB hneB hxB
  have hb_mem : γ b ∈ B := γ.firstHit_mem hB hneB
  let α : Path (γ 0) (γ b) := γ.subpath 0 b
  have hγ0A : γ 0 ∈ A := by simpa using hx
  have hneA : (range α ∩ A).Nonempty := ⟨γ 0, α.source_mem_range, hγ0A⟩
  have hγbA : γ b ∉ A := hdj.notMem_of_mem_right hb_mem
  let u₀ : I := α.lastExit hA hneA
  have hu₀_lt : (u₀ : ℝ) < 1 := (α.lastExit_lt_one_iff hA hneA).mpr hγbA
  have hu₀_front : α u₀ ∈ frontier A := α.lastExit_mem_frontier hA hneA hγbA
  let a : I := Icc.convexComb 0 b u₀
  have ha_coe : (a : ℝ) = (u₀ : ℝ) * b := by
    simp [a]
  have hab : a < b := by
    rw [← Subtype.coe_lt_coe, ha_coe]
    exact mul_lt_of_lt_one_left hb_pos hu₀_lt
  have hγa_front : γ a ∈ frontier A := hu₀_front
  have hIoo : ∀ t ∈ Ioo a b, γ t ∉ A ∪ B := by
    rintro t ⟨hat, htb⟩
    have htB : γ t ∉ B := γ.notMem_of_lt_firstHit hB hneB htb
    let u : I := ⟨(t : ℝ) / b, div_nonneg t.property.1 b.property.1,
      div_le_one_of_le₀ htb.le b.property.1⟩
    have hu_gt : u₀ < u := by
      rw [← Subtype.coe_lt_coe]
      exact (lt_div_iff₀ hb_pos).mpr (by rw [← ha_coe]; exact hat)
    have hcc_u : Icc.convexComb 0 b u = t := by
      ext
      simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add, u]
      exact div_mul_cancel₀ (t : ℝ) hb_pos.ne'
    have htA : γ t ∉ A := by
      have hαu : α u ∉ A := α.notMem_of_lastExit_lt hA hneA hu_gt
      change γ (Icc.convexComb 0 b u) ∉ A at hαu
      rwa [hcc_u] at hαu
    exact fun hmem ↦ hmem.elim htA htB
  refine ⟨a, b, hab, hγa_front, hb_front, hIoo, fun s ⟨hs0, hs1⟩ ↦ hIoo _ ⟨?_, ?_⟩⟩
  · rw [← Subtype.coe_lt_coe, Icc.coe_convexComb a b s]
    have hab' : (a : ℝ) < b := hab
    have hs0' : (0 : ℝ) < s := hs0
    nlinarith
  · rw [← Subtype.coe_lt_coe, Icc.coe_convexComb a b s]
    have hab' : (a : ℝ) < b := hab
    have hs1' : (s : ℝ) < 1 := hs1
    nlinarith

end StoppingParameters

section RealWitnesses

/-- The canonical unit-segment path `t ↦ (t : ℝ)` from `0` to `1` in `ℝ`. -/
@[expose]
def realUnitPath : Path (0 : ℝ) 1 :=
  Path.ofLine continuousOn_id rfl rfl

/-- Explicit unfolding of `Path.realUnitPath`. -/
theorem realUnitPath_def : realUnitPath = Path.ofLine continuousOn_id rfl rfl :=
  rfl

/-- Pointwise evaluation of `Path.realUnitPath` at `t : I`. -/
@[simp, grind =]
theorem realUnitPath_apply (t : I) : realUnitPath t = (t : ℝ) :=
  rfl

/-- Witness that `realUnitPath` meets `Icc (1/3) (2/3)` at `1/2`. -/
lemma realUnitPath_inter_Icc_third_twoThirds_nonempty :
    (range realUnitPath ∩ Icc (1 / 3 : ℝ) (2 / 3)).Nonempty :=
  ⟨1 / 2, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩, by norm_num, by norm_num⟩

/-- Positive `[Nontrivial ℝ]` calculation: `realUnitPath` hits `Icc (1/3) (2/3)` at `1/3`. -/
theorem realUnitPath_firstHit_Icc_third_twoThirds :
    realUnitPath.firstHit isClosed_Icc realUnitPath_inter_Icc_third_twoThirds_nonempty =
      ⟨1 / 3, by norm_num, by norm_num⟩ := by
  rw [firstHit_eq_iff]
  refine ⟨by norm_num, fun s hs ↦ ?_⟩
  rw [realUnitPath_apply, mem_Icc, not_and_or]
  exact Or.inl (not_le.mpr (show (s : ℝ) < 1 / 3 from hs))

/-- Positive `[Nontrivial ℝ]` calculation: `realUnitPath` exits `Icc (1/3) (2/3)` at `2/3`. -/
theorem realUnitPath_lastExit_Icc_third_twoThirds :
    realUnitPath.lastExit isClosed_Icc realUnitPath_inter_Icc_third_twoThirds_nonempty =
      ⟨2 / 3, by norm_num, by norm_num⟩ := by
  rw [lastExit_eq_iff]
  refine ⟨by norm_num, fun s hs ↦ ?_⟩
  rw [realUnitPath_apply, mem_Icc, not_and_or]
  exact Or.inr (not_le.mpr (show (2 / 3 : ℝ) < s from hs))

/-- Sharpness of closedness: on `[Nontrivial ℝ]`, the half-open interval `S = Ioc (1/2 : ℝ) 1` is
not closed, meets `range realUnitPath`, and has `sInf (realUnitPath ⁻¹' S) = 1/2`, yet
`realUnitPath (1/2) ∉ S` and `realUnitPath ⁻¹' S` has no minimum element. -/
theorem realUnitPath_sInf_Ioc_half_one_notMem :
    let S : Set ℝ := Ioc (1 / 2) 1
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬ IsClosed S ∧ (range realUnitPath ∩ S).Nonempty ∧
      sInf (realUnitPath ⁻¹' S) = half ∧
      realUnitPath (sInf (realUnitPath ⁻¹' S)) ∉ S ∧
      ¬ ∃ t : I, IsLeast (realUnitPath ⁻¹' S) t := by
  intro S half
  have hnot_closed : ¬ IsClosed S := by
    rw [isClosed_Ioc_iff]
    norm_num
  have hne : (range realUnitPath ∩ S).Nonempty :=
    ⟨1, realUnitPath.target_mem_range, by norm_num [S]⟩
  have hsInf : sInf (realUnitPath ⁻¹' S) = half := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt fun w hw ↦ ?_
      let v : I := ⟨((1 / 2 : ℝ) + w) / 2, by linarith [w.property.1], by linarith [w.property.2]⟩
      have hvS : v ∈ realUnitPath ⁻¹' S := by
        have hw' : (1 / 2 : ℝ) < w := hw
        exact ⟨by change (1 / 2 : ℝ) < ((1 / 2 : ℝ) + w) / 2; linarith,
          by change ((1 / 2 : ℝ) + w) / 2 ≤ 1; linarith [w.property.2]⟩
      have hvw : v < w := by
        rw [← Subtype.coe_lt_coe]
        have hw' : (1 / 2 : ℝ) < w := hw
        change ((1 / 2 : ℝ) + w) / 2 < w
        linarith
      exact (sInf_le hvS).trans_lt hvw
    · exact le_sInf fun t ht ↦ le_of_lt (show (1 / 2 : ℝ) < t from ht.1)
  have hnotMem : realUnitPath (sInf (realUnitPath ⁻¹' S)) ∉ S := by
    rw [hsInf]
    norm_num [S, half]
  have hno_least : ¬ ∃ t : I, IsLeast (realUnitPath ⁻¹' S) t := by
    rintro ⟨t, ht⟩
    have ht_eq : sInf (realUnitPath ⁻¹' S) = t := ht.isGLB.sInf_eq
    exact hnotMem (ht_eq ▸ ht.1)
  exact ⟨hnot_closed, hne, hsInf, hnotMem, hno_least⟩

end RealWitnesses

end Path

end
