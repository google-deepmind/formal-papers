module

public import Mathlib.Topology.Instances.CantorSet

/-!
# Brouwer's Topological Characterization of the Cantor Space

This module proves Brouwer's topological characterization of the Cantor space (1910): every
nonempty, compact, Hausdorff, second-countable (equivalently, compact metrizable), totally
disconnected (equivalently, zero-dimensional) topological space without isolated points is
homeomorphic to `ℕ → Bool` and to the ternary Cantor set `cantorSet`.

1. **Countable clopen algebra**: every clopen subset of a compact second-countable space is a
   finite union of basic open sets from `TopologicalSpace.countableBasis X`, yielding
   `TopologicalSpace.countable_clopens_of_compact_secondCountable`.
2. **Brouwer's characterization theorem**: using a dyadic clopen splitting tree guided by a
   surjection `ℕ → TopologicalSpace.Clopens X`, we construct a continuous bijection from
   `ℕ → Bool` onto `X` and conclude `Nonempty (X ≃ₜ (ℕ → Bool))` and
   `Nonempty (X ≃ₜ cantorSet)`, together with metrizable and zero-dimensional variants and the
   full converse characterization.
3. **Nontrivial witnesses**: `ℕ → Fin 3` satisfies the hypotheses and is homeomorphic to
   `ℕ → Bool`, whereas discrete `Bool` (isolated points) and `[0, 1] ⊆ ℝ` (connectedness despite
   compactness, metrizability, and having no isolated points) fail to be homeomorphic to
   `ℕ → Bool`.

## Main declarations

- `TopologicalSpace.countable_clopens_of_compact_secondCountable`
- `TopologicalSpace.not_isOpen_singleton_pi`
- `TopologicalSpace.not_isOpen_singleton_nat_bool`
- `TopologicalSpace.not_isOpen_singleton_cantorSet`
- `TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated`
- `TopologicalSpace.nonempty_homeomorph_nat_bool_of_metrizable_no_isolated`
- `TopologicalSpace.nonempty_homeomorph_cantorSet_of_no_isolated`
- `TopologicalSpace.nonempty_homeomorph_cantorSet_of_metrizable_no_isolated`
- `TopologicalSpace.nonempty_homeomorph_nat_bool_iff`
- `TopologicalSpace.nonempty_homeomorph_nat_bool_iff_zeroDimensional`
- `TopologicalSpace.nonempty_homeomorph_nat_bool_iff_metrizable`
- `TopologicalSpace.nonempty_homeomorph_cantorSet_iff`
- `TopologicalSpace.nonempty_homeomorph_cantorSet_iff_metrizable`
- `TopologicalSpace.nonempty_homeomorph_pi_nat_fin_three_nat_bool`
- `TopologicalSpace.nonempty_homeomorph_pi_nat_fin_three_cantorSet`
- `TopologicalSpace.not_nonempty_homeomorph_bool_nat_bool`
- `TopologicalSpace.not_isOpen_singleton_Icc_zero_one`
- `TopologicalSpace.not_nonempty_homeomorph_Icc_zero_one_nat_bool`

## References

* Markus Perling, *Unfocused notes on the Markoff equation and T-Singularities*,
  arXiv:2210.12982 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set Topology

namespace TopologicalSpace

/-! ### Countability of the clopen algebra -/

/-- Every compact second-countable topological space has only countably many clopen subsets,
because each clopen subset is compact and open and hence a finite union of basic open sets from
`TopologicalSpace.countableBasis X`. -/
theorem countable_clopens_of_compact_secondCountable
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] :
    Countable (Clopens X) := by
  have hcov : ∀ s : Clopens X,
      ∃ t : Finset (countableBasis X), (s : Set X) = (SetLike.coe t).sUnion :=
    fun s ↦ eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open (countableBasis X)
      (isBasis_countableBasis X) (s : Set X) s.isClosed.isCompact s.isOpen
  let f : Clopens X → Finset (countableBasis X) := fun s ↦ (hcov s).choose
  have hf : Injective f := by
    intro s t hst
    ext1
    rw [(hcov s).choose_spec, (hcov t).choose_spec, show (hcov s).choose = (hcov t).choose from hst]
  exact hf.countable

/-! ### Non-isolation in infinite products and Cantor spaces -/

/-- An infinite product of nontrivial topological spaces has no isolated points. -/
theorem not_isOpen_singleton_pi {ι : Type*} [Infinite ι] {α : ι → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, Nontrivial (α i)] (x : ∀ i, α i) :
    ¬ IsOpen ({x} : Set (∀ i, α i)) := by
  classical
  intro hopen
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hopen x rfl
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
  obtain ⟨a, ha⟩ := exists_ne (x j)
  have hy : Function.update x j a ∈ ({x} : Set (∀ i, α i)) := by
    refine hIu fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simpa [Function.update_of_ne hij] using (hu i hi).2
  have hj_eq : Function.update x j a j = x j := congrFun (mem_singleton_iff.mp hy) j
  exact ha (by simpa using hj_eq)

/-- Cantor space `ℕ → Bool` has no isolated points. -/
theorem not_isOpen_singleton_nat_bool (x : ℕ → Bool) :
    ¬ IsOpen ({x} : Set (ℕ → Bool)) :=
  not_isOpen_singleton_pi x

/-- The ternary Cantor set `cantorSet` has no isolated points. -/
theorem not_isOpen_singleton_cantorSet (x : cantorSet) :
    ¬ IsOpen ({x} : Set cantorSet) := by
  intro hx
  have himg : IsOpen (cantorSetHomeomorphNatToBool '' ({x} : Set cantorSet)) :=
    cantorSetHomeomorphNatToBool.isOpenMap _ hx
  rw [image_singleton] at himg
  exact not_isOpen_singleton_nat_bool (cantorSetHomeomorphNatToBool x) himg

/-! ### Dyadic clopen splitting tree and Brouwer's theorem -/

section BrouwerProof

private lemma exists_clopen_split {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U : Clopens X} (hU : (U : Set X).Nonempty) :
    ∃ V : Clopens X, (U ⊓ V : Set X).Nonempty ∧ (U ⊓ Vᶜ : Set X).Nonempty := by
  have hnot_sub : ¬ (U : Set X).Subsingleton := by
    intro hsub
    obtain ⟨x, hx⟩ := hU
    have heq : (U : Set X) = {x} := hsub.eq_singleton_of_mem hx
    exact hno x (heq ▸ U.isOpen)
  rw [Set.not_subsingleton_iff] at hnot_sub
  obtain ⟨x, hx, y, hy, hxy⟩ := hnot_sub
  obtain ⟨W, hWc, hxW, hyWc⟩ :=
    totallySeparatedSpace_iff_exists_isClopen.mp inferInstance hxy
  exact ⟨⟨W, hWc⟩, ⟨x, hx, hxW⟩, ⟨y, hy, hyWc⟩⟩

private noncomputable def splitClopen {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (n : ℕ) (U : Clopens X) (b : Bool) : Clopens X := by
  classical
  exact if hU : (U : Set X).Nonempty then
    if (U ⊓ B n : Set X).Nonempty ∧ (U ⊓ (B n)ᶜ : Set X).Nonempty then
      Bool.rec (U ⊓ B n) (U ⊓ (B n)ᶜ) b
    else
      let V := (exists_clopen_split hno hU).choose
      Bool.rec (U ⊓ V) (U ⊓ Vᶜ) b
  else
    ⊥

private lemma splitClopen_le {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (n : ℕ) (U : Clopens X) (b : Bool) :
    splitClopen hno B n U b ≤ U := by
  classical
  unfold splitClopen
  split_ifs with hU hB
  · cases b <;> simp [inf_le_left]
  · cases b <;> simp [inf_le_left]
  · exact bot_le

private lemma splitClopen_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (n : ℕ) {U : Clopens X} (hU : (U : Set X).Nonempty) (b : Bool) :
    (splitClopen hno B n U b : Set X).Nonempty := by
  classical
  unfold splitClopen
  rw [dite_eq_left hU]
  split_ifs with hB
  · cases b
    · exact hB.1
    · exact hB.2
  · have hV := (exists_clopen_split hno hU).choose_spec
    cases b
    · exact hV.1
    · exact hV.2

private lemma splitClopen_disjoint {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (n : ℕ) (U : Clopens X) :
    Disjoint (splitClopen hno B n U false) (splitClopen hno B n U true) := by
  classical
  unfold splitClopen
  split_ifs with hU hB
  · exact disjoint_compl_right.mono inf_le_right inf_le_right
  · exact disjoint_compl_right.mono inf_le_right inf_le_right
  · exact disjoint_bot_left

private lemma clopen_inf_sup_compl {X : Type*} [TopologicalSpace X] (U V : Clopens X) :
    (U ⊓ V) ⊔ (U ⊓ Vᶜ) = U := by
  ext x
  by_cases hx : x ∈ V <;> simp

private lemma splitClopen_sup {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (n : ℕ) {U : Clopens X} (hU : (U : Set X).Nonempty) :
    splitClopen hno B n U false ⊔ splitClopen hno B n U true = U := by
  classical
  unfold splitClopen
  rw [dite_eq_left hU]
  split_ifs with hB
  · exact clopen_inf_sup_compl U (B n)
  · exact clopen_inf_sup_compl U _

private lemma splitClopen_le_or_compl {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (n : ℕ) {U : Clopens X} (hU : (U : Set X).Nonempty) (b : Bool) :
    splitClopen hno B n U b ≤ B n ∨ splitClopen hno B n U b ≤ (B n)ᶜ := by
  classical
  by_cases hB : (U ⊓ B n : Set X).Nonempty ∧ (U ⊓ (B n)ᶜ : Set X).Nonempty
  · have heq : splitClopen hno B n U b = Bool.rec (U ⊓ B n) (U ⊓ (B n)ᶜ) b := by
      unfold splitClopen
      rw [dite_eq_left hU, ite_eq_left hB]
    rw [heq]
    cases b
    · exact Or.inl inf_le_right
    · exact Or.inr inf_le_right
  · rw [not_and_or] at hB
    rcases hB with hB1 | hB2
    · right
      refine (splitClopen_le hno B n U b).trans ?_
      intro x hxU hxBn
      exact hB1 ⟨x, hxU, hxBn⟩
    · left
      refine (splitClopen_le hno B n U b).trans ?_
      intro x hxU
      by_contra hxBn
      exact hB2 ⟨x, hxU, hxBn⟩

private noncomputable def clopenBranch {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (s : ℕ → Bool) : ℕ → Clopens X
  | 0 => ⊤
  | n + 1 => splitClopen hno B n (clopenBranch hno B s n) (s n)

private lemma clopenBranch_eq_of_eqOn {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) {n : ℕ} {s t : ℕ → Bool} (h : ∀ i < n, s i = t i) :
    clopenBranch hno B s n = clopenBranch hno B t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [clopenBranch]
    rw [ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

private lemma clopenBranch_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [Nonempty X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (s : ℕ → Bool) (n : ℕ) :
    (clopenBranch hno B s n : Set X).Nonempty := by
  induction n with
  | zero => simp [clopenBranch]
  | succ n ih => exact splitClopen_nonempty hno B n ih (s n)

private lemma clopenBranch_succ_le {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : ℕ → Clopens X) (s : ℕ → Bool) (n : ℕ) :
    clopenBranch hno B s (n + 1) ≤ clopenBranch hno B s n :=
  splitClopen_le hno B n (clopenBranch hno B s n) (s n)

private lemma clopenBranch_iInter_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] [Nonempty X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) (B : ℕ → Clopens X) (s : ℕ → Bool) :
    (⋂ n, (clopenBranch hno B s n : Set X)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (clopenBranch hno B s n : Set X))
    (fun n ↦ clopenBranch_succ_le hno B s n)
    (fun n ↦ clopenBranch_nonempty hno B s n)
    (clopenBranch hno B s 0).isClosed.isCompact
    (fun n ↦ (clopenBranch hno B s n).isClosed)

private lemma clopenBranch_iInter_subsingleton {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] [Nonempty X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {B : ℕ → Clopens X} (hB : Surjective B)
    (s : ℕ → Bool) :
    (⋂ n, (clopenBranch hno B s n : Set X)).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨W, hWc, hxW, hyWc⟩ :=
    totallySeparatedSpace_iff_exists_isClopen.mp inferInstance hxy
  obtain ⟨n, hn⟩ := hB ⟨W, hWc⟩
  have hxn : x ∈ clopenBranch hno B s (n + 1) := (mem_iInter.mp hx) (n + 1)
  have hyn : y ∈ clopenBranch hno B s (n + 1) := (mem_iInter.mp hy) (n + 1)
  rcases splitClopen_le_or_compl hno B n (clopenBranch_nonempty hno B s n) (s n) with hle | hle
  · have hyB : y ∈ B n := hle hyn
    rw [hn] at hyB
    exact hyWc hyB
  · have hxBc : x ∈ (B n)ᶜ := hle hxn
    rw [hn] at hxBc
    exact hxBc hxW

end BrouwerProof

/-- **Brouwer's Theorem (1910)**: every nonempty, compact, Hausdorff, second-countable, totally
disconnected topological space without isolated points is homeomorphic to Cantor space
`ℕ → Bool`. -/
theorem nonempty_homeomorph_nat_bool_of_no_isolated
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X] [Nonempty X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  classical
  have _ : Countable (Clopens X) := countable_clopens_of_compact_secondCountable X
  obtain ⟨B, hB⟩ := exists_surjective_nat (Clopens X)
  let φ : (ℕ → Bool) → X := fun s ↦ (clopenBranch_iInter_nonempty hno B s).choose
  have hφ_mem (s : ℕ → Bool) (n : ℕ) : φ s ∈ clopenBranch hno B s n :=
    mem_iInter.mp (clopenBranch_iInter_nonempty hno B s).choose_spec n
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [continuousAt_def]
    intro U hU
    obtain ⟨V, hVU, hVo, hφV⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, hWc, hφW, hWV⟩ := exists_isClopen_mem_of_isOpen hVo hφV
    obtain ⟨n, hn⟩ := hB ⟨W, hWc⟩
    have hle : clopenBranch hno B s (n + 1) ≤ B n := by
      rcases splitClopen_le_or_compl hno B n (clopenBranch_nonempty hno B s n) (s n) with
        hle | hle
      · exact hle
      · have hnot : φ s ∈ (B n)ᶜ := hle (hφ_mem s (n + 1))
        exact absurd (hn ▸ hφW : φ s ∈ B n) hnot
    let O : Set (ℕ → Bool) := ⋂ i ∈ Finset.range (n + 1), (fun t : ℕ → Bool ↦ t i) ⁻¹' {s i}
    have hOo : IsOpen O := isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete _).preimage (continuous_apply i)
    have hsO : s ∈ O := mem_iInter₂.mpr fun _ _ ↦ rfl
    refine Filter.mem_of_superset (hOo.mem_nhds hsO) fun t ht ↦ ?_
    have heq : clopenBranch hno B t (n + 1) = clopenBranch hno B s (n + 1) :=
      clopenBranch_eq_of_eqOn hno B fun i hi ↦ mem_iInter₂.mp ht i (Finset.mem_range.mpr hi)
    have htW : φ t ∈ W := show φ t ∈ (⟨W, hWc⟩ : Clopens X) from
      hn ▸ hle (heq ▸ hφ_mem t (n + 1))
    exact hVU (hWV htW)
  have hφ_inj : Injective φ := by
    intro s t hst
    by_contra hne
    change s ≠ t at hne
    rw [Function.ne_iff] at hne
    let n := Nat.find hne
    have hlt : ∀ i < n, s i = t i := fun i hi ↦ not_not.mp (Nat.find_min hne hi)
    have hspec : s n ≠ t n := Nat.find_spec hne
    have hbranch_eq : clopenBranch hno B s n = clopenBranch hno B t n :=
      clopenBranch_eq_of_eqOn hno B hlt
    have hdisj : Disjoint (clopenBranch hno B s (n + 1)) (clopenBranch hno B t (n + 1)) := by
      simp only [clopenBranch]
      rw [← hbranch_eq]
      cases hs : s n <;> cases ht : t n
      · exact absurd (hs.trans ht.symm) hspec
      · exact splitClopen_disjoint hno B n (clopenBranch hno B s n)
      · exact (splitClopen_disjoint hno B n (clopenBranch hno B s n)).symm
      · exact absurd (hs.trans ht.symm) hspec
    have hx : φ s ∈ clopenBranch hno B s (n + 1) := hφ_mem s (n + 1)
    have hy : φ t ∈ clopenBranch hno B t (n + 1) := hφ_mem t (n + 1)
    rw [hst] at hx
    exact (Clopens.coe_disjoint.mpr hdisj).notMem_of_mem_left hx hy
  have hφ_surj : Surjective φ := by
    intro x
    let step : ℕ → Clopens X := Nat.rec ⊤ fun n U ↦
      splitClopen hno B n U (if x ∈ splitClopen hno B n U false then false else true)
    let s : ℕ → Bool := fun n ↦ if x ∈ splitClopen hno B n (step n) false then false else true
    have hstep_eq : ∀ n, step n = clopenBranch hno B s n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change splitClopen hno B n (step n) (s n) =
          splitClopen hno B n (clopenBranch hno B s n) (s n)
        rw [ih]
    have hx_mem : ∀ n, x ∈ clopenBranch hno B s n := by
      intro n
      rw [← hstep_eq n]
      induction n with
      | zero =>
        change x ∈ (⊤ : Clopens X)
        exact mem_univ x
      | succ n ih =>
        have hne : (SetLike.coe (step n) : Set X).Nonempty := ⟨x, ih⟩
        have hsup := splitClopen_sup hno B n hne
        have hmem_sup : x ∈ (splitClopen hno B n (step n) false : Set X) ∪
            (splitClopen hno B n (step n) true : Set X) := by
          rw [← Clopens.coe_sup, hsup]
          exact ih
        change x ∈ splitClopen hno B n (step n)
          (if x ∈ splitClopen hno B n (step n) false then false else true)
        split_ifs with hxf
        · exact hxf
        · exact hmem_sup.resolve_left hxf
    refine ⟨s, ?_⟩
    exact clopenBranch_iInter_subsingleton hno hB s (mem_iInter.mpr (hφ_mem s))
      (mem_iInter.mpr hx_mem)
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    hφ_cont).symm⟩

/-- Metrizable form of **Brouwer's Theorem**: every nonempty, compact, metrizable, totally
disconnected topological space without isolated points is homeomorphic to `ℕ → Bool`. -/
theorem nonempty_homeomorph_nat_bool_of_metrizable_no_isolated
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [TotallyDisconnectedSpace X] [Nonempty X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (X ≃ₜ (ℕ → Bool)) :=
  nonempty_homeomorph_nat_bool_of_no_isolated X hno

/-- Ternary Cantor-set form of **Brouwer's Theorem**: every nonempty, compact, Hausdorff,
second-countable, totally disconnected topological space without isolated points is homeomorphic
to `cantorSet`. -/
theorem nonempty_homeomorph_cantorSet_of_no_isolated
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X] [Nonempty X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (X ≃ₜ cantorSet) :=
  let ⟨e⟩ := nonempty_homeomorph_nat_bool_of_no_isolated X hno
  ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩

/-- Metrizable ternary Cantor-set form of **Brouwer's Theorem**: every nonempty, compact,
metrizable, totally disconnected topological space without isolated points is homeomorphic to
`cantorSet`. -/
theorem nonempty_homeomorph_cantorSet_of_metrizable_no_isolated
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [TotallyDisconnectedSpace X] [Nonempty X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (X ≃ₜ cantorSet) :=
  nonempty_homeomorph_cantorSet_of_no_isolated X hno

/-! ### Full iff characterizations (converse of Brouwer's theorem) -/

private lemma totallyDisconnectedSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace Y] (e : X ≃ₜ Y) :
    TotallyDisconnectedSpace X where
  isTotallyDisconnected_univ := by
    intro s _ hs x hx y hy
    have himg : IsPreconnected (e '' s) := hs.image e e.continuous.continuousOn
    have hsub : (e '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) himg
    exact e.injective (hsub (mem_image_of_mem e hx) (mem_image_of_mem e hy))

private lemma not_isOpen_singleton_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hno : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) (x : X) :
    ¬ IsOpen ({x} : Set X) := by
  intro hx
  have himg : IsOpen (e '' ({x} : Set X)) := e.isOpenMap _ hx
  rw [image_singleton] at himg
  exact hno (e x) himg

/-- Complete topological characterization of Cantor space `ℕ → Bool`: a topological space `X`
is homeomorphic to `ℕ → Bool` if and only if `X` is compact, Hausdorff, second-countable,
totally disconnected, nonempty, and has no isolated points. -/
theorem nonempty_homeomorph_nat_bool_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) ↔
      CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) where
  mp := fun ⟨e⟩ ↦
    ⟨e.symm.compactSpace, e.isEmbedding.t2Space, e.isEmbedding.secondCountableTopology,
      totallyDisconnectedSpace_of_homeomorph e, ⟨e.symm (fun _ ↦ false)⟩,
      not_isOpen_singleton_of_homeomorph e not_isOpen_singleton_nat_bool⟩
  mpr := fun ⟨_, _, _, _, _, hno⟩ ↦ nonempty_homeomorph_nat_bool_of_no_isolated X hno

/-- Zero-dimensional topological characterization of Cantor space `ℕ → Bool`: a topological
space `X` is homeomorphic to `ℕ → Bool` if and only if `X` is compact, Hausdorff,
second-countable, zero-dimensional, nonempty, and has no isolated points. -/
theorem nonempty_homeomorph_nat_bool_iff_zeroDimensional (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) ↔
      CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
        ZeroDimensionalSpace X ∧ Nonempty X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) where
  mp h := by
    obtain ⟨hc, ht2, hsc, htd, hne, hno⟩ := (nonempty_homeomorph_nat_bool_iff X).mp h
    exact ⟨hc, ht2, hsc, inferInstance, hne, hno⟩
  mpr := fun ⟨_, _, _, _, _, hno⟩ ↦
    nonempty_homeomorph_nat_bool_of_no_isolated X hno

/-- Metrizable characterization of Cantor space `ℕ → Bool`: a topological space `X` is
homeomorphic to `ℕ → Bool` if and only if `X` is compact, metrizable, totally disconnected,
nonempty, and has no isolated points. -/
theorem nonempty_homeomorph_nat_bool_iff_metrizable (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) ↔
      CompactSpace X ∧ MetrizableSpace X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) where
  mp := fun ⟨e⟩ ↦ by
    have : MetrizableSpace (ℕ → Bool) :=
      cantorSetHomeomorphNatToBool.symm.isEmbedding.metrizableSpace
    exact ⟨e.symm.compactSpace, e.isEmbedding.metrizableSpace,
      totallyDisconnectedSpace_of_homeomorph e, ⟨e.symm (fun _ ↦ false)⟩,
      not_isOpen_singleton_of_homeomorph e not_isOpen_singleton_nat_bool⟩
  mpr := fun ⟨_, _, _, _, hno⟩ ↦
    nonempty_homeomorph_nat_bool_of_metrizable_no_isolated X hno

/-- Complete topological characterization of the ternary Cantor set `cantorSet`: a topological
space `X` is homeomorphic to `cantorSet` if and only if `X` is compact, Hausdorff,
second-countable, totally disconnected, nonempty, and has no isolated points. -/
theorem nonempty_homeomorph_cantorSet_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ cantorSet) ↔
      CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  ⟨fun ⟨e⟩ ↦ (nonempty_homeomorph_nat_bool_iff X).mp ⟨e.trans cantorSetHomeomorphNatToBool⟩,
    fun h ↦ let ⟨e⟩ := (nonempty_homeomorph_nat_bool_iff X).mpr h
      ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩⟩

/-- Metrizable characterization of the ternary Cantor set `cantorSet`: a topological space `X`
is homeomorphic to `cantorSet` if and only if `X` is compact, metrizable, totally disconnected,
nonempty, and has no isolated points. -/
theorem nonempty_homeomorph_cantorSet_iff_metrizable (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ cantorSet) ↔
      CompactSpace X ∧ MetrizableSpace X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  ⟨fun ⟨e⟩ ↦ (nonempty_homeomorph_nat_bool_iff_metrizable X).mp
      ⟨e.trans cantorSetHomeomorphNatToBool⟩,
    fun h ↦ let ⟨e⟩ := (nonempty_homeomorph_nat_bool_iff_metrizable X).mpr h
      ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩⟩

/-! ### Positive and negative `[Nontrivial]` witnesses -/

/-- Positive witness: `ℕ → Fin 3` satisfies all hypotheses of Brouwer's theorem and is
homeomorphic to `ℕ → Bool`. -/
theorem nonempty_homeomorph_pi_nat_fin_three_nat_bool :
    Nonempty ((ℕ → Fin 3) ≃ₜ (ℕ → Bool)) :=
  nonempty_homeomorph_nat_bool_of_no_isolated (ℕ → Fin 3) not_isOpen_singleton_pi

/-- Positive witness: `ℕ → Fin 3` is homeomorphic to the ternary Cantor set `cantorSet`. -/
theorem nonempty_homeomorph_pi_nat_fin_three_cantorSet :
    Nonempty ((ℕ → Fin 3) ≃ₜ cantorSet) :=
  nonempty_homeomorph_cantorSet_of_no_isolated (ℕ → Fin 3) not_isOpen_singleton_pi

/-- Negative witness: `Bool` is nonempty, compact, metrizable, and totally disconnected, yet
has isolated points and is therefore not homeomorphic to `ℕ → Bool`. -/
theorem not_nonempty_homeomorph_bool_nat_bool :
    ¬ Nonempty (Bool ≃ₜ (ℕ → Bool)) := by
  intro h
  have hno := ((nonempty_homeomorph_nat_bool_iff Bool).mp h).2.2.2.2.2
  exact hno false (isOpen_discrete {false})

/-- The compact unit interval `[0, 1] ⊆ ℝ` has no isolated points. -/
theorem not_isOpen_singleton_Icc_zero_one (x : Icc (0 : ℝ) 1) :
    ¬ IsOpen ({x} : Set (Icc (0 : ℝ) 1)) := by
  intro hx
  have hc : IsClopen ({x} : Set (Icc (0 : ℝ) 1)) := ⟨isClosed_singleton, hx⟩
  rcases isClopen_iff.mp hc with h | h
  · exact (Set.singleton_nonempty x).ne_empty h
  · have h01 : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ≠ ⟨1, zero_le_one, le_rfl⟩ :=
      fun heq ↦ zero_ne_one (congrArg Subtype.val heq)
    have h0 : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) = x := by
      simpa using h.symm.subset (mem_univ _)
    have h1 : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) = x := by
      simpa using h.symm.subset (mem_univ _)
    exact h01 (h0.trans h1.symm)

/-- Negative witness: `[0, 1] ⊆ ℝ` is nonempty, compact, metrizable, and has no isolated
points, yet is not totally disconnected and is therefore not homeomorphic to `ℕ → Bool`. -/
theorem not_nonempty_homeomorph_Icc_zero_one_nat_bool :
    ¬ Nonempty (Icc (0 : ℝ) 1 ≃ₜ (ℕ → Bool)) := by
  intro h
  have htd := ((nonempty_homeomorph_nat_bool_iff (Icc (0 : ℝ) 1)).mp h).2.2.2.1
  have hsub : (univ : Set (Icc (0 : ℝ) 1)).Subsingleton :=
    htd.isTotallyDisconnected_univ _ subset_rfl isPreconnected_univ
  have h01 : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ :=
    hsub (mem_univ _) (mem_univ _)
  exact zero_ne_one (congrArg Subtype.val h01)

end TopologicalSpace
