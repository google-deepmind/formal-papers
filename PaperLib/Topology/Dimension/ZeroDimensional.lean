module

public import PaperLib.Topology.Dimension.InductiveDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Dimension.TotallyNormal

/-!
# Vedenisov's Inequality, Zero-Dimensional Coincidence, and Rational-Coordinate Strata

Vedenisov's inequality $\dim X \le \mathrm{Ind}(X)$ on normal spaces, zero-dimensional coincidences
and countable closed sums, diameter-guarded small clopen neighborhoods, completely normal finite
zero-dimensional unions, and rational-coordinate strata (`rationalCoordStratum`,
`rationalCoordCell`) yielding $\dim(\mathbb{R}^n) \le n$.

## Main declarations

- `HasLargeInductiveDimensionLT.hasCoveringDimLT`, `coveringDim_le_largeInductiveDimension`,
  `hasCoveringDimLE_zero_iff_ultranormalSpace`, `zeroDimensionalSpace_lindelof_t1_tfae`,
  `ultranormalSpace_of_countable_isClosed_cover`,
  `Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_diam_le`,
  `exists_pairwiseDisjoint_isOpen_of_disjoint_closure_left`,
  `hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero`, `rationalCoordStratum`,
  `rationalCoordCell`, `hasCoveringDimLE_iUnion_rationalCoordStratum`.

## References

* Olga Frolkina, *All projections of a typical Cantor set are Cantor sets*, arXiv:2212.02982
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Order Set Filter Topology TopologicalSpace

section VedenisovAndZeroDimensionalCoincidence
section Vedenisov
variable {X : Type*} [TopologicalSpace X] [NormalSpace X]
/-- **Vedenisov's inequality** (`HasLargeInductiveDimensionLT` form). -/
theorem HasLargeInductiveDimensionLT.hasCoveringDimLT {m : ℕ}
    (h : HasLargeInductiveDimensionLT X m) : HasCoveringDimLT X m := by
  induction m generalizing X with
  | zero => exact hasCoveringDimLT_zero_iff.mpr (hasLargeInductiveDimensionLT_zero_iff.mp h)
  | succ n ih =>
    rw [hasCoveringDimLT_iff]; intro k U hUo hUc
    obtain ⟨V, -, -, hVc, -, hVcl⟩ :=
      exists_pointFinite_open_closure_subset hUo (pointFinite_of_finite U) hUc
    choose G hGo hVG hGcl hfG using fun i ↦ hasLargeInductiveDimensionLT_succ_iff_subset_isOpen.mp
      h (closure (V i)) (U i) isClosed_closure (hUo i) (hVcl i)
    let B : Set X := ⋃ i : Fin k, frontier (G i)
    have hBc : IsClosed B := isClosed_iUnion_of_finite fun _ ↦ isClosed_frontier
    let _ : NormalSpace B := hBc.isClosedEmbedding_subtypeVal.normalSpace
    have hBdim : HasCoveringDimLT B n := hasCoveringDimLT_of_finite_closed_cover
      (F := fun i : Fin k ↦ Subtype.val ⁻¹' frontier (G i))
      (fun _ ↦ isClosed_frontier.preimage continuous_subtypeVal)
      (eq_univ_of_forall fun ⟨_, hx⟩ ↦
        let ⟨i, h⟩ := mem_iUnion.mp hx; mem_iUnion.mpr ⟨i, h⟩)
      fun i ↦ by
        let _ : NormalSpace (frontier (G i)) :=
          isClosed_frontier.isClosedEmbedding_subtypeVal.normalSpace
        exact (Set.subtypePreimageHomeomorph (subset_iUnion _ i)).hasCoveringDimLT n |>.mpr
          (ih (hfG i))
    obtain ⟨CB, -, hCBc, hCBcl, hCBcard⟩ := hasCoveringDimLT_iff_exists_closure_shrinking.mp
      hBdim k (fun i ↦ Subtype.val ⁻¹' U i) (fun i ↦ (hUo i).preimage continuous_subtypeVal)
      (by rw [← preimage_iUnion, hUc, preimage_univ])
    let C : Fin k → Set X := fun i ↦ (Subtype.val : B → X) '' closure (CB i)
    obtain ⟨W, hWo, hCW, hWcl, -, hWcard⟩ := exists_open_swelling_of_isClosed
      (fun _ ↦ hBc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure) hUo
      (by rintro i _ ⟨_, hy, rfl⟩; exact hCBcl i hy) fun x ↦ by
        by_cases hxB : x ∈ B
        · refine (Set.ncard_le_ncard (t := {i | (⟨x, hxB⟩ : B) ∈ closure (CB i)}) ?_).trans
            (hCBcard ⟨x, hxB⟩)
          rintro _ ⟨⟨_, _⟩, h, rfl⟩; exact h
        · rw [show {i : Fin k | x ∈ C i} = ∅ from eq_empty_iff_forall_notMem.mpr
            fun _ ⟨y, _, hyx⟩ ↦ hxB (hyx ▸ y.property), Set.ncard_empty]; exact Nat.zero_le n
    let H : Fin k → Set X := fun i ↦ G i \ ⋃ (j : Fin k) (_ : j < i), closure (G j)
    have hHo (i : Fin k) : IsOpen (H i) := (hGo i).sdiff <| isClosed_iUnion_of_finite fun j ↦ by
      by_cases hji : j < i <;> simp [hji, isClosed_closure]
    have hHdisj : Pairwise (Disjoint on H) := fun i j hij ↦ (lt_or_gt_of_ne hij).elim
      (fun hlt ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, subset_closure hxi.1⟩))
      (fun hgt ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, subset_closure hxj.1⟩))
    refine ⟨fun i ↦ H i ∪ W i, fun i ↦ (hHo i).union (hWo i),
      fun i ↦ union_subset (sdiff_subset.trans (subset_closure.trans (hGcl i)))
        (subset_closure.trans (hWcl i)), eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hxB : x ∈ B
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCBc ▸ mem_univ (⟨x, hxB⟩ : B))
        exact mem_iUnion.mpr ⟨i, Or.inr (hCW i ⟨⟨x, hxB⟩, subset_closure hxi, rfl⟩)⟩
      · classical
        let F := Finset.univ.filter fun i : Fin k ↦ x ∈ closure (G i)
        have hne : F.Nonempty := let ⟨i, hxi⟩ := mem_iUnion.mp (hVc ▸ mem_univ x)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            subset_closure (hVG i (subset_closure hxi))⟩⟩
        let i₀ := F.min' hne
        have hi₀_G : x ∈ G i₀ := by
          by_contra hxG; exact hxB <| mem_iUnion.mpr ⟨i₀,
            (Finset.mem_filter.mp (F.min'_mem hne)).2, fun hxi ↦ hxG (interior_subset hxi)⟩
        refine mem_iUnion.mpr ⟨i₀, Or.inl ⟨hi₀_G, fun hxlt ↦ ?_⟩⟩
        rcases mem_iUnion₂.mp hxlt with ⟨j, hji₀, hxj⟩
        exact not_lt_of_ge (F.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)) hji₀
    · have hHle : {i : Fin k | x ∈ H i}.ncard ≤ 1 := by
        by_cases hex : ∃ i, x ∈ H i
        · obtain ⟨i, hi⟩ := hex
          refine (Set.ncard_le_ncard (t := {i}) fun j hj ↦ mem_singleton_iff.mpr ?_).trans_eq
            (Set.ncard_singleton i)
          by_contra hne; exact Set.disjoint_left.mp (hHdisj hne) hj hi
        · rw [show {j : Fin k | x ∈ H j} = ∅ from eq_empty_iff_forall_notMem.mpr fun j hj ↦
            hex ⟨j, hj⟩, Set.ncard_empty]; exact Nat.zero_le 1
      exact (Set.ncard_union_le {i : Fin k | x ∈ H i} {i : Fin k | x ∈ W i}).trans
        (by have := hWcard x; omega)

/-- **Vedenisov's inequality** (`HasLargeInductiveDimensionLE` form). -/
theorem HasLargeInductiveDimensionLE.hasCoveringDimLE {n : ℕ}
    (h : HasLargeInductiveDimensionLE X n) : HasCoveringDimLE X n := h.hasCoveringDimLT

variable (X) in
/-- **Vedenisov's inequality**: for every normal space $X$, $\dim X \le \mathrm{Ind}(X)$. -/
theorem coveringDim_le_largeInductiveDimension : coveringDim X ≤ largeInductiveDimension X :=
  coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ largeInductiveDimension_eq_bot.mp hb)
    fun _ hn ↦ (largeInductiveDimension_le_iff.mp hn.le).hasCoveringDimLE
end Vedenisov
section UnconditionalZeroDim
variable {X : Type*} [TopologicalSpace X]
/-- Unconditionally on any topological space $X$, `HasCoveringDimLE X 0` iff $X$ is ultranormal. -/
theorem hasCoveringDimLE_zero_iff_ultranormalSpace :
    HasCoveringDimLE X 0 ↔ UltranormalSpace X where
  mp h := ⟨fun A B hA hB hAB ↦ by
    obtain ⟨V, hVo, hVU, hVcov, hVcard⟩ := h 2 ![Bᶜ, Aᶜ]
      (Fin.forall_fin_two.mpr ⟨hB.isOpen_compl, hA.isOpen_compl⟩) (eq_univ_of_forall fun x ↦
        by_cases (fun hA' : x ∈ A ↦ mem_iUnion.mpr ⟨0, Set.disjoint_left.mp hAB hA'⟩)
          fun hA' ↦ mem_iUnion.mpr ⟨1, hA'⟩)
    have hdisj : Disjoint (V 0) (V 1) := Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
      have hle := hVcard x
      rw [show {i : Fin 2 | x ∈ V i} = univ from Set.ext fun i ↦
        Fin.cases (by simp [hx0]) (fun j ↦ Fin.cases (by simp [hx1]) (fun k ↦ Fin.elim0 k) j) i,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega
    have hV0_compl : (V 0)ᶜ = V 1 := Set.ext fun x ↦ ⟨fun hx0 ↦
      let ⟨i, hxi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
      Fin.cases (fun h0 ↦ (hx0 h0).elim) (fun j ↦ Fin.cases id (fun k ↦ Fin.elim0 k) j) i hxi,
      fun hx1 hx0 ↦ Set.disjoint_left.mp hdisj hx0 hx1⟩
    refine ⟨V 0, ⟨isOpen_compl_iff.mp (hV0_compl.symm ▸ hVo 1), hVo 0⟩, fun x hxA ↦ ?_,
      Set.disjoint_left.mpr fun _ hxV0 hxB ↦ hVU 0 hxV0 hxB⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
    exact Fin.cases id (fun j ↦ Fin.cases (fun hx1 ↦ (hVU 1 hx1 hxA).elim)
      (fun k ↦ Fin.elim0 k) j) i hxi⟩
  mpr h := have := h
    (hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.mpr h).hasCoveringDimLE

/-- Unconditionally on any topological space $X$, $\dim X \le 0$ iff $X$ is ultranormal. -/
theorem coveringDim_le_zero_iff_ultranormalSpace : coveringDim X ≤ 0 ↔ UltranormalSpace X := by
  simpa using (coveringDim_le_iff (X := X)).trans hasCoveringDimLE_zero_iff_ultranormalSpace

/-- Unconditionally, `HasCoveringDimLE X 0` holds iff `HasLargeInductiveDimensionLE X 0` holds. -/
theorem hasCoveringDimLE_zero_iff_hasLargeInductiveDimensionLE_zero :
    HasCoveringDimLE X 0 ↔ HasLargeInductiveDimensionLE X 0 :=
  hasCoveringDimLE_zero_iff_ultranormalSpace.trans
    hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.symm

/-- Unconditionally, $\dim X \le 0$ iff $\mathrm{Ind}(X) \le 0$. -/
theorem coveringDim_le_zero_iff_largeInductiveDimension_le_zero :
    coveringDim X ≤ 0 ↔ largeInductiveDimension X ≤ 0 :=
  coveringDim_le_zero_iff_ultranormalSpace.trans
    largeInductiveDimension_le_zero_iff_ultranormalSpace.symm

/-- Every $T_1$ space with covering dimension at most $0$ is zero-dimensional. -/
theorem zeroDimensionalSpace_of_hasCoveringDimLE_zero [T1Space X] (h : HasCoveringDimLE X 0) :
    ZeroDimensionalSpace X := zeroDimensionalSpace_def'.mpr
  (hasCoveringDimLE_zero_iff_hasLargeInductiveDimensionLE_zero.mp h).hasSmallInductiveDimensionLE

/-- Every Lindelöf zero-dimensional space is ultranormal. -/
theorem ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace [LindelofSpace X]
    [ZeroDimensionalSpace X] : UltranormalSpace X where
  exists_isClopen_of_disjoint A B hA hB hAB := by
    have hex (x : X) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ (V ⊆ Aᶜ ∨ V ⊆ Bᶜ) := by
      by_cases hxA : x ∈ A
      · obtain ⟨V, hVc, hxV, hVB⟩ := exists_isClopen_mem_of_isOpen hB.isOpen_compl
          (Set.disjoint_left.mp hAB hxA)
        exact ⟨V, hVc, hxV, Or.inr hVB⟩
      · obtain ⟨V, hVc, hxV, hVA⟩ := exists_isClopen_mem_of_isOpen hA.isOpen_compl hxA
        exact ⟨V, hVc, hxV, Or.inl hVA⟩
    choose U hUc hxU hUsub using hex
    obtain ⟨t, ht_cnt, ht_cov⟩ := isLindelof_univ.elim_countable_subcover U
      (fun x ↦ (hUc x).isOpen) fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · have he : IsEmpty X := ⟨fun x ↦ by simpa using ht_cov (mem_univ x)⟩
      exact ⟨∅, isClopen_empty, fun x ↦ he.elim x, Set.empty_disjoint B⟩
    · let _ : Countable t := ht_cnt.to_subtype; let _ : Nonempty t := ht_ne.to_subtype
      obtain ⟨f, hf⟩ := exists_surjective_nat t
      let C (n : ℕ) : Set X := U (f n).val
      let D (n : ℕ) : Set X := C n \ ⋃ j < n, C j
      have hDc (n : ℕ) : IsClopen (D n) :=
        (hUc (f n).val).diff ((finite_lt_nat n).isClopen_biUnion fun j _ ↦ hUc (f j).val)
      have hDcov (x : X) : ∃ n, x ∈ D n := by
        classical
        obtain ⟨y, hy, hxU'⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
        obtain ⟨m, hm⟩ := hf ⟨y, hy⟩
        have hex' : ∃ m, x ∈ C m := ⟨m, by simpa [C, hm] using hxU'⟩
        exact ⟨Nat.find hex', Nat.find_spec hex', fun hlt ↦
          let ⟨j, hjn, hxj⟩ := mem_iUnion₂.mp hlt; Nat.find_min hex' hjn hxj⟩
      have hDdisj {m n : ℕ} (hmn : m ≠ n) : Disjoint (D m) (D n) := (lt_or_gt_of_ne hmn).elim
        (fun h ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hn.2 (mem_iUnion₂.mpr ⟨m, h, hm.1⟩))
        (fun h ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hm.2 (mem_iUnion₂.mpr ⟨n, h, hn.1⟩))
      let V : Set X := ⋃ (n : ℕ) (_ : C n ⊆ Bᶜ), D n
      have hV_compl : Vᶜ = ⋃ (n : ℕ) (_ : ¬ C n ⊆ Bᶜ), D n := Set.ext fun x ↦ by
        simp only [V, mem_compl_iff, mem_iUnion, exists_prop]; obtain ⟨n₀, hxn₀⟩ := hDcov x
        refine ⟨fun hnot ↦ ⟨n₀, fun hp ↦ hnot ⟨n₀, hp, hxn₀⟩, hxn₀⟩,
          fun ⟨n, hnp, hxn⟩ ⟨m, hmp, hxm⟩ ↦ hnp ?_⟩
        obtain rfl : m = n := by by_contra hne; exact Set.disjoint_left.mp (hDdisj hne) hxm hxn
        exact hmp
      refine ⟨V, ⟨isOpen_compl_iff.mp (hV_compl ▸ isOpen_iUnion fun n ↦
          isOpen_iUnion fun _ ↦ (hDc n).isOpen),
        isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ (hDc n).isOpen⟩, fun x hxA ↦ ?_,
        Set.disjoint_left.mpr fun _ hxV hxB ↦
          let ⟨_, hPn, hxn⟩ := mem_iUnion₂.mp hxV; hPn hxn.1 hxB⟩
      obtain ⟨n, hxn⟩ := hDcov x
      exact (hUsub (f n).val).elim (fun hA' ↦ (hA' hxn.1 hxA).elim) fun hB' ↦
        mem_iUnion₂.mpr ⟨n, hB', hxn⟩

variable (X) [ZeroDimensionalSpace X] in
/-- Every Lindelöf zero-dimensional space satisfies `HasCoveringDimLE X 0`. -/
theorem hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace [LindelofSpace X] :
    HasCoveringDimLE X 0 := hasCoveringDimLE_zero_iff_ultranormalSpace.mpr
  ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace

variable (X) in
/-- Every nonempty zero-dimensional space has $\mathrm{ind}(X) = 0$. -/
theorem smallInductiveDimension_eq_zero_of_zeroDimensionalSpace [Nonempty X]
    [ZeroDimensionalSpace X] : smallInductiveDimension X = 0 :=
  smallInductiveDimension_eq 0 ‹_›
    (hasSmallInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X))
section LindelofZeroDimTFAE
variable [LindelofSpace X] [T1Space X]
variable (X) in
/-- Four-way zero-dimensional equivalence on Lindelöf $T_1$ spaces. -/
theorem zeroDimensionalSpace_lindelof_t1_tfae : List.TFAE [smallInductiveDimension X ≤ 0,
    largeInductiveDimension X ≤ 0, coveringDim X ≤ 0, ZeroDimensionalSpace X] := by
  tfae_have 1 ↔ 4 := smallInductiveDimension_le_zero_iff_zeroDimensionalSpace
  tfae_have 2 ↔ 3 := coveringDim_le_zero_iff_largeInductiveDimension_le_zero.symm
  tfae_have 3 → 4 := fun h ↦ zeroDimensionalSpace_of_hasCoveringDimLE_zero
    (coveringDim_le_iff.mp (by simpa using h))
  tfae_have 4 → 3 := fun h ↦ by
    have := h; simpa using
      coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X)
  tfae_finish

/-- On Lindelöf $T_1$ $X$, $\mathrm{ind}(X) \le 0 \iff \mathrm{Ind}(X) \le 0$. -/
theorem smallInductiveDimension_le_zero_iff_largeInductiveDimension_le_zero :
    smallInductiveDimension X ≤ 0 ↔ largeInductiveDimension X ≤ 0 :=
  (zeroDimensionalSpace_lindelof_t1_tfae X).out 1 2

/-- On Lindelöf $T_1$ $X$, $\mathrm{Ind}(X) \le 0 \iff \mathrm{ZeroDimensionalSpace}\,X$. -/
theorem largeInductiveDimension_le_zero_iff_zeroDimensionalSpace :
    largeInductiveDimension X ≤ 0 ↔ ZeroDimensionalSpace X :=
  (zeroDimensionalSpace_lindelof_t1_tfae X).out 2 4

/-- On Lindelöf $T_1$ $X$, $\dim X \le 0 \iff \mathrm{ZeroDimensionalSpace}\,X$. -/
theorem coveringDim_le_zero_iff_zeroDimensionalSpace :
    coveringDim X ≤ 0 ↔ ZeroDimensionalSpace X :=
  (zeroDimensionalSpace_lindelof_t1_tfae X).out 3 4

/-- On Lindelöf $T_1$ $X$, $\mathrm{ind}(X) \le 0 \iff \dim X \le 0$. -/
theorem smallInductiveDimension_le_zero_iff_coveringDim_le_zero :
    smallInductiveDimension X ≤ 0 ↔ coveringDim X ≤ 0 :=
  (zeroDimensionalSpace_lindelof_t1_tfae X).out 1 3
end LindelofZeroDimTFAE
section LindelofEqZero
variable (X) [Nonempty X] [LindelofSpace X] [ZeroDimensionalSpace X]
/-- Every nonempty Lindelöf zero-dimensional space has $\mathrm{Ind}(X) = 0$. -/
theorem largeInductiveDimension_eq_zero_of_zeroDimensionalSpace :
    largeInductiveDimension X = 0 := largeInductiveDimension_eq 0
  (hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.mpr
    ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace)
  (hasLargeInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X))

/-- Every nonempty Lindelöf zero-dimensional space has $\dim X = 0$. -/
theorem coveringDim_eq_zero_of_zeroDimensionalSpace : coveringDim X = 0 :=
  coveringDim_eq_zero_of_hasCoveringDimLE_zero
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X)
end LindelofEqZero
end UnconditionalZeroDim
section CountableClosedUltranormalSum
variable {X ι : Type*} [TopologicalSpace X] [NormalSpace X] [Countable ι]
/-- **Countable closed ultranormal sum theorem** (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_zero_of_countable_isClosed_cover_ultranormalSpace {F : ι → Set X}
    (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_ultra : ∀ i, UltranormalSpace (F i)) : HasCoveringDimLE X 0 :=
  hasCoveringDimLE_of_countable_isClosed_cover hF_closed hF_cov fun i ↦
    hasCoveringDimLE_zero_iff_ultranormalSpace.mpr (hF_ultra i)

/-- **Countable closed ultranormal sum theorem**. -/
theorem ultranormalSpace_of_countable_isClosed_cover {F : ι → Set X}
    (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_ultra : ∀ i, UltranormalSpace (F i)) : UltranormalSpace X :=
  hasCoveringDimLE_zero_iff_ultranormalSpace.mp
    (hasCoveringDimLE_zero_of_countable_isClosed_cover_ultranormalSpace hF_closed hF_cov hF_ultra)

/-- **Countable closed zero-dimensional sum theorem** on normal second-countable $T_1$ spaces. -/
theorem zeroDimensionalSpace_of_countable_isClosed_cover [SecondCountableTopology X] [T1Space X]
    {F : ι → Set X} (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_zdim : ∀ i, ZeroDimensionalSpace (F i)) : ZeroDimensionalSpace X :=
  zeroDimensionalSpace_of_hasCoveringDimLE_zero <|
    hasCoveringDimLE_of_countable_isClosed_cover hF_closed hF_cov fun i ↦
      let _ := hF_zdim i; hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (F i)
end CountableClosedUltranormalSum
end VedenisovAndZeroDimensionalCoincidence

section SmallClopenUnionsAndRationalStrata
section MetricSmallClopen
/-- Diameter-guarded clopen-neighborhood characterization of `ZeroDimensionalSpace`. -/
theorem Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_diam_le
    {M : Type*} [PseudoMetricSpace M] : ZeroDimensionalSpace M ↔
      ∀ x : M, ∀ ε > 0, ∃ u : Set M, IsClopen u ∧ x ∈ u ∧
        Bornology.IsBounded u ∧ Metric.diam u ≤ ε := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]
  refine ⟨fun h x ε hε ↦ ?_, fun h x U hUo hxU ↦ ?_⟩
  · obtain ⟨u, huc, hxu, husub⟩ := h x (Metric.ball x (ε / 2)) Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hε))
    exact ⟨u, huc, hxu, Metric.isBounded_ball.subset husub, (Metric.diam_mono husub
      Metric.isBounded_ball).trans ((Metric.diam_ball (half_pos hε).le).trans (by linarith))⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    obtain ⟨u, huc, hxu, hb, hd⟩ := h x (ε / 2) (half_pos hε)
    exact ⟨u, huc, hxu, fun y hy ↦ hball <| Metric.mem_ball.mpr <|
      (Metric.dist_le_diam_of_mem hb hy hxu).trans_lt (hd.trans_lt (half_lt_self hε))⟩

/-- Empty-frontier small-neighborhood characterization of `ZeroDimensionalSpace`. -/
theorem Metric.zeroDimensionalSpace_iff_forall_pos_exists_frontier_eq_empty_diam_le
    {M : Type*} [PseudoMetricSpace M] : ZeroDimensionalSpace M ↔
      ∀ x : M, ∀ ε > 0, ∃ u : Set M, IsOpen u ∧ frontier u = ∅ ∧ x ∈ u ∧
        Bornology.IsBounded u ∧ Metric.diam u ≤ ε := by
  rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_diam_le]
  refine forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ exists_congr fun u ↦ ?_
  have hiff : IsClopen u ↔ IsOpen u ∧ frontier u = ∅ :=
    ⟨fun h ↦ ⟨h.isOpen, h.frontier_eq⟩, fun ⟨ho, hf⟩ ↦
      ⟨closure_subset_iff_isClosed.mp (sdiff_eq_empty.mp (ho.frontier_eq ▸ hf)), ho⟩⟩
  tauto

/-- Pairwise-distance clopen-neighborhood characterization of `ZeroDimensionalSpace`. -/
theorem Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_dist_le
    {M : Type*} [PseudoMetricSpace M] : ZeroDimensionalSpace M ↔
      ∀ x : M, ∀ ε > 0, ∃ u : Set M, IsClopen u ∧ x ∈ u ∧
        ∀ y ∈ u, ∀ z ∈ u, dist y z ≤ ε := by
  rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_diam_le]
  refine forall₂_congr fun _ ε ↦ imp_congr_right fun hε ↦ exists_congr fun u ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hb, hd⟩ _ hy _ hz ↦
      (Metric.dist_le_diam_of_mem hb hy hz).trans hd, fun hd ↦
        ⟨Metric.isBounded_iff.mpr ⟨ε, hd⟩, Metric.diam_le_of_forall_dist_le hε.le hd⟩⟩

/-- Positive `[Nontrivial]` witness: discrete $\mathbb{Z}$ is zero-dimensional. -/
theorem zeroDimensionalSpace_int : ZeroDimensionalSpace ℤ := inferInstance

/-- Negative `[Nontrivial]` witness: $\mathbb{R}$ is not zero-dimensional. -/
theorem not_zeroDimensionalSpace_real : ¬ ZeroDimensionalSpace ℝ := fun h ↦ have := h
  not_ultranormalSpace_real ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
end MetricSmallClopen
section CompletelyNormalSeparatedUnions
variable {X : Type*} [TopologicalSpace X] [CompletelyNormalSpace X]
/-- Swelling of closure-separated families $A_i \subseteq U_i$ in completely normal $X$. -/
theorem exists_pairwiseDisjoint_isOpen_of_disjoint_closure_left {m : ℕ} {A U : Fin m → Set X}
    (hAU : ∀ i, A i ⊆ U i) (hUo : ∀ i, IsOpen (U i))
    (hsep : ∀ i j, i ≠ j → Disjoint (closure (A i)) (A j)) :
    ∃ W : Fin m → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, A i ⊆ W i ∧ W i ⊆ U i) ∧
      Pairwise (Disjoint on W) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    have hsep0 : SeparatedNhds (A 0) (⋃ j : Fin m, A j.succ) := by
      refine separatedNhds_iff_disjoint.mpr (completely_normal ?_ ?_)
      · rw [disjoint_iUnion_right]; exact fun j ↦ hsep 0 j.succ (Fin.succ_ne_zero j).symm
      · rw [closure_iUnion_of_finite, disjoint_iUnion_right]
        exact fun j ↦ (hsep j.succ 0 (Fin.succ_ne_zero j)).symm
    obtain ⟨G₀, H₀, hG₀o, hH₀o, hAG₀, hBH₀, hGHdisj⟩ := hsep0
    obtain ⟨W', hW'o, hW'sub, hW'disj⟩ := ih (A := fun j ↦ A j.succ)
      (U := fun j ↦ U j.succ ∩ H₀) (fun j ↦ subset_inter (hAU j.succ)
        ((subset_iUnion (fun k : Fin m ↦ A k.succ) j).trans hBH₀))
      (fun j ↦ (hUo j.succ).inter hH₀o) fun i j h ↦ hsep i.succ j.succ (Fin.succ_inj.ne.mpr h)
    refine ⟨Fin.cases (U 0 ∩ G₀) W', Fin.cases ((hUo 0).inter hG₀o) hW'o,
      Fin.cases ⟨subset_inter (hAU 0) hAG₀, inter_subset_left⟩
        (fun j ↦ ⟨(hW'sub j).1, (hW'sub j).2.trans inter_subset_left⟩), Fin.cases ?_ ?_⟩
    · exact Fin.cases (fun hij ↦ (hij rfl).elim) fun j' _ ↦
        hGHdisj.mono inter_subset_right ((hW'sub j').2.trans inter_subset_right)
    · exact fun i' ↦ Fin.cases
        (fun _ ↦ hGHdisj.symm.mono ((hW'sub i').2.trans inter_subset_right) inter_subset_right)
        fun _ hij ↦ hW'disj fun heq ↦ hij (congrArg Fin.succ heq)

/-- **Finite zero-dimensional union theorem** on completely normal spaces. -/
theorem hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero {α : Type*} [Fintype α]
    {Z : α → Set X} (hZ_cov : (⋃ r, Z r) = univ) (hZ_dim : ∀ r, HasCoveringDimLE (Z r) 0) :
    HasCoveringDimLT X (Fintype.card α) := by
  rw [hasCoveringDimLT_iff]; intro k U hUo hUc
  have hex_r (r : α) : ∃ W : Fin k → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧
      Z r ⊆ (⋃ i, W i) ∧ Pairwise (Disjoint on W) := by
    obtain ⟨C, hCo, hCU, hCcov, hCcard⟩ := hZ_dim r k
      (fun i ↦ (Subtype.val : Z r → X) ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_subtypeVal)
      (by rw [← preimage_iUnion, hUc, preimage_univ])
    have hCdisj : Pairwise (Disjoint on C) := fun i j hij ↦
      Set.disjoint_left.mpr fun z hzi hzj ↦ by
        have hle := hCcard z
        have h2 : 2 ≤ {a : Fin k | z ∈ C a}.ncard := (Set.ncard_pair hij).symm.trans_le <|
          Set.ncard_le_ncard fun a ha ↦ (mem_insert_iff.mp ha).elim (· ▸ hzi) fun hj' ↦
            (mem_singleton_iff.mp hj') ▸ hzj
        omega
    have hCcl (i : Fin k) : IsClosed (C i) := isOpen_compl_iff.mp <|
      (Set.ext fun z ↦ ⟨fun hnot ↦ let ⟨j, hzj⟩ := mem_iUnion.mp (hCcov ▸ mem_univ z)
        mem_iUnion₂.mpr ⟨j, fun hji ↦ hnot (hji ▸ hzj), hzj⟩, fun hz hzi ↦
          let ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz; Set.disjoint_left.mp (hCdisj hj) hzj hzi⟩ :
        (C i)ᶜ = ⋃ (j : Fin k) (_ : j ≠ i), C j) ▸
          isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hCo j
    let A : Fin k → Set X := fun i ↦ (Subtype.val : Z r → X) '' C i
    have hsep (i j : Fin k) (hij : i ≠ j) : Disjoint (closure (A i)) (A j) := by
      obtain ⟨F, hFc, hFeq⟩ := isClosed_induced_iff.mp (hCcl i)
      have hAF : A i ⊆ F := by rintro _ ⟨z, hz, rfl⟩; rw [← hFeq] at hz; exact hz
      refine Set.disjoint_left.mpr ?_; rintro _ hxcl ⟨z, hzj, rfl⟩
      exact Set.disjoint_left.mp (hCdisj hij) (hFeq ▸ closure_minimal hAF hFc hxcl) hzj
    obtain ⟨W, hWo, hWsub, hWdisj⟩ := exists_pairwiseDisjoint_isOpen_of_disjoint_closure_left
      (A := A) (U := U) (by rintro i _ ⟨z, hz, rfl⟩; exact hCU i hz) hUo hsep
    exact ⟨W, hWo, fun i ↦ (hWsub i).2, fun x hxZ ↦
      let ⟨i, hxi⟩ := mem_iUnion.mp (hCcov ▸ mem_univ (⟨x, hxZ⟩ : Z r))
      mem_iUnion.mpr ⟨i, (hWsub i).1 ⟨⟨x, hxZ⟩, hxi, rfl⟩⟩, hWdisj⟩
  choose W hWo hWU hWZ hWdisj using hex_r
  refine ⟨fun i ↦ ⋃ r : α, W r i, fun i ↦ isOpen_iUnion fun r ↦ hWo r i,
    fun i ↦ iUnion_subset fun r ↦ hWU r i, eq_univ_of_forall fun x ↦
      let ⟨r, hxr⟩ := mem_iUnion.mp (hZ_cov ▸ mem_univ x)
      let ⟨i, h⟩ := mem_iUnion.mp (hWZ r hxr)
      mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨r, h⟩⟩,
    fun x ↦ ?_⟩
  classical
  let S : Set α := {r : α | ∃ i : Fin k, x ∈ W r i}
  choose idx hidx using fun r : S ↦ r.property
  have hsub : {i | x ∈ ⋃ r, W r i} ⊆ idx '' univ := fun i hi ↦ by
    obtain ⟨r, hxr⟩ := mem_iUnion.mp hi; refine ⟨⟨r, i, hxr⟩, mem_univ _, ?_⟩
    by_contra hne; exact Set.disjoint_left.mp (hWdisj r hne) (hidx ⟨r, i, hxr⟩) hxr
  have hScard : S.ncard ≤ Fintype.card α := (Set.ncard_le_ncard (subset_univ S)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  exact (Set.ncard_le_ncard hsub).trans <| (Set.ncard_image_le (toFinite _)).trans <|
    (by rw [Set.ncard_univ]; rfl : (univ : Set S).ncard = S.ncard).trans_le hScard

/-- Bound $\dim\bigl(\bigcup_{r=0}^d Z_r\bigr) \le d$ when `HasCoveringDimLE (Z r) 0`. -/
theorem coveringDim_iUnion_fin_succ_le {d : ℕ} (Z : Fin (d + 1) → Set X)
    (hZ_dim : ∀ r, HasCoveringDimLE (Z r) 0) : coveringDim (⋃ r, Z r : Set X) ≤ d := by
  let U : Set X := ⋃ r, Z r
  have hcov : (⋃ r : Fin (d + 1), (Subtype.val : U → X) ⁻¹' Z r) = univ := eq_univ_of_forall
    fun ⟨_, hx⟩ ↦ let ⟨r, h⟩ := mem_iUnion.mp hx; mem_iUnion.mpr ⟨r, h⟩
  have hlt := hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero hcov fun r ↦
    (Set.subtypePreimageHomeomorph (subset_iUnion Z r)).hasCoveringDimLE 0 |>.mpr (hZ_dim r)
  rw [Fintype.card_fin] at hlt; exact coveringDim_le_iff.mpr hlt

/-- Second-countable specialization of `hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero`. -/
theorem hasCoveringDimLT_of_finite_cover_zeroDimensionalSpace [SecondCountableTopology X]
    {α : Type*} [Fintype α] {Z : α → Set X} (hZ_cov : (⋃ r, Z r) = univ)
    (hZ_dim : ∀ r, ZeroDimensionalSpace (Z r)) : HasCoveringDimLT X (Fintype.card α) :=
  hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero hZ_cov fun r ↦
    let _ := hZ_dim r; hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (Z r)

/-- Second-countable specialization of `coveringDim_iUnion_fin_succ_le`. -/
theorem coveringDim_iUnion_fin_succ_le_of_zeroDimensionalSpace [SecondCountableTopology X] {d : ℕ}
    (Z : Fin (d + 1) → Set X) (hZ_dim : ∀ r, ZeroDimensionalSpace (Z r)) :
    coveringDim (⋃ r, Z r : Set X) ≤ d :=
  coveringDim_iUnion_fin_succ_le Z fun r ↦
    let _ := hZ_dim r; hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (Z r)
end CompletelyNormalSeparatedUnions
section RationalCoordinateStrata
/-- Rational-coordinate stratum $Y_{n, k} \subseteq \mathbb{R}^n$. -/
def rationalCoordStratum (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | {j : Fin n | x j ∈ range ((↑) : ℚ → ℝ)}.ncard = k}

/-- Definitional formula for `rationalCoordStratum`. -/
theorem rationalCoordStratum_def (n k : ℕ) : rationalCoordStratum n k =
    {x | {j : Fin n | x j ∈ range ((↑) : ℚ → ℝ)}.ncard = k} := rfl

/-- Membership characterization of `rationalCoordStratum`. -/
@[simp, grind =] theorem mem_rationalCoordStratum_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rationalCoordStratum n k ↔
      {j | x j ∈ range ((↑) : ℚ → ℝ)}.ncard = k := Iff.rfl

/-- Rational-coordinate cell $C_{n, S, q} \subseteq \mathbb{R}^n$. -/
def rationalCoordCell (n : ℕ) (S : Finset (Fin n)) (q : Fin n → ℚ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j ∈ S, x j = (q j : ℝ)) ∧ ∀ j ∉ S, x j ∉ range ((↑) : ℚ → ℝ)}

/-- Definitional formula for `rationalCoordCell`. -/
theorem rationalCoordCell_def (n : ℕ) (S : Finset (Fin n)) (q : Fin n → ℚ) :
    rationalCoordCell n S q = {x | (∀ j ∈ S, x j = (q j : ℝ)) ∧
      ∀ j ∉ S, x j ∉ range ((↑) : ℚ → ℝ)} := rfl

/-- Membership characterization of `rationalCoordCell`. -/
@[simp, grind =]
theorem mem_rationalCoordCell_iff {n : ℕ} {S : Finset (Fin n)} {q : Fin n → ℚ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ rationalCoordCell n S q ↔
      (∀ j ∈ S, x j = (q j : ℝ)) ∧
        ∀ j ∉ S, x j ∉ range ((↑) : ℚ → ℝ) := Iff.rfl

/-- Every rational-coordinate cell $C_{n, S, q}$ is contained in $Y_{n, |S|}$. -/
theorem rationalCoordCell_subset_rationalCoordStratum (n : ℕ) (S : Finset (Fin n))
    (q : Fin n → ℚ) :
    rationalCoordCell n S q ⊆ rationalCoordStratum n S.card := fun x hx ↦ by
  rw [mem_rationalCoordStratum_iff, show {j : Fin n | x j ∈ range ((↑) : ℚ → ℝ)} =
    (S : Set (Fin n)) from Set.ext fun j ↦ ⟨fun hj ↦ by by_contra hjS; exact hx.2 j hjS hj,
      fun hjS ↦ ⟨q j, (hx.1 j hjS).symm⟩⟩, Set.ncard_coe_finset]

/-- Each cell $C_{n, S, q}$ is relatively closed inside the stratum $Y_{n, |S|}$. -/
theorem isClosed_preimage_rationalCoordCell (n : ℕ) (S : Finset (Fin n)) (q : Fin n → ℚ) :
    IsClosed ((Subtype.val : rationalCoordStratum n S.card → _) ⁻¹'
      rationalCoordCell n S q) := by
  have heq : ((Subtype.val : rationalCoordStratum n S.card → _) ⁻¹' rationalCoordCell n S q) =
      (Subtype.val : rationalCoordStratum n S.card → _) ⁻¹'
        (⋂ j ∈ S, {x | x j = (q j : ℝ)}) := Set.ext fun ⟨x, hx⟩ ↦ by
    simp only [mem_preimage, mem_rationalCoordCell_iff, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h ↦ h.1, fun hS ↦ ⟨hS, fun j hjS hjrat ↦ ?_⟩⟩
    have hle := (Set.ncard_le_ncard (t := {i : Fin n | x i ∈ range ((↑) : ℚ → ℝ)})
      (s := insert j (S : Set (Fin n))) fun i hi ↦ (mem_insert_iff.mp hi).elim (· ▸ hjrat)
        fun hiS ↦ ⟨q i, (hS i hiS).symm⟩).trans_eq hx
    rw [Set.ncard_insert_of_notMem (by simpa using hjS), Set.ncard_coe_finset] at hle; omega
  exact heq ▸ (isClosed_biInter fun j _ ↦
    isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const).preimage continuous_subtypeVal

/-- Every rational-coordinate cell $C_{n, S, q}$ is zero-dimensional. -/
theorem zeroDimensionalSpace_rationalCoordCell (n : ℕ) (S : Finset (Fin n)) (q : Fin n → ℚ) :
    ZeroDimensionalSpace (rationalCoordCell n S q) := by
  rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_dist_le]; intro x ε hε
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨univ, isClopen_univ, mem_univ x, fun y _ z _ ↦ by
      rw [Subsingleton.elim y z, dist_self]; exact hε.le⟩
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    let δ : ℝ := ε / (2 * Real.sqrt n)
    have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hnpos)
    choose a ha₁ ha₂ using fun j : Fin n ↦ exists_rat_btwn (sub_lt_self (x.val j) hδ)
    choose b hb₁ hb₂ using fun j : Fin n ↦ exists_rat_btwn (lt_add_of_pos_right (x.val j) hδ)
    let Uo : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ j, {y | (a j : ℝ) < y j} ∩ {y | y j < (b j : ℝ)}
    let Uc : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ j, {y | (a j : ℝ) ≤ y j} ∩ {y | y j ≤ (b j : ℝ)}
    have hUo : IsOpen Uo := isOpen_iInter_of_finite fun j ↦
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)
    have hUc : IsClosed Uc := isClosed_iInter fun j ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)
    have hueq : (Subtype.val : rationalCoordCell n S q → _) ⁻¹' Uo = Subtype.val ⁻¹' Uc :=
      Set.ext fun ⟨y, hy⟩ ↦ by
        simp only [Uo, Uc, mem_preimage, mem_iInter, mem_inter_iff, mem_ofPred_eq]
        refine forall_congr' fun j ↦ ⟨fun h ↦ ⟨h.1.le, h.2.le⟩, fun h ↦ ?_⟩
        by_cases hjS : j ∈ S
        · rw [hy.1 j hjS, ← x.property.1 j hjS]; exact ⟨ha₂ j, hb₁ j⟩
        · exact ⟨lt_of_le_of_ne h.1 fun heq ↦ hy.2 j hjS ⟨a j, heq⟩,
            lt_of_le_of_ne h.2 fun heq ↦ hy.2 j hjS ⟨b j, heq.symm⟩⟩
    refine ⟨Subtype.val ⁻¹' Uo, ⟨hueq ▸ hUc.preimage continuous_subtypeVal,
        hUo.preimage continuous_subtypeVal⟩,
      mem_iInter.mpr fun j ↦ ⟨ha₂ j, hb₁ j⟩, fun y hy z hz ↦ ?_⟩
    have hcoord (j : Fin n) : |y.val j - z.val j| ≤ 2 * δ := by
      have hy₁ : (a j : ℝ) < y.val j := (mem_iInter.mp hy j).1
      have hy₂ : y.val j < (b j : ℝ) := (mem_iInter.mp hy j).2
      have hz₁ : (a j : ℝ) < z.val j := (mem_iInter.mp hz j).1
      have hz₂ : z.val j < (b j : ℝ) := (mem_iInter.mp hz j).2
      have hxaj := ha₁ j; have hxbj := hb₂ j; exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc dist y z = Real.sqrt (∑ j : Fin n, ‖y.val j - z.val j‖ ^ 2) :=
          EuclideanSpace.norm_eq (y.val - z.val)
      _ ≤ Real.sqrt (∑ _ : Fin n, (2 * δ) ^ 2) := Real.sqrt_le_sqrt <|
          Finset.sum_le_sum fun j _ ↦
            Real.norm_eq_abs _ ▸ sq_le_sq' (by linarith [abs_nonneg (y.val j - z.val j)]) (hcoord j)
      _ = Real.sqrt n * (2 * δ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
      _ = ε := by dsimp [δ]; field_simp [hnpos.ne']

/-- Every rational-coordinate cell $C_{n, S, q}$ has covering dimension at most $0$. -/
theorem hasCoveringDimLE_rationalCoordCell (n : ℕ) (S : Finset (Fin n)) (q : Fin n → ℚ) :
    HasCoveringDimLE (rationalCoordCell n S q) 0 :=
  have := zeroDimensionalSpace_rationalCoordCell n S q
  hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace _

/-- Cell decomposition $Y_{n, k} = \bigcup_{|S| = k} \bigcup_{q \in \mathbb{Q}^n} C_{n, S, q}$. -/
theorem rationalCoordStratum_eq_iUnion_rationalCoordCell (n k : ℕ) :
    rationalCoordStratum n k = ⋃ (S : {S : Finset (Fin n) // S.card = k}) (q : Fin n → ℚ),
      rationalCoordCell n S.val q := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · classical
    let S : Finset (Fin n) := {j : Fin n | x j ∈ range ((↑) : ℚ → ℝ)}.toFinset
    choose q hq using fun j : Fin n ↦ (if hj : x j ∈ range ((↑) : ℚ → ℝ) then
      let ⟨r, hr⟩ := hj; ⟨r, fun _ ↦ hr⟩ else ⟨0, fun h ↦ (hj h).elim⟩ :
        ∃ r : ℚ, x j ∈ range ((↑) : ℚ → ℝ) → (r : ℝ) = x j)
    exact mem_iUnion.mpr ⟨⟨S, (Set.ncard_eq_toFinset_card' _).symm.trans hx⟩,
      mem_iUnion.mpr ⟨q, fun j hjS ↦ (hq j (by simpa [S] using hjS)).symm,
        fun j hjS ↦ by simpa [S] using hjS⟩⟩
  · rcases mem_iUnion.mp hx with ⟨⟨S, rfl⟩, hx'⟩; obtain ⟨q, hxq⟩ := mem_iUnion.mp hx'
    exact rationalCoordCell_subset_rationalCoordStratum n S q hxq

/-- Every rational-coordinate stratum $Y_{n, k}$ has covering dimension at most $0$. -/
theorem hasCoveringDimLE_rationalCoordStratum (n k : ℕ) :
    HasCoveringDimLE (rationalCoordStratum n k) 0 := by
  let Idx := {S : Finset (Fin n) // S.card = k} × (Fin n → ℚ)
  let F : Idx → Set (rationalCoordStratum n k) := fun p ↦
    (Subtype.val : rationalCoordStratum n k → _) ⁻¹' rationalCoordCell n p.1.val p.2
  have hFc (p : Idx) : IsClosed (F p) := by
    obtain ⟨⟨S, rfl⟩, q⟩ := p; exact isClosed_preimage_rationalCoordCell n S q
  have hFcov : (⋃ p : Idx, F p) = univ := eq_univ_of_forall fun ⟨x, hx⟩ ↦ by
    rw [rationalCoordStratum_eq_iUnion_rationalCoordCell] at hx
    rcases mem_iUnion.mp hx with ⟨S, hx'⟩; rcases mem_iUnion.mp hx' with ⟨q, hxq⟩
    exact mem_iUnion.mpr ⟨(S, q), hxq⟩
  refine hasCoveringDimLE_of_countable_isClosed_cover hFc hFcov fun ⟨⟨S, hSc⟩, q⟩ ↦ ?_
  subst hSc; exact (Set.subtypePreimageHomeomorph
    (rationalCoordCell_subset_rationalCoordStratum n S q)).hasCoveringDimLE 0 |>.mpr
      (hasCoveringDimLE_rationalCoordCell n S q)

/-- Every rational-coordinate stratum $Y_{n, k}$ is zero-dimensional. -/
theorem zeroDimensionalSpace_rationalCoordStratum (n k : ℕ) :
    ZeroDimensionalSpace (rationalCoordStratum n k) :=
  zeroDimensionalSpace_of_hasCoveringDimLE_zero (hasCoveringDimLE_rationalCoordStratum n k)

/-- Partition of $\mathbb{R}^n$ into the $n + 1$ rational-coordinate strata $Y_{n, k}$. -/
theorem iUnion_rationalCoordStratum_eq_univ (n : ℕ) :
    (⋃ k : Fin (n + 1), rationalCoordStratum n k.val) = univ := eq_univ_of_forall fun x ↦
  have hle : {j : Fin n | x j ∈ range ((↑) : ℚ → ℝ)}.ncard ≤ n := (Set.ncard_le_ncard
    (subset_univ _)).trans_eq (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  mem_iUnion.mpr ⟨⟨_, Nat.lt_succ_of_le hle⟩, rfl⟩

/-- The union of the $n + 1$ rational-coordinate strata of $\mathbb{R}^n$ has covering dimension
at most $n$. -/
theorem hasCoveringDimLE_iUnion_rationalCoordStratum (n : ℕ) :
    HasCoveringDimLE (⋃ k : Fin (n + 1), rationalCoordStratum n k.val :
      Set (EuclideanSpace ℝ (Fin n))) n := by
  have hlt := hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero
    (iUnion_rationalCoordStratum_eq_univ n) fun k ↦ hasCoveringDimLE_rationalCoordStratum n k.val
  rw [Fintype.card_fin] at hlt
  exact (((Homeomorph.setCongr (iUnion_rationalCoordStratum_eq_univ n)).trans
    (Homeomorph.Set.univ _)).hasCoveringDimLE n).mpr hlt
end RationalCoordinateStrata
end SmallClopenUnionsAndRationalStrata
