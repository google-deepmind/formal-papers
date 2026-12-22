module

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.IntervalMap.CylinderVariation
public import PaperLib.Dynamics.IntervalMap.GeneratingPartition

/-!
# Piecewise Strictly Monotone Interval Maps and Generating Branch Partitions

Piecewise strictly monotone transformations on $[0, 1)$, canonical inverse-branch systems, open
monotonicity cylinder geometry, Kolmogorov–Sinai generating branch partitions under topological
exactness or uniform expansion, Hölder $p$-summable cylinder variation, and Rényi–Parry
$\beta$-transformation instantiations.

## Main declarations
- `Dynamics.isTopologicallyExact_restrictIcoMap_iff`,
  `Dynamics.isTopologicallyExactOn_restrictIcoMap_univ_iff`.
- `Dynamics.IsPiecewiseMonotoneWith`, `Dynamics.branchInv`, `Dynamics.refinedAtom`,
  `Dynamics.refinedDomain`, `Dynamics.refinedInv`,
  `Dynamics.IsPiecewiseMonotoneWith.measurable_branchInv`,
  `Dynamics.IsPiecewiseMonotoneWith.ncard_preimage_Ico_le`,
  `Dynamics.IsPiecewiseMonotoneWith.isMeasurablePartition_refinedAtom`,
  `Dynamics.IsPiecewiseMonotoneWith.hasMeasurableInverseBranches_refinedAtom`.
- `Dynamics.IsPiecewiseMonotoneWith.tendsto_diam_openCylinder_of_isTopologicallyExactOn`,
  `Dynamics.IsPiecewiseMonotoneWith.dynamicalSigmaAlgebra_refinedAtom_eq_of_isTopologicallyExactOn`,
  `Dynamics.IsPiecewiseMonotoneWith.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn`.
- `Dynamics.IsUniformlyExpandingWith`, `Dynamics.IsUniformlyExpandingWith.diam_openCylinder_le`,
  `Dynamics.IsUniformlyExpandingWith.dynamicalSigmaAlgebra_refinedAtom_eq`,
  `Dynamics.IsUniformlyExpandingWith.isGeneratingPartition_refinedAtom`,
  `Dynamics.IsUniformlyExpandingWith.hasPSummableCylinderVariation_of_holderOnWith`,
  `Dynamics.IsUniformlyExpandingWith.hasSummableCylinderVariation_of_holderOnWith`.
- `Dynamics.betaBreakpoint`, `Dynamics.isPiecewiseMonotoneWith_betaMap`,
  `Dynamics.branchInv_betaMap_of_mem`, `Dynamics.isUniformlyExpandingWith_betaMap`,
  `Dynamics.dynamicalSigmaAlgebra_betaMap_eq`, `Dynamics.isGeneratingPartition_betaMap`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Dynamics
section TopologicalExactnessBridge
open Function Set
/-- Under forward invariance `Set.MapsTo T (Set.Ico 0 1) (Set.Ico 0 1)`, global topological
exactness of `restrictIcoMap T` on `Set.Ico (0 : ℝ) 1` is equivalent to topological exactness of
`T` on `[0, 1)`. -/
theorem isTopologicallyExact_restrictIcoMap_iff {T : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) :
    IsTopologicallyExact (restrictIcoMap T) ↔ IsTopologicallyExactOn T (Ico (0 : ℝ) 1) := by
  rw [isTopologicallyExact_iff, isTopologicallyExactOn_iff_forall_isOpen]
  refine ⟨fun hex V hV ⟨x₀, hx₀V, hx₀I⟩ ↦ ?_, fun hex U hU hne ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hex (Subtype.val ⁻¹' V) (hV.preimage continuous_subtypeVal)
      ⟨⟨x₀, hx₀I⟩, hx₀V⟩
    refine ⟨n, fun y hyI ↦ ?_⟩
    obtain ⟨z, hzU, hzy⟩ := hn.symm.subset (mem_univ ⟨y, hyI⟩)
    exact ⟨z.val, ⟨hzU, z.property⟩,
      by rw [← coe_iterate_restrictIcoMap_of_mapsTo hT n z, congr_arg Subtype.val hzy]⟩
  · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨⟨x₀, hx₀I⟩, hx₀V⟩ := hne
    obtain ⟨n, hn⟩ := hex V hV ⟨x₀, hx₀V, hx₀I⟩
    refine ⟨n, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    obtain ⟨w, ⟨hwV, hwI⟩, hwy⟩ := hn y.property
    exact ⟨⟨w, hwI⟩, hwV,
      Subtype.ext ((coe_iterate_restrictIcoMap_of_mapsTo hT n ⟨w, hwI⟩).trans hwy)⟩

/-- Under forward invariance `Set.MapsTo T (Set.Ico 0 1) (Set.Ico 0 1)`, topological exactness of
`restrictIcoMap T` on `Set.univ` is equivalent to topological exactness of `T` on `[0, 1)`. -/
theorem isTopologicallyExactOn_restrictIcoMap_univ_iff {T : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) :
    IsTopologicallyExactOn (restrictIcoMap T) Set.univ ↔
      IsTopologicallyExactOn T (Ico (0 : ℝ) 1) :=
  isTopologicallyExactOn_univ_iff.trans (isTopologicallyExact_restrictIcoMap_iff hT)
end TopologicalExactnessBridge

section PiecewiseMonotoneBranchSystem
open Function MeasureTheory Set
/-- Predicate asserting that $T : \mathbb{R} \to \mathbb{R}$ is piecewise strictly monotone on
$[0, 1)$ with respect to the breakpoint tuple `b : Fin (N + 1) → ℝ`: $N \ge 1$, $0 = b_0 < \dots <
b_N = 1$, $T([0, 1)) \subseteq [0, 1)$, and on every open monotonicity subinterval $(b_i, b_{i+1})$
the restriction of $T$ is continuous and either strictly increasing or strictly decreasing. -/
def IsPiecewiseMonotoneWith (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) : Prop :=
  0 < N ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ StrictMono b ∧ MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) ∧
    (∀ i : Fin N, ContinuousOn T (openBranch b i)) ∧
    (∀ i : Fin N, StrictMonoOn T (openBranch b i) ∨ StrictAntiOn T (openBranch b i))

lemma isPiecewiseMonotoneWith_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) :
    IsPiecewiseMonotoneWith T b =
      (0 < N ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ StrictMono b ∧
        MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) ∧ (∀ i : Fin N, ContinuousOn T (openBranch b i)) ∧
        (∀ i : Fin N, StrictMonoOn T (openBranch b i) ∨ StrictAntiOn T (openBranch b i))) := rfl

@[simp, grind =] lemma isPiecewiseMonotoneWith_iff {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} :
    IsPiecewiseMonotoneWith T b ↔
      0 < N ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ StrictMono b ∧
        MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) ∧ (∀ i : Fin N, ContinuousOn T (openBranch b i)) ∧
        (∀ i : Fin N, StrictMonoOn T (openBranch b i) ∨ StrictAntiOn T (openBranch b i)) := Iff.rfl

/-- The $i$-th canonical branch inverse $\tau_i(T, b) : \mathbb{R} \to \mathbb{R}$, equal on
`openBranchImage T b i` to `Function.invFunOn T (openBranch b i)` and vanishing outside
`openBranchImage T b i`. -/
noncomputable def branchInv (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) : ℝ → ℝ :=
  (openBranchImage T b i).indicator (Function.invFunOn T (openBranch b i))

lemma branchInv_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    branchInv T b i =
      (openBranchImage T b i).indicator (Function.invFunOn T (openBranch b i)) := rfl

@[simp, grind =] lemma branchInv_of_notMem {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {i : Fin N}
    {x : ℝ} (hx : x ∉ openBranchImage T b i) : branchInv T b i x = 0 := indicator_of_notMem hx _

/-- For $x \in D_i^\circ(T, b)$, `branchInv T b i x` lies in `openBranch b i`. -/
lemma branchInv_mem_openBranch {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (i : Fin N) {x : ℝ}
    (hx : x ∈ openBranchImage T b i) : branchInv T b i x ∈ openBranch b i := by
  rw [branchInv_def, indicator_of_mem hx]
  exact (Function.invFunOn_pos (mem_openBranchImage_iff.mp hx)).1

/-- Right-inverse identity $T(\tau_i(T, b)(x)) = x$ on `openBranchImage T b i`. -/
lemma branchInv_right_inv {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (i : Fin N) {x : ℝ}
    (hx : x ∈ openBranchImage T b i) : T (branchInv T b i x) = x := by
  rw [branchInv_def, indicator_of_mem hx]
  exact (Function.invFunOn_pos (mem_openBranchImage_iff.mp hx)).2

/-- The $2N$-atom breakpoint-open family on `Set.Ico (0 : ℝ) 1`, mapping `Sum.inl i` to the
singleton preimage of $\{b_i\}$ and `Sum.inr i` to the preimage of `openBranch b i`. -/
def refinedAtom {N : ℕ} (b : Fin (N + 1) → ℝ) : Fin N ⊕ Fin N → Set (Set.Ico (0 : ℝ) 1)
  | Sum.inl i => Subtype.val ⁻¹' {b i.castSucc}
  | Sum.inr i => Subtype.val ⁻¹' openBranch b i

lemma refinedAtom_def {N : ℕ} (b : Fin (N + 1) → ℝ) (a : Fin N ⊕ Fin N) :
    refinedAtom b a = Sum.elim (fun i ↦ Subtype.val ⁻¹' {b i.castSucc})
      (fun i ↦ Subtype.val ⁻¹' openBranch b i) a := by cases a <;> rfl

@[simp, grind =] lemma refinedAtom_inl {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    refinedAtom b (Sum.inl i) = Subtype.val ⁻¹' {b i.castSucc} := rfl

@[simp, grind =] lemma refinedAtom_inr {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    refinedAtom b (Sum.inr i) = Subtype.val ⁻¹' openBranch b i := rfl

/-- Target domains on `Set.Ico (0 : ℝ) 1` for the $2N$-atom breakpoint-open inverse-branch family
associated with `(T, b)`. -/
def refinedDomain (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) :
    Fin N ⊕ Fin N → Set (Set.Ico (0 : ℝ) 1)
  | Sum.inl i => Subtype.val ⁻¹' {T (b i.castSucc)}
  | Sum.inr i => Subtype.val ⁻¹' openBranchImage T b i

lemma refinedDomain_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (a : Fin N ⊕ Fin N) :
    refinedDomain T b a = Sum.elim (fun i ↦ Subtype.val ⁻¹' {T (b i.castSucc)})
      (fun i ↦ Subtype.val ⁻¹' openBranchImage T b i) a := by cases a <;> rfl

@[simp, grind =] lemma refinedDomain_inl (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    refinedDomain T b (Sum.inl i) = Subtype.val ⁻¹' {T (b i.castSucc)} := rfl

@[simp, grind =] lemma refinedDomain_inr (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    refinedDomain T b (Sum.inr i) = Subtype.val ⁻¹' openBranchImage T b i := rfl

/-- Subspace inverse-branch maps on `Set.Ico (0 : ℝ) 1` for the $2N$-atom breakpoint-open family
associated with `(T, b)`. -/
noncomputable def refinedInv (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) :
    Fin N ⊕ Fin N → Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1
  | Sum.inl i => restrictIcoMap (fun _ ↦ b i.castSucc)
  | Sum.inr i => restrictIcoMap (branchInv T b i)

lemma refinedInv_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (a : Fin N ⊕ Fin N) :
    refinedInv T b a = Sum.elim (fun i ↦ restrictIcoMap (fun _ ↦ b i.castSucc))
      (fun i ↦ restrictIcoMap (branchInv T b i)) a := by cases a <;> rfl

@[simp, grind =] lemma refinedInv_inl (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    refinedInv T b (Sum.inl i) = restrictIcoMap (fun _ ↦ b i.castSucc) := rfl

@[simp, grind =] lemma refinedInv_inr (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    refinedInv T b (Sum.inr i) = restrictIcoMap (branchInv T b i) := rfl
namespace IsPiecewiseMonotoneWith
variable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
lemma numBranches_pos (hd : IsPiecewiseMonotoneWith T b) : 0 < N := hd.1

lemma breakpoint_zero (hd : IsPiecewiseMonotoneWith T b) : b 0 = 0 := hd.2.1

lemma breakpoint_last (hd : IsPiecewiseMonotoneWith T b) : b (Fin.last N) = 1 := hd.2.2.1

lemma strictMono_breakpoint (hd : IsPiecewiseMonotoneWith T b) : StrictMono b := hd.2.2.2.1

lemma mapsTo_Ico (hd : IsPiecewiseMonotoneWith T b) : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) :=
  hd.2.2.2.2.1

lemma continuousOn_openBranch (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    ContinuousOn T (openBranch b i) := hd.2.2.2.2.2.1 i

lemma strictMonoOn_or_strictAntiOn_openBranch (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    StrictMonoOn T (openBranch b i) ∨ StrictAntiOn T (openBranch b i) := hd.2.2.2.2.2.2 i

lemma injOn_openBranch (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) : InjOn T (openBranch b i) :=
  (hd.strictMonoOn_or_strictAntiOn_openBranch i).elim StrictMonoOn.injOn StrictAntiOn.injOn

lemma breakpoint_mem_Icc (hd : IsPiecewiseMonotoneWith T b) (j : Fin (N + 1)) :
    b j ∈ Icc (0 : ℝ) 1 := ⟨hd.breakpoint_zero ▸ hd.strictMono_breakpoint.monotone (Fin.zero_le j),
    hd.breakpoint_last ▸ hd.strictMono_breakpoint.monotone (Fin.le_last j)⟩

lemma breakpoint_castSucc_mem_Ico (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    b i.castSucc ∈ Ico (0 : ℝ) 1 := ⟨(hd.breakpoint_mem_Icc i.castSucc).1,
    hd.breakpoint_last ▸ hd.strictMono_breakpoint (Fin.castSucc_lt_last i)⟩

lemma branchAtom_subset_Ico (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    branchAtom b i ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦
  ⟨(hd.breakpoint_mem_Icc i.castSucc).1.trans (mem_branchAtom_iff.mp hx).1,
    (mem_branchAtom_iff.mp hx).2.trans_le (hd.breakpoint_mem_Icc i.succ).2⟩

lemma openBranch_subset_Ico (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    openBranch b i ⊆ Ico (0 : ℝ) 1 :=
  (openBranch_subset_branchAtom b i).trans (hd.branchAtom_subset_Ico i)

/-- Pairwise disjointness of the half-open branch intervals `branchAtom b i`. -/
lemma pairwise_disjoint_branchAtom (hd : IsPiecewiseMonotoneWith T b) :
    Pairwise (Function.onFun Disjoint (branchAtom b)) := by
  have hlt : ∀ {i j : Fin N}, i < j → Disjoint (branchAtom b i) (branchAtom b j) :=
    fun {i j} hij ↦ disjoint_left.mpr fun _ hxi hxj ↦ by
      have hle : b i.succ ≤ b j.castSucc :=
        hd.strictMono_breakpoint.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      linarith [(mem_branchAtom_iff.mp hxi).2, (mem_branchAtom_iff.mp hxj).1]
  exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt fun h ↦ (hlt h).symm

/-- The half-open branch intervals `branchAtom b i` cover $[0, 1)$. -/
lemma iUnion_branchAtom (hd : IsPiecewiseMonotoneWith T b) :
    (⋃ i : Fin N, branchAtom b i) = Ico (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset hd.branchAtom_subset_Ico) fun x hx ↦ ?_
  have hcov := biUnion_range_Ico_eq_Ico_of_monotone
    (u := fun r ↦ if hr : r < N + 1 then b ⟨r, hr⟩ else 1) 0 N
    (fun r hr ↦ by
      simp only [zero_add, show r < N + 1 by omega, show r + 1 < N + 1 by omega, dite_true]
      exact (hd.strictMono_breakpoint (Nat.lt_succ_self r)).le)
  have h0 : (if hr : 0 < N + 1 then b ⟨0, hr⟩ else 1) = 0 := by simp [hd.breakpoint_zero]
  have hN : (if hr : 0 + N < N + 1 then b ⟨0 + N, hr⟩ else 1) = 1 := by
    simpa [Fin.last] using hd.breakpoint_last
  rw [h0, hN] at hcov
  obtain ⟨r, hr_mem, hxr⟩ := mem_iUnion₂.mp (hcov.symm ▸ hx)
  have hr_lt : r < N := Finset.mem_range.mp hr_mem
  refine mem_iUnion.mpr ⟨⟨r, hr_lt⟩, ?_⟩
  simpa [branchAtom_def, Fin.castSucc, Fin.succ, show r < N + 1 by omega,
    show r + 1 < N + 1 by omega] using hxr

private lemma measurable_indicator_of_continuousOn_isOpen {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  have hsub : Continuous (fun x : U ↦ f x.val) := continuousOn_iff_continuous_domRestrict.mp hf
  have hinter : ∀ s : Set ℝ, MeasurableSet s → MeasurableSet (U ∩ f ⁻¹' s) := fun s hs ↦ by
    have himg : Subtype.val '' ((fun x : U ↦ f x.val) ⁻¹' s) = U ∩ f ⁻¹' s := by
      ext x; simp [and_comm]
    rw [← himg]
    exact (MeasurableEmbedding.subtypeVal hU.measurableSet).measurableSet_image.mpr
      (hs.preimage hsub.measurable)
  intro s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : U.indicator f ⁻¹' s = Uᶜ ∪ (U ∩ f ⁻¹' s) := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h0]
    rw [hpre]; exact hU.measurableSet.compl.union (hinter s hs)
  · have hpre : U.indicator f ⁻¹' s = U ∩ f ⁻¹' s := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h0]
    rw [hpre]; exact hinter s hs

/-- Borel measurability of the indicator `(Set.Ico (0 : ℝ) 1).indicator T` on $\mathbb{R}$. -/
lemma measurable_indicator_Ico (hd : IsPiecewiseMonotoneWith T b) :
    Measurable ((Ico (0 : ℝ) 1).indicator T) := by
  have heq : (Ico (0 : ℝ) 1).indicator T =
      (fun x ↦ ∑ i : Fin N, ({b i.castSucc} : Set ℝ).indicator (fun _ ↦ T (b i.castSucc)) x) +
      fun x ↦ ∑ i : Fin N, (openBranch b i).indicator T x := by
    ext x
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hd.iUnion_branchAtom.symm ▸ hx)
      have hxi₀' := mem_branchAtom_iff.mp hxi₀
      rw [indicator_of_mem hx, Pi.add_apply]
      have hdisj : ∀ i : Fin N, i ≠ i₀ → x ∉ branchAtom b i :=
        fun i hi hxi ↦ disjoint_left.mp (hd.pairwise_disjoint_branchAtom hi) hxi hxi₀
      rcases eq_or_lt_of_le hxi₀'.1 with hbp | hgt
      · rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ indicator_of_notMem (fun h ↦ by
            rw [mem_singleton_iff] at h; subst h
            exact hdisj i hi (mem_branchAtom_iff.mpr
              ⟨le_rfl, hd.strictMono_breakpoint i.castSucc_lt_succ⟩)) _)
          (fun h ↦ (h (Finset.mem_univ i₀)).elim),
          Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ by
            by_cases hi : i = i₀
            · subst hi; linarith [(mem_openBranch_iff.mp h).1]
            · exact hdisj i hi (openBranch_subset_branchAtom b i h)) _]
        rw [← hbp, indicator_of_mem (mem_singleton _), add_zero]
      · have hx_open : x ∈ openBranch b i₀ := mem_openBranch_iff.mpr ⟨hgt, hxi₀'.2⟩
        rw [Finset.sum_eq_zero (fun i _ ↦ indicator_of_notMem (fun h ↦ by
            have hx_eq : x = b i.castSucc := mem_singleton_iff.mp h
            by_cases hi : i = i₀
            · subst hi; linarith [hx_eq]
            · rw [hx_eq] at hdisj
              exact hdisj i hi (mem_branchAtom_iff.mpr
                ⟨le_rfl, hd.strictMono_breakpoint i.castSucc_lt_succ⟩)) _),
          Finset.sum_eq_single i₀
            (fun i _ hi ↦ indicator_of_notMem (fun h ↦
              hdisj i hi (openBranch_subset_branchAtom b i h)) _)
            (fun h ↦ (h (Finset.mem_univ i₀)).elim),
          zero_add, indicator_of_mem hx_open]
    · rw [indicator_of_notMem hx, Pi.add_apply,
        Finset.sum_eq_zero (fun i _ ↦ indicator_of_notMem (fun h ↦ by
          rw [mem_singleton_iff] at h; exact hx (h ▸ hd.breakpoint_castSucc_mem_Ico i)) _),
        Finset.sum_eq_zero (fun i _ ↦ indicator_of_notMem
          (fun h ↦ hx (hd.openBranch_subset_Ico i h)) _), add_zero]
  rw [heq]
  exact Measurable.add
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (measurableSet_singleton _))
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_indicator_of_continuousOn_isOpen
        (by rw [openBranch_def]; exact isOpen_Ioo) (hd.continuousOn_openBranch i))

/-- Borel measurability of `restrictIcoMap T` on `Set.Ico (0 : ℝ) 1`. -/
theorem measurable_restrictIcoMap (hd : IsPiecewiseMonotoneWith T b) :
    Measurable (Dynamics.restrictIcoMap T) :=
  measurable_restrictIcoMap_of_indicator hd.measurable_indicator_Ico

/-- Borel measurability of each open branch image `openBranchImage T b i`. -/
lemma measurableSet_openBranchImage (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    MeasurableSet (openBranchImage T b i) := by
  rw [openBranchImage_def, openBranch_def]
  exact ((isPreconnected_Ioo.image T (by rw [← openBranch_def]; exact hd.continuousOn_openBranch i)
    ).ordConnected).measurableSet

/-- Left-inverse identity $\tau_i(T, b)(T(y)) = y$ on `openBranch b i`. -/
lemma branchInv_left_inv (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) {y : ℝ}
    (hy : y ∈ openBranch b i) : branchInv T b i (T y) = y := by
  have hTy : T y ∈ openBranchImage T b i := mem_openBranchImage_iff.mpr ⟨y, hy, rfl⟩
  have hpos := Function.invFunOn_pos (mem_openBranchImage_iff.mp hTy)
  rw [branchInv_def, indicator_of_mem hTy]; exact hd.injOn_openBranch i hpos.1 hy hpos.2

/-- On `openBranchImage T b i`, the canonical branch inverse `branchInv T b i` is strictly
increasing or strictly decreasing. -/
lemma strictMonoOn_or_strictAntiOn_branchInv (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    StrictMonoOn (branchInv T b i) (openBranchImage T b i) ∨
      StrictAntiOn (branchInv T b i) (openBranchImage T b i) := by
  rcases hd.strictMonoOn_or_strictAntiOn_openBranch i with hmono | hanti
  · refine Or.inl fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_
    by_contra hge
    have hle := hmono.monotoneOn (branchInv_mem_openBranch i hx₂)
      (branchInv_mem_openBranch i hx₁) (not_lt.mp hge)
    rw [branchInv_right_inv i hx₂, branchInv_right_inv i hx₁] at hle
    exact not_lt_of_ge hle hlt
  · refine Or.inr fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_
    by_contra hge
    have hle := hanti.antitoneOn (branchInv_mem_openBranch i hx₁)
      (branchInv_mem_openBranch i hx₂) (not_lt.mp hge)
    rw [branchInv_right_inv i hx₁, branchInv_right_inv i hx₂] at hle
    exact not_lt_of_ge hle hlt

/-- Every canonical branch inverse `branchInv T b i` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_branchInv (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    Measurable (branchInv T b i) := by
  let D := openBranchImage T b i
  let g := branchInv T b i
  have hD : MeasurableSet D := hd.measurableSet_openBranchImage i
  refine measurable_of_Ioi fun c ↦ ?_
  have hinter : MeasurableSet (D ∩ g ⁻¹' Ioi c) := by
    rcases hd.strictMonoOn_or_strictAntiOn_branchInv i with hmono | hanti
    · have heq : D ∩ g ⁻¹' Ioi c = D ∩ {z : ℝ | ∃ x ∈ D, c < g x ∧ x ≤ z} := Set.ext fun z ↦
        ⟨fun ⟨hzD, hcz⟩ ↦ ⟨hzD, z, hzD, hcz, le_rfl⟩,
          fun ⟨hzD, x, hxD, hcx, hxz⟩ ↦ ⟨hzD, hcx.trans_le (hmono.monotoneOn hxD hzD hxz)⟩⟩
      have hord : Set.OrdConnected {z : ℝ | ∃ x ∈ D, c < g x ∧ x ≤ z} :=
        ordConnected_def.mpr fun u ⟨x, hxD, hcx, hxu⟩ _ _ z hz ↦ ⟨x, hxD, hcx, hxu.trans hz.1⟩
      rw [heq]; exact hD.inter hord.measurableSet
    · have heq : D ∩ g ⁻¹' Ioi c = D ∩ {z : ℝ | ∃ x ∈ D, c < g x ∧ z ≤ x} := Set.ext fun z ↦
        ⟨fun ⟨hzD, hcz⟩ ↦ ⟨hzD, z, hzD, hcz, le_rfl⟩,
          fun ⟨hzD, x, hxD, hcx, hzx⟩ ↦ ⟨hzD, hcx.trans_le (hanti.antitoneOn hzD hxD hzx)⟩⟩
      have hord : Set.OrdConnected {z : ℝ | ∃ x ∈ D, c < g x ∧ z ≤ x} :=
        ordConnected_def.mpr fun _ _ v ⟨x, hxD, hcx, hvx⟩ z hz ↦ ⟨x, hxD, hcx, hz.2.trans hvx⟩
      rw [heq]; exact hD.inter hord.measurableSet
  by_cases hc : c < 0
  · have hpre : g ⁻¹' Ioi c = Dᶜ ∪ (D ∩ g ⁻¹' Ioi c) := Set.ext fun x ↦ by
      by_cases hx : x ∈ D <;> [simp [hx]; simp [g, D, hc, hx]]
    rw [hpre]; exact hD.compl.union hinter
  · have hpre : g ⁻¹' Ioi c = D ∩ g ⁻¹' Ioi c := Set.ext fun x ↦ by
      by_cases hx : x ∈ D <;> [simp [hx]; simp [g, D, hc, hx]]
    rw [hpre]; exact hinter

private lemma preimage_Ico_subset_image_union (hd : IsPiecewiseMonotoneWith T b) (x : ℝ) :
    {y : ℝ | y ∈ Ico (0 : ℝ) 1 ∧ T y = x} ⊆
      (fun i : Fin N ↦ b i.castSucc) '' univ ∪ (fun i : Fin N ↦ branchInv T b i x) '' univ := by
  intro y ⟨hyI, hyx⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hd.iUnion_branchAtom.symm ▸ hyI)
  have hyi' := mem_branchAtom_iff.mp hyi
  rcases eq_or_lt_of_le hyi'.1 with hbp | hgt
  · exact Or.inl ⟨i, mem_univ i, hbp⟩
  · exact Or.inr ⟨i, mem_univ i,
      by rw [← hyx]; exact hd.branchInv_left_inv i (mem_openBranch_iff.mpr ⟨hgt, hyi'.2⟩)⟩

/-- Every point $x \in \mathbb{R}$ has finitely many preimages under $T$ in $[0, 1)$. -/
theorem finite_preimage_Ico (hd : IsPiecewiseMonotoneWith T b) (x : ℝ) :
    {y : ℝ | y ∈ Ico (0 : ℝ) 1 ∧ T y = x}.Finite :=
  ((finite_univ.image _).union (finite_univ.image _)).subset (hd.preimage_Ico_subset_image_union x)

/-- Every point $x \in \mathbb{R}$ has at most $2N$ preimages under $T$ in $[0, 1)$. -/
theorem ncard_preimage_Ico_le (hd : IsPiecewiseMonotoneWith T b) (x : ℝ) :
    {y : ℝ | y ∈ Ico (0 : ℝ) 1 ∧ T y = x}.ncard ≤ 2 * N := by
  let B : Set ℝ := (fun i : Fin N ↦ b i.castSucc) '' univ
  let P : Set ℝ := (fun i : Fin N ↦ branchInv T b i x) '' univ
  have hB : B.ncard ≤ N := (ncard_image_le finite_univ).trans_eq (by rw [ncard_univ, Nat.card_fin])
  have hP : P.ncard ≤ N := (ncard_image_le finite_univ).trans_eq (by rw [ncard_univ, Nat.card_fin])
  calc {y : ℝ | y ∈ Ico (0 : ℝ) 1 ∧ T y = x}.ncard
      ≤ (B ∪ P).ncard := ncard_le_ncard (hd.preimage_Ico_subset_image_union x)
          ((finite_univ.image _).union (finite_univ.image _))
    _ ≤ B.ncard + P.ncard := ncard_union_le B P
    _ ≤ N + N := add_le_add hB hP
    _ = 2 * N := (two_mul N).symm

/-- The $2N$-atom breakpoint-open family `refinedAtom b` is an indexed measurable partition of
`Set.Ico (0 : ℝ) 1`. -/
theorem isMeasurablePartition_refinedAtom (hd : IsPiecewiseMonotoneWith T b) :
    IsMeasurablePartition (refinedAtom b) := by
  rw [isMeasurablePartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i)
    · exact (measurableSet_singleton _).preimage measurable_subtypeVal
    · rw [refinedAtom_inr, openBranch_def]
      exact isOpen_Ioo.measurableSet.preimage measurable_subtypeVal
  · have hlr : ∀ i j : Fin N, Disjoint (refinedAtom b (Sum.inl i)) (refinedAtom b (Sum.inr j)) :=
      fun i j ↦ disjoint_left.mpr fun x hxi hxj ↦ by
        rw [refinedAtom_inl, mem_preimage, mem_singleton_iff] at hxi
        rw [refinedAtom_inr, mem_preimage] at hxj
        by_cases hij' : i = j
        · subst hij'; linarith [(mem_openBranch_iff.mp hxj).1]
        · exact disjoint_left.mp (hd.pairwise_disjoint_branchAtom hij')
            (mem_branchAtom_iff.mpr
              ⟨hxi.symm.le, hxi.symm ▸ hd.strictMono_breakpoint i.castSucc_lt_succ⟩)
            (openBranch_subset_branchAtom b j hxj)
    rintro (i | i) (j | j) hij
    · have hne : i ≠ j := fun h ↦ hij (congr_arg Sum.inl h)
      exact disjoint_left.mpr fun x hxi hxj ↦ hne (Fin.castSucc_inj.mp
        (hd.strictMono_breakpoint.injective
          ((mem_singleton_iff.mp hxi).symm.trans (mem_singleton_iff.mp hxj))))
    · exact hlr i j
    · exact (hlr j i).symm
    · have hne : i ≠ j := fun h ↦ hij (congr_arg Sum.inr h)
      exact disjoint_left.mpr fun x hxi hxj ↦
        disjoint_left.mp (hd.pairwise_disjoint_branchAtom hne)
          (openBranch_subset_branchAtom b i hxi) (openBranch_subset_branchAtom b j hxj)
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx_u : x.val ∈ ⋃ i : Fin N, branchAtom b i := by
        rw [hd.iUnion_branchAtom]; exact x.property
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_u
    have hxi' := mem_branchAtom_iff.mp hxi
    rcases eq_or_lt_of_le hxi'.1 with hbp | hgt
    · exact mem_iUnion.mpr ⟨Sum.inl i, hbp.symm⟩
    · exact mem_iUnion.mpr ⟨Sum.inr i, mem_openBranch_iff.mpr ⟨hgt, hxi'.2⟩⟩

/-- The $2N$-atom breakpoint-open system `(refinedDomain T b, refinedInv T b)` forms a measurable
inverse-branch family for `(restrictIcoMap T, refinedAtom b)` on `Set.Ico (0 : ℝ) 1`. -/
theorem hasMeasurableInverseBranches_refinedAtom (hd : IsPiecewiseMonotoneWith T b) :
    HasMeasurableInverseBranches (Dynamics.restrictIcoMap T) (refinedAtom b) (refinedDomain T b)
      (refinedInv T b) := by
  rw [hasMeasurableInverseBranches_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact (measurableSet_singleton _).preimage measurable_subtypeVal
    · exact (hd.measurableSet_openBranchImage i).preimage measurable_subtypeVal
  · rintro (i | i)
    · exact Dynamics.measurable_restrictIcoMap measurable_const
    · exact Dynamics.measurable_restrictIcoMap (hd.measurable_branchInv i)
  · rintro (i | i) y hy
    · have hy_eq : y.val = b i.castSucc := mem_singleton_iff.mp hy
      have hbp := hd.breakpoint_castSucc_mem_Ico i
      exact ⟨by simp [coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico y, hy_eq],
        Subtype.ext (by simp [coe_restrictIcoMap_const hbp, hy_eq])⟩
    · have hinv := hd.branchInv_left_inv i hy
      have hTy : (Dynamics.restrictIcoMap T y).val = T y.val :=
        coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico y
      have hmem_inv : branchInv T b i (Dynamics.restrictIcoMap T y).val ∈ Ico (0 : ℝ) 1 := by
        rw [hTy, hinv]; exact y.property
      exact ⟨(by simp only [refinedDomain_inr, mem_preimage, hTy, mem_openBranchImage_iff]
                 exact ⟨y.val, hy, rfl⟩), Subtype.ext (by rw [refinedInv_inr,
          coe_restrictIcoMap_of_mem hmem_inv, hTy, hinv])⟩
  · rintro (i | i) x hx
    · have hx_eq : x.val = T (b i.castSucc) := mem_singleton_iff.mp hx
      have hbp := hd.breakpoint_castSucc_mem_Ico i
      exact ⟨by simp [coe_restrictIcoMap_const hbp], Subtype.ext (by
        simp [coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico, coe_restrictIcoMap_const hbp, hx_eq])⟩
    · have hmem : branchInv T b i x.val ∈ openBranch b i := branchInv_mem_openBranch i hx
      have hmem_Ico : branchInv T b i x.val ∈ Ico (0 : ℝ) 1 := hd.openBranch_subset_Ico i hmem
      exact ⟨by simpa only [refinedAtom_inr, mem_preimage, refinedInv_inr,
        coe_restrictIcoMap_of_mem hmem_Ico] using hmem, Subtype.ext (by
        simpa only [refinedInv_inr, coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico,
          coe_restrictIcoMap_of_mem hmem_Ico] using branchInv_right_inv i hx)⟩
end IsPiecewiseMonotoneWith
/-- $x \mapsto x + 2$ with dyadic breakpoints $(0, 1/2, 1)$ fails `IsPiecewiseMonotoneWith`. -/
lemma not_isPiecewiseMonotoneWith_add_two :
    ¬ IsPiecewiseMonotoneWith (fun x : ℝ ↦ x + 2) (N := 2) (fun j ↦ (j.val : ℝ) / 2) := fun h ↦ by
  linarith [(h.mapsTo_Ico ⟨le_rfl, zero_lt_one⟩).2]

/-- Non-tautology witness for `IsPiecewiseMonotoneWith` with strictly increasing breakpoints from
$0$ to $1$. -/
lemma exists_not_isPiecewiseMonotoneWith :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ),
      0 < N ∧ StrictMono b ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ ¬ IsPiecewiseMonotoneWith T b :=
  ⟨2, fun x ↦ x + 2, fun j ↦ (j.val : ℝ) / 2, zero_lt_two,
    fun _ _ hij ↦ div_lt_div_of_pos_right (by exact_mod_cast hij) zero_lt_two,
    by simp, by simp [Fin.last], not_isPiecewiseMonotoneWith_add_two⟩
end PiecewiseMonotoneBranchSystem

section OpenCylinderGeometryAndGeneration
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal
private lemma strictMonoOn_or_strictAntiOn_comp {f g : ℝ → ℝ} {s t : Set ℝ}
    (hst : MapsTo g s t) (hg : StrictMonoOn g s ∨ StrictAntiOn g s)
    (hf : StrictMonoOn f t ∨ StrictAntiOn f t) :
    StrictMonoOn (f ∘ g) s ∨ StrictAntiOn (f ∘ g) s := by
  rcases hg with hg | hg <;> rcases hf with hf | hf
  · exact Or.inl fun _ hx _ hy hxy ↦ hf (hst hx) (hst hy) (hg hx hy hxy)
  · exact Or.inr fun _ hx _ hy hxy ↦ hf (hst hx) (hst hy) (hg hx hy hxy)
  · exact Or.inr fun _ hx _ hy hxy ↦ hf (hst hy) (hst hx) (hg hx hy hxy)
  · exact Or.inl fun _ hx _ hy hxy ↦ hf (hst hy) (hst hx) (hg hx hy hxy)

private lemma boundedSpace_Ico_zero_one : BoundedSpace (Set.Ico (0 : ℝ) 1) :=
  Metric.boundedSpace_iff.mpr ⟨1, fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.property.1, y.property.2], by linarith [x.property.2, y.property.1]⟩⟩
namespace IsPiecewiseMonotoneWith
variable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
private lemma isOpen_and_convex_openCylinder (hd : IsPiecewiseMonotoneWith T b) (n : ℕ)
    (w : Fin n → Fin N) (hn : 0 < n) :
    IsOpen (openCylinder T b n w) ∧ Convex ℝ (openCylinder T b n w) ∧
      (StrictMonoOn (T^[n]) (openCylinder T b n w) ∨
        StrictAntiOn (T^[n]) (openCylinder T b n w)) ∧
      ContinuousOn (T^[n]) (openCylinder T b n w) := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [openCylinder_one_of_subset T (hd.openBranch_subset_Ico (w 0)), Function.iterate_one]
      exact ⟨by rw [openBranch_def]; exact isOpen_Ioo,
        by rw [openBranch_def]; exact convex_Ioo _ _,
        hd.strictMonoOn_or_strictAntiOn_openBranch (w 0), hd.continuousOn_openBranch (w 0)⟩
    · let w' : Fin m → Fin N := fun k ↦ w k.castSucc
      let i_last : Fin N := w (Fin.last m)
      obtain ⟨hopen', hconv', hmono', hcont'⟩ := ih w' hm_pos
      have hsplit : openCylinder T b (m + 1) w =
          openCylinder T b m w' ∩ (T^[m]) ⁻¹' openBranch b i_last := openCylinder_succ T b m w
      have hopen : IsOpen (openCylinder T b (m + 1) w) := by
        rw [hsplit, openBranch_def]
        exact hcont'.isOpen_inter_preimage hopen' isOpen_Ioo
      have hconv : Convex ℝ (openCylinder T b (m + 1) w) := by
        rw [hsplit]
        intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a c ha hc hac
        have hxy : a • x + c • y ∈ openCylinder T b m w' := hconv' hx1 hy1 ha hc hac
        have hbounds : a • x + c • y ∈ Icc (min x y) (max x y) :=
          (convex_Icc (min x y) (max x y)) ⟨min_le_left x y, le_max_left x y⟩
            ⟨min_le_right x y, le_max_right x y⟩ ha hc hac
        have hmin_mem : min x y ∈ openCylinder T b m w' := by
          rcases le_total x y with hle | hle <;> [simpa [min_eq_left hle]; simpa [min_eq_right hle]]
        have hmax_mem : max x y ∈ openCylinder T b m w' := by
          rcases le_total x y with hle | hle <;> [simpa [max_eq_right hle]; simpa [max_eq_left hle]]
        have hmin_br : (T^[m]) (min x y) ∈ openBranch b i_last := by
          rcases le_total x y with hle | hle <;> [simpa [min_eq_left hle]; simpa [min_eq_right hle]]
        have hmax_br : (T^[m]) (max x y) ∈ openBranch b i_last := by
          rcases le_total x y with hle | hle <;> [simpa [max_eq_right hle]; simpa [max_eq_left hle]]
        refine ⟨hxy, ?_⟩
        rw [mem_preimage]
        rw [mem_openBranch_iff] at hmin_br hmax_br ⊢
        rcases hmono' with hm_inc | hm_dec
        · exact ⟨lt_of_lt_of_le hmin_br.1 (hm_inc.monotoneOn hmin_mem hxy hbounds.1),
            lt_of_le_of_lt (hm_inc.monotoneOn hxy hmax_mem hbounds.2) hmax_br.2⟩
        · exact ⟨lt_of_lt_of_le hmax_br.1 (hm_dec.antitoneOn hxy hmax_mem hbounds.2),
            lt_of_le_of_lt (hm_dec.antitoneOn hmin_mem hxy hbounds.1) hmin_br.2⟩
      have hmaps : MapsTo (T^[m]) (openCylinder T b (m + 1) w) (openBranch b i_last) :=
        fun x hx ↦ (hsplit ▸ hx).2
      have hsub : openCylinder T b (m + 1) w ⊆ openCylinder T b m w' :=
        fun x hx ↦ (hsplit ▸ hx).1
      rw [Function.iterate_succ']
      exact ⟨hopen, hconv,
        strictMonoOn_or_strictAntiOn_comp hmaps
          (hmono'.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub))
          (hd.strictMonoOn_or_strictAntiOn_openBranch i_last),
        (hd.continuousOn_openBranch i_last).comp (hcont'.mono hsub) hmaps⟩

/-- Every rank-$n$ ($n \ge 1$) open monotonicity cylinder is open in $\mathbb{R}$. -/
lemma isOpen_openCylinder (hd : IsPiecewiseMonotoneWith T b) {n : ℕ} (hn : 0 < n)
    (w : Fin n → Fin N) : IsOpen (openCylinder T b n w) :=
  (hd.isOpen_and_convex_openCylinder n w hn).1

/-- Every rank-$n$ open monotonicity cylinder is convex in $\mathbb{R}$. -/
lemma convex_openCylinder (hd : IsPiecewiseMonotoneWith T b) (n : ℕ) (w : Fin n → Fin N) :
    Convex ℝ (openCylinder T b n w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · rw [openCylinder_zero]; exact convex_Ico 0 1
  exact (hd.isOpen_and_convex_openCylinder n w hn).2.1

/-- On every rank-$n$ open monotonicity cylinder, $T^{[n]}$ is strictly increasing or strictly
decreasing. -/
lemma strictMonoOn_or_strictAntiOn_iterate_openCylinder (hd : IsPiecewiseMonotoneWith T b) (n : ℕ)
    (w : Fin n → Fin N) :
    StrictMonoOn (T^[n]) (openCylinder T b n w) ∨ StrictAntiOn (T^[n]) (openCylinder T b n w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Or.inl strictMonoOn_id
  exact (hd.isOpen_and_convex_openCylinder n w hn).2.2.1

/-- On every rank-$n$ open monotonicity cylinder, $T^{[n]}$ is injective. -/
lemma injOn_iterate_openCylinder (hd : IsPiecewiseMonotoneWith T b) (n : ℕ) (w : Fin n → Fin N) :
    InjOn (T^[n]) (openCylinder T b n w) :=
  (hd.strictMonoOn_or_strictAntiOn_iterate_openCylinder n w).elim
    StrictMonoOn.injOn StrictAntiOn.injOn

/-- On every rank-$n$ open monotonicity cylinder, $T^{[n]}$ is continuous. -/
lemma continuousOn_iterate_openCylinder (hd : IsPiecewiseMonotoneWith T b) (n : ℕ)
    (w : Fin n → Fin N) : ContinuousOn (T^[n]) (openCylinder T b n w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact continuousOn_id
  exact (hd.isOpen_and_convex_openCylinder n w hn).2.2.2

/-- Every rank-$n$ dynamical cylinder of `refinedAtom b` on `Set.Ico (0 : ℝ) 1` is either a
subsingleton or contained in some rank-$n$ open monotonicity cylinder `openCylinder T b n w`. -/
lemma subsingleton_or_subset_openCylinder_dynamicalCylinder_refinedAtom
    (hd : IsPiecewiseMonotoneWith T b) (n : ℕ) (u : Fin n → Fin N ⊕ Fin N) :
    (Subtype.val '' dynamicalCylinder (Dynamics.restrictIcoMap T) (refinedAtom b) n u).Subsingleton
      ∨ ∃ w : Fin n → Fin N,
          Subtype.val '' dynamicalCylinder (Dynamics.restrictIcoMap T) (refinedAtom b) n u ⊆
            openCylinder T b n w := by
  by_cases hall : ∀ k : Fin n, ∃ i : Fin N, u k = Sum.inr i
  · choose w hw using hall
    refine Or.inr ⟨w, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine mem_openCylinder_iff.mpr ⟨x.property, fun k ↦ ?_⟩
    have hxk := mem_dynamicalCylinder_iff.mp hx k
    rwa [hw k, refinedAtom_inr, mem_preimage,
      coe_iterate_restrictIcoMap_of_mapsTo hd.mapsTo_Ico k.val x] at hxk
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    let P : ℕ → Prop := fun m ↦ ∃ (hm : m < n), ∀ i : Fin N, u ⟨m, hm⟩ ≠ Sum.inr i
    classical
    have hex : ∃ m : ℕ, P m := ⟨k₀.val, k₀.isLt, hk₀⟩
    let m₀ : ℕ := Nat.find hex
    obtain ⟨hm₀_lt, hm₀_not⟩ := Nat.find_spec hex
    have hprev : ∀ r (hr : r < m₀), ∃ i : Fin N, u ⟨r, Nat.lt_trans hr hm₀_lt⟩ = Sum.inr i := by
      intro r hr
      by_contra hnot; push Not at hnot
      exact Nat.find_min hex hr ⟨Nat.lt_trans hr hm₀_lt, hnot⟩
    choose w₀ hw₀ using fun k : Fin m₀ ↦ hprev k.val k.isLt
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, u ⟨m₀, hm₀_lt⟩ = Sum.inl i₀ := by
      rcases h : u ⟨m₀, hm₀_lt⟩ with i | i
      · exact ⟨i, rfl⟩
      · exact False.elim (hm₀_not i h)
    refine Or.inl fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hy₂
    have hmem_cyl : ∀ x : Set.Ico (0 : ℝ) 1,
        x ∈ dynamicalCylinder (Dynamics.restrictIcoMap T) (refinedAtom b) n u →
          x.val ∈ openCylinder T b m₀ w₀ ∧ (T^[m₀]) x.val = b i₀.castSucc := fun x hx ↦ by
      refine ⟨mem_openCylinder_iff.mpr ⟨x.property, fun k ↦ ?_⟩, ?_⟩
      · have hxk := mem_dynamicalCylinder_iff.mp hx ⟨k.val, Nat.lt_trans k.isLt hm₀_lt⟩
        rwa [hw₀ k, refinedAtom_inr, mem_preimage,
          coe_iterate_restrictIcoMap_of_mapsTo hd.mapsTo_Ico k.val x] at hxk
      · have hxm := mem_dynamicalCylinder_iff.mp hx ⟨m₀, hm₀_lt⟩
        rwa [hi₀, refinedAtom_inl, mem_preimage, mem_singleton_iff,
          coe_iterate_restrictIcoMap_of_mapsTo hd.mapsTo_Ico m₀ x] at hxm
    obtain ⟨hc₁, heq₁⟩ := hmem_cyl x₁ hx₁
    obtain ⟨hc₂, heq₂⟩ := hmem_cyl x₂ hx₂
    exact hd.injOn_iterate_openCylinder m₀ w₀ hc₁ hc₂ (heq₁.trans heq₂.symm)

/-- Any upper bound $r \ge 0$ on the diameters of all rank-$n$ open monotonicity cylinders bounds
the diameters of all rank-$n$ dynamical cylinders of `refinedAtom b`. -/
lemma diam_dynamicalCylinder_refinedAtom_le (hd : IsPiecewiseMonotoneWith T b) {n : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hdiam : ∀ w : Fin n → Fin N, Metric.diam (openCylinder T b n w) ≤ r)
    (u : Fin n → Fin N ⊕ Fin N) :
    Metric.diam (dynamicalCylinder (Dynamics.restrictIcoMap T) (refinedAtom b) n u) ≤ r := by
  have hiso : Isometry (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) := fun _ _ ↦ rfl
  rw [← hiso.diam_image]
  rcases hd.subsingleton_or_subset_openCylinder_dynamicalCylinder_refinedAtom n u with
    hsub | ⟨w, hw⟩
  · refine Metric.diam_le_of_forall_dist_le hr fun a ha c hc ↦ ?_
    rw [hsub ha hc, dist_self]; exact hr
  · have hbdd : Bornology.IsBounded (openCylinder T b n w) :=
      (Metric.isBounded_Ico 0 1).subset (openCylinder_subset_Ico T b n w)
    exact (Metric.diam_mono hw hbdd).trans (hdiam w)

/-- Under topological exactness of $T$ on $[0, 1)$, for every $\varepsilon > 0$ there exists
$N_0 \in \mathbb{N}$ such that every rank-$n$ ($n \ge N_0$) open monotonicity cylinder has diameter
strictly less than $\varepsilon$. -/
theorem exists_openCylinder_diam_lt_of_isTopologicallyExactOn (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Ico 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ w : Fin n → Fin N, Metric.diam (openCylinder T b n w) < ε := by
  have hsurj : Ico (0 : ℝ) 1 ⊆ T '' Ico (0 : ℝ) 1 := by
    obtain ⟨m₁, hm₁⟩ := (isTopologicallyExactOn_iff.mp hex) (Ioo 0 (1 / 2)) ⟨Ioo 0 (1 / 2),
      isOpen_Ioo, inter_eq_left.mpr fun x hx ↦ ⟨hx.1.le, hx.2.trans (by norm_num)⟩⟩
      ⟨1 / 4, by norm_num⟩
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁_pos
    · have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
        simpa using hm₁ (by norm_num : (3 / 4 : ℝ) ∈ Ico 0 1)
      linarith [h34.2]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_pos.ne'
      rw [Function.iterate_succ', image_comp] at hm₁
      exact hm₁.trans (image_mono (((hd.mapsTo_Ico.iterate k).mono
        (fun x (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) ↦ ⟨hx.1.le, hx.2.trans (by norm_num)⟩)
        Subset.rfl).image_subset))
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (4 / ε)
  let K : ℕ := max M 2
  have hK_real : (0 : ℝ) < K := by positivity
  have hstep_len : 1 / (K : ℝ) < ε / 4 := by
    have hgt : 4 / ε < (K : ℝ) := hM_gt.trans_le (by exact_mod_cast le_max_left M 2)
    rw [div_lt_iff₀ hε] at hgt; rw [div_lt_iff₀ hK_real]; linarith
  let U : Fin K → Set ℝ := fun j ↦ Ioo ((j.val : ℝ) / K) (((j.val : ℝ) + 1) / K)
  have hU_sub : ∀ j : Fin K, U j ⊆ Ico (0 : ℝ) 1 := fun j x hx ↦
    ⟨le_trans (div_nonneg j.val.cast_nonneg hK_real.le) hx.1.le,
      lt_of_lt_of_le hx.2 ((div_le_one hK_real).mpr (by exact_mod_cast j.isLt))⟩
  have hU_ev : ∀ j : Fin K, ∃ n₀ : ℕ, ∀ n ≥ n₀, Ico (0 : ℝ) 1 ⊆ (T^[n]) '' U j :=
    fun j ↦ hex.eventually_subset_image_iterate hsurj
      ⟨U j, isOpen_Ioo, inter_eq_left.mpr (hU_sub j)⟩
      ⟨((j.val : ℝ) + 1 / 2) / K, div_lt_div_of_pos_right (by linarith) hK_real,
        div_lt_div_of_pos_right (by linarith) hK_real⟩
  choose n_j hn_j using hU_ev
  let N₀ : ℕ := Finset.univ.sup n_j + 1
  refine ⟨N₀, fun n hn w ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) hn
  refine Metric.diam_le_of_forall_dist_le (half_pos hε).le fun x₁ hx₁ x₂ hx₂ ↦ ?_
  by_contra hdist; push Not at hdist
  have ha_lt_b : min x₁ x₂ + ε / 2 < max x₁ x₂ := by
    rw [Real.dist_eq] at hdist
    rcases le_total x₁ x₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; rw [abs_of_nonpos (by linarith)] at hdist; linarith
    · rw [min_eq_right hle, max_eq_left hle]; rw [abs_of_nonneg (by linarith)] at hdist; linarith
  have hmin_mem : min x₁ x₂ ∈ openCylinder T b n w := by
    rcases le_total x₁ x₂ with hle | hle <;> [simpa [min_eq_left hle]; simpa [min_eq_right hle]]
  have hmax_mem : max x₁ x₂ ∈ openCylinder T b n w := by
    rcases le_total x₁ x₂ with hle | hle <;> [simpa [max_eq_right hle]; simpa [max_eq_left hle]]
  let j₀ : ℕ := ⌊(K : ℝ) * min x₁ x₂⌋₊ + 1
  have hfl_le : (⌊(K : ℝ) * min x₁ x₂⌋₊ : ℝ) ≤ (K : ℝ) * min x₁ x₂ :=
    Nat.floor_le (mul_nonneg hK_real.le (openCylinder_subset_Ico T b n w hmin_mem).1)
  have hhi : ((j₀ : ℝ) + 1) / K < max x₁ x₂ := by
    have h1 : (j₀ : ℝ) / K ≤ min x₁ x₂ + 1 / K := by
      dsimp [j₀]; push_cast; rw [add_div]
      exact add_le_add_left ((div_le_iff₀' hK_real).mpr hfl_le) _
    rw [add_div]; linarith
  have hj₀_lt : j₀ < K := by
    have : j₀ + 1 < K := by
      exact_mod_cast (div_lt_one hK_real).mp
        (hhi.trans (openCylinder_subset_Ico T b n w hmax_mem).2)
    omega
  have hU_in_cyl : U ⟨j₀, hj₀_lt⟩ ⊆ openCylinder T b n w := fun z hz ↦ by
    have hlo : min x₁ x₂ < (j₀ : ℝ) / K :=
      (lt_div_iff₀' hK_real).mpr (by dsimp [j₀]; push_cast; exact Nat.lt_floor_add_one _)
    exact (hd.convex_openCylinder n w).ordConnected.out hmin_mem hmax_mem
      ⟨(hlo.trans hz.1).le, (hz.2.trans hhi).le⟩
  have hn_ge : n_j ⟨j₀, hj₀_lt⟩ ≤ n :=
    (Finset.le_sup (f := n_j) (Finset.mem_univ ⟨j₀, hj₀_lt⟩)).trans (by omega)
  obtain ⟨y₀, hy₀_cyl, hy₀_eq⟩ :=
    ((hn_j ⟨j₀, hj₀_lt⟩ n hn_ge).trans (image_mono hU_in_cyl)) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hd.isOpen_openCylinder hn_pos w) y₀ hy₀_cyl
  have hy_left : y₀ - δ / 2 ∈ openCylinder T b n w := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show y₀ - δ / 2 - y₀ = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have hy_right : y₀ + δ / 2 ∈ openCylinder T b n w := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  rcases hd.strictMonoOn_or_strictAntiOn_iterate_openCylinder n w with hinc | hdec
  · have hlt : (T^[n]) (y₀ - δ / 2) < 0 := hy₀_eq ▸ hinc hy_left hy₀_cyl (by linarith)
    linarith [((hd.mapsTo_Ico.iterate n) (openCylinder_subset_Ico T b n w hy_left)).1]
  · have hlt : (T^[n]) (y₀ + δ / 2) < 0 := hy₀_eq ▸ hdec hy₀_cyl hy_right (by linarith)
    linarith [((hd.mapsTo_Ico.iterate n) (openCylinder_subset_Ico T b n w hy_right)).1]

/-- Under topological exactness on $[0, 1)$, the maximal diameter of rank-$n$ open monotonicity
cylinders tends to $0$ as $n \to \infty$. -/
theorem tendsto_diam_openCylinder_of_isTopologicallyExactOn (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Ico 0 1)) :
    Tendsto (fun n : ℕ ↦ ⨆ w : Fin n → Fin N, Metric.diam (openCylinder T b n w))
      atTop (nhds 0) := by
  have : Nonempty (Fin N) := ⟨⟨0, hd.numBranches_pos⟩⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := hd.exists_openCylinder_diam_lt_of_isTopologicallyExactOn hex (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ⨆ w : Fin n → Fin N, Metric.diam (openCylinder T b n w) :=
    Real.iSup_nonneg fun _ ↦ Metric.diam_nonneg
  have hle : (⨆ w : Fin n → Fin N, Metric.diam (openCylinder T b n w)) ≤ ε / 2 :=
    ciSup_le fun w ↦ (hN₀ n hn w).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- Under topological exactness on $[0, 1)$, the one-sided dynamical $\sigma$-algebra generated by
`refinedAtom b` under `restrictIcoMap T` coincides with the Borel $\sigma$-algebra on
`Set.Ico (0 : ℝ) 1`. -/
theorem dynamicalSigmaAlgebra_refinedAtom_eq_of_isTopologicallyExactOn
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Ico 0 1)) :
    dynamicalSigmaAlgebra (Dynamics.restrictIcoMap T) (refinedAtom b) =
      (inferInstance : MeasurableSpace (Set.Ico (0 : ℝ) 1)) := by
  let _ : BoundedSpace (Set.Ico (0 : ℝ) 1) := boundedSpace_Ico_zero_one
  refine dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt hd.measurable_restrictIcoMap
    hd.isMeasurablePartition_refinedAtom fun r hr ↦ ?_
  obtain ⟨N₀, hN₀⟩ := hd.exists_openCylinder_diam_lt_of_isTopologicallyExactOn hex (half_pos hr)
  exact ⟨N₀, fun u ↦ lt_of_le_of_lt
    (hd.diam_dynamicalCylinder_refinedAtom_le (half_pos hr).le (fun w ↦ (hN₀ N₀ le_rfl w).le) u)
    (half_lt_self hr)⟩

/-- Under exactness on $[0, 1)$, `refinedAtom b` is generating for `(restrictIcoMap T, ν)`. -/
theorem isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Ico 0 1))
    (ν : Measure (Set.Ico (0 : ℝ) 1)) :
    IsGeneratingPartition (Dynamics.restrictIcoMap T) ν (refinedAtom b) :=
  isGeneratingPartition_of_dynamicalSigmaAlgebra_eq hd.isMeasurablePartition_refinedAtom
    (hd.dynamicalSigmaAlgebra_refinedAtom_eq_of_isTopologicallyExactOn hex)
end IsPiecewiseMonotoneWith
/-- Uniform expansion predicate on $[0, 1)$ with expansion rate $\gamma > 1$: $T$ is piecewise
strictly monotone with respect to `b` and satisfies $|T(x) - T(y)| \ge \gamma |x - y|$ on every
open monotonicity branch `openBranch b i`. -/
def IsUniformlyExpandingWith (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (γ : ℝ) : Prop :=
  IsPiecewiseMonotoneWith T b ∧ 1 < γ ∧
    ∀ i : Fin N, ∀ x ∈ openBranch b i, ∀ y ∈ openBranch b i, γ * |x - y| ≤ |T x - T y|

lemma isUniformlyExpandingWith_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (γ : ℝ) :
    IsUniformlyExpandingWith T b γ =
      (IsPiecewiseMonotoneWith T b ∧ 1 < γ ∧
        ∀ i : Fin N, ∀ x ∈ openBranch b i, ∀ y ∈ openBranch b i, γ * |x - y| ≤ |T x - T y|) := rfl

@[simp, grind =] lemma isUniformlyExpandingWith_iff {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    {γ : ℝ} : IsUniformlyExpandingWith T b γ ↔ IsPiecewiseMonotoneWith T b ∧ 1 < γ ∧
      ∀ i : Fin N, ∀ x ∈ openBranch b i, ∀ y ∈ openBranch b i, γ * |x - y| ≤ |T x - T y| := .rfl
namespace IsUniformlyExpandingWith
variable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {γ : ℝ}
protected lemma isPiecewiseMonotoneWith (hexp : IsUniformlyExpandingWith T b γ) :
    IsPiecewiseMonotoneWith T b := hexp.1

lemma one_lt_rate (hexp : IsUniformlyExpandingWith T b γ) : 1 < γ := hexp.2.1

lemma rate_pos (hexp : IsUniformlyExpandingWith T b γ) : 0 < γ := zero_lt_one.trans hexp.one_lt_rate

lemma mul_abs_sub_le (hexp : IsUniformlyExpandingWith T b γ) (i : Fin N) {x y : ℝ}
    (hx : x ∈ openBranch b i) (hy : y ∈ openBranch b i) : γ * |x - y| ≤ |T x - T y| :=
  hexp.2.2 i x hx y hy

/-- Iterated expansion $\gamma^n |x - y| \le |T^n(x) - T^n(y)|$ on every rank-$n$ open cylinder. -/
lemma pow_mul_abs_sub_le_iterate (hexp : IsUniformlyExpandingWith T b γ) (n : ℕ)
    (w : Fin n → Fin N) {x y : ℝ} (hx : x ∈ openCylinder T b n w) (hy : y ∈ openCylinder T b n w) :
    γ ^ n * |x - y| ≤ |(T^[n]) x - (T^[n]) y| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [openCylinder_succ] at hx hy
    calc γ ^ (m + 1) * |x - y| = γ * (γ ^ m * |x - y|) := by rw [pow_succ']; ring
      _ ≤ γ * |(T^[m]) x - (T^[m]) y| :=
          mul_le_mul_of_nonneg_left (ih (fun k ↦ w k.castSucc) hx.1 hy.1) hexp.rate_pos.le
      _ ≤ |(T^[m + 1]) x - (T^[m + 1]) y| := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hexp.mul_abs_sub_le (w (Fin.last m)) hx.2 hy.2

/-- Geometric cylinder diameter bound $\mathrm{diam}(C_n(T, b, w)) \le (1 / \gamma)^n$. -/
theorem diam_openCylinder_le (hexp : IsUniformlyExpandingWith T b γ) (n : ℕ) (w : Fin n → Fin N) :
    Metric.diam (openCylinder T b n w) ≤ (1 / γ) ^ n := by
  have hγ : 0 < γ := hexp.rate_pos
  refine Metric.diam_le_of_forall_dist_le (pow_nonneg (div_nonneg zero_le_one hγ.le) n)
    fun x hx y hy ↦ ?_
  have hdist := hexp.pow_mul_abs_sub_le_iterate n w hx hy
  have hm := hexp.isPiecewiseMonotoneWith.mapsTo_Ico.iterate n
  have hIx := hm (openCylinder_subset_Ico T b n w hx)
  have hIy := hm (openCylinder_subset_Ico T b n w hy)
  have habs_le1 : |(T^[n]) x - (T^[n]) y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hIx.1, hIy.2], by linarith [hIx.2, hIy.1]⟩
  rw [Real.dist_eq, one_div_pow]; exact (le_div_iff₀' (pow_pos hγ n)).mpr (by linarith)

/-- Under uniform expansion at rate $\gamma > 1$, the one-sided dynamical $\sigma$-algebra of
`refinedAtom b` under `restrictIcoMap T` coincides with the Borel $\sigma$-algebra on
`Set.Ico (0 : ℝ) 1`. -/
theorem dynamicalSigmaAlgebra_refinedAtom_eq (hexp : IsUniformlyExpandingWith T b γ) :
    dynamicalSigmaAlgebra (Dynamics.restrictIcoMap T) (refinedAtom b) =
      (inferInstance : MeasurableSpace (Set.Ico (0 : ℝ) 1)) := by
  let _ : BoundedSpace (Set.Ico (0 : ℝ) 1) := boundedSpace_Ico_zero_one
  have hγ : 0 < γ := hexp.rate_pos
  have h1γ : 0 ≤ 1 / γ := div_nonneg zero_le_one hγ.le
  refine dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt
    hexp.isPiecewiseMonotoneWith.measurable_restrictIcoMap
    hexp.isPiecewiseMonotoneWith.isMeasurablePartition_refinedAtom fun r hr ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 / γ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1γ ((div_lt_one hγ).mpr hexp.one_lt_rate)
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hr)).exists
  exact ⟨n, fun u ↦ lt_of_le_of_lt
    (hexp.isPiecewiseMonotoneWith.diam_dynamicalCylinder_refinedAtom_le (pow_nonneg h1γ n)
      (hexp.diam_openCylinder_le n) u) hn⟩

/-- Under uniform expansion, `refinedAtom b` is generating for `(restrictIcoMap T, ν)`. -/
theorem isGeneratingPartition_refinedAtom (hexp : IsUniformlyExpandingWith T b γ)
    (ν : Measure (Set.Ico (0 : ℝ) 1)) :
    IsGeneratingPartition (Dynamics.restrictIcoMap T) ν (refinedAtom b) :=
  isGeneratingPartition_of_dynamicalSigmaAlgebra_eq
    hexp.isPiecewiseMonotoneWith.isMeasurablePartition_refinedAtom
    hexp.dynamicalSigmaAlgebra_refinedAtom_eq

/-- Every $\alpha$-Hölder observable ($\alpha > 0$) on $[0, 1)$ has $p$-summable cylinder variation
($p > 0$) under a uniformly expanding piecewise monotone map. -/
theorem hasPSummableCylinderVariation_of_holderOnWith (hexp : IsUniformlyExpandingWith T b γ)
    {C α : ℝ≥0} {φ : ℝ → ℝ} (hφ : HolderOnWith C α φ (Ico 0 1)) (hα : 0 < α) {p : ℝ} (hp : 0 < p) :
    HasPSummableCylinderVariation p T b φ :=
  hφ.hasPSummableCylinderVariation_of_diam_le hα zero_le_one
    (div_nonneg zero_le_one hexp.rate_pos.le) ((div_lt_one hexp.rate_pos).mpr hexp.one_lt_rate)
    (fun n w ↦ by simpa only [one_mul] using hexp.diam_openCylinder_le n w) hp

/-- Every $\alpha$-Hölder observable ($\alpha > 0$) has summable cylinder variation. -/
theorem hasSummableCylinderVariation_of_holderOnWith (hexp : IsUniformlyExpandingWith T b γ)
    {C α : ℝ≥0} {φ : ℝ → ℝ} (hφ : HolderOnWith C α φ (Ico 0 1)) (hα : 0 < α) :
    HasSummableCylinderVariation T b φ :=
  hasPSummableCylinderVariation_one_iff.mp
    (hexp.hasPSummableCylinderVariation_of_holderOnWith hφ hα zero_lt_one)
end IsUniformlyExpandingWith
end OpenCylinderGeometryAndGeneration

section BetaTransformationInstance
open Function MeasureTheory Set
open scoped NNReal
/-- Breakpoint tuple $b(\beta) = (0, 1 / \beta, \dots, (\lceil \beta \rceil - 1) / \beta, 1)$
associated with the Rényi–Parry $\beta$-transformation `betaMap β`. -/
noncomputable def betaBreakpoint (β : ℝ) : Fin (Nat.ceil β + 1) → ℝ :=
  fun j ↦ if j.val < Nat.ceil β then (j.val : ℝ) / β else 1

lemma betaBreakpoint_def (β : ℝ) :
    betaBreakpoint β = fun j : Fin (Nat.ceil β + 1) ↦
      if j.val < Nat.ceil β then (j.val : ℝ) / β else 1 := rfl

@[simp, grind =] lemma betaBreakpoint_apply (β : ℝ) (j : Fin (Nat.ceil β + 1)) :
    betaBreakpoint β j = if j.val < Nat.ceil β then (j.val : ℝ) / β else 1 := rfl

/-- For $\beta > 0$, the $i$-th half-open branch atom `branchAtom (betaBreakpoint β) i` coincides
with `betaBranch β i.1`. -/
lemma branchAtom_betaBreakpoint {β : ℝ} (hβ : 0 < β) (i : Fin (Nat.ceil β)) :
    branchAtom (betaBreakpoint β) i = betaBranch β i.val := by
  rw [branchAtom_def, betaBranch_of_pos hβ, betaBreakpoint_apply, betaBreakpoint_apply]
  simp only [Fin.val_castSucc, i.isLt, ↓reduceIte, Fin.val_succ]
  congr 1; by_cases hi1 : i.val + 1 < Nat.ceil β
  · have hlt1 : ((i.val : ℝ) + 1) / β < 1 :=
      (div_lt_one hβ).mpr (by exact_mod_cast Nat.lt_ceil.mp hi1)
    simp [hi1, min_eq_left hlt1.le]
  · have hge1 : 1 ≤ ((i.val : ℝ) + 1) / β :=
      (one_le_div hβ).mpr (by exact_mod_cast Nat.ceil_le.mp (not_lt.mp hi1))
    simp [hi1, min_eq_right hge1]

/-- For every $\beta > 0$, `betaMap β` is piecewise strictly monotone on $[0, 1)$ with respect to
`betaBreakpoint β`. -/
theorem isPiecewiseMonotoneWith_betaMap {β : ℝ} (hβ : 0 < β) :
    IsPiecewiseMonotoneWith (betaMap β) (betaBreakpoint β) := by
  rw [isPiecewiseMonotoneWith_iff]
  refine ⟨Nat.ceil_pos.mpr hβ, by simp [Nat.ceil_pos.mpr hβ], by simp [Fin.last], ?_,
    mapsTo_betaMap_Ico β, fun i ↦ ?_, fun i ↦ ?_⟩
  · intro j₁ j₂ hj
    have hj_val : j₁.val < j₂.val := hj
    have hj₂_le : j₂.val ≤ Nat.ceil β := Nat.lt_succ_iff.mp j₂.isLt
    rw [betaBreakpoint_apply, betaBreakpoint_apply]; split_ifs with h1 h2 h2
    · exact div_lt_div_of_pos_right (by exact_mod_cast hj_val) hβ
    · exact (div_lt_one hβ).mpr (Nat.lt_ceil.mp h1)
    · omega
    · omega
  · exact (continuousOn_betaMap_betaBranch β i.val).mono
      ((openBranch_subset_branchAtom _ i).trans (branchAtom_betaBreakpoint hβ i).subset)
  · exact Or.inl ((strictMonoOn_betaMap_betaBranch hβ i.val).mono
      ((openBranch_subset_branchAtom _ i).trans (branchAtom_betaBreakpoint hβ i).subset))

/-- On `openBranchImage (betaMap β) (betaBreakpoint β) i` ($\beta > 0$), the canonical branch
inverse equals $(x + i) / \beta$. -/
theorem branchInv_betaMap_of_mem {β : ℝ} (hβ : 0 < β) (i : Fin (Nat.ceil β)) {x : ℝ}
    (hx : x ∈ openBranchImage (betaMap β) (betaBreakpoint β) i) :
    branchInv (betaMap β) (betaBreakpoint β) i x = (x + (i.val : ℝ)) / β := by
  obtain ⟨y, hy, rfl⟩ := mem_openBranchImage_iff.mp hx
  rw [(isPiecewiseMonotoneWith_betaMap hβ).branchInv_left_inv i hy, betaMap_eq_on_betaBranch β i.val
    ((branchAtom_betaBreakpoint hβ i).subset (openBranch_subset_branchAtom _ i hy)),
    sub_add_cancel, mul_div_cancel_left₀ y hβ.ne']

/-- For $\beta > 1$, `betaMap β` is uniformly expanding on $[0, 1)$ at rate $\beta$. -/
theorem isUniformlyExpandingWith_betaMap {β : ℝ} (hβ : 1 < β) :
    IsUniformlyExpandingWith (betaMap β) (betaBreakpoint β) β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine isUniformlyExpandingWith_iff.mpr ⟨isPiecewiseMonotoneWith_betaMap hβ0, hβ,
    fun i x hx y hy ↦ ?_⟩
  have hx_br := (branchAtom_betaBreakpoint hβ0 i).subset (openBranch_subset_branchAtom _ i hx)
  have hy_br := (branchAtom_betaBreakpoint hβ0 i).subset (openBranch_subset_branchAtom _ i hy)
  rw [betaMap_eq_on_betaBranch β i.val hx_br, betaMap_eq_on_betaBranch β i.val hy_br,
    show β * x - (i.val : ℝ) - (β * y - (i.val : ℝ)) = β * (x - y) by ring, abs_mul, abs_of_pos hβ0]

/-- For every $\beta > 1$, the dynamical $\sigma$-algebra of `refinedAtom (betaBreakpoint β)`
under `restrictIcoMap (betaMap β)` equals the Borel $\sigma$-algebra on `Set.Ico (0 : ℝ) 1`. -/
theorem dynamicalSigmaAlgebra_betaMap_eq {β : ℝ} (hβ : 1 < β) :
    dynamicalSigmaAlgebra (restrictIcoMap (betaMap β)) (refinedAtom (betaBreakpoint β)) =
      (inferInstance : MeasurableSpace (Set.Ico (0 : ℝ) 1)) :=
  (isUniformlyExpandingWith_betaMap hβ).dynamicalSigmaAlgebra_refinedAtom_eq

/-- For $\beta > 1$ and any Borel measure `ν` on `Set.Ico (0 : ℝ) 1`, `refinedAtom (betaBreakpoint
β)` is a one-sided generating partition for `restrictIcoMap (betaMap β)`. -/
theorem isGeneratingPartition_betaMap {β : ℝ} (hβ : 1 < β) (ν : Measure (Set.Ico (0 : ℝ) 1)) :
    IsGeneratingPartition (restrictIcoMap (betaMap β)) ν (refinedAtom (betaBreakpoint β)) :=
  (isUniformlyExpandingWith_betaMap hβ).isGeneratingPartition_refinedAtom ν

/-- For $\beta > 1$, any $\alpha$-Hölder observable ($\alpha > 0$) on $[0, 1)$ has $p$-summable
cylinder variation ($p > 0$) with respect to `(betaMap β, betaBreakpoint β)`. -/
theorem hasPSummableCylinderVariation_betaMap_of_holderOnWith {β : ℝ} (hβ : 1 < β)
    {C α : ℝ≥0} {φ : ℝ → ℝ} (hφ : HolderOnWith C α φ (Ico 0 1)) (hα : 0 < α) {p : ℝ} (hp : 0 < p) :
    HasPSummableCylinderVariation p (betaMap β) (betaBreakpoint β) φ :=
  (isUniformlyExpandingWith_betaMap hβ).hasPSummableCylinderVariation_of_holderOnWith hφ hα hp

/-- For $\beta > 1$, any $\alpha$-Hölder observable ($\alpha > 0$) on $[0, 1)$ has summable
cylinder variation with respect to `(betaMap β, betaBreakpoint β)`. -/
theorem hasSummableCylinderVariation_betaMap_of_holderOnWith {β : ℝ} (hβ : 1 < β)
    {C α : ℝ≥0} {φ : ℝ → ℝ} (hφ : HolderOnWith C α φ (Ico 0 1)) (hα : 0 < α) :
    HasSummableCylinderVariation (betaMap β) (betaBreakpoint β) φ :=
  (isUniformlyExpandingWith_betaMap hβ).hasSummableCylinderVariation_of_holderOnWith hφ hα

/-- `id : ℝ → ℝ` is piecewise strictly monotone on $[0, 1)$ with `unitBreakpoint`. -/
lemma isPiecewiseMonotoneWith_id_unitBreakpoint : IsPiecewiseMonotoneWith id unitBreakpoint :=
  isPiecewiseMonotoneWith_iff.mpr ⟨zero_lt_one, unitBreakpoint_zero, unitBreakpoint_one,
    strictMono_unitBreakpoint, mapsTo_id _, fun _ ↦ continuousOn_id, fun _ ↦ Or.inl strictMonoOn_id⟩

/-- `id : ℝ → ℝ` with `unitBreakpoint` fails `IsUniformlyExpandingWith` for every $\gamma$. -/
theorem not_isUniformlyExpandingWith_id_unitBreakpoint (γ : ℝ) :
    ¬ IsUniformlyExpandingWith id unitBreakpoint γ := fun hexp ↦ by
  have hmem : ∀ x : ℝ, 0 < x → x < 1 → x ∈ openBranch unitBreakpoint 0 := fun x hx0 hx1 ↦
    mem_openBranch_iff.mpr ⟨by simpa using hx0, by simpa using hx1⟩
  have h2 := hexp.mul_abs_sub_le 0 (hmem (1 / 4) (by norm_num) (by norm_num))
    (hmem (3 / 4) (by norm_num) (by norm_num))
  simp only [id_eq] at h2; norm_num at h2; linarith [hexp.one_lt_rate]

/-- Non-vacuity witness for `IsPiecewiseMonotoneWith`. -/
lemma exists_isPiecewiseMonotoneWith :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ), IsPiecewiseMonotoneWith T b :=
  ⟨Nat.ceil (2 : ℝ), betaMap 2, betaBreakpoint 2, isPiecewiseMonotoneWith_betaMap zero_lt_two⟩

/-- Joint non-vacuity witness for `IsUniformlyExpandingWith` and $p$-summable cylinder variation. -/
lemma exists_isUniformlyExpandingWith :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (γ : ℝ) (φ : ℝ → ℝ),
      IsUniformlyExpandingWith T b γ ∧ (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧
      HasSummableCylinderVariation T b φ ∧ ∀ p > 0, HasPSummableCylinderVariation p T b φ := by
  have hp : ∀ p : ℝ, 0 < p → HasPSummableCylinderVariation p (betaMap 2) (betaBreakpoint 2) id :=
    fun p hp ↦ hasPSummableCylinderVariation_betaMap_of_holderOnWith one_lt_two
      (LipschitzWith.id.lipschitzOnWith (s := Ico (0 : ℝ) 1)).holderOnWith zero_lt_one hp
  exact ⟨Nat.ceil (2 : ℝ), betaMap 2, betaBreakpoint 2, 2, id,
    isUniformlyExpandingWith_betaMap one_lt_two, ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
      by norm_num⟩, hasPSummableCylinderVariation_one_iff.mp (hp 1 zero_lt_one), hp⟩

/-- Non-tautology witness: a piecewise monotone map failing `IsUniformlyExpandingWith`. -/
lemma exists_not_isUniformlyExpandingWith : ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ),
    IsPiecewiseMonotoneWith T b ∧ ∀ γ : ℝ, ¬ IsUniformlyExpandingWith T b γ :=
  ⟨1, id, unitBreakpoint, isPiecewiseMonotoneWith_id_unitBreakpoint,
    not_isUniformlyExpandingWith_id_unitBreakpoint⟩

/-- Non-tautology witness: a piecewise monotone map failing `HasPSummableCylinderVariation`. -/
lemma exists_isPiecewiseMonotoneWith_and_not_hasPSummableCylinderVariation :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ), IsPiecewiseMonotoneWith T b ∧
      (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧
      ∀ p : ℝ, ¬ HasPSummableCylinderVariation p T b φ :=
  ⟨1, id, unitBreakpoint, id, isPiecewiseMonotoneWith_id_unitBreakpoint,
    ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩,
    not_hasPSummableCylinderVariation_id_unitBreakpoint⟩

/-- Non-tautology witness: a piecewise monotone map failing `HasSummableCylinderVariation`. -/
lemma exists_isPiecewiseMonotoneWith_and_not_hasSummableCylinderVariation :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ), IsPiecewiseMonotoneWith T b ∧
      (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧ ¬ HasSummableCylinderVariation T b φ :=
  ⟨1, id, unitBreakpoint, id, isPiecewiseMonotoneWith_id_unitBreakpoint,
    ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩,
    not_hasSummableCylinderVariation_id_unitBreakpoint⟩
end BetaTransformationInstance

end Dynamics
