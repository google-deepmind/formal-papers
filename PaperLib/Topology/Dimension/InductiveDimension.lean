module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.InductiveDimension.Functions

/-!
# Large Inductive Dimension, Ultranormality, and Disjoint Open Unions

Large inductive dimension $\mathrm{Ind}(X)$, ultranormality, separation and Galois criteria for
small and large inductive dimensions, $T_1$ comparison, and invariance under disjoint open unions
and products with nonempty discrete spaces.

## Main declarations

- `UltranormalSpace`, `HasLargeInductiveDimensionLT`, `HasLargeInductiveDimensionLE`,
  `largeInductiveDimension`, `hasLargeInductiveDimensionLT_succ_iff`,
  `hasSmallInductiveDimensionLT_succ_iff`, `hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace`.
- `largeInductiveDimension_le_iff`, `Topology.IsClosedEmbedding.largeInductiveDimension_le`,
  `Pi.instZeroDimensionalSpace`, `smallInductiveDimension_le_largeInductiveDimension`,
  `sigmaFrontierHomeomorph`, `smallInductiveDimension_sigma`, `largeInductiveDimension_sigma`,
  `coveringDim_sigma`, `prodDiscreteHomeomorphSigma`, `coveringDim_prod_discrete`.

## References

* Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
  continua*, arXiv:2403.15595 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Order Set Filter Topology TopologicalSpace

/-- A topological space $X$ is ultranormal if disjoint closed subsets $A, B \subseteq X$ are
separated by a clopen subset $V \subseteq X$ with $A \subseteq V$ and $\mathrm{Disjoint}\,V\,B$. -/
class UltranormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Disjoint closed subsets of $X$ can be separated by a clopen subset. -/
  exists_isClopen_of_disjoint :
    ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
      ∃ V : Set X, IsClopen V ∧ A ⊆ V ∧ Disjoint V B

section UltranormalAndLargeInductiveDefs

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise clopen-neighborhood characterization of `ZeroDimensionalSpace`. -/
theorem zeroDimensionalSpace_iff_forall_isOpen :
    ZeroDimensionalSpace X ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U where
  mp _ _ _ hU hx := exists_isClopen_mem_of_isOpen hU hx
  mpr h := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr <|
    isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen) fun x U hxU hU ↦
      let ⟨V, hVc, hxV, hVU⟩ := h x U hU hxU; ⟨V, hVc, hxV, hVU⟩

/-- Equivalence characterization of `UltranormalSpace`. -/
@[grind =] theorem ultranormalSpace_iff :
    UltranormalSpace X ↔ ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
      ∃ V : Set X, IsClopen V ∧ A ⊆ V ∧ Disjoint V B :=
  ⟨fun h ↦ h.exists_isClopen_of_disjoint, fun h ↦ ⟨h⟩⟩

namespace UltranormalSpace

/-- Every ultranormal topological space is normal. -/
instance (priority := 100) toNormalSpace [UltranormalSpace X] : NormalSpace X where
  normal _ _ hA hB hAB :=
    let ⟨V, hVc, hAV, hVB⟩ := UltranormalSpace.exists_isClopen_of_disjoint hA hB hAB
    ⟨V, Vᶜ, hVc.isOpen, hVc.compl.isOpen, hAV, hVB.subset_compl_left, disjoint_compl_right⟩

/-- Every discrete topological space is ultranormal. -/
instance instOfDiscreteTopology [DiscreteTopology X] : UltranormalSpace X where
  exists_isClopen_of_disjoint A _ _ _ hAB := ⟨A, isClopen_discrete A, Subset.rfl, hAB⟩

end UltranormalSpace

/-- No nontrivial preconnected $T_1$ space is ultranormal. -/
theorem not_ultranormalSpace_of_preconnectedSpace [PreconnectedSpace X] [T1Space X]
    [Nontrivial X] : ¬ UltranormalSpace X := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨V, hVc, hxV, hVy⟩ := h.exists_isClopen_of_disjoint isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr hxy)
  rcases isClopen_iff.mp hVc with rfl | rfl
  · exact hxV rfl
  · exact Set.disjoint_right.mp hVy rfl (mem_univ y)

/-- Positive `[Nontrivial]` witness: discrete $\mathbb{Z}$ is ultranormal. -/
theorem ultranormalSpace_int : UltranormalSpace ℤ := inferInstance

/-- Positive `[Nontrivial]` witness: `Bool` is ultranormal. -/
theorem ultranormalSpace_bool : UltranormalSpace Bool := inferInstance

/-- Negative `[Nontrivial]` witness: $\mathbb{R}$ is not ultranormal. -/
theorem not_ultranormalSpace_real : ¬ UltranormalSpace ℝ :=
  not_ultranormalSpace_of_preconnectedSpace

/-- Pointwise open-neighborhood frontier characterization of `HasSmallInductiveDimensionLT`. -/
theorem hasSmallInductiveDimensionLT_succ_iff {n : ℕ} :
    HasSmallInductiveDimensionLT X (n + 1) ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ HasSmallInductiveDimensionLT (frontier V) n where
  mp
    | .succ _ _ hs hf, _, _, hU, hxU =>
      let ⟨V, hVs, hxV, hVU⟩ := hs.mem_nhds_iff.mp (hU.mem_nhds hxU)
      ⟨V, hs.isOpen hVs, hxV, hVU, hf V hVs⟩
  mpr h := .succ n {V : Set X | IsOpen V ∧ HasSmallInductiveDimensionLT (frontier V) n}
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.1) fun x U hxU hU ↦
      let ⟨V, hVo, hxV, hVU, hVf⟩ := h x U hU hxU; ⟨V, ⟨hVo, hVf⟩, hxV, hVU⟩)
    fun _ hV ↦ hV.2

/-- Large inductive dimension strictly less than $m$ ($\mathrm{Ind}_{< m}(X)$): empty spaces satisfy
`HasLargeInductiveDimensionLT X 0`, and `HasLargeInductiveDimensionLT X (n + 1)` holds when disjoint
closed sets $A, B \subseteq X$ are separated by open $V \supseteq A$ with
$\mathrm{Disjoint}\,(\overline{V})\,B$ and `HasLargeInductiveDimensionLT (frontier V) n`. -/
class inductive HasLargeInductiveDimensionLT.{u} :
    ∀ (X : Type u) [TopologicalSpace X], ℕ → Prop where
  /-- Empty spaces have large inductive dimension strictly less than $0$. -/
  | zero {X : Type u} [TopologicalSpace X] [IsEmpty X] : HasLargeInductiveDimensionLT X 0
  /-- Inductive step separating disjoint closed sets by an open set with bounded frontier. -/
  | succ {X : Type u} [TopologicalSpace X] (n : ℕ)
      (V : ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B → Set X)
      (hV : ∀ ⦃A B : Set X⦄ (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B),
        IsOpen (V hA hB hAB) ∧ A ⊆ V hA hB hAB ∧ Disjoint (closure (V hA hB hAB)) B)
      (hf : ∀ ⦃A B : Set X⦄ (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B),
        HasLargeInductiveDimensionLT (frontier (V hA hB hAB)) n) :
      HasLargeInductiveDimensionLT X (n + 1)

variable (X) in
/-- $X$ has large inductive dimension at most $n$ if `HasLargeInductiveDimensionLT X (n + 1)`. -/
abbrev HasLargeInductiveDimensionLE (n : ℕ) : Prop := HasLargeInductiveDimensionLT X (n + 1)

variable (X) in
/-- The large inductive dimension $\mathrm{Ind}(X) \in \mathrm{WithBot}\,\mathbb{N}_\infty$. -/
noncomputable def largeInductiveDimension : WithBot ℕ∞ :=
  sInf {n : WithBot ℕ∞ | ∀ i : ℕ, n < i → HasLargeInductiveDimensionLT X i}

variable (X) in
/-- Definitional formula for `largeInductiveDimension`. -/
theorem largeInductiveDimension_def :
    largeInductiveDimension X =
      sInf {n : WithBot ℕ∞ | ∀ i : ℕ, n < i → HasLargeInductiveDimensionLT X i} := rfl

/-- `HasLargeInductiveDimensionLT X 0` holds if and only if $X$ is empty. -/
@[simp, grind =] theorem hasLargeInductiveDimensionLT_zero_iff :
    HasLargeInductiveDimensionLT X 0 ↔ IsEmpty X :=
  ⟨fun h ↦ by cases h; assumption, fun _ ↦ .zero⟩

/-- Disjoint-closed separation characterization of `HasLargeInductiveDimensionLT X (n + 1)`. -/
theorem hasLargeInductiveDimensionLT_succ_iff {n : ℕ} :
    HasLargeInductiveDimensionLT X (n + 1) ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ Disjoint (closure V) B ∧
          HasLargeInductiveDimensionLT (frontier V) n where
  mp
    | .succ _ V hV hf, _, _, hA, hB, hAB =>
      ⟨V hA hB hAB, (hV hA hB hAB).1, (hV hA hB hAB).2.1, (hV hA hB hAB).2.2, hf hA hB hAB⟩
  mpr h := by
    choose V hVo hAV hcl hf using
      fun (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) ↦ h hA hB hAB
    exact .succ n V (fun _ _ hA hB hAB ↦ ⟨hVo _ _ hA hB hAB, hAV _ _ hA hB hAB, hcl _ _ hA hB hAB⟩)
      fun _ _ hA hB hAB ↦ hf _ _ hA hB hAB

/-- `HasLargeInductiveDimensionLT X 1` holds if and only if $X$ is ultranormal. -/
theorem hasLargeInductiveDimensionLT_one_iff_ultranormalSpace :
    HasLargeInductiveDimensionLT X 1 ↔ UltranormalSpace X := by
  rw [hasLargeInductiveDimensionLT_succ_iff, ultranormalSpace_iff]
  refine ⟨fun h A B hA hB hAB ↦ ?_, fun h A B hA hB hAB ↦ ?_⟩
  · obtain ⟨V, hVo, hAV, hclB, hfV⟩ := h hA hB hAB
    have hVc : IsClosed V := by
      rw [← closure_subset_iff_isClosed, ← sdiff_eq_empty, ← hVo.frontier_eq, ← isEmpty_coe_sort]
      exact hasLargeInductiveDimensionLT_zero_iff.mp hfV
    exact ⟨V, ⟨hVc, hVo⟩, hAV, hVc.closure_eq ▸ hclB⟩
  · obtain ⟨V, hVc, hAV, hVB⟩ := h hA hB hAB
    exact ⟨V, hVc.isOpen, hAV, hVc.isClosed.closure_eq.symm ▸ hVB,
      hVc.frontier_eq ▸ HasLargeInductiveDimensionLT.zero⟩

/-- `HasLargeInductiveDimensionLE X 0` holds if and only if $X$ is ultranormal. -/
theorem hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace :
    HasLargeInductiveDimensionLE X 0 ↔ UltranormalSpace X :=
  hasLargeInductiveDimensionLT_one_iff_ultranormalSpace

end UltranormalAndLargeInductiveDefs

section SeparationGaloisEmbeddingsAndT1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Point-closed separation characterization of `HasSmallInductiveDimensionLT X (n + 1)`. -/
theorem hasSmallInductiveDimensionLT_succ_iff_isClosed {n : ℕ} :
    HasSmallInductiveDimensionLT X (n + 1) ↔
      ∀ x : X, ∀ F : Set X, IsClosed F → x ∉ F →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Disjoint V F ∧
          HasSmallInductiveDimensionLT (frontier V) n := by
  rw [hasSmallInductiveDimensionLT_succ_iff]
  exact ⟨fun h x F hF hxF ↦ let ⟨V, hVo, hxV, hVF, hfV⟩ := h x Fᶜ hF.isOpen_compl hxF
      ⟨V, hVo, hxV, Set.disjoint_left.mpr hVF, hfV⟩,
    fun h x U hU hxU ↦
      let ⟨V, hVo, hxV, hVU, hfV⟩ := h x Uᶜ hU.isClosed_compl (notMem_compl_iff.mpr hxU)
      ⟨V, hVo, hxV, disjoint_compl_right_iff_subset.mp hVU, hfV⟩⟩

/-- Strong closure characterization of `HasSmallInductiveDimensionLT X (n + 1)` on regular $X$. -/
theorem hasSmallInductiveDimensionLT_succ_iff_closure_subset [RegularSpace X] {n : ℕ} :
    HasSmallInductiveDimensionLT X (n + 1) ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U ∧
          HasSmallInductiveDimensionLT (frontier V) n := by
  rw [hasSmallInductiveDimensionLT_succ_iff]
  refine ⟨fun h x U hU hxU ↦ ?_, fun h x U hU hxU ↦
    let ⟨V, hVo, hxV, hclV, hfV⟩ := h x U hU hxU; ⟨V, hVo, hxV, subset_closure.trans hclV, hfV⟩⟩
  obtain ⟨W, hW_mem, hW_closed, hWU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  obtain ⟨V, hVo, hxV, hVW, hfV⟩ :=
    h x (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr hW_mem)
  exact ⟨V, hVo, hxV, (closure_minimal (hVW.trans interior_subset) hW_closed).trans hWU, hfV⟩

/-- Point-closed closure characterization of `HasSmallInductiveDimensionLT` on regular $X$. -/
theorem hasSmallInductiveDimensionLT_succ_iff_disjoint_closure [RegularSpace X] {n : ℕ} :
    HasSmallInductiveDimensionLT X (n + 1) ↔
      ∀ x : X, ∀ F : Set X, IsClosed F → x ∉ F →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Disjoint (closure V) F ∧
          HasSmallInductiveDimensionLT (frontier V) n := by
  rw [hasSmallInductiveDimensionLT_succ_iff_closure_subset]
  exact ⟨fun h x F hF hxF ↦ let ⟨V, hVo, hxV, hclV, hfV⟩ := h x Fᶜ hF.isOpen_compl hxF
      ⟨V, hVo, hxV, Set.disjoint_left.mpr hclV, hfV⟩,
    fun h x U hU hxU ↦
      let ⟨V, hVo, hxV, hclV, hfV⟩ := h x Uᶜ hU.isClosed_compl (notMem_compl_iff.mpr hxU)
      ⟨V, hVo, hxV, disjoint_compl_right_iff_subset.mp hclV, hfV⟩⟩

/-- Closed-in-open separation characterization of `HasLargeInductiveDimensionLT X (n + 1)`. -/
theorem hasLargeInductiveDimensionLT_succ_iff_subset_isOpen {n : ℕ} :
    HasLargeInductiveDimensionLT X (n + 1) ↔
      ∀ A U : Set X, IsClosed A → IsOpen U → A ⊆ U →
        ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U ∧
          HasLargeInductiveDimensionLT (frontier V) n := by
  rw [hasLargeInductiveDimensionLT_succ_iff]
  exact ⟨fun h A U hA hU hAU ↦
      let ⟨V, hVo, hAV, hclV, hfV⟩ :=
        h hA hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hAU)
      ⟨V, hVo, hAV, disjoint_compl_right_iff_subset.mp hclV, hfV⟩,
    fun h _ _ hA hB hAB ↦
      let ⟨V, hVo, hAV, hclV, hfV⟩ := h _ _ hA hB.isOpen_compl hAB.subset_compl_right
      ⟨V, hVo, hAV, Set.disjoint_left.mpr hclV, hfV⟩⟩

/-- Every space satisfying `HasLargeInductiveDimensionLT X (n + 1)` is normal. -/
theorem HasLargeInductiveDimensionLT.normalSpace {n : ℕ}
    (h : HasLargeInductiveDimensionLT X (n + 1)) : NormalSpace X where
  normal _ _ hA hB hAB :=
    let ⟨V, hVo, hAV, hclB, _⟩ := hasLargeInductiveDimensionLT_succ_iff.mp h hA hB hAB
    ⟨V, (closure V)ᶜ, hVo, isClosed_closure.isOpen_compl, hAV, hclB.subset_compl_left,
      disjoint_compl_right.mono_left subset_closure⟩

namespace HasLargeInductiveDimensionLT

/-- Every empty space satisfies `HasLargeInductiveDimensionLT X n` for all $n \in \mathbb{N}$. -/
instance instOfIsEmpty (n : ℕ) [IsEmpty X] : HasLargeInductiveDimensionLT X n := by
  induction n generalizing X with
  | zero => exact .zero
  | succ _ ih => exact hasLargeInductiveDimensionLT_succ_iff.mpr fun A _ _ _ _ ↦
      ⟨∅, isOpen_empty, Subsingleton.elim A ∅ ▸ Subset.rfl, by simp, ih⟩

end HasLargeInductiveDimensionLT

/-- Monotonicity of `HasLargeInductiveDimensionLT` in the dimension bound. -/
theorem HasLargeInductiveDimensionLT.mono {m n : ℕ} (hmn : m ≤ n)
    (h : HasLargeInductiveDimensionLT X m) : HasLargeInductiveDimensionLT X n := by
  induction n generalizing m X with
  | zero => exact Nat.eq_zero_of_le_zero hmn ▸ h
  | succ _ ih =>
    cases m with
    | zero => have := hasLargeInductiveDimensionLT_zero_iff.mp h; infer_instance
    | succ _ =>
      rw [hasLargeInductiveDimensionLT_succ_iff] at h ⊢
      exact fun _ _ hA hB hAB ↦ let ⟨V, hVo, hAV, hclB, hfV⟩ := h hA hB hAB
        ⟨V, hVo, hAV, hclB, ih (Nat.le_of_succ_le_succ hmn) hfV⟩

/-- Monotonicity of `HasLargeInductiveDimensionLE` in the dimension bound. -/
theorem HasLargeInductiveDimensionLE.mono {m n : ℕ} (hmn : m ≤ n)
    (h : HasLargeInductiveDimensionLE X m) : HasLargeInductiveDimensionLE X n :=
  HasLargeInductiveDimensionLT.mono (Nat.add_le_add_right hmn 1) h

private lemma hasLargeInductiveDimensionLT_of_largeInductiveDimension_lt {n : ℕ}
    (h : largeInductiveDimension X < n) : HasLargeInductiveDimensionLT X n := by
  by_contra hn; exact h.not_ge (le_sInf fun _ ha ↦ not_lt.mp fun hlt ↦ hn (ha n hlt))

/-- For $n \in \mathbb{N}$, $\mathrm{Ind}(X) \le n$ iff `HasLargeInductiveDimensionLE X n` holds. -/
theorem largeInductiveDimension_le_iff {n : ℕ} :
    largeInductiveDimension X ≤ n ↔ HasLargeInductiveDimensionLE X n :=
  ⟨fun h ↦ hasLargeInductiveDimensionLT_of_largeInductiveDimension_lt
      (h.trans_lt (by exact_mod_cast n.lt_add_one)),
    fun h ↦ sInf_le fun _ hm ↦ HasLargeInductiveDimensionLT.mono (by simpa using hm) h⟩

/-- For $n \in \mathbb{N}$, $\mathrm{Ind}(X) < n$ iff `HasLargeInductiveDimensionLT X n` holds. -/
theorem largeInductiveDimension_lt_iff {n : ℕ} :
    largeInductiveDimension X < n ↔ HasLargeInductiveDimensionLT X n :=
  ⟨hasLargeInductiveDimensionLT_of_largeInductiveDimension_lt, fun h ↦ match n with
    | 0 => (show largeInductiveDimension X ≤ ⊥ from
        sInf_le fun _ _ ↦ h.mono (Nat.zero_le _)).trans_lt (by simp)
    | n + 1 => (largeInductiveDimension_le_iff.mpr h).trans_lt (by exact_mod_cast n.lt_add_one)⟩

/-- Exact evaluation `largeInductiveDimension X = n` from upper and negated lower bounds. -/
theorem largeInductiveDimension_eq (n : ℕ) (hle : HasLargeInductiveDimensionLE X n)
    (hlt : ¬ HasLargeInductiveDimensionLT X n) : largeInductiveDimension X = n :=
  (largeInductiveDimension_le_iff.mpr hle).antisymm
    (not_lt.mp (largeInductiveDimension_lt_iff.not.mpr hlt))

/-- The large inductive dimension of $X$ equals $\bot$ if and only if $X$ is empty. -/
@[simp, grind =] theorem largeInductiveDimension_eq_bot :
    largeInductiveDimension X = ⊥ ↔ IsEmpty X := by
  simp_rw [← hasLargeInductiveDimensionLT_zero_iff, ← largeInductiveDimension_lt_iff,
    WithBot.lt_coe_bot.symm, bot_eq_zero', Nat.cast_zero, WithBot.coe_zero]

variable (X) in
/-- The large inductive dimension of an empty space is $\bot$. -/
@[simp, grind =] theorem largeInductiveDimension_of_isEmpty [IsEmpty X] :
    largeInductiveDimension X = ⊥ := largeInductiveDimension_eq_bot.mpr ‹_›

/-- $\mathrm{Ind}(X) \le 0$ if and only if $X$ is ultranormal. -/
theorem largeInductiveDimension_le_zero_iff_ultranormalSpace :
    largeInductiveDimension X ≤ 0 ↔ UltranormalSpace X := by
  simpa using (largeInductiveDimension_le_iff (X := X) (n := 0)).trans
    hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace

/-- $\mathrm{ind}(X) \le 0$ if and only if $X$ is zero-dimensional. -/
theorem smallInductiveDimension_le_zero_iff_zeroDimensionalSpace :
    smallInductiveDimension X ≤ 0 ↔ ZeroDimensionalSpace X := by
  simpa using (smallInductiveDimension_le_iff (X := X) (n := 0)).trans
    zeroDimensionalSpace_def'.symm

namespace HasLargeInductiveDimensionLE

/-- Every discrete topological space has large inductive dimension at most $0$. -/
instance instZeroOfDiscreteTopology [DiscreteTopology X] : HasLargeInductiveDimensionLE X 0 :=
  hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.mpr inferInstance

end HasLargeInductiveDimensionLE
variable (X) in
/-- Every nonempty discrete topological space has large inductive dimension $0$. -/
@[simp, grind =] theorem largeInductiveDimension_eq_zero_of_discreteTopology [Nonempty X]
    [DiscreteTopology X] : largeInductiveDimension X = 0 :=
  largeInductiveDimension_eq 0 inferInstance
    (hasLargeInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X))

variable (X) in
/-- Every nonempty discrete topological space has small inductive dimension $0$. -/
@[simp, grind =] theorem smallInductiveDimension_eq_zero_of_discreteTopology [Nonempty X]
    [DiscreteTopology X] : smallInductiveDimension X = 0 :=
  smallInductiveDimension_eq 0 (inferInstance : ZeroDimensionalSpace X)
    (hasSmallInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X))

/-- Positive `[Nontrivial]` witness: $\mathbb{Z}$ satisfies `HasLargeInductiveDimensionLE ℤ 0`. -/
theorem hasLargeInductiveDimensionLE_int_zero : HasLargeInductiveDimensionLE ℤ 0 := inferInstance

/-- Negative `[Nontrivial]` witness: $\mathbb{R}$ fails `HasLargeInductiveDimensionLE ℝ 0`. -/
theorem not_hasLargeInductiveDimensionLE_real_zero : ¬ HasLargeInductiveDimensionLE ℝ 0 :=
  hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.not.mpr not_ultranormalSpace_real

private lemma isClosedEmbedding_restrict_mapsTo {f : Y → X} (hf : IsClosedEmbedding f)
    {s : Set Y} {t : Set X} (hs : IsClosed s) (hst : MapsTo f s t) :
    IsClosedEmbedding (hst.restrict f s t) := by
  refine ⟨⟨hf.isInducing.restrict hst, hst.restrict_inj.mpr hf.injective.injOn⟩, ?_⟩
  have hr : range (hst.restrict f s t) = (Subtype.val : t → X) ⁻¹' (f '' s) := by
    ext ⟨x, hx⟩; simp only [mem_range, Subtype.ext_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.val, y.property, hy⟩, fun ⟨y, hys, hyx⟩ ↦ ⟨⟨y, hys⟩, hyx⟩⟩
  exact hr ▸ (hf.isClosed_iff_image_isClosed.mp hs).preimage continuous_subtypeVal

/-- Closed embeddings pull back `HasLargeInductiveDimensionLT`. -/
theorem Topology.IsClosedEmbedding.hasLargeInductiveDimensionLT {f : Y → X}
    (hf : IsClosedEmbedding f) {n : ℕ} (h : HasLargeInductiveDimensionLT X n) :
    HasLargeInductiveDimensionLT Y n := by
  induction n generalizing X Y with
  | zero =>
    have := hasLargeInductiveDimensionLT_zero_iff.mp h
    exact hasLargeInductiveDimensionLT_zero_iff.mpr (Function.isEmpty f)
  | succ _ ih =>
    rw [hasLargeInductiveDimensionLT_succ_iff] at h ⊢; intro A B hA hB hAB
    obtain ⟨V', hV'o, hAV', hclV'B, hfV'⟩ := h (hf.isClosed_iff_image_isClosed.mp hA)
      (hf.isClosed_iff_image_isClosed.mp hB) (Set.disjoint_image_of_injective hf.injective hAB)
    have hcl_sub : closure (f ⁻¹' V') ⊆ f ⁻¹' closure V' :=
      closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hf.continuous)
    exact ⟨f ⁻¹' V', hV'o.preimage hf.continuous, image_subset_iff.mp hAV',
      Set.disjoint_left.mpr fun y hycl hyB ↦
        Set.disjoint_left.mp hclV'B (hcl_sub hycl) ⟨y, hyB, rfl⟩,
      ih (isClosedEmbedding_restrict_mapsTo hf isClosed_frontier
        fun _ hx ↦ hf.continuous.frontier_preimage_subset V' hx) hfV'⟩

/-- Closed embeddings pull back `HasLargeInductiveDimensionLE`. -/
theorem Topology.IsClosedEmbedding.hasLargeInductiveDimensionLE {f : Y → X}
    (hf : IsClosedEmbedding f) {n : ℕ} (h : HasLargeInductiveDimensionLE X n) :
    HasLargeInductiveDimensionLE Y n := hf.hasLargeInductiveDimensionLT h

/-- Closed embeddings do not increase `largeInductiveDimension`. -/
theorem Topology.IsClosedEmbedding.largeInductiveDimension_le {f : Y → X}
    (hf : IsClosedEmbedding f) : largeInductiveDimension Y ≤ largeInductiveDimension X :=
  sInf_le_sInf fun _ hm i hi ↦ hf.hasLargeInductiveDimensionLT (hm i hi)

/-- Closed subsets inherit `HasLargeInductiveDimensionLT`. -/
theorem IsClosed.hasLargeInductiveDimensionLT {s : Set X} (hs : IsClosed s) {n : ℕ}
    (h : HasLargeInductiveDimensionLT X n) : HasLargeInductiveDimensionLT s n :=
  hs.isClosedEmbedding_subtypeVal.hasLargeInductiveDimensionLT h

/-- Closed subsets inherit `HasLargeInductiveDimensionLE`. -/
theorem IsClosed.hasLargeInductiveDimensionLE {s : Set X} (hs : IsClosed s) {n : ℕ}
    (h : HasLargeInductiveDimensionLE X n) : HasLargeInductiveDimensionLE s n :=
  hs.isClosedEmbedding_subtypeVal.hasLargeInductiveDimensionLE h

/-- Closed subsets satisfy $\mathrm{Ind}(s) \le \mathrm{Ind}(X)$. -/
theorem IsClosed.largeInductiveDimension_le {s : Set X} (hs : IsClosed s) :
    largeInductiveDimension s ≤ largeInductiveDimension X :=
  hs.isClosedEmbedding_subtypeVal.largeInductiveDimension_le

/-- Homeomorphic spaces satisfy `HasLargeInductiveDimensionLT` for the same bounds. -/
protected theorem Homeomorph.hasLargeInductiveDimensionLT (e : X ≃ₜ Y) (n : ℕ) :
    HasLargeInductiveDimensionLT X n ↔ HasLargeInductiveDimensionLT Y n :=
  ⟨e.symm.isClosedEmbedding.hasLargeInductiveDimensionLT,
    e.isClosedEmbedding.hasLargeInductiveDimensionLT⟩

/-- Homeomorphic spaces satisfy `HasLargeInductiveDimensionLE` for the same bounds. -/
protected theorem Homeomorph.hasLargeInductiveDimensionLE (e : X ≃ₜ Y) (n : ℕ) :
    HasLargeInductiveDimensionLE X n ↔ HasLargeInductiveDimensionLE Y n :=
  e.hasLargeInductiveDimensionLT (n + 1)

/-- Large inductive dimension is invariant under homeomorphisms. -/
protected theorem Homeomorph.largeInductiveDimension_congr (e : X ≃ₜ Y) :
    largeInductiveDimension X = largeInductiveDimension Y :=
  le_antisymm e.isClosedEmbedding.largeInductiveDimension_le
    e.symm.isClosedEmbedding.largeInductiveDimension_le

/-- Ultranormality pulls back along closed embeddings. -/
theorem Topology.IsClosedEmbedding.ultranormalSpace {f : Y → X} (hf : IsClosedEmbedding f)
    [hX : UltranormalSpace X] : UltranormalSpace Y :=
  hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.mp <|
    hf.hasLargeInductiveDimensionLE (hasLargeInductiveDimensionLE_zero_iff_ultranormalSpace.mpr hX)

/-- Ultranormality is invariant under homeomorphisms. -/
protected theorem Homeomorph.ultranormalSpace (e : X ≃ₜ Y) :
    UltranormalSpace X ↔ UltranormalSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.ultranormalSpace,
    fun _ ↦ e.isClosedEmbedding.ultranormalSpace⟩

namespace Pi

/-- Arbitrary products of zero-dimensional spaces are zero-dimensional. -/
instance instZeroDimensionalSpace {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, ZeroDimensionalSpace (Z i)] : ZeroDimensionalSpace (∀ i, Z i) := by
  refine ZeroDimensionalSpace.of_hasBasis fun f ↦ ⟨Set ι × ∀ i, Set (Z i),
    fun p ↦ p.1.Finite ∧ ∀ i ∈ p.1, IsClopen (p.2 i) ∧ f i ∈ p.2 i,
    fun p ↦ p.1.pi p.2, fun p hp ↦ ?_,
    by rw [nhds_pi]; exact Filter.hasBasis_pi fun i ↦ nhds_basis_isClopen (f i)⟩
  change IsClopen (p.1.pi p.2)
  rw [show p.1.pi p.2 = ⋂ i ∈ p.1, Function.eval i ⁻¹' p.2 i by ext; simp]
  exact ⟨isClosed_biInter fun i hi ↦ (hp.2 i hi).1.isClosed.preimage (continuous_apply i),
    hp.1.isOpen_biInter fun i hi ↦ (hp.2 i hi).1.isOpen.preimage (continuous_apply i)⟩

end Pi

namespace Prod

/-- Binary products of zero-dimensional spaces are zero-dimensional. -/
instance instZeroDimensionalSpace [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] :
    ZeroDimensionalSpace (X × Y) :=
  ZeroDimensionalSpace.of_hasBasis fun p ↦ ⟨Set X × Set Y,
    fun q ↦ (IsClopen q.1 ∧ p.1 ∈ q.1) ∧ (IsClopen q.2 ∧ p.2 ∈ q.2),
    fun q ↦ q.1 ×ˢ q.2, fun _ hq ↦ hq.1.1.prod hq.2.1,
    by rw [nhds_prod_eq]; exact (nhds_basis_isClopen p.1).prod (nhds_basis_isClopen p.2)⟩

end Prod
/-- Cantor-space witness: the product $\mathbb{N} \to \mathrm{Bool}$ is zero-dimensional. -/
theorem zeroDimensionalSpace_cantor : ZeroDimensionalSpace (ℕ → Bool) := inferInstance

/-- The Cantor space $\mathbb{N} \to \mathrm{Bool}$ has small inductive dimension $0$. -/
@[simp, grind =] theorem smallInductiveDimension_cantor : smallInductiveDimension (ℕ → Bool) = 0 :=
  smallInductiveDimension_eq 0 zeroDimensionalSpace_cantor
    (hasSmallInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty (ℕ → Bool)))

/-- Zero-dimensionality equals total disconnectedness on weakly locally compact Hausdorff spaces. -/
theorem zeroDimensionalSpace_iff_totallyDisconnectedSpace [T2Space X]
    [WeaklyLocallyCompactSpace X] : ZeroDimensionalSpace X ↔ TotallyDisconnectedSpace X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- On a $T_1$ space, `HasLargeInductiveDimensionLT` implies `HasSmallInductiveDimensionLT`. -/
theorem HasLargeInductiveDimensionLT.hasSmallInductiveDimensionLT [T1Space X] {n : ℕ}
    (h : HasLargeInductiveDimensionLT X n) : HasSmallInductiveDimensionLT X n := by
  induction n generalizing X with
  | zero =>
    exact hasSmallInductiveDimensionLT_zero_iff.mpr (hasLargeInductiveDimensionLT_zero_iff.mp h)
  | succ _ ih =>
    rw [hasSmallInductiveDimensionLT_succ_iff]; intro x U hU hxU
    obtain ⟨V, hVo, hxV, hclV, hfV⟩ := hasLargeInductiveDimensionLT_succ_iff.mp h
      (isClosed_singleton (x := x)) hU.isClosed_compl
      (disjoint_singleton_left.mpr (notMem_compl_iff.mpr hxU))
    exact ⟨V, hVo, hxV rfl, subset_closure.trans (disjoint_compl_right_iff_subset.mp hclV), ih hfV⟩

/-- On a $T_1$ space, `HasLargeInductiveDimensionLE` implies `HasSmallInductiveDimensionLE`. -/
theorem HasLargeInductiveDimensionLE.hasSmallInductiveDimensionLE [T1Space X] {n : ℕ}
    (h : HasLargeInductiveDimensionLE X n) : HasSmallInductiveDimensionLE X n :=
  h.hasSmallInductiveDimensionLT

/-- On any $T_1$ topological space $X$, $\mathrm{ind}(X) \le \mathrm{Ind}(X)$. -/
theorem smallInductiveDimension_le_largeInductiveDimension [T1Space X] :
    smallInductiveDimension X ≤ largeInductiveDimension X := by
  rcases hd : largeInductiveDimension X with _ | _ | n
  · have := largeInductiveDimension_eq_bot.mp hd; exact (smallInductiveDimension_of_isEmpty X).le
  · exact le_top
  · exact smallInductiveDimension_le_iff.mpr
      (largeInductiveDimension_le_iff.mp hd.le).hasSmallInductiveDimensionLE

end SeparationGaloisEmbeddingsAndT1

section DisjointUnionsAndDiscreteProducts

section Sigma

variable {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]

/-- Preimage of a frontier along `Sigma.mk i` equals the frontier of the fiber preimage. -/
@[simp, grind =] theorem sigmaMk_preimage_frontier (W : Set (Σ i, Y i)) (i : ι) :
    Sigma.mk i ⁻¹' frontier W = frontier (Sigma.mk i ⁻¹' W) :=
  isOpenMap_sigmaMk.preimage_frontier_eq_frontier_preimage continuous_sigmaMk W

/-- Fiberwise membership characterization for the frontier of $W \subseteq \bigsqcup_i Y_i$. -/
@[simp, grind =] theorem mem_frontier_sigma_iff {W : Set (Σ i, Y i)} {i : ι} {y : Y i} :
    (⟨i, y⟩ : Σ j, Y j) ∈ frontier W ↔ y ∈ frontier (Sigma.mk i ⁻¹' W) := by
  change y ∈ Sigma.mk i ⁻¹' frontier W ↔ _; rw [sigmaMk_preimage_frontier]

/-- Explicit homeomorphism $\partial W \simeq_t \bigsqcup_{i \in \iota} \partial(\sigma_i^{-1}(W))$
decomposing the frontier of $W \subseteq \bigsqcup_i Y_i$ into its fiberwise frontiers. -/
def sigmaFrontierHomeomorph (W : Set (Σ i, Y i)) :
    frontier W ≃ₜ Σ i : ι, frontier (Sigma.mk i ⁻¹' W) where
  toFun p := ⟨p.val.1, ⟨p.val.2, mem_frontier_sigma_iff.mp p.property⟩⟩
  invFun q := ⟨⟨q.1, q.2.val⟩, mem_frontier_sigma_iff.mpr q.2.property⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  continuous_toFun := by
    rw [continuous_def]; intro S hS; rw [isOpen_sigma_iff] at hS
    choose U hU_open hU_pre using fun i ↦ isOpen_induced_iff.mp (hS i)
    refine isOpen_induced_iff.mpr ⟨{p | p.2 ∈ U p.1}, isOpen_sigma_iff.mpr hU_open, ?_⟩
    ext ⟨⟨i, y⟩, hp⟩; simpa using Set.ext_iff.mp (hU_pre i) ⟨y, mem_frontier_sigma_iff.mp hp⟩
  continuous_invFun := continuous_sigma fun _ ↦
    (continuous_sigmaMk.comp continuous_subtypeVal).subtype_mk _

/-- Forward evaluation of `sigmaFrontierHomeomorph`. -/
@[simp, grind =] theorem sigmaFrontierHomeomorph_apply (W : Set (Σ i, Y i)) (i : ι) (y : Y i)
    (h : (⟨i, y⟩ : Σ j, Y j) ∈ frontier W) :
    sigmaFrontierHomeomorph W ⟨⟨i, y⟩, h⟩ = ⟨i, ⟨y, mem_frontier_sigma_iff.mp h⟩⟩ := rfl

/-- Inverse evaluation of `sigmaFrontierHomeomorph`. -/
@[simp, grind =] theorem sigmaFrontierHomeomorph_symm_apply (W : Set (Σ i, Y i)) (i : ι)
    (y : frontier (Sigma.mk i ⁻¹' W)) :
    (sigmaFrontierHomeomorph W).symm ⟨i, y⟩ =
        ⟨⟨i, y.val⟩, mem_frontier_sigma_iff.mpr y.property⟩ := rfl

/-- Disjoint open unions satisfy `HasSmallInductiveDimensionLT` iff every summand does. -/
theorem hasSmallInductiveDimensionLT_sigma_iff {n : ℕ} :
    HasSmallInductiveDimensionLT (Σ i, Y i) n ↔ ∀ i, HasSmallInductiveDimensionLT (Y i) n := by
  refine ⟨fun h _ ↦ IsOpenEmbedding.sigmaMk.isInducing.hasSmallInductiveDimensionLT h, ?_⟩
  induction n generalizing Y with
  | zero =>
    exact fun h ↦ hasSmallInductiveDimensionLT_zero_iff.mpr
      ⟨fun ⟨i, y⟩ ↦ (hasSmallInductiveDimensionLT_zero_iff.mp (h i)).false y⟩
  | succ _ ih =>
    intro h; rw [hasSmallInductiveDimensionLT_succ_iff]; rintro ⟨i₀, y₀⟩ U hU hy₀U
    obtain ⟨V₀, hV₀o, hy₀V₀, hV₀U, hfV₀⟩ :=
      hasSmallInductiveDimensionLT_succ_iff.mp (h i₀) y₀ (Sigma.mk i₀ ⁻¹' U)
        (hU.preimage continuous_sigmaMk) hy₀U
    let W : Set (Σ i, Y i) := Sigma.mk i₀ '' V₀
    refine ⟨W, isOpenMap_sigmaMk _ hV₀o, ⟨y₀, hy₀V₀, rfl⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact hV₀U hy, ?_⟩
    rw [(sigmaFrontierHomeomorph W).hasSmallInductiveDimensionLT]
    refine ih fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj; rwa [preimage_image_eq _ sigma_mk_injective]
    · have hemp : Sigma.mk j ⁻¹' W = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, heq⟩ ↦ hj (congrArg Sigma.fst heq).symm
      rw [hemp, frontier_empty]; infer_instance

/-- Disjoint open unions satisfy `HasLargeInductiveDimensionLT` iff every summand does. -/
theorem hasLargeInductiveDimensionLT_sigma_iff {n : ℕ} :
    HasLargeInductiveDimensionLT (Σ i, Y i) n ↔ ∀ i, HasLargeInductiveDimensionLT (Y i) n := by
  refine ⟨fun h _ ↦ IsClosedEmbedding.sigmaMk.hasLargeInductiveDimensionLT h, ?_⟩
  induction n generalizing Y with
  | zero =>
    exact fun h ↦ hasLargeInductiveDimensionLT_zero_iff.mpr
      ⟨fun ⟨i, y⟩ ↦ (hasLargeInductiveDimensionLT_zero_iff.mp (h i)).false y⟩
  | succ _ ih =>
    intro h; rw [hasLargeInductiveDimensionLT_succ_iff]; intro A B hA hB hAB
    choose V hVo hAV hclB hfV using fun i ↦ hasLargeInductiveDimensionLT_succ_iff.mp (h i)
      (hA.preimage continuous_sigmaMk) (hB.preimage continuous_sigmaMk) (hAB.preimage (Sigma.mk i))
    let W : Set (Σ i, Y i) := {p | p.2 ∈ V p.1}
    refine ⟨W, isOpen_sigma_iff.mpr hVo, fun ⟨i, _⟩ hp ↦ hAV i hp,
      Set.disjoint_left.mpr fun ⟨i, _⟩ hycl hyB ↦ Set.disjoint_left.mp (hclB i) ?_ hyB, ?_⟩
    · exact ((isOpenMap_sigmaMk (i := i)).preimage_closure_eq_closure_preimage
        continuous_sigmaMk W) ▸ hycl
    · rw [(sigmaFrontierHomeomorph W).hasLargeInductiveDimensionLT]; exact ih hfV

/-- Disjoint open unions satisfy `HasCoveringDimLT` iff every summand does. -/
theorem hasCoveringDimLT_sigma_iff {m : ℕ} :
    HasCoveringDimLT (Σ i, Y i) m ↔ ∀ i, HasCoveringDimLT (Y i) m where
  mp h _ := IsClosedEmbedding.sigmaMk.hasCoveringDimLT h
  mpr h := hasCoveringDimLT_of_disjoint_isOpen_cover (D := fun i ↦ range (Sigma.mk i))
    (fun _ ↦ IsOpenEmbedding.sigmaMk.isOpen_range)
    (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ ⟨_, hy⟩ ⟨_, hz⟩ ↦
      hij (congrArg Sigma.fst (hy.trans hz.symm)))
    (eq_univ_of_forall fun ⟨i, y⟩ ↦ mem_iUnion.mpr ⟨i, y, rfl⟩)
    fun i ↦ (IsOpenEmbedding.sigmaMk.toHomeomorph.hasCoveringDimLT m).mp (h i)

/-- The small inductive dimension of a disjoint open union is the supremum over its summands. -/
theorem smallInductiveDimension_sigma :
    smallInductiveDimension (Σ i, Y i) = ⨆ i, smallInductiveDimension (Y i) := by
  refine le_antisymm ?_
    (iSup_le fun _ ↦ IsOpenEmbedding.sigmaMk.isInducing.smallInductiveDimension_le)
  rcases hd : (⨆ i, smallInductiveDimension (Y i)) with _ | _ | n
  · have : IsEmpty (Σ i, Y i) := ⟨fun ⟨i, y⟩ ↦
      (smallInductiveDimension_eq_bot.mp (le_bot_iff.mp ((le_iSup _ i).trans_eq hd))).false y⟩
    exact le_bot_iff.mpr (smallInductiveDimension_of_isEmpty _)
  · exact le_top
  · exact smallInductiveDimension_le_iff.mpr <| hasSmallInductiveDimensionLT_sigma_iff.mpr fun i ↦
      smallInductiveDimension_le_iff.mp ((le_iSup _ i).trans_eq hd)

/-- The large inductive dimension of a disjoint open union is the supremum over its summands. -/
theorem largeInductiveDimension_sigma :
    largeInductiveDimension (Σ i, Y i) = ⨆ i, largeInductiveDimension (Y i) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ IsClosedEmbedding.sigmaMk.largeInductiveDimension_le)
  rcases hd : (⨆ i, largeInductiveDimension (Y i)) with _ | _ | n
  · have : IsEmpty (Σ i, Y i) := ⟨fun ⟨i, y⟩ ↦
      (largeInductiveDimension_eq_bot.mp (le_bot_iff.mp ((le_iSup _ i).trans_eq hd))).false y⟩
    exact le_bot_iff.mpr (largeInductiveDimension_of_isEmpty _)
  · exact le_top
  · exact largeInductiveDimension_le_iff.mpr <| hasLargeInductiveDimensionLT_sigma_iff.mpr fun i ↦
      largeInductiveDimension_le_iff.mp ((le_iSup _ i).trans_eq hd)

/-- The Lebesgue covering dimension of a disjoint open union is the supremum over its summands. -/
theorem coveringDim_sigma : coveringDim (Σ i, Y i) = ⨆ i, coveringDim (Y i) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ IsClosedEmbedding.sigmaMk.coveringDim_le)
  refine coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ ⟨fun ⟨i, y⟩ ↦ ?_⟩) fun n hn ↦
    hasCoveringDimLT_sigma_iff.mpr fun i ↦ coveringDim_le_iff.mp ((le_iSup _ i).trans_eq hn)
  exact (coveringDim_eq_bot_iff.mp (le_bot_iff.mp ((le_iSup _ i).trans_eq hb))).false y

end Sigma

section DiscreteProduct

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

variable (X D) in
/-- Coordinate-swap homeomorphism $X \times D \simeq_t \bigsqcup_{d \in D} X$ for discrete $D$. -/
def prodDiscreteHomeomorphSigma : X × D ≃ₜ Σ _ : D, X where
  toFun p := ⟨p.2, p.1⟩
  invFun q := (q.2, q.1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := by
    rw [continuous_def]; intro s hs; rw [isOpen_prod_iff]
    rintro x d (hxd : (⟨d, x⟩ : Σ _ : D, X) ∈ s)
    let u : Set X := (fun y : X ↦ (⟨d, y⟩ : Σ _ : D, X)) ⁻¹' s
    exact ⟨u, {d}, hs.preimage (continuous_sigmaMk (σ := fun _ : D ↦ X)), isOpen_discrete {d},
      mem_preimage.mpr hxd, rfl, fun ⟨_, _⟩ ⟨hx', hd'⟩ ↦ by
        cases hd'; exact mem_preimage.mpr (mem_preimage.mp hx')⟩
  continuous_invFun := continuous_sigma fun _ ↦ continuous_id.prodMk continuous_const

/-- Forward evaluation of `prodDiscreteHomeomorphSigma`. -/
@[simp, grind =] theorem prodDiscreteHomeomorphSigma_apply (p : X × D) :
    prodDiscreteHomeomorphSigma X D p = ⟨p.2, p.1⟩ := rfl

/-- Inverse evaluation of `prodDiscreteHomeomorphSigma`. -/
@[simp, grind =] theorem prodDiscreteHomeomorphSigma_symm_apply (q : Σ _ : D, X) :
    (prodDiscreteHomeomorphSigma X D).symm q = (q.2, q.1) := rfl

section NonemptyDiscrete

variable [Nonempty D]

/-- Product with a nonempty discrete space preserves `HasCoveringDimLT`. -/
theorem hasCoveringDimLT_prod_discrete_iff {m : ℕ} :
    HasCoveringDimLT (X × D) m ↔ HasCoveringDimLT X m := by
  rw [(prodDiscreteHomeomorphSigma X D).hasCoveringDimLT, hasCoveringDimLT_sigma_iff, forall_const]

/-- Product with a nonempty discrete space preserves `HasLargeInductiveDimensionLT`. -/
theorem hasLargeInductiveDimensionLT_prod_discrete_iff {n : ℕ} :
    HasLargeInductiveDimensionLT (X × D) n ↔ HasLargeInductiveDimensionLT X n := by
  rw [(prodDiscreteHomeomorphSigma X D).hasLargeInductiveDimensionLT,
    hasLargeInductiveDimensionLT_sigma_iff, forall_const]

/-- Product with a nonempty discrete space preserves `HasSmallInductiveDimensionLT`. -/
theorem hasSmallInductiveDimensionLT_prod_discrete_iff {n : ℕ} :
    HasSmallInductiveDimensionLT (X × D) n ↔ HasSmallInductiveDimensionLT X n := by
  rw [(prodDiscreteHomeomorphSigma X D).hasSmallInductiveDimensionLT,
    hasSmallInductiveDimensionLT_sigma_iff, forall_const]

/-- Product with a nonempty discrete space preserves Lebesgue covering dimension. -/
@[simp, grind =] theorem coveringDim_prod_discrete : coveringDim (X × D) = coveringDim X := by
  rw [(prodDiscreteHomeomorphSigma X D).coveringDim_congr, coveringDim_sigma, iSup_const]

/-- Product with a nonempty discrete space preserves large inductive dimension. -/
@[simp, grind =] theorem largeInductiveDimension_prod_discrete :
    largeInductiveDimension (X × D) = largeInductiveDimension X := by
  rw [(prodDiscreteHomeomorphSigma X D).largeInductiveDimension_congr,
    largeInductiveDimension_sigma, iSup_const]

/-- Product with a nonempty discrete space preserves small inductive dimension. -/
@[simp, grind =] theorem smallInductiveDimension_prod_discrete :
    smallInductiveDimension (X × D) = smallInductiveDimension X := by
  rw [(prodDiscreteHomeomorphSigma X D).smallInductiveDimension_congr,
    smallInductiveDimension_sigma, iSup_const]

end NonemptyDiscrete

end DiscreteProduct

end DisjointUnionsAndDiscreteProducts
