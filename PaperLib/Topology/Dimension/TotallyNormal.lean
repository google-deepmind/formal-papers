module

public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.GDelta.MetrizableSpace

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UrysohnsLemma

/-!
# Metacompact Spaces, Normal Sum Theorems, Open Finite-to-One Maps, and Totally Normal Spaces

Lebesgue covering dimension on normal, metacompact (weakly paracompact), and totally normal spaces:
1. `PointFinite`, `MetacompactSpace` (reused from `PaperLib.Topology.Compactness.Metacompact`),
   pseudometrizable paracompactness, closed-subspace instance, and `ZeroPointNat` witness.
2. Lefschetz shrinking, closed swelling, countable closed sum, and Dowker's point-finite covers.
3. Open finite-to-one fiber semicontinuity, sheet homeomorphisms, and dimension invariance.
4. `TotallyNormalSpace`, cozero characterization, Dowker subspace monotonicity, and `max` formulas.

## Main declarations

- `PointFinite`, `MetacompactSpace`, `MetacompactSpace.precise_refinement`,
  `TopologicalSpace.PseudoMetrizableSpace.toParacompactSpace`, `Subtype.instMetacompactSpace`,
  `exists_pointFinite_open_closure_subset_of_isClosed`, `exists_open_swelling_of_isClosed`,
  `coveringDim_eq_iSup_of_countable_isClosed_cover`, `PointFinite.hasCoveringDimLT_of_isOpen_cover`,
  `hasCoveringDimLT_of_isOpen_cover_of_metacompact`.
- `IsOpenMap.sheetHomeomorph`, `IsOpenMap.coveringDim_eq_of_finite_preimage`, `TotallyNormalSpace`,
  `totallyNormalSpace_iff_cozero`, `coveringDim_subtype_le`, `coveringDim_eq_max_of_isClosed`.

## References

* Dmitry Kerner, Rodrigo Mendes, *Fast vanishing cycles on perturbations of complex
  weighted-homogeneous complete intersection germs*, arXiv:2311.13423 (2023) (source licensed
  under CC BY 4.0).
-/

public section
open Function Order Set Filter Topology TopologicalSpace
universe u v

section PointFiniteAndMetacompact
section PointFiniteAPI
/-- Positive witness on `ℝ`: the two-element cover `![Iio 1, Ioi 0]` is point-finite. -/
theorem pointFinite_real_pair : PointFinite ![Iio (1 : ℝ), Ioi 0] := pointFinite_of_finite _

/-- Negative witness on `ℝ`: the constant `ℕ`-indexed cover `fun _ ↦ univ` is not point-finite. -/
theorem not_pointFinite_real_univ_nat : ¬ PointFinite fun _ : ℕ ↦ (univ : Set ℝ) :=
  fun h ↦ infinite_univ (by simpa using h (0 : ℝ))
end PointFiniteAPI

section MetacompactAPI
variable {X : Type v} [TopologicalSpace X]

namespace TopologicalSpace.PseudoMetrizableSpace
/-- Every pseudometrizable topological space is paracompact (Stone's theorem). -/
instance (priority := 100) toParacompactSpace
    [PseudoMetrizableSpace X] : ParacompactSpace X :=
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  inferInstance
end TopologicalSpace.PseudoMetrizableSpace

namespace Subtype
/-- Subtype instance for closed subspaces of metacompact spaces. -/
instance instMetacompactSpace [MetacompactSpace X] {s : Set X} [IsClosed s] :
    MetacompactSpace s := ‹IsClosed s›.metacompactSpace
end Subtype
end MetacompactAPI

/-- Positive witness on `ℝ`: the real line is metacompact (weakly paracompact). -/
theorem metacompactSpace_real : MetacompactSpace ℝ := inferInstance

/-- Negative witness: `ZeroPointNat` is not metacompact (weakly paracompact). -/
theorem not_metacompactSpace_zeroPointNat : ¬ MetacompactSpace ZeroPointNat :=
  fun _ ↦ by
    let toN : ZeroPointNat → ℕ := id; let ofN : ℕ → ZeroPointNat := id
    let U : ℕ → Set ZeroPointNat := fun n ↦ {0, ofN (n + 1)}
    have hUc : ⋃ n, U n = univ := eq_univ_of_forall fun x ↦ by
      rcases h : toN x with _ | n <;>
        [exact mem_iUnion.2 ⟨0, Or.inl h⟩; exact mem_iUnion.2 ⟨n, Or.inr h⟩]
    obtain ⟨V, hVo, hVc, hVf, hVU⟩ := MetacompactSpace.precise_refinement U
      (fun _ ↦ ZeroPointNat.isOpen_iff.2 fun _ ↦ Or.inl rfl) hUc
    refine infinite_univ ((hVf 0).subset fun n _ ↦ ?_)
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hVc ▸ mem_univ (ofN (n + 1)))
    rcases hVU m hm with h0 | hsucc
    · change n + 1 = 0 at h0; omega
    · change n + 1 = m + 1 at hsucc; obtain rfl : m = n := by omega
      exact ZeroPointNat.isOpen_iff.1 (hVo m) ⟨ofN (m + 1), hm⟩
end PointFiniteAndMetacompact

section NormalShrinkingAndSum
/-- For finite closed $(F_i)_{i \in \iota}$, $\{z \mid |\{i \mid z \in F_i\}| \le m\}$ is open. -/
theorem isOpen_setOf_ncard_le_of_isClosed {Z ι : Type*} [TopologicalSpace Z] [Finite ι]
    {F : ι → Set Z} (hF : ∀ i, IsClosed (F i)) (m : ℕ) :
    IsOpen {z : Z | {i : ι | z ∈ F i}.ncard ≤ m} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hWo : IsOpen (⋂ i : ι, if z ∈ F i then univ else (F i)ᶜ) :=
    isOpen_iInter_of_finite fun i ↦ by split_ifs <;> [exact isOpen_univ; exact (hF i).isOpen_compl]
  refine mem_of_superset (hWo.mem_nhds (mem_iInter.2 fun i ↦ by
    split_ifs with h <;> [exact mem_univ z; exact h])) fun y hy ↦ (Set.ncard_le_ncard
      (s := {i | y ∈ F i}) (t := {i | z ∈ F i}) fun i (hi : y ∈ F i) ↦ ?_).trans hz
  by_contra hzi; have hzi' : z ∉ F i := hzi; exact (ite_eq_right hzi' ▸ mem_iInter.1 hy i) hi

section Normal
variable {X : Type*} [TopologicalSpace X] [NormalSpace X]
/-- **Lefschetz's point-finite shrinking lemma** (closed subset form). -/
theorem exists_pointFinite_open_closure_subset_of_isClosed {ι : Type*} {S : Set X} (hS : IsClosed S)
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_pf : PointFinite U) (hS_sub : S ⊆ ⋃ i, U i) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ PointFinite V ∧ S ⊆ ⋃ i, V i ∧
      (∀ i, V i ⊆ U i) ∧ ∀ i, closure (V i) ⊆ U i :=
  let ⟨V, hSV, hVo, hVcl⟩ :=
    exists_subset_iUnion_closure_subset hS hU_open (fun x _ ↦ hU_pf x) hS_sub
  ⟨V, hVo, hU_pf.subset fun i ↦ subset_closure.trans (hVcl i), hSV,
    fun i ↦ subset_closure.trans (hVcl i), hVcl⟩

/-- **Lefschetz's point-finite shrinking lemma** on a normal space $X$. -/
theorem exists_pointFinite_open_closure_subset {ι : Type*} {U : ι → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hU_pf : PointFinite U) (hU_cov : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ PointFinite V ∧ ⋃ i, V i = univ ∧
      (∀ i, V i ⊆ U i) ∧ ∀ i, closure (V i) ⊆ U i :=
  let ⟨V, hVo, hVpf, hSV, hVU, hVcl⟩ :=
    exists_pointFinite_open_closure_subset_of_isClosed isClosed_univ hU_open hU_pf hU_cov.ge
  ⟨V, hVo, hVpf, univ_subset_iff.1 hSV, hVU, hVcl⟩

/-- Closure-shrinking characterization of `HasCoveringDimLT` on normal spaces. -/
theorem hasCoveringDimLT_iff_exists_closure_shrinking {m : ℕ} : HasCoveringDimLT X m ↔
    ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
        (∀ i, closure (V i) ⊆ U i) ∧ ∀ x : X, {i : Fin k | x ∈ closure (V i)}.ncard ≤ m := by
  rw [hasCoveringDimLT_iff]; refine ⟨fun h k U hUo hUc ↦ ?_, fun h k U hUo hUc ↦ ?_⟩
  · obtain ⟨W, hWo, hWU, hWc, hWcard⟩ := h k U hUo hUc
    obtain ⟨V, hVo, -, hVc, -, hVcl⟩ :=
      exists_pointFinite_open_closure_subset hWo (pointFinite_of_finite W) hWc
    exact ⟨V, hVo, hVc, fun i ↦ (hVcl i).trans (hWU i), fun x ↦ (Set.ncard_le_ncard
      (s := {i | x ∈ closure (V i)}) (t := {i | x ∈ W i}) fun i hi ↦ hVcl i hi).trans (hWcard x)⟩
  · obtain ⟨V, hVo, hVc, hVcl, hVcard⟩ := h k U hUo hUc
    exact ⟨V, hVo, fun i ↦ subset_closure.trans (hVcl i), hVc, fun x ↦ (Set.ncard_le_ncard
      (s := {i | x ∈ V i}) (t := {i | x ∈ closure (V i)})
        fun _ hx ↦ subset_closure hx).trans (hVcard x)⟩

/-- **Finite closed swelling lemma** on normal spaces. -/
theorem exists_open_swelling_of_isClosed {ι : Type*} [Finite ι] {C U : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) (hU : ∀ i, IsOpen (U i)) (hCU : ∀ i, C i ⊆ U i) {m : ℕ}
    (hcard : ∀ x : X, {i : ι | x ∈ C i}.ncard ≤ m) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧ (∀ i, closure (V i) ⊆ U i) ∧
      (∀ x : X, {i : ι | x ∈ closure (V i)}.ncard ≤ m) ∧ ∀ x : X, {i : ι | x ∈ V i}.ncard ≤ m := by
  classical
  cases nonempty_fintype ι; rcases m with _ | d
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun i x hx ↦ False.elim <| Nat.lt_irrefl 0 <|
      ((Set.ncard_pos (toFinite _)).2 ⟨i, hx⟩).trans_le (hcard x),
      fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  · have hstep (s : Finset ι) : ∃ V : ι → Set X,
        (∀ i ∈ s, IsOpen (V i) ∧ C i ⊆ V i ∧ closure (V i) ⊆ U i) ∧
        ∀ x : X, {i : ι | x ∈ (if i ∈ s then closure (V i) else C i)}.ncard ≤ d + 1 := by
      refine Finset.induction_on s ⟨fun _ ↦ ∅, by simp, fun x ↦ by simpa using hcard x⟩ ?_
      intro a s has ⟨V, hVs, hVcard⟩
      let G : ι → Set X := fun i ↦ if i ∈ s then closure (V i) else C i
      let G₀ : ι → Set X := Function.update G a ∅
      have hG₀c (i : ι) : IsClosed (G₀ i) := by
        by_cases h : i = a
        · subst h; simp [G₀]
        · dsimp only [G₀]; rw [Function.update_of_ne h]; dsimp only [G]
          split_ifs <;> [exact isClosed_closure; exact hC i]
      have hCa_sub : C a ⊆ U a ∩ {x : X | {i : ι | x ∈ G₀ i}.ncard ≤ d} := fun x hx ↦ ⟨hCU a hx, by
        change {i : ι | x ∈ G₀ i}.ncard ≤ d; have ha0 : a ∉ {i : ι | x ∈ G₀ i} := by simp [G₀]
        have hins : insert a {i : ι | x ∈ G₀ i} ⊆ {i : ι | x ∈ G i} := fun i hi ↦ by
          rcases mem_insert_iff.1 hi with rfl | hi0
          · simpa [G, has] using hx
          · have hne : i ≠ a := fun h ↦ ha0 (h ▸ hi0); simpa [G₀, hne] using hi0
        have hle := (Set.ncard_le_ncard hins).trans (hVcard x)
        rwa [Set.ncard_insert_of_notMem ha0, Nat.add_le_add_iff_right] at hle⟩
      obtain ⟨Va, hVao, hCaVa, hVac⟩ := normal_exists_closure_subset (hC a)
        ((hU a).inter (isOpen_setOf_ncard_le_of_isClosed (F := G₀) hG₀c d)) hCa_sub
      let V' := Function.update V a Va; refine ⟨V', fun i hi ↦ ?_, fun x ↦ ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | his
        · simpa [V'] using ⟨hVao, hCaVa, hVac.trans inter_subset_left⟩
        · have hne : i ≠ a := fun h ↦ has (h ▸ his); simpa [V', hne] using hVs i his
      · by_cases hxVa : x ∈ closure Va
        · have ha0 : a ∉ {i : ι | x ∈ G₀ i} := by simp [G₀]
          have hsub : {i : ι | x ∈ (if i ∈ insert a s then closure (V' i) else C i)} ⊆
              insert a {i : ι | x ∈ G₀ i} := fun i hi ↦ by
            by_cases hia : i = a <;>
              [exact Or.inl hia; exact Or.inr (by simpa [G₀, G, V', hia] using hi)]
          exact (Set.ncard_le_ncard hsub).trans
            ((Set.ncard_insert_of_notMem ha0).trans_le (Nat.add_le_add_right (hVac hxVa).2 1))
        · refine (Set.ncard_le_ncard (t := {i : ι | x ∈ G i}) fun i hi ↦ ?_).trans (hVcard x)
          by_cases hia : i = a <;> [subst hia; skip] <;> simp_all [G, V']
    obtain ⟨V, hVu, hVcard⟩ := hstep Finset.univ
    have hVcl (x : X) : {i : ι | x ∈ closure (V i)}.ncard ≤ d + 1 := by simpa using hVcard x
    exact ⟨V, fun i ↦ (hVu i (Finset.mem_univ i)).1, fun i ↦ (hVu i (Finset.mem_univ i)).2.1,
      fun i ↦ (hVu i (Finset.mem_univ i)).2.2, hVcl, fun x ↦ (Set.ncard_le_ncard
        (s := {i | x ∈ V i}) (t := {i | x ∈ closure (V i)})
          fun _ hx ↦ subset_closure hx).trans (hVcl x)⟩

/-- **Dowker's closed-complement reduction** (`HasCoveringDimLT` form). -/
theorem hasCoveringDimLT_of_isClosed_of_forall_isClosed_compl {A : Set X} (hA : IsClosed A) {m : ℕ}
    (hAdim : HasCoveringDimLT A m)
    (hcompl : ∀ K : Set X, IsClosed K → K ⊆ Aᶜ → HasCoveringDimLT K m) : HasCoveringDimLT X m := by
  rw [hasCoveringDimLT_iff]; intro k U hUo hUc
  obtain ⟨U', hU'o, hU'U, hU'c, hU'A, -⟩ := hA.exists_open_shrinking_on_subset hAdim U hUo hUc
  obtain ⟨B, hBo, -, hBc, -, hBcl⟩ :=
    exists_pointFinite_open_closure_subset hU'o (pointFinite_of_finite U') hU'c
  let E : Set X := {x : X | {i : Fin k | x ∈ closure (B i)}.ncard ≤ m}
  have hEo : IsOpen E := isOpen_setOf_ncard_le_of_isClosed
    (F := fun i : Fin k ↦ closure (B i)) (fun _ ↦ isClosed_closure) m
  have hAE : A ⊆ E := fun y hyA ↦ (Set.ncard_le_ncard (s := {i | y ∈ closure (B i)})
    (t := {i | y ∈ U' i}) fun i hi ↦ hBcl i hi).trans (hU'A y hyA)
  obtain ⟨V, hVo, hVB, hVc, hVK, -⟩ := hEo.isClosed_compl.exists_open_shrinking_on_subset
    (hcompl Eᶜ hEo.isClosed_compl (compl_subset_compl.2 hAE)) B hBo hBc
  refine ⟨V, hVo, fun i ↦ (hVB i).trans ((subset_closure.trans (hBcl i)).trans (hU'U i)),
    hVc, fun x ↦ ?_⟩
  by_cases hx : x ∈ E
  · change {i : Fin k | x ∈ closure (B i)}.ncard ≤ m at hx
    exact (Set.ncard_le_ncard (s := {i | x ∈ V i}) (t := {i | x ∈ closure (B i)})
      fun i hi ↦ subset_closure (hVB i hi)).trans hx
  · exact hVK x hx

/-- **Dowker's closed-complement reduction** (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl {A : Set X} (hA : IsClosed A) {n : ℕ}
    (hAdim : HasCoveringDimLE A n)
    (hcompl : ∀ K : Set X, IsClosed K → K ⊆ Aᶜ → HasCoveringDimLE K n) : HasCoveringDimLE X n :=
  hasCoveringDimLT_of_isClosed_of_forall_isClosed_compl hA hAdim hcompl

private lemma isClosed_step_hasCoveringDimLT {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hBA : B ⊆ A) {m : ℕ} (hBdim : HasCoveringDimLT B m)
    (hsdiff : ∀ K : Set X, IsClosed K → K ⊆ A \ B → HasCoveringDimLT K m) :
    HasCoveringDimLT A m := by
  let _ := hA.isClosedEmbedding_subtypeVal.normalSpace; let B' : Set A := Subtype.val ⁻¹' B
  have hB'eq : (Subtype.val : A → X) '' B' = B := by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hBA]
  refine hasCoveringDimLT_of_isClosed_of_forall_isClosed_compl (hB.preimage continuous_subtypeVal)
    (((Set.subtypeImageHomeomorph B').trans
      (Homeomorph.setCongr hB'eq)).hasCoveringDimLT m |>.2 hBdim)
    fun K' hK'c hK'sub ↦ (Set.subtypeImageHomeomorph K').hasCoveringDimLT m |>.2 <|
      hsdiff _ (hA.isClosedEmbedding_subtypeVal.isClosedMap K' hK'c)
        (by rintro _ ⟨x, hxK', rfl⟩; exact ⟨x.property, hK'sub hxK'⟩)

/-- **Countable closed sum theorem** (`HasCoveringDimLT` form). -/
theorem hasCoveringDimLT_of_countable_isClosed_cover {ι : Type*} [Countable ι] {F : ι → Set X}
    (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) {m : ℕ}
    (hF_dim : ∀ a, HasCoveringDimLT (F a) m) : HasCoveringDimLT X m := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have : IsEmpty X := ⟨fun x ↦ by
      obtain ⟨a, -⟩ := mem_iUnion.1 (hF_cov ▸ mem_univ x); exact hEmpty.false a⟩
    exact hasCoveringDimLT_of_isEmpty X m
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  rw [hasCoveringDimLT_iff]; intro k U hUo hUc
  let State := {WM : (Fin k → Set X) × Set X // (∀ i, IsOpen (WM.1 i)) ∧ (⋃ i, WM.1 i) = univ ∧
    IsOpen WM.2 ∧ ∀ x ∈ closure WM.2, {i : Fin k | x ∈ closure (WM.1 i)}.ncard ≤ m}
  have hex_step (r : ℕ) (st : State) : ∃ st' : State, (∀ i, st'.val.1 i ⊆ st.val.1 i) ∧
      (∀ x ∈ st.val.2, ∀ i, x ∈ st'.val.1 i ↔ x ∈ st.val.1 i) ∧
      closure st.val.2 ∪ F (g r) ⊆ st'.val.2 := by
    let W := st.val.1; let M := st.val.2; obtain ⟨hWo, hWc, hMo, hWM_card⟩ := st.property
    obtain ⟨N, hNo, hMN, hNΩ⟩ := normal_exists_closure_subset isClosed_closure
      (isOpen_setOf_ncard_le_of_isClosed (F := fun i : Fin k ↦ closure (W i))
        (fun _ ↦ isClosed_closure) m) hWM_card
    have hKrc : IsClosed (F (g r) ∩ Nᶜ) := (hF_closed (g r)).inter hNo.isClosed_compl
    obtain ⟨U', hU'o, hU'W, hU'c, hU'Kr, -⟩ := hKrc.exists_open_shrinking_on_subset
      (hKrc.hasCoveringDimLT_of_subset inter_subset_left (hF_dim (g r))) W hWo hWc
    obtain ⟨B, hBo, -, hBc, hBU', hBcl⟩ :=
      exists_pointFinite_open_closure_subset hU'o (pointFinite_of_finite U') hU'c
    let W' : Fin k → Set X := fun i ↦ (W i ∩ M) ∪ B i
    have hW'W : ∀ i, W' i ⊆ W i := fun i ↦ union_subset inter_subset_left ((hBU' i).trans (hU'W i))
    have hW'c : (⋃ i, W' i) = univ := eq_univ_of_forall fun x ↦
      let ⟨i, hxi⟩ := mem_iUnion.1 (hBc ▸ mem_univ x); mem_iUnion.2 ⟨i, Or.inr hxi⟩
    have hMC_sub : closure M ∪ F (g r) ⊆ {x : X | {i : Fin k | x ∈ closure (W' i)}.ncard ≤ m} :=
      fun x hx ↦ by
        change {i : Fin k | x ∈ closure (W' i)}.ncard ≤ m; by_cases hxN : x ∈ closure N
        · exact (Set.ncard_le_ncard (s := {i | x ∈ closure (W' i)}) (t := {i | x ∈ closure (W i)})
            fun i hi ↦ closure_mono (hW'W i) hi).trans (hNΩ hxN)
        · rcases hx with hxM | hxCr
          · exact False.elim (hxN (subset_closure (hMN hxM)))
          · refine (Set.ncard_le_ncard (s := {i | x ∈ closure (W' i)}) (t := {i | x ∈ U' i})
              fun i hi ↦ ?_).trans (hU'Kr x ⟨hxCr, fun hxNo ↦ hxN (subset_closure hxNo)⟩)
            have hxi : x ∈ closure (W i ∩ M) ∪ closure (B i) := by rw [← closure_union]; exact hi
            exact hxi.elim (fun hiM ↦ False.elim (hxN (subset_closure
              (hMN (closure_mono inter_subset_right hiM))))) fun hiB ↦ hBcl i hiB
    obtain ⟨M', hM'o, hMCM', hM'Ω'⟩ := normal_exists_closure_subset
      (isClosed_closure.union (hF_closed (g r))) (isOpen_setOf_ncard_le_of_isClosed
        (F := fun i : Fin k ↦ closure (W' i)) (fun _ ↦ isClosed_closure) m) hMC_sub
    exact ⟨⟨(W', M'), fun i ↦ ((hWo i).inter hMo).union (hBo i), hW'c, hM'o, hM'Ω'⟩, hW'W,
      fun x hxM i ↦ ⟨fun h ↦ hW'W i h, fun hxW ↦ Or.inl ⟨hxW, hxM⟩⟩, hMCM'⟩
  choose step hstep using hex_step
  let seq : ℕ → State := Nat.rec ⟨(U, ∅), hUo, hUc, isOpen_empty, by simp⟩ step
  have hW_sub {r s : ℕ} (hrs : r ≤ s) (i : Fin k) : (seq s).val.1 i ⊆ (seq r).val.1 i := by
    induction hrs with | refl => exact Subset.rfl | @step s _ ih => exact ((hstep s _).1 i).trans ih
  have hM_mono {r s : ℕ} (hrs : r ≤ s) : (seq r).val.2 ⊆ (seq s).val.2 := by
    induction hrs with
    | refl => exact Subset.rfl
    | @step s _ ih =>
      exact ih.trans (subset_closure.trans (subset_union_left.trans (hstep s _).2.2))
  have hW_stab {r s : ℕ} (hrs : r ≤ s) (x : X) (hx : x ∈ (seq r).val.2) (i : Fin k) :
      x ∈ (seq s).val.1 i ↔ x ∈ (seq r).val.1 i := by
    induction hrs with
    | refl => rfl | @step s hrs ih => rw [(hstep s _).2.1 x (hM_mono hrs hx) i, ih]
  have hM_cov (x : X) : ∃ r, x ∈ (seq r).val.2 := let ⟨a, hxa⟩ := mem_iUnion.1 (hF_cov ▸ mem_univ x)
    let ⟨r, hr⟩ := hg a; ⟨r + 1, (hstep r _).2.2 (Or.inr (hr ▸ hxa))⟩
  let V : Fin k → Set X := fun i ↦ ⋃ r : ℕ, (seq r).val.1 i ∩ (seq r).val.2
  refine ⟨V, fun i ↦ isOpen_iUnion fun r ↦ ((seq r).property.1 i).inter (seq r).property.2.2.1,
    fun i x hx ↦ let ⟨r, hxW, _⟩ := mem_iUnion.1 hx; hW_sub (Nat.zero_le r) i hxW,
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨r, hxM⟩ := hM_cov x; obtain ⟨i, hxW⟩ := mem_iUnion.1 ((seq r).property.2.1 ▸ mem_univ x)
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨r, hxW, hxM⟩⟩
  · obtain ⟨r₀, hxM₀⟩ := hM_cov x
    refine (Set.ncard_le_ncard (s := {i | x ∈ V i}) (t := {i | x ∈ closure ((seq r₀).val.1 i)})
      fun i hi ↦ subset_closure ?_).trans ((seq r₀).property.2.2.2 x (subset_closure hxM₀))
    obtain ⟨r, hxW, hxM⟩ := mem_iUnion.1 hi
    exact (le_total r r₀).elim (fun hle ↦ (hW_stab hle x hxM i).2 hxW) (fun hge ↦ hW_sub hge i hxW)

/-- **Countable closed sum theorem** (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_of_countable_isClosed_cover {ι : Type*} [Countable ι] {F : ι → Set X}
    (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) {n : ℕ}
    (hF_dim : ∀ a, HasCoveringDimLE (F a) n) : HasCoveringDimLE X n :=
  hasCoveringDimLT_of_countable_isClosed_cover hF_closed hF_cov hF_dim

/-- **Countable closed sum theorem** (`iSup` equality form): $\dim X = \sup_a \dim(F_a)$. -/
theorem coveringDim_eq_iSup_of_countable_isClosed_cover {ι : Type*} [Countable ι] {F : ι → Set X}
    (hF_closed : ∀ a, IsClosed (F a)) (hF_cov : ⋃ a, F a = univ) :
    coveringDim X = ⨆ a, coveringDim (F a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ (hF_closed a).coveringDim_le)
  refine coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ ⟨fun x ↦ ?_⟩) (fun n hn ↦
    hasCoveringDimLE_of_countable_isClosed_cover hF_closed hF_cov fun a ↦
      coveringDim_le_iff.1 ((le_iSup (fun b ↦ coveringDim (F b)) a).trans_eq hn))
  obtain ⟨a, hxa⟩ := mem_iUnion.1 (hF_cov ▸ mem_univ x)
  exact (coveringDim_eq_bot_iff.1 (le_bot_iff.1
    ((le_iSup (fun b ↦ coveringDim (F b)) a).trans_eq hb))).false ⟨x, hxa⟩

/-- On a normal space $X$, $\dim X \le \max(\dim F, \dim(F^c))$ for closed $F \subseteq X$. -/
theorem coveringDim_le_max_of_isClosed {F : Set X} (hF : IsClosed F) :
    coveringDim X ≤ max (coveringDim F) (coveringDim (Fᶜ : Set X)) := by
  refine coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ ⟨fun x ↦ ?_⟩) fun n hn ↦ ?_
  · have hF0 := coveringDim_eq_bot_iff.1 (le_bot_iff.1 ((le_max_left _ _).trans hb.le))
    have hFc0 := coveringDim_eq_bot_iff.1 (le_bot_iff.1 ((le_max_right _ _).trans hb.le))
    by_cases hx : x ∈ F <;> [exact hF0.false ⟨x, hx⟩; exact hFc0.false ⟨x, hx⟩]
  · exact hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl hF
      (coveringDim_le_iff.1 ((le_max_left _ _).trans_eq hn)) fun K hK hKF ↦
      hK.hasCoveringDimLE_of_subset hKF (coveringDim_le_iff.1 ((le_max_right _ _).trans_eq hn))

/-- On a normal space $X$, $\dim X \le \max(\dim U, \dim(U^c))$ for open $U \subseteq X$. -/
theorem coveringDim_le_max_of_isOpen {U : Set X} (hU : IsOpen U) :
    coveringDim X ≤ max (coveringDim U) (coveringDim (Uᶜ : Set X)) := by
  calc coveringDim X ≤ max (coveringDim (Uᶜ : Set X)) (coveringDim ((Uᶜ)ᶜ : Set X)) :=
      coveringDim_le_max_of_isClosed hU.isClosed_compl
    _ = max (coveringDim U) (coveringDim (Uᶜ : Set X)) := by
      rw [max_comm, (Homeomorph.setCongr (compl_compl U)).coveringDim_congr]

private lemma hasCoveringDimLT_of_nat_filtration {A : ℕ → Set X} (hAc : ∀ r, IsClosed (A r))
    (hA0 : IsEmpty (A 0)) (hsub : ∀ r, A r ⊆ A (r + 1)) (hcov : ⋃ r, A r = univ) {m : ℕ}
    (hstep : ∀ r (K : Set X), IsClosed K → K ⊆ A (r + 1) \ A r → HasCoveringDimLT K m) :
    HasCoveringDimLT X m := hasCoveringDimLT_of_countable_isClosed_cover hAc hcov fun r ↦
    Nat.rec (hasCoveringDimLT_of_isEmpty _ m)
      (fun r ih ↦ isClosed_step_hasCoveringDimLT (hAc (r + 1)) (hAc r) (hsub r) ih (hstep r)) r

/-- **Dowker's point-finite open cover theorem** on a normal space $X$. -/
theorem PointFinite.hasCoveringDimLT_of_isOpen_cover {ι : Type*} {O : ι → Set X}
    (hO_pf : PointFinite O) (hO_open : ∀ i, IsOpen (O i)) (hO_cov : ⋃ i, O i = univ) {m : ℕ}
    (hO_dim : ∀ (i : ι) (K : Set X), IsClosed K → K ⊆ O i → HasCoveringDimLT K m) :
    HasCoveringDimLT X m := by
  classical
  let M : ℕ → Set X := fun r ↦ ⋃ (S : Finset ι) (_ : S.card = r), ⋂ i ∈ S, O i
  have hMo (r : ℕ) : IsOpen (M r) :=
    isOpen_iUnion fun S ↦ isOpen_iUnion fun _ ↦ isOpen_biInter_finset fun i _ ↦ hO_open i
  have hM_iff (r : ℕ) (x : X) : x ∈ M r ↔ r ≤ ((hO_pf x).toFinset).card := ⟨fun hx ↦ by
      rcases mem_iUnion₂.1 hx with ⟨S, rfl, hxS⟩
      exact Finset.card_le_card fun i hi ↦ (hO_pf x).mem_toFinset.2 (mem_iInter₂.1 hxS i hi),
    fun hr ↦ let ⟨S, hS_sub, hSc⟩ := Finset.exists_subset_card_eq hr
      mem_iUnion₂.2 ⟨S, hSc, mem_iInter₂.2 fun i hi ↦ (hO_pf x).mem_toFinset.1 (hS_sub hi)⟩⟩
  refine hasCoveringDimLT_of_nat_filtration (A := fun r ↦ (M (r + 1))ᶜ)
    (fun r ↦ (hMo (r + 1)).isClosed_compl)
    ⟨fun ⟨x, hx⟩ ↦ hx <| let ⟨i, hxi⟩ := mem_iUnion.1 (hO_cov ▸ mem_univ x)
      mem_iUnion₂.2 ⟨{i}, Finset.card_singleton i, by simpa using hxi⟩⟩
    (fun r ↦ compl_subset_compl.2 fun x hx ↦ (hM_iff _ x).2 (Nat.le_of_succ_le ((hM_iff _ x).1 hx)))
    (eq_univ_of_forall fun x ↦
      mem_iUnion.2 ⟨((hO_pf x).toFinset).card, fun hx ↦ by have := (hM_iff _ x).1 hx; omega⟩)
    fun r K hKc hKsub ↦ ?_
  let D : {S : Finset ι // S.card = r + 1} → Set K := fun S ↦ Subtype.val ⁻¹' (⋂ i ∈ S.val, O i)
  have hDo (S : {S : Finset ι // S.card = r + 1}) : IsOpen (D S) :=
    (isOpen_biInter_finset fun i _ ↦ hO_open i).preimage continuous_subtypeVal
  have hDdisj : Pairwise (Disjoint on D) := fun S₁ S₂ hne ↦ Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    have hss : S₁.val ⊂ S₁.val ∪ S₂.val := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.subset_union_left, fun heq ↦ hne <| Subtype.ext <| (Finset.eq_of_subset_of_card_le
        (show S₂.val ⊆ S₁.val by rw [heq]; exact Finset.subset_union_right)
            (by rw [S₁.property, S₂.property])).symm⟩
    obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq
      (Nat.succ_le_of_lt (S₁.property.symm.trans_lt (Finset.card_lt_card hss)))
    exact (hKsub x.property).1 <| mem_iUnion₂.2 ⟨T, hTc, mem_iInter₂.2 fun i hi ↦
      (Finset.mem_union.1 (hTsub hi)).elim (mem_iInter₂.1 hx₁ i) (mem_iInter₂.1 hx₂ i)⟩
  have hDcov : ⋃ S, D S = univ := eq_univ_of_forall fun x ↦
    let ⟨S, hSc, hxS⟩ :=
        mem_iUnion₂.1 (not_not.1 (hKsub x.property).2); mem_iUnion.2 ⟨⟨S, hSc⟩, hxS⟩
  refine hasCoveringDimLT_of_disjoint_isOpen_cover hDo hDdisj hDcov fun S ↦ ?_
  have hDc : IsClosed (D S) := isOpen_compl_iff.1 <| by
    have heq : (D S)ᶜ = ⋃ (T : _) (_ : T ≠ S), D T := Set.ext fun x ↦
      ⟨fun hx ↦ let ⟨T, hxT⟩ := mem_iUnion.1 (hDcov ▸ mem_univ x)
        mem_iUnion₂.2 ⟨T, fun hTS ↦ hx (hTS ▸ hxT), hxT⟩, fun hx hxS ↦ by
        rcases mem_iUnion₂.1 hx with ⟨T, hne, hxT⟩
        exact Set.disjoint_left.1 (hDdisj hne) hxT hxS⟩
    exact heq ▸ isOpen_iUnion fun T ↦ isOpen_iUnion fun _ ↦ hDo T
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by rw [S.property]; exact Nat.succ_pos r)
  exact (Set.subtypeImageHomeomorph (D S)).hasCoveringDimLT m |>.2 <|
    hO_dim i₀ _ (hKc.isClosedEmbedding_subtypeVal.isClosedMap _ hDc)
      (by rintro _ ⟨x, hxD, rfl⟩; exact mem_iInter₂.1 hxD i₀ hi₀)

/-- **Dowker's open cover theorem** on metacompact (weakly paracompact) normal spaces. -/
theorem hasCoveringDimLT_of_isOpen_cover_of_metacompact [MetacompactSpace X]
    {ι : Type*} {O : ι → Set X} (hO_open : ∀ i, IsOpen (O i)) (hO_cov : ⋃ i, O i = univ) {m : ℕ}
    (hO_dim : ∀ (i : ι) (K : Set X), IsClosed K → K ⊆ O i → HasCoveringDimLT K m) :
    HasCoveringDimLT X m :=
  let ⟨_, hVo, hVc, hVpf, hVO⟩ := MetacompactSpace.precise_refinement O hO_open hO_cov
  hVpf.hasCoveringDimLT_of_isOpen_cover hVo hVc fun i K hK hKV ↦ hO_dim i K hK (hKV.trans (hVO i))

/-- Closure-bound corollary of `PointFinite.hasCoveringDimLT_of_isOpen_cover`. -/
theorem PointFinite.hasCoveringDimLT_of_isOpen_cover_closure {ι : Type*} {O : ι → Set X}
    (hO_pf : PointFinite O) (hO_open : ∀ i, IsOpen (O i)) (hO_cov : ⋃ i, O i = univ) {m : ℕ}
    (hO_dim : ∀ i, HasCoveringDimLT (closure (O i)) m) : HasCoveringDimLT X m :=
  hO_pf.hasCoveringDimLT_of_isOpen_cover hO_open hO_cov fun i _ hK hKO ↦
    hK.hasCoveringDimLT_of_subset (hKO.trans subset_closure) (hO_dim i)

/-- Closure-bound corollary of `hasCoveringDimLT_of_isOpen_cover_of_metacompact`. -/
theorem hasCoveringDimLT_of_isOpen_cover_closure_of_metacompact [MetacompactSpace X]
    {ι : Type*} {O : ι → Set X} (hO_open : ∀ i, IsOpen (O i)) (hO_cov : ⋃ i, O i = univ) {m : ℕ}
    (hO_dim : ∀ i, HasCoveringDimLT (closure (O i)) m) : HasCoveringDimLT X m :=
  hasCoveringDimLT_of_isOpen_cover_of_metacompact hO_open hO_cov fun i _ hK hKO ↦
    hK.hasCoveringDimLT_of_subset (hKO.trans subset_closure) (hO_dim i)
end Normal
end NormalShrinkingAndSum

section OpenFiniteToOne
private lemma exists_pairwiseDisjoint_isOpen_of_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hS : S.Finite) :
    ∃ W : X → Set X, (∀ x ∈ S, IsOpen (W x) ∧ x ∈ W x) ∧ S.PairwiseDisjoint W := by
  classical
  choose A B hAo hBo hAB using fun x y : X ↦ if hne : x = y then
      (⟨univ, univ, isOpen_univ, isOpen_univ, fun h ↦ (h hne).elim⟩ :
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (x ≠ y → x ∈ U ∧ y ∈ V ∧ Disjoint U V))
    else let ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
      ⟨U, V, hUo, hVo, fun _ ↦ ⟨hxU, hyV, hUV⟩⟩
  refine ⟨fun x ↦ (⋂ y ∈ S, if x = y then univ else A x y) ∩
      (⋂ y ∈ S, if y = x then univ else B y x), fun x _ ↦ ⟨?_, ?_⟩,
    fun x hx y hy hne ↦ Set.disjoint_left.2 fun z hzx hzy ↦
      Set.disjoint_left.1 (hAB x y hne).2.2 (by simpa [hne] using mem_iInter₂.1 hzx.1 y hy)
        (by simpa [hne] using mem_iInter₂.1 hzy.2 x hx)⟩
  · refine (hS.isOpen_biInter fun y _ ↦ ?_).inter (hS.isOpen_biInter fun y _ ↦ ?_)
    · split_ifs <;> [exact isOpen_univ; exact hAo x y]
    · split_ifs <;> [exact isOpen_univ; exact hBo y x]
  · refine ⟨mem_iInter₂.2 fun y _ ↦ ?_, mem_iInter₂.2 fun y _ ↦ ?_⟩
    · split_ifs with h <;> [exact mem_univ x; exact (hAB x y h).1]
    · split_ifs with h <;> [exact mem_univ x; exact (hAB y x h).2.1]

private lemma preimage_eq_of_sheet {X Y : Type*} {f : X → Y} (hf_fin : ∀ z : Y, (f ⁻¹' {z}).Finite)
    {y : Y} {k : ℕ} (hy : (f ⁻¹' {y}).ncard = k) {W : X → Set X}
    (hW_disj : (f ⁻¹' {y}).PairwiseDisjoint W) {y' : Y}
    (hy'V : y' ∈ ⋂ x ∈ f ⁻¹' {y}, f '' W x) (hy'k : (f ⁻¹' {y'}).ncard ≤ k) :
    (f ⁻¹' {y'} ⊆ ⋃ x ∈ f ⁻¹' {y}, W x) ∧ ∀ x₀ ∈ f ⁻¹' {y}, ∃! z : X, z ∈ W x₀ ∧ f z = y' := by
  choose g hgW hgf using fun (x : f ⁻¹' {y}) ↦ (mem_image _ _ _).1
      (mem_iInter₂.1 hy'V x.val x.property)
  have hg_inj : Injective g := fun x₁ x₂ heq ↦ Subtype.ext <| by
    by_contra hne; have hge : g x₁ = g x₂ := heq
    exact Set.disjoint_left.1 (hW_disj x₁.property x₂.property hne) (hgW x₁) (hge ▸ hgW x₂)
  have hrcard : (range g).ncard = k := by
    have : Finite (f ⁻¹' {y}) := hf_fin y
    rwa [← image_univ, Set.ncard_image_of_injective univ hg_inj, Set.ncard_univ]
  have heq : range g = f ⁻¹' {y'} :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨x, rfl⟩; exact hgf x) (hrcard ▸ hy'k) (hf_fin y')
  refine ⟨fun z hz ↦ ?_, fun x₀ hx₀ ↦ ⟨g ⟨x₀, hx₀⟩, ⟨hgW ⟨x₀, hx₀⟩, hgf ⟨x₀, hx₀⟩⟩, ?_⟩⟩
  · obtain ⟨x, rfl⟩ : z ∈ range g := heq.symm ▸ hz; exact mem_iUnion₂.2 ⟨x.val, x.property, hgW x⟩
  · rintro z ⟨hzW, hzf⟩; obtain ⟨x, rfl⟩ : z ∈ range g := by rw [heq]; exact hzf
    exact congrArg g (Subtype.ext (by
      by_contra hne; exact Set.disjoint_left.1 (hW_disj x.property hx₀ hne) (hgW x) hzW))

section LocalSheets
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
/-- For open finite-to-one $f : X \to Y$ ($X$ Hausdorff), $\{y \mid k \le |f^{-1}(y)|\}$ is open. -/
theorem IsOpenMap.isOpen_setOf_le_ncard_preimage [T2Space X] (hf_open : IsOpenMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) (k : ℕ) : IsOpen {y : Y | k ≤ (f ⁻¹' {y}).ncard} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨S, hS_sub, hSc⟩ := Finset.exists_subset_card_eq
    (by rwa [← Set.ncard_eq_toFinset_card _ (hf_fin y)] : k ≤ ((hf_fin y).toFinset).card)
  obtain ⟨W, hW_mem, hW_disj⟩ := exists_pairwiseDisjoint_isOpen_of_finite S.finite_toSet
  have hVo : IsOpen (⋂ x ∈ S, f '' W x) :=
    isOpen_biInter_finset fun x hx ↦ hf_open _ (hW_mem x hx).1
  refine mem_of_superset (hVo.mem_nhds (mem_iInter₂.2 fun x hx ↦
    ⟨x, (hW_mem x hx).2, (hf_fin y).mem_toFinset.1 (hS_sub hx)⟩)) fun y' hy' ↦ ?_
  choose g hgW hgf using fun x (hx : x ∈ S) ↦ (mem_image _ _ _).1 (mem_iInter₂.1 hy' x hx)
  let φ : S → X := fun x ↦ g x.val x.property
  have hφ_inj : Injective φ := fun x₁ x₂ heq ↦ Subtype.ext <| by
    by_contra hne; have hge : g x₁.val x₁.property = g x₂.val x₂.property := heq
    exact Set.disjoint_left.1 (hW_disj x₁.property x₂.property hne) (hgW x₁.val x₁.property)
        (hge ▸ hgW x₂.val x₂.property)
  calc k = S.card := hSc.symm
    _ = (range φ).ncard := by rw [← image_univ, Set.ncard_image_of_injective univ hφ_inj,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (f ⁻¹' {y'}).ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨x, rfl⟩; exact hgf x.val x.property) (hf_fin y')

/-- For open finite-to-one $f : X \to Y$ ($X$ $T_2$), $\{y \mid |f^{-1}(y)| \le k\}$ is closed. -/
theorem IsOpenMap.isClosed_setOf_ncard_preimage_le [T2Space X] (hf_open : IsOpenMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) (k : ℕ) : IsClosed {y : Y | (f ⁻¹' {y}).ncard ≤ k} := by
  rw [← isOpen_compl_iff]; convert hf_open.isOpen_setOf_le_ncard_preimage hf_fin (k + 1) using 1
  ext y; simp only [mem_compl_iff, mem_ofPred_eq]; omega

section SheetHomeomorph
variable {y : Y} {k : ℕ} {W : X → Set X} {x₀ : X} {C : Set Y}
  (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_fin : ∀ z : Y, (f ⁻¹' {z}).Finite)
  (hy : (f ⁻¹' {y}).ncard = k) (hx₀ : x₀ ∈ f ⁻¹' {y}) (hWx₀ : IsOpen (W x₀))
  (hW_disj : (f ⁻¹' {y}).PairwiseDisjoint W)
  (hC : C ⊆ (⋂ x ∈ f ⁻¹' {y}, f '' W x) ∩ {z : Y | (f ⁻¹' {z}).ncard ≤ k})
/-- Local sheet homeomorphism $(W_{x_0} \cap f^{-1}(C)) \simeq C$ over $C \subseteq V \cap F_k$. -/
noncomputable def IsOpenMap.sheetHomeomorph : (W x₀ ∩ f ⁻¹' C : Set X) ≃ₜ C := by
  let F : (W x₀ ∩ f ⁻¹' C : Set X) → C := fun z ↦ ⟨f z.val, z.property.2⟩
  have hbij : Bijective F := ⟨fun z₁ z₂ heq ↦ Subtype.ext <|
      ((preimage_eq_of_sheet hf_fin hy hW_disj (hC z₁.property.2).1
          (hC z₁.property.2).2).2 x₀ hx₀).unique
        ⟨z₁.property.1, rfl⟩ ⟨z₂.property.1, (congrArg Subtype.val heq).symm⟩, fun c ↦ by
      obtain ⟨z, ⟨hzW, hzf⟩, -⟩ :=
        (preimage_eq_of_sheet hf_fin hy hW_disj (hC c.property).1 (hC c.property).2).2 x₀ hx₀
      exact ⟨⟨z, hzW, show f z ∈ C by rw [hzf]; exact c.property⟩, Subtype.ext hzf⟩⟩
  have hopen : IsOpenMap F := fun U' hU' ↦ by
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.1 hU'
    have himg : F '' ((Subtype.val : (W x₀ ∩ f ⁻¹' C : Set X) → X) ⁻¹' U) =
        (Subtype.val : C → Y) ⁻¹' (f '' (U ∩ W x₀)) := Set.ext fun c ↦
      ⟨by rintro ⟨⟨z, hzW, _⟩, hzU, rfl⟩; exact ⟨z, ⟨hzU, hzW⟩, rfl⟩, fun ⟨z, ⟨hzU, hzW⟩, hzf⟩ ↦
        ⟨⟨z, hzW, show f z ∈ C by rw [hzf]; exact c.property⟩, hzU, Subtype.ext hzf⟩⟩
    rw [himg]; exact (hf_open _ (hUo.inter hWx₀)).preimage continuous_subtypeVal
  exact (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen
    ((hf_cont.comp continuous_subtypeVal).subtype_mk _) hopen

/-- Forward evaluation of `IsOpenMap.sheetHomeomorph` applies $f$. -/
@[simp, grind =] theorem IsOpenMap.sheetHomeomorph_coe_apply (z : (W x₀ ∩ f ⁻¹' C : Set X)) :
    ((hf_open.sheetHomeomorph hf_cont hf_fin hy hx₀ hWx₀ hW_disj hC z : C) : Y) = f z.val := by rfl

/-- The inverse of `IsOpenMap.sheetHomeomorph` lands inside $W_{x_0}$. -/
@[simp] theorem IsOpenMap.sheetHomeomorph_symm_mem_left (c : C) :
    ((hf_open.sheetHomeomorph hf_cont hf_fin hy hx₀ hWx₀ hW_disj hC).symm c : X) ∈ W x₀ :=
  ((hf_open.sheetHomeomorph hf_cont hf_fin hy hx₀ hWx₀ hW_disj hC).symm c).property.1

/-- The inverse of `IsOpenMap.sheetHomeomorph` is a section of $f$ over $C$. -/
theorem IsOpenMap.sheetHomeomorph_apply_symm_coe (c : C) :
    f ((hf_open.sheetHomeomorph hf_cont hf_fin hy hx₀ hWx₀ hW_disj hC).symm c : X) = c.val := by
  let e := hf_open.sheetHomeomorph hf_cont hf_fin hy hx₀ hWx₀ hW_disj hC
  change ((e (e.symm c) : C) : Y) = c.val; rw [e.apply_symm_apply]
end SheetHomeomorph
/-- When $C \subseteq V \cap F_k$ is closed in $Y$, $W_{x_0} \cap f^{-1}(C)$ is closed in $X$. -/
theorem IsOpenMap.isClosed_sheet_inter_preimage (hf_cont : Continuous f)
    (hf_fin : ∀ z : Y, (f ⁻¹' {z}).Finite) {y : Y} {k : ℕ} (hy : (f ⁻¹' {y}).ncard = k)
    {W : X → Set X} (hW_open : ∀ x ∈ f ⁻¹' {y}, IsOpen (W x))
    (hW_disj : (f ⁻¹' {y}).PairwiseDisjoint W) {x₀ : X} (hx₀ : x₀ ∈ f ⁻¹' {y}) {C : Set Y}
    (hC : C ⊆ (⋂ x ∈ f ⁻¹' {y}, f '' W x) ∩ {z : Y | (f ⁻¹' {z}).ncard ≤ k})
    (hC_closed : IsClosed C) : IsClosed (W x₀ ∩ f ⁻¹' C) := by
  have heq : W x₀ ∩ f ⁻¹' C = f ⁻¹' C \ ⋃ x ∈ f ⁻¹' {y} \ {x₀}, W x := Set.ext fun z ↦
    ⟨fun ⟨hzW, hzC⟩ ↦ ⟨hzC, fun hzU ↦ by
      rcases mem_iUnion₂.1 hzU with ⟨x, ⟨hx, hne⟩, hzx⟩
      exact Set.disjoint_left.1 (hW_disj hx₀ hx (Ne.symm hne)) hzW hzx⟩, fun ⟨hzC, hzU⟩ ↦ ⟨by
      rcases mem_iUnion₂.1
          ((preimage_eq_of_sheet hf_fin hy hW_disj (hC hzC).1 (hC hzC).2).1 rfl) with ⟨x, hx, hzx⟩
      by_cases hxx₀ : x = x₀ <;>
        [exact hxx₀ ▸ hzx; exact False.elim (hzU (mem_iUnion₂.2 ⟨x, ⟨hx, hxx₀⟩, hzx⟩))], hzC⟩⟩
  rw [heq]; exact (hC_closed.preimage hf_cont).sdiff (isOpen_biUnion fun x hx ↦ hW_open x hx.1)

/-- Existence of pairwise disjoint open sheet neighborhoods over a fiber of cardinality $k$. -/
theorem IsOpenMap.exists_sheet_nhds_of_ncard_preimage_eq [T2Space X] (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hf_fin : ∀ z : Y, (f ⁻¹' {z}).Finite) {y : Y} {k : ℕ}
    (hy : (f ⁻¹' {y}).ncard = k) : ∃ (W : X → Set X) (V : Set Y),
      (∀ x ∈ f ⁻¹' {y}, IsOpen (W x) ∧ x ∈ W x) ∧ (f ⁻¹' {y}).PairwiseDisjoint W ∧
      IsOpen V ∧ y ∈ V ∧ ∀ ⦃C : Set Y⦄, C ⊆ V ∩ {z : Y | (f ⁻¹' {z}).ncard ≤ k} →
        ∀ x₀ ∈ f ⁻¹' {y}, Nonempty ((W x₀ ∩ f ⁻¹' C : Set X) ≃ₜ C) ∧
          (IsClosed C → IsClosed (W x₀ ∩ f ⁻¹' C)) := by
  obtain ⟨W, hW_mem, hW_disj⟩ := exists_pairwiseDisjoint_isOpen_of_finite (hf_fin y)
  exact ⟨W, ⋂ x ∈ f ⁻¹' {y}, f '' W x, hW_mem, hW_disj,
    (hf_fin y).isOpen_biInter fun x hx ↦ hf_open _ (hW_mem x hx).1,
    mem_iInter₂.2 fun x hx ↦ ⟨x, (hW_mem x hx).2, hx⟩, fun C hC x₀ hx₀ ↦
      ⟨⟨hf_open.sheetHomeomorph hf_cont hf_fin hy hx₀ (hW_mem x₀ hx₀).1 hW_disj hC⟩,
        IsOpenMap.isClosed_sheet_inter_preimage hf_cont hf_fin hy
          (fun x hx ↦ (hW_mem x hx).1) hW_disj hx₀ hC⟩⟩
end LocalSheets
private lemma isClosed_hasCoveringDimLT_of_isOpen_cover {Z ι : Type*} [TopologicalSpace Z]
    [NormalSpace Z] [MetacompactSpace Z] {P : Set Z} (hP : IsClosed P)
    {U : ι → Set Z} (hUo : ∀ i, IsOpen (U i)) (hPcov : P ⊆ ⋃ i, U i) {m : ℕ}
    (hdim : ∀ (i : ι) (K : Set Z), IsClosed K → K ⊆ P ∩ U i → HasCoveringDimLT K m) :
    HasCoveringDimLT P m := by
  let _ := hP.isClosedEmbedding_subtypeVal.normalSpace; let _ := hP.metacompactSpace
  refine hasCoveringDimLT_of_isOpen_cover_of_metacompact
    (O := fun i ↦ (Subtype.val : P → Z) ⁻¹' U i) (fun i ↦ (hUo i).preimage continuous_subtypeVal)
    (eq_univ_of_forall fun x ↦
      let ⟨i, hxi⟩ := mem_iUnion.1 (hPcov x.property); mem_iUnion.2 ⟨i, hxi⟩)
    fun i K' hK'c hK'sub ↦ (Set.subtypeImageHomeomorph K').hasCoveringDimLT m |>.2 <|
      hdim i _ (hP.isClosedEmbedding_subtypeVal.isClosedMap K' hK'c)
        (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.property, hK'sub hx⟩)

section DimensionInvariance
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
/-- Open finite-to-one continuous surjections onto metacompact normal spaces bound `dim`. -/
theorem IsOpenMap.hasCoveringDimLT_of_finite_preimage [T2Space X] [MetacompactSpace Y]
    [NormalSpace Y] (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Surjective f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) {m : ℕ} (hX : HasCoveringDimLT X m) :
    HasCoveringDimLT Y m := by
  let F : ℕ → Set Y := fun k ↦ {y : Y | (f ⁻¹' {y}).ncard ≤ k}
  refine hasCoveringDimLT_of_nat_filtration (A := F)
    (hf_open.isClosed_setOf_ncard_preimage_le hf_fin)
    ⟨fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hf_surj y
      Nat.lt_irrefl 0 (((Set.ncard_pos (hf_fin y)).2 ⟨x, hx⟩).trans_le hy)⟩
    (fun _ _ hy ↦ Nat.le_succ_of_le hy) (eq_univ_of_forall fun y ↦
      mem_iUnion.2 ⟨(f ⁻¹' {y}).ncard, show (f ⁻¹' {y}).ncard ≤ (f ⁻¹' {y}).ncard from le_rfl⟩)
    fun k P hPc hPsub ↦ ?_
  have hp_eq (p : P) : (f ⁻¹' {p.val}).ncard = k + 1 :=
    le_antisymm (hPsub p.property).1 (Nat.succ_le_of_lt (not_le.1 (hPsub p.property).2))
  have hp_ne (p : P) : (f ⁻¹' {p.val}).Nonempty :=
    (Set.ncard_pos (hf_fin p.val)).1 (by rw [hp_eq p]; exact Nat.succ_pos k)
  choose _ V _ _ hVo hpV hsheet using fun p : P ↦
    hf_open.exists_sheet_nhds_of_ncard_preimage_eq hf_cont hf_fin (hp_eq p)
  refine isClosed_hasCoveringDimLT_of_isOpen_cover hPc hVo
    (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hpV ⟨y, hy⟩⟩) fun p C hCc hCsub ↦ ?_
  obtain ⟨⟨e⟩, hWc⟩ := hsheet p (fun z hz ↦ ⟨(hCsub hz).2, (hPsub (hCsub hz).1).1⟩)
    (hp_ne p).some (hp_ne p).some_mem
  exact e.hasCoveringDimLT m |>.1 ((hWc hCc).hasCoveringDimLT hX)

/-- Continuous open finite-to-one maps from metacompact $T_4$ to regular pull back `dim`. -/
theorem IsOpenMap.hasCoveringDimLT_domain_of_finite_preimage [MetacompactSpace X] [T4Space X]
    [RegularSpace Y] (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) {m : ℕ} (hY : HasCoveringDimLT Y m) :
    HasCoveringDimLT X m := by
  let F : ℕ → Set Y := fun k ↦ {y : Y | (f ⁻¹' {y}).ncard ≤ k}
  have hFc : ∀ k, IsClosed (F k) := hf_open.isClosed_setOf_ncard_preimage_le hf_fin
  refine hasCoveringDimLT_of_nat_filtration (A := fun k ↦ f ⁻¹' F k)
    (fun k ↦ (hFc k).preimage hf_cont)
    ⟨fun ⟨x, hx⟩ ↦ Nat.lt_irrefl 0 (((Set.ncard_pos (hf_fin (f x))).2 ⟨x, rfl⟩).trans_le hx)⟩
    (fun _ _ hx ↦ Nat.le_succ_of_le hx) (eq_univ_of_forall fun x ↦ mem_iUnion.2
      ⟨(f ⁻¹' {f x}).ncard, show (f ⁻¹' {f x}).ncard ≤ (f ⁻¹' {f x}).ncard from le_rfl⟩)
    fun k Q hQc hQsub ↦ ?_
  have hq_eq (q : Q) : (f ⁻¹' {f q.val}).ncard = k + 1 :=
    le_antisymm (hQsub q.property).1 (Nat.succ_le_of_lt (not_le.1 (hQsub q.property).2))
  choose W V hW_mem _ hVo hfqV hsheet using fun q : Q ↦
    hf_open.exists_sheet_nhds_of_ncard_preimage_eq hf_cont hf_fin (hq_eq q)
  choose D hD_nhds hDc hDV using fun q : Q ↦
    exists_mem_nhds_isClosed_subset ((hVo q).mem_nhds (hfqV q))
  refine isClosed_hasCoveringDimLT_of_isOpen_cover hQc
    (U := fun q : Q ↦ W q q.val ∩ f ⁻¹' interior (D q))
    (fun q ↦ (hW_mem q q.val rfl).1.inter (isOpen_interior.preimage hf_cont))
    (fun x hx ↦ mem_iUnion.2
      ⟨⟨x, hx⟩, (hW_mem ⟨x, hx⟩ x rfl).2, mem_interior_iff_mem_nhds.2 (hD_nhds ⟨x, hx⟩)⟩)
    fun q K hKc hKsub ↦ ?_
  obtain ⟨⟨e⟩, -⟩ := hsheet q (inter_subset_inter_left _ (hDV q)) q.val rfl
  exact hKc.hasCoveringDimLT_of_subset (M := W q q.val ∩ f ⁻¹' (D q ∩ F (k + 1)))
    (fun z hz ↦ ⟨(hKsub hz).2.1, interior_subset (hKsub hz).2.2, (hQsub (hKsub hz).1).1⟩)
    (e.hasCoveringDimLT m |>.2 (((hDc q).inter (hFc (k + 1))).hasCoveringDimLT hY))

/-- Open finite-to-one continuous surjections on metacompact $T_4$ spaces preserve `dim`. -/
theorem IsOpenMap.hasCoveringDimLT_iff_of_finite_preimage [MetacompactSpace X] [T4Space X]
    [MetacompactSpace Y] [T4Space Y] (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Surjective f) (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) (m : ℕ) :
    HasCoveringDimLT X m ↔ HasCoveringDimLT Y m :=
  ⟨hf_open.hasCoveringDimLT_of_finite_preimage hf_cont hf_surj hf_fin,
    hf_open.hasCoveringDimLT_domain_of_finite_preimage hf_cont hf_fin⟩

/-- Continuous open finite-to-one surjections on metacompact $T_4$ spaces preserve $\dim$. -/
theorem IsOpenMap.coveringDim_eq_of_finite_preimage [MetacompactSpace X] [T4Space X]
    [MetacompactSpace Y] [T4Space Y] (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Surjective f) (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) :
    coveringDim X = coveringDim Y := by
  rw [coveringDim_def X, coveringDim_def Y]
  simp_rw [hf_open.hasCoveringDimLT_iff_of_finite_preimage hf_cont hf_surj hf_fin]
end DimensionInvariance
end OpenFiniteToOne

section TotallyNormal
/-- Normal $X$ where each open $G$ is a locally finite union in $G$ of open $F_\sigma$ sets. -/
class TotallyNormalSpace (X : Type u) [TopologicalSpace X] : Prop extends NormalSpace X where
  /-- Every open $G \subseteq X$ is covered by open $F_\sigma$ sets of $X$ locally finite in $G$. -/
  exists_isOpen_fsigma_locallyFinite : ∀ G : Set X, IsOpen G → ∃ (ι : Type u) (H : ι → Set X),
    (∀ a, IsOpen (H a)) ∧ (∀ a, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = H a) ∧
      ⋃ a, H a = G ∧ LocallyFinite (fun a ↦ (Subtype.val : G → X) ⁻¹' H a)

/-- Equivalence characterization of `TotallyNormalSpace`. -/
@[grind =] theorem totallyNormalSpace_iff {X : Type u} [TopologicalSpace X] :
    TotallyNormalSpace X ↔ NormalSpace X ∧
      ∀ G : Set X, IsOpen G → ∃ (ι : Type u) (H : ι → Set X),
        (∀ a, IsOpen (H a)) ∧ (∀ a, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = H a) ∧
          ⋃ a, H a = G ∧ LocallyFinite (fun a ↦ (Subtype.val : G → X) ⁻¹' H a) :=
  ⟨fun h ↦ ⟨h.toNormalSpace, h.exists_isOpen_fsigma_locallyFinite⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- Cozero characterization of `TotallyNormalSpace` via continuous maps $f_a : X \to \mathbb{R}$. -/
theorem totallyNormalSpace_iff_cozero {X : Type u} [TopologicalSpace X] :
    TotallyNormalSpace X ↔ NormalSpace X ∧
      ∀ G : Set X, IsOpen G → ∃ (ι : Type u) (f : ι → X → ℝ), (∀ a, Continuous (f a)) ∧
        (⋃ a, {x : X | f a x ≠ 0}) = G ∧
        LocallyFinite (fun a ↦ (Subtype.val : G → X) ⁻¹' {x : X | f a x ≠ 0}) := by
  rw [totallyNormalSpace_iff]; refine and_congr_right fun _ ↦ ⟨fun h G hG ↦ ?_, fun h G hG ↦ ?_⟩
  · obtain ⟨ι, H, hHo, hHF, hHG, hLF⟩ := h G hG; choose F hFc hFH using hHF
    choose g hg0 hg1 hgIcc using fun (a : ι) (n : ℕ) ↦ exists_continuous_zero_one_of_isClosed
      (hHo a).isClosed_compl (hFc a n)
      (Set.disjoint_left.2 fun x hxH hxF ↦ hxH (by rw [← hFH a]; exact mem_iUnion.2 ⟨n, hxF⟩))
    have hsb (a : ι) (n : ℕ) (x : X) : ‖g a n x * (1 / 2 / 2 ^ n)‖ ≤ 1 / 2 / 2 ^ n := by
      simp [abs_of_nonneg (hgIcc a n x).1, (hgIcc a n x).2]
    let f : ι → X → ℝ := fun a x ↦ ∑' n : ℕ, g a n x * (1 / 2 / 2 ^ n)
    have hcoz (a : ι) : {x : X | f a x ≠ 0} = H a := Set.ext fun x ↦
      ⟨fun hfx ↦ by
        change f a x ≠ 0 at hfx; by_contra hxH; have hz : ∀ n, g a n x = 0 := fun n ↦ hg0 a n hxH
        exact hfx (by dsimp only [f]; simp [hz]), fun hxH ↦ by
        rw [← hFH a] at hxH; obtain ⟨n, hxF⟩ := mem_iUnion.1 hxH
        have hsum : Summable fun k ↦ g a k x * (1 / 2 / 2 ^ k) :=
          (summable_geometric_two' 1).of_norm_bounded fun k ↦ hsb a k x
        have hone : g a n x = 1 := hg1 a n hxF
        refine ne_of_gt <| calc (0 : ℝ) < 1 / 2 / 2 ^ n := by positivity
          _ = g a n x * (1 / 2 / 2 ^ n) := by rw [hone, one_mul]
          _ ≤ f a x := hsum.le_tsum n fun k _ ↦ mul_nonneg (hgIcc a k x).1 (by positivity)⟩
    have hf_cont (a : ι) : Continuous (f a) := continuous_tsum
      (fun n ↦ (g a n).continuous.mul continuous_const) (summable_geometric_two' 1) (hsb a)
    exact ⟨ι, f, hf_cont, by simpa only [hcoz] using hHG, by simpa only [hcoz] using hLF⟩
  · obtain ⟨ι, f, hf_cont, hcov, hLF⟩ := h G hG
    refine ⟨ι, fun a ↦ {x : X | f a x ≠ 0},
      fun a ↦ isClosed_singleton.isOpen_compl.preimage (hf_cont a), fun a ↦ ?_, hcov, hLF⟩
    exact ⟨fun n ↦ {x : X | 1 / ((n : ℝ) + 1) ≤ |f a x|},
      fun n ↦ isClosed_le continuous_const (hf_cont a).abs, Set.ext fun x ↦
      ⟨fun hx ↦ let ⟨n, hxn⟩ := mem_iUnion.1 hx
        abs_pos.1 ((show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).trans_le hxn),
      fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx); mem_iUnion.2 ⟨n, hn.le⟩⟩⟩

namespace TotallyNormalSpace

/-- Every totally normal space is completely normal (hereditarily normal). -/
instance (priority := 100) toCompletelyNormalSpace {X : Type u}
    [TopologicalSpace X] [TotallyNormalSpace X] : CompletelyNormalSpace X := by
  refine CompletelyNormalSpace.of_forall_isOpen_normalSpace fun G hG ↦ ⟨fun A B hA hB hAB ↦ ?_⟩
  have hsep {S T : Set G} (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T) :
      HasSeparatingCover S T := by
    obtain ⟨CS, hCS, rfl⟩ := isClosed_induced_iff.1 hS
    obtain ⟨CT, hCT, rfl⟩ := isClosed_induced_iff.1 hT
    obtain ⟨ι, H, hHo, hHF, hHG, hLF⟩ :=
      TotallyNormalSpace.exists_isOpen_fsigma_locallyFinite G hG; choose F hFc hFH using hHF
    have hsub (a : ι) (n : ℕ) : CS ∩ F a n ⊆ H a \ CT := fun x ⟨hxS, hxF⟩ ↦ by
      have hxH : x ∈ H a := by rw [← hFH a]; exact mem_iUnion.2 ⟨n, hxF⟩
      have hxG : x ∈ G := by rw [← hHG]; exact mem_iUnion.2 ⟨a, hxH⟩
      exact ⟨hxH, fun hxT ↦ Set.disjoint_left.1 hST (hxS : (⟨x, hxG⟩ : G) ∈ _) hxT⟩
    choose U hUo hSU hUcl using fun (a : ι) (n : ℕ) ↦
      normal_exists_closure_subset (hCS.inter (hFc a n)) ((hHo a).sdiff hCT) (hsub a n)
    refine ⟨fun n ↦ ⋃ a : ι, (Subtype.val : G → X) ⁻¹' U a n, fun y hyS ↦ ?_,
      fun n ↦ ⟨isOpen_iUnion fun a ↦ (hUo a n).preimage continuous_subtypeVal, ?_⟩⟩
    · have hyG : y.val ∈ ⋃ a, H a := by rw [hHG]; exact y.property
      obtain ⟨a, hyH⟩ := mem_iUnion.1 hyG; rw [← hFH a] at hyH; obtain ⟨n, hyF⟩ := mem_iUnion.1 hyH
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨a, hSU a n ⟨hyS, hyF⟩⟩⟩
    · rw [(hLF.subset fun a ↦ preimage_mono
        (subset_closure.trans ((hUcl a n).trans sdiff_subset))).closure_iUnion]
      refine Set.disjoint_left.2 fun y hycl hyT ↦ ?_; obtain ⟨a, hya⟩ := mem_iUnion.1 hycl
      exact (hUcl a n (closure_mono (image_preimage_subset _ _)
        (image_closure_subset_closure_image continuous_subtypeVal ⟨y, hya, rfl⟩))).2 hyT
  exact hasSeparatingCovers_iff_separatedNhds.1 ⟨hsep hA hB hAB, hsep hB hA hAB.symm⟩

end TotallyNormalSpace

/-- Total normality pulls back along topological inducing maps. -/
theorem Topology.IsInducing.totallyNormalSpace {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyNormalSpace Y] {e : X → Y} (he : IsInducing e) :
    TotallyNormalSpace X where
  toNormalSpace := he.completelyNormalSpace.toNormalSpace
  exists_isOpen_fsigma_locallyFinite G hG := by
    obtain ⟨G', hG'o, rfl⟩ := he.isOpen_iff.1 hG
    obtain ⟨ι, H, hHo, hHF, hHG', hLF⟩ :=
      TotallyNormalSpace.exists_isOpen_fsigma_locallyFinite G' hG'o; choose F hFc hFH using hHF
    let tr : ι → Set (e ⁻¹' G' : Set X) :=
      fun a ↦ (Subtype.val : (e ⁻¹' G' : Set X) → X) ⁻¹' (e ⁻¹' H a)
    have htr_img (a : ι) : (Subtype.val : (e ⁻¹' G' : Set X) → X) '' tr a = e ⁻¹' H a := by
      rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right
        (preimage_mono (by rw [← hHG']; exact subset_iUnion H a))]
    have hLF' : LocallyFinite tr := hLF.preimage_continuous
      ((he.continuous.comp continuous_subtypeVal).subtype_mk (fun x ↦ x.property))
    refine ⟨range tr, fun r ↦ (Subtype.val : (e ⁻¹' G' : Set X) → X) '' r.val,
      forall_subtype_range_iff.2 fun a ↦ by
        dsimp only; rw [htr_img a]; exact (hHo a).preimage he.continuous,
      forall_subtype_range_iff.2 fun a ↦ ⟨fun n ↦ e ⁻¹' F a n,
        fun n ↦ (hFc a n).preimage he.continuous,
        by dsimp only; rw [htr_img a, ← preimage_iUnion, hFH a]⟩,
      by simp_rw [iUnion_subtype, mem_range, iUnion_exists, iUnion_iUnion_eq', htr_img,
        ← preimage_iUnion, hHG'],
      by simpa only [preimage_image_eq _ Subtype.val_injective] using hLF'.on_range⟩

namespace Subtype

/-- Every subspace of a totally normal space is totally normal. -/
instance instTotallyNormalSpace {X : Type u} [TopologicalSpace X] [TotallyNormalSpace X]
    {p : X → Prop} : TotallyNormalSpace {x // p x} :=
  IsEmbedding.subtypeVal.isInducing.totallyNormalSpace

end Subtype

namespace PerfectlyNormalSpace

/-- Every perfectly normal space is totally normal. -/
instance (priority := 100) toTotallyNormalSpace {X : Type u}
    [TopologicalSpace X] [PerfectlyNormalSpace X] : TotallyNormalSpace X where
  exists_isOpen_fsigma_locallyFinite G hG := by
    obtain ⟨U, hUo, hGc⟩ := isGδ_iff_eq_iInter_nat.1 hG.isClosed_compl.isGδ
    exact ⟨PUnit.{u + 1}, fun _ ↦ G, fun _ ↦ hG, fun _ ↦ ⟨fun n ↦ (U n)ᶜ,
      fun n ↦ (hUo n).isClosed_compl, by rw [← compl_iInter, ← hGc, compl_compl]⟩,
      iUnion_const G, locallyFinite_of_finite _⟩

end PerfectlyNormalSpace
/-- Positive witness on `ℝ`: the real line is totally normal. -/
theorem totallyNormalSpace_real : TotallyNormalSpace ℝ := inferInstance

/-- Negative witness: `FinThreeWedge` is not totally normal. -/
theorem not_totallyNormalSpace_finThreeWedge : ¬ TotallyNormalSpace FinThreeWedge := fun h ↦ by
  let _ : NormalSpace FinThreeWedge := h.toNormalSpace
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hUV⟩ := normal_separation
    (isOpen_compl_iff.1 <| FinThreeWedge.isOpen_iff.2 ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ by decide⟩)
    (isOpen_compl_iff.1 <| FinThreeWedge.isOpen_iff.2 ⟨fun _ ↦ by decide, fun h1 ↦ (h1 rfl).elim⟩)
    (disjoint_singleton.2 (by decide))
  exact Set.disjoint_left.1 hUV ((FinThreeWedge.isOpen_iff.1 hUo).1 (h0U rfl))
    ((FinThreeWedge.isOpen_iff.1 hVo).2 (h1V rfl))

section SubspaceMonotonicity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TotallyNormalSpace X]
private lemma hasCoveringDimLT_isOpen_of_totallyNormalSpace {G : Set X} (hG : IsOpen G) {m : ℕ}
    (hX : HasCoveringDimLT X m) : HasCoveringDimLT G m := by
  obtain ⟨ι, H, hHo, hHF, hHG, hLF⟩ :=
    TotallyNormalSpace.exists_isOpen_fsigma_locallyFinite G hG; choose F hFc hFH using hHF
  have hUGc : ⋃ a, (Subtype.val : G → X) ⁻¹' H a = univ := eq_univ_of_forall fun y ↦ by
    have hyG : y.val ∈ ⋃ a, H a := by rw [hHG]; exact y.property
    obtain ⟨a, ha⟩ := mem_iUnion.1 hyG; exact mem_iUnion.2 ⟨a, ha⟩
  obtain ⟨VG, -, -, hVGc, -, hVGcl⟩ := exists_pointFinite_open_closure_subset
    (fun a ↦ (hHo a).preimage continuous_subtypeVal) hLF.pointFinite hUGc
  let D : ι → Set G := fun a ↦ closure (VG a)
  have hDc : ∀ a, IsClosed (D a) := fun _ ↦ isClosed_closure
  have hDcov : ⋃ a, D a = univ := eq_univ_of_forall fun y ↦
    let ⟨a, ha⟩ := mem_iUnion.1 (hVGc ▸ mem_univ y); mem_iUnion.2 ⟨a, subset_closure ha⟩
  refine (hLF.subset hVGcl).hasCoveringDimLT_of_isClosed_cover hDc hDcov fun a ↦ ?_
  obtain ⟨Ca, hCac, hCa_eq⟩ := isClosed_induced_iff.1 (hDc a)
  let eDa : D a → X := fun z ↦ z.val.val; let K : ℕ → Set (D a) := fun n ↦ eDa ⁻¹' (Ca ∩ F a n)
  have heDa : IsEmbedding eDa := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hKcov : ⋃ n, K n = univ := eq_univ_of_forall fun z ↦ by
    have hzDa : z.val ∈ (Subtype.val : G → X) ⁻¹' Ca := by rw [hCa_eq]; exact z.property
    have hzHa : z.val.val ∈ ⋃ n, F a n := by rw [hFH a]; exact hVGcl a z.property
    obtain ⟨n, hzF⟩ := mem_iUnion.1 hzHa; exact mem_iUnion.2 ⟨n, hzDa, hzF⟩
  refine hasCoveringDimLT_of_countable_isClosed_cover
    (fun n ↦ (hCac.inter (hFc a n)).preimage heDa.continuous) hKcov fun n ↦ ?_
  have heK : IsEmbedding (eDa ∘ (Subtype.val : K n → D a)) := heDa.comp IsEmbedding.subtypeVal
  have hrng : range (eDa ∘ (Subtype.val : K n → D a)) = Ca ∩ F a n := Set.ext fun x ↦
    ⟨by rintro ⟨w, rfl⟩; exact w.property, fun ⟨hxCa, hxF⟩ ↦ by
      have hxH : x ∈ H a := by rw [← hFH a]; exact mem_iUnion.2 ⟨n, hxF⟩
      have hxG : x ∈ G := by rw [← hHG]; exact mem_iUnion.2 ⟨a, hxH⟩
      have hxDa : (⟨x, hxG⟩ : G) ∈ D a := by rw [← hCa_eq]; exact hxCa
      exact ⟨⟨⟨⟨x, hxG⟩, hxDa⟩, hxCa, hxF⟩, rfl⟩⟩
  exact (heK.toHomeomorph.trans (Homeomorph.setCongr hrng)).hasCoveringDimLT m |>.2
    ((hCac.inter (hFc a n)).hasCoveringDimLT hX)

/-- **Dowker's subspace monotonicity theorem** (`coveringDim` form): $\dim M \le \dim X$. -/
theorem coveringDim_subtype_le (M : Set X) : coveringDim M ≤ coveringDim X :=
  (forall_set_coveringDim_le_iff_forall_isOpen.2 fun _ hG ↦ coveringDim_le_of_isEmpty_of_forall_nat
    (fun hb ↦ ⟨fun x ↦ (coveringDim_eq_bot_iff.1 hb).false x.val⟩) fun _ hn ↦
    hasCoveringDimLT_isOpen_of_totallyNormalSpace hG (coveringDim_le_iff.1 hn.le)) M

/-- **Dowker's subspace monotonicity theorem** (`HasCoveringDimLT` form). -/
theorem hasCoveringDimLT_subtype (M : Set X) {m : ℕ} (h : HasCoveringDimLT X m) :
    HasCoveringDimLT M m :=
  coveringDim_lt_iff.1 ((coveringDim_subtype_le M).trans_lt (coveringDim_lt_iff.2 h))

/-- **Dowker's subspace monotonicity theorem** (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_subtype (M : Set X) {n : ℕ} (h : HasCoveringDimLE X n) :
    HasCoveringDimLE M n := hasCoveringDimLT_subtype M h

/-- Topological embeddings into totally normal spaces pull back `HasCoveringDimLT`. -/
theorem Topology.IsEmbedding.hasCoveringDimLT {e : Z → X} (he : IsEmbedding e) {m : ℕ}
    (h : HasCoveringDimLT X m) : HasCoveringDimLT Z m :=
  (he.toHomeomorph.hasCoveringDimLT m).2 (hasCoveringDimLT_subtype (range e) h)

/-- Topological embeddings into totally normal spaces pull back `HasCoveringDimLE`. -/
theorem Topology.IsEmbedding.hasCoveringDimLE {e : Z → X} (he : IsEmbedding e) {n : ℕ}
    (h : HasCoveringDimLE X n) : HasCoveringDimLE Z n := he.hasCoveringDimLT h

/-- Topological embeddings into totally normal spaces do not increase `coveringDim`. -/
theorem Topology.IsEmbedding.coveringDim_le {e : Z → X} (he : IsEmbedding e) :
    coveringDim Z ≤ coveringDim X :=
  he.toHomeomorph.coveringDim_congr.trans_le (coveringDim_subtype_le (range e))

/-- On totally normal $X$, $\dim X = \max(\dim F, \dim(F^c))$ for closed $F \subseteq X$. -/
theorem coveringDim_eq_max_of_isClosed {F : Set X} (hF : IsClosed F) :
    coveringDim X = max (coveringDim F) (coveringDim (Fᶜ : Set X)) :=
  (coveringDim_le_max_of_isClosed hF).antisymm
    (max_le (coveringDim_subtype_le F) (coveringDim_subtype_le Fᶜ))

/-- On totally normal $X$, $\dim X = \max(\dim U, \dim(U^c))$ for open $U \subseteq X$. -/
theorem coveringDim_eq_max_of_isOpen {U : Set X} (hU : IsOpen U) :
    coveringDim X = max (coveringDim U) (coveringDim (Uᶜ : Set X)) :=
  (coveringDim_le_max_of_isOpen hU).antisymm
    (max_le (coveringDim_subtype_le U) (coveringDim_subtype_le Uᶜ))
end SubspaceMonotonicity
end TotallyNormal
