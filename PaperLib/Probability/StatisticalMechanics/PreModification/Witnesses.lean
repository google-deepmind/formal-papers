module

public import PaperLib.Probability.StatisticalMechanics.PreModification.Existence
public import PaperLib.Probability.StatisticalMechanics.PreModification.GlobalMarkov

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pre-Modification Existence, Global Markov Uniqueness, and Separating Witnesses

Combined DLR existence, uniqueness, and global cylinder Markov theorem for locally finite
hypergraph pre-modification specifications
(`exists_unique_isVolDLRCompatible_isCylinderGlobalMarkov`) and infinite Boolean, uncountable
real-spin, and local-not-global separating witnesses on `ℕ → Bool`.

## Main declarations

* `ProbabilityTheory.exists_unique_isVolDLRCompatible_isCylinderGlobalMarkov`: combined existence,
  uniqueness, and global cylinder Markov property under `preModDobrushinBound ≤ c < 1`.
* `ProbabilityTheory.exists_nontrivial_preMod_existence_globalMarkov_witness`: infinite 3-uniform
  locally finite hypergraph witness on `ℕ → Bool` with non-constant weights and unique globally
  Markov measure.
* `ProbabilityTheory.exists_nontrivial_uncountable_preMod_existence_witness`: infinite 3-uniform
  witness with uncountable real single-spin space `ℝ` and restricted Lebesgue reference measure.
* `ProbabilityTheory.exists_isCylinderLocalMarkov_not_isCylinderGlobalMarkov_witness`: locally
  finite hypergraph with finite edges and a measure on `ℕ → Bool` that satisfies
  `IsCylinderLocalMarkov` yet fails `IsCylinderGlobalMarkov`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace ProbabilityTheory

/-! ### Combined existence, uniqueness, and global Markov theorem -/

section Combined

/-- Under `IsPreModWeights H h m M` and uniform Dobrushin bound `preModDobrushinBound ≤ c < 1` on
a countable vertex set `V` and standard Borel spin space `S`, `preModKernel H hH h χ` admits a
unique DLR-compatible probability measure `μ`, and `μ` satisfies `IsCylinderGlobalMarkov H μ`. -/
theorem exists_unique_isVolDLRCompatible_isCylinderGlobalMarkov {V S : Type*} [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {H : Hypergraph V} (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (hdob : ∃ c < 1, ∀ x : V, preModDobrushinBound H hH hfin m M x ≤ c) :
    ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ ∧ IsCylinderGlobalMarkov H μ ∧
      ∀ μ' : Measure (V → S), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  obtain ⟨μ, hμ_prob, hμ_dlr⟩ := exists_isVolDLRCompatible_preModKernel hH hfin hw χ
  refine ⟨μ, hμ_prob, hμ_dlr,
    isCylinderGlobalMarkov_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound
      hH hfin hw χ hdob hμ_dlr, fun μ' _ hμ'_dlr ↦ ?_⟩
  exact eq_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound hH hfin hw χ hdob
    hμ'_dlr hμ_dlr

end Combined

/-! ### Positive and separating witnesses -/

section Witnesses

private def block3 (n : ℕ) : Set ℕ := {3 * n, 3 * n + 1, 3 * n + 2}

private lemma mem_block3_iff (n k : ℕ) : k ∈ block3 n ↔ k / 3 = n := by
  simp only [block3, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private def block3Hypergraph : Hypergraph ℕ :=
  ⟨Set.univ, Set.range block3, fun _ _ ↦ Set.subset_univ _⟩

private lemma isLocallyFinite_block3Hypergraph : block3Hypergraph.IsLocallyFinite := fun v ↦
  (Set.finite_singleton (block3 (v / 3))).subset fun _ ⟨⟨n, hn⟩, hv⟩ ↦ by
    rw [← hn] at hv ⊢
    simp [(mem_block3_iff n v).mp hv]

private lemma finite_edges_block3Hypergraph : ∀ e ∈ E(block3Hypergraph), e.Finite :=
  fun _ ⟨_, hn⟩ ↦ hn ▸ ((Set.finite_singleton _).insert _ |>.insert _)

private lemma card_edgeVertexFinset_block3Hypergraph (e : ↥E(block3Hypergraph)) :
    (block3Hypergraph.edgeVertexFinset finite_edges_block3Hypergraph e).card = 3 := by
  rcases e with ⟨e, ⟨n, rfl⟩⟩
  rw [show block3Hypergraph.edgeVertexFinset finite_edges_block3Hypergraph
        ⟨block3 n, ⟨n, rfl⟩⟩ = {3 * n, 3 * n + 1, 3 * n + 2} from
    Finset.ext fun k ↦ by simp [block3Hypergraph.mem_edgeVertexFinset_iff, block3],
    Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private lemma preModDobrushinBound_block3Hypergraph_le
    (m M : ↥E(block3Hypergraph) → ℝ≥0) (hm : ∀ e, m e = 1) (hM : ∀ e, M e = 5 / 4) (x : ℕ) :
    preModDobrushinBound block3Hypergraph isLocallyFinite_block3Hypergraph
      finite_edges_block3Hypergraph m M x ≤ (1 / 2 : ℝ) := by
  have hinc : block3Hypergraph.incEdgesSubFinset isLocallyFinite_block3Hypergraph x =
      {⟨block3 (x / 3), ⟨x / 3, rfl⟩⟩} := by
    ext ⟨e, ⟨n, rfl⟩⟩
    rw [block3Hypergraph.mem_incEdgesSubFinset_iff, Finset.mem_singleton, mem_block3_iff n x]
    exact ⟨fun hnx ↦ by subst hnx; rfl, fun heq ↦ (mem_block3_iff n x).mp <| by
      have hval := congrArg Subtype.val heq
      simp only at hval
      rw [hval]
      exact (mem_block3_iff _ _).mpr rfl⟩
  rw [preModDobrushinBound_def, hinc, Finset.sum_singleton,
    card_edgeVertexFinset_block3Hypergraph, preModLogOsc_def, hm, hM]
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 4 : ℝ))
  norm_num at h1 ⊢; linarith

private lemma isPreModWeights_block3_target {S : Type*} [MeasurableSpace S]
    (T : Set S) (hT : MeasurableSet T) :
    let h : ↥E(block3Hypergraph) → (ℕ → S) → ℝ≥0 := fun e σ ↦
      @ite ℝ≥0 (∀ k ∈ e.val, σ k ∈ T) (Classical.propDecidable _) (5 / 4 : ℝ≥0) 1
    IsPreModWeights block3Hypergraph h (fun _ ↦ 1) (fun _ ↦ 5 / 4) := by
  intro h
  refine ⟨fun e ↦ ?_, fun _ ↦ zero_lt_one, fun e σ ↦ ?_⟩
  · have hs : MeasurableSet[cylinderEvents (X := fun _ : ℕ ↦ S) e.val]
        {σ : ℕ → S | ∀ k ∈ e.val, σ k ∈ T} := by
      rw [show {σ : ℕ → S | ∀ k ∈ e.val, σ k ∈ T} =
        ⋂ k ∈ e.val, (fun σ : ℕ → S ↦ σ k) ⁻¹' T by ext; simp]
      exact MeasurableSet.biInter
          (finite_edges_block3Hypergraph e.val e.property).countable fun k hk ↦
        measurable_cylinderEvent_apply hk hT
    rw [show h e = ({σ : ℕ → S | ∀ k ∈ e.val, σ k ∈ T}).indicator (fun _ ↦ (5 / 4 : ℝ≥0)) +
        ({σ : ℕ → S | ∀ k ∈ e.val, σ k ∈ T}ᶜ).indicator (fun _ ↦ (1 : ℝ≥0)) from
      funext fun σ ↦ by
        dsimp only [h, Pi.add_apply]; split_ifs with hσ
        · rw [Set.indicator_of_mem hσ, Set.indicator_of_notMem (not_not.mpr hσ), add_zero]
        · rw [Set.indicator_of_notMem hσ, Set.indicator_of_mem hσ, zero_add]]
    exact (Measurable.indicator measurable_const hs).add
      (Measurable.indicator measurable_const hs.compl)
  · dsimp only [h]; split_ifs
    · exact ⟨NNReal.coe_le_coe.mp (by norm_num), le_rfl⟩
    · exact ⟨le_rfl, NNReal.coe_le_coe.mp (by norm_num)⟩

private noncomputable def twoStateMeasure {α : Type*} [MeasurableSpace α] (x y : α) : Measure α :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y

private lemma isProbabilityMeasure_twoStateMeasure {α : Type*} [MeasurableSpace α] (x y : α) :
    IsProbabilityMeasure (twoStateMeasure x y) := ⟨by
  simp only [twoStateMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma twoStateMeasure_compl_pair_eq_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x y : α) :
    twoStateMeasure x y ({x, y} : Set α)ᶜ = 0 := by
  have hm : MeasurableSet ({x, y} : Set α)ᶜ :=
    ((measurableSet_singleton y).insert x).compl
  have hx : x ∉ ({x, y} : Set α)ᶜ := not_not.mpr (Or.inl rfl)
  have hy : y ∉ ({x, y} : Set α)ᶜ := not_not.mpr (Or.inr rfl)
  simp only [twoStateMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' x hm, Measure.dirac_apply' y hm,
    Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, mul_zero, add_zero]

/-- Infinite 3-uniform locally finite hypergraph witness on `ℕ → Bool` (`Nontrivial (ℕ → Bool)`):
non-constant `IsPreModWeights` satisfying `preModDobrushinBound ≤ 1 / 2 < 1`, admitting a unique
DLR-compatible measure `μ` that satisfies `IsCylinderGlobalMarkov`. -/
theorem exists_nontrivial_preMod_existence_globalMarkov_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (H : Hypergraph ℕ) (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
        (h : ↥E(H) → (ℕ → Bool) → ℝ≥0) (m M : ↥E(H) → ℝ≥0)
        (χ : Measure Bool) (_ : IsProbabilityMeasure χ)
        (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ),
        (∀ e : ↥E(H), (H.edgeVertexFinset hfin e).card = 3) ∧
        (∃ e : ↥E(H), ∃ σ σ' : ℕ → Bool, h e σ ≠ h e σ') ∧
        IsPreModWeights H h m M ∧
        (∃ c < 1, ∀ x : ℕ, preModDobrushinBound H hH hfin m M x ≤ c) ∧
        IsVolDLRCompatible (preModKernel H hH h χ) μ ∧
        IsCylinderGlobalMarkov H μ ∧
        ∀ μ' : Measure (ℕ → Bool), IsProbabilityMeasure μ' →
          IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  let χ : Measure Bool := twoStateMeasure true false
  have hχ : IsProbabilityMeasure χ := isProbabilityMeasure_twoStateMeasure true false
  let h : ↥E(block3Hypergraph) → (ℕ → Bool) → ℝ≥0 := fun e σ ↦
    @ite ℝ≥0 (∀ k ∈ e.val, σ k ∈ ({true} : Set Bool)) (Classical.propDecidable _) (5 / 4 : ℝ≥0) 1
  let m : ↥E(block3Hypergraph) → ℝ≥0 := fun _ ↦ 1
  let M : ↥E(block3Hypergraph) → ℝ≥0 := fun _ ↦ 5 / 4
  have hw : IsPreModWeights block3Hypergraph h m M :=
    isPreModWeights_block3_target {true} (measurableSet_singleton true)
  have hdob : ∃ c < 1, ∀ x : ℕ, preModDobrushinBound block3Hypergraph
      isLocallyFinite_block3Hypergraph finite_edges_block3Hypergraph m M x ≤ c :=
    ⟨1 / 2, by norm_num,
      preModDobrushinBound_block3Hypergraph_le m M (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  obtain ⟨μ, hμ_prob, hμ_dlr, hμ_gm, hμ_uniq⟩ :=
    exists_unique_isVolDLRCompatible_isCylinderGlobalMarkov
      isLocallyFinite_block3Hypergraph finite_edges_block3Hypergraph hw χ hdob
  have hnc : ∃ e : ↥E(block3Hypergraph), ∃ σ σ' : ℕ → Bool, h e σ ≠ h e σ' :=
    ⟨⟨block3 0, ⟨0, rfl⟩⟩, fun _ ↦ true, fun _ ↦ false, fun heq ↦ by
      have h1 : h ⟨block3 0, ⟨0, rfl⟩⟩ (fun _ ↦ true) = 5 / 4 := by
        dsimp only [h]
        split_ifs with h0
        · rfl
        · exact (h0 fun _ _ ↦ rfl).elim
      have h2 : h ⟨block3 0, ⟨0, rfl⟩⟩ (fun _ ↦ false) = 1 := by
        dsimp only [h]
        split_ifs with h0
        · exact (Bool.false_ne_true (Set.mem_singleton_iff.mp (h0 0 (by simp [block3])))).elim
        · rfl
      rw [h1, h2] at heq
      norm_num at heq⟩
  exact ⟨inferInstance, block3Hypergraph, isLocallyFinite_block3Hypergraph,
    finite_edges_block3Hypergraph, h, m, M, χ, hχ, μ, hμ_prob,
    card_edgeVertexFinset_block3Hypergraph, hnc, hw, hdob, hμ_dlr, hμ_gm, hμ_uniq⟩

/-- Uncountable continuous real-spin positive witness: infinite 3-uniform locally finite hypergraph
on `ℕ → ℝ` (`¬ (Set.univ : Set ℝ).Countable`) with normalized Lebesgue measure on `[0, 1]`,
non-constant `IsPreModWeights`, `preModDobrushinBound ≤ 1 / 2 < 1`, and a unique globally Markov
DLR measure. -/
theorem exists_nontrivial_uncountable_preMod_existence_witness :
    ¬ (Set.univ : Set ℝ).Countable ∧
      ∃ (H : Hypergraph ℕ) (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
        (h : ↥E(H) → (ℕ → ℝ) → ℝ≥0) (m M : ↥E(H) → ℝ≥0)
        (χ : Measure ℝ) (_ : IsProbabilityMeasure χ)
        (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ),
        (∀ e : ↥E(H), (H.edgeVertexFinset hfin e).card = 3) ∧
        (∃ e : ↥E(H), ∃ σ σ' : ℕ → ℝ, h e σ ≠ h e σ') ∧
        IsPreModWeights H h m M ∧
        (∃ c < 1, ∀ x : ℕ, preModDobrushinBound H hH hfin m M x ≤ c) ∧
        IsVolDLRCompatible (preModKernel H hH h χ) μ ∧
        IsCylinderGlobalMarkov H μ ∧
        ∀ μ' : Measure (ℕ → ℝ), IsProbabilityMeasure μ' →
          IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  let χ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hχ : IsProbabilityMeasure χ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]⟩
  let h : ↥E(block3Hypergraph) → (ℕ → ℝ) → ℝ≥0 := fun e σ ↦
    @ite ℝ≥0 (∀ k ∈ e.val, σ k ∈ Set.Icc (0 : ℝ) (1 / 2)) (Classical.propDecidable _)
      (5 / 4 : ℝ≥0) 1
  let m : ↥E(block3Hypergraph) → ℝ≥0 := fun _ ↦ 1
  let M : ↥E(block3Hypergraph) → ℝ≥0 := fun _ ↦ 5 / 4
  have hw : IsPreModWeights block3Hypergraph h m M :=
    isPreModWeights_block3_target (Set.Icc (0 : ℝ) (1 / 2)) measurableSet_Icc
  have hdob : ∃ c < 1, ∀ x : ℕ, preModDobrushinBound block3Hypergraph
      isLocallyFinite_block3Hypergraph finite_edges_block3Hypergraph m M x ≤ c :=
    ⟨1 / 2, by norm_num,
      preModDobrushinBound_block3Hypergraph_le m M (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  obtain ⟨μ, hμ_prob, hμ_dlr, hμ_gm, hμ_uniq⟩ :=
    exists_unique_isVolDLRCompatible_isCylinderGlobalMarkov
      isLocallyFinite_block3Hypergraph finite_edges_block3Hypergraph hw χ hdob
  have hnc : ∃ e : ↥E(block3Hypergraph), ∃ σ σ' : ℕ → ℝ, h e σ ≠ h e σ' :=
    ⟨⟨block3 0, ⟨0, rfl⟩⟩, fun _ ↦ 0, fun _ ↦ 2, fun heq ↦ by
      have h1 : h ⟨block3 0, ⟨0, rfl⟩⟩ (fun _ ↦ 0) = 5 / 4 := by
        dsimp only [h]
        split_ifs with h0
        · rfl
        · exact (h0 fun _ _ ↦ ⟨le_rfl, by norm_num⟩).elim
      have h2 : h ⟨block3 0, ⟨0, rfl⟩⟩ (fun _ ↦ 2) = 1 := by
        dsimp only [h]
        split_ifs with h0
        · have := (h0 0 (by simp [block3])).2
          norm_num at this
        · rfl
      rw [h1, h2] at heq
      norm_num at heq⟩
  exact ⟨Cardinal.not_countable_real, block3Hypergraph, isLocallyFinite_block3Hypergraph,
    finite_edges_block3Hypergraph, h, m, M, χ, hχ, μ, hμ_prob,
    card_edgeVertexFinset_block3Hypergraph, hnc, hw, hdob, hμ_dlr, hμ_gm, hμ_uniq⟩

private lemma indicator_one_eq_of_eqOn_cylinderEvents_set {V S : Type*} [MeasurableSpace S]
    {Δ : Set V} {E : Set (V → S)}
    (hE : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] E) {η ζ : V → S}
    (heq : ∀ k ∈ Δ, η k = ζ k) :
    E.indicator (1 : (V → S) → ℝ) η = E.indicator (1 : (V → S) → ℝ) ζ := by
  have hE' : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : V → S) (k : Δ) ↦ ξ k.val) inferInstance] E :=
    cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) Δ ▸ hE
  obtain ⟨B, _, rfl⟩ := hE'
  have hr : (fun k : Δ ↦ η k.val) = fun k : Δ ↦ ζ k.val := funext fun k ↦ heq k.val k.property
  exact indicator_const_eq_indicator_const (by simp [Set.mem_preimage, hr])

/-- Separation witness under standard Lean axioms showing `IsCylinderLocalMarkov H μ` does not
imply `IsCylinderGlobalMarkov H μ`: an infinite parity-split hypergraph on `ℕ` (edges `{n, n + 2}`)
with the symmetric bimodal measure `(1/2) δ_true + (1/2) δ_false` on `ℕ → Bool`. -/
theorem exists_isCylinderLocalMarkov_not_isCylinderGlobalMarkov_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (H : Hypergraph ℕ) (μ : Measure (ℕ → Bool)),
        H.IsLocallyFinite ∧ (∀ e ∈ E(H), e.Finite) ∧ IsProbabilityMeasure μ ∧
          IsCylinderLocalMarkov H μ ∧ ¬ IsCylinderGlobalMarkov H μ := by
  let H : Hypergraph ℕ :=
    ⟨Set.univ, Set.range fun n : ℕ ↦ ({n, n + 2} : Set ℕ), fun _ _ ↦ Set.subset_univ _⟩
  have hH : H.IsLocallyFinite := fun v ↦
    ({({v, v + 2} : Set ℕ), ({v - 2, v} : Set ℕ)} : Set (Set ℕ)).toFinite.subset
      fun e ⟨⟨n, hn⟩, hve⟩ ↦ by
        rw [← hn] at hve ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hve ⊢
        rcases hve with rfl | hvn2
        · exact Or.inl rfl
        · right; rw [hvn2, Nat.add_sub_cancel]
  have hfin : ∀ e ∈ E(H), e.Finite := fun _ ⟨_, hn⟩ ↦
    hn ▸ (Set.finite_singleton _).insert _
  let σT : ℕ → Bool := fun _ ↦ true
  let σF : ℕ → Bool := fun _ ↦ false
  let μ : Measure (ℕ → Bool) := twoStateMeasure σT σF
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_twoStateMeasure σT σF
  have hlocal : IsCylinderLocalMarkov H μ := by
    intro Λ A hA
    have hm_ext : cylinderEvents (X := fun _ : ℕ ↦ Bool) (Λ : Set ℕ)ᶜ ≤ MeasurableSpace.pi :=
      cylinderEvents_le_pi
    have hm_bdry : cylinderEvents (X := fun _ : ℕ ↦ Bool) (H.vertexBoundary (Λ : Set ℕ)) ≤
        MeasurableSpace.pi := cylinderEvents_le_pi
    by_cases hΛne : Λ.Nonempty
    · let m₀ := Λ.max' hΛne
      have hm₀Λ : m₀ ∈ Λ := Λ.max'_mem hΛne
      have hm2_not : m₀ + 2 ∉ (Λ : Set ℕ) := fun hmem ↦ by
        have hle := Λ.le_max' (m₀ + 2) hmem
        omega
      have hm2_bdry : m₀ + 2 ∈ H.vertexBoundary (Λ : Set ℕ) :=
        ⟨hm2_not, m₀, hm₀Λ, {m₀, m₀ + 2}, ⟨m₀, rfl⟩, Or.inl rfl, Or.inr rfl⟩
      let fA : (ℕ → Bool) → ℝ := fun σ ↦
        if σ (m₀ + 2) then A.indicator (1 : (ℕ → Bool) → ℝ) σT
        else A.indicator (1 : (ℕ → Bool) → ℝ) σF
      have hfA_mbdry : Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool)
          (H.vertexBoundary (Λ : Set ℕ))] fA := by
        let S₀ : Set (ℕ → Bool) := (fun σ : ℕ → Bool ↦ σ (m₀ + 2)) ⁻¹' {true}
        have hS₀ : MeasurableSet[cylinderEvents (X := fun _ : ℕ ↦ Bool)
            (H.vertexBoundary (Λ : Set ℕ))] S₀ :=
          measurable_cylinderEvent_apply hm2_bdry (measurableSet_singleton true)
        rw [show fA = S₀.indicator (fun _ ↦ A.indicator (1 : (ℕ → Bool) → ℝ) σT) +
            S₀ᶜ.indicator (fun _ ↦ A.indicator (1 : (ℕ → Bool) → ℝ) σF) from
          funext fun σ ↦ by
            dsimp only [fA, Pi.add_apply, S₀]
            by_cases hσ : σ (m₀ + 2) = true
            · simp only [hσ, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff,
                Set.indicator_of_mem, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
                Set.indicator_of_notMem, add_zero]
            · have hmf : σ (m₀ + 2) = false := Bool.eq_false_iff.mpr hσ
              simp only [hmf, Bool.false_eq_true, ↓reduceIte, Set.mem_preimage,
                Set.mem_singleton_iff, not_false_eq_true, Set.indicator_of_notMem,
                Set.mem_compl_iff, Set.indicator_of_mem, zero_add]]
        exact (Measurable.indicator measurable_const hS₀).add
          (Measurable.indicator measurable_const hS₀.compl)
      have hfA_mext : Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool) (Λ : Set ℕ)ᶜ] fA :=
        hfA_mbdry.mono (cylinderEvents_mono (H.vertexBoundary_subset_compl _)) le_rfl
      have hae_fA : fA =ᵐ[μ] A.indicator (1 : (ℕ → Bool) → ℝ) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {σ : ℕ → Bool | fA σ ≠ A.indicator (1 : (ℕ → Bool) → ℝ) σ} ⊆
            ({σT, σF} : Set (ℕ → Bool))ᶜ := by
          intro σ hne hmem
          rcases hmem with rfl | rfl
          · exact hne (by simp [fA, σT])
          · exact hne (by simp [fA, σF])
        exact measure_mono_null hsub (twoStateMeasure_compl_pair_eq_zero σT σF)
      have h_ce_eq := condExp_congr_ae (m := cylinderEvents (X := fun _ : ℕ ↦ Bool) (Λ : Set ℕ)ᶜ)
        hae_fA.symm
      have h_ce_eq2 := condExp_congr_ae
        (m := cylinderEvents (X := fun _ : ℕ ↦ Bool) (H.vertexBoundary (Λ : Set ℕ))) hae_fA.symm
      have hfA_int : Integrable fA μ := Integrable.of_bound
        (hfA_mext.mono hm_ext le_rfl).stronglyMeasurable.aestronglyMeasurable 1
        (Eventually.of_forall fun σ ↦ by
          dsimp only [fA]; split_ifs
          · by_cases hσ : σT ∈ A <;> simp [hσ]
          · by_cases hσ : σF ∈ A <;> simp [hσ])
      have h1 : μ[fA | cylinderEvents (X := fun _ : ℕ ↦ Bool) (Λ : Set ℕ)ᶜ] = fA :=
        condExp_of_stronglyMeasurable hm_ext hfA_mext.stronglyMeasurable hfA_int
      have h2 : μ[fA | cylinderEvents (X := fun _ : ℕ ↦ Bool) (H.vertexBoundary (Λ : Set ℕ))] =
          fA :=
        condExp_of_stronglyMeasurable hm_bdry hfA_mbdry.stronglyMeasurable hfA_int
      exact h_ce_eq.trans (EventuallyEq.of_eq (h1.trans h2.symm)) |>.trans h_ce_eq2.symm
    · have hΛempty : Λ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΛne
      subst hΛempty
      have hconst : A.indicator (1 : (ℕ → Bool) → ℝ) = fun _ ↦
          A.indicator (1 : (ℕ → Bool) → ℝ) σT := funext fun σ ↦
        indicator_one_eq_of_eqOn_cylinderEvents_set hA fun _ hk ↦ False.elim (by simp at hk)
      let c := A.indicator (1 : (ℕ → Bool) → ℝ) σT
      have hc_ext : μ[A.indicator (1 : (ℕ → Bool) → ℝ) |
          cylinderEvents (X := fun _ : ℕ ↦ Bool) ((∅ : Finset ℕ) : Set ℕ)ᶜ] = fun _ ↦ c := by
        rw [hconst]
        exact condExp_of_stronglyMeasurable hm_ext
          (measurable_const :
            Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool) _] _).stronglyMeasurable
          (integrable_const c)
      have hc_bdry : μ[A.indicator (1 : (ℕ → Bool) → ℝ) |
          cylinderEvents (X := fun _ : ℕ ↦ Bool) (H.vertexBoundary ((∅ : Finset ℕ) : Set ℕ))] =
          fun _ ↦ c := by
        rw [hconst]
        exact condExp_of_stronglyMeasurable hm_bdry
          (measurable_const :
            Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool) _] _).stronglyMeasurable
          (integrable_const c)
      rw [hc_ext, hc_bdry]
  refine ⟨inferInstance, H, μ, hH, hfin, hμ, hlocal, fun hglobal ↦ ?_⟩
  let Δ : Set ℕ := {k : ℕ | Even k}
  let A : Set (ℕ → Bool) := (fun σ : ℕ → Bool ↦ σ 0) ⁻¹' {true}
  have h0Δ : (0 : ℕ) ∈ Δ := ⟨0, rfl⟩
  have hA : MeasurableSet[cylinderEvents (X := fun _ : ℕ ↦ Bool) Δ] A :=
    measurable_cylinderEvent_apply h0Δ (measurableSet_singleton true)
  have hbdry : H.vertexBoundary Δ = ∅ := by
    ext y
    simp only [Hypergraph.mem_vertexBoundary_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_exists]
    intro hyΔ x hxΔ e he hxe hye
    rcases he with ⟨n, rfl⟩
    have hpar : Even x ↔ Even y := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxe hye
      rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl <;>
        simp [Nat.even_add, iff_self]
    exact hyΔ (hpar.mp hxΔ)
  have h_ae := hglobal Δ A hA
  rw [hbdry] at h_ae
  let g_ext := μ[A.indicator (1 : (ℕ → Bool) → ℝ) | cylinderEvents (X := fun _ : ℕ ↦ Bool) Δᶜ]
  let g_bdry := μ[A.indicator (1 : (ℕ → Bool) → ℝ) | cylinderEvents (X := fun _ : ℕ ↦ Bool) ∅]
  have h1Δc : (1 : ℕ) ∈ Δᶜ := by simp [Δ]
  let S₁ : Set (ℕ → Bool) := (fun σ : ℕ → Bool ↦ σ 1) ⁻¹' {true}
  have hS₁ : MeasurableSet[cylinderEvents (X := fun _ : ℕ ↦ Bool) Δᶜ] S₁ :=
    measurable_cylinderEvent_apply h1Δc (measurableSet_singleton true)
  have hae_A_S₁ : A.indicator (1 : (ℕ → Bool) → ℝ) =ᵐ[μ] S₁.indicator 1 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {σ : ℕ → Bool | A.indicator (1 : (ℕ → Bool) → ℝ) σ ≠ S₁.indicator 1 σ} ⊆
        ({σT, σF} : Set (ℕ → Bool))ᶜ := by
      intro σ hne hmem
      rcases hmem with rfl | rfl
      · exact hne (by simp [A, S₁, σT])
      · exact hne (by simp [A, S₁, σF])
    exact measure_mono_null hsub (twoStateMeasure_compl_pair_eq_zero σT σF)
  have hg_ext_eq : g_ext =ᵐ[μ] S₁.indicator 1 := by
    have h1 := condExp_congr_ae (m := cylinderEvents (X := fun _ : ℕ ↦ Bool) Δᶜ) hae_A_S₁
    have hS₁_pi : MeasurableSet S₁ := cylinderEvents_le_pi S₁ hS₁
    have h2 : μ[S₁.indicator (1 : (ℕ → Bool) → ℝ) | cylinderEvents (X := fun _ : ℕ ↦ Bool) Δᶜ] =
        S₁.indicator 1 :=
      condExp_of_stronglyMeasurable cylinderEvents_le_pi
        (measurable_const.indicator hS₁).stronglyMeasurable
        (Integrable.of_bound (measurable_const.indicator hS₁_pi).aestronglyMeasurable
          1 (Eventually.of_forall fun σ ↦ by by_cases hσ : σ ∈ S₁ <;> simp [hσ]))
    exact h1.trans (EventuallyEq.of_eq h2)
  have hconst_bdry : g_bdry σT = g_bdry σF := by
    have hm_g : Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool) ∅] g_bdry :=
      stronglyMeasurable_condExp.measurable
    let B : Set (ℕ → Bool) := g_bdry ⁻¹' {g_bdry σT}
    have hB : MeasurableSet[cylinderEvents (X := fun _ : ℕ ↦ Bool) ∅] B :=
      hm_g (measurableSet_singleton _)
    have hB_const := indicator_one_eq_of_eqOn_cylinderEvents_set hB
      (η := σT) (ζ := σF) fun _ hk ↦ (Set.mem_empty_iff_false _).mp hk |>.elim
    have hσTB : σT ∈ B := rfl
    rw [Set.indicator_of_mem hσTB] at hB_const
    have hσFB : σF ∈ B := by
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at hB_const
      exact one_ne_zero hB_const
    exact (Set.mem_singleton_iff.mp hσFB).symm
  have hμT : μ {σT} ≠ 0 := by
    simp only [μ, twoStateMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton σT), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, mul_one, ne_eq, add_eq_zero, one_div]
    intro h0
    have := h0.1
    norm_num at this
  have hμF : μ {σF} ≠ 0 := by
    simp only [μ, twoStateMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton σF), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, mul_one, ne_eq, add_eq_zero, one_div]
    intro h0
    have := h0.2
    norm_num at this
  have h_all : ∀ᵐ σ ∂μ, S₁.indicator (1 : (ℕ → Bool) → ℝ) σ = g_bdry σ :=
    hg_ext_eq.symm.trans h_ae
  have hmem_of_singleton_ae : ∀ {P : (ℕ → Bool) → Prop}, (∀ᵐ σ ∂μ, P σ) →
      ∀ σ₀, μ {σ₀} ≠ 0 → P σ₀ := fun hae σ₀ hμ₀ ↦ by
    by_contra hnot
    exact hμ₀ (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hae))
  have hT := hmem_of_singleton_ae h_all σT hμT
  have hF := hmem_of_singleton_ae h_all σF hμF
  have hT1 : S₁.indicator (1 : (ℕ → Bool) → ℝ) σT = 1 := Set.indicator_of_mem (rfl : σT ∈ S₁) _
  have hF0 : S₁.indicator (1 : (ℕ → Bool) → ℝ) σF = 0 :=
    Set.indicator_of_notMem (by simp [S₁, σF]) _
  linarith

end Witnesses

end ProbabilityTheory
