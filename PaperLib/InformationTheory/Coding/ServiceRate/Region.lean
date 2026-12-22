module

public import PaperLib.InformationTheory.Coding.ServiceRate.HypergraphLP
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Linear-Code Recovery Hypergraphs and Service Rate Regions

This module defines linear-code recovery sets and minimal recovery sets, constructs the recovery
hypergraph and symbol-subset induced recovery hypergraph (without any auxiliary plotting vertex
`0_k`), defines the service rate region (SRR), and establishes its all-recovery-set equivalence,
polytope geometry, fractional-matching LP bounds, axis-intercept identity, and nontrivial `[3, 2]_2`
binary simplex code witnesses.

## Main declarations

- `TauCeti.IsRecoverySet`, `TauCeti.IsMinimalRecoverySet`,
  `TauCeti.IsMinimalRecoverySet.linearIndepOn`, `TauCeti.exists_subset_isMinimalRecoverySet`,
  `TauCeti.IsMinimalRecoverySet.sum_col_eq`,
  `TauCeti.isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two`: recovery sets, linear independence
  of minimal recovery columns, and exact binary column-sum characterization.
- `TauCeti.RecoveryEdge`, `TauCeti.recoveryHypergraph`, `TauCeti.inducedRecoveryHypergraph`,
  `TauCeti.serviceRateVec`, `TauCeti.serviceRateRegion`, `TauCeti.allRecoveryServiceRateRegion`,
  `TauCeti.allRecoveryServiceRateRegion_eq_serviceRateRegion`: recovery hypergraph, service rate
  region, and unconditional equivalence with arbitrary (non-minimal) recovery-set allocations.
- `TauCeti.nonempty_serviceRateRegion`, `TauCeti.convex_serviceRateRegion`,
  `TauCeti.isCompact_serviceRateRegion`, `TauCeti.isClosed_serviceRateRegion`,
  `TauCeti.isBounded_serviceRateRegion`, `TauCeti.downward_serviceRateRegion`,
  `TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching`,
  `TauCeti.sum_le_matchingNumber_of_mem_serviceRateRegion`,
  `TauCeti.sum_subset_le_inducedMatchingNumber_of_mem_serviceRateRegion`,
  `TauCeti.axisIntercept`, `TauCeti.coordMaxDemand`,
  `TauCeti.axisIntercept_eq_coordMaxDemand`,
  `TauCeti.piSingle_coordMaxDemand_mem_serviceRateRegion`: geometric properties, LP sum bounds,
  and axis-intercept equality.
- `TauCeti.binarySimplexGenMatrix`, `TauCeti.binarySimplex_mem_serviceRateRegion_witnesses`,
  `TauCeti.binarySimplex_not_mem_serviceRateRegion_witness`,
  `TauCeti.binarySimplex_axisIntercept_eq_coordMaxDemand`: nontrivial `[3, 2]_2` binary simplex
  code witnesses.

## References

* Hoang Ly, Emina Soljanin, V. Lalitha, *On the Service Rate Region of Reed-Muller Codes*,
  arXiv:2501.13105 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace TauCeti

/-! ### Linear-code recovery sets and minimal recovery sets -/

section RecoverySets

private lemma mem_span_image_finset_iff {F κ ι : Type*} [Field F]
    {f : ι → (κ → F)} {R : Finset ι} {v : κ → F} :
    v ∈ Submodule.span F (f '' (R : Set ι)) ↔ ∃ c : ι → F, ∑ i ∈ R, c i • f i = v := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨fun k ↦ if k = i then 1 else 0, by simp [Finset.sum_ite_eq', Finset.mem_coe.mp hi]⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a x _ ⟨c, rfl⟩
      exact ⟨a • c, by simp [smul_smul, Finset.smul_sum]⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

variable {F κ ι : Type*} [Field F]

/-- `R : Finset ι` is a *recovery set* for symbol `j : κ` of `G` if `Pi.single j 1` lies in
`Submodule.span F (G.col '' (R : Set ι))`. -/
noncomputable def IsRecoverySet (G : Matrix κ ι F) (j : κ) (R : Finset ι) : Prop :=
  let _ := Classical.decEq κ
  Pi.single j (1 : F) ∈ Submodule.span F (G.col '' (R : Set ι))

/-- Definitional unfolding of `TauCeti.IsRecoverySet`. -/
lemma isRecoverySet_def (G : Matrix κ ι F) (j : κ) (R : Finset ι) :
    IsRecoverySet G j R =
      (let _ := Classical.decEq κ
       Pi.single j (1 : F) ∈ Submodule.span F (G.col '' (R : Set ι))) := rfl

/-- Characterization of `TauCeti.IsRecoverySet` for any decidable equality on `κ`. -/
@[simp, grind =] lemma isRecoverySet_iff [DecidableEq κ] {G : Matrix κ ι F} {j : κ}
    {R : Finset ι} :
    IsRecoverySet G j R ↔ Pi.single j (1 : F) ∈ Submodule.span F (G.col '' (R : Set ι)) := by
  rw [isRecoverySet_def]; congr!

/-- Every recovery set is nonempty. -/
theorem IsRecoverySet.nonempty {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsRecoverySet G j R) : R.Nonempty := by
  classical
  rw [isRecoverySet_iff] at hR
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hR
  have h1 : (Pi.single j (1 : F) : κ → F) j = 0 := congrFun hR j
  simp at h1

/-- Recovery sets are upward-closed under finite subset inclusion. -/
theorem IsRecoverySet.mono {G : Matrix κ ι F} {j : κ} {R₁ R₂ : Finset ι}
    (hsub : R₁ ⊆ R₂) (hR₁ : IsRecoverySet G j R₁) : IsRecoverySet G j R₂ := by
  classical
  rw [isRecoverySet_iff] at hR₁ ⊢
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hR₁

/-- A subset `R` whose columns sum to `Pi.single j 1` is a recovery set for `j`. -/
theorem isRecoverySet_of_sum_col_eq [DecidableEq κ] {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hsum : ∑ i ∈ R, G.col i = Pi.single j (1 : F)) : IsRecoverySet G j R := by
  rw [isRecoverySet_iff, ← hsum]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

/-- Coefficient characterization of `IsRecoverySet`. -/
theorem isRecoverySet_iff_exists_sum_smul [DecidableEq κ] {G : Matrix κ ι F} {j : κ}
    {R : Finset ι} :
    IsRecoverySet G j R ↔ ∃ c : ι → F, ∑ i ∈ R, c i • G.col i = Pi.single j (1 : F) := by
  rw [isRecoverySet_iff, mem_span_image_finset_iff]

/-- `R : Finset ι` is a *minimal recovery set* for `j : κ` if it is a recovery set for `j` and no
proper subset `R' ⊂ R` is a recovery set for `j`. -/
noncomputable def IsMinimalRecoverySet (G : Matrix κ ι F) (j : κ) (R : Finset ι) : Prop :=
  IsRecoverySet G j R ∧ ∀ R' ⊂ R, ¬ IsRecoverySet G j R'

/-- Definitional unfolding of `TauCeti.IsMinimalRecoverySet`. -/
lemma isMinimalRecoverySet_def (G : Matrix κ ι F) (j : κ) (R : Finset ι) :
    IsMinimalRecoverySet G j R = (IsRecoverySet G j R ∧ ∀ R' ⊂ R, ¬ IsRecoverySet G j R') := rfl

/-- Characterization of `TauCeti.IsMinimalRecoverySet`. -/
@[simp, grind =] lemma isMinimalRecoverySet_iff {G : Matrix κ ι F} {j : κ} {R : Finset ι} :
    IsMinimalRecoverySet G j R ↔ IsRecoverySet G j R ∧ ∀ R' ⊂ R, ¬ IsRecoverySet G j R' := Iff.rfl

/-- Every minimal recovery set is a recovery set. -/
theorem IsMinimalRecoverySet.isRecoverySet {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsMinimalRecoverySet G j R) : IsRecoverySet G j R := hR.1

/-- No proper subset of a minimal recovery set is a recovery set. -/
theorem IsMinimalRecoverySet.not_isRecoverySet_ssubset {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsMinimalRecoverySet G j R) {R' : Finset ι} (hss : R' ⊂ R) :
    ¬ IsRecoverySet G j R' := hR.2 R' hss

/-- Every minimal recovery set is nonempty. -/
theorem IsMinimalRecoverySet.nonempty {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsMinimalRecoverySet G j R) : R.Nonempty := hR.isRecoverySet.nonempty

private lemma IsMinimalRecoverySet.coeff_ne_zero {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsMinimalRecoverySet G j R) [DecidableEq κ] {c : ι → F}
    (hc : ∑ i ∈ R, c i • G.col i = Pi.single j (1 : F)) {i : ι} (hi : i ∈ R) : c i ≠ 0 := by
  classical
  intro hci
  apply hR.not_isRecoverySet_ssubset (Finset.erase_ssubset hi)
  rw [isRecoverySet_iff_exists_sum_smul]
  refine ⟨c, ?_⟩
  rw [← Finset.add_sum_erase R (fun k ↦ c k • G.col k) hi, hci, zero_smul, zero_add] at hc
  exact hc

/-- The columns indexed by a minimal recovery set are linearly independent over `F`. -/
theorem IsMinimalRecoverySet.linearIndepOn {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsMinimalRecoverySet G j R) : LinearIndepOn F G.col (R : Set ι) := by
  classical
  rw [linearIndepOn_iff']
  intro s d hs hsum i his
  by_contra hdi
  obtain ⟨c, hc⟩ := isRecoverySet_iff_exists_sum_smul.mp hR.isRecoverySet
  have hiR : i ∈ R := Finset.mem_coe.mp (hs his)
  let d' : ι → F := fun k ↦ if k ∈ s then d k else 0
  have hsum_R : ∑ k ∈ R, d' k • G.col k = 0 := by
    calc ∑ k ∈ R, d' k • G.col k
        = ∑ k ∈ s, d' k • G.col k :=
          (Finset.sum_subset (fun k hk ↦ Finset.mem_coe.mp (hs hk))
            fun k _ hks ↦ by simp [d', hks]).symm
      _ = ∑ k ∈ s, d k • G.col k := Finset.sum_congr rfl fun k hk ↦ by simp [d', hk]
      _ = 0 := hsum
  let c' : ι → F := fun k ↦ c k - (c i / d i) * d' k
  have hc' : ∑ k ∈ R, c' k • G.col k = Pi.single j (1 : F) := by
    calc ∑ k ∈ R, (c k - (c i / d i) * d' k) • G.col k
        = (∑ k ∈ R, c k • G.col k) - (c i / d i) • (∑ k ∈ R, d' k • G.col k) := by
          simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      _ = Pi.single j (1 : F) := by rw [hc, hsum_R, smul_zero, sub_zero]
  exact hR.coeff_ne_zero hc' hiR (by simp [c', d', his, div_mul_cancel₀ _ hdi])

/-- Every recovery set contains at least one minimal recovery set. -/
theorem exists_subset_isMinimalRecoverySet {G : Matrix κ ι F} {j : κ} {R : Finset ι}
    (hR : IsRecoverySet G j R) : ∃ R' ⊆ R, IsMinimalRecoverySet G j R' := by
  induction R using Finset.strongInduction with
  | H R ih =>
    by_cases hmin : ∀ R' ⊂ R, ¬ IsRecoverySet G j R'
    · exact ⟨R, Finset.Subset.refl _, hR, hmin⟩
    · push Not at hmin
      obtain ⟨R', hss, hR'⟩ := hmin
      obtain ⟨R'', hsub, hmin''⟩ := ih R' hss hR'
      exact ⟨R'', hsub.trans hss.subset, hmin''⟩

/-- Over `ZMod 2`, the columns of any minimal recovery set `R` for `j` sum to `Pi.single j 1`. -/
theorem IsMinimalRecoverySet.sum_col_eq [DecidableEq κ] {G : Matrix κ ι (ZMod 2)} {j : κ}
    {R : Finset ι} (hR : IsMinimalRecoverySet G j R) :
    ∑ i ∈ R, G.col i = Pi.single j (1 : ZMod 2) := by
  obtain ⟨c, hc⟩ := isRecoverySet_iff_exists_sum_smul.mp hR.isRecoverySet
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [← hc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hz2 (c i) with h0 | h1
  · exact absurd h0 (hR.coeff_ne_zero hc hi)
  · simp [h1]

/-- Over `ZMod 2`, `R` is a recovery set for `j` if and only if some subset `R' ⊆ R` has column
sum `Pi.single j 1`. -/
theorem isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two [DecidableEq κ]
    {G : Matrix κ ι (ZMod 2)} {j : κ} {R : Finset ι} :
    IsRecoverySet G j R ↔ ∃ R' ⊆ R, ∑ i ∈ R', G.col i = Pi.single j (1 : ZMod 2) :=
  ⟨fun hR ↦ let ⟨R', hsub, hmin⟩ := exists_subset_isMinimalRecoverySet hR
    ⟨R', hsub, hmin.sum_col_eq⟩,
   fun ⟨_, hsub, hsum⟩ ↦ (isRecoverySet_of_sum_col_eq hsum).mono hsub⟩

end RecoverySets

/-! ### Recovery hypergraph, service rate region, and all-recovery equivalence -/

section RecoveryHypergraphAndSRR

variable {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]

omit [Fintype κ] [Fintype ι] in
/-- A *minimal recovery edge* for generator matrix `G : Matrix κ ι F` is a pair `(j, R)` where
`R : Finset ι` is a minimal recovery set for data symbol `j : κ`. -/
abbrev RecoveryEdge (G : Matrix κ ι F) := {p : κ × Finset ι // IsMinimalRecoverySet G p.1 p.2}

/-- The *recovery hypergraph* `recoveryHypergraph G : MultiHypergraph ι (RecoveryEdge G)` on server
vertices `ι` and minimal recovery edges `RecoveryEdge G`, with incidence `e ↦ e.1.2`. No
auxiliary `0_k` vertex is added, so disjoint singleton recovery sets never falsely interfere on a
dummy shared node. -/
noncomputable def recoveryHypergraph (G : Matrix κ ι F) :
    MultiHypergraph ι (RecoveryEdge G) :=
  let _ := Classical.decEq κ
  let _ := Classical.decEq ι
  let _ := Classical.decPred (fun p : κ × Finset ι ↦ IsMinimalRecoverySet G p.1 p.2)
  { verts := Finset.univ
    edges := Finset.univ
    inc := fun e ↦ e.val.2
    inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
    inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }

/-- Definitional unfolding of `TauCeti.recoveryHypergraph`. -/
lemma recoveryHypergraph_def (G : Matrix κ ι F) :
    (recoveryHypergraph G).verts = Finset.univ ∧
      (∀ e : RecoveryEdge G, e ∈ (recoveryHypergraph G).edges) ∧
      ∀ e : RecoveryEdge G, (recoveryHypergraph G).inc e = e.val.2 :=
  ⟨rfl, fun _ ↦ by classical exact Finset.mem_univ _, fun _ ↦ rfl⟩

/-- The vertex set of `recoveryHypergraph G` is `Finset.univ`. -/
@[simp, grind =] lemma recoveryHypergraph_verts (G : Matrix κ ι F) :
    (recoveryHypergraph G).verts = Finset.univ := rfl

/-- The incidence set of an edge `e : RecoveryEdge G` in `recoveryHypergraph G` is `e.1.2`. -/
@[simp, grind =] lemma recoveryHypergraph_inc (G : Matrix κ ι F) (e : RecoveryEdge G) :
    (recoveryHypergraph G).inc e = e.val.2 := rfl

/-- Every `e : RecoveryEdge G` belongs to `(recoveryHypergraph G).edges`. -/
@[simp] lemma mem_recoveryHypergraph_edges (G : Matrix κ ι F) (e : RecoveryEdge G) :
    e ∈ (recoveryHypergraph G).edges := (recoveryHypergraph_def G).2.1 e

/-- Under `[Fintype (RecoveryEdge G)]`, `(recoveryHypergraph G).edges` equals `Finset.univ`. -/
lemma recoveryHypergraph_edges (G : Matrix κ ι F) [Fintype (RecoveryEdge G)] :
    (recoveryHypergraph G).edges = Finset.univ := by ext e; simp

/-- Every hyperedge of `recoveryHypergraph G` is nonempty. -/
theorem recoveryHypergraph_inc_nonempty (G : Matrix κ ι F) :
    ∀ e ∈ (recoveryHypergraph G).edges, ((recoveryHypergraph G).inc e).Nonempty :=
  fun e _ ↦ e.property.nonempty

private lemma incEdges_recoveryHypergraph (G : Matrix κ ι F) (l : ι) :
    (recoveryHypergraph G).incEdges l =
      @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
        (recoveryHypergraph G).edges := by
  ext e
  rw [MultiHypergraph.mem_incEdges_iff, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, hl⟩ ↦ ⟨mem_recoveryHypergraph_edges G e, hl⟩, fun ⟨he, hl⟩ ↦ ⟨he, hl⟩⟩

/-- The *symbol-subset induced recovery hypergraph* `inducedRecoveryHypergraph G I` on the
recovery edges targeting symbols `j ∈ I`. -/
noncomputable def inducedRecoveryHypergraph (G : Matrix κ ι F) (I : Finset κ) :
    MultiHypergraph ι (RecoveryEdge G) :=
  (recoveryHypergraph G).induceEdges
    (@Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 ∈ I) (Classical.decPred _)
      (recoveryHypergraph G).edges)

/-- Definitional unfolding of `TauCeti.inducedRecoveryHypergraph`. -/
lemma inducedRecoveryHypergraph_def (G : Matrix κ ι F) (I : Finset κ) :
    inducedRecoveryHypergraph G I =
      (recoveryHypergraph G).induceEdges
        (@Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 ∈ I) (Classical.decPred _)
          (recoveryHypergraph G).edges) := rfl

/-- Membership characterization of `(inducedRecoveryHypergraph G I).edges`. -/
@[simp, grind =] lemma mem_inducedRecoveryHypergraph_edges_iff {G : Matrix κ ι F}
    {I : Finset κ} {e : RecoveryEdge G} :
    e ∈ (inducedRecoveryHypergraph G I).edges ↔ e.val.1 ∈ I := by
  rw [inducedRecoveryHypergraph_def, MultiHypergraph.mem_induceEdges_edges_iff,
    @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, h⟩ ↦ h.2,
    fun h ↦ ⟨mem_recoveryHypergraph_edges G e, mem_recoveryHypergraph_edges G e, h⟩⟩

/-- Edge-index set of `inducedRecoveryHypergraph G I` under `[Fintype (RecoveryEdge G)]`. -/
lemma inducedRecoveryHypergraph_edges (G : Matrix κ ι F) [Fintype (RecoveryEdge G)]
    (I : Finset κ) :
    (inducedRecoveryHypergraph G I).edges =
      @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 ∈ I) (Classical.decPred _) Finset.univ := by
  ext e; simp [@Finset.mem_filter _ _ (Classical.decPred _)]

/-- Every hyperedge of `inducedRecoveryHypergraph G I` is nonempty. -/
theorem inducedRecoveryHypergraph_inc_nonempty (G : Matrix κ ι F) (I : Finset κ) :
    ∀ e ∈ (inducedRecoveryHypergraph G I).edges,
      ((inducedRecoveryHypergraph G I).inc e).Nonempty := by
  intro e he
  rw [inducedRecoveryHypergraph_def, MultiHypergraph.induceEdges_inc_of_mem he]
  exact e.property.nonempty

/-- LP strong duality on `inducedRecoveryHypergraph G I`: `ν*(H_I) = τ*(H_I)`. -/
theorem matchingNumber_inducedRecoveryHypergraph_eq_vertexCoverNumber (G : Matrix κ ι F)
    (I : Finset κ) :
    (inducedRecoveryHypergraph G I).matchingNumber =
      (inducedRecoveryHypergraph G I).vertexCoverNumber :=
  MultiHypergraph.matchingNumber_eq_vertexCoverNumber (inducedRecoveryHypergraph_inc_nonempty G I)

/-- The fractional matching number of `inducedRecoveryHypergraph G I` is at most that of
`recoveryHypergraph G`. -/
theorem matchingNumber_inducedRecoveryHypergraph_le (G : Matrix κ ι F) (I : Finset κ) :
    (inducedRecoveryHypergraph G I).matchingNumber ≤ (recoveryHypergraph G).matchingNumber :=
  MultiHypergraph.matchingNumber_mono_of_isSubhypergraph
    ((recoveryHypergraph G).isSubhypergraph_induceEdges _) (recoveryHypergraph_inc_nonempty G)

/-- The *service rate vector* `serviceRateVec G w : κ → ℝ` summing `w e` over minimal recovery
edges serving symbol `j`. -/
noncomputable def serviceRateVec (G : Matrix κ ι F) (w : RecoveryEdge G → ℝ) : κ → ℝ :=
  fun j ↦
    ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 = j) (Classical.decPred _)
      (recoveryHypergraph G).edges, w e

/-- Definitional unfolding of `TauCeti.serviceRateVec`. -/
lemma serviceRateVec_def (G : Matrix κ ι F) (w : RecoveryEdge G → ℝ) :
    serviceRateVec G w = fun j ↦
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 = j) (Classical.decPred _)
        (recoveryHypergraph G).edges, w e := rfl

/-- Coordinatewise evaluation of `TauCeti.serviceRateVec`. -/
@[simp, grind =] lemma serviceRateVec_apply (G : Matrix κ ι F) (w : RecoveryEdge G → ℝ) (j : κ) :
    serviceRateVec G w j =
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 = j) (Classical.decPred _)
        (recoveryHypergraph G).edges, w e := rfl

/-- Coordinatewise evaluation of `serviceRateVec` using `Finset.univ` when `Fintype` is given. -/
lemma serviceRateVec_apply_univ (G : Matrix κ ι F) [Fintype (RecoveryEdge G)]
    (w : RecoveryEdge G → ℝ) (j : κ) :
    serviceRateVec G w j =
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 = j) (Classical.decPred _)
        Finset.univ, w e := by
  classical
  rw [serviceRateVec_apply, recoveryHypergraph_edges G]

/-- `serviceRateVec G 0 = 0`. -/
@[simp] lemma serviceRateVec_zero (G : Matrix κ ι F) : serviceRateVec G 0 = 0 := by ext j; simp

/-- `serviceRateVec` is additive in the edge-weight vector. -/
lemma serviceRateVec_add (G : Matrix κ ι F) (w₁ w₂ : RecoveryEdge G → ℝ) :
    serviceRateVec G (w₁ + w₂) = serviceRateVec G w₁ + serviceRateVec G w₂ := by
  ext j; simp [Finset.sum_add_distrib]

/-- `serviceRateVec` is homogeneous in the edge-weight vector. -/
lemma serviceRateVec_smul (G : Matrix κ ι F) (a : ℝ) (w : RecoveryEdge G → ℝ) :
    serviceRateVec G (a • w) = a • serviceRateVec G w := by
  ext j; simp [Finset.mul_sum]

/-- `serviceRateVec G` is continuous on `RecoveryEdge G → ℝ`. -/
theorem continuous_serviceRateVec (G : Matrix κ ι F) : Continuous (serviceRateVec G) := by
  refine continuous_pi fun j ↦ ?_
  simp only [serviceRateVec_apply]
  exact continuous_finsetSum _ fun e _ ↦ continuous_apply e

/-- Summing `serviceRateVec G w` over `I : Finset κ` equals summing `w` over
`(inducedRecoveryHypergraph G I).edges`. -/
lemma sum_serviceRateVec_eq (G : Matrix κ ι F) (w : RecoveryEdge G → ℝ) (I : Finset κ) :
    ∑ j ∈ I, serviceRateVec G w j = ∑ e ∈ (inducedRecoveryHypergraph G I).edges, w e := by
  classical
  have h1 : ∀ j : κ,
      serviceRateVec G w j = ∑ e ∈ (recoveryHypergraph G).edges with e.val.1 = j, w e := fun j ↦ by
    rw [serviceRateVec_apply]
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter] at he₁ he₂
    exact hne (he₁.2.symm.trans he₂.2)

/-- The *service rate region* `serviceRateRegion G μ : Set (κ → ℝ)` of feasible demand vectors `d`
under server capacities `μ : ι → ℝ`. -/
def serviceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) : Set (κ → ℝ) :=
  {d : κ → ℝ | ∃ w : RecoveryEdge G → ℝ,
    (∀ e, 0 ≤ w e) ∧ serviceRateVec G w = d ∧
    ∀ l : ι,
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
        (recoveryHypergraph G).edges, w e ≤ μ l}

/-- Definitional unfolding of `TauCeti.serviceRateRegion`. -/
lemma serviceRateRegion_def (G : Matrix κ ι F) (μ : ι → ℝ) :
    serviceRateRegion G μ =
      {d : κ → ℝ | ∃ w : RecoveryEdge G → ℝ,
        (∀ e, 0 ≤ w e) ∧ serviceRateVec G w = d ∧
        ∀ l : ι,
          ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
            (recoveryHypergraph G).edges, w e ≤ μ l} := rfl

/-- Membership characterization of `TauCeti.serviceRateRegion`. -/
@[simp, grind =] lemma mem_serviceRateRegion_iff {G : Matrix κ ι F} {μ : ι → ℝ} {d : κ → ℝ} :
    d ∈ serviceRateRegion G μ ↔
      ∃ w : RecoveryEdge G → ℝ,
        (∀ e, 0 ≤ w e) ∧ serviceRateVec G w = d ∧
        ∀ l : ι,
          ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
            (recoveryHypergraph G).edges, w e ≤ μ l := Iff.rfl

omit [Fintype κ] [Fintype ι] in
/-- Type of all (not necessarily minimal) recovery pairs `(j, R)` for `G`. -/
abbrev AllRecoveryEdge (G : Matrix κ ι F) := {p : κ × Finset ι // IsRecoverySet G p.1 p.2}

/-- Finite set of all recovery pairs `(j, R)` for `G`. -/
noncomputable def allRecoveryEdgeFinset (G : Matrix κ ι F) : Finset (AllRecoveryEdge G) :=
  let _ := Classical.decEq κ
  let _ := Classical.decEq ι
  let _ := Classical.decPred (fun p : κ × Finset ι ↦ IsRecoverySet G p.1 p.2)
  Finset.univ

/-- Every `p : AllRecoveryEdge G` lies in `allRecoveryEdgeFinset G`. -/
@[simp] lemma mem_allRecoveryEdgeFinset (G : Matrix κ ι F) (p : AllRecoveryEdge G) :
    p ∈ allRecoveryEdgeFinset G := by classical exact Finset.mem_univ _

/-- The service rate vector achieved by a weight assignment over `AllRecoveryEdge G`. -/
noncomputable def allRecoveryServiceRateVec (G : Matrix κ ι F) (w : AllRecoveryEdge G → ℝ) :
    κ → ℝ :=
  fun j ↦
    ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ p.val.1 = j) (Classical.decPred _)
      (allRecoveryEdgeFinset G), w p

/-- Definitional unfolding of `TauCeti.allRecoveryServiceRateVec`. -/
lemma allRecoveryServiceRateVec_def (G : Matrix κ ι F) (w : AllRecoveryEdge G → ℝ) :
    allRecoveryServiceRateVec G w = fun j ↦
      ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ p.val.1 = j) (Classical.decPred _)
        (allRecoveryEdgeFinset G), w p := rfl

/-- Coordinatewise evaluation of `TauCeti.allRecoveryServiceRateVec`. -/
@[simp, grind =] lemma allRecoveryServiceRateVec_apply (G : Matrix κ ι F)
    (w : AllRecoveryEdge G → ℝ) (j : κ) :
    allRecoveryServiceRateVec G w j =
      ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ p.val.1 = j) (Classical.decPred _)
        (allRecoveryEdgeFinset G), w p := rfl

/-- The all-recovery-set service rate region allowing weights on non-minimal recovery sets. -/
def allRecoveryServiceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) : Set (κ → ℝ) :=
  {d : κ → ℝ | ∃ w : AllRecoveryEdge G → ℝ,
    (∀ p, 0 ≤ w p) ∧ allRecoveryServiceRateVec G w = d ∧
    ∀ l : ι,
      ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ l ∈ p.val.2) (Classical.decPred _)
        (allRecoveryEdgeFinset G), w p ≤ μ l}

/-- Definitional unfolding of `TauCeti.allRecoveryServiceRateRegion`. -/
lemma allRecoveryServiceRateRegion_def (G : Matrix κ ι F) (μ : ι → ℝ) :
    allRecoveryServiceRateRegion G μ =
      {d : κ → ℝ | ∃ w : AllRecoveryEdge G → ℝ,
        (∀ p, 0 ≤ w p) ∧ allRecoveryServiceRateVec G w = d ∧
        ∀ l : ι,
          ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ l ∈ p.val.2) (Classical.decPred _)
            (allRecoveryEdgeFinset G), w p ≤ μ l} := rfl

/-- Membership characterization of `TauCeti.allRecoveryServiceRateRegion`. -/
@[simp, grind =] lemma mem_allRecoveryServiceRateRegion_iff {G : Matrix κ ι F} {μ : ι → ℝ}
    {d : κ → ℝ} :
    d ∈ allRecoveryServiceRateRegion G μ ↔
      ∃ w : AllRecoveryEdge G → ℝ,
        (∀ p, 0 ≤ w p) ∧ allRecoveryServiceRateVec G w = d ∧
        ∀ l : ι,
          ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ l ∈ p.val.2) (Classical.decPred _)
            (allRecoveryEdgeFinset G), w p ≤ μ l := Iff.rfl

private lemma sum_fiber_collapse {G : Matrix κ ι F} (minEdge : AllRecoveryEdge G → RecoveryEdge G)
    (wAll : AllRecoveryEdge G → ℝ) (P : RecoveryEdge G → Prop) :
    ∑ e ∈ @Finset.filter (RecoveryEdge G) P (Classical.decPred _) (recoveryHypergraph G).edges,
        (∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ minEdge p = e) (Classical.decPred _)
          (allRecoveryEdgeFinset G), wAll p) =
      ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ P (minEdge p)) (Classical.decPred _)
        (allRecoveryEdgeFinset G), wAll p := by
  classical
  have hL :
      ∑ e ∈ @Finset.filter (RecoveryEdge G) P (Classical.decPred _) (recoveryHypergraph G).edges,
          (∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ minEdge p = e) (Classical.decPred _)
            (allRecoveryEdgeFinset G), wAll p) =
        ∑ e ∈ (recoveryHypergraph G).edges.filter P,
          ∑ p ∈ (allRecoveryEdgeFinset G).filter (fun p ↦ minEdge p = e), wAll p :=
    Finset.sum_congr (by ext e; simp [@Finset.mem_filter _ _ (Classical.decPred _)])
      fun _ _ ↦ Finset.sum_congr (by ext p; simp [@Finset.mem_filter _ _ (Classical.decPred _)])
        fun _ _ ↦ rfl
  rw [hL, ← Finset.sum_biUnion]
  · refine Finset.sum_congr (by ext p; simp [@Finset.mem_filter _ _ (Classical.decPred _),
      mem_recoveryHypergraph_edges, mem_allRecoveryEdgeFinset]) fun _ _ ↦ rfl
  · intro e₁ _ e₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)

private lemma sum_extend_minimal_eq (G : Matrix κ ι F) (w : RecoveryEdge G → ℝ)
    (P : κ × Finset ι → Prop) :
    ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ P p.val) (Classical.decPred _)
        (allRecoveryEdgeFinset G),
        (@dite _ (IsMinimalRecoverySet G p.val.1 p.val.2) (Classical.dec _)
          (fun hp ↦ w ⟨p.val, hp⟩) (fun _ ↦ 0)) =
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ P e.val) (Classical.decPred _)
        (recoveryHypergraph G).edges, w e := by
  classical
  let ιMap : RecoveryEdge G ↪ AllRecoveryEdge G :=
    ⟨fun e ↦ ⟨e.val, e.property.isRecoverySet⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let S_min := @Finset.filter (RecoveryEdge G) (fun e ↦ P e.val) (Classical.decPred _)
    (recoveryHypergraph G).edges
  let S_all := @Finset.filter (AllRecoveryEdge G) (fun p ↦ P p.val) (Classical.decPred _)
    (allRecoveryEdgeFinset G)
  have hsub : S_min.map ιMap ⊆ S_all := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨e, he, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at he ⊢
    exact ⟨mem_allRecoveryEdgeFinset G _, he.2⟩
  have hsum_sub :
      ∑ p ∈ S_min.map ιMap, (@dite _ (IsMinimalRecoverySet G p.val.1 p.val.2) (Classical.dec _)
          (fun hp ↦ w ⟨p.val, hp⟩) (fun _ ↦ 0)) =
        ∑ p ∈ S_all, (@dite _ (IsMinimalRecoverySet G p.val.1 p.val.2) (Classical.dec _)
          (fun hp ↦ w ⟨p.val, hp⟩) (fun _ ↦ 0)) := by
    refine Finset.sum_subset hsub fun p hp_all hp_not ↦ ?_
    by_cases hp_min : IsMinimalRecoverySet G p.val.1 p.val.2
    · exfalso; apply hp_not
      refine Finset.mem_map.mpr ⟨⟨p.val, hp_min⟩, ?_, Subtype.ext rfl⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hp_all ⊢
      exact ⟨mem_recoveryHypergraph_edges G _, hp_all.2⟩
    · exact dite_eq_right_iff.mpr fun h ↦ False.elim (hp_min h)
  rw [← hsum_sub, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with h
  · rfl
  · exact False.elim (h e.property)

/-- **Equivalence with all recovery sets.** Restricting rate allocations to minimal recovery sets
does not shrink the service rate region: `allRecoveryServiceRateRegion G μ = serviceRateRegion G μ`.
-/
theorem allRecoveryServiceRateRegion_eq_serviceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) :
    allRecoveryServiceRateRegion G μ = serviceRateRegion G μ := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro d ⟨wAll, hwAll_nonneg, rfl, hwAll_cap⟩
    let minEdge : AllRecoveryEdge G → RecoveryEdge G := fun p ↦
      ⟨(p.val.1, (exists_subset_isMinimalRecoverySet p.property).choose),
        (exists_subset_isMinimalRecoverySet p.property).choose_spec.2⟩
    have hmin_sub : ∀ p : AllRecoveryEdge G, (minEdge p).val.2 ⊆ p.val.2 := fun p ↦
      (exists_subset_isMinimalRecoverySet p.property).choose_spec.1
    let w : RecoveryEdge G → ℝ := fun e ↦
      ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ minEdge p = e) (Classical.decPred _)
        (allRecoveryEdgeFinset G), wAll p
    refine ⟨w, fun e ↦ Finset.sum_nonneg fun p _ ↦ hwAll_nonneg p, ?_, fun l ↦ ?_⟩
    · ext j
      rw [serviceRateVec_apply, allRecoveryServiceRateVec_apply,
        sum_fiber_collapse minEdge wAll (fun e ↦ e.val.1 = j)]
    · rw [sum_fiber_collapse minEdge wAll (fun e ↦ l ∈ e.val.2)]
      have hsub_filt :
          @Finset.filter (AllRecoveryEdge G) (fun p ↦ l ∈ (minEdge p).val.2) (Classical.decPred _)
              (allRecoveryEdgeFinset G) ⊆
            @Finset.filter (AllRecoveryEdge G) (fun p ↦ l ∈ p.val.2) (Classical.decPred _)
              (allRecoveryEdgeFinset G) := fun p hp ↦ by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hp ⊢
        exact ⟨hp.1, hmin_sub p hp.2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_filt fun p _ _ ↦ hwAll_nonneg p).trans
        (hwAll_cap l)
  · rintro d ⟨w, hw_nonneg, rfl, hw_cap⟩
    let wAll : AllRecoveryEdge G → ℝ := fun p ↦
      @dite _ (IsMinimalRecoverySet G p.val.1 p.val.2) (Classical.dec _)
        (fun hp ↦ w ⟨p.val, hp⟩) (fun _ ↦ 0)
    refine ⟨wAll, fun p ↦ by
        dsimp only [wAll]; split_ifs
        · exact hw_nonneg _
        · exact le_rfl, ?_, fun l ↦ ?_⟩
    · ext j
      rw [allRecoveryServiceRateVec_apply, serviceRateVec_apply]
      exact sum_extend_minimal_eq G w (fun p ↦ p.1 = j)
    · calc ∑ p ∈ @Finset.filter (AllRecoveryEdge G) (fun p ↦ l ∈ p.val.2) (Classical.decPred _)
              (allRecoveryEdgeFinset G), wAll p
          = ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
              (recoveryHypergraph G).edges, w e := sum_extend_minimal_eq G w (fun p ↦ l ∈ p.2)
        _ ≤ μ l := hw_cap l

end RecoveryHypergraphAndSRR

/-! ### Geometric properties, fractional matching bounds, and axis intercepts -/

section SRRGeometryAndLP

variable {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]

/-- Every demand vector in `serviceRateRegion G μ` is coordinatewise nonnegative. -/
theorem nonneg_of_mem_serviceRateRegion {G : Matrix κ ι F} {μ : ι → ℝ} {d : κ → ℝ}
    (hd : d ∈ serviceRateRegion G μ) (j : κ) : 0 ≤ d j := by
  obtain ⟨w, hw0, rfl, _⟩ := (mem_serviceRateRegion_iff).mp hd
  exact Finset.sum_nonneg fun e _ ↦ hw0 e

/-- When all server capacities `μ l` are nonnegative, `0` lies in `serviceRateRegion G μ`. -/
theorem zero_mem_serviceRateRegion (G : Matrix κ ι F) {μ : ι → ℝ} (hμ : ∀ l, 0 ≤ μ l) :
    (0 : κ → ℝ) ∈ serviceRateRegion G μ :=
  ⟨0, fun _ ↦ le_rfl, serviceRateVec_zero G, fun l ↦ by simpa using hμ l⟩

/-- When all server capacities `μ l` are nonnegative, `serviceRateRegion G μ` is nonempty. -/
theorem nonempty_serviceRateRegion (G : Matrix κ ι F) {μ : ι → ℝ} (hμ : ∀ l, 0 ≤ μ l) :
    (serviceRateRegion G μ).Nonempty :=
  ⟨0, zero_mem_serviceRateRegion G hμ⟩

/-- `serviceRateRegion G μ` is convex over `ℝ`. -/
theorem convex_serviceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) :
    Convex ℝ (serviceRateRegion G μ) := by
  rintro d₁ ⟨w₁, hw₁0, rfl, hw₁c⟩ d₂ ⟨w₂, hw₂0, rfl, hw₂c⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, fun e ↦ add_nonneg (mul_nonneg ha (hw₁0 e)) (mul_nonneg hb (hw₂0 e)),
    by rw [serviceRateVec_add, serviceRateVec_smul, serviceRateVec_smul], fun l ↦ ?_⟩
  have hsum :
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
          (recoveryHypergraph G).edges, (a • w₁ + b • w₂) e =
        a * (∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
          (recoveryHypergraph G).edges, w₁ e) +
        b * (∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
          (recoveryHypergraph G).edges, w₂ e) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  calc a * (∑ e ∈ _, w₁ e) + b * (∑ e ∈ _, w₂ e)
      ≤ a * μ l + b * μ l :=
        add_le_add (mul_le_mul_of_nonneg_left (hw₁c l) ha) (mul_le_mul_of_nonneg_left (hw₂c l) hb)
    _ = μ l := by rw [← add_mul, hab, one_mul]

/-- `serviceRateRegion G μ` is compact in `κ → ℝ`. -/
theorem isCompact_serviceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) :
    IsCompact (serviceRateRegion G μ) := by
  let W : Set (RecoveryEdge G → ℝ) :=
    {w | (∀ e, 0 ≤ w e) ∧ ∀ l : ι,
      ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
        (recoveryHypergraph G).edges, w e ≤ μ l}
  have hreg : serviceRateRegion G μ = serviceRateVec G '' W := by
    ext d
    exact ⟨fun ⟨w, hw0, hwd, hwc⟩ ↦ ⟨w, ⟨hw0, hwc⟩, hwd⟩,
      fun ⟨w, ⟨hw0, hwc⟩, hwd⟩ ↦ ⟨w, hw0, hwd, hwc⟩⟩
  have hW_closed : IsClosed W := by
    have h1 : IsClosed {w : RecoveryEdge G → ℝ | ∀ e, 0 ≤ w e} := by
      rw [show {w : RecoveryEdge G → ℝ | ∀ e, 0 ≤ w e} = ⋂ e : RecoveryEdge G, {w | 0 ≤ w e} by
        ext w; simp]
      exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
    have h2 : IsClosed {w : RecoveryEdge G → ℝ | ∀ l : ι,
        ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
          (recoveryHypergraph G).edges, w e ≤ μ l} := by
      rw [show {w : RecoveryEdge G → ℝ | ∀ l : ι,
          ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
            (recoveryHypergraph G).edges, w e ≤ μ l} =
          ⋂ l : ι, {w | ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2)
            (Classical.decPred _) (recoveryHypergraph G).edges, w e ≤ μ l} by
        ext w; simp]
      exact isClosed_iInter fun l ↦
        isClosed_le (continuous_finsetSum _ fun e _ ↦ continuous_apply e) continuous_const
    exact h1.inter h2
  let M : ℝ := ∑ l : ι, max (μ l) 0
  have hW_sub : W ⊆ Set.pi Set.univ (fun _ : RecoveryEdge G ↦ Set.Icc 0 M) := by
    intro w hw e _
    refine ⟨hw.1 e, ?_⟩
    obtain ⟨l₀, hl₀⟩ := e.property.nonempty
    have he_mem : e ∈ @Finset.filter (RecoveryEdge G) (fun e' ↦ l₀ ∈ e'.val.2) (Classical.decPred _)
        (recoveryHypergraph G).edges :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_recoveryHypergraph_edges G e, hl₀⟩
    have hle1 : w e ≤
        ∑ e' ∈ @Finset.filter (RecoveryEdge G) (fun e' ↦ l₀ ∈ e'.val.2) (Classical.decPred _)
          (recoveryHypergraph G).edges, w e' :=
      Finset.single_le_sum (fun e' _ ↦ hw.1 e') he_mem
    have hle2 : μ l₀ ≤ M :=
      (le_max_left (μ l₀) 0).trans
        (Finset.single_le_sum (fun l _ ↦ le_max_right (μ l) 0) (Finset.mem_univ l₀))
    exact hle1.trans ((hw.2 l₀).trans hle2)
  rw [hreg]
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hW_closed hW_sub).image
    (continuous_serviceRateVec G)

/-- `serviceRateRegion G μ` is closed in `κ → ℝ`. -/
theorem isClosed_serviceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) :
    IsClosed (serviceRateRegion G μ) := (isCompact_serviceRateRegion G μ).isClosed

/-- `serviceRateRegion G μ` is bounded in `κ → ℝ`. -/
theorem isBounded_serviceRateRegion (G : Matrix κ ι F) (μ : ι → ℝ) :
    Bornology.IsBounded (serviceRateRegion G μ) := (isCompact_serviceRateRegion G μ).isBounded

/-- Coordinatewise downward closure of `serviceRateRegion G μ`: if `d ∈ serviceRateRegion G μ`
and `0 ≤ d' j ≤ d j` for all `j : κ`, then `d' ∈ serviceRateRegion G μ`. -/
theorem downward_serviceRateRegion {G : Matrix κ ι F} {μ : ι → ℝ} {d d' : κ → ℝ}
    (hd : d ∈ serviceRateRegion G μ) (hd' : ∀ j, 0 ≤ d' j ∧ d' j ≤ d j) :
    d' ∈ serviceRateRegion G μ := by
  obtain ⟨w, hw0, rfl, hwc⟩ := (mem_serviceRateRegion_iff).mp hd
  let t : κ → ℝ := fun j ↦ if serviceRateVec G w j = 0 then 0 else d' j / serviceRateVec G w j
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ by
    dsimp only [t]; split_ifs with hj
    · exact le_rfl
    · exact div_nonneg (hd' j).1 (lt_of_le_of_ne (Finset.sum_nonneg fun e _ ↦ hw0 e)
        (Ne.symm hj)).le
  have ht1 : ∀ j, t j ≤ 1 := fun j ↦ by
    dsimp only [t]; split_ifs with hj
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun e _ ↦ hw0 e)
        (Ne.symm hj))).mpr (hd' j).2
  let w' : RecoveryEdge G → ℝ := fun e ↦ t e.val.1 * w e
  refine ⟨w', fun e ↦ mul_nonneg (ht0 e.val.1) (hw0 e), ?_, fun l ↦ ?_⟩
  · ext j; rw [serviceRateVec_apply]
    have hcongr :
        ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 = j) (Classical.decPred _)
            (recoveryHypergraph G).edges, w' e =
          ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ e.val.1 = j) (Classical.decPred _)
            (recoveryHypergraph G).edges, t j * w e :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [w', ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).2]
    rw [hcongr, ← Finset.mul_sum, ← serviceRateVec_apply]
    dsimp only [t]; split_ifs with hj
    · simpa using (le_antisymm ((hd' j).2.trans_eq hj) (hd' j).1).symm
    · exact div_mul_cancel₀ _ hj
  · calc ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
            (recoveryHypergraph G).edges, w' e
        ≤ ∑ e ∈ @Finset.filter (RecoveryEdge G) (fun e ↦ l ∈ e.val.2) (Classical.decPred _)
            (recoveryHypergraph G).edges, w e :=
          Finset.sum_le_sum fun e _ ↦ by
            simpa [w'] using mul_le_mul_of_nonneg_right (ht1 e.val.1) (hw0 e)
      _ ≤ μ l := hwc l

/-- Projection onto any coordinate axis preserves membership in `serviceRateRegion G μ`. -/
theorem piSingle_mem_serviceRateRegion_of_mem [DecidableEq κ] {G : Matrix κ ι F} {μ : ι → ℝ}
    {d : κ → ℝ} (hd : d ∈ serviceRateRegion G μ) (j : κ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγd : γ ≤ d j) : Pi.single j γ ∈ serviceRateRegion G μ := by
  refine downward_serviceRateRegion hd fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simpa using ⟨hγ₀, hγd⟩
  · simpa [Pi.single_eq_of_ne hkj] using nonneg_of_mem_serviceRateRegion hd k

/-- **Fractional matching equivalence.** Under unit server capacities `μ ≡ 1`, `d` belongs to
`serviceRateRegion G (fun _ ↦ 1)` iff `d = serviceRateVec G w` for a fractional matching `w`. -/
theorem mem_serviceRateRegion_one_iff_exists_isFracMatching {G : Matrix κ ι F} {d : κ → ℝ} :
    d ∈ serviceRateRegion G (fun _ ↦ 1) ↔
      ∃ w : RecoveryEdge G → ℝ,
        (recoveryHypergraph G).IsFracMatching w ∧ serviceRateVec G w = d := by
  rw [mem_serviceRateRegion_iff]
  refine exists_congr fun w ↦ ?_
  rw [MultiHypergraph.isFracMatching_iff]
  refine ⟨fun ⟨hw0, hwd, hwc⟩ ↦ ⟨⟨fun e _ ↦ hw0 e, fun l _ ↦ ?_⟩, hwd⟩,
    fun ⟨⟨hw0, hwc⟩, hwd⟩ ↦ ⟨fun e ↦ hw0 e (mem_recoveryHypergraph_edges G e), hwd, fun l ↦ ?_⟩⟩
  · rw [incEdges_recoveryHypergraph]; exact hwc l
  · rw [← incEdges_recoveryHypergraph]; exact hwc l (Finset.mem_univ l)

/-- **Global fractional matching sum bound.** Every `d ∈ serviceRateRegion G (fun _ ↦ 1)` satisfies
`∑ j : κ, d j ≤ (recoveryHypergraph G).matchingNumber`. -/
theorem sum_le_matchingNumber_of_mem_serviceRateRegion {G : Matrix κ ι F} {d : κ → ℝ}
    (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) :
    ∑ j : κ, d j ≤ (recoveryHypergraph G).matchingNumber := by
  obtain ⟨w, hw, rfl⟩ := mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
  rw [sum_serviceRateVec_eq]
  have hsum : ∑ e ∈ (inducedRecoveryHypergraph G Finset.univ).edges, w e =
      (recoveryHypergraph G).matchingSize w := by
    rw [MultiHypergraph.matchingSize_def]
    exact Finset.sum_congr (by ext e; simp [mem_recoveryHypergraph_edges]) fun _ _ ↦ rfl
  rw [hsum]
  exact MultiHypergraph.matchingSize_le_matchingNumber (recoveryHypergraph_inc_nonempty G) hw

/-- **Induced-subgraph fractional matching sum bound.** For `I : Finset κ` and
`d ∈ serviceRateRegion G (fun _ ↦ 1)`,
`∑ j ∈ I, d j ≤ (inducedRecoveryHypergraph G I).matchingNumber`. -/
theorem sum_subset_le_inducedMatchingNumber_of_mem_serviceRateRegion {G : Matrix κ ι F}
    (I : Finset κ) {d : κ → ℝ} (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) :
    ∑ j ∈ I, d j ≤ (inducedRecoveryHypergraph G I).matchingNumber := by
  obtain ⟨w, hw, rfl⟩ := mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
  rw [sum_serviceRateVec_eq, ← MultiHypergraph.matchingSize_def]
  exact MultiHypergraph.matchingSize_le_matchingNumber (inducedRecoveryHypergraph_inc_nonempty G I)
    (hw.of_isSubhypergraph ((recoveryHypergraph G).isSubhypergraph_induceEdges _))

/-- **Induced-subgraph fractional vertex cover sum bound.** For `I : Finset κ` and
`d ∈ serviceRateRegion G (fun _ ↦ 1)`,
`∑ j ∈ I, d j ≤ (inducedRecoveryHypergraph G I).vertexCoverNumber`. -/
theorem sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion {G : Matrix κ ι F}
    (I : Finset κ) {d : κ → ℝ} (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) :
    ∑ j ∈ I, d j ≤ (inducedRecoveryHypergraph G I).vertexCoverNumber := by
  rw [← matchingNumber_inducedRecoveryHypergraph_eq_vertexCoverNumber G I]
  exact sum_subset_le_inducedMatchingNumber_of_mem_serviceRateRegion I hd

/-- Subset sum bound relative to the full recovery hypergraph matching number. -/
theorem sum_subset_le_matchingNumber_of_mem_serviceRateRegion {G : Matrix κ ι F}
    (I : Finset κ) {d : κ → ℝ} (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) :
    ∑ j ∈ I, d j ≤ (recoveryHypergraph G).matchingNumber :=
  (sum_subset_le_inducedMatchingNumber_of_mem_serviceRateRegion I hd).trans
    (matchingNumber_inducedRecoveryHypergraph_le G I)

/-- The *axis intercept* of `serviceRateRegion G (fun _ ↦ 1)` along coordinate `j : κ`. -/
noncomputable def axisIntercept (G : Matrix κ ι F) (j : κ) : ℝ :=
  let _ := Classical.decEq κ
  sSup {γ : ℝ | Pi.single j γ ∈ serviceRateRegion G (fun _ ↦ 1)}

/-- Definitional unfolding of `TauCeti.axisIntercept`. -/
lemma axisIntercept_def (G : Matrix κ ι F) (j : κ) :
    axisIntercept G j =
      (let _ := Classical.decEq κ
       sSup {γ : ℝ | Pi.single j γ ∈ serviceRateRegion G (fun _ ↦ 1)}) := rfl

/-- Characterization of `TauCeti.axisIntercept` for any decidable equality on `κ`. -/
lemma axisIntercept_eq_sSup [DecidableEq κ] (G : Matrix κ ι F) (j : κ) :
    axisIntercept G j = sSup {γ : ℝ | Pi.single j γ ∈ serviceRateRegion G (fun _ ↦ 1)} := by
  rw [axisIntercept_def]; congr!

/-- The *maximum feasible demand* on symbol `j : κ` across `serviceRateRegion G (fun _ ↦ 1)`. -/
noncomputable def coordMaxDemand (G : Matrix κ ι F) (j : κ) : ℝ :=
  sSup ((fun d : κ → ℝ ↦ d j) '' serviceRateRegion G (fun _ ↦ 1))

/-- Definitional unfolding of `TauCeti.coordMaxDemand`. -/
lemma coordMaxDemand_def (G : Matrix κ ι F) (j : κ) :
    coordMaxDemand G j = sSup ((fun d : κ → ℝ ↦ d j) '' serviceRateRegion G (fun _ ↦ 1)) := rfl

private lemma bddAbove_coordImage (G : Matrix κ ι F) (j : κ) :
    BddAbove ((fun d : κ → ℝ ↦ d j) '' serviceRateRegion G (fun _ ↦ 1)) :=
  ((isCompact_serviceRateRegion G (fun _ ↦ 1)).image (continuous_apply j)).bddAbove

/-- Every feasible demand vector satisfies `d j ≤ coordMaxDemand G j`. -/
theorem le_coordMaxDemand_of_mem_serviceRateRegion {G : Matrix κ ι F} {d : κ → ℝ}
    (hd : d ∈ serviceRateRegion G (fun _ ↦ 1)) (j : κ) : d j ≤ coordMaxDemand G j :=
  le_csSup (bddAbove_coordImage G j) ⟨d, hd, rfl⟩

/-- `coordMaxDemand G j` is attained by some vector in `serviceRateRegion G (fun _ ↦ 1)`. -/
theorem exists_mem_serviceRateRegion_eval_eq_coordMaxDemand (G : Matrix κ ι F) (j : κ) :
    ∃ d ∈ serviceRateRegion G (fun _ ↦ 1), d j = coordMaxDemand G j := by
  have hne : (serviceRateRegion G (fun _ ↦ 1)).Nonempty :=
    nonempty_serviceRateRegion G fun _ ↦ zero_le_one
  obtain ⟨d, hd, hmax⟩ := (isCompact_serviceRateRegion G (fun _ ↦ 1)).exists_isMaxOn hne
    (continuous_apply j).continuousOn
  have hgreat : IsGreatest ((fun d : κ → ℝ ↦ d j) '' serviceRateRegion G (fun _ ↦ 1)) (d j) :=
    ⟨⟨d, hd, rfl⟩, by rintro _ ⟨d', hd', rfl⟩; exact hmax hd'⟩
  exact ⟨d, hd, hgreat.csSup_eq.symm⟩

/-- The axis demand vector `Pi.single j (coordMaxDemand G j)` belongs to
`serviceRateRegion G (fun _ ↦ 1)`. -/
theorem piSingle_coordMaxDemand_mem_serviceRateRegion [DecidableEq κ] (G : Matrix κ ι F) (j : κ) :
    Pi.single j (coordMaxDemand G j) ∈ serviceRateRegion G (fun _ ↦ 1) := by
  obtain ⟨d, hd, hdj⟩ := exists_mem_serviceRateRegion_eval_eq_coordMaxDemand G j
  exact piSingle_mem_serviceRateRegion_of_mem hd j
    (hdj ▸ nonneg_of_mem_serviceRateRegion hd j) hdj.ge

/-- **Axis intercept equals coordinate maximum demand.** For every code `G` and symbol `j : κ`,
`axisIntercept G j = coordMaxDemand G j`. -/
theorem axisIntercept_eq_coordMaxDemand (G : Matrix κ ι F) (j : κ) :
    axisIntercept G j = coordMaxDemand G j := by
  classical
  rw [axisIntercept_eq_sSup]
  have hmem : Pi.single j (coordMaxDemand G j) ∈ serviceRateRegion G (fun _ ↦ 1) :=
    piSingle_coordMaxDemand_mem_serviceRateRegion G j
  have hgreat : IsGreatest
      {γ : ℝ | Pi.single j γ ∈ serviceRateRegion G (fun _ ↦ 1)} (coordMaxDemand G j) :=
    ⟨hmem, fun γ hγ ↦ by simpa using le_coordMaxDemand_of_mem_serviceRateRegion hγ j⟩
  exact hgreat.csSup_eq

end SRRGeometryAndLP

/-! ### Nontrivial `[3, 2]_2` binary simplex code service-rate witnesses -/

section CodeWitnesses

/-- The `[3, 2]_2` binary simplex generator matrix `[[1, 0, 1], [0, 1, 1]]` over `ZMod 2`. -/
def binarySimplexGenMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ j.val = 2 then 1 else 0

/-- Definitional unfolding of `TauCeti.binarySimplexGenMatrix`. -/
lemma binarySimplexGenMatrix_def :
    binarySimplexGenMatrix =
      Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val ∨
          j.val = 2 then (1 : ZMod 2) else 0 :=
  rfl

/-- Entrywise evaluation of `TauCeti.binarySimplexGenMatrix`. -/
@[simp, grind =] lemma binarySimplexGenMatrix_apply (i : Fin 2) (j : Fin 3) :
    binarySimplexGenMatrix i j = if i.val = j.val ∨ j.val = 2 then 1 else 0 := rfl

private lemma binarySimplex_minimal_singleton (j : Fin 2) (l : Fin 3)
    (hsum : ∑ i ∈ ({l} : Finset (Fin 3)), binarySimplexGenMatrix.col i = Pi.single j 1) :
    IsMinimalRecoverySet binarySimplexGenMatrix j {l} := by
  refine ⟨isRecoverySet_of_sum_col_eq hsum, fun R' hss hR' ↦ ?_⟩
  obtain ⟨x, hx⟩ := hR'.nonempty
  exact hss.not_subset (Finset.singleton_subset_iff.mpr
    ((Finset.mem_singleton.mp (hss.subset hx)) ▸ hx))

private lemma binarySimplex_not_recovery_of_subset_singleton {j : Fin 2} {l : Fin 3}
    (hjl : j.val ≠ l.val) {R : Finset (Fin 3)} (hsub : R ⊆ {l}) :
    ¬ IsRecoverySet binarySimplexGenMatrix j R := by
  intro hR
  obtain ⟨c, hc⟩ := isRecoverySet_iff_exists_sum_smul.mp (hR.mono hsub)
  rw [Finset.sum_singleton] at hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  fin_cases j <;> fin_cases l <;>
    simp_all [Matrix.col_apply, binarySimplexGenMatrix_apply]

private lemma binarySimplex_minimal_pair (j : Fin 2) (a b : Fin 3)
    (hja : j.val ≠ a.val) (hjb : j.val ≠ b.val)
    (hsum : ∑ i ∈ ({a, b} : Finset (Fin 3)), binarySimplexGenMatrix.col i = Pi.single j 1) :
    IsMinimalRecoverySet binarySimplexGenMatrix j {a, b} := by
  refine ⟨isRecoverySet_of_sum_col_eq hsum, fun R' hss hR' ↦ ?_⟩
  by_cases ha : a ∈ R'
  · have hb : b ∉ R' := fun hb ↦
      hss.not_subset (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
    have hsub : R' ⊆ {a} := fun x hx ↦ by
      rcases Finset.mem_insert.mp (hss.subset hx) with rfl | hxb
      · exact Finset.mem_singleton_self _
      · exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb
    exact binarySimplex_not_recovery_of_subset_singleton hja hsub hR'
  · have hsub : R' ⊆ {b} := fun x hx ↦ by
      rcases Finset.mem_insert.mp (hss.subset hx) with rfl | hxb
      · exact absurd hx ha
      · exact hxb
    exact binarySimplex_not_recovery_of_subset_singleton hjb hsub hR'

private lemma binarySimplex_vertexCoverNumber_le_two :
    (recoveryHypergraph binarySimplexGenMatrix).vertexCoverNumber ≤ 2 := by
  let y : Fin 3 → ℝ := ![1, 1, 0]
  have hy : (recoveryHypergraph binarySimplexGenMatrix).IsFracVertexCover y := by
    refine ⟨fun v _ ↦ by fin_cases v <;> norm_num [y], fun e _ ↦ ?_⟩
    have hjl : e.val.1.val ≠ (2 : Fin 3).val := Nat.ne_of_lt e.val.1.isLt
    have hne_sub2 : ¬ e.val.2 ⊆ {2} := fun hsub ↦
      binarySimplex_not_recovery_of_subset_singleton hjl hsub e.property.isRecoverySet
    obtain ⟨v, hv_mem, hv_ne⟩ := Finset.not_subset.mp hne_sub2
    have hv_ne2 : v ≠ 2 := by simpa using hv_ne
    have hy_v : y v = 1 := by fin_cases v <;> simp_all [y]
    calc (1 : ℝ) = y v := hy_v.symm
      _ ≤ ∑ u ∈ (recoveryHypergraph binarySimplexGenMatrix).inc e, y u :=
        Finset.single_le_sum (fun u _ ↦ by fin_cases u <;> norm_num [y]) hv_mem
  have hy_sz : (recoveryHypergraph binarySimplexGenMatrix).vertexCoverSize y = 2 := by
    rw [MultiHypergraph.vertexCoverSize_def, recoveryHypergraph_verts]
    norm_num [y, Fin.sum_univ_three]
  exact (MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy).trans_eq hy_sz

private lemma binarySimplex_mem_serviceRateRegion_of_weights
    (c0 c1 c2 c3 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hl0 : c0 + c3 ≤ 1) (hl1 : c1 + c2 ≤ 1) (hl2 : c2 + c3 ≤ 1) :
    (![c0 + c2, c1 + c3] : Fin 2 → ℝ) ∈
      serviceRateRegion binarySimplexGenMatrix (fun _ ↦ 1) := by
  classical
  let e0 : RecoveryEdge binarySimplexGenMatrix :=
    ⟨(0, {0}), binarySimplex_minimal_singleton 0 0 (by ext i; fin_cases i <;> decide)⟩
  let e1 : RecoveryEdge binarySimplexGenMatrix :=
    ⟨(1, {1}), binarySimplex_minimal_singleton 1 1 (by ext i; fin_cases i <;> decide)⟩
  let e2 : RecoveryEdge binarySimplexGenMatrix :=
    ⟨(0, {1, 2}), binarySimplex_minimal_pair 0 1 2 (by decide) (by decide)
      (by ext i; fin_cases i <;> decide)⟩
  let e3 : RecoveryEdge binarySimplexGenMatrix :=
    ⟨(1, {0, 2}), binarySimplex_minimal_pair 1 0 2 (by decide) (by decide)
      (by ext i; fin_cases i <;> decide)⟩
  let w : RecoveryEdge binarySimplexGenMatrix → ℝ := fun e ↦
    (if e = e0 then c0 else 0) + (if e = e1 then c1 else 0) +
      (if e = e2 then c2 else 0) + (if e = e3 then c3 else 0)
  have hw0 : ∀ e, 0 ≤ w e := fun e ↦ by
    dsimp [w]; repeat apply add_nonneg <;> split_ifs <;> linarith
  have hterm : ∀ (P : RecoveryEdge binarySimplexGenMatrix → Prop)
      (a : RecoveryEdge binarySimplexGenMatrix) (r : ℝ),
      ∑ e ∈ @Finset.filter _ P (Classical.decPred _)
          (recoveryHypergraph binarySimplexGenMatrix).edges, (if e = a then r else 0) =
        if P a then r else 0 := fun P a r ↦ by
    rw [Finset.sum_ite_eq']
    by_cases hPa : P a
    · simp [hPa, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨mem_recoveryHypergraph_edges _ a, hPa⟩]
    · simp [hPa, show a ∉ @Finset.filter _ P (Classical.decPred _)
        (recoveryHypergraph binarySimplexGenMatrix).edges from
        fun h ↦ hPa ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2]
  have hsum_eq : ∀ (P : RecoveryEdge binarySimplexGenMatrix → Prop),
      ∑ e ∈ @Finset.filter _ P (Classical.decPred _)
          (recoveryHypergraph binarySimplexGenMatrix).edges, w e =
        (if P e0 then c0 else 0) + (if P e1 then c1 else 0) +
          (if P e2 then c2 else 0) + (if P e3 then c3 else 0) := fun P ↦ by
    simp only [w, Finset.sum_add_distrib, hterm]
  refine ⟨w, hw0, ?_, fun l ↦ ?_⟩
  · ext j; rw [serviceRateVec_apply, hsum_eq]; fin_cases j <;> simp [e0, e1, e2, e3]
  · rw [hsum_eq]; fin_cases l <;> simp [e0, e1, e2, e3] <;> linarith

/-- **Positive service-rate witnesses on `[3, 2]_2` binary simplex code**: both `![1, 1]` and
`![2, 0]` lie in the unit-capacity service rate region. -/
theorem binarySimplex_mem_serviceRateRegion_witnesses :
    (![1, 1] : Fin 2 → ℝ) ∈ serviceRateRegion binarySimplexGenMatrix (fun _ ↦ 1) ∧
      (![2, 0] : Fin 2 → ℝ) ∈ serviceRateRegion binarySimplexGenMatrix (fun _ ↦ 1) := by
  constructor
  · have h := binarySimplex_mem_serviceRateRegion_of_weights (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    convert h using 1; ext j; fin_cases j <;> norm_num
  · have h := binarySimplex_mem_serviceRateRegion_of_weights 1 0 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    convert h using 1; ext j; fin_cases j <;> norm_num

/-- **Negative service-rate witness on `[3, 2]_2` binary simplex code**: `![3 / 2, 1]` violates
the hypergraph fractional-matching sum bound `d 0 + d 1 ≤ 2` even though each coordinate is
individually feasible. -/
theorem binarySimplex_not_mem_serviceRateRegion_witness :
    (![3 / 2, 1] : Fin 2 → ℝ) ∉ serviceRateRegion binarySimplexGenMatrix (fun _ ↦ 1) := by
  intro hd
  have hsum := sum_le_matchingNumber_of_mem_serviceRateRegion hd
  rw [MultiHypergraph.matchingNumber_eq_vertexCoverNumber (recoveryHypergraph_inc_nonempty _)]
    at hsum
  have hle := hsum.trans binarySimplex_vertexCoverNumber_le_two
  norm_num [Fin.sum_univ_two] at hle

/-- **Non-tautological axis-intercept witness on `[3, 2]_2` binary simplex code**:
`axisIntercept binarySimplexGenMatrix 0 = coordMaxDemand binarySimplexGenMatrix 0 = 2`. -/
theorem binarySimplex_axisIntercept_eq_coordMaxDemand :
    axisIntercept binarySimplexGenMatrix 0 = 2 ∧
      coordMaxDemand binarySimplexGenMatrix 0 = 2 ∧
      axisIntercept binarySimplexGenMatrix 0 = coordMaxDemand binarySimplexGenMatrix 0 := by
  have hmem20 : (![2, 0] : Fin 2 → ℝ) ∈ serviceRateRegion binarySimplexGenMatrix (fun _ ↦ 1) :=
    binarySimplex_mem_serviceRateRegion_witnesses.2
  have hge : (2 : ℝ) ≤ coordMaxDemand binarySimplexGenMatrix 0 := by
    simpa using le_coordMaxDemand_of_mem_serviceRateRegion hmem20 0
  have hle : coordMaxDemand binarySimplexGenMatrix 0 ≤ 2 := by
    obtain ⟨d, hd, hdj⟩ := exists_mem_serviceRateRegion_eval_eq_coordMaxDemand
      binarySimplexGenMatrix 0
    have hd1 : 0 ≤ d 1 := nonneg_of_mem_serviceRateRegion hd 1
    have hsum := sum_le_matchingNumber_of_mem_serviceRateRegion hd
    rw [MultiHypergraph.matchingNumber_eq_vertexCoverNumber (recoveryHypergraph_inc_nonempty _)]
      at hsum
    have hsum2 := hsum.trans binarySimplex_vertexCoverNumber_le_two
    rw [Fin.sum_univ_two] at hsum2
    linarith
  have hcoord : coordMaxDemand binarySimplexGenMatrix 0 = 2 := le_antisymm hle hge
  have haxis : axisIntercept binarySimplexGenMatrix 0 = coordMaxDemand binarySimplexGenMatrix 0 :=
    axisIntercept_eq_coordMaxDemand binarySimplexGenMatrix 0
  exact ⟨haxis.trans hcoord, hcoord, haxis⟩

end CodeWitnesses

end TauCeti
