module

public import PaperLib.Analysis.Normed.NNormedSpace.Defs

/-!
# Canonical Locally Convex Topology, Separation, and Sequential Theory of `n`-Normed Spaces

This module develops the locally convex topological vector space structure, Hausdorff separation,
uniform-in-auxiliary-tuple collapse, and sequential and uniform characterizations for Gähler
`n`-norms and `n`-normed real vector spaces.

## Main definitions

- `PaperLib.NNorm.linIndepSeminorm`: the reduced family of auxiliary seminorms indexed by
  linearly independent `(n - 1)`-tuples, generating the same topology as `PaperLib.NNorm.seminorm`.
- `PaperLib.NNorm.topologicalSpace`, `PaperLib.NNorm.uniformSpace`,
  `PaperLib.NNorm.toNNormedSpace`: canonical locally convex topology, additive-group uniformity,
  and `PaperLib.NNormedSpace` constructor on any real vector space admitting `n` linearly
  independent vectors.

## Main results

- `PaperLib.NNorm.linIndepSeminorm_topology_eq`, `PaperLib.NNorm.isUniformAddGroup`,
  `PaperLib.NNorm.ball_topology_eq`,
  `PaperLib.NNorm.exists_linearIndependent_nnormCons_of_ne_zero`: equivalence of the linearly
  independent, full auxiliary seminorm, and centered Gähler ball topologies, additive-group
  uniformity compatibility, and Steinitz extension of any nonzero vector `x ≠ 0` to a linearly
  independent `n`-tuple `PaperLib.nnormCons x μ`.
- `PaperLib.NNormedSpace.two_le`, `PaperLib.NNormedSpace.pos`,
  `PaperLib.NNormedSpace.continuousSMul`, `PaperLib.NNormedSpace.locallyConvexSpace`,
  `PaperLib.NNormedSpace.t2Space`: arity bounds, locally convex topological vector space
  structure, and Hausdorff (`T₂`) separation of an `n`-normed space.
- `PaperLib.NNormedSpace.exists_nnorm_nnormCons_pos_of_ne_zero`,
  `PaperLib.NNormedSpace.eq_zero_of_forall_nnorm_nnormCons_eq_zero`: separation of nonzero vectors
  by auxiliary seminorms.
- `PaperLib.NNormedSpace.continuous_seminorm`, `PaperLib.NNormedSpace.isOpen_ball`,
  `PaperLib.NNormedSpace.self_mem_ball_iff`, `PaperLib.NNormedSpace.mem_nhds_zero_iff_ball`,
  `PaperLib.NNormedSpace.mem_nhds_iff_ball`: continuity of auxiliary seminorms, openness of
  Gähler balls, and neighborhood basis characterizations.
- `PaperLib.NNormedSpace.forall_aux_lt_iff_eq`,
  `PaperLib.NNormedSpace.uniform_aux_tendsto_iff_eventually_eq`,
  `PaperLib.NNormedSpace.uniform_aux_cauchy_iff_eventually_const`: collapse of uniform-in-`μ`
  bounds to pointwise equality and eventual constancy.
- `PaperLib.NNormedSpace.tendsto_nhds_iff`, `PaperLib.NNormedSpace.tendsto_atTop_nhds_iff`,
  `PaperLib.NNormedSpace.cauchySeq_iff`,
  `PaperLib.NNormedSpace.completeSpace_iff_forall_cauchySeq_tendsto`,
  `PaperLib.NNormedSpace.uniformContinuousOn_iff`, `PaperLib.NNormedSpace.tendstoUniformlyOn_iff`,
  `PaperLib.NNormedSpace.forall_tendsto_nnormCons_iff_of_span_eq_top`: sequential, Cauchy,
  `n`-Banach completeness, uniform continuity, uniform convergence, and spanning-set reduction
  criteria.

## References

- S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
- R. W. Freese and S. Gähler, *Remarks on Semi-2-Normed Spaces*, Math. Nachr. **105** (1982),
  151–161.
- H. Gunawan and M. Mashadi, *On $n$-normed spaces*, Int. J. Math. Math. Sci. **27** (2001),
  no. 10, 631–639.
- F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967.
* Sibel Ersan, *A variation of continuity in $n$-normed spaces*, arXiv:2211.16026 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped Topology Uniformity

private lemma nnormCons_update {n : ℕ} {X : Type*} (hn : 0 < n) (z w : X)
    (ν : Fin (n - 1) → X) (j : Fin (n - 1)) :
    nnormCons z (Function.update ν j w) =
      Function.update (nnormCons z ν) ⟨j.val + 1, by omega⟩ w := by
  ext ⟨k, hk⟩
  rcases k with _ | m
  · rw [nnormCons_zero hn, Function.update_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one j.val)),
      nnormCons_zero hn]
  · rw [nnormCons_succ_mk]
    by_cases hm : (⟨m, by omega⟩ : Fin (n - 1)) = j
    · have hmk : (⟨m + 1, hk⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := by
        ext; simpa using congrArg Fin.val hm
      rw [hm, hmk, Function.update_self, Function.update_self]
    · have hmk : (⟨m + 1, hk⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := fun h ↦
        hm (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))
      rw [Function.update_of_ne hm, Function.update_of_ne hmk, nnormCons_succ_mk]

/-! ### Canonical topology, uniformity, and Steinitz extension for bundled `n`-norms -/

namespace NNorm

section CanonicalTopology

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The reduced family of auxiliary seminorms `μ ↦ N.seminorm μ.1` indexed by linearly independent
`(n - 1)`-tuples `μ : Fin (n - 1) → X` over `ℝ`. -/
@[expose]
def linIndepSeminorm (N : NNorm n X) :
    SeminormFamily ℝ X {μ : Fin (n - 1) → X // LinearIndependent ℝ μ} :=
  fun μ ↦ N.seminorm μ.val

/-- Definitional unfolding of `NNorm.linIndepSeminorm`. -/
theorem linIndepSeminorm_def (N : NNorm n X)
    (μ : {μ : Fin (n - 1) → X // LinearIndependent ℝ μ}) :
    N.linIndepSeminorm μ = N.seminorm μ.val := rfl

@[simp, grind =]
theorem linIndepSeminorm_apply (N : NNorm n X)
    (μ : {μ : Fin (n - 1) → X // LinearIndependent ℝ μ}) (x : X) :
    N.linIndepSeminorm μ x = N (nnormCons x μ.val) := rfl

/-- Restricting the auxiliary seminorm family to linearly independent `(n - 1)`-tuples generates
the exact same topology on `X` as the full family `N.seminorm`, because `N.seminorm μ = 0` whenever
`μ` is linearly dependent. -/
theorem linIndepSeminorm_topology_eq (N : NNorm n X) :
    N.linIndepSeminorm.moduleFilterBasis.topology = N.seminorm.moduleFilterBasis.topology := by
  classical
  let _ : TopologicalSpace X := N.linIndepSeminorm.moduleFilterBasis.topology
  have hws : WithSeminorms N.linIndepSeminorm := ⟨rfl⟩
  have hws_all : WithSeminorms N.seminorm := by
    refine hws.congr ?_ ?_
    · intro μ
      by_cases hμ : LinearIndependent ℝ μ
      · refine ⟨{⟨μ, hμ⟩}, 1, ?_⟩
        rw [Finset.sup_singleton, one_smul]
        rfl
      · refine ⟨∅, 1, ?_⟩
        simp [N.seminorm_eq_zero_of_not_linearIndependent hμ, Seminorm.bot_eq_zero]
    · intro μ
      refine ⟨{μ.val}, 1, ?_⟩
      rw [Finset.sup_singleton, one_smul]
      rfl
  exact hws_all.topology_eq_withSeminorms

/-- The canonical locally convex topology on `X` induced by the auxiliary seminorms of `N`. -/
@[expose, instance_reducible]
noncomputable def topologicalSpace (N : NNorm n X) : TopologicalSpace X :=
  N.seminorm.moduleFilterBasis.topology

/-- Definitional unfolding of `NNorm.topologicalSpace`. -/
theorem topologicalSpace_def (N : NNorm n X) :
    N.topologicalSpace = N.seminorm.moduleFilterBasis.topology := rfl

/-- The canonical translation-invariant additive-group uniformity on `X` induced by `N`. -/
@[expose, instance_reducible]
noncomputable def uniformSpace (N : NNorm n X) : UniformSpace X :=
  @IsTopologicalAddGroup.rightUniformSpace X _ N.topologicalSpace
    (AddGroupFilterBasis.isTopologicalAddGroup _)

/-- Definitional unfolding of `NNorm.uniformSpace`. -/
theorem uniformSpace_def (N : NNorm n X) :
    N.uniformSpace = @IsTopologicalAddGroup.rightUniformSpace X _ N.topologicalSpace
      (AddGroupFilterBasis.isTopologicalAddGroup _) := rfl

/-- Compatibility of `N.uniformSpace` with the additive group operations on `X`. -/
theorem isUniformAddGroup (N : NNorm n X) : @IsUniformAddGroup X N.uniformSpace _ :=
  @isUniformAddGroup_of_addCommGroup X _ N.topologicalSpace
    (AddGroupFilterBasis.isTopologicalAddGroup _)

/-- Endows a real vector space `X` admitting `n` linearly independent vectors with its canonical
`NNormedSpace n X` structure induced by `N : NNorm n X`. -/
@[expose, instance_reducible]
noncomputable def toNNormedSpace (N : NNorm n X) (hli : ∃ v : Fin n → X, LinearIndependent ℝ v) :
    @NNormedSpace n X _ _ N.uniformSpace N.isUniformAddGroup :=
  let _ : UniformSpace X := N.uniformSpace
  have _ : IsUniformAddGroup X := N.isUniformAddGroup
  { toNNorm := N
    exists_linearIndependent := hli
    withSeminorms := ⟨rfl⟩ }

/-- Extracting `NNormedSpace.toNNorm` from `N.toNNormedSpace hli` recovers `N`. -/
theorem toNNorm_toNNormedSpace (N : NNorm n X) (hli : ∃ v : Fin n → X, LinearIndependent ℝ v) :
    (@NNormedSpace.toNNorm n X _ _ N.uniformSpace N.isUniformAddGroup (N.toNNormedSpace hli)) =
      N := rfl

/-- The topology generated by all centered Gähler `α`-balls `B_α(a; v₁, …, v_{n-1})` (`0 < α`)
coincides with the canonical locally convex topology `N.topologicalSpace`. -/
theorem ball_topology_eq (N : NNorm n X) :
    TopologicalSpace.generateFrom
      {U : Set X | ∃ (α : ℝ) (a : X) (v : Fin (n - 1) → X), 0 < α ∧ U = N.ball α a v} =
      N.topologicalSpace := by
  classical
  let S : Set (Set X) :=
    {U : Set X | ∃ (α : ℝ) (a : X) (v : Fin (n - 1) → X), 0 < α ∧ U = N.ball α a v}
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hU
    let _ : TopologicalSpace X := N.topologicalSpace
    have hws : WithSeminorms N.seminorm := ⟨rfl⟩
    have hopen : IsOpen U := hU
    refine @isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom S) U |>.mpr ?_
    intro a ha
    obtain ⟨F, ε, hε, hsub⟩ := (hws.mem_nhds_iff a U).mp (hopen.mem_nhds ha)
    refine ⟨⋂ μ ∈ F, N.ball ε a (fun j ↦ μ j + a), ?_, ?_, ?_⟩
    · intro x hx
      refine hsub ?_
      rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hε]
      simp only [Set.mem_iInter, N.ball_eq_seminorm_ball, add_sub_cancel_right] at hx ⊢
      exact hx
    · exact @isOpen_biInter_finset X (Fin (n - 1) → X) (TopologicalSpace.generateFrom S) F _
        fun μ _ ↦ TopologicalSpace.isOpen_generateFrom_of_mem ⟨ε, a, fun j ↦ μ j + a, hε, rfl⟩
    · simp only [Set.mem_iInter, N.mem_ball, sub_self, N.map_nnormCons_zero]
      exact fun _ _ ↦ hε
  · let _ : TopologicalSpace X := N.topologicalSpace
    have hws : WithSeminorms N.seminorm := ⟨rfl⟩
    have _ : IsTopologicalAddGroup X := AddGroupFilterBasis.isTopologicalAddGroup _
    refine le_generateFrom ?_
    rintro U ⟨α, a, v, _, rfl⟩
    rw [N.ball_eq_seminorm_ball]
    exact isOpen_Iio.preimage
      ((hws.continuous_seminorm (fun j ↦ v j - a)).comp (continuous_id.sub continuous_const))

/-- Steinitz exchange extension for `nnormCons`: if `X` contains a linearly independent `n`-tuple
over `ℝ`, then any nonzero vector `x ≠ 0` extends to a linearly independent `n`-tuple
`nnormCons x μ` for some `(n - 1)`-tuple `μ : Fin (n - 1) → X`. -/
theorem exists_linearIndependent_nnormCons_of_ne_zero
    (hli : ∃ v : Fin n → X, LinearIndependent ℝ v) {x : X} (hx : x ≠ 0) :
    ∃ μ : Fin (n - 1) → X, LinearIndependent ℝ (nnormCons x μ) := by
  rcases n with _ | m
  · exact ⟨0, linearIndependent_empty_type⟩
  · obtain ⟨v, hv⟩ := hli
    by_cases hspan : ∃ a : Fin (m + 1) → ℝ, x = ∑ k, a k • v k
    · obtain ⟨a, rfl⟩ := hspan
      have hex : ∃ k₀ : Fin (m + 1), a k₀ ≠ 0 := by
        by_contra! hzero
        exact hx (by simp [hzero])
      obtain ⟨k₀, hak₀⟩ := hex
      refine ⟨v ∘ k₀.succAbove, ?_⟩
      rw [nnormCons_succ, Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hc
      rw [Fin.sum_univ_succAbove _ k₀, smul_add, Finset.smul_sum, add_assoc,
        ← Finset.sum_add_distrib] at hc
      have hcomb : ∑ k : Fin (m + 1),
          k₀.insertNth (α := fun _ ↦ ℝ) (c 0 * a k₀)
            (fun j ↦ c 0 * a (k₀.succAbove j) + c j.succ) k • v k = 0 := by
        rw [Fin.sum_univ_succAbove _ k₀, Fin.insertNth_apply_same]
        simp only [Fin.insertNth_apply_succAbove, mul_smul, add_smul]
        exact hc
      have hd := Fintype.linearIndependent_iff.mp hv _ hcomb
      have hc0 : c 0 = 0 := by
        have h0 := hd k₀
        rw [Fin.insertNth_apply_same] at h0
        exact (mul_eq_zero.mp h0).resolve_right hak₀
      intro i
      refine Fin.cases hc0 (fun j ↦ ?_) i
      have hj := hd (k₀.succAbove j)
      rw [Fin.insertNth_apply_succAbove, hc0, zero_mul, zero_add] at hj
      exact hj
    · refine ⟨v ∘ Fin.castSucc, ?_⟩
      rw [nnormCons_succ, Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hc
      have hc0 : c 0 = 0 := by
        by_contra hc0
        refine hspan ⟨Fin.snoc (fun j ↦ -(c 0)⁻¹ * c j.succ) 0, ?_⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero]
        simp only [Fin.snoc_castSucc, mul_smul, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum]
        have hx' : c 0 • x = -∑ j : Fin m, c j.succ • v j.castSucc := eq_neg_of_add_eq_zero_left hc
        rw [← smul_neg, ← hx', smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hc0, zero_smul, zero_add] at hc
      have hv_cast : LinearIndependent ℝ (v ∘ Fin.castSucc) :=
        hv.comp _ (Fin.castSucc_injective m)
      have hcj := Fintype.linearIndependent_iff.mp hv_cast (fun j ↦ c j.succ) hc
      intro i
      exact Fin.cases hc0 hcj i

end CanonicalTopology

end NNorm

/-! ### Topological, separation, uniform, and sequential properties of `NNormedSpace` -/

namespace NNormedSpace

/-- Every `n`-normed space has arity `2 ≤ n`. -/
theorem two_le {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] : 2 ≤ n :=
  (NNormedSpace.toNNorm (n := n) (X := X)).two_le

/-- Every `n`-normed space has positive arity `0 < n`. -/
theorem pos {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] : 0 < n :=
  (NNormedSpace.toNNorm (n := n) (X := X)).pos

/-- Joint continuity of real scalar multiplication `(c, x) ↦ c • x` on an `n`-normed space. -/
theorem continuousSMul {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] : ContinuousSMul ℝ X :=
  (NNormedSpace.withSeminorms (n := n) (X := X)).continuousSMul

/-- Every `n`-normed space is a locally convex topological vector space over `ℝ`. -/
theorem locallyConvexSpace {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] : LocallyConvexSpace ℝ X :=
  (NNormedSpace.withSeminorms (n := n) (X := X)).toLocallyConvexSpace

section AmbientTopology

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- For any nonzero vector `x ≠ 0` in an `n`-normed space, there exists an `(n - 1)`-tuple `μ`
such that `0 < ‖x, μ₁, …, μ_{n-1}‖`. -/
theorem exists_nnorm_nnormCons_pos_of_ne_zero {x : X} (hx : x ≠ 0) :
    ∃ μ : Fin (n - 1) → X, 0 < nnorm (n := n) (nnormCons x μ) := by
  obtain ⟨μ, hμ⟩ := NNorm.exists_linearIndependent_nnormCons_of_ne_zero
    (NNormedSpace.exists_linearIndependent (n := n) (X := X)) hx
  exact ⟨μ, nnorm_pos_iff.mpr hμ⟩

/-- A vector `x` in an `n`-normed space vanishes whenever `‖x, μ₁, …, μ_{n-1}‖ = 0` for every
auxiliary `(n - 1)`-tuple `μ`. -/
theorem eq_zero_of_forall_nnorm_nnormCons_eq_zero {x : X}
    (h : ∀ μ : Fin (n - 1) → X, nnorm (n := n) (nnormCons x μ) = 0) : x = 0 := by
  by_contra hx
  obtain ⟨μ, hμ⟩ := exists_nnorm_nnormCons_pos_of_ne_zero (n := n) hx
  exact hμ.ne' (h μ)

end AmbientTopology

/-- Every `n`-normed space is Hausdorff (`T₂`), because its auxiliary seminorms separate nonzero
vectors from `0`. -/
theorem t2Space {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] : T2Space X := by
  let _ : T1Space X :=
    (NNormedSpace.withSeminorms (n := n) (X := X)).T1_of_separating fun x hx ↦ by
      obtain ⟨μ, hμ⟩ := exists_nnorm_nnormCons_pos_of_ne_zero (n := n) hx
      exact ⟨μ, hμ.ne'⟩
  infer_instance

section BallsAndSequences

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- Continuity of each auxiliary seminorm `x ↦ ‖x, μ₁, …, μ_{n-1}‖` on an `n`-normed space. -/
theorem continuous_seminorm (μ : Fin (n - 1) → X) :
    Continuous ((NNormedSpace.toNNorm (n := n) (X := X)).seminorm μ) :=
  (NNormedSpace.withSeminorms (n := n) (X := X)).continuous_seminorm μ

/-- Openness of every centered Gähler `α`-ball `B_α(a; v₁, …, v_{n-1})` in an `n`-normed space. -/
theorem isOpen_ball (α : ℝ) (a : X) (v : Fin (n - 1) → X) :
    IsOpen ((NNormedSpace.toNNorm (n := n) (X := X)).ball α a v) := by
  rw [(NNormedSpace.toNNorm (n := n) (X := X)).ball_eq_seminorm_ball]
  exact isOpen_Iio.preimage
    ((continuous_seminorm (n := n) (fun j ↦ v j - a)).comp (continuous_id.sub continuous_const))

/-- The center `a` belongs to the Gähler `α`-ball `B_α(a; v₁, …, v_{n-1})` if and only if
`0 < α`. -/
theorem self_mem_ball_iff {α : ℝ} {a : X} {v : Fin (n - 1) → X} :
    a ∈ (NNormedSpace.toNNorm (n := n) (X := X)).ball α a v ↔ 0 < α := by
  rw [NNorm.mem_ball, sub_self, NNorm.map_nnormCons_zero]

/-- Characterization of neighborhoods of `0` in an `n`-normed space as supersets of finite
intersections of origin Gähler balls `{x | ‖x, μ₁ - x, …, μ_{n-1} - x‖ < ε}` (`0 < ε`). -/
theorem mem_nhds_zero_iff_ball {U : Set X} :
    U ∈ 𝓝 (0 : X) ↔
      ∃ (F : Finset (Fin (n - 1) → X)) (ε : ℝ), 0 < ε ∧
        (⋂ μ ∈ F, {x : X | nnorm (n := n) (nnormCons x (fun j ↦ μ j - x)) < ε}) ⊆ U := by
  rw [(NNormedSpace.withSeminorms (n := n) (X := X)).mem_nhds_iff 0 U]
  refine exists_congr fun F ↦ exists_congr fun ε ↦ and_congr_right fun hε ↦ ?_
  have heq : ((F.sup (NNormedSpace.toNNorm (n := n) (X := X)).seminorm).ball 0 ε) =
      ⋂ μ ∈ F, {x : X | nnorm (n := n) (nnormCons x (fun j ↦ μ j - x)) < ε} := by
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hε]
    ext x
    simp only [Set.mem_iInter, Seminorm.mem_ball_zero, NNorm.seminorm_apply,
      NNormedSpace.toNNorm_apply, Set.mem_ofPred_eq]
    refine forall₂_congr fun μ _ ↦ ?_
    have hshift := nnorm_nnormCons_sub_shift (n := n) 0 x μ
    simp only [zero_sub, sub_zero, nnorm_nnormCons_neg] at hshift
    rw [hshift]
  rw [heq]

/-- Characterization of neighborhoods of a point `a` in an `n`-normed space as supersets of finite
intersections of centered Gähler balls `B_ε(a; v₁, …, v_{n-1})` (`0 < ε`). -/
theorem mem_nhds_iff_ball {a : X} {U : Set X} :
    U ∈ 𝓝 a ↔
      ∃ (F : Finset (Fin (n - 1) → X)) (ε : ℝ), 0 < ε ∧
        (⋂ v ∈ F, (NNormedSpace.toNNorm (n := n) (X := X)).ball ε a v) ⊆ U := by
  classical
  rw [(NNormedSpace.withSeminorms (n := n) (X := X)).mem_nhds_iff a U]
  constructor
  · rintro ⟨s, ε, hε, hs⟩
    refine ⟨s.image (fun μ j ↦ μ j + a), ε, hε, subset_trans ?_ hs⟩
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hε]
    intro x hx
    simp only [Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, NNorm.ball_eq_seminorm_ball, add_sub_cancel_right] at hx ⊢
    exact hx
  · rintro ⟨F, ε, hε, hF⟩
    refine ⟨F.image (fun v j ↦ v j - a), ε, hε, subset_trans ?_ hF⟩
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hε]
    intro x hx
    simp only [Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, NNorm.ball_eq_seminorm_ball] at hx ⊢
    exact hx

/-! ### Collapse of uniform-in-`μ` bounds -/

/-- Requiring `‖x - ζ, μ₁, …, μ_{n-1}‖ < ε` uniformly over all auxiliary tuples `μ` (`0 < ε`) is
equivalent to `x = ζ`, because scaling the last coordinate of `μ` makes the `n`-norm arbitrarily
large whenever `x ≠ ζ`. -/
theorem forall_aux_lt_iff_eq {x ζ : X} {ε : ℝ} (hε : 0 < ε) :
    (∀ μ : Fin (n - 1) → X, nnorm (n := n) (nnormCons (x - ζ) μ) < ε) ↔ x = ζ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨μ, hpos⟩ := exists_nnorm_nnormCons_pos_of_ne_zero (n := n) (sub_ne_zero.mpr hne)
    have hn2 : 2 ≤ n := two_le (n := n) (X := X)
    let jLast : Fin (n - 1) := ⟨n - 2, by omega⟩
    let c : ℝ := ε / nnorm (n := n) (nnormCons (x - ζ) μ)
    have hc : 0 < c := div_pos hε hpos
    have hlt := h (Function.update μ jLast (c • μ jLast))
    have hupd : nnormCons (x - ζ) (Function.update μ jLast (c • μ jLast)) =
        Function.update (nnormCons (x - ζ) μ) ⟨jLast.val + 1, by omega⟩
          (c • nnormCons (x - ζ) μ ⟨jLast.val + 1, by omega⟩) := by
      rw [nnormCons_succ_mk]
      exact nnormCons_update (by omega) (x - ζ) (c • μ jLast) μ jLast
    rw [hupd, nnorm_update_smul, abs_of_pos hc, div_mul_cancel₀ _ hpos.ne'] at hlt
    exact lt_irrefl ε hlt
  · rintro rfl μ
    simpa [sub_self] using hε

/-- Uniform-in-`μ` convergence `∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ μ, ‖x_k - ζ, μ‖ < ε` collapses to
eventual constancy `∀ᶠ k in atTop, x k = ζ`. -/
theorem uniform_aux_tendsto_iff_eventually_eq {x : ℕ → X} {ζ : X} :
    (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ μ : Fin (n - 1) → X,
      nnorm (n := n) (nnormCons (x k - ζ) μ) < ε) ↔
      ∀ᶠ k in Filter.atTop, x k = ζ := by
  rw [Filter.eventually_atTop]
  refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ε hε ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := h 1 one_pos
    exact ⟨N, fun k hk ↦ (forall_aux_lt_iff_eq (n := n) one_pos).mp (hN k hk)⟩
  · exact (forall_aux_lt_iff_eq (n := n) hε).mpr (hN k hk)

/-- The uniform-in-`μ` Cauchy condition `∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, ∀ μ, ‖x_k - x_m, μ‖ < ε`
collapses to eventual constancy `∃ ζ, ∀ᶠ k in atTop, x k = ζ`. -/
theorem uniform_aux_cauchy_iff_eventually_const {x : ℕ → X} :
    (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N, ∀ μ : Fin (n - 1) → X,
      nnorm (n := n) (nnormCons (x k - x m) μ) < ε) ↔
      ∃ ζ : X, ∀ᶠ k in Filter.atTop, x k = ζ := by
  simp_rw [Filter.eventually_atTop]
  refine ⟨fun h ↦ ?_, fun ⟨ζ, N, hN⟩ ε hε ↦ ⟨N, fun k hk m hm ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := h 1 one_pos
    exact ⟨x N, N, fun k hk ↦ (forall_aux_lt_iff_eq (n := n) one_pos).mp (hN k hk N le_rfl)⟩
  · refine (forall_aux_lt_iff_eq (n := n) hε).mpr ?_
    rw [hN k hk, hN m hm]

/-! ### Sequential, Cauchy, uniform, and spanning characterizations -/

/-- Filter convergence in an `n`-normed space holds if and only if every auxiliary seminorm
`k ↦ ‖x k - ζ, μ₁, …, μ_{n-1}‖` tends to `0`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {x : ι → X} {ζ : X} :
    Filter.Tendsto x l (𝓝 ζ) ↔
      ∀ μ : Fin (n - 1) → X,
        Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (x k - ζ) μ)) l (𝓝 0) := by
  rw [(NNormedSpace.withSeminorms (n := n) (X := X)).tendsto_nhds x ζ]
  refine forall_congr' fun μ ↦ ?_
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ Filter.eventually_congr (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (nnorm_nonneg _), NNorm.seminorm_apply,
    NNormedSpace.toNNorm_apply]

/-- Sequential convergence `x_k → ζ` as `k → ∞` in an `n`-normed space holds if and only if for
each fixed auxiliary `(n - 1)`-tuple `μ` and each `ε > 0`, `‖x_k - ζ, μ‖ < ε` eventually. -/
theorem tendsto_atTop_nhds_iff {x : ℕ → X} {ζ : X} :
    Filter.Tendsto x Filter.atTop (𝓝 ζ) ↔
      ∀ μ : Fin (n - 1) → X, ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
        nnorm (n := n) (nnormCons (x k - ζ) μ) < ε := by
  simpa [NNorm.seminorm_apply] using
    (NNormedSpace.withSeminorms (n := n) (X := X)).tendsto_nhds_atTop x ζ

/-- A sequence `(x_k)` in an `n`-normed space is Cauchy if and only if for each fixed auxiliary
`(n - 1)`-tuple `μ` and each `ε > 0`, `‖x_k - x_m, μ‖ < ε` for all sufficiently large `k, m`. -/
theorem cauchySeq_iff {x : ℕ → X} :
    CauchySeq x ↔
      ∀ μ : Fin (n - 1) → X, ∀ ε > 0, ∃ t₀ : ℕ, ∀ k ≥ t₀, ∀ m ≥ t₀,
        nnorm (n := n) (nnormCons (x k - x m) μ) < ε := by
  rw [CauchySeq, IsUniformAddGroup.cauchy_map_iff_tendsto,
    and_iff_right (Filter.atTop_neBot (α := ℕ)), tendsto_nhds_iff (n := n)]
  refine forall_congr' fun μ ↦ ?_
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [sub_zero, Real.dist_0_eq_abs, abs_of_nonneg (nnorm_nonneg _)]
  constructor
  · intro h
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp h
    obtain ⟨t₁, ht₁⟩ := Filter.mem_atTop_sets.mp hU
    obtain ⟨t₂, ht₂⟩ := Filter.mem_atTop_sets.mp hV
    refine ⟨max t₁ t₂, fun k hk m hm ↦ ?_⟩
    exact @hsub (k, m) ⟨ht₁ k ((le_max_left _ _).trans hk), ht₂ m ((le_max_right _ _).trans hm)⟩
  · rintro ⟨t₀, ht₀⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici t₀, Filter.mem_atTop t₀,
      Set.Ici t₀, Filter.mem_atTop t₀, ?_⟩
    rintro ⟨k, m⟩ ⟨hk, hm⟩
    exact ht₀ k hk m hm

/-- Spanning-set reduction: if `S ⊆ X` spans `X` over `ℝ`, then `‖z k, ν₁, …, ν_{n-1}‖ → 0` holds
for all `(n - 1)`-tuples `ν` in `X` if and only if it holds for all `(n - 1)`-tuples with entries
in `S`. -/
theorem forall_tendsto_nnormCons_iff_of_span_eq_top {ι : Type*} {l : Filter ι} {S : Set X}
    (hS : Submodule.span ℝ S = ⊤) (z : ι → X) :
    (∀ ν : Fin (n - 1) → X,
      Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (z k) ν)) l (𝓝 0)) ↔
      (∀ s : Fin (n - 1) → S,
        Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (z k) (fun i ↦ (s i : X)))) l (𝓝 0)) := by
  refine ⟨fun h s ↦ h (fun i ↦ (s i : X)), fun hs ↦ ?_⟩
  have hn0 : 0 < n := pos (n := n) (X := X)
  suffices ∀ r ≤ n - 1, ∀ ν : Fin (n - 1) → X, (∀ i : Fin (n - 1), r ≤ i.val → ν i ∈ S) →
      Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (z k) ν)) l (𝓝 0) by
    intro ν
    exact this (n - 1) le_rfl ν fun i hi ↦ absurd i.isLt (not_lt.mpr hi)
  intro r
  induction r with
  | zero =>
    intro _ ν hν
    exact hs fun i ↦ ⟨ν i, hν i (Nat.zero_le _)⟩
  | succ r ih =>
    intro hr ν hν
    let jr : Fin (n - 1) := ⟨r, hr⟩
    let jn : Fin n := ⟨r + 1, by omega⟩
    have hmem : ν jr ∈ Submodule.span ℝ S := hS ▸ Submodule.mem_top
    have hgoal : ∀ w ∈ Submodule.span ℝ S,
        Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (z k) (Function.update ν jr w)))
          l (𝓝 0) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro u hu
        refine ih (Nat.le_of_succ_le hr) (Function.update ν jr u) fun i hi ↦ ?_
        by_cases hij : i = jr
        · subst hij; simpa using hu
        · have hne : i.val ≠ r := fun hval ↦ hij (Fin.ext hval)
          rw [Function.update_of_ne hij]
          exact hν i (by omega)
      · simp_rw [nnormCons_update hn0 _ (0 : X) ν jr, nnorm_update_zero]
        exact tendsto_const_nhds
      · intro x y _ _ hx hy
        refine squeeze_zero (fun _ ↦ nnorm_nonneg _) (fun k ↦ ?_) (by simpa using hx.add hy)
        simp_rw [nnormCons_update hn0 (z k) _ ν jr]
        exact nnorm_update_add_le (nnormCons (z k) ν) jn x y
      · intro c x _ hx
        have hsmul : (fun k ↦ nnorm (n := n) (nnormCons (z k) (Function.update ν jr (c • x)))) =
            fun k ↦ |c| * nnorm (n := n) (nnormCons (z k) (Function.update ν jr x)) := by
          ext k
          simp_rw [nnormCons_update hn0 (z k) _ ν jr]
          exact nnorm_update_smul_any (nnormCons (z k) ν) jn c x
        rw [hsmul]
        simpa using hx.const_mul |c|
    simpa [Function.update_eq_self] using hgoal (ν jr) hmem

end BallsAndSequences

private lemma mem_finset_sup_ball_iff {k : ℕ} {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [UniformSpace Z] [IsUniformAddGroup Z] [NNormedSpace k Z]
    (F : Finset (Fin (k - 1) → Z)) {r : ℝ} (hr : 0 < r) (z : Z) :
    z ∈ (F.sup (NNormedSpace.toNNorm (n := k) (X := Z)).seminorm).ball 0 r ↔
      ∀ μ ∈ F, nnorm (n := k) (nnormCons z μ) < r := by
  rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr]
  simp

section TwoSpaceUniform

/-- Uniform continuity of `f : X → Y` on a subset `A ⊆ X` from an `n`-normed space `X` to an
`m`-normed space `Y` holds if and only if each target auxiliary seminorm `ν` is controlled within
`ε > 0` by a finite family `F` of domain auxiliary seminorms within some `δ > 0`. -/
theorem uniformContinuousOn_iff {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
    {m : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [UniformSpace Y] [IsUniformAddGroup Y] [NNormedSpace m Y]
    {A : Set X} {f : X → Y} :
    UniformContinuousOn f A ↔
      ∀ (ν : Fin (m - 1) → Y), ∀ ε > 0,
        ∃ (F : Finset (Fin (n - 1) → X)) (δ : ℝ), 0 < δ ∧
          ∀ x ∈ A, ∀ y ∈ A,
            (∀ μ ∈ F, nnorm (n := n) (nnormCons (x - y) μ) < δ) →
              nnorm (n := m) (nnormCons (f x - f y) ν) < ε := by
  classical
  have hbX := ((NNormedSpace.withSeminorms (n := n) (X := X)).hasBasis_zero_ball
    ).uniformity_of_nhds_zero_swapped
  have hbY := ((NNormedSpace.withSeminorms (n := m) (X := Y)).hasBasis_zero_ball
    ).uniformity_of_nhds_zero_swapped
  rw [hbX.uniformContinuousOn_iff hbY]
  simp only [Prod.forall, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · intro h ν ε hε
    obtain ⟨F, δ, hδ, hF⟩ := h {ν} ε hε
    refine ⟨F, δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have hout := (mem_finset_sup_ball_iff {ν} hε (f x - f y)).mp
      (hF x hx y hy ((mem_finset_sup_ball_iff F hδ (x - y)).mpr hxy))
    exact hout ν (Finset.mem_singleton_self ν)
  · intro h G ε hε
    suffices ∃ (F : Finset (Fin (n - 1) → X)) (δ : ℝ), 0 < δ ∧
        ∀ x ∈ A, ∀ y ∈ A,
          (∀ μ ∈ F, nnorm (n := n) (nnormCons (x - y) μ) < δ) →
            ∀ ν ∈ G, nnorm (n := m) (nnormCons (f x - f y) ν) < ε by
      obtain ⟨F, δ, hδ, hF⟩ := this
      refine ⟨F, δ, hδ, fun x hx y hy hxy ↦
        (mem_finset_sup_ball_iff G hε (f x - f y)).mpr ?_⟩
      exact hF x hx y hy ((mem_finset_sup_ball_iff F hδ (x - y)).mp hxy)
    induction G using Finset.induction_on with
    | empty => exact ⟨∅, 1, one_pos, fun _ _ _ _ _ ν hν ↦ absurd hν (Finset.notMem_empty ν)⟩
    | insert ν G' _ ih =>
      obtain ⟨F₁, δ₁, hδ₁, h₁⟩ := h ν ε hε
      obtain ⟨F₂, δ₂, hδ₂, h₂⟩ := ih
      refine ⟨F₁ ∪ F₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy μ' hμ' ↦ ?_⟩
      rcases Finset.mem_insert.mp hμ' with rfl | hG'
      · exact h₁ x hx y hy fun μ hμ ↦
          lt_of_lt_of_le (hxy μ (Finset.mem_union_left F₂ hμ)) (min_le_left _ _)
      · exact h₂ x hx y hy (fun μ hμ ↦
          lt_of_lt_of_le (hxy μ (Finset.mem_union_right F₁ hμ)) (min_le_right _ _)) μ' hG'

/-- Uniform convergence of a family of functions `F : ι → X → Y` to `f : X → Y` on `A ⊆ X` along
a filter `l` holds if and only if for every target auxiliary `(m - 1)`-tuple `ν` and `ε > 0`,
eventually `‖F t x - f x, ν‖ < ε` for all `x ∈ A`. -/
theorem tendstoUniformlyOn_iff {ι : Type*} {l : Filter ι} {X : Type*} {m : ℕ} {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y] [NNormedSpace m Y]
    {F : ι → X → Y} {f : X → Y} {A : Set X} :
    TendstoUniformlyOn F f l A ↔
      ∀ (ν : Fin (m - 1) → Y), ∀ ε > 0, ∀ᶠ t in l, ∀ x ∈ A,
        nnorm (n := m) (nnormCons (F t x - f x) ν) < ε := by
  rw [IsTopologicalAddGroup.tendstoUniformlyOn_iff F f l A IsUniformAddGroup.rightUniformSpace_eq]
  constructor
  · intro h ν ε hε
    have hball : ((NNormedSpace.toNNorm (n := m) (X := Y)).seminorm ν).ball 0 ε ∈ 𝓝 (0 : Y) :=
      Seminorm.ball_mem_nhds (continuous_seminorm (n := m) ν) hε
    filter_upwards [h _ hball] with t ht x hx
    simpa using ht x hx
  · intro h U hU
    obtain ⟨G, ε, hε, hGU⟩ :=
      ((NNormedSpace.withSeminorms (n := m) (X := Y)).mem_nhds_iff 0 U).mp hU
    have hev : ∀ᶠ t in l, ∀ ν ∈ G, ∀ x ∈ A,
        nnorm (n := m) (nnormCons (F t x - f x) ν) < ε :=
      G.eventually_all.mpr fun ν _ ↦ h ν ε hε
    filter_upwards [hev] with t ht x hx
    refine hGU ?_
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hε]
    simp only [Set.mem_iInter, Seminorm.mem_ball_zero, NNorm.seminorm_apply,
      NNormedSpace.toNNorm_apply]
    exact fun ν hν ↦ ht ν hν x hx

end TwoSpaceUniform

/-- In a first-countable uniform additive group (and in particular any first-countable `n`-normed
space), uniform completeness (`CompleteSpace X`) is equivalent to sequential completeness: every
Cauchy sequence converges. -/
theorem completeSpace_iff_forall_cauchySeq_tendsto {X : Type*} [AddGroup X] [UniformSpace X]
    [IsUniformAddGroup X] [FirstCountableTopology X] :
    CompleteSpace X ↔
      ∀ x : ℕ → X, CauchySeq x → ∃ ζ : X, Filter.Tendsto x Filter.atTop (𝓝 ζ) := by
  refine ⟨fun _ _ hx ↦ cauchySeq_tendsto_of_complete hx, fun h ↦ ?_⟩
  have : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.complete_of_cauchySeq_tendsto h

end NNormedSpace

end PaperLib
