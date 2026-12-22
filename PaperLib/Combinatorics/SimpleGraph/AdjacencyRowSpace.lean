module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Real Adjacency Row Space, Nullity, Core and Nut Graphs, and the ACK Conjecture

This module develops the linear-algebraic theory of the real adjacency matrix of a finite simple
graph under standard Lean axioms, covering the adjacency nullity and row space, orthogonal
duality with the adjacency kernel, core vertices and core graphs (Gutman and Sciriha, 1996;
Sciriha, 2007), nut graphs and their full-adjugate and vertex-deletion characterizations
(Sciriha and Gutman, 1998), and the `{0, 1}` adjacency row-space conjecture of Akbari, Cameron,
and Khosrovshahi (2004).

## Main declarations

- **Adjacency nullity and row space**: `SimpleGraph.adjNullity`,
  `SimpleGraph.adjNullity_eq_finrank_ker`, `SimpleGraph.rank_adjMatrix_add_adjNullity`,
  `SimpleGraph.Iso.adjNullity_eq`, `SimpleGraph.adjNullity_bot`, `SimpleGraph.adjNullity_pos_iff`,
  `SimpleGraph.adjRowSpace`, `SimpleGraph.adjRowSpace_eq_span_range`,
  `SimpleGraph.adjRowSpace_eq_range_vecMulLinear`, `SimpleGraph.adjRowSpace_eq_range_mulVecLin`,
  `SimpleGraph.mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero`.
- **Core vertices and core graphs**: `SimpleGraph.IsCoreVertex`, `SimpleGraph.isCoreVertex_iff`,
  `SimpleGraph.IsCoreGraph`, `SimpleGraph.isCoreGraph_iff`, `SimpleGraph.Iso.isCoreGraph_iff`,
  `SimpleGraph.isCoreGraph_iff_exists_full_ker`.
- **Nut graphs**: `SimpleGraph.IsNutGraph`, `SimpleGraph.isNutGraph_iff`,
  `SimpleGraph.Iso.isNutGraph_iff`, `SimpleGraph.IsNutGraph.isCoreGraph`,
  `SimpleGraph.isNutGraph_iff_isCoreGraph_and_adjNullity_eq_one`,
  `SimpleGraph.IsNutGraph.two_le_degree`, `SimpleGraph.IsNutGraph.not_isBipartite`,
  `SimpleGraph.isNutGraph_iff_det_eq_zero_and_adjugate_ne_zero`,
  `SimpleGraph.IsNutGraph.isUnit_det_induce_ne`, `SimpleGraph.exists_isNutGraph_fin_seven`.
- **Akbari–Cameron–Khosrovshahi property and conjecture**: `SimpleGraph.HasAckRowSpaceVec`,
  `SimpleGraph.hasAckRowSpaceVec_iff`, `SimpleGraph.Iso.hasAckRowSpaceVec_iff`,
  `SimpleGraph.hasAckRowSpaceVec_of_adjNullity_eq_zero`,
  `SimpleGraph.hasAckRowSpaceVec_of_isUnit_det`, `SimpleGraph.not_hasAckRowSpaceVec_bot`,
  `SimpleGraph.AkbariCameronKhosrovshahiConjecture`,
  `SimpleGraph.AkbariCameronKhosrovshahiConjecture.hasAckRowSpaceVec`.

## References

* S. Akansha, K. C. Sivakumar, *Affirmative Results on a Conjecture on the Column Space of the
  Adjacency Matrix*, arXiv:2601.02746 (2026) (source licensed under CC0 1.0).
-/

public section

open Matrix

namespace SimpleGraph

/-! ### 1. Real Adjacency Nullity and Row Space -/

private lemma classical_adjMatrix_eq {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix ℝ V G d₁ _ _ = @SimpleGraph.adjMatrix ℝ V G d₂ _ _ := by
  congr

private lemma iso_adjMatrix_mulVec_comp_symm {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x : V → ℝ) (w : W) :
    (H.adjMatrix ℝ *ᵥ (x ∘ e.symm)) w = (G.adjMatrix ℝ *ᵥ x) (e.symm w) := by
  rw [← e.reindex_adjMatrix (α := ℝ)]
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply]
  exact e.toEquiv.symm.sum_comp (fun v ↦ G.adjMatrix ℝ (e.symm w) v * x v)

private lemma iso_adjMatrix_mulVec_comp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (y : W → ℝ) (v : V) :
    (G.adjMatrix ℝ *ᵥ (y ∘ e)) v = (H.adjMatrix ℝ *ᵥ y) (e v) := by
  simpa using iso_adjMatrix_mulVec_comp_symm e.symm y v

/-- The real adjacency nullity of a finite simple graph `G`, defined as the dimension over `ℝ`
of the kernel of left multiplication by its real adjacency matrix. -/
noncomputable def adjNullity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Module.finrank ℝ (LinearMap.ker ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ).mulVecLin)

/-- Definitional expansion of `SimpleGraph.adjNullity`. -/
theorem adjNullity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.adjNullity =
      Module.finrank ℝ
        (LinearMap.ker ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ).mulVecLin) := by
  rfl

/-- Characterization of `SimpleGraph.adjNullity` for any decidable adjacency instance. -/
@[simp]
theorem adjNullity_eq_finrank_ker {V : Type*} [Fintype V] (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] :
    G.adjNullity = Module.finrank ℝ (LinearMap.ker (G.adjMatrix ℝ).mulVecLin) := by
  rw [adjNullity_def, classical_adjMatrix_eq G _ inst]

/-- The real adjacency nullity of `G` is at most the number of vertices. -/
theorem adjNullity_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.adjNullity ≤ Fintype.card V := by
  classical
  rw [adjNullity_eq_finrank_ker]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)

/-- Rank-nullity identity for the real adjacency matrix of a finite simple graph. -/
theorem rank_adjMatrix_add_adjNullity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).rank + G.adjNullity = Fintype.card V := by
  rw [← Matrix.finrank_range_mulVecLin, adjNullity_eq_finrank_ker,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- Graph isomorphisms preserve real adjacency nullity. -/
theorem Iso.adjNullity_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.adjNullity = H.adjNullity := by
  classical
  rw [adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]
  let φ : (V → ℝ) ≃ₗ[ℝ] (W → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.toEquiv.symm
  have hker :
      (LinearMap.ker (G.adjMatrix ℝ).mulVecLin).map φ.toLinearMap =
        LinearMap.ker (H.adjMatrix ℝ).mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      ext w
      change (H.adjMatrix ℝ *ᵥ (x ∘ e.symm)) w = 0
      rw [iso_adjMatrix_mulVec_comp_symm e x w, congrFun hx (e.symm w), Pi.zero_apply]
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      ext v
      change (G.adjMatrix ℝ *ᵥ (y ∘ e)) v = 0
      rw [iso_adjMatrix_mulVec_comp e y v, congrFun hy (e v), Pi.zero_apply]
  rw [← hker]
  exact (φ.submoduleMap (LinearMap.ker (G.adjMatrix ℝ).mulVecLin)).finrank_eq

/-- On an empty vertex type, the real adjacency nullity is zero. -/
@[simp]
theorem adjNullity_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.adjNullity = 0 := by
  have h := G.adjNullity_le_card
  simp only [Fintype.card_eq_zero, nonpos_iff_eq_zero] at h
  exact h

/-- The edgeless graph on `V` has real adjacency nullity equal to `Fintype.card V`. -/
@[simp high]
theorem adjNullity_bot (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).adjNullity = Fintype.card V := by
  classical
  rw [adjNullity_eq_finrank_ker, adjMatrix_bot]
  have hker : LinearMap.ker (0 : Matrix V V ℝ).mulVecLin = ⊤ := by
    ext x
    simp
  rw [hker, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- A finite simple graph has positive real adjacency nullity if and only if its real adjacency
matrix admits a nonzero kernel vector. -/
theorem adjNullity_pos_iff_exists_mulVec_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 < G.adjNullity ↔ ∃ x : V → ℝ, x ≠ 0 ∧ (G.adjMatrix ℝ) *ᵥ x = 0 := by
  rw [adjNullity_eq_finrank_ker, Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨⟨x, hx⟩, hne⟩
    exact ⟨x, fun h0 ↦ hne (Subtype.ext h0), hx⟩
  · rintro ⟨x, hne, hx⟩
    exact ⟨⟨x, hx⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩

/-- A finite simple graph has positive real adjacency nullity if and only if the determinant of
its real adjacency matrix is not a unit. -/
theorem adjNullity_pos_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 < G.adjNullity ↔ ¬ IsUnit (G.adjMatrix ℝ).det := by
  rw [adjNullity_pos_iff_exists_mulVec_eq_zero, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]

/-- The real adjacency row space of a simple graph `G`, defined as the `ℝ`-linear span of the
rows of its real adjacency matrix. -/
noncomputable def adjRowSpace {V : Type*} (G : SimpleGraph V) :
    Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ (Set.range ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ))

/-- Definitional expansion of `SimpleGraph.adjRowSpace`. -/
theorem adjRowSpace_def {V : Type*} (G : SimpleGraph V) :
    G.adjRowSpace =
      Submodule.span ℝ (Set.range ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ)) := by
  rfl

/-- Characterization of `SimpleGraph.adjRowSpace` for any decidable adjacency instance. -/
@[simp]
theorem adjRowSpace_eq_span_range {V : Type*} (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] :
    G.adjRowSpace = Submodule.span ℝ (Set.range (G.adjMatrix ℝ)) := by
  rw [adjRowSpace_def, classical_adjMatrix_eq G _ inst]

/-- The real adjacency row space equals the range of `vecMulLinear` of `G.adjMatrix ℝ`. -/
theorem adjRowSpace_eq_range_vecMulLinear {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjRowSpace = LinearMap.range (G.adjMatrix ℝ).vecMulLinear := by
  rw [adjRowSpace_eq_span_range, range_vecMulLinear]
  rfl

/-- By symmetry of the adjacency matrix, the real adjacency row space equals the column space
(range of `mulVecLin`) of `G.adjMatrix ℝ`. -/
theorem adjRowSpace_eq_range_mulVecLin {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjRowSpace = LinearMap.range (G.adjMatrix ℝ).mulVecLin := by
  rw [adjRowSpace_eq_range_vecMulLinear]
  ext w
  simp only [LinearMap.mem_range, vecMulLinear_apply, mulVecLin_apply]
  refine exists_congr fun u ↦ ?_
  rw [← mulVec_transpose, G.isSymm_adjMatrix.eq]

/-- Rank-nullity decomposition between `SimpleGraph.adjRowSpace` and `SimpleGraph.adjNullity`. -/
theorem finrank_adjRowSpace_add_adjNullity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Module.finrank ℝ G.adjRowSpace + G.adjNullity = Fintype.card V := by
  classical
  rw [adjRowSpace_eq_range_mulVecLin, adjNullity_eq_finrank_ker,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- The real adjacency row space of the edgeless graph is trivial. -/
@[simp high]
theorem adjRowSpace_bot (V : Type*) :
    (⊥ : SimpleGraph V).adjRowSpace = ⊥ := by
  rw [adjRowSpace_eq_span_range, adjMatrix_bot, Submodule.span_eq_bot]
  rintro _ ⟨u, rfl⟩
  rfl

/-- **Orthogonal duality of the adjacency row space**: a vector `w : V → ℝ` lies in the real
adjacency row space of `G` if and only if `w` is orthogonal under the standard dot product to
every vector in the kernel of `G.adjMatrix ℝ`. -/
theorem mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    w ∈ G.adjRowSpace ↔ ∀ x : V → ℝ, (G.adjMatrix ℝ) *ᵥ x = 0 → w ⬝ᵥ x = 0 := by
  let A := G.adjMatrix ℝ
  have hsymm : A.IsSymm := G.isSymm_adjMatrix
  have horth : ∀ r ∈ LinearMap.range A.mulVecLin, ∀ x : V → ℝ, A *ᵥ x = 0 → r ⬝ᵥ x = 0 := by
    rintro _ ⟨u, rfl⟩ x hx
    rw [mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, hx,
      zero_dotProduct]
  rw [adjRowSpace_eq_range_mulVecLin]
  refine ⟨fun hw x hx ↦ horth w hw x hx, fun hw ↦ ?_⟩
  have hdisj : Disjoint (LinearMap.range A.mulVecLin) (LinearMap.ker A.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro z hzr hzk
    exact dotProduct_self_eq_zero.mp (horth z hzr z hzk)
  have hdim :
      Module.finrank ℝ (V → ℝ) ≤
        Module.finrank ℝ (LinearMap.range A.mulVecLin) +
          Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    (LinearMap.finrank_range_add_finrank_ker A.mulVecLin).symm.le
  have hcompl : IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker A.mulVecLin) :=
    (Submodule.isCompl_iff_disjoint _ _ hdim).mpr hdisj
  have htop : w ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.ker A.mulVecLin := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨r, hr, k, hk, rfl⟩ := Submodule.mem_sup.mp htop
  have hwk : (r + k) ⬝ᵥ k = 0 := hw k hk
  rw [add_dotProduct, horth r hr k hk, zero_add] at hwk
  rw [dotProduct_self_eq_zero.mp hwk, add_zero]
  exact hr

/-! ### 2. Core Vertices, Core Graphs, and Nut Graphs -/

/-- A vertex `v` of a finite simple graph `G` is a **core vertex** (Sciriha, 2007) if some real
adjacency kernel vector is nonzero at `v`. -/
def IsCoreVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x : V → ℝ, ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) *ᵥ x = 0 ∧ x v ≠ 0

/-- Definitional expansion of `SimpleGraph.IsCoreVertex`. -/
theorem isCoreVertex_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.IsCoreVertex v =
      (∃ x : V → ℝ,
        ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) *ᵥ x = 0 ∧ x v ≠ 0) := by
  rfl

/-- Characterization of `SimpleGraph.IsCoreVertex` for any decidable adjacency instance. -/
@[simp]
theorem isCoreVertex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [inst : DecidableRel G.Adj]
    (v : V) :
    G.IsCoreVertex v ↔ ∃ x : V → ℝ, (G.adjMatrix ℝ) *ᵥ x = 0 ∧ x v ≠ 0 := by
  rw [isCoreVertex_def, classical_adjMatrix_eq G _ inst]

/-- Graph isomorphisms preserve core vertices. -/
theorem Iso.isCoreVertex_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    H.IsCoreVertex (e v) ↔ G.IsCoreVertex v := by
  classical
  simp only [SimpleGraph.isCoreVertex_iff]
  constructor
  · rintro ⟨y, hy, hyv⟩
    refine ⟨y ∘ e, ?_, hyv⟩
    ext u
    rw [iso_adjMatrix_mulVec_comp e y u, congrFun hy (e u)]
    rfl
  · rintro ⟨x, hx, hxv⟩
    refine ⟨x ∘ e.symm, ?_, by simpa using hxv⟩
    ext w
    rw [iso_adjMatrix_mulVec_comp_symm e x w, congrFun hx (e.symm w)]
    rfl

/-- A finite simple graph `G` is a **core graph** (singular graph without core-forbidden vertices)
if its vertex set is nonempty and every vertex is a core vertex. -/
def IsCoreGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ v : V, G.IsCoreVertex v

/-- Definitional expansion of `SimpleGraph.IsCoreGraph`. -/
theorem isCoreGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsCoreGraph = (Nonempty V ∧ ∀ v : V, G.IsCoreVertex v) := by
  rfl

/-- Characterization of `SimpleGraph.IsCoreGraph`. -/
@[simp]
theorem isCoreGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsCoreGraph ↔ Nonempty V ∧ ∀ v : V, G.IsCoreVertex v := by
  rfl

/-- Graph isomorphisms preserve core graphs. -/
theorem Iso.isCoreGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCoreGraph ↔ H.IsCoreGraph := by
  simp only [SimpleGraph.isCoreGraph_iff]
  refine and_congr e.toEquiv.nonempty_congr
    ⟨fun h w ↦ ?_, fun h v ↦ (e.isCoreVertex_iff v).mp (h _)⟩
  simpa using (e.isCoreVertex_iff (e.symm w)).mpr (h (e.symm w))

/-- Every core graph has positive real adjacency nullity. -/
theorem IsCoreGraph.adjNullity_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsCoreGraph) : 0 < G.adjNullity := by
  classical
  obtain ⟨⟨v⟩, hcore⟩ := (isCoreGraph_iff G).mp hG
  obtain ⟨x, hx, hxv⟩ := (isCoreVertex_iff G v).mp (hcore v)
  exact (adjNullity_pos_iff_exists_mulVec_eq_zero G).mpr ⟨x, fun h0 ↦ hxv (by simp [h0]), hx⟩

/-- **Full kernel vector characterization of core graphs** (Gutman and Sciriha, 1996; Sciriha,
2007): a finite simple graph is a core graph if and only if its vertex set is nonempty and its
real adjacency matrix admits a single nowhere-zero kernel vector. -/
theorem isCoreGraph_iff_exists_full_ker {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsCoreGraph ↔ Nonempty V ∧ ∃ x : V → ℝ, (G.adjMatrix ℝ) *ᵥ x = 0 ∧ ∀ v : V, x v ≠ 0 := by
  simp only [isCoreGraph_iff, isCoreVertex_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcore ↦ ?_, fun ⟨x, hx, hfull⟩ v ↦ ⟨x, hx, hfull v⟩⟩
  classical
  let A := G.adjMatrix ℝ
  suffices hfin : ∀ s : Finset V, ∃ x : V → ℝ, A *ᵥ x = 0 ∧ ∀ v ∈ s, x v ≠ 0 by
    obtain ⟨x, hx, hfull⟩ := hfin Finset.univ
    exact ⟨x, hx, fun v ↦ hfull v (Finset.mem_univ v)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert v₀ s hv₀ ih =>
    obtain ⟨x, hx, hxs⟩ := ih
    by_cases hxv₀ : x v₀ ≠ 0
    · refine ⟨x, hx, fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hxv₀
      · exact hxs v hvs
    · push Not at hxv₀
      obtain ⟨y, hy, hyv₀⟩ := hcore v₀
      let S : ℝ := ∑ u ∈ s, |y u| / |x u|
      have hS_nonneg : 0 ≤ S :=
        Finset.sum_nonneg fun u _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
      have hden_pos : 0 < 1 + S := by linarith
      let t : ℝ := (1 + S)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hden_pos
      refine ⟨x + t • y, ?_, fun v hv ↦ ?_⟩
      · rw [mulVec_add, mulVec_smul, hx, hy, smul_zero, add_zero]
      · rcases Finset.mem_insert.mp hv with rfl | hvs
        · simp [hxv₀, ht_pos.ne', hyv₀]
        · have hxv_pos : 0 < |x v| := abs_pos.mpr (hxs v hvs)
          have hterm_le : |y v| / |x v| ≤ S :=
            Finset.single_le_sum (f := fun u ↦ |y u| / |x u|)
              (fun u _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)) hvs
          have hlt : t * |y v| < |x v| := by
            have h1 : |y v| / |x v| < 1 + S := by linarith
            have h2 : |y v| < (1 + S) * |x v| := (div_lt_iff₀ hxv_pos).mp h1
            have h3 : t * |y v| < t * ((1 + S) * |x v|) := mul_lt_mul_of_pos_left h2 ht_pos
            simpa [t, inv_mul_cancel_left₀ hden_pos.ne'] using h3
          intro hsum0
          have heq : t * y v = -x v := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum0
            linarith
          have habs : t * |y v| = |x v| := by
            calc
              t * |y v| = |t * y v| := by rw [abs_mul, abs_of_pos ht_pos]
              _ = |-x v| := by rw [heq]
              _ = |x v| := abs_neg (x v)
          linarith

/-- A finite simple graph `G` is a **nut graph** (Sciriha and Gutman, 1998) if it has at least
two vertices (`Nontrivial V`), real adjacency nullity equal to `1`, and every nonzero real
adjacency kernel vector is nowhere zero. -/
def IsNutGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Nontrivial V ∧ G.adjNullity = 1 ∧
    ∀ x : V → ℝ, ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) *ᵥ x = 0 →
      x ≠ 0 → ∀ v : V, x v ≠ 0

/-- Definitional expansion of `SimpleGraph.IsNutGraph`. -/
theorem isNutGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsNutGraph =
      (Nontrivial V ∧ G.adjNullity = 1 ∧
        ∀ x : V → ℝ, ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) *ᵥ x = 0 →
          x ≠ 0 → ∀ v : V, x v ≠ 0) := by
  rfl

/-- Characterization of `SimpleGraph.IsNutGraph` for any decidable adjacency instance. -/
@[simp]
theorem isNutGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [inst : DecidableRel G.Adj] :
    G.IsNutGraph ↔
      Nontrivial V ∧ G.adjNullity = 1 ∧
        ∀ x : V → ℝ, (G.adjMatrix ℝ) *ᵥ x = 0 → x ≠ 0 → ∀ v : V, x v ≠ 0 := by
  rw [isNutGraph_def, classical_adjMatrix_eq G _ inst]

/-- Graph isomorphisms preserve nut graphs. -/
theorem Iso.isNutGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsNutGraph ↔ H.IsNutGraph := by
  classical
  simp only [SimpleGraph.isNutGraph_iff]
  refine and_congr e.toEquiv.nontrivial_congr (and_congr (by rw [e.adjNullity_eq]) ?_)
  constructor
  · intro hG y hy hy_ne w
    have hx_ker : (G.adjMatrix ℝ) *ᵥ (y ∘ e) = 0 := by
      ext u
      rw [iso_adjMatrix_mulVec_comp e y u, congrFun hy (e u)]
      rfl
    have hx_ne : y ∘ e ≠ 0 := fun h0 ↦ hy_ne (by
      ext z
      simpa using congrFun h0 (e.symm z))
    simpa using hG (y ∘ e) hx_ker hx_ne (e.symm w)
  · intro hH x hx hx_ne v
    have hy_ker : (H.adjMatrix ℝ) *ᵥ (x ∘ e.symm) = 0 := by
      ext w
      rw [iso_adjMatrix_mulVec_comp_symm e x w, congrFun hx (e.symm w)]
      rfl
    have hy_ne : x ∘ e.symm ≠ 0 := fun h0 ↦ hx_ne (by
      ext u
      simpa using congrFun h0 (e u))
    simpa using hH (x ∘ e.symm) hy_ker hy_ne (e v)

/-- Every nut graph admits a nowhere-zero real adjacency kernel vector. -/
theorem IsNutGraph.exists_full_ker {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNutGraph) :
    ∃ x : V → ℝ, (G.adjMatrix ℝ) *ᵥ x = 0 ∧ ∀ v : V, x v ≠ 0 := by
  obtain ⟨_, hnull, hfull⟩ := (isNutGraph_iff G).mp hG
  have hpos : 0 < G.adjNullity := by omega
  obtain ⟨x, hx_ne, hx_ker⟩ := (adjNullity_pos_iff_exists_mulVec_eq_zero G).mp hpos
  exact ⟨x, hx_ker, hfull x hx_ker hx_ne⟩

/-- Every nut graph is a core graph. -/
theorem IsNutGraph.isCoreGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsNutGraph) : G.IsCoreGraph := by
  classical
  obtain ⟨hnt, _, _⟩ := (isNutGraph_iff G).mp hG
  exact (isCoreGraph_iff_exists_full_ker G).mpr ⟨hnt.to_nonempty, hG.exists_full_ker⟩

/-- On a nontrivial finite vertex set, `G` is a nut graph if and only if `G` is a core graph of
real adjacency nullity one. -/
theorem isNutGraph_iff_isCoreGraph_and_adjNullity_eq_one {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    G.IsNutGraph ↔ G.IsCoreGraph ∧ G.adjNullity = 1 := by
  classical
  refine ⟨fun hG ↦ ⟨hG.isCoreGraph, ((isNutGraph_iff G).mp hG).2.1⟩, fun ⟨hcore, hnull⟩ ↦ ?_⟩
  rw [isNutGraph_iff]
  refine ⟨inferInstance, hnull, fun x hx hx_ne v ↦ ?_⟩
  obtain ⟨_, u, hu_ker, hu_full⟩ := (isCoreGraph_iff_exists_full_ker G).mp hcore
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hu_ne : (⟨u, hu_ker⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 := by
    intro h0
    exact hu_full v₀ (congrFun (congrArg Subtype.val h0) v₀)
  rw [adjNullity_eq_finrank_ker] at hnull
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨u, hu_ker⟩ hu_ne).mp hnull ⟨x, hx⟩
  have hcx : c • u = x := congrArg Subtype.val hc
  have hc_ne : c ≠ 0 := fun hc0 ↦ hx_ne (by rw [← hcx, hc0, zero_smul])
  rw [← hcx, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc_ne (hu_full v)

/-- Every vertex of a nut graph has degree at least two (nut graphs have neither isolated
vertices nor leaves). -/
theorem IsNutGraph.two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsNutGraph) (v : V) [inst : Fintype (G.neighborSet v)] : 2 ≤ G.degree v := by
  by_contra hlt
  have hle : (@SimpleGraph.neighborFinset V G v inst).card ≤ 1 := by
    change G.degree v ≤ 1
    omega
  classical
  have hfn (s : Fintype (G.neighborSet v)) :
      @SimpleGraph.neighborFinset V G v s = @SimpleGraph.neighborFinset V G v inst := by
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  obtain ⟨hnt, _, hfull⟩ := (isNutGraph_iff G).mp hG
  obtain ⟨x, hx_ker, hx_full⟩ := hG.exists_full_ker
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    let y : V → ℝ := Pi.single v 1
    have hy_ker : (G.adjMatrix ℝ) *ᵥ y = 0 := by
      ext w
      rw [adjMatrix_mulVec_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huv : u ≠ v := by
        rintro rfl
        have hvw : w ∈ @SimpleGraph.neighborFinset V G u inst := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ((SimpleGraph.mem_neighborFinset G w u).mp hu).symm
        rw [h0] at hvw
        exact Finset.notMem_empty w hvw
      simp [y, huv]
    have hy_ne : y ≠ 0 := fun hy0 ↦ by
      have hv := congrFun hy0 v
      simp [y] at hv
    obtain ⟨u, huv⟩ := exists_ne v
    exact hfull y hy_ker hy_ne u (by simp [y, huv])
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hsum : ((G.adjMatrix ℝ) *ᵥ x) v = x u := by
      rw [adjMatrix_mulVec_apply, hfn, hu, Finset.sum_singleton]
    rw [congrFun hx_ker v, Pi.zero_apply] at hsum
    exact hx_full u hsum.symm

/-- No nut graph is bipartite. -/
theorem IsNutGraph.not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsNutGraph) : ¬ G.IsBipartite := by
  rintro ⟨c⟩
  classical
  obtain ⟨hnt, hnull, _⟩ := (isNutGraph_iff G).mp hG
  obtain ⟨x, hx_ker, hx_full⟩ := hG.exists_full_ker
  let y : V → ℝ := fun v ↦ if c v = 0 then x v else -x v
  have hy_ker : (G.adjMatrix ℝ) *ᵥ y = 0 := by
    ext v
    rw [adjMatrix_mulVec_apply, Pi.zero_apply]
    have hx_v : ∑ w ∈ G.neighborFinset v, x w = 0 := by
      simpa [adjMatrix_mulVec_apply] using congrFun hx_ker v
    by_cases hcv : c v = 0
    · have hneg : ∀ w ∈ G.neighborFinset v, y w = -x w := by
        intro w hw
        have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
        have hne : c w ≠ 0 := fun hcw ↦ c.valid hadj (hcv.trans hcw.symm)
        simp [y, hne]
      rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, hx_v, neg_zero]
    · have hpos : ∀ w ∈ G.neighborFinset v, y w = x w := by
        intro w hw
        have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
        have hne : c v ≠ c w := c.valid hadj
        have hcw : c w = 0 := by
          have hv2 := (c v).isLt
          have hw2 := (c w).isLt
          omega
        simp [y, hcw]
      rw [Finset.sum_congr rfl hpos, hx_v]
  obtain ⟨v₀⟩ : Nonempty V := hnt.to_nonempty
  have hx_ne : (⟨x, hx_ker⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 := by
    intro h0
    exact hx_full v₀ (congrFun (congrArg Subtype.val h0) v₀)
  rw [adjNullity_eq_finrank_ker] at hnull
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hx_ker⟩ hx_ne).mp hnull ⟨y, hy_ker⟩
  have hry : r • x = y := congrArg Subtype.val hr
  have hdeg : 2 ≤ (G.neighborFinset v₀).card := hG.two_le_degree v₀
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have hdiff : c v₀ ≠ c u₀ := c.valid ((mem_neighborFinset G v₀ u₀).mp hu₀)
  by_cases hcv₀ : c v₀ = 0
  · have hcu₀ : c u₀ ≠ 0 := fun h ↦ hdiff (hcv₀.trans h.symm)
    have hr1 : r * x v₀ = x v₀ := by simpa [y, hcv₀] using congrFun hry v₀
    have hr2 : r * x u₀ = -x u₀ := by simpa [y, hcu₀] using congrFun hry u₀
    have h1 : r = 1 := mul_right_cancel₀ (hx_full v₀) (hr1.trans (one_mul _).symm)
    have h2 : r = -1 := mul_right_cancel₀ (hx_full u₀) (by linarith)
    linarith
  · have hcu₀ : c u₀ = 0 := by
      have hv2 := (c v₀).isLt
      have hu2 := (c u₀).isLt
      omega
    have hr1 : r * x u₀ = x u₀ := by simpa [y, hcu₀] using congrFun hry u₀
    have hr2 : r * x v₀ = -x v₀ := by simpa [y, hcv₀] using congrFun hry v₀
    have h1 : r = 1 := mul_right_cancel₀ (hx_full u₀) (hr1.trans (one_mul _).symm)
    have h2 : r = -1 := mul_right_cancel₀ (hx_full v₀) (by linarith)
    linarith

/-- **Full-adjugate characterization of nut graphs** (Sciriha and Gutman, 1998): on a nontrivial
finite vertex set, `G` is a nut graph if and only if its real adjacency matrix is singular and
has nowhere-zero adjugate. -/
theorem isNutGraph_iff_det_eq_zero_and_adjugate_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNutGraph ↔
      (G.adjMatrix ℝ).det = 0 ∧ ∀ i j : V, (G.adjMatrix ℝ).adjugate i j ≠ 0 := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hsymm : A.IsSymm := G.isSymm_adjMatrix
  have hrk : A.rank + G.adjNullity = Fintype.card V := G.rank_adjMatrix_add_adjNullity
  constructor
  · intro hG
    have hnull : G.adjNullity = 1 := ((isNutGraph_iff G).mp hG).2.1
    have hcorank : A.rank + 1 = Fintype.card V := by omega
    obtain ⟨hdet, _⟩ :=
      Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mp hcorank
    obtain ⟨u, c, hu_ne, hc_ne, hu_ker, hadj_eq⟩ :=
      hsymm.exists_adjugate_eq_smul_vecMulVec_self hcorank
    have hu_full : ∀ v : V, u v ≠ 0 := ((isNutGraph_iff G).mp hG).2.2 u hu_ker hu_ne
    refine ⟨hdet, fun i j ↦ ?_⟩
    have hij : A.adjugate i j = c * (u i * u j) := by
      rw [hadj_eq]
      simp [vecMulVec_apply]
    change A.adjugate i j ≠ 0
    rw [hij]
    exact mul_ne_zero hc_ne (mul_ne_zero (hu_full i) (hu_full j))
  · rintro ⟨hdet, hadj⟩
    obtain ⟨v₀⟩ : Nonempty V := inferInstance
    have hadj_ne : A.adjugate ≠ 0 := fun h0 ↦ hadj v₀ v₀ (by simp [A, h0])
    have hcorank : A.rank + 1 = Fintype.card V :=
      Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, hadj_ne⟩
    have hnull : G.adjNullity = 1 := by omega
    obtain ⟨u, c, _, _, hu_ker, hadj_eq⟩ :=
      hsymm.exists_adjugate_eq_smul_vecMulVec_self hcorank
    have hu_full : ∀ v : V, u v ≠ 0 := by
      intro v hv0
      apply hadj v v
      change A.adjugate v v = 0
      rw [hadj_eq]
      simp [vecMulVec_apply, hv0]
    have hcore : G.IsCoreGraph :=
      (isCoreGraph_iff_exists_full_ker G).mpr ⟨inferInstance, u, hu_ker, hu_full⟩
    exact (isNutGraph_iff_isCoreGraph_and_adjNullity_eq_one G).mpr ⟨hcore, hnull⟩

/-- Deleting any single vertex `v` from a nut graph yields an induced subgraph whose real
adjacency matrix has invertible determinant. -/
theorem IsNutGraph.isUnit_det_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsNutGraph) (v : V)
    [DecidableRel (G.induce {u : V | u ≠ v}).Adj] :
    IsUnit ((G.induce {u : V | u ≠ v}).adjMatrix ℝ).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro hdet0
  let B : Matrix {u : V | u ≠ v} {u : V | u ≠ v} ℝ := (G.induce {u : V | u ≠ v}).adjMatrix ℝ
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let zHat : V → ℝ := fun u ↦ if hu : u ≠ v then z ⟨u, hu⟩ else 0
  have hzHat_v : zHat v = 0 := by simp [zHat]
  have hzHat_ne : zHat ≠ 0 :=
    fun h0 ↦ hz_ne (funext fun ⟨u₀, hu₀⟩ ↦ by
      have hu₀' : u₀ ≠ v := hu₀
      simpa [zHat, hu₀'] using congrFun h0 u₀)
  have hsub_u : ∀ (u : V) (hu : u ≠ v), ((G.adjMatrix ℝ) *ᵥ zHat) u = 0 := by
    intro u hu
    have hrow : (B *ᵥ z) ⟨u, hu⟩ = ((G.adjMatrix ℝ) *ᵥ zHat) u := by
      simp only [mulVec, dotProduct]
      have h1 :
          (∑ w : {w : V | w ≠ v}, B ⟨u, hu⟩ w * z w) =
            ∑ w : {w : V | w ≠ v}, G.adjMatrix ℝ u w.val * zHat w.val := by
        refine Finset.sum_congr rfl fun ⟨w, hw⟩ _ ↦ ?_
        have hw' : w ≠ v := hw
        simp [B, zHat, hw', adjMatrix_apply]
      rw [h1, ← Finset.sum_erase_add _ _ (Finset.mem_univ v), hzHat_v, mul_zero, add_zero]
      refine Finset.sum_bij (fun (w : {w : V | w ≠ v}) _ ↦ w.val)
        (fun w _ ↦ Finset.mem_erase.mpr ⟨w.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hrow, congrFun hz_ker ⟨u, hu⟩, Pi.zero_apply]
  obtain ⟨x, hx_ker, hx_full⟩ := hG.exists_full_ker
  have horth : x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ zHat) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq, hx_ker, zero_dotProduct]
  have hsingle : x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ zHat) = x v * ((G.adjMatrix ℝ) *ᵥ zHat) v := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single v]
    · intro u _ huv
      rw [hsub_u u huv, mul_zero]
    · intro hv
      exact False.elim (hv (Finset.mem_univ v))
  rw [hsingle] at horth
  have hAv : ((G.adjMatrix ℝ) *ᵥ zHat) v = 0 := (mul_eq_zero.mp horth).resolve_left (hx_full v)
  have hzHat_ker : (G.adjMatrix ℝ) *ᵥ zHat = 0 := by
    ext u
    by_cases huv : u = v
    · subst huv
      exact hAv
    · exact hsub_u u huv
  exact ((isNutGraph_iff G).mp hG).2.2 zHat hzHat_ker hzHat_ne v hzHat_v

/-- Coalescing a `5`-cycle and a `3`-cycle at a shared vertex produces a `7`-vertex nut graph,
establishing that `SimpleGraph.IsNutGraph` is non-vacuous (and attains the minimum possible
order `7` of a nut graph). -/
theorem exists_isNutGraph_fin_seven : ∃ G : SimpleGraph (Fin 7), G.IsNutGraph := by
  let edges : Finset (Sym2 (Fin 7)) :=
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(0, 5), s(5, 6), s(6, 0)}
  let G : SimpleGraph (Fin 7) := SimpleGraph.fromEdgeSet (edges : Set (Sym2 (Fin 7)))
  classical
  refine ⟨G, ?_⟩
  let u : Fin 7 → ℝ := ![1, 1, -1, -1, 1, -1, -1]
  have hu_full : ∀ v : Fin 7, u v ≠ 0 := by
    intro v
    fin_cases v <;> simp [u]
  have hker_iff : ∀ x : Fin 7 → ℝ, (G.adjMatrix ℝ) *ᵥ x = 0 ↔ x = x 0 • u := by
    intro x
    constructor
    · intro hx
      have row : ∀ i : Fin 7, ((G.adjMatrix ℝ) *ᵥ x) i = 0 := fun i ↦ congrFun hx i
      have r1 := row 1
      have r2 := row 2
      have r3 := row 3
      have r4 := row 4
      have r5 := row 5
      have r6 := row 6
      simp only [mulVec, dotProduct, Fin.sum_univ_seven, G, adjMatrix_apply,
        fromEdgeSet_adj] at r1 r2 r3 r4 r5 r6
      norm_num [edges] at r1 r2 r3 r4 r5 r6
      ext i
      fin_cases i <;> simp [u] <;> linarith
    · rintro h
      ext i
      rw [h]
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_seven, G, adjMatrix_apply, fromEdgeSet_adj,
          edges, u]
  have hu0 : u 0 = 1 := rfl
  have hu_ker : (G.adjMatrix ℝ) *ᵥ u = 0 := (hker_iff u).mpr (by simp [hu0])
  have hu_ne : (⟨u, hu_ker⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 := by
    intro h0
    exact hu_full 0 (congrFun (congrArg Subtype.val h0) 0)
  have hnull : G.adjNullity = 1 := by
    rw [adjNullity_eq_finrank_ker, finrank_eq_one_iff_of_ne_zero' ⟨u, hu_ker⟩ hu_ne]
    rintro ⟨x, hx⟩
    exact ⟨x 0, Subtype.ext ((hker_iff x).mp hx).symm⟩
  have hcore : G.IsCoreGraph :=
    (isCoreGraph_iff_exists_full_ker G).mpr ⟨inferInstance, u, hu_ker, hu_full⟩
  exact (isNutGraph_iff_isCoreGraph_and_adjNullity_eq_one G).mpr ⟨hcore, hnull⟩

/-! ### 3. Akbari–Cameron–Khosrovshahi Property and Conjecture -/

/-- A simple graph `G` satisfies the **Akbari–Cameron–Khosrovshahi `{0, 1}` row-space
property** if its real adjacency row space contains a nonzero `{0, 1}`-vector distinct from
every row of `G.adjMatrix ℝ`. -/
def HasAckRowSpaceVec {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ w : V → ℝ, w ≠ 0 ∧ (∀ v : V, w v = 0 ∨ w v = 1) ∧ w ∈ G.adjRowSpace ∧
    ∀ u : V, w ≠ ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) u

/-- Definitional expansion of `SimpleGraph.HasAckRowSpaceVec`. -/
theorem hasAckRowSpaceVec_def {V : Type*} (G : SimpleGraph V) :
    G.HasAckRowSpaceVec =
      (∃ w : V → ℝ, w ≠ 0 ∧ (∀ v : V, w v = 0 ∨ w v = 1) ∧ w ∈ G.adjRowSpace ∧
        ∀ u : V, w ≠ ((by classical exact G.adjMatrix ℝ) : Matrix V V ℝ) u) := by
  rfl

/-- Characterization of `SimpleGraph.HasAckRowSpaceVec` for any decidable adjacency instance. -/
@[simp]
theorem hasAckRowSpaceVec_iff {V : Type*} (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] :
    G.HasAckRowSpaceVec ↔
      ∃ w : V → ℝ, w ≠ 0 ∧ (∀ v : V, w v = 0 ∨ w v = 1) ∧
        w ∈ Submodule.span ℝ (Set.range (G.adjMatrix ℝ)) ∧
        w ∉ Set.range (G.adjMatrix ℝ) := by
  rw [hasAckRowSpaceVec_def, adjRowSpace_eq_span_range]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro hw ⟨u, rfl⟩
    exact hw u (congrFun (classical_adjMatrix_eq G _ inst) u).symm
  · intro hw u hu
    exact hw ⟨u, (congrFun (classical_adjMatrix_eq G _ inst) u).symm.trans hu.symm⟩

private lemma iso_hasAckRowSpaceVec_imp {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.HasAckRowSpaceVec → H.HasAckRowSpaceVec := by
  classical
  intro hG
  rw [hasAckRowSpaceVec_iff] at hG ⊢
  obtain ⟨w, hw_ne, hw_01, hw_span, hw_not_row⟩ := hG
  let φ : (V → ℝ) ≃ₗ[ℝ] (W → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ f.toEquiv.symm
  have hrow : ∀ u : V, φ (G.adjMatrix ℝ u) = H.adjMatrix ℝ (f u) := by
    intro u
    ext y
    change G.adjMatrix ℝ u (f.symm y) = H.adjMatrix ℝ (f u) y
    simp only [adjMatrix_apply, ← f.map_rel_iff, f.apply_symm_apply]
  refine ⟨φ w, ?_, fun y ↦ hw_01 (f.symm y), ?_, ?_⟩
  · intro h0
    exact hw_ne (φ.injective (h0.trans (map_zero φ).symm))
  · have hsub : Submodule.map φ.toLinearMap (Submodule.span ℝ (Set.range (G.adjMatrix ℝ))) ≤
        Submodule.span ℝ (Set.range (H.adjMatrix ℝ)) := by
      rw [LinearMap.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨f u, (hrow u).symm⟩
    exact hsub ⟨w, hw_span, rfl⟩
  · rintro ⟨y, hy⟩
    apply hw_not_row
    refine ⟨f.symm y, φ.injective ?_⟩
    rw [hrow (f.symm y), f.apply_symm_apply, hy]

/-- Graph isomorphisms preserve `SimpleGraph.HasAckRowSpaceVec`. -/
theorem Iso.hasAckRowSpaceVec_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasAckRowSpaceVec ↔ H.HasAckRowSpaceVec :=
  ⟨iso_hasAckRowSpaceVec_imp e, iso_hasAckRowSpaceVec_imp e.symm⟩

/-- Every finite simple graph on a nonempty vertex set with zero real adjacency nullity
satisfies `SimpleGraph.HasAckRowSpaceVec` (witnessed by the all-ones vector). -/
theorem hasAckRowSpaceVec_of_adjNullity_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hnull : G.adjNullity = 0) :
    G.HasAckRowSpaceVec := by
  classical
  have htop : G.adjRowSpace = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := G.finrank_adjRowSpace_add_adjNullity
    rw [hnull, add_zero] at h
    rw [h, Module.finrank_fintype_fun_eq_card]
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range, htop]
  refine ⟨fun _ ↦ 1, ?_, fun _ ↦ Or.inr rfl, Submodule.mem_top, ?_⟩
  · obtain ⟨v₀⟩ : Nonempty V := inferInstance
    intro h0
    exact one_ne_zero (congrFun h0 v₀)
  · rintro ⟨u, hu⟩
    have huu := congrFun hu u
    simp [adjMatrix_apply] at huu

/-- Every finite simple graph on a nonempty vertex set whose real adjacency matrix has unit
determinant satisfies `SimpleGraph.HasAckRowSpaceVec`. -/
theorem hasAckRowSpaceVec_of_isUnit_det {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdet : IsUnit (G.adjMatrix ℝ).det) :
    G.HasAckRowSpaceVec := by
  apply hasAckRowSpaceVec_of_adjNullity_eq_zero G
  by_contra hne
  exact (adjNullity_pos_iff G).mp (Nat.pos_of_ne_zero hne) hdet

/-- The edgeless graph never satisfies `SimpleGraph.HasAckRowSpaceVec`. -/
theorem not_hasAckRowSpaceVec_bot (V : Type*) :
    ¬ (⊥ : SimpleGraph V).HasAckRowSpaceVec := by
  rintro ⟨w, hw_ne, _, hw_mem, _⟩
  rw [adjRowSpace_bot, Submodule.mem_bot] at hw_mem
  exact hw_ne hw_mem

/-- **Akbari–Cameron–Khosrovshahi Conjecture** (2004): for every finite simple graph `G` with
at least one edge, the real row space of the adjacency matrix of `G` contains a nonzero
`{0, 1}`-vector distinct from every row of the adjacency matrix. -/
def AkbariCameronKhosrovshahiConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.Nonempty → G.HasAckRowSpaceVec

/-- Definitional expansion of `SimpleGraph.AkbariCameronKhosrovshahiConjecture`. -/
theorem akbariCameronKhosrovshahiConjecture_def :
    AkbariCameronKhosrovshahiConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.Nonempty → G.HasAckRowSpaceVec := by
  rfl

/-- Characterization of `SimpleGraph.AkbariCameronKhosrovshahiConjecture`. -/
@[simp]
theorem akbariCameronKhosrovshahiConjecture_iff :
    AkbariCameronKhosrovshahiConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.Nonempty → G.HasAckRowSpaceVec := by
  rfl

/-- Universe-polymorphic transfer of `SimpleGraph.AkbariCameronKhosrovshahiConjecture` from
`Fin n` to an arbitrary finite vertex type `V`. -/
theorem AkbariCameronKhosrovshahiConjecture.hasAckRowSpaceVec {V : Type*} [Finite V]
    (h : AkbariCameronKhosrovshahiConjecture) {G : SimpleGraph V} (he : G.edgeSet.Nonempty) :
    G.HasAckRowSpaceVec := by
  cases nonempty_fintype V
  let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G ≃g G.map f.toEmbedding := Iso.map f G
  obtain ⟨e₀, he₀⟩ := he
  have hne' : (G.map f.toEmbedding).edgeSet.Nonempty :=
    ⟨(φ.mapEdgeSet ⟨e₀, he₀⟩).val, (φ.mapEdgeSet ⟨e₀, he₀⟩).property⟩
  exact φ.hasAckRowSpaceVec_iff.mpr (h (Fintype.card V) (G.map f.toEmbedding) hne')

end SimpleGraph
