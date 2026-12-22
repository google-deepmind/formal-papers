module

public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Dynamics.Amenable.MeanDimension
public import PaperLib.Dynamics.Amenable.Widim
public import PaperLib.Topology.Dimension.GeneralPosition
public import PaperLib.Topology.Dimension.ProductDimension
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Dimension.NobelingPontryagin
import PaperLib.Topology.FixedPoint.KyFanEquilibrium

/-!
# Group Dynamical Metrics, Right-Translate Følner Packing, and Sparse Cone Polyhedra

This module provides the geometric and combinatorial bridge lemmas needed for Hanfeng Li's
coincidence theorem $\mathrm{mdim}_\Sigma(X, G) = \mathrm{mdim}(X, G)$ on infinite countable
discrete amenable groups:

1. **Group dynamical metrics (`Dynamics.groupDynDist`)**: the supremum metric
   $\rho_S(x, y) = \max_{g \in S} \rho(g \cdot x, g \cdot y)$ for finite subsets $S \subseteq G$,
   its topological compatibility, right-translate invariance, union and `biUnion` subadditivity of
   Gromov width dimension $\mathrm{widim}_\varepsilon(X, \rho_S)$, and bidirectional comparison
   with open-cover join dimension `Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰)`.
2. **Disjoint right-translate Følner packing
   (`Group.exists_disjoint_right_translate_isFolnerInvariant`)**:
   in any infinite group $G$, finitely many `(F, θ)`-invariant finite subsets $D'_1, \dots, D'_m$
   can be right-translated into pairwise disjoint copies whose union remains `(F, θ)`-invariant.
3. **Polyhedral cones and sparse cone products (`Dynamics.PolyhedralSkeleton`,
   `Dynamics.PolyhedralCone`, `Dynamics.SparseCone`)**: geometric cones over moment-curve polyhedral
   skeletons, cone coordinate separation, and covering dimension upper bounds
   $\dim(P \times \Sigma_{d, L}(\mathrm{Cone}(Q))) \le D + L(N + 1)$.

## Main declarations

- `Dynamics.groupDynDist`, `Dynamics.groupDynDist_def`, `Dynamics.groupDynDist_empty`,
  `Dynamics.groupDynDist_eq_sup'`, `Dynamics.le_groupDynDist_of_mem`,
  `Dynamics.groupDynDist_image_mul_right`, `TopologicalSpace.IsCompatibleMetric.groupDynDist`,
  `Dynamics.widimWith_groupDynDist_image_mul_right`,
  `Dynamics.widimWith_groupDynDist_union_le`, `Dynamics.widimWith_groupDynDist_biUnion_le`,
  `Dynamics.widimWith_groupDynDist_le_coverDim_finsetCoverJoin`,
  `Dynamics.coverDim_finsetCoverJoin_le_widimWith_groupDynDist_add_one`: dynamical metric $\rho_S$,
  invariance, subadditivity, and cover-dimension comparison.
- `Group.exists_disjoint_right_translate_isFolnerInvariant`: pairwise disjoint right-translate
  Følner packing in infinite groups.
- `Dynamics.polyhedralVertex`, `Dynamics.PolyhedralSkeleton`, `Dynamics.PolyhedralCone`,
  `Dynamics.coneApex`, `Dynamics.conePt`, `Dynamics.SparseCone`,
  `Dynamics.hasCoveringDimLE_polyhedralCone`, `Dynamics.hasCoveringDimLE_sparseCone`,
  `Dynamics.hasCoveringDimLE_prod_sparseCone`: polyhedral skeletons, geometric cones, sparse
  coordinate spaces, and product covering-dimension bounds.

## References

* Lei Jin, Yixiao Qiao, *Mean dimension of product spaces: a fundamental formula*,
  arXiv:2102.10358 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal Pointwise

universe u v

/-! ### 1. Group dynamical metrics and Følner width bounds -/

namespace Dynamics

section GroupDynDist

variable {G : Type*} {X : Type*}

/-- The dynamical supremum distance $\rho_S(x, y) = \max_{g \in S} \rho(g \cdot x, g \cdot y)$
for a finite subset $S \subseteq G$, and $0$ when $S = \emptyset$. -/
noncomputable def groupDynDist (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ)
    (S : Finset G) (x y : X) : ℝ :=
  if h : S.Nonempty then S.sup' h fun g ↦ ρ (g • x) (g • y) else 0

theorem groupDynDist_def (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ)
    (S : Finset G) (x y : X) :
    groupDynDist G ρ S x y =
      if h : S.Nonempty then S.sup' h fun g ↦ ρ (g • x) (g • y) else 0 := rfl

@[simp, grind =]
theorem groupDynDist_empty [SMul G X] (ρ : X → X → ℝ) (x y : X) :
    groupDynDist G ρ (∅ : Finset G) x y = 0 := by
  simp [groupDynDist_def]

theorem groupDynDist_eq_sup' [SMul G X] (ρ : X → X → ℝ) {S : Finset G} (hS : S.Nonempty)
    (x y : X) :
    groupDynDist G ρ S x y = S.sup' hS fun g ↦ ρ (g • x) (g • y) :=
  dite_eq_left_of_eq_true (eq_true hS)

theorem le_groupDynDist_of_mem [SMul G X] (ρ : X → X → ℝ) {S : Finset G} {g : G} (hg : g ∈ S)
    (x y : X) :
    ρ (g • x) (g • y) ≤ groupDynDist G ρ S x y := by
  rw [groupDynDist_eq_sup' ρ ⟨g, hg⟩]
  exact Finset.le_sup' (fun s ↦ ρ (s • x) (s • y)) hg

theorem groupDynDist_le_iff [SMul G X] {ρ : X → X → ℝ} {S : Finset G} (hS : S.Nonempty)
    {x y : X} {c : ℝ} :
    groupDynDist G ρ S x y ≤ c ↔ ∀ g ∈ S, ρ (g • x) (g • y) ≤ c := by
  rw [groupDynDist_eq_sup' ρ hS, Finset.sup'_le_iff]

theorem groupDynDist_lt_iff [SMul G X] {ρ : X → X → ℝ} {S : Finset G} (hS : S.Nonempty)
    {x y : X} {c : ℝ} :
    groupDynDist G ρ S x y < c ↔ ∀ g ∈ S, ρ (g • x) (g • y) < c := by
  rw [groupDynDist_eq_sup' ρ hS, Finset.sup'_lt_iff]

theorem groupDynDist_mono [SMul G X] (ρ : X → X → ℝ) {S₁ S₂ : Finset G} (hS₁ : S₁.Nonempty)
    (hsub : S₁ ⊆ S₂) (x y : X) :
    groupDynDist G ρ S₁ x y ≤ groupDynDist G ρ S₂ x y :=
  (groupDynDist_le_iff hS₁).mpr fun _ hg ↦ le_groupDynDist_of_mem ρ (hsub hg) x y

/-- Right-translate invariance of `Dynamics.groupDynDist`. -/
theorem groupDynDist_image_mul_right [Monoid G] [MulAction G X] [DecidableEq G]
    (ρ : X → X → ℝ) (S : Finset G) (h : G) (x y : X) :
    groupDynDist G ρ (S.image (· * h)) x y = groupDynDist G ρ S (h • x) (h • y) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [groupDynDist_eq_sup' ρ (hS.image _), groupDynDist_eq_sup' ρ hS, Finset.sup'_image]
    refine Finset.sup'_congr hS rfl fun g _ ↦ ?_
    rw [Function.comp_apply, mul_smul, mul_smul]

end GroupDynDist

end Dynamics

namespace TopologicalSpace

section GroupDynDistCompatible

private lemma isCompatibleMetric_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) {s : Finset ι} (hs : s.Nonempty)
    {g : ι → X → X} (hg : ∀ i ∈ s, Continuous (g i)) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hemb : Topology.IsEmbedding (g i₀)) :
    IsCompatibleMetric (fun x y ↦ s.sup' hs fun i ↦ ρ (g i x) (g i y)) := by
  have hρ₀ := hρ.comap hemb
  have hle₀ : ∀ x y, ρ (g i₀ x) (g i₀ y) ≤ s.sup' hs fun i ↦ ρ (g i x) (g i y) :=
    fun x y ↦ Finset.le_sup' (fun i ↦ ρ (g i x) (g i y)) hi₀
  have hself : ∀ x, (s.sup' hs fun i ↦ ρ (g i x) (g i x)) = 0 := fun x ↦ le_antisymm
    (Finset.sup'_le hs _ fun i _ ↦ (hρ.dist_self _).le) ((hρ₀.nonneg x x).trans (hle₀ x x))
  refine ⟨fun x y ↦ (hρ₀.nonneg x y).trans (hle₀ x y), hself,
    fun x y ↦ Finset.sup'_congr hs rfl fun _ _ ↦ hρ.dist_comm _ _,
    fun x y z ↦ Finset.sup'_le hs _ fun i hi ↦ (hρ.dist_triangle _ (g i y) _).trans
      (add_le_add (Finset.le_sup' (fun j ↦ ρ (g j x) (g j y)) hi)
        (Finset.le_sup' (fun j ↦ ρ (g j y) (g j z)) hi)),
    fun {x y} h ↦ hρ₀.eq_of_dist_eq_zero (le_antisymm ((hle₀ x y).trans_eq h) (hρ₀.nonneg x y)),
    fun U ↦ ⟨fun hU x hx ↦ ?_, fun hU ↦ ?_⟩⟩
  · obtain ⟨r, hr, hsub⟩ := (hρ₀.isOpen_iff U).mp hU x hx
    exact ⟨r, hr, fun y hy ↦ hsub y ((hle₀ y x).trans_lt hy)⟩
  · have hU_eq : U = ⋃ (x : X) (hx : x ∈ U),
        ⋂ i ∈ s, {y : X | ρ (g i y) (g i x) < (hU x hx).choose} := by
      ext y; simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, ← Finset.sup'_lt_iff hs]
      exact ⟨fun hy ↦ ⟨y, hy, (hself y).trans_lt (hU y hy).choose_spec.1⟩,
        fun ⟨x, hx, hr⟩ ↦ (hU x hx).choose_spec.2 y hr⟩
    rw [hU_eq]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ isOpen_biInter_finset fun i hi ↦
      isOpen_lt (hρ.continuous.comp ((hg i hi).prodMk continuous_const)) continuous_const

/-- For a continuous group action on `X`, a compatible metric `ρ`, and a nonempty finite subset
`S : Finset G`, `Dynamics.groupDynDist G ρ S` is a compatible metric on `X`. -/
theorem IsCompatibleMetric.groupDynDist {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ)
    {S : Finset G} (hS : S.Nonempty) : IsCompatibleMetric (Dynamics.groupDynDist G ρ S) := by
  have heq : Dynamics.groupDynDist G ρ S = fun x y ↦ S.sup' hS fun g ↦ ρ (g • x) (g • y) :=
    funext₂ (Dynamics.groupDynDist_eq_sup' ρ hS)
  rw [heq]
  exact isCompatibleMetric_finset_sup' hρ hS (fun g _ ↦ continuous_const_smul g) hS.choose_spec
    (Homeomorph.smul hS.choose).isEmbedding

end GroupDynDistCompatible

end TopologicalSpace

namespace Dynamics

section GroupDynDistWidim

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- Right-translate invariance of Gromov width dimension for `Dynamics.groupDynDist`. -/
theorem widimWith_groupDynDist_image_mul_right [DecidableEq G] (ρ : X → X → ℝ) (S : Finset G)
    (h : G) (ε : ℝ) :
    widimWith (groupDynDist G ρ (S.image (· * h))) ε = widimWith (groupDynDist G ρ S) ε := by
  refine le_antisymm
    (widimWith_le_of_distanceIncreasing (continuous_const_smul h) fun x x' ↦
      (groupDynDist_image_mul_right ρ S h x x').le)
    (widimWith_le_of_distanceIncreasing (continuous_const_smul h⁻¹) fun x x' ↦ ?_)
  rw [groupDynDist_image_mul_right, smul_inv_smul, smul_inv_smul]

/-- Union subadditivity of Gromov width dimension for `Dynamics.groupDynDist` on a compact space. -/
theorem widimWith_groupDynDist_union_le [CompactSpace X] [DecidableEq G] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (S₁ S₂ : Finset G) {ε : ℝ} (hε : 0 < ε) :
    widimWith (groupDynDist G ρ (S₁ ∪ S₂)) ε ≤
      widimWith (groupDynDist G ρ S₁) ε + widimWith (groupDynDist G ρ S₂) ε := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · rcases S₁.eq_empty_or_nonempty with rfl | hS₁
    · simp
    · rcases S₂.eq_empty_or_nonempty with rfl | hS₂
      · simp
      · refine (widimWith_le_of_distanceIncreasing (continuous_id.prodMk continuous_id)
          fun x x' ↦ ?_).trans
            (widimWith_prod_le (hρ.groupDynDist hS₁) (hρ.groupDynDist hS₂) hε)
        dsimp only [id_eq]
        rw [groupDynDist_eq_sup' ρ (hS₁.mono Finset.subset_union_left),
          groupDynDist_eq_sup' ρ hS₁, groupDynDist_eq_sup' ρ hS₂, Finset.sup'_union hS₁ hS₂]

/-- Finite `biUnion` subadditivity of Gromov width dimension for `Dynamics.groupDynDist` on a
compact space. -/
theorem widimWith_groupDynDist_biUnion_le [CompactSpace X] [DecidableEq G] {ι : Type*}
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) (s : Finset ι)
    (S : ι → Finset G) {ε : ℝ} (hε : 0 < ε) :
    widimWith (groupDynDist G ρ (s.biUnion S)) ε ≤
      ∑ i ∈ s, widimWith (groupDynDist G ρ (S i)) ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty]
    rcases isEmpty_or_nonempty X with _ | _
    · simp
    · exact sInf_le ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
        fun _ ↦ PUnit.unit, ⟨continuous_const, fun _ _ _ ↦ by simp [hε]⟩,
        coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton PUnit)⟩
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (widimWith_groupDynDist_union_le hρ (S a) (s.biUnion S) hε).trans
      (add_le_add le_rfl ih)

/-- Upper bound on `widimWith (groupDynDist G ρ S) ε` by `coverDim (finsetCoverJoin G S 𝒰)` when
`𝒰` is a finite open cover of `ρ`-mesh strictly less than `ε`. -/
theorem widimWith_groupDynDist_le_coverDim_finsetCoverJoin [CompactSpace X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {ε : ℝ}
    (hmesh : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, ρ x y < ε) {S : Finset G} (hS : S.Nonempty) :
    widimWith (groupDynDist G ρ S) ε ≤ (coverDim (finsetCoverJoin G S 𝒰) : ℕ∞) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · let 𝒥 := finsetCoverJoin G S 𝒰
    obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ := exists_refinement_coverOrder_eq_coverDim
      (fun _ hW ↦ isOpen_mem_finsetCoverJoin (G := G) h𝒰_open hW)
      (iUnion_finsetCoverJoin_eq_univ h𝒰_cov)
    let d : ℕ := coverDim 𝒥
    let eqv := 𝒱.equivFin
    let V : Fin 𝒱.card → Set X := fun i ↦ (eqv.symm i).val
    refine (widimWith_le_nat_iff_exists_isOpen_cover (hρ.groupDynDist hS)).mpr
      ⟨𝒱.card, V, fun i ↦ h𝒱_open _
          (eqv.symm i).property, Set.eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_,
        fun i x hx y hy ↦ ?_⟩
    · obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (h𝒱_cov ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨eqv ⟨W, hW⟩, by simpa [V] using hxW⟩
    · have heq_set : {i : Fin 𝒱.card | x ∈ V i}.ncard = {W : Set X | W ∈ 𝒱 ∧ x ∈ W}.ncard := by
        rw [← Set.ncard_image_of_injective _ fun i j hij ↦ eqv.symm.injective (Subtype.ext hij)]
        congr 1; ext W; simp only [Set.mem_image, Set.mem_ofPred_eq, V]
        exact ⟨fun ⟨i, hxi, hiW⟩ ↦ ⟨hiW ▸ (eqv.symm i).property, hiW ▸ hxi⟩,
          fun ⟨hW, hxW⟩ ↦ ⟨eqv ⟨W, hW⟩, by simpa using hxW, by simp⟩⟩
      exact heq_set ▸ ((coverOrder_le_iff.mp h𝒱_ord.le) x).trans (Nat.le_succ d)
    · obtain ⟨Z, hZ, hVZ⟩ := h𝒱_ref (V i) (eqv.symm i).property
      obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hZ
      refine (groupDynDist_lt_iff hS).mpr fun g hg ↦ ?_
      have hmem_of : ∀ {z : X}, z ∈ V i → g • z ∈ f ⟨g, hg⟩ := fun {z} hz ↦ by
        have hmem := Set.mem_iInter.mp (hVZ hz) ⟨g, hg⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hmem
        exact hmem
      exact hmesh _ (hf ⟨g, hg⟩) _ (hmem_of hx) _ (hmem_of hy)

/-- Lower bound `coverDim (finsetCoverJoin G S 𝒰) ≤ (widimWith (groupDynDist G ρ S) ε).toNat + 1`
when `ε > 0` is a Lebesgue number of the finite open cover `𝒰`. -/
theorem coverDim_finsetCoverJoin_le_widimWith_groupDynDist_add_one [CompactSpace X] [Nonempty X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {ε : ℝ} (hε : 0 < ε)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, ∀ y, ρ y x < ε → y ∈ U) {S : Finset G} (hS : S.Nonempty) :
    coverDim (finsetCoverJoin G S 𝒰) ≤ (widimWith (groupDynDist G ρ S) ε).toNat + 1 := by
  classical
  let dS : ℕ := (widimWith (groupDynDist G ρ S) ε).toNat
  have hdS : widimWith (groupDynDist G ρ S) ε ≤ (dS : ℕ∞) :=
    (ENat.natCast_toNat (widimWith_lt_top (hρ.groupDynDist hS) hε).ne).symm.le
  obtain ⟨r, V, hVo, hVc, hVmult, hVmesh⟩ :=
    (widimWith_le_nat_iff_exists_isOpen_cover (hρ.groupDynDist hS)).mp hdS
  let 𝒥 := finsetCoverJoin G S 𝒰
  have h𝒥_cov : (⋃ W ∈ 𝒥, W) = Set.univ := iUnion_finsetCoverJoin_eq_univ h𝒰_cov
  let 𝒱 : Finset (Set X) := Finset.univ.image V
  refine (coverDim_le_iff (fun _ hW ↦ isOpen_mem_finsetCoverJoin h𝒰_open hW) h𝒥_cov).mpr
    ⟨𝒱, fun _ hW ↦ by rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact hVo i,
      Set.eq_univ_of_forall fun x ↦ ?_, fun W hW ↦ ?_, coverOrder_le_of_forall 𝒱 fun x ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hVc ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨V i, Finset.mem_image_of_mem V (Finset.mem_univ i), hxi⟩
  · rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩
    rcases (V i).eq_empty_or_nonempty with hVi_emp | ⟨x₀, hx₀⟩
    · obtain ⟨Z, hZ, _⟩ := Set.mem_iUnion₂.mp (h𝒥_cov ▸ Set.mem_univ ‹Nonempty X›.some)
      exact ⟨Z, hZ, hVi_emp ▸ Set.empty_subset Z⟩
    · choose f hfU hfb using fun g : S ↦ hleb (g.val • x₀)
      refine ⟨⋂ g : S, g.val⁻¹ • f g, mem_finsetCoverJoin_iff.mpr ⟨f, hfU, rfl⟩, fun x hx ↦ ?_⟩
      refine Set.mem_iInter.mpr fun g ↦ Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
      rw [inv_inv]
      exact hfb g (g.val • x) ((le_groupDynDist_of_mem ρ g.property x x₀).trans_lt
          (hVmesh i x hx x₀ hx₀))
  · have himg : {W : Set X | W ∈ 𝒱 ∧ x ∈ W} ⊆ V '' {i : Fin r | x ∈ V i} := fun W ⟨hW, hxW⟩ ↦ by
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact ⟨i, hxW, rfl⟩
    exact (Set.ncard_le_ncard himg ((Set.toFinite _).image V)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (hVmult x))

end GroupDynDistWidim

end Dynamics

/-! ### 2. Disjoint right-translate Følner packing in infinite groups -/

namespace Group

/-- **Disjoint right-translate Følner packing in infinite groups**: given an infinite group `G`,
a finite subset `F ⊆ G`, a tolerance `θ > 0`, and finitely many `(F, θ)`-invariant finite subsets
`D' : Fin m → Finset G`, there exist right translators `h : Fin m → G` such that the translates
`D' t * h t` are pairwise disjoint, their union has cardinality `∑ t, (D' t).card`, and
whenever `0 < m`, their union is `(F, θ)`-invariant. -/
theorem exists_disjoint_right_translate_isFolnerInvariant {G : Type*} [Group G] [Infinite G]
    [DecidableEq G] (F : Finset G) {θ : ℝ} (_hθ : 0 < θ) :
    ∀ (m : ℕ) (D' : Fin m → Finset G), (∀ t, Group.IsFolnerInvariant F θ (D' t)) →
      ∃ h : Fin m → G,
        Pairwise (fun t₁ t₂ : Fin m ↦
          _root_.Disjoint ((D' t₁).image (· * h t₁)) ((D' t₂).image (· * h t₂))) ∧
        (Finset.univ.biUnion fun t ↦ (D' t).image (· * h t)).card = ∑ t : Fin m, (D' t).card ∧
        (0 < m → Group.IsFolnerInvariant F θ
          (Finset.univ.biUnion fun t ↦ (D' t).image (· * h t))) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨Fin.elim0, fun t ↦ t.elim0, by simp, fun h0 ↦ (Nat.lt_irrefl 0 h0).elim⟩
  | succ m ih =>
    intro D' hD'
    obtain ⟨h₀, hdisj₀, hcard₀, hinv₀⟩ := ih (fun t : Fin m ↦ D' (Fin.castSucc t))
      (fun t : Fin m ↦ hD' (Fin.castSucc t))
    let U₀ : Finset G := Finset.univ.biUnion fun t : Fin m ↦ (D' (Fin.castSucc t)).image (· * h₀ t)
    let forbidden : Finset G := (D' (Fin.last m))⁻¹ * U₀
    obtain ⟨hLast, hhLast⟩ := Infinite.exists_notMem_finset forbidden
    let h : Fin (m + 1) → G := Fin.snoc h₀ hLast
    have hdisj_last : ∀ t : Fin m,
        _root_.Disjoint ((D' (Fin.castSucc t)).image (· * h₀ t))
          ((D' (Fin.last m)).image (· * hLast)) := fun t ↦ by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₂ with ⟨a, ha, rfl⟩
      apply hhLast
      refine Finset.mem_mul.mpr
        ⟨a⁻¹, Finset.inv_mem_inv ha, a * hLast, ?_, inv_mul_cancel_left a hLast⟩
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hx₁⟩
    have hpair : Pairwise (fun t₁ t₂ : Fin (m + 1) ↦
        _root_.Disjoint ((D' t₁).image (· * h t₁)) ((D' t₂).image (· * h t₂))) := by
      intro t₁ t₂ hne
      revert hne
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) t₁
      · refine Fin.lastCases (fun hne ↦ absurd rfl hne) (fun i₂ _ ↦ ?_) t₂
        change _root_.Disjoint
          ((D' (Fin.last m)).image (· * (Fin.snoc h₀ hLast : Fin (m + 1) → G) (Fin.last m)))
          ((D' (Fin.castSucc i₂)).image
            (· * (Fin.snoc h₀ hLast : Fin (m + 1) → G) (Fin.castSucc i₂)))
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hdisj_last i₂).symm
      · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ hne ↦ ?_) t₂
        · change _root_.Disjoint
            ((D' (Fin.castSucc i₁)).image
              (· * (Fin.snoc h₀ hLast : Fin (m + 1) → G) (Fin.castSucc i₁)))
            ((D' (Fin.last m)).image (· * (Fin.snoc h₀ hLast : Fin (m + 1) → G) (Fin.last m)))
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hdisj_last i₁
        · have hi_ne : i₁ ≠ i₂ := fun heq ↦ hne (congrArg Fin.castSucc heq)
          change _root_.Disjoint
            ((D' (Fin.castSucc i₁)).image
              (· * (Fin.snoc h₀ hLast : Fin (m + 1) → G) (Fin.castSucc i₁)))
            ((D' (Fin.castSucc i₂)).image
              (· * (Fin.snoc h₀ hLast : Fin (m + 1) → G) (Fin.castSucc i₂)))
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdisj₀ hi_ne
    let H : Finset G := Finset.univ.biUnion fun t : Fin (m + 1) ↦ (D' t).image (· * h t)
    have hcard : H.card = ∑ t : Fin (m + 1), (D' t).card := by
      rw [Finset.card_biUnion fun _ _ _ _ hne ↦ hpair hne]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.card_image_of_injOn
        (fun _ _ _ _ heq ↦ mul_left_injective (h t) heq)
    refine ⟨h, hpair, hcard, fun _ ↦ ?_⟩
    rw [Group.isFolnerInvariant_iff_card_inf']
    have hlast_ne := (Group.isFolnerInvariant_iff_card_inf'.mp (hD' (Fin.last m))).1
    refine ⟨⟨hlast_ne.choose * h (Fin.last m), Finset.mem_biUnion.mpr
      ⟨Fin.last m, Finset.mem_univ _, Finset.mem_image_of_mem _ hlast_ne.choose_spec⟩⟩,
      fun hF ↦ ?_⟩
    let piece : Fin (m + 1) → Finset G := fun t ↦
      (F.inf' hF (fun g ↦ g • D' t)).image (· * h t)
    have hpiece_sub : ∀ t : Fin (m + 1),
        piece t ⊆ F.inf' hF (fun g ↦ g • H) := fun t x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [Finset.mem_inf'] at ha ⊢
      intro g hg
      rcases Finset.mem_smul_finset.mp (ha g hg) with ⟨b, hb, hgb⟩
      rw [smul_eq_mul] at hgb
      exact Finset.mem_smul_finset.mpr ⟨b * h t, Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, by
          rw [smul_eq_mul, ← mul_assoc, hgb]⟩
    have hpiece_disj :
        ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint piece := by
      intro t₁ _ t₂ _ hne
      change Disjoint (piece t₁) (piece t₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, hxa⟩
      rw [Finset.mem_inf'] at ha₁ ha₂
      rcases Finset.mem_smul_finset.mp (ha₁ hF.choose hF.choose_spec) with ⟨b₁, hb₁, hgb₁⟩
      rcases Finset.mem_smul_finset.mp (ha₂ hF.choose hF.choose_spec) with ⟨b₂, hb₂, hgb₂⟩
      rw [smul_eq_mul] at hgb₁ hgb₂
      refine Finset.disjoint_left.mp (hpair hne)
        (Finset.mem_image_of_mem (· * h t₁) hb₁) ?_
      have hb_eq : b₂ * h t₂ = b₁ * h t₁ := by
        apply mul_left_cancel (a := hF.choose)
        rw [← mul_assoc, ← mul_assoc, hgb₁, hgb₂, hxa]
      rw [← hb_eq]
      exact Finset.mem_image_of_mem (· * h t₂) hb₂
    have hpiece_card : ∀ t : Fin (m + 1),
        (1 - θ) * ((D' t).card : ℝ) < ((piece t).card : ℝ) := fun t ↦ by
      rw [Finset.card_image_of_injOn (fun _ _ _ _ heq ↦ mul_left_injective (h t) heq)]
      exact (Group.isFolnerInvariant_iff_card_inf'.mp (hD' t)).2 hF
    let U_piece : Finset G := Finset.univ.biUnion piece
    have hU_sub : U_piece ⊆ F.inf' hF (fun g ↦ g • H) :=
      Finset.biUnion_subset.mpr fun t _ ↦ hpiece_sub t
    have hU_card : U_piece.card = ∑ t : Fin (m + 1), (piece t).card :=
      Finset.card_biUnion hpiece_disj
    have hsum_strict : (1 - θ) * (H.card : ℝ) < (U_piece.card : ℝ) := by
      rw [hcard, hU_card, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hpiece_card t
    exact hsum_strict.trans_le (Nat.cast_le.mpr (Finset.card_le_card hU_sub))

end Group

/-! ### 3. Polyhedral cones and sparse cone products -/

namespace Dynamics

section PolyhedralConeAndSparseCone

private structure MetricCopy {X : Type*} [TopologicalSpace X] {ρ : X → X → ℝ}
    (_ : TopologicalSpace.IsCompatibleMetric ρ) where
  ofVal ::
  val : X

private instance instMetricSpaceMetricCopy {X : Type*} [TopologicalSpace X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) : MetricSpace (MetricCopy hρ) :=
  @MetricSpace.ofDistTopology (MetricCopy hρ) (TopologicalSpace.induced MetricCopy.val ‹_›)
    (fun a b ↦ ρ a.val b.val)
    (fun a ↦ hρ.dist_self a.val)
    (fun a b ↦ hρ.dist_comm a.val b.val)
    (fun a b c ↦ hρ.dist_triangle a.val b.val c.val)
    (fun s ↦ by
      constructor
      · rintro ⟨t, ht_open, rfl⟩ a ha
        obtain ⟨r, hr, hsub⟩ := (hρ.isOpen_iff t).mp ht_open a.val ha
        exact ⟨r, hr, fun b hb ↦ hsub b.val (by rwa [hρ.dist_comm])⟩
      · intro hs
        refine ⟨MetricCopy.ofVal ⁻¹' s, (hρ.isOpen_iff _).mpr fun x hx ↦ ?_, rfl⟩
        obtain ⟨r, hr, hsub⟩ := hs ⟨x⟩ hx
        exact ⟨r, hr, fun y hy ↦ hsub ⟨y⟩ (by rwa [hρ.dist_comm])⟩)
    (fun a b hab ↦ congr_arg MetricCopy.ofVal (hρ.eq_of_dist_eq_zero hab))

private def metricCopyHomeomorph {X : Type*} [TopologicalSpace X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) : MetricCopy hρ ≃ₜ X where
  toFun := MetricCopy.val
  invFun := MetricCopy.ofVal
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun s hs ↦ ⟨s, hs, rfl⟩
  continuous_invFun := continuous_def.mpr fun _ ⟨_, ht, hpre⟩ ↦ hpre ▸ ht

private noncomputable def kkmSimplexHomeomorphConvexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    kkmSimplex (Fin (d + 1)) ≃ₜ convexHull ℝ (Set.range v) := by
  have : CompactSpace (kkmSimplex (Fin (d + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (d + 1)))
  let φ : kkmSimplex (Fin (d + 1)) → E := fun w ↦ ∑ i : Fin (d + 1), w.val i • v i
  have hφ_cont : Continuous φ := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const
  have hφ_range : Set.range φ = convexHull ℝ (Set.range v) := Set.Subset.antisymm
    (by
      rintro _ ⟨w, rfl⟩
      have hw := mem_kkmSimplex_iff.mp w.property
      exact mem_convexHull_of_exists_fintype w.val v hw.1 hw.2 (fun i ↦ Set.mem_range_self i) rfl)
    (fun x hx ↦ by
      rw [convexHull_range_eq_exists_affineCombination] at hx
      rcases hx with ⟨s, w, hw0, hw1, rfl⟩
      classical
      let w' : Fin (d + 1) → ℝ := fun i ↦ if i ∈ s then w i else 0
      have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ by
        dsimp [w']; split_ifs with hi; exacts [hw0 i hi, le_rfl]
      have hw'1 : ∑ i : Fin (d + 1), w' i = 1 := by
        simpa [w', Finset.sum_ite, Finset.filter_mem_eq_inter] using hw1
      refine ⟨⟨w', mem_kkmSimplex_iff.mpr ⟨hw'0, hw'1⟩⟩, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp [φ, w', ite_smul])
  rw [affineIndependent_iff_of_fintype] at hv
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ Subtype.ext <| funext fun i ↦ by
    have hsum0 : ∑ j : Fin (d + 1), (w₁.val j - w₂.val j) = 0 := by
      have h1 := (mem_kkmSimplex_iff.mp w₁.property).2
      have h2 := (mem_kkmSimplex_iff.mp w₂.property).2
      simp [Finset.sum_sub_distrib, h1, h2]
    have hcomb0 : Finset.univ.weightedVSub v (fun j ↦ w₁.val j - w₂.val j) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum0 (0 : E),
        Finset.weightedVSubOfPoint_apply]
      simpa [φ, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using heq
    exact sub_eq_zero.mp (hv _ hsum0 hcomb0 i)
  exact (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hφ_range)

private lemma hasCoveringDimLE_kkmSimplex_fin_succ (a : ℕ) :
    HasCoveringDimLE (kkmSimplex (Fin (a + 1))) a := by
  have : CompactSpace (kkmSimplex (Fin (a + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (a + 1)))
  have hproj_cont : Continuous (fun w : kkmSimplex (Fin (a + 1)) ↦ fun i : Fin a ↦ w.val i.succ) :=
    continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_subtypeVal
  have hproj_inj : Function.Injective
      (fun w : kkmSimplex (Fin (a + 1)) ↦ fun i : Fin a ↦ w.val i.succ) :=
    fun w₁ w₂ h ↦ Subtype.ext <| funext <| Fin.cases (by
      have h1 := (mem_kkmSimplex_iff.mp w₁.property).2
      have h2 := (mem_kkmSimplex_iff.mp w₂.property).2
      rw [Fin.sum_univ_succ] at h1 h2
      have htail : ∑ i : Fin a, w₁.val i.succ = ∑ i : Fin a, w₂.val i.succ :=
        Finset.sum_congr rfl fun i _ ↦ congr_fun h i
      linarith) (congr_fun h)
  exact (hproj_cont.isClosedEmbedding hproj_inj).hasCoveringDimLE (hasCoveringDimLE_pi_real a)

/-- Moment-curve vertices in `EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
noncomputable def polyhedralVertex (N r : ℕ) (i : Fin r) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  EuclideanSpace.momentCurve (2 * N + 1) (i.val : ℝ)

/-- The `N`-dimensional moment-curve polyhedral skeleton with `r` vertices. -/
noncomputable def PolyhedralSkeleton (N r : ℕ) :
    Set (EuclideanSpace ℝ (Fin (2 * N + 1))) :=
  ⋃ S : {S : Finset (Fin r) // S.card ≤ N + 1},
    convexHull ℝ (polyhedralVertex N r '' (S.val : Set (Fin r)))

private lemma affineIndependent_coneVertices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {u : Fin m → E} (hu : AffineIndependent ℝ u) :
    AffineIndependent ℝ (Fin.cases ((0 : ℝ), (0 : E)) (fun j : Fin m ↦ ((1 : ℝ), u j))) := by
  rw [affineIndependent_iff_of_fintype] at hu ⊢
  intro w hw0 hwsum
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 ((0 : ℝ), (0 : E)),
    Finset.weightedVSubOfPoint_apply] at hwsum
  have hfst : ∑ j : Fin m, w j.succ = 0 := by
    have h1 := congr_arg Prod.fst hwsum
    simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, vsub_eq_sub, sub_self,
      smul_zero, zero_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_sub, Prod.fst_zero,
      sub_zero, smul_eq_mul, mul_one] at h1
    exact h1
  have hw0_zero : w 0 = 0 := by
    rw [Fin.sum_univ_succ] at hw0
    linarith
  have hsnd : Finset.univ.weightedVSub u (fun j : Fin m ↦ w j.succ) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hfst (0 : E),
      Finset.weightedVSubOfPoint_apply]
    have h2 := congr_arg Prod.snd hwsum
    simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, vsub_eq_sub, sub_self,
      smul_zero, zero_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero,
      sub_zero] at h2 ⊢
    exact h2
  refine Fin.cases hw0_zero (fun j ↦ hu (fun i ↦ w i.succ) hfst hsnd j)

private lemma coneSimplex_eq_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (p : Fin r → E) {S : Finset (Fin r)} (hSne : S.Nonempty) :
    {q : ℝ × E | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (p '' (S : Set (Fin r))),
      q = (t, t • y)} =
    convexHull ℝ (Set.range fun o : Option S ↦
      Option.elim o ((0 : ℝ), (0 : E)) (fun j : S ↦ ((1 : ℝ), p j.val))) := by
  classical
  have hpS : p '' (S : Set (Fin r)) = Set.range (fun j : S ↦ p j.val) := by
    ext u; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    exact ⟨fun ⟨i, hi, hiu⟩ ↦ ⟨⟨i, hi⟩, hiu⟩, fun ⟨j, hj⟩ ↦ ⟨j.val, j.property, hj⟩⟩
  rw [hpS, convexHull_range_eq_exists_affineCombination,
    convexHull_range_eq_exists_affineCombination]
  ext q
  constructor
  · rintro ⟨t, ht, y, ⟨I, w, hw0, hw1, rfl⟩, rfl⟩
    let J : Finset (Option S) := insert none (I.image some)
    let w' : Option S → ℝ := fun o ↦ Option.elim o (1 - t) (fun j ↦ if j ∈ I then t * w j else 0)
    have hw'0 : ∀ o ∈ J, 0 ≤ w' o := fun o _ ↦ by
      cases o with
      | none => dsimp [w']; linarith [ht.2]
      | some j =>
        dsimp [w']; split_ifs with hj
        · exact mul_nonneg ht.1 (hw0 j hj)
        · exact le_rfl
    have hw'1 : ∑ o ∈ J, w' o = 1 := by
      have hsum : ∑ j ∈ I, w' (some j) = t := by
        calc ∑ j ∈ I, w' (some j) = ∑ j ∈ I, t * w j :=
              Finset.sum_congr rfl fun j hj ↦ by simp [w', hj]
          _ = t * ∑ j ∈ I, w j := (Finset.mul_sum _ _ _).symm
          _ = t := by rw [hw1, mul_one]
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h), hsum]
      dsimp [w']
      linarith
    refine ⟨J, w', hw'0, hw'1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination J _ w' hw'1,
      Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    have hsum_vec : ∑ j ∈ I, w' (some j) • ((1 : ℝ), p j.val) =
        (t, t • (I.affineCombination ℝ (fun j : S ↦ p j.val) w)) := by
      rw [Finset.affineCombination_eq_linear_combination I _ w hw1]
      have h1 : (∑ j ∈ I, w' (some j) • ((1 : ℝ), p j.val)).1 = t := by
        rw [Prod.fst_sum]
        calc ∑ j ∈ I, (w' (some j) • ((1 : ℝ), p j.val)).1
            = ∑ j ∈ I, t * w j := Finset.sum_congr rfl fun j hj ↦ by simp [w', hj]
          _ = t * ∑ j ∈ I, w j := (Finset.mul_sum _ _ _).symm
          _ = t := by rw [hw1, mul_one]
      have h2 : (∑ j ∈ I, w' (some j) • ((1 : ℝ), p j.val)).2 = t • ∑ j ∈ I, w j • p j.val := by
        rw [Prod.snd_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [w', hj, mul_smul]
      exact Prod.ext h1 h2
    simp only [w', Option.elim_none, Option.elim_some, Prod.smul_mk, smul_zero,
      Prod.mk_zero_zero, zero_add] at hsum_vec ⊢
    exact hsum_vec
  · rintro ⟨J, w', hw'0, hw'1, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination J _ w' hw'1]
    let t : ℝ := ∑ o ∈ J, if o = none then 0 else w' o
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun o ho ↦ by
      split_ifs
      · exact le_rfl
      · exact hw'0 o ho
    have ht1 : t ≤ 1 := by
      have hle : t ≤ ∑ o ∈ J, w' o := Finset.sum_le_sum fun o ho ↦ by
        split_ifs
        · exact hw'0 o ho
        · exact le_rfl
      linarith
    have hfst : (∑ o ∈ J, w' o • Option.elim o ((0 : ℝ), (0 : E))
        (fun j : S ↦ ((1 : ℝ), p j.val))).1 = t := by
      rw [Prod.fst_sum]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      cases o <;> simp
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have hsnd : (∑ o ∈ J, w' o • Option.elim o ((0 : ℝ), (0 : E))
          (fun j : S ↦ ((1 : ℝ), p j.val))).2 = 0 := by
        rw [Prod.snd_sum]
        refine Finset.sum_eq_zero fun o ho ↦ ?_
        cases o with
        | none => simp
        | some j =>
          have hle : w' (some j) ≤ t := by
            have hmem : (if (some j : Option S) = none then 0 else w' (some j)) ≤ t :=
              Finset.single_le_sum (f := fun a : Option S ↦ if a = none then 0 else w' a)
                (fun a ha ↦ by
                  split_ifs
                  · exact le_rfl
                  · exact hw'0 a ha) ho
            simpa using hmem
          have hwj0 : w' (some j) = 0 := le_antisymm (by linarith) (hw'0 (some j) ho)
          simp [hwj0]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, p hSne.choose,
        ⟨{⟨hSne.choose, hSne.choose_spec⟩}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, by simp⟩,
        Prod.ext (hfst.trans ht_zero.symm) (by simp [hsnd])⟩
    · let I : Finset S := J.biUnion fun o ↦ Option.elim o ∅ (fun j ↦ {j})
      let w : S → ℝ := fun j ↦ w' (some j) / t
      have hw0 : ∀ j ∈ I, 0 ≤ w j := fun j hj ↦ by
        rcases Finset.mem_biUnion.mp hj with ⟨o, ho, hjo⟩
        cases o with
        | none => simp at hjo
        | some j' =>
          rcases Finset.mem_singleton.mp hjo with rfl
          exact div_nonneg (hw'0 (some j) ho) ht0
      have hw1 : ∑ j ∈ I, w j = 1 := by
        have hsum_eq : ∑ j ∈ I, w' (some j) = t := by
          dsimp [t]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun o _ ↦ ?_
            cases o <;> simp
          · intro o₁ _ o₂ _ hne
            cases o₁ <;> cases o₂ <;> simp_all [Function.onFun]
        simp only [w, ← Finset.sum_div, hsum_eq, div_self ht_pos.ne']
      refine ⟨t, ⟨ht0, ht1⟩, I.affineCombination ℝ (fun j : S ↦ p j.val) w,
        ⟨I, w, hw0, hw1, rfl⟩, Prod.ext hfst ?_⟩
      rw [Finset.affineCombination_eq_linear_combination I _ w hw1, Prod.snd_sum, Finset.smul_sum]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun o _ ↦ ?_
        cases o with
        | none => simp
        | some j =>
          simp only [Option.elim_some, Finset.sum_singleton, w, Prod.smul_snd,
            smul_smul, mul_div_cancel₀ _ ht_pos.ne']
      · intro o₁ _ o₂ _ hne
        cases o₁ <;> cases o₂ <;> simp_all [Function.onFun]

/-- Compactness and covering dimension bound `HasCoveringDimLE (PolyhedralSkeleton N r) N`. -/
theorem isCompact_and_hasCoveringDimLE_polyhedralSkeleton (N r : ℕ) :
    IsCompact (PolyhedralSkeleton N r) ∧ HasCoveringDimLE (PolyhedralSkeleton N r) N := by
  let p := polyhedralVertex N r
  have hp : EuclideanSpace.InGeneralPosition p :=
    EuclideanSpace.inGeneralPosition_momentCurve (Nat.cast_injective.comp Fin.val_injective)
  let C : {S : Finset (Fin r) // S.card ≤ N + 1} →
      Set (EuclideanSpace ℝ (Fin (2 * N + 1))) :=
    fun S ↦ convexHull ℝ (p '' (S.val : Set (Fin r)))
  have hC : ∀ S, IsCompact (C S) ∧ HasCoveringDimLE (C S) N := fun S ↦ by
    rcases S.val.eq_empty_or_nonempty with hSe | hSne
    · have : IsEmpty (C S) := ⟨fun ⟨_, hx⟩ ↦ by simp [C, hSe] at hx⟩
      exact ⟨by simp [C, hSe], hasCoveringDimLT_of_isEmpty _ _⟩
    · have hpos : 0 < S.val.card := Finset.card_pos.mpr hSne
      let a : ℕ := S.val.card - 1
      let eqv : Fin (a + 1) ≃ S.val :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; omega)).symm
      have hv_aff : AffineIndependent ℝ (fun j : Fin (a + 1) ↦ p (eqv j).val) :=
        (hp.affineIndependent (by omega)).comp_embedding eqv.toEmbedding
      have hrng : Set.range (fun j : Fin (a + 1) ↦ p (eqv j).val) = p '' (S.val : Set (Fin r)) := by
        ext u; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨(eqv j).val, (eqv j).property, hj⟩,
          fun ⟨i, hi, hiu⟩ ↦ ⟨eqv.symm ⟨i, hi⟩, by simp [hiu]⟩⟩
      have : CompactSpace (kkmSimplex (Fin (a + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (a + 1)))
      have hCS_eq : convexHull ℝ (Set.range fun j : Fin (a + 1) ↦ p (eqv j).val) = C S := by
        rw [hrng]
      let eSimp : kkmSimplex (Fin (a + 1)) ≃ₜ C S :=
        (kkmSimplexHomeomorphConvexHull hv_aff).trans (Homeomorph.setCongr hCS_eq)
      exact ⟨isCompact_iff_compactSpace.mpr eSimp.compactSpace,
        ((eSimp.hasCoveringDimLE a).mp (hasCoveringDimLE_kkmSimplex_fin_succ a)).mono (by omega)⟩
  let F : {S : Finset (Fin r) // S.card ≤ N + 1} → Set (PolyhedralSkeleton N r) :=
    fun S ↦ (Subtype.val : PolyhedralSkeleton N r → _) ⁻¹' C S
  have hF_cov : (⋃ S, F S) = Set.univ := Set.eq_univ_of_forall fun ⟨_, hu⟩ ↦
    let ⟨S, huS⟩ := Set.mem_iUnion.mp hu; Set.mem_iUnion.mpr ⟨S, huS⟩
  exact ⟨isCompact_iUnion fun S ↦ (hC S).1,
    hasCoveringDimLE_of_finite_closed_cover
      (fun S ↦ (hC S).1.isClosed.preimage continuous_subtypeVal) hF_cov fun S ↦
        ((Set.subtypePreimageHomeomorph (Set.subset_iUnion C S)).hasCoveringDimLE N).mpr (hC S).2⟩

/-- Any nonempty compact space `(X, ρ)` with `widimWith ρ ε ≤ N` admits a `(ρ, ε)`-embedding into
`PolyhedralSkeleton N r` for some `r : ℕ`. -/
theorem exists_isEpsEmbeddingWith_polyhedralSkeleton {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε : ℝ} {N : ℕ} (hwidim : widimWith ρ ε ≤ (N : ℕ∞)) :
    ∃ (r : ℕ) (_ : Nonempty (PolyhedralSkeleton N r)) (f : X → PolyhedralSkeleton N r),
      IsEpsEmbeddingWith ρ ε f := by
  obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
    (widimWith_le_nat_iff_exists_isOpen_cover hρ).mp hwidim
  let e := metricCopyHomeomorph hρ
  let U' : Fin r → Set (MetricCopy hρ) := fun i ↦ e ⁻¹' U i
  have hU'_open : ∀ i, IsOpen (U' i) := fun i ↦ (hUo i).preimage e.continuous
  have hU'_cov : (⋃ i, U' i) = Set.univ := by rw [← Set.preimage_iUnion, hUc, Set.preimage_univ]
  have hU'_mult : ∀ z : MetricCopy hρ, {i : Fin r | z ∈ U' i}.ncard ≤ N + 1 :=
    fun z ↦ hUmult (e z)
  have hU'_mesh : ∀ i, ∀ u ∈ U' i, ∀ v ∈ U' i, dist u v < ε :=
    fun i u hu v hv ↦ hUmesh i (e u) hu (e v) hv
  let p := polyhedralVertex N r
  have hp : EuclideanSpace.InGeneralPosition p :=
    EuclideanSpace.inGeneralPosition_momentCurve (Nat.cast_injective.comp Fin.val_injective)
  have hν_mem : ∀ z : MetricCopy hρ,
      Metric.openCoverNerveMap U' p z ∈ PolyhedralSkeleton N r := fun z ↦ by
    classical
    let S : Finset (Fin r) := Finset.univ.filter fun i ↦ z ∈ U' i
    have hS_coe : (S : Set (Fin r)) = {i : Fin r | z ∈ U' i} := by ext i; simp [S]
    have hS_card : S.card ≤ N + 1 := by rw [← Set.ncard_coe_finset, hS_coe]; exact hU'_mult z
    refine Set.mem_iUnion.mpr ⟨⟨S, hS_card⟩, ?_⟩
    rw [hS_coe]
    exact Metric.openCoverNerveMap_mem_convexHull hU'_open hU'_cov p z
  let f : X → PolyhedralSkeleton N r :=
    fun x ↦ ⟨Metric.openCoverNerveMap U' p (e.symm x), hν_mem (e.symm x)⟩
  have hf_cont : Continuous f :=
    ((Metric.continuous_openCoverNerveMap hU'_open hU'_cov p).comp e.symm.continuous).subtype_mk _
  have hf_eps : IsEpsEmbeddingWith ρ ε f := ⟨hf_cont, fun x y hxy ↦ by
    by_contra hge
    have hdist : ε ≤ dist (e.symm x) (e.symm y) := not_lt.mp hge
    exact Metric.openCoverNerveMap_ne_of_dist_ge hU'_open hU'_cov hU'_mult hU'_mesh hp hdist
      (congr_arg Subtype.val hxy)⟩
  exact ⟨r, Nonempty.map f ‹Nonempty X›, f, hf_eps⟩

/-- The geometric cone over `PolyhedralSkeleton N r` in `ℝ × EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
noncomputable def PolyhedralCone (N r : ℕ) :
    Set (ℝ × EuclideanSpace ℝ (Fin (2 * N + 1))) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ PolyhedralSkeleton N r, p = (t, t • q)}

/-- The cone apex `(0, 0)` inside `PolyhedralCone N r` whenever `PolyhedralSkeleton N r` is
nonempty. -/
noncomputable def coneApex (N r : ℕ) (hne : Nonempty (PolyhedralSkeleton N r)) :
    PolyhedralCone N r :=
  ⟨((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (2 * N + 1)))),
    ⟨0, ⟨le_rfl, zero_le_one⟩, hne.some.val, hne.some.property, by simp⟩⟩

/-- Canonical cone point `[q, w] = (w, w • q)` for `q : PolyhedralSkeleton N r` and `w ∈ [0, 1]`. -/
noncomputable def conePt (N r : ℕ) (q : PolyhedralSkeleton N r) (w : Set.Icc (0 : ℝ) 1) :
    PolyhedralCone N r :=
  ⟨(w.val, w.val • q.val), ⟨w.val, w.property, q.val, q.property, rfl⟩⟩

theorem continuous_conePt (N r : ℕ) :
    Continuous (fun p : PolyhedralSkeleton N r × Set.Icc (0 : ℝ) 1 ↦ conePt N r p.1 p.2) :=
  (((continuous_subtypeVal : Continuous (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).comp
      continuous_snd).prodMk
    (((continuous_subtypeVal : Continuous (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).comp
      continuous_snd).smul
      ((continuous_subtypeVal : Continuous (Subtype.val : PolyhedralSkeleton N r → _)).comp
        continuous_fst))).subtype_mk _

@[simp]
theorem conePt_zero (N r : ℕ) (hne : Nonempty (PolyhedralSkeleton N r))
    (q : PolyhedralSkeleton N r) :
    conePt N r q 0 = coneApex N r hne := by
  ext <;> simp [conePt, coneApex]

theorem conePt_eq_iff (N r : ℕ) (q₁ q₂ : PolyhedralSkeleton N r) (w₁ w₂ : Set.Icc (0 : ℝ) 1) :
    conePt N r q₁ w₁ = conePt N r q₂ w₂ → w₁ = w₂ ∧ (0 < w₁.val → q₁ = q₂) := by
  intro heq
  have hw : w₁ = w₂ := Subtype.ext (congr_arg Prod.fst (congr_arg Subtype.val heq))
  refine ⟨hw, fun hwpos ↦ ?_⟩
  have hsnd : w₁.val • q₁.val = w₂.val • q₂.val := congr_arg Prod.snd (congr_arg Subtype.val heq)
  rw [← hw] at hsnd
  exact Subtype.ext (smul_right_injective _ hwpos.ne' hsnd)

/-- Compactness and covering dimension bound `HasCoveringDimLE (PolyhedralCone N r) (N + 1)`. -/
theorem isCompact_and_hasCoveringDimLE_polyhedralCone (N r : ℕ) :
    IsCompact (PolyhedralCone N r) ∧ HasCoveringDimLE (PolyhedralCone N r) (N + 1) := by
  let p := polyhedralVertex N r
  have hp : EuclideanSpace.InGeneralPosition p :=
    EuclideanSpace.inGeneralPosition_momentCurve (Nat.cast_injective.comp Fin.val_injective)
  let CS : {S : Finset (Fin r) // S.card ≤ N + 1} →
      Set (ℝ × EuclideanSpace ℝ (Fin (2 * N + 1))) :=
    fun S ↦ {q | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ y ∈ convexHull ℝ (p '' (S.val : Set (Fin r))), q = (t, t • y)}
  have hCS : ∀ S, IsCompact (CS S) ∧ HasCoveringDimLE (CS S) (N + 1) := fun S ↦ by
    rcases S.val.eq_empty_or_nonempty with hSe | hSne
    · have : IsEmpty (CS S) := ⟨fun ⟨_, _, _, _, hy, _⟩ ↦ by simp [hSe] at hy⟩
      exact ⟨by simp [CS, hSe], hasCoveringDimLT_of_isEmpty _ _⟩
    · rw [show CS S = convexHull ℝ (Set.range fun o : Option S.val ↦ Option.elim o ((0 : ℝ),
          (0 : EuclideanSpace ℝ (Fin (2 * N + 1)))) (fun j : S.val ↦ ((1 : ℝ), p j.val))) from
        coneSimplex_eq_convexHull p hSne]
      have hpos : 0 < S.val.card := Finset.card_pos.mpr hSne
      let eqv : Fin S.val.card ≃ S.val := (Fintype.equivFinOfCardEq (Fintype.card_coe S.val)).symm
      have hu_aff : AffineIndependent ℝ (fun j : Fin S.val.card ↦ p (eqv j).val) :=
        (hp.affineIndependent (by omega)).comp_embedding eqv.toEmbedding
      let v : Fin (S.val.card + 1) → ℝ × EuclideanSpace ℝ (Fin (2 * N + 1)) :=
        Fin.cases ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (2 * N + 1))))
          (fun j : Fin S.val.card ↦ ((1 : ℝ), p (eqv j).val))
      have hv_aff : AffineIndependent ℝ v := affineIndependent_coneVertices hu_aff
      have hrng : Set.range v =
          Set.range (fun o : Option S.val ↦
            Option.elim o ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (2 * N + 1))))
              (fun j : S.val ↦ ((1 : ℝ), p j.val))) := by
        ext q; simp only [Set.mem_range]
        constructor
        · rintro ⟨k, rfl⟩
          refine Fin.cases ⟨none, rfl⟩ (fun j ↦ ⟨some (eqv j), rfl⟩) k
        · rintro ⟨o, rfl⟩
          cases o with
          | none => exact ⟨0, rfl⟩
          | some j => exact ⟨(eqv.symm j).succ, by simp [v]⟩
      rw [← hrng]
      have : CompactSpace (kkmSimplex (Fin (S.val.card + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (S.val.card + 1)))
      let eSimp : kkmSimplex (Fin (S.val.card + 1)) ≃ₜ convexHull ℝ (Set.range v) :=
        kkmSimplexHomeomorphConvexHull hv_aff
      exact ⟨isCompact_iff_compactSpace.mpr eSimp.compactSpace,
        ((eSimp.hasCoveringDimLE S.val.card).mp
          (hasCoveringDimLE_kkmSimplex_fin_succ S.val.card)).mono S.property⟩
  have hunion : PolyhedralCone N r = ⋃ S : {S : Finset (Fin r) // S.card ≤ N + 1}, CS S := by
    ext q; simp only [PolyhedralCone, PolyhedralSkeleton, CS, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨t, ht, y, ⟨S, hy⟩, hq⟩ ↦ ⟨S, t, ht, y, hy, hq⟩,
      fun ⟨S, t, ht, y, hy, hq⟩ ↦ ⟨t, ht, y, ⟨S, hy⟩, hq⟩⟩
  rw [hunion]
  let U_cone : Set (ℝ × EuclideanSpace ℝ (Fin (2 * N + 1))) :=
    ⋃ S : {S : Finset (Fin r) // S.card ≤ N + 1}, CS S
  let F : {S : Finset (Fin r) // S.card ≤ N + 1} → Set U_cone :=
    fun S ↦ (Subtype.val : U_cone → ℝ × EuclideanSpace ℝ (Fin (2 * N + 1))) ⁻¹' CS S
  have hF_cov : (⋃ S, F S) = Set.univ := Set.eq_univ_of_forall fun ⟨_, hu⟩ ↦
    let ⟨S, huS⟩ := Set.mem_iUnion.mp hu; Set.mem_iUnion.mpr ⟨S, huS⟩
  exact ⟨isCompact_iUnion fun S ↦ (hCS S).1,
    hasCoveringDimLE_of_finite_closed_cover
      (fun S ↦ (hCS S).1.isClosed.preimage
        (continuous_subtypeVal : Continuous (Subtype.val : U_cone → _)))
      hF_cov fun S ↦
        ((Set.subtypePreimageHomeomorph (Set.subset_iUnion CS S)).hasCoveringDimLE
          (N + 1)).mpr (hCS S).2⟩

/-- The sparse cone subspace $\Sigma_{d, L}(\mathrm{Cone}(Q)) \subseteq \mathrm{Cone}(Q)^d$ of
tuples having at most `L` coordinates different from `coneApex`. -/
noncomputable def SparseCone (d L N r : ℕ) (hne : Nonempty (PolyhedralSkeleton N r)) :
    Set (Fin d → PolyhedralCone N r) :=
  {z | {v : Fin d | z v ≠ coneApex N r hne}.ncard ≤ L}

/-- Definitional characterization of `Dynamics.SparseCone`. -/
theorem sparseCone_def (d L N r : ℕ) (hne : Nonempty (PolyhedralSkeleton N r)) :
    SparseCone d L N r hne = {z | {v : Fin d | z v ≠ coneApex N r hne}.ncard ≤ L} := rfl

/-- Membership characterization for `Dynamics.SparseCone`. -/
@[simp, grind =]
theorem mem_sparseCone_iff (d L N r : ℕ) (hne : Nonempty (PolyhedralSkeleton N r))
    (z : Fin d → PolyhedralCone N r) :
    z ∈ SparseCone d L N r hne ↔ {v : Fin d | z v ≠ coneApex N r hne}.ncard ≤ L := Iff.rfl

/-- Compactness and covering dimension bound
`HasCoveringDimLE (SparseCone d L N r hne) (L * (N + 1))`. -/
theorem isCompact_and_hasCoveringDimLE_sparseCone (d L N r : ℕ)
    (hne : Nonempty (PolyhedralSkeleton N r)) :
    IsCompact (SparseCone d L N r hne) ∧
      HasCoveringDimLE (SparseCone d L N r hne) (L * (N + 1)) := by
  classical
  have ⟨hCone_comp, hCone_dim⟩ := isCompact_and_hasCoveringDimLE_polyhedralCone N r
  have : CompactSpace (PolyhedralCone N r) := isCompact_iff_compactSpace.mp hCone_comp
  let Z : {Λ : Finset (Fin d) // Λ.card ≤ L} → Set (Fin d → PolyhedralCone N r) :=
    fun Λ ↦ {z | ∀ v : Fin d, v ∉ Λ.val → z v = coneApex N r hne}
  have hunion : SparseCone d L N r hne = ⋃ Λ : {Λ : Finset (Fin d) // Λ.card ≤ L}, Z Λ := by
    ext z
    simp only [SparseCone, Z, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      refine ⟨⟨Finset.univ.filter fun v : Fin d ↦ z v ≠ coneApex N r hne, ?_⟩, fun v hv ↦ ?_⟩
      · have hcoe : ((Finset.univ.filter fun v : Fin d ↦ z v ≠ coneApex N r hne : Finset (Fin d)) :
            Set (Fin d)) = {v : Fin d | z v ≠ coneApex N r hne} := by ext v; simp
        rwa [← Set.ncard_coe_finset, hcoe]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hv
        exact hv
    · rintro ⟨Λ, hΛ⟩
      refine (Set.ncard_le_ncard (fun v hv ↦ ?_) Λ.val.finite_toSet).trans
        ((Set.ncard_coe_finset Λ.val).symm ▸ Λ.property)
      by_contra hnot
      exact hv (hΛ v hnot)
  have hZ : ∀ Λ : {Λ : Finset (Fin d) // Λ.card ≤ L},
      IsCompact (Z Λ) ∧ HasCoveringDimLE (Z Λ) (L * (N + 1)) := fun Λ ↦ by
    let eΛ : (Λ.val → PolyhedralCone N r) ≃ₜ Z Λ :=
      { toFun := fun f ↦ ⟨fun v ↦ if hv : v ∈ Λ.val then f ⟨v, hv⟩ else coneApex N r hne,
          fun v hv ↦ dite_eq_right hv⟩
        invFun := fun z v ↦ z.val v.val
        left_inv := fun f ↦ funext fun v ↦ dite_eq_left v.property
        right_inv := fun z ↦ Subtype.ext <| funext fun v ↦ by
          by_cases hv : v ∈ Λ.val
          · exact dite_eq_left hv
          · exact (dite_eq_right hv).trans (z.property v hv).symm
        continuous_toFun := (continuous_pi fun v ↦ by
          by_cases hv : v ∈ Λ.val
          · exact (continuous_apply ⟨v, hv⟩).congr fun _ ↦ by simp [hv]
          · exact ((continuous_const (y := coneApex N r hne)).congr
              fun _ ↦ by simp [hv])).subtype_mk _
        continuous_invFun := continuous_pi fun v ↦
          (continuous_apply v.val).comp
            (continuous_subtypeVal : Continuous (Subtype.val : Z Λ → _)) }
    have hpi_dim : HasCoveringDimLE (Λ.val → PolyhedralCone N r) (Λ.val.card * (N + 1)) := by
      simpa using PaperLib.HasCoveringDimLE.pi_of_compact_metrizable (ι := Λ.val)
        (X := fun _ : Λ.val ↦ PolyhedralCone N r) (d := fun _ ↦ N + 1) (fun _ ↦ hCone_dim)
    have hmul_le : Λ.val.card * (N + 1) ≤ L * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) Λ.property
    exact ⟨isCompact_iff_compactSpace.mpr eΛ.compactSpace,
      ((eΛ.hasCoveringDimLE (Λ.val.card * (N + 1))).mp hpi_dim).mono hmul_le⟩
  rw [hunion]
  let U_sc : Set (Fin d → PolyhedralCone N r) :=
    ⋃ Λ : {Λ : Finset (Fin d) // Λ.card ≤ L}, Z Λ
  let F : {Λ : Finset (Fin d) // Λ.card ≤ L} → Set U_sc :=
    fun Λ ↦ (Subtype.val : U_sc → Fin d → PolyhedralCone N r) ⁻¹' Z Λ
  have hF_cov : (⋃ Λ, F Λ) = Set.univ := Set.eq_univ_of_forall fun ⟨_, hu⟩ ↦
    let ⟨Λ, huΛ⟩ := Set.mem_iUnion.mp hu; Set.mem_iUnion.mpr ⟨Λ, huΛ⟩
  exact ⟨isCompact_iUnion fun Λ ↦ (hZ Λ).1,
    hasCoveringDimLE_of_finite_closed_cover
      (fun Λ ↦ (hZ Λ).1.isClosed.preimage
        (continuous_subtypeVal : Continuous (Subtype.val : U_sc → _)))
      hF_cov fun Λ ↦
        ((Set.subtypePreimageHomeomorph (Set.subset_iUnion Z Λ)).hasCoveringDimLE
          (L * (N + 1))).mpr (hZ Λ).2⟩

/-- Product covering-dimension bound for `P × SparseCone d L N r hne` when `P` is compact
metrizable with `HasCoveringDimLE P D`. -/
theorem hasCoveringDimLE_prod_sparseCone {P : Type u} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace.MetrizableSpace P] {D : ℕ} (hP : HasCoveringDimLE P D)
    (d L N r : ℕ) (hne : Nonempty (PolyhedralSkeleton N r)) :
    HasCoveringDimLE (P × SparseCone d L N r hne) (D + L * (N + 1)) := by
  have ⟨hSc_comp, hSc_dim⟩ := isCompact_and_hasCoveringDimLE_sparseCone d L N r hne
  have : CompactSpace (SparseCone d L N r hne) := isCompact_iff_compactSpace.mp hSc_comp
  exact PaperLib.HasCoveringDimLE.prod_of_compact_metrizable hP hSc_dim

end PolyhedralConeAndSparseCone

end Dynamics
