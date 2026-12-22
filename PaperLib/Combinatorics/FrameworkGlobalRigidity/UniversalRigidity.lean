module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth
import PaperLib.Combinatorics.FrameworkGlobalRigidity.ConnellySufficiency
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Universal Rigidity of Euclidean Bar-and-Joint Frameworks

Universal rigidity (`EuclideanGeometry.IsUniversallyRigid`), inner-product target transfer,
hierarchy implications to global, local, and generic infinitesimal rigidity, Connelly's
positive-semidefinite stress-matrix sufficiency theorems (for general configurations with rigid
edge directions and for generic configurations across all dimensions $d \in \mathbb{N}$), the
complete dimension-$0$ theory via graph connectedness and the Laplacian stress matrix, and
complete-graph universal rigidity witnesses.

## Main declarations

* `EuclideanGeometry.IsUniversallyRigid`, `EuclideanGeometry.isUniversallyRigid_def`,
  `EuclideanGeometry.isUniversallyRigid_iff`, `EuclideanGeometry.isUniversallyRigid_iff_dist_eq`,
  `EuclideanGeometry.IsUniversallyRigid.isGloballyRigidIn`,
  `EuclideanGeometry.IsUniversallyRigid.isGloballyRigid`,
  `EuclideanGeometry.IsUniversallyRigid.isLocallyRigid`,
  `EuclideanGeometry.IsUniversallyRigid.mono`,
  `EuclideanGeometry.isUniversallyRigid_top`,
  `EuclideanGeometry.isUniversallyRigid_comp_iso_iff`,
  `EuclideanGeometry.isUniversallyRigid_comp_affineIsometryEquiv_iff`,
  `EuclideanGeometry.IsGenericConfig.isInfinitesimallyRigid_of_isUniversallyRigid`.
* `EuclideanGeometry.isUniversallyRigid_of_posSemidef_stressMatrix`,
  `EuclideanGeometry.connelly_isUniversallyRigid_of_posSemidef_stressMatrix_rank`,
  `EuclideanGeometry.isUniversallyRigid_zero_iff_connected`,
  `EuclideanGeometry.IsUniversallyRigid.exists_posSemidef_stressMatrix_rank_zero`,
  `EuclideanGeometry.isUniversallyRigid_zero_iff_exists_posSemidef_stressMatrix_rank`,
  `EuclideanGeometry.connelly_isUniversallyRigid_of_posSemidef_stressMatrix_rank_all_dim`,
  `EuclideanGeometry.isUniversallyRigid_top_and_exists_posSemidef_stressMatrix_rank`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

/-! ### Section 1: Universal Rigidity Definition and Hierarchy -/

section DefsAndHierarchy

/-- A framework $(G, p)$ in a normed space $V$ is *universally rigid* if it is globally rigid in
$\mathbb{R}^{d'}$ for every ambient Euclidean dimension $d' \in \mathbb{N}$: every realization
$q \colon \iota \to \mathbb{R}^{d'}$ preserving edge lengths of $G$ preserves all pairwise vertex
distances. -/
def IsUniversallyRigid {ι V : Type*} [NormedAddCommGroup V] (G : SimpleGraph ι) (p : ι → V) :
    Prop :=
  ∀ d' : ℕ, IsGloballyRigidIn (EuclideanSpace ℝ (Fin d')) G p

/-- Definitional unfolding of `EuclideanGeometry.IsUniversallyRigid`. -/
theorem isUniversallyRigid_def {ι V : Type*} [NormedAddCommGroup V] (G : SimpleGraph ι)
    (p : ι → V) :
    IsUniversallyRigid G p = ∀ d' : ℕ, IsGloballyRigidIn (EuclideanSpace ℝ (Fin d')) G p :=
  rfl

/-- Unfolding characterization of `EuclideanGeometry.IsUniversallyRigid`. -/
@[grind =] theorem isUniversallyRigid_iff {ι V : Type*} [NormedAddCommGroup V]
    {G : SimpleGraph ι} {p : ι → V} :
    IsUniversallyRigid G p ↔ ∀ d' : ℕ, IsGloballyRigidIn (EuclideanSpace ℝ (Fin d')) G p :=
  Iff.rfl

/-- Explicit metric-distance characterization of `EuclideanGeometry.IsUniversallyRigid`. -/
theorem isUniversallyRigid_iff_dist_eq {ι V : Type*} [NormedAddCommGroup V]
    {G : SimpleGraph ι} {p : ι → V} :
    IsUniversallyRigid G p ↔
      ∀ (d' : ℕ) (q : ι → EuclideanSpace ℝ (Fin d')),
        (∀ ⦃u v : ι⦄, G.Adj u v → dist (p u) (p v) = dist (q u) (q v)) →
          ∀ u v : ι, dist (p u) (p v) = dist (q u) (q v) := by
  simp_rw [isUniversallyRigid_iff, isGloballyRigidIn_iff, areFrameworkEquivalent_iff_dist_eq,
    areFrameworkCongruent_iff_dist_eq]

/-- Monotonicity of universal rigidity along spanning subgraphs $G \le H$. -/
theorem IsUniversallyRigid.mono {ι V : Type*} [NormedAddCommGroup V] {G H : SimpleGraph ι}
    (hle : G ≤ H) {p : ι → V} (h : IsUniversallyRigid G p) : IsUniversallyRigid H p :=
  fun d' q hpq ↦ h d' q fun _ _ hij ↦ hpq (hle hij)

/-- Every complete framework $(K_\iota, p)$ is universally rigid. -/
@[simp] theorem isUniversallyRigid_top {ι V : Type*} [NormedAddCommGroup V] (p : ι → V) :
    IsUniversallyRigid (⊤ : SimpleGraph ι) p := fun _ q hpq i j ↦ by
  by_cases hij : i = j
  · subst hij; simp
  · exact hpq hij

/-- Universal rigidity of a finite framework transfers from all $\mathbb{R}^{d'}$ to every real
inner product space $W$ (of arbitrary dimension and universe level), via isometric embedding of the
finite-dimensional span $\mathrm{span}_{\mathbb{R}}(q(\iota))$ into $\mathbb{R}^m$. -/
theorem IsUniversallyRigid.isGloballyRigidIn {ι V : Type*} [Finite ι] [NormedAddCommGroup V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {G : SimpleGraph ι} {p : ι → V} (hur : IsUniversallyRigid G p) :
    IsGloballyRigidIn W G p := by
  intro q hpq
  let E : Submodule ℝ W := Submodule.span ℝ (Set.range q)
  have _ : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range q)
  let m : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin m) ℝ E := stdOrthonormalBasis ℝ E
  let q' : ι → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ b.repr ⟨q i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hnorm : ∀ i j : ι, ‖q' i - q' j‖ = ‖q i - q j‖ := fun i j ↦ by
    have hsub : q' i - q' j =
        b.repr (⟨q i, Submodule.subset_span (Set.mem_range_self i)⟩ -
          ⟨q j, Submodule.subset_span (Set.mem_range_self j)⟩) :=
      (b.repr.map_sub _ _).symm
    rw [hsub, b.repr.norm_map]; rfl
  have hpq' : AreFrameworkEquivalent G p q' := fun i j hij ↦ (hpq hij).trans (hnorm i j).symm
  have hcong := hur m q' hpq'
  exact fun i j ↦ (hcong i j).trans (hnorm i j)

/-- Every universally rigid framework in $\mathbb{R}^d$ is globally rigid in $\mathbb{R}^d$. -/
theorem IsUniversallyRigid.isGloballyRigid {ι : Type*} {d : ℕ} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hur : IsUniversallyRigid G p) :
    IsGloballyRigid G p :=
  hur d

/-- Every universally rigid framework in $\mathbb{R}^d$ is locally rigid in $\mathbb{R}^d$. -/
theorem IsUniversallyRigid.isLocallyRigid {ι : Type*} {d : ℕ} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hur : IsUniversallyRigid G p) :
    IsLocallyRigid G p :=
  hur.isGloballyRigid.isLocallyRigid

/-- Every generic universally rigid finite framework $(G, p)$ in $\mathbb{R}^d$ is infinitesimally
rigid (Asimow--Roth generic regularity composed with universal $\Rightarrow$ global $\Rightarrow$
local rigidity). -/
theorem IsGenericConfig.isInfinitesimallyRigid_of_isUniversallyRigid {ι : Type*} [Finite ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hur : IsUniversallyRigid G p) : IsInfinitesimallyRigid G p :=
  hp.isInfinitesimallyRigid_of_isLocallyRigid hur.isLocallyRigid

/-- Universal rigidity is invariant under relabeling vertices along a graph isomorphism. -/
@[simp] theorem isUniversallyRigid_comp_iso_iff {ι ι' V : Type*} [NormedAddCommGroup V]
    {G' : SimpleGraph ι'} {G : SimpleGraph ι} (σ : G' ≃g G) (p : ι → V) :
    IsUniversallyRigid G' (p ∘ σ) ↔ IsUniversallyRigid G p := by
  refine ⟨fun h d' q hpq i j ↦ ?_, fun h d' q' hpq' i' j' ↦ ?_⟩
  · have hcong := h d' (q ∘ σ) fun a b hab ↦ hpq (σ.map_rel_iff.mpr hab)
    simpa [Function.comp_apply, σ.apply_symm_apply] using hcong (σ.symm i) (σ.symm j)
  · have hcong := h d' (q' ∘ σ.symm) fun a b hab ↦ by
      have hab' : G'.Adj (σ.symm a) (σ.symm b) :=
        σ.map_rel_iff.mp (by simpa [σ.apply_symm_apply] using hab)
      simpa [Function.comp_apply, σ.apply_symm_apply] using hpq' hab'
    simpa [Function.comp_apply, σ.symm_apply_apply] using hcong (σ i') (σ j')

/-- Universal rigidity is invariant under postcomposition by an ambient affine isometry
equivalence. -/
@[simp] theorem isUniversallyRigid_comp_affineIsometryEquiv_iff {ι V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Φ : V ≃ᵃⁱ[ℝ] W) (G : SimpleGraph ι) (p : ι → V) :
    IsUniversallyRigid G (Φ ∘ p) ↔ IsUniversallyRigid G p := by
  have hnorm : ∀ i j : ι, ‖(Φ ∘ p) i - (Φ ∘ p) j‖ = ‖p i - p j‖ := fun i j ↦ by
    simpa [dist_eq_norm] using Φ.dist_map (p i) (p j)
  refine forall_congr' fun d' ↦ forall_congr' fun q ↦ ?_
  simp only [areFrameworkEquivalent_iff, areFrameworkCongruent_iff, hnorm]

end DefsAndHierarchy

/-! ### Section 2: Connelly Positive-Semidefinite Sufficiency and Dimension $d = 0$ -/

section ConnellyUniversalAndZeroDim

/-- Connelly's positive-semidefinite stress-matrix universal rigidity theorem: if an affinely
spanning finite configuration $p \colon V \to \mathbb{R}^d$ has rigid edge directions and admits an
equilibrium stress $\omega$ whose stress matrix $\Omega(\omega)$ is positive semidefinite of maximal
rank $|V| - (d + 1)$, then $(G, p)$ is universally rigid. -/
theorem isUniversallyRigid_of_posSemidef_stressMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω)
    (hpsd : (stressMatrix ω).PosSemidef) (hrank : (stressMatrix ω).rank = Fintype.card V - (d + 1))
    (hdir : HasRigidEdgeDirections G p) :
    IsUniversallyRigid G p := fun d' ↦
  isGloballyRigidIn_of_posSemidef_stressMatrix (EuclideanSpace ℝ (Fin d')) hp hω hpsd hrank hdir

/-- Connelly's generic positive-semidefinite stress-matrix sufficiency theorem ($d \ge 1$): for a
generic configuration $p \colon V \to \mathbb{R}^d$ on $|V| \ge d + 2$ vertices ($d \ge 1$), the
existence of a positive-semidefinite equilibrium stress $\omega$ with
$\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$ implies universal rigidity of $(G, p)$. -/
theorem connelly_isUniversallyRigid_of_posSemidef_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank + d + 1 = Fintype.card V) :
    IsUniversallyRigid G p := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg : ∀ v : V, d + 1 ≤ G.degree v := minDegree_ge_of_stressMatrix_rank hV hp hω hrank
  have hdir : HasRigidEdgeDirections G p := hasRigidEdgeDirections_of_minDegree_ge hd hdeg hp
  exact isUniversallyRigid_of_posSemidef_stressMatrix (hp.affineSpan_eq_top (by omega)) hω hpsd
    (by omega) hdir

/-- In dimension $d = 0$, a nonempty framework $(G, p)$ in $\mathbb{R}^0$ is universally rigid if
and only if $G$ is connected. -/
theorem isUniversallyRigid_zero_iff_connected {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (p : V → EuclideanSpace ℝ (Fin 0)) :
    IsUniversallyRigid G p ↔ G.Connected := by
  classical
  refine ⟨fun hur ↦ ?_, fun hconn d' q hpq i j ↦ ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    by_contra hnr
    let q : V → EuclideanSpace ℝ (Fin 1) :=
      fun w ↦ if G.Reachable u w then 0 else EuclideanSpace.single 0 1
    have hpq : AreFrameworkEquivalent G p q := fun a b hab ↦ by
      have hiff : G.Reachable u a ↔ G.Reachable u b :=
        ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
      have hp0 : ‖p a - p b‖ = 0 := by rw [Subsingleton.elim (p a - p b) 0, norm_zero]
      by_cases ha : G.Reachable u a
      · simp [q, ha, hiff.mp ha, hp0]
      · simp [q, ha, mt hiff.mpr ha, hp0]
    have hcong := hur 1 q hpq u v
    have hp0 : ‖p u - p v‖ = 0 := by rw [Subsingleton.elim (p u - p v) 0, norm_zero]
    have hqu : q u = 0 := by simp [q]
    have hqv : q v = EuclideanSpace.single 0 1 := by simp [q, hnr]
    have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
    rw [hp0, hqu, hqv, zero_sub, norm_neg, hsingle] at hcong
    exact zero_ne_one hcong
  · have hadj_eq : ∀ ⦃a b : V⦄, G.Adj a b → q a = q b := fun a b hab ↦ by
      have hp0 : ‖p a - p b‖ = 0 := by rw [Subsingleton.elim (p a - p b) 0, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp ((hpq hab).symm.trans hp0))
    have hwalk : ∀ {a b : V} (_ : G.Walk a b), q a = q b := by
      intro a b w
      induction w with
      | nil => rfl
      | cons hab _ ih => exact (hadj_eq hab).trans ih
    obtain ⟨w⟩ := hconn.preconnected i j
    simp only [hwalk w, Subsingleton.elim (p i) (p j), sub_self, norm_zero]

/-- In dimension $d = 0$, every universally rigid finite framework $(G, p)$ on $|V| \ge 1$ vertices
admits a positive-semidefinite equilibrium stress (the unit adjacency stress
$\omega = \mathbf{1}_E$, giving the combinatorial graph Laplacian $\Omega(\omega) = L_G$) of rank
$|V| - 1$. -/
theorem IsUniversallyRigid.exists_posSemidef_stressMatrix_rank_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 0)}
    (hV : 1 ≤ Fintype.card V) (hur : IsUniversallyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + 0 + 1 = Fintype.card V := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp hV
  have hconn : G.Connected := (isUniversallyRigid_zero_iff_connected p).mp hur
  let ω : V → V → ℝ := fun i j ↦ if G.Adj i j then 1 else 0
  have hfs : IsFrameworkStress G ω :=
    ⟨fun i j ↦ by simp [ω, G.adj_comm], fun i j hij ↦ by simp [ω, hij]⟩
  have hω : IsEquilibriumStress G p ω :=
    ⟨hfs, fun i ↦ Subsingleton.elim _ 0⟩
  have hpsd : (stressMatrix ω).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hfs.isSymm_stressMatrix), fun x ↦ ?_⟩
    change 0 ≤ x ⬝ᵥ (stressMatrix ω *ᵥ x)
    rw [hfs.dotProduct_stressMatrix_mulVec x]
    exact mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by simp only [ω]; split_ifs <;> norm_num) (sq_nonneg _)
  have hspan : affineSpan ℝ (Set.range p) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦
      Subsingleton.elim x (p (Classical.arbitrary V)) ▸
        subset_affineSpan ℝ _ ⟨Classical.arbitrary V, rfl⟩
  have hker_eq : LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
      LinearMap.range (stressAffineEvalMap p) := by
    refine le_antisymm (fun x hx ↦ ?_) (range_stressAffineEvalMap_le_ker_stressMatrix hω)
    have hdot0 : x ⬝ᵥ (stressMatrix ω *ᵥ x) = 0 := by
      rw [show stressMatrix ω *ᵥ x = 0 from hx, dotProduct_zero]
    rw [hfs.dotProduct_stressMatrix_mulVec x] at hdot0
    have hsum0 : ∑ i : V, ∑ j : V, ω i j * (x i - x j) ^ 2 = 0 := by linarith
    have hterm_nonneg : ∀ i j : V, 0 ≤ ω i j * (x i - x j) ^ 2 := fun i j ↦
      mul_nonneg (by simp only [ω]; split_ifs <;> norm_num) (sq_nonneg _)
    have hall_i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j).mp hsum0
    have hadj_eq : ∀ ⦃i j : V⦄, G.Adj i j → x i = x j := fun i j hij ↦ by
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg i k).mp
        (hall_i i (Finset.mem_univ i)) j (Finset.mem_univ j)
      simp only [ω, hij, ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at hij0
      exact hij0
    have hwalk : ∀ {a b : V} (_ : G.Walk a b), x a = x b := by
      intro a b w
      induction w with
      | nil => rfl
      | cons hab _ ih => exact (hadj_eq hab).trans ih
    let v₀ : V := Classical.arbitrary V
    refine ⟨(0, x v₀), funext fun i ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected v₀ i
    simp [stressAffineEvalMap_apply, hwalk w]
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) = Fintype.card V := by
    rw [← Matrix.finrank_range_mulVecLin, ← Module.finrank_fintype_fun_eq_card ℝ]
    exact LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  rw [hker_eq, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hspan] at hrn
  exact ⟨ω, hω, hpsd, by omega⟩

/-- Complete standard Lean axioms stress-matrix characterization of universal rigidity in dimension
  $d = 0$ on
$|V| \ge 1$ vertices: $(G, p)$ is universally rigid iff it admits a positive-semidefinite
equilibrium stress of rank $|V| - 1$. -/
theorem isUniversallyRigid_zero_iff_exists_posSemidef_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 0)}
    (hV : 1 ≤ Fintype.card V) :
    IsUniversallyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + 0 + 1 = Fintype.card V := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp hV
  refine ⟨fun hur ↦ hur.exists_posSemidef_stressMatrix_rank_zero hV,
    fun ⟨ω, hω, hpsd, hrank⟩ ↦ (isUniversallyRigid_zero_iff_connected p).mpr ⟨fun u v ↦ ?_⟩⟩
  by_contra hnr
  have hspan : affineSpan ℝ (Set.range p) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦
      Subsingleton.elim x (p (Classical.arbitrary V)) ▸
        subset_affineSpan ℝ _ ⟨Classical.arbitrary V, rfl⟩
  have hker_eq := ker_stressMatrix_eq_range_stressAffineEvalMap hspan hω (by omega)
  let x : V → ℝ := fun w ↦ if G.Reachable u w then 1 else 0
  have hdot0 : x ⬝ᵥ (stressMatrix ω *ᵥ x) = 0 := by
    rw [hω.1.dotProduct_stressMatrix_mulVec x]
    suffices hsum : ∑ i : V, ∑ j : V, ω i j * (x i - x j) ^ 2 = 0 by rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · have hiff : G.Reachable u i ↔ G.Reachable u j :=
        ⟨fun hi ↦ hi.trans hij.reachable, fun hj ↦ hj.trans hij.symm.reachable⟩
      by_cases hi : G.Reachable u i
      · simp [x, hi, hiff.mp hi]
      · simp [x, hi, mt hiff.mpr hi]
    · rw [hω.1.eq_zero_of_not_adj hij, zero_mul]
  have hx_ker : x ∈ LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using hdot0)
  rw [hker_eq] at hx_ker
  obtain ⟨⟨ℓ, c⟩, hφ⟩ := hx_ker
  have hu := congr_fun hφ u
  have hv := congr_fun hφ v
  simp only [stressAffineEvalMap_apply, Subsingleton.elim (p u) 0, Subsingleton.elim (p v) 0,
    map_zero, zero_add] at hu hv
  have hxu : x u = 1 := by simp [x]
  have hxv : x v = 0 := by simp [x, hnr]
  linarith

/-- Connelly's generic positive-semidefinite stress-matrix sufficiency theorem across **all**
dimensions $d \in \mathbb{N}$: for $|V| \ge d + 2$ and a generic configuration
$p \colon V \to \mathbb{R}^d$, the existence of a positive-semidefinite equilibrium stress $\omega$
with $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$ implies universal rigidity of $(G, p)$. -/
theorem connelly_isUniversallyRigid_of_posSemidef_stressMatrix_rank_all_dim {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank + d + 1 = Fintype.card V) :
    IsUniversallyRigid G p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (isUniversallyRigid_zero_iff_exists_posSemidef_stressMatrix_rank (by omega)).mpr
      ⟨ω, hω, hpsd, hrank⟩
  · exact connelly_isUniversallyRigid_of_posSemidef_stressMatrix_rank hd hV hp hω hpsd hrank

/-- Standard Lean axioms complete-graph base case for Connelly--Gortler--Thurston: for any affinely
  spanning
configuration $p \colon V \to \mathbb{R}^d$ (in particular, any generic configuration on
$|V| \ge d + 1$ vertices), $(K_V, p)$ is universally rigid and admits a positive-semidefinite
equilibrium stress of maximal rank $|V| - (d + 1)$. -/
theorem isUniversallyRigid_top_and_exists_posSemidef_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    IsUniversallyRigid (⊤ : SimpleGraph V) p ∧
      ∃ ω : V → V → ℝ, IsEquilibriumStress (⊤ : SimpleGraph V) p ω ∧
        (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  ⟨isUniversallyRigid_top p, exists_isEquilibriumStress_top_posSemidef_rank_stressMatrix hp⟩

end ConnellyUniversalAndZeroDim

end EuclideanGeometry
