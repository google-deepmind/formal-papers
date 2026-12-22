module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Topology.Dimension.GeneralPosition
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Redundant Rigidity, Hyperplane Folding, and Hendrickson's Connectivity Obstructions

Redundant Asimow--Roth infinitesimal rigidity, general-position configurations in $\mathbb{R}^d$,
explicit hyperplane-reflection folding and infinitesimal hinging across separating vertex cuts, and
Hendrickson's vertex-connectivity, minimum-degree, and Maxwell edge-excess necessary conditions for
global, infinitesimal, and redundant rigidity.

## Main declarations

* `EuclideanGeometry.IsRedundantlyRigid`, `EuclideanSpace.InGeneralPosition`,
  `EuclideanGeometry.inGeneralPosition_unitSquareConfig`.
* `EuclideanGeometry.exists_unit_normal_hyperplane_of_card_le`,
  `EuclideanGeometry.hyperplaneReflect`, `EuclideanGeometry.foldConfig`,
  `EuclideanGeometry.areFrameworkEquivalent_foldConfig`,
  `EuclideanGeometry.norm_foldConfig_sub_sq_sub`,
  `EuclideanGeometry.not_isGloballyRigid_of_hyperplane_cut`,
  `EuclideanGeometry.not_isInfinitesimallyRigid_of_card_cut_le_pred`.
* `EuclideanSpace.InGeneralPosition.affineSpan_eq_top`,
  `EuclideanGeometry.IsGloballyRigid.isVertexConnected`,
  `EuclideanGeometry.IsGloballyRigid.degree_ge`,
  `EuclideanGeometry.IsGloballyRigid.two_mul_card_edgeSet_ge`,
  `EuclideanGeometry.IsInfinitesimallyRigid.isVertexConnected`,
  `EuclideanGeometry.IsRedundantlyRigid.isVertexConnected_deleteEdges_singleton`,
  `EuclideanGeometry.IsRedundantlyRigid.degree_ge`,
  `EuclideanGeometry.IsRedundantlyRigid.card_edgeSet_ge`.
* `EuclideanGeometry.isRedundantlyRigid_top_unitSquareConfig`,
  `EuclideanGeometry.not_isRedundantlyRigid_planarDiamondGraph_unitSquareConfig`,
  `EuclideanGeometry.exists_isRedundantlyRigid_and_not_planar`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace
open EuclideanSpace

namespace EuclideanGeometry

section RedundantRigidity
variable {ι ι' V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A bar-and-joint framework $(G, p)$ in a real inner product space $V$ is redundantly
infinitesimally rigid if $(G, p)$ is infinitesimally rigid and $(G \setminus \{e\}, p)$ remains
infinitesimally rigid for every edge $e \in E_G$. -/
def IsRedundantlyRigid (G : SimpleGraph ι) (p : ι → V) : Prop :=
  IsInfinitesimallyRigid G p ∧ ∀ e ∈ G.edgeSet, IsInfinitesimallyRigid (G.deleteEdges {e}) p

/-- Definitional unfolding of `EuclideanGeometry.IsRedundantlyRigid`. -/
theorem isRedundantlyRigid_def (G : SimpleGraph ι) (p : ι → V) :
    IsRedundantlyRigid G p = (IsInfinitesimallyRigid G p ∧
      ∀ e ∈ G.edgeSet, IsInfinitesimallyRigid (G.deleteEdges {e}) p) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsRedundantlyRigid`. -/
@[grind =] theorem isRedundantlyRigid_iff {G : SimpleGraph ι} {p : ι → V} :
    IsRedundantlyRigid G p ↔ IsInfinitesimallyRigid G p ∧
      ∀ e ∈ G.edgeSet, IsInfinitesimallyRigid (G.deleteEdges {e}) p := Iff.rfl

/-- Every redundantly infinitesimally rigid framework is infinitesimally rigid. -/
theorem IsRedundantlyRigid.isInfinitesimallyRigid {G : SimpleGraph ι} {p : ι → V}
    (h : IsRedundantlyRigid G p) : IsInfinitesimallyRigid G p := h.1

/-- Deleting any edge $e \in E_G$ from a redundantly infinitesimally rigid framework preserves
infinitesimal rigidity. -/
theorem IsRedundantlyRigid.deleteEdges_singleton {G : SimpleGraph ι} {p : ι → V}
    (h : IsRedundantlyRigid G p) {e : Sym2 ι} (he : e ∈ G.edgeSet) :
    IsInfinitesimallyRigid (G.deleteEdges {e}) p := h.2 e he

/-- Characterization of redundant infinitesimal rigidity quantifying over all unordered pairs
$e \in \mathrm{Sym}^2(\iota)$, since $G \setminus \{e\} = G$ whenever $e \notin E_G$. -/
theorem isRedundantlyRigid_iff_forall_sym2 {G : SimpleGraph ι} {p : ι → V} :
    IsRedundantlyRigid G p ↔
      IsInfinitesimallyRigid G p ∧ ∀ e : Sym2 ι, IsInfinitesimallyRigid (G.deleteEdges {e}) p := by
  refine ⟨fun ⟨hrig, hdel⟩ ↦ ⟨hrig, fun e ↦ ?_⟩, fun ⟨hrig, hall⟩ ↦ ⟨hrig, fun e _ ↦ hall e⟩⟩
  by_cases he : e ∈ G.edgeSet
  · exact hdel e he
  · rwa [G.deleteEdges_eq_self.mpr (by simpa using he)]

/-- Spanning-subgraph monotonicity of Asimow--Roth infinitesimal rigidity ($G \le H$). -/
theorem IsInfinitesimallyRigid.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    (h : IsInfinitesimallyRigid G p) : IsInfinitesimallyRigid H p := by
  rw [isInfinitesimallyRigid_iff] at h ⊢
  refine le_antisymm (fun u hu ↦ ?_) (trivialFlexSubmodule_le_ker_asimowRothRigidityMap H p)
  rw [← h]
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu ⊢
  exact fun i j hij ↦ hu i j (hle hij)

/-- Spanning-subgraph monotonicity of redundant infinitesimal rigidity ($G \le H$). -/
theorem IsRedundantlyRigid.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    (h : IsRedundantlyRigid G p) : IsRedundantlyRigid H p := by
  rw [isRedundantlyRigid_iff_forall_sym2] at h ⊢
  exact ⟨h.1.mono hle, fun e ↦ (h.2 e).mono (SimpleGraph.deleteEdges_mono hle)⟩

private lemma isInfinitesimallyRigid_comp_iso_of {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) {p : ι → V} (hp : IsInfinitesimallyRigid G p) :
    IsInfinitesimallyRigid G' (p ∘ σ) := by
  rw [isInfinitesimallyRigid_iff] at hp ⊢
  refine le_antisymm (fun u' hu' ↦ ?_)
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G' (p ∘ σ))
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu'
  let u : ι → V := u' ∘ σ.symm
  have hu : u ∈ LinearMap.ker (asimowRothRigidityMap G p) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro i j hij
    have hij' : G'.Adj (σ.symm i) (σ.symm j) :=
      σ.map_rel_iff.mp (by simpa [σ.apply_symm_apply] using hij)
    simpa [u, Function.comp_apply, σ.apply_symm_apply] using hu' (σ.symm i) (σ.symm j) hij'
  obtain ⟨v, hv, hvu⟩ := mem_trivialFlexSubmodule_iff.mp (hp ▸ hu)
  exact mem_trivialFlexSubmodule_iff.mpr ⟨v, hv, funext fun i' ↦ by
    simpa [u, Function.comp_apply, σ.symm_apply_apply] using congr_fun hvu (σ i')⟩

/-- Asimow--Roth infinitesimal rigidity is invariant under relabeling along a graph isomorphism
$\sigma \colon G' \xrightarrow{\sim} G$. -/
@[grind =] theorem isInfinitesimallyRigid_comp_iso_iff {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (p : ι → V) : IsInfinitesimallyRigid G' (p ∘ σ) ↔ IsInfinitesimallyRigid G p :=
  ⟨fun h ↦ by
    simpa [show (p ∘ σ) ∘ σ.symm = p from funext fun i ↦ congrArg p (σ.apply_symm_apply i)] using
      isInfinitesimallyRigid_comp_iso_of σ.symm h, isInfinitesimallyRigid_comp_iso_of σ⟩

private def isoDeleteEdgesSingleton {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (σ : G₁ ≃g G₂) (e : Sym2 α) : G₁.deleteEdges {e} ≃g G₂.deleteEdges {Sym2.map σ e} :=
  { σ.toEquiv with
    map_rel_iff' := fun {x y} ↦ by
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact and_congr σ.map_rel_iff ⟨fun hne hxy ↦ hne (congrArg (Sym2.map σ) hxy),
        fun hne hmap ↦ hne (Sym2.map.injective σ.injective hmap)⟩ }

/-- Redundant infinitesimal rigidity is invariant under relabeling along a graph isomorphism
$\sigma \colon G' \xrightarrow{\sim} G$. -/
@[simp] theorem isRedundantlyRigid_comp_iso_iff {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (p : ι → V) : IsRedundantlyRigid G' (p ∘ σ) ↔ IsRedundantlyRigid G p := by
  rw [isRedundantlyRigid_iff_forall_sym2, isRedundantlyRigid_iff_forall_sym2,
    isInfinitesimallyRigid_comp_iso_iff σ p]
  have hcoe : ∀ e' : Sym2 ι', p ∘ (isoDeleteEdgesSingleton σ e' : ι' → ι) = p ∘ σ := fun _ ↦ rfl
  refine and_congr_right fun _ ↦ ⟨fun h e ↦ ?_, fun h e' ↦ ?_⟩
  · have hmap : Sym2.map σ (Sym2.map σ.symm e) = e := by
      induction e using Sym2.inductionOn with | _ u v => simp [σ.apply_symm_apply]
    have h1 : IsInfinitesimallyRigid (G'.deleteEdges {Sym2.map σ.symm e})
        (p ∘ isoDeleteEdgesSingleton σ (Sym2.map σ.symm e)) := by
      rw [hcoe]; exact h (Sym2.map σ.symm e)
    have h2 := (isInfinitesimallyRigid_comp_iso_iff
      (isoDeleteEdgesSingleton σ (Sym2.map σ.symm e)) p).mp h1
    rwa [hmap] at h2
  · rw [← hcoe e']
    exact (isInfinitesimallyRigid_comp_iso_iff (isoDeleteEdgesSingleton σ e') p).mpr
      (h (Sym2.map σ e'))

private lemma isInfinitesimallyRigid_comp_affineIsometryEquiv_of (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) {p : ι → V} (hp : IsInfinitesimallyRigid G p) :
    IsInfinitesimallyRigid G (Ψ ∘ p) := by
  rw [isInfinitesimallyRigid_iff] at hp ⊢
  refine le_antisymm (fun u' hu' ↦ ?_)
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G (Ψ ∘ p))
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu'
  let L := Ψ.linearIsometryEquiv
  let u : ι → V := fun i ↦ L.symm (u' i)
  have hu : u ∈ LinearMap.ker (asimowRothRigidityMap G p) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro i j hij
    have h1 : Ψ (p i) - Ψ (p j) = L (p i - p j) := (Ψ.map_vsub (p i) (p j)).symm
    have h2 : u' i - u' j = L (u i - u j) := by simp [u, map_sub]
    have h0 := hu' i j hij; dsimp only [Function.comp_apply] at h0
    rwa [h1, h2, L.inner_map_map] at h0
  obtain ⟨v, hv, hvu⟩ := mem_trivialFlexSubmodule_iff.mp (hp ▸ hu)
  let v' : V → V := fun x ↦ L (v (Ψ.symm x))
  have hv' : IsInfinitesimalRigidMotion v' := fun x y ↦ by
    have hx : x - y = L (Ψ.symm x - Ψ.symm y) := by
      calc x - y = Ψ (Ψ.symm x) - Ψ (Ψ.symm y) := by rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply]
        _ = L (Ψ.symm x - Ψ.symm y) := (Ψ.map_vsub (Ψ.symm x) (Ψ.symm y)).symm
    have hvxy : v' x - v' y = L (v (Ψ.symm x) - v (Ψ.symm y)) := by simp [v', map_sub]
    rw [hvxy, hx, L.inner_map_map]; exact hv (Ψ.symm x) (Ψ.symm y)
  refine mem_trivialFlexSubmodule_iff.mpr ⟨v', hv', funext fun i ↦ ?_⟩
  change L (v (Ψ.symm (Ψ (p i)))) = u' i
  rw [Ψ.symm_apply_apply, show v (p i) = u i from congr_fun hvu i]
  exact L.apply_symm_apply (u' i)

/-- Asimow--Roth infinitesimal rigidity is invariant under post-composing $p$ with an ambient
affine isometric equivalence $\Psi \colon V \xrightarrow{\sim} V$. -/
@[grind =] theorem isInfinitesimallyRigid_comp_affineIsometryEquiv_iff (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) : IsInfinitesimallyRigid G (Ψ ∘ p) ↔ IsInfinitesimallyRigid G p :=
  ⟨fun h ↦ by
    simpa [show Ψ.symm ∘ (Ψ ∘ p) = p from funext fun i ↦ Ψ.symm_apply_apply (p i)] using
      isInfinitesimallyRigid_comp_affineIsometryEquiv_of G Ψ.symm h,
   isInfinitesimallyRigid_comp_affineIsometryEquiv_of G Ψ⟩

/-- Redundant infinitesimal rigidity is invariant under post-composing $p$ with an ambient affine
isometric equivalence $\Psi \colon V \xrightarrow{\sim} V$. -/
@[simp] theorem isRedundantlyRigid_comp_affineIsometryEquiv_iff (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) : IsRedundantlyRigid G (Ψ ∘ p) ↔ IsRedundantlyRigid G p := by
  simp only [isRedundantlyRigid_iff, isInfinitesimallyRigid_comp_affineIsometryEquiv_iff]

end RedundantRigidity
section GeneralPosition
/-- General position in $\mathbb{R}^d$ is invariant under post-composing $p$ with an ambient
affine isometric equivalence $\Psi$. -/
theorem inGeneralPosition_comp_affineIsometryEquiv_iff {ι : Type*} {d : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : ι → EuclideanSpace ℝ (Fin d)) :
    InGeneralPosition (Ψ ∘ p) ↔ InGeneralPosition p :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Ψ.toAffineEquiv.affineIndependent_iff

private lemma affineIndependent_triple_unitSquareConfig {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![unitSquareConfig a, unitSquareConfig b, unitSquareConfig c] := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![unitSquareConfig a, unitSquareConfig b, unitSquareConfig c]
  change AffineIndependent ℝ f
  rw [affineIndependent_iff_linearIndependent_vsub ℝ f 0]
  let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := ![⟨1, by decide⟩, ⟨2, by decide⟩]
      invFun := fun | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, _⟩ ↦ by fin_cases x <;> first | contradiction | rfl }
  rw [← linearIndependent_equiv e,
    show ((fun i : {x : Fin 3 // x ≠ 0} ↦ f i.val -ᵥ f 0) ∘ e) = ![f 1 - f 0, f 2 - f 0] by
      ext i; fin_cases i <;> rfl, LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
  fin_cases a <;> fin_cases b <;> fin_cases c <;> (try (exfalso; revert hab hac hbc; decide)) <;>
    (simp [f, unitSquareConfig_zero, unitSquareConfig_one, unitSquareConfig_two,
      unitSquareConfig_three] at h0 h1; exact ⟨by linarith, by linarith⟩)

/-- The planar unit-square configuration $((0, 0), (1, 0), (1, 1), (0, 1))$ in $\mathbb{R}^2$ is in
general position: no three of its four vertices are collinear. -/
theorem inGeneralPosition_unitSquareConfig : InGeneralPosition unitSquareConfig := by
  intro T hT
  obtain ⟨S, hTS, hScard⟩ :=
    Finset.exists_superset_card_eq hT (by decide : 3 ≤ Fintype.card (Fin 4))
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
  let idx : Fin 4 → Fin 3 := fun v ↦ if v = a then 0 else if v = b then 1 else 2
  let emb : T ↪ Fin 3 :=
    { toFun := fun x ↦ idx x.val
      inj' := fun x y hxy ↦ by
        have hx : x.val = a ∨ x.val = b ∨ x.val = c := by simpa using hTS x.property
        have hy : y.val = a ∨ y.val = b ∨ y.val = c := by simpa using hTS y.property
        apply Subtype.ext
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          simp [idx, hx, hy, hab.symm, hac.symm, hbc.symm] at hxy ⊢ }
  have hcomp : (fun x : T ↦ unitSquareConfig x.val) =
      ![unitSquareConfig a, unitSquareConfig b, unitSquareConfig c] ∘ emb := funext fun x ↦ by
    change unitSquareConfig x.val =
      ![unitSquareConfig a, unitSquareConfig b, unitSquareConfig c] (idx x.val)
    have hx : x.val = a ∨ x.val = b ∨ x.val = c := by simpa using hTS x.property
    rcases hx with hx | hx | hx <;> simp [idx, hx, hab.symm, hac.symm, hbc.symm]
  rw [hcomp]
  exact (affineIndependent_triple_unitSquareConfig hab hac hbc).comp_embedding emb

end GeneralPosition
section HyperplaneFolding

/-- Containing-hyperplane lemma: for $d \ge 1$ and any subset $S \subseteq \iota$ of cardinality at
most $d$, there exist a basepoint $x_0 \in \mathbb{R}^d$ and a unit normal vector
$u \in \mathbb{R}^d$ ($\|u\| = 1$) such that $\langle u, p(s) - x_0 \rangle = 0$ for all
$s \in S$. -/
theorem exists_unit_normal_hyperplane_of_card_le {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (S : Finset ι) (hS : S.card ≤ d) (p : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ x₀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∀ s ∈ S, ⟪u, p s - x₀⟫_ℝ = 0 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    exact ⟨0, u, by simp [u], by simp⟩
  · let x₀ := p s₀
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun s : ↑(S.erase s₀) ↦ p s.val - x₀)
    have hdimW : Module.finrank ℝ W < d := by
      have h1 : Module.finrank ℝ W ≤ Fintype.card ↑(S.erase s₀) :=
        finrank_range_le_card (fun s : ↑(S.erase s₀) ↦ p s.val - x₀)
      rw [Fintype.card_coe] at h1
      have h2 := Finset.card_erase_add_one hs₀; omega
    have horth : 0 < Module.finrank ℝ Wᗮ := by
      have hsum := W.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at hsum; omega
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp horth
    have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Submodule.coe_eq_zero.not.mpr hv)
    refine ⟨x₀, ‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • (v : EuclideanSpace ℝ (Fin d)), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm]
    · intro s hs; by_cases hss₀ : s = s₀
      · subst hss₀; simp [x₀]
      · have hmem : p s - x₀ ∈ W :=
          Submodule.subset_span ⟨⟨s, Finset.mem_erase.mpr ⟨hss₀, hs⟩⟩, rfl⟩
        rw [real_inner_smul_left, (Submodule.mem_orthogonal' W v.val).mp v.property _ hmem,
          mul_zero]

/-- Affine reflection $R_H(x) = x - 2\langle u, x - x_0 \rangle u$ in a real inner product space
across the affine hyperplane $\{x \mid \langle u, x - x_0 \rangle = 0\}$. -/
def hyperplaneReflect {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x₀ u x : V) : V :=
  x - (2 * ⟪u, x - x₀⟫_ℝ) • u

/-- Definitional unfolding of `EuclideanGeometry.hyperplaneReflect`. -/
theorem hyperplaneReflect_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x₀ u x : V) : hyperplaneReflect x₀ u x = x - (2 * ⟪u, x - x₀⟫_ℝ) • u := rfl

/-- `hyperplaneReflect x₀ u` fixes every point $x$ satisfying $\langle u, x - x_0 \rangle = 0$. -/
@[simp] theorem hyperplaneReflect_self_of_inner_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x₀ u x : V} (hx : ⟪u, x - x₀⟫_ℝ = 0) :
    hyperplaneReflect x₀ u x = x := by simp [hyperplaneReflect, hx]

/-- For a unit normal vector $\|u\| = 1$, `hyperplaneReflect x₀ u` preserves pairwise distances. -/
theorem norm_hyperplaneReflect_sub_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x₀ u : V} (hu : ‖u‖ = 1) (x y : V) :
    ‖hyperplaneReflect x₀ u x - hyperplaneReflect x₀ u y‖ = ‖x - y‖ := by
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hdiff : hyperplaneReflect x₀ u x - hyperplaneReflect x₀ u y =
      (x - y) - (2 * ⟪u, x - y⟫_ℝ) • u := by
    dsimp only [hyperplaneReflect]
    rw [show (x - (2 * ⟪u, x - x₀⟫_ℝ) • u) - (y - (2 * ⟪u, y - x₀⟫_ℝ) • u) =
      (x - y) - (2 * ⟪u, x - x₀⟫_ℝ - 2 * ⟪u, y - x₀⟫_ℝ) • u by module,
      ← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right x y x₀]
  have hsq : ‖hyperplaneReflect x₀ u x - hyperplaneReflect x₀ u y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu2,
      real_inner_smul_right, real_inner_comm (x - y) u]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a unit normal vector $\|u\| = 1$, `hyperplaneReflect x₀ u` is an involution. -/
@[simp] theorem hyperplaneReflect_hyperplaneReflect {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x₀ u : V} (hu : ‖u‖ = 1) (x : V) :
    hyperplaneReflect x₀ u (hyperplaneReflect x₀ u x) = x := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hin : ⟪u, hyperplaneReflect x₀ u x - x₀⟫_ℝ = -⟪u, x - x₀⟫_ℝ := by
    rw [show hyperplaneReflect x₀ u x - x₀ = (x - x₀) - (2 * ⟪u, x - x₀⟫_ℝ) • u from
      sub_right_comm x _ x₀, inner_sub_right, real_inner_smul_right, huu]; ring
  calc hyperplaneReflect x₀ u (hyperplaneReflect x₀ u x)
      = hyperplaneReflect x₀ u x - (2 * ⟪u, hyperplaneReflect x₀ u x - x₀⟫_ℝ) • u := rfl
    _ = (x - (2 * ⟪u, x - x₀⟫_ℝ) • u) - (2 * (-⟪u, x - x₀⟫_ℝ)) • u := by
        rw [hin, hyperplaneReflect_def]
    _ = x := by module

/-- Configuration obtained from $p \colon \iota \to V$ by reflecting vertices in $B \subseteq \iota$
across the affine hyperplane $\{x \mid \langle u, x - x_0 \rangle = 0\}$ while fixing
$\iota \setminus B$. -/
noncomputable def foldConfig {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : Set ι) (x₀ u : V) (p : ι → V) : ι → V := by
  classical exact fun i ↦ if i ∈ B then hyperplaneReflect x₀ u (p i) else p i

/-- Definitional unfolding of `EuclideanGeometry.foldConfig`. -/
theorem foldConfig_def {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : Set ι) (x₀ u : V) (p : ι → V) (i : ι) :
    foldConfig B x₀ u p i =
      @ite _ (i ∈ B) (Classical.propDecidable _) (hyperplaneReflect x₀ u (p i)) (p i) := rfl

/-- Evaluation of `EuclideanGeometry.foldConfig` on vertices inside the reflected set $B$. -/
@[simp, grind =] theorem foldConfig_of_mem {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : Set ι} (x₀ u : V) (p : ι → V) {i : ι} (hi : i ∈ B) :
    foldConfig B x₀ u p i = hyperplaneReflect x₀ u (p i) := by simp [foldConfig, hi]

/-- Evaluation of `EuclideanGeometry.foldConfig` on vertices outside the reflected set $B$. -/
@[simp, grind =] theorem foldConfig_of_notMem {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : Set ι} (x₀ u : V) (p : ι → V) {i : ι} (hi : i ∉ B) :
    foldConfig B x₀ u p i = p i := by simp [foldConfig, hi]

/-- Hyperplane-reflection fold equivalence: if $S, B \subseteq \iota$ have no $G$-edge joining
$\iota \setminus (S \cup B)$ to $B$, $\|u\| = 1$, and $p(S)$ lies in the affine hyperplane
$\{x \mid \langle u, x - x_0 \rangle = 0\}$, then `foldConfig B x₀ u p` is $G$-equivalent to $p$. -/
theorem areFrameworkEquivalent_foldConfig {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : SimpleGraph ι} {S B : Set ι}
    (hcut : ∀ ⦃a b : ι⦄, a ∉ S ∪ B → b ∈ B → ¬ G.Adj a b)
    {x₀ u : V} (hu : ‖u‖ = 1) {p : ι → V} (hS : ∀ s ∈ S, ⟪u, p s - x₀⟫_ℝ = 0) :
    AreFrameworkEquivalent G p (foldConfig B x₀ u p) := by
  intro i j hij
  by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
  · rw [foldConfig_of_mem x₀ u p hiB, foldConfig_of_mem x₀ u p hjB,
      norm_hyperplaneReflect_sub_eq hu]
  · have hjS : j ∈ S := by by_contra hjS; exact hcut (not_or.mpr ⟨hjS, hjB⟩) hiB hij.symm
    rw [foldConfig_of_mem x₀ u p hiB, foldConfig_of_notMem x₀ u p hjB,
      ← hyperplaneReflect_self_of_inner_eq_zero (x₀ := x₀) (u := u) (hS j hjS),
      norm_hyperplaneReflect_sub_eq hu, hyperplaneReflect_self_of_inner_eq_zero (hS j hjS)]
  · have hiS : i ∈ S := by by_contra hiS; exact hcut (not_or.mpr ⟨hiS, hiB⟩) hjB hij
    rw [foldConfig_of_notMem x₀ u p hiB, foldConfig_of_mem x₀ u p hjB,
      ← hyperplaneReflect_self_of_inner_eq_zero (x₀ := x₀) (u := u) (hS i hiS),
      norm_hyperplaneReflect_sub_eq hu, hyperplaneReflect_self_of_inner_eq_zero (hS i hiS)]
  · rw [foldConfig_of_notMem x₀ u p hiB, foldConfig_of_notMem x₀ u p hjB]

/-- Exact squared-distance defect formula across a hyperplane fold: for $a \notin B$, $b \in B$, and
$\|u\| = 1$, $\|q(a) - q(b)\|^2 - \|p(a) - p(b)\|^2 =
4 \langle u, p(a) - x_0 \rangle \langle u, p(b) - x_0 \rangle$. -/
theorem norm_foldConfig_sub_sq_sub {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : Set ι} {x₀ u : V} (hu : ‖u‖ = 1) (p : ι → V) {a b : ι} (ha : a ∉ B) (hb : b ∈ B) :
    ‖foldConfig B x₀ u p a - foldConfig B x₀ u p b‖ ^ 2 - ‖p a - p b‖ ^ 2 =
      4 * ⟪u, p a - x₀⟫_ℝ * ⟪u, p b - x₀⟫_ℝ := by
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hinner : ⟪p a - p b, u⟫_ℝ = ⟪u, p a - x₀⟫_ℝ - ⟪u, p b - x₀⟫_ℝ := by
    rw [real_inner_comm,
      show p a - p b = (p a - x₀) - (p b - x₀) from (sub_sub_sub_cancel_right (p a) (p b) x₀).symm,
      inner_sub_right]
  rw [foldConfig_of_notMem x₀ u p ha, foldConfig_of_mem x₀ u p hb, hyperplaneReflect_def,
    show p a - (p b - (2 * ⟪u, p b - x₀⟫_ℝ) • u) = (p a - p b) + (2 * ⟪u, p b - x₀⟫_ℝ) • u by
      module,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu2,
    real_inner_smul_right, hinner]
  ring

/-- If vertices $a \notin B$ and $b \in B$ both lie strictly outside the folding hyperplane, then
`foldConfig B x₀ u p` is not congruent to $p$. -/
theorem not_areFrameworkCongruent_foldConfig {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : Set ι} {x₀ u : V} (hu : ‖u‖ = 1) {p : ι → V}
    {a b : ι} (ha : a ∉ B) (hb : b ∈ B) (hua : ⟪u, p a - x₀⟫_ℝ ≠ 0) (hub : ⟪u, p b - x₀⟫_ℝ ≠ 0) :
    ¬ AreFrameworkCongruent p (foldConfig B x₀ u p) := fun hcong ↦ by
  have hsq : ‖foldConfig B x₀ u p a - foldConfig B x₀ u p b‖ ^ 2 - ‖p a - p b‖ ^ 2 = 0 := by
    rw [hcong a b, sub_self]
  rw [norm_foldConfig_sub_sq_sub hu p ha hb] at hsq
  exact mul_ne_zero (mul_ne_zero (by norm_num) hua) hub hsq

/-- Hyperplane-cut obstruction to global rigidity: if $S, B \subseteq \iota$ separate
$A = \iota \setminus (S \cup B)$ from $B$ with $p(S)$ contained in a hyperplane $\{x \mid \langle u,
x - x_0 \rangle = 0\}$ ($\|u\| = 1$) while $A$ and $B$ each contain a vertex strictly off that
hyperplane, then $(G, p)$ is not globally rigid in $V$. -/
theorem not_isGloballyRigid_of_hyperplane_cut {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : SimpleGraph ι} {S B : Set ι}
    (hcut : ∀ ⦃a b : ι⦄, a ∉ S ∪ B → b ∈ B → ¬ G.Adj a b)
    {x₀ u : V} (hu : ‖u‖ = 1) {p : ι → V} (hS : ∀ s ∈ S, ⟪u, p s - x₀⟫_ℝ = 0)
    (hA : ∃ a ∉ S ∪ B, ⟪u, p a - x₀⟫_ℝ ≠ 0) (hB : ∃ b ∈ B, ⟪u, p b - x₀⟫_ℝ ≠ 0) :
    ¬ IsGloballyRigid G p := by
  obtain ⟨a, haSB, hua⟩ := hA; obtain ⟨b, hbB, hub⟩ := hB
  exact fun hglob ↦ not_areFrameworkCongruent_foldConfig hu (fun h ↦ haSB (Or.inr h)) hbB hua hub
    (hglob _ (areFrameworkEquivalent_foldConfig hcut hu hS))

private lemma sq_inner_lt_norm_sq_mul_of_linearIndependent {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x y : V} (h : LinearIndependent ℝ ![x, y]) :
    ⟪x, y⟫_ℝ ^ 2 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hle : ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ ≤ ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ := real_inner_mul_inner_self_le x y
  rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hx0 : x ≠ 0 := fun hx ↦
    one_ne_zero (LinearIndependent.pair_iff.mp h 1 0 (by simp [hx])).1
  have hnorm0 : ‖‖x‖ ^ 2 • y - ⟪x, y⟫_ℝ • x‖ ^ 2 = 0 := by
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hcomm]
    linear_combination ‖x‖ ^ 2 * heq.symm
  have hsub0 : (-⟪x, y⟫_ℝ) • x + (‖x‖ ^ 2) • y = 0 := by
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rwa [sub_eq_add_neg, add_comm, ← neg_smul] at hz
  exact hx0 (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (LinearIndependent.pair_iff.mp h (-⟪x, y⟫_ℝ) (‖x‖ ^ 2) hsub0).2))

private lemma linearIndependent_starProjection_orthogonal_pair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {κ : Type*} (f : κ → V) {k₁ k₂ : κ}
    (hne : k₁ ≠ k₂) (hli : LinearIndependent ℝ f) :
    let W := Submodule.span ℝ (f '' ({k₁, k₂}ᶜ : Set κ))
    LinearIndependent ℝ ![Wᗮ.starProjection (f k₁), Wᗮ.starProjection (f k₂)] := by
  intro W; rw [LinearIndependent.pair_iff]; intro c₁ c₂ hc
  have hmem : c₁ • f k₁ + c₂ • f k₂ ∈ W := by
    have hproj : Wᗮ.starProjection (c₁ • f k₁ + c₂ • f k₂) = 0 := by
      rw [map_add, map_smul, map_smul]; exact hc
    have hsub := Wᗮ.sub_starProjection_mem_orthogonal (c₁ • f k₁ + c₂ • f k₂)
    rwa [hproj, sub_zero, Submodule.orthogonal_orthogonal] at hsub
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨l, hl_supp, hl_eq⟩ := hmem
  let g : κ →₀ ℝ := l + Finsupp.single k₁ (-c₁) + Finsupp.single k₂ (-c₂)
  have hg0 : Finsupp.linearCombination ℝ f g = 0 := by
    simp only [g, map_add, Finsupp.linearCombination_single, neg_smul, hl_eq]; abel
  have hg_zero : g = 0 := linearIndependent_iff.mp hli g hg0
  have hk₁ : k₁ ∉ l.support := fun h ↦ (hl_supp h) (by simp)
  have hk₂ : k₂ ∉ l.support := fun h ↦ (hl_supp h) (by simp)
  have hc₁ : g k₁ = 0 := by rw [hg_zero]; rfl
  have hc₂ : g k₂ = 0 := by rw [hg_zero]; rfl
  simp only [g, add_apply, Finsupp.notMem_support_iff.mp hk₁,
    Finsupp.notMem_support_iff.mp hk₂, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm] at hc₁ hc₂
  exact ⟨by linarith, by linarith⟩

/-- Infinitesimal hinge across a $(d - 1)$-point separator: for $d \ge 1$, if $S \subseteq \iota$ is
a finite vertex cut of size $|S| \le d - 1$ separating nonempty $A = \iota \setminus (S \cup B)$ and
$B$ in $G$, and $p \colon \iota \to \mathbb{R}^d$ is in general position, then there exists a
nontrivial infinitesimal flex $w \in \ker(R_{G, p}) \setminus T_p$. -/
theorem exists_nontrivial_flex_of_card_cut_le_pred {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph ι} {S : Finset ι} (hS : S.card ≤ d - 1) {B : Set ι}
    (hdisj : Disjoint (S : Set ι) B)
    (hcut : ∀ ⦃a b : ι⦄, a ∉ (S : Set ι) ∪ B → b ∈ B → ¬ G.Adj a b)
    (hA : (((S : Set ι) ∪ B)ᶜ : Set ι).Nonempty) (hB : B.Nonempty)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) :
    ∃ w : ι → EuclideanSpace ℝ (Fin d),
      w ∈ LinearMap.ker (asimowRothRigidityMap G p) ∧ w ∉ trivialFlexSubmodule p := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  have ha₀S : a₀ ∉ S := fun h ↦ ha₀ (Or.inl h)
  have ha₀B : a₀ ∉ B := fun h ↦ ha₀ (Or.inr h)
  have hb₀S : b₀ ∉ S := Set.disjoint_right.mp hdisj hb₀
  have hab_ne : a₀ ≠ b₀ := fun h ↦ ha₀B (h ▸ hb₀)
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · let w : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ if i ∈ B then p b₀ - p a₀ else 0
    refine ⟨w, ?_, fun htriv ↦ ?_⟩
    · rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
      intro i j hij
      by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
      · simp [w, hiB, hjB]
      · exact (hcut (by simp [hjB]) hiB hij.symm).elim
      · exact (hcut (by simp [hiB]) hjB hij).elim
      · simp [w, hiB, hjB]
    · have hker_top := trivialFlexSubmodule_le_ker_asimowRothRigidityMap (⊤ : SimpleGraph ι) p htriv
      have h0 : ⟪p b₀ - p a₀, w b₀ - w a₀⟫_ℝ = 0 :=
        (mem_infinitesimalFlexSubmodule_iff (G := ⊤) (p := p)).mp hker_top b₀ a₀ hab_ne.symm
      have hp_ne : p b₀ ≠ p a₀ := (hp.injective (by omega)).ne hab_ne.symm
      have hpos : 0 < ‖p b₀ - p a₀‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp_ne))
      simp only [w, hb₀, ha₀B, ↓reduceIte, sub_zero, real_inner_self_eq_norm_sq] at h0; linarith
  · let x₀ := p s₀
    let T : Finset ι := insert a₀ (insert b₀ S)
    have ha₀_not : a₀ ∉ insert b₀ S := Finset.mem_insert.not.mpr (not_or.mpr ⟨hab_ne, ha₀S⟩)
    have hT_card : T.card ≤ d + 1 := by
      rw [Finset.card_insert_of_notMem ha₀_not, Finset.card_insert_of_notMem hb₀S]; omega
    have hs₀T : s₀ ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs₀)
    have hli_T : LinearIndependent ℝ (fun t : {x : T // x ≠ ⟨s₀, hs₀T⟩} ↦ p t.val.val - x₀) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : T ↦ p x.val) ⟨s₀, hs₀T⟩).mp
        (hp T hT_card)
    let kA : {x : T // x ≠ ⟨s₀, hs₀T⟩} :=
      ⟨⟨a₀, Finset.mem_insert_self a₀ _⟩,
        fun h ↦ ha₀S (by have h' : a₀ = s₀ := congrArg Subtype.val h; exact h' ▸ hs₀)⟩
    let kB : {x : T // x ≠ ⟨s₀, hs₀T⟩} :=
      ⟨⟨b₀, Finset.mem_insert_of_mem (Finset.mem_insert_self b₀ _)⟩,
        fun h ↦ hb₀S (by have h' : b₀ = s₀ := congrArg Subtype.val h; exact h' ▸ hs₀)⟩
    have hk_ne : kA ≠ kB := fun h ↦ hab_ne (congrArg (fun z ↦ z.val.val) h)
    let f : {x : T // x ≠ ⟨s₀, hs₀T⟩} → EuclideanSpace ℝ (Fin d) := fun t ↦ p t.val.val - x₀
    let W := Submodule.span ℝ (f '' ({kA, kB}ᶜ : Set {x : T // x ≠ ⟨s₀, hs₀T⟩}))
    have hW_mem : ∀ s ∈ S, p s - x₀ ∈ W := fun s hs ↦ by
      by_cases hss₀ : s = s₀
      · subst hss₀; simp [x₀]
      · let ks : {x : T // x ≠ ⟨s₀, hs₀T⟩} :=
          ⟨⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)⟩,
            fun h ↦ hss₀ (congrArg Subtype.val h)⟩
        have hks_not : ks ∈ ({kA, kB}ᶜ : Set {x : T // x ≠ ⟨s₀, hs₀T⟩}) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun h ↦ ha₀S ?_, fun h ↦ hb₀S ?_⟩
          · have h' : s = a₀ := congrArg (fun z ↦ z.val.val) h; exact h' ▸ hs
          · have h' : s = b₀ := congrArg (fun z ↦ z.val.val) h; exact h' ▸ hs
        exact Submodule.subset_span ⟨ks, hks_not, rfl⟩
    let uA : EuclideanSpace ℝ (Fin d) := Wᗮ.starProjection (p a₀ - x₀)
    let uB : EuclideanSpace ℝ (Fin d) := Wᗮ.starProjection (p b₀ - x₀)
    have hli_proj : LinearIndependent ℝ ![uA, uB] :=
      linearIndependent_starProjection_orthogonal_pair f hk_ne hli_T
    have huA_mem : uA ∈ Wᗮ := Submodule.coe_mem (Wᗮ.orthogonalProjectionOnto (p a₀ - x₀))
    have huB_mem : uB ∈ Wᗮ := Submodule.coe_mem (Wᗮ.orthogonalProjectionOnto (p b₀ - x₀))
    let L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ ⟪uA, x - x₀⟫_ℝ • uB - ⟪uB, x - x₀⟫_ℝ • uA
    have hL_motion : IsInfinitesimalRigidMotion L := fun x y ↦ by
      have hdiff : L x - L y = ⟪uA, x - y⟫_ℝ • uB - ⟪uB, x - y⟫_ℝ • uA := by
        dsimp only [L]
        rw [show (⟪uA, x - x₀⟫_ℝ • uB - ⟪uB, x - x₀⟫_ℝ • uA) -
            (⟪uA, y - x₀⟫_ℝ • uB - ⟪uB, y - x₀⟫_ℝ • uA) =
            (⟪uA, x - x₀⟫_ℝ - ⟪uA, y - x₀⟫_ℝ) • uB -
              (⟪uB, x - x₀⟫_ℝ - ⟪uB, y - x₀⟫_ℝ) • uA by module,
          ← inner_sub_right, ← inner_sub_right, sub_sub_sub_cancel_right x y x₀]
      rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hL_S : ∀ s ∈ S, L (p s) = 0 := fun s hs ↦ by
      simp [L, (Submodule.mem_orthogonal' W uA).mp huA_mem _ (hW_mem s hs),
        (Submodule.mem_orthogonal' W uB).mp huB_mem _ (hW_mem s hs)]
    let w : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ if i ∈ B then L (p i) else 0
    refine ⟨w, ?_, fun htriv ↦ ?_⟩
    · rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
      intro i j hij
      by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
      · simp only [w, hiB, hjB, ↓reduceIte]; rw [real_inner_comm]; exact hL_motion (p i) (p j)
      · have hjS : j ∈ S := by by_contra hjS; exact hcut (not_or.mpr ⟨hjS, hjB⟩) hiB hij.symm
        simp only [w, hiB, hjB, ↓reduceIte, ← hL_S j hjS]
        rw [real_inner_comm]; exact hL_motion (p i) (p j)
      · have hiS : i ∈ S := by by_contra hiS; exact hcut (not_or.mpr ⟨hiS, hiB⟩) hjB hij
        simp only [w, hiB, hjB, ↓reduceIte, ← hL_S i hiS]
        rw [real_inner_comm]; exact hL_motion (p i) (p j)
      · simp [w, hiB, hjB]
    · have hker_top := trivialFlexSubmodule_le_ker_asimowRothRigidityMap (⊤ : SimpleGraph ι) p htriv
      have h0 : ⟪p a₀ - p b₀, w a₀ - w b₀⟫_ℝ = 0 :=
        (mem_infinitesimalFlexSubmodule_iff (G := ⊤) (p := p)).mp hker_top a₀ b₀ hab_ne
      simp only [w, ha₀B, hb₀, ↓reduceIte, zero_sub, inner_neg_right] at h0
      have hLb_mem : L (p b₀) ∈ Wᗮ :=
        Submodule.sub_mem Wᗮ (Submodule.smul_mem Wᗮ _ huB_mem) (Submodule.smul_mem Wᗮ _ huA_mem)
      have ha_proj : ⟪p a₀ - x₀, L (p b₀)⟫_ℝ = ⟪uA, L (p b₀)⟫_ℝ := by
        have hsub := Wᗮ.starProjection_inner_eq_zero (p a₀ - x₀) (L (p b₀)) hLb_mem
        rwa [inner_sub_left, sub_eq_zero] at hsub
      have hb_orth : ⟪p b₀ - x₀, L (p b₀)⟫_ℝ = 0 := by
        have h := hL_motion (p b₀) x₀
        rwa [show L x₀ = 0 by simp [L], sub_zero, real_inner_comm] at h
      have hcalc1 : ⟪p a₀ - p b₀, L (p b₀)⟫_ℝ = ⟪uA, L (p b₀)⟫_ℝ := by
        rw [show p a₀ - p b₀ = (p a₀ - x₀) - (p b₀ - x₀) from
          (sub_sub_sub_cancel_right (p a₀) (p b₀) x₀).symm,
          inner_sub_left, hb_orth, sub_zero, ha_proj]
      have hpb_uA : ⟪uA, p b₀ - x₀⟫_ℝ = ⟪uA, uB⟫_ℝ := by
        have hsub := Wᗮ.starProjection_inner_eq_zero (p b₀ - x₀) uA huA_mem
        rwa [inner_sub_left, real_inner_comm uA (p b₀ - x₀), real_inner_comm uA uB,
          sub_eq_zero] at hsub
      have hpb_uB : ⟪uB, p b₀ - x₀⟫_ℝ = ‖uB‖ ^ 2 := by
        have hsub := Wᗮ.starProjection_inner_eq_zero (p b₀ - x₀) uB huB_mem
        rwa [inner_sub_left, real_inner_comm uB (p b₀ - x₀), real_inner_self_eq_norm_sq,
          sub_eq_zero] at hsub
      have hcalc2 : ⟪uA, L (p b₀)⟫_ℝ = ⟪uA, uB⟫_ℝ ^ 2 - ‖uA‖ ^ 2 * ‖uB‖ ^ 2 := by
        dsimp only [L]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          hpb_uA, hpb_uB, real_inner_self_eq_norm_sq]; ring
      linarith [sq_inner_lt_norm_sq_mul_of_linearIndependent hli_proj]

/-- Infinitesimal-hinge obstruction to Asimow--Roth rigidity: for $d \ge 1$, if $S \subseteq \iota$
is a finite vertex cut of size $|S| \le d - 1$ separating nonempty $A = \iota \setminus (S \cup B)$
and $B$ in $G$, and $p \colon \iota \to \mathbb{R}^d$ is in general position, then $(G, p)$ is not
infinitesimally rigid in $\mathbb{R}^d$. -/
theorem not_isInfinitesimallyRigid_of_card_cut_le_pred {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph ι} {S : Finset ι} (hS : S.card ≤ d - 1) {B : Set ι}
    (hdisj : Disjoint (S : Set ι) B)
    (hcut : ∀ ⦃a b : ι⦄, a ∉ (S : Set ι) ∪ B → b ∈ B → ¬ G.Adj a b)
    (hA : (((S : Set ι) ∪ B)ᶜ : Set ι).Nonempty) (hB : B.Nonempty)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) :
    ¬ IsInfinitesimallyRigid G p := by
  obtain ⟨w, hw_ker, hw_not⟩ :=
    exists_nontrivial_flex_of_card_cut_le_pred hd hS hdisj hcut hA hB hp
  exact fun hrig ↦ hw_not (isInfinitesimallyRigid_iff.mp hrig ▸ hw_ker)

end HyperplaneFolding
section HendricksonNecessity

/-- Every general-position configuration $p \colon \iota \to \mathbb{R}^d$ on a finite vertex set of
cardinality $|\iota| \ge d + 1$ affinely spans $\mathbb{R}^d$. -/
theorem _root_.EuclideanSpace.InGeneralPosition.affineSpan_eq_top {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : d + 1 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) : affineSpan ℝ (Set.range p) = ⊤ := by
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have htop : affineSpan ℝ (Set.range fun x : T ↦ p x.val) = ⊤ :=
    (hp T hTcard.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_coe, hTcard, finrank_euclideanSpace_fin])
  exact eq_top_iff.mpr (htop ▸ affineSpan_mono ℝ fun _ ⟨x, hx⟩ ↦ ⟨x.val, hx⟩)

private lemma exists_cut_of_not_isVertexConnected {ι : Type*} [Fintype ι]
    {G : SimpleGraph ι} {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    (hnot : ¬ G.IsVertexConnected (k : ℕ∞)) :
    ∃ (S : Finset ι) (B : Set ι), S.card ≤ k - 1 ∧ Disjoint (S : Set ι) B ∧
      (∀ ⦃a b : ι⦄, a ∉ (S : Set ι) ∪ B → b ∈ B → ¬ G.Adj a b) ∧
      (((S : Set ι) ∪ B)ᶜ : Set ι).Nonempty ∧ B.Nonempty := by
  classical
  have hcard_enat : (k : ℕ∞) + 1 ≤ ENat.card ι := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hk
  rw [SimpleGraph.isVertexConnected_iff, not_and_or] at hnot
  rcases hnot with hc | hsep
  · exact (hc hcard_enat).elim
  · push Not at hsep
    obtain ⟨s, hs_lt, hnot_pre⟩ := hsep
    lift s to Finset ι using s.toFinite
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs_lt
    let H := G.induce (s : Set ι)ᶜ
    have hnot_pre' : ¬ ∀ u v : ↑(s : Set ι)ᶜ, H.Reachable u v := hnot_pre
    push Not at hnot_pre'
    obtain ⟨u₀, v₀, huv_not⟩ := hnot_pre'
    let B : Set ι := {x : ι | ∃ hx : x ∉ (s : Set ι), H.Reachable v₀ ⟨x, hx⟩}
    have ha₀ : u₀.val ∉ (s : Set ι) ∪ B := by
      rintro (hus | ⟨_, hreach⟩)
      · exact u₀.property hus
      · exact huv_not hreach.symm
    refine ⟨s, B, by omega, Set.disjoint_left.mpr fun _ hxs ⟨hxnot, _⟩ ↦ hxnot hxs,
      fun a b ha ⟨_, hrb⟩ hadj ↦
        ha (Or.inr ⟨fun h ↦ ha (Or.inl h), hrb.trans (SimpleGraph.Adj.reachable hadj.symm)⟩),
      ⟨u₀.val, ha₀⟩, ⟨v₀.val, v₀.property, .rfl⟩⟩

/-- Hendrickson's vertex-connectivity theorem: for $d \ge 1$ and $|\iota| \ge d + 2$, if
$p \colon \iota \to \mathbb{R}^d$ is in general position and $(G, p)$ is globally rigid in
$\mathbb{R}^d$, then $G$ is $(d + 1)$-vertex-connected. -/
theorem IsGloballyRigid.isVertexConnected {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (hglob : IsGloballyRigid G p) :
    G.IsVertexConnected (d + 1 : ℕ∞) := by
  classical
  by_contra hnot
  have hcast : ((d + 1 : ℕ) : ℕ∞) = (d + 1 : ℕ∞) := by push_cast; rfl
  rw [← hcast] at hnot
  obtain ⟨S, B, hScard, hdisj, hcut, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ :=
    exists_cut_of_not_isVertexConnected hcard hnot
  have ha₀S : a₀ ∉ S := fun h ↦ ha₀ (Or.inl h)
  have hb₀S : b₀ ∉ S := Set.disjoint_right.mp hdisj hb₀
  have hab_ne : a₀ ≠ b₀ := fun h ↦ ha₀ (Or.inr (h ▸ hb₀))
  let U : Finset ι := (Finset.univ.erase a₀).erase b₀
  have hSU : S ⊆ U := fun s hs ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hb₀S (h ▸ hs), Finset.mem_erase.mpr ⟨fun h ↦ ha₀S (h ▸ hs),
      Finset.mem_univ s⟩⟩
  have hUcard : d ≤ U.card := by
    have h1 := Finset.card_erase_of_mem (Finset.mem_univ a₀)
    have h2 : U.card = (Finset.univ.erase a₀).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b₀⟩)
    rw [Finset.card_univ] at h1; omega
  obtain ⟨S', hSS', hS'U, hS'_eq⟩ := Finset.exists_subsuperset_card_eq hSU (by omega) hUcard
  obtain ⟨x₀, u, hu, hS'_orth⟩ := exists_unit_normal_hyperplane_of_card_le hd S' hS'_eq.le p
  have h_off : ∀ v : ι, v ∉ S' → ⟪u, p v - x₀⟫_ℝ ≠ 0 := fun v hvS' hv_zero ↦ by
    let T : Finset ι := insert v S'
    have hTcard : T.card = d + 1 := by rw [Finset.card_insert_of_notMem hvS', hS'_eq]
    have htop : affineSpan ℝ (Set.range fun x : T ↦ p x.val) = ⊤ :=
      (hp T hTcard.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Fintype.card_coe, hTcard, finrank_euclideanSpace_fin])
    have hall : ∀ x : T, ⟪u, p x.val - x₀⟫_ℝ = 0 := fun x ↦
      (Finset.mem_insert.mp x.property).elim (fun hxv ↦ hxv ▸ hv_zero)
        (fun hxS' ↦ hS'_orth x.val hxS')
    have hspan_top : Submodule.span ℝ (Set.range fun x : T ↦ p x.val - p v) = ⊤ := by
      have hd_eq := congrArg AffineSubspace.direction htop
      rwa [direction_affineSpan,
        vectorSpan_range_eq_span_range_vsub_right ℝ (fun x : T ↦ p x.val)
          ⟨v, Finset.mem_insert_self v S'⟩,
        AffineSubspace.direction_top] at hd_eq
    have hu_orth_all :
        ∀ w ∈ Submodule.span ℝ (Set.range fun x : T ↦ p x.val - p v), ⟪u, w⟫_ℝ = 0 :=
      fun w hw ↦ Submodule.span_induction (fun z ⟨x, hx⟩ ↦ by
        dsimp only at hx
        rw [← hx, show p x.val - p v = (p x.val - x₀) - (p v - x₀) from
          (sub_sub_sub_cancel_right (p x.val) (p v) x₀).symm,
          inner_sub_right, hall x, hv_zero, sub_self])
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
        (fun _ _ _ h1 ↦ by rw [real_inner_smul_right, h1, mul_zero]) hw
    have hu0 : ⟪u, u⟫_ℝ = 0 := hu_orth_all u (hspan_top ▸ Submodule.mem_top)
    rw [real_inner_self_eq_norm_sq, hu, one_pow] at hu0; exact one_ne_zero hu0
  have ha₀S' : a₀ ∉ S' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS'U h)).2).1 rfl
  have hb₀S' : b₀ ∉ S' := fun h ↦ (Finset.mem_erase.mp (hS'U h)).1 rfl
  exact not_isGloballyRigid_of_hyperplane_cut hcut hu
    (fun s hs ↦ hS'_orth s (hSS' hs)) ⟨a₀, ha₀, h_off a₀ ha₀S'⟩ ⟨b₀, hb₀, h_off b₀ hb₀S'⟩ hglob

/-- Every globally rigid general-position framework in $\mathbb{R}^d$ ($d \ge 1$) on
$|\iota| \ge d + 2$ vertices has a connected underlying graph. -/
theorem IsGloballyRigid.connected {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (hglob : IsGloballyRigid G p) :
    G.Connected :=
  (hglob.isVertexConnected hd hcard hp).connected (by simp)

/-- Hendrickson's minimum-degree bound for globally rigid general-position frameworks in
$\mathbb{R}^d$: for $d \ge 1$ and $|\iota| \ge d + 2$, every vertex has degree at least $d + 1$. -/
theorem IsGloballyRigid.degree_ge {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (hglob : IsGloballyRigid G p)
    (v : ι) : d + 1 ≤ G.degree v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : (d + 1 : ℕ∞) ≤ (G.degree v : ℕ∞) :=
    (hglob.isVertexConnected hd hcard hp).isEdgeConnected.le_degree
  exact Nat.cast_le.mp (by simpa using hle : ((d + 1 : ℕ) : ℕ∞) ≤ (G.degree v : ℕ∞))

/-- Degree-sum edge lower bound (`edgeFinset` form) for globally rigid general-position frameworks
in $\mathbb{R}^d$: $2 |E_G| \ge (d + 1)|\iota|$ when $d \ge 1$ and $|\iota| \ge d + 2$. -/
theorem IsGloballyRigid.two_mul_card_edgeFinset_ge {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (hglob : IsGloballyRigid G p) :
    (d + 1) * Fintype.card ι ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc (d + 1) * Fintype.card ι
      = ∑ _v : ι, (d + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : ι, G.degree v := Finset.sum_le_sum fun v _ ↦ hglob.degree_ge hd hcard hp v

/-- Classical `Nat.card G.edgeSet` form of the degree-sum edge bound $2 |E_G| \ge (d + 1)|\iota|$
for globally rigid general-position frameworks in $\mathbb{R}^d$. -/
theorem IsGloballyRigid.two_mul_card_edgeSet_ge {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (hglob : IsGloballyRigid G p) :
    (d + 1) * Fintype.card ι ≤ 2 * Nat.card G.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  exact hglob.two_mul_card_edgeFinset_ge hd hcard hp

/-- Infinitesimal rigidity requires $d$-vertex-connectivity: for $d \ge 1$ and $|\iota| \ge d + 1$,
if $p \colon \iota \to \mathbb{R}^d$ is in general position and $(G, p)$ is infinitesimally rigid,
then $G$ is $d$-vertex-connected. -/
theorem IsInfinitesimallyRigid.isVertexConnected {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 1 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hrig : IsInfinitesimallyRigid G p) : G.IsVertexConnected (d : ℕ∞) := by
  by_contra hnot
  obtain ⟨S, B, hScard, hdisj, hcut, hA, hB⟩ := exists_cut_of_not_isVertexConnected hcard hnot
  exact not_isInfinitesimallyRigid_of_card_cut_le_pred hd hScard hdisj hcut hA hB hp hrig

/-- Minimum-degree bound $\deg_G(v) \ge d$ for infinitesimally rigid general-position frameworks in
$\mathbb{R}^d$ ($d \ge 1$, $|\iota| \ge d + 1$). -/
theorem IsInfinitesimallyRigid.degree_ge {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 1 ≤ Fintype.card ι) {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hrig : IsInfinitesimallyRigid G p) (v : ι) : d ≤ G.degree v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Nat.cast_le.mp ((hrig.isVertexConnected hd hcard hp).isEdgeConnected.le_degree)

/-- Maxwell edge lower bound $|E_G| \ge |\iota|\,d - d(d + 1)/2$ specialized to general-position
configurations on $|\iota| \ge d + 1$ vertices. -/
theorem IsInfinitesimallyRigid.card_edgeSet_ge_of_inGeneralPosition {ι : Type*} [Fintype ι]
    {d : ℕ} (hcard : d + 1 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hrig : IsInfinitesimallyRigid G p) :
    Fintype.card ι * d - d * (d + 1) / 2 ≤ Nat.card G.edgeSet :=
  hrig.card_edgeSet_ge (hp.affineSpan_eq_top hcard)

/-- For $d \ge 1$ and $|\iota| \ge d + 1$, every single-edge deletion $G \setminus \{e\}$ of a
redundantly infinitesimally rigid general-position framework in $\mathbb{R}^d$ is
$d$-vertex-connected. -/
theorem IsRedundantlyRigid.isVertexConnected_deleteEdges_singleton {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (hcard : d + 1 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hred : IsRedundantlyRigid G p) {e : Sym2 ι} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).IsVertexConnected (d : ℕ∞) :=
  (hred.deleteEdges_singleton he).isVertexConnected hd hcard hp

/-- Redundant upgrading of minimum degree: for $d \ge 1$ and $|\iota| \ge d + 2$, every vertex in a
redundantly infinitesimally rigid general-position framework in $\mathbb{R}^d$ has degree at least
$d + 1$. -/
theorem IsRedundantlyRigid.degree_ge {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hred : IsRedundantlyRigid G p) (v : ι) : d + 1 ≤ G.degree v := by
  classical
  have hdeg_pos : 0 < G.degree v :=
    lt_of_lt_of_le (by omega) (hred.isInfinitesimallyRigid.degree_ge hd (by omega) hp v)
  obtain ⟨w, hvw⟩ := Finset.card_pos.mp hdeg_pos
  have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
  let G' := G.deleteEdges ({s(v, w)} : Set (Sym2 ι))
  have hdeg' : d ≤ G'.degree v :=
    (hred.deleteEdges_singleton (G.mem_edgeSet.mpr hadj)).degree_ge hd (by omega) hp v
  have hsub : G.neighborFinset v = insert w (G'.neighborFinset v) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G',
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun hvx ↦ ?_, fun hx ↦ hx.elim (fun hxw ↦ hxw ▸ hadj) And.left⟩
    by_cases hxw : x = w
    · exact Or.inl hxw
    · exact Or.inr ⟨hvx, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hxw h2) (fun ⟨h1, _⟩ ↦ hadj.ne h1)⟩
  have hw_not : w ∉ G'.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj]
  have hcard_eq : G.degree v = G'.degree v + 1 := by
    change (G.neighborFinset v).card = (G'.neighborFinset v).card + 1
    rw [hsub, Finset.card_insert_of_notMem hw_not]
  omega

/-- Redundant Maxwell edge-excess bound: for $d \ge 1$ and $|\iota| \ge d + 2$, every redundantly
infinitesimally rigid general-position framework in $\mathbb{R}^d$ satisfies
$|E_G| \ge |\iota|\,d - d(d + 1)/2 + 1$. -/
theorem IsRedundantlyRigid.card_edgeSet_ge {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : d + 2 ≤ Fintype.card ι) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hred : IsRedundantlyRigid G p) :
    Fintype.card ι * d - d * (d + 1) / 2 + 1 ≤ Nat.card G.edgeSet := by
  classical
  obtain ⟨v₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdeg_pos : 0 < G.degree v₀ :=
    lt_of_lt_of_le (by omega) (hred.isInfinitesimallyRigid.degree_ge hd (by omega) hp v₀)
  obtain ⟨w₀, hvw₀⟩ := Finset.card_pos.mp hdeg_pos
  have he₀ : s(v₀, w₀) ∈ G.edgeSet := G.mem_edgeSet.mpr ((G.mem_neighborFinset v₀ w₀).mp hvw₀)
  have hmaxwell := (hred.deleteEdges_singleton he₀).card_edgeSet_ge_of_inGeneralPosition
    (by omega) hp
  have heq : (G.deleteEdges {s(v₀, w₀)}).edgeFinset = G.edgeFinset.erase s(v₀, w₀) := by
    ext e; simp [SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  have hcard_del : Nat.card (G.deleteEdges {s(v₀, w₀)}).edgeSet + 1 = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, (G.deleteEdges {s(v₀, w₀)}).card_edgeSet, heq,
      Finset.card_erase_add_one (G.mem_edgeFinset.mpr he₀),
      Nat.card_eq_fintype_card, G.card_edgeSet]
  omega

end HendricksonNecessity
section PlanarWitnesses

/-- The complete $4$-vertex framework $(K_4, p)$ on the planar unit square
$p = ((0, 0), (1, 0), (1, 1), (0, 1))$ in $\mathbb{R}^2$ is redundantly infinitesimally rigid. -/
theorem isRedundantlyRigid_top_unitSquareConfig :
    IsRedundantlyRigid (⊤ : SimpleGraph (Fin 4)) unitSquareConfig := by
  rw [isRedundantlyRigid_iff_forall_sym2]
  refine ⟨isInfinitesimallyRigid_top_unitSquareConfig, fun e ↦ ?_⟩
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm (fun u hu ↦ ?_)
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
  rw [← isInfinitesimallyRigid_iff.mp isInfinitesimallyRigid_top_unitSquareConfig]
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu ⊢
  have hid :
      (⟪unitSquareConfig 0 - unitSquareConfig 1, u 0 - u 1⟫_ℝ +
       ⟪unitSquareConfig 1 - unitSquareConfig 2, u 1 - u 2⟫_ℝ +
       ⟪unitSquareConfig 2 - unitSquareConfig 3, u 2 - u 3⟫_ℝ +
       ⟪unitSquareConfig 3 - unitSquareConfig 0, u 3 - u 0⟫_ℝ) -
      (⟪unitSquareConfig 0 - unitSquareConfig 2, u 0 - u 2⟫_ℝ +
       ⟪unitSquareConfig 1 - unitSquareConfig 3, u 1 - u 3⟫_ℝ) = 0 := by
    simp only [unitSquareConfig_zero, unitSquareConfig_one, unitSquareConfig_two,
      unitSquareConfig_three, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hswap : ∀ x y : Fin 4,
      ⟪unitSquareConfig y - unitSquareConfig x, u y - u x⟫_ℝ =
      ⟪unitSquareConfig x - unitSquareConfig y, u x - u y⟫_ℝ := fun x y ↦ by
    rw [show unitSquareConfig y - unitSquareConfig x =
      -(unitSquareConfig x - unitSquareConfig y) by abel,
      show u y - u x = -(u x - u y) by abel, inner_neg_left, inner_neg_right, neg_neg]
  intro i j hij
  by_cases hsym : s(i, j) = e
  · subst hsym
    have hne : i ≠ j := hij
    have hnot : ∀ x y : Fin 4, x ≠ y → s(x, y) ≠ s(i, j) →
        ⟪unitSquareConfig x - unitSquareConfig y, u x - u y⟫_ℝ = 0 := fun x y hxy hns ↦
      hu x y (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hns⟩)
    fin_cases i <;> fin_cases j <;> (try exact (hne rfl).elim)
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hid hnot ⊢
      first
      | linarith [hnot 1 2 (by decide) (by decide), hnot 2 3 (by decide) (by decide),
          hnot 3 0 (by decide) (by decide), hnot 0 2 (by decide) (by decide),
          hnot 1 3 (by decide) (by decide), hswap 0 1]
      | linarith [hnot 0 1 (by decide) (by decide), hnot 2 3 (by decide) (by decide),
          hnot 3 0 (by decide) (by decide), hnot 0 2 (by decide) (by decide),
          hnot 1 3 (by decide) (by decide), hswap 1 2]
      | linarith [hnot 0 1 (by decide) (by decide), hnot 1 2 (by decide) (by decide),
          hnot 3 0 (by decide) (by decide), hnot 0 2 (by decide) (by decide),
          hnot 1 3 (by decide) (by decide), hswap 2 3]
      | linarith [hnot 0 1 (by decide) (by decide), hnot 1 2 (by decide) (by decide),
          hnot 2 3 (by decide) (by decide), hnot 0 2 (by decide) (by decide),
          hnot 1 3 (by decide) (by decide), hswap 3 0]
      | linarith [hnot 0 1 (by decide) (by decide), hnot 1 2 (by decide) (by decide),
          hnot 2 3 (by decide) (by decide), hnot 3 0 (by decide) (by decide),
          hnot 1 3 (by decide) (by decide), hswap 0 2]
      | linarith [hnot 0 1 (by decide) (by decide), hnot 1 2 (by decide) (by decide),
          hnot 2 3 (by decide) (by decide), hnot 3 0 (by decide) (by decide),
          hnot 0 2 (by decide) (by decide), hswap 1 3]
  · exact hu i j (SimpleGraph.deleteEdges_adj.mpr ⟨hij, hsym⟩)

/-- The planar diamond framework $(K_4 \setminus \{\{0, 2\}\}, p)$ on the unit square has $5 < 6$
edges and is therefore not redundantly infinitesimally rigid in $\mathbb{R}^2$. -/
theorem not_isRedundantlyRigid_planarDiamondGraph_unitSquareConfig :
    ¬ IsRedundantlyRigid planarDiamondGraph unitSquareConfig := fun hred ↦ by
  have hge := hred.card_edgeSet_ge (by decide : 1 ≤ 2) (by decide : 2 + 2 ≤ Fintype.card (Fin 4))
    inGeneralPosition_unitSquareConfig
  rw [Fintype.card_fin, natCard_edgeSet_planarDiamondGraph] at hge; omega

/-- Combined planar witness on `Fin 4` in general position in $\mathbb{R}^2$: $(K_4, p)$ is
globally rigid and redundantly infinitesimally rigid, whereas $(K_4 \setminus \{\{0, 2\}\}, p)$ is
infinitesimally rigid without being redundantly infinitesimally rigid or globally rigid. -/
theorem exists_isRedundantlyRigid_and_not_planar :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2),
      InGeneralPosition p ∧
      IsRedundantlyRigid (⊤ : SimpleGraph (Fin 4)) p ∧
      ∃ G : SimpleGraph (Fin 4),
        IsInfinitesimallyRigid G p ∧ ¬ IsRedundantlyRigid G p ∧ ¬ IsGloballyRigid G p :=
  ⟨unitSquareConfig, inGeneralPosition_unitSquareConfig, isRedundantlyRigid_top_unitSquareConfig,
    planarDiamondGraph, isInfinitesimallyRigid_planarDiamondGraph_unitSquareConfig,
    not_isRedundantlyRigid_planarDiamondGraph_unitSquareConfig,
    not_isGloballyRigid_planarDiamondGraph_unitSquareConfig⟩
end PlanarWitnesses

end EuclideanGeometry
