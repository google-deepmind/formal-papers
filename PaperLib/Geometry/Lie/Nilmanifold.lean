module

public import PaperLib.Dynamics.NilfactorGowers.MalcevBridge
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Topology.Covering.Quotient

import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Left-Coset Nilmanifolds, Endomorphism Differentials, and Mal'cev Coordinate Bijections

Theory (under standard Lean axioms) of left-coset nilmanifolds $N \backslash G$, quotient covering
projections and metrizable absolute-neighborhood-retract ($\mathrm{ANR}(\mathfrak{M})$) permanence,
lower central Lie filtrations and automatic-smoothness differentials of Lie-group homomorphisms,
inner-automorphism triviality on lower central quotients, block-triangular second-kind Mal'cev
coordinate calculus, nonsingular twisted-difference bijectivity
($\det(\mathrm{id} - \varphi_*) \neq 0 \implies x \mapsto \varphi(x) x^{-1}$ bijective), and
Euclidean and Heisenberg nilmanifold witnesses.

## Main declarations

- `LieGroup.Nilmanifold`, `LieGroup.Nilmanifold.mk`, `LieGroup.nilmanifoldHomeomorphQuotient`,
  `LieGroup.Nilmanifold.isOpenQuotientMap_mk`, `LieGroup.Nilmanifold.isQuotientCoveringMap_mk`,
  `LieGroup.Nilmanifold.isAbsoluteNeighborhoodRetractForMetrizable`
- `LieAlgebra.lowerCentralFiltration`, `LieGroup.differentialHom`, `LieGroup.differentialEnd`,
  `LieGroup.lieExp_differentialHom`, `LieGroup.differentialEnd_conj_sub_mem_lowerCentralFiltration`
- `LieGroup.malcevToExp_eq_add_mvPolynomial`, `LieGroup.expToMalcev_eq_add_mvPolynomial`,
  `LieGroup.endomorphismMalcevCoord`, `LieGroup.exists_mvPolynomial_endomorphismMalcevCoord_block`,
  `LieGroup.bijective_mul_inv_of_det_one_sub_ne_zero`
- `LieGroup.isAbsoluteNeighborhoodRetractForMetrizable_euclideanNilmanifold`,
  `LieGroup.isAbsoluteNeighborhoodRetractForMetrizable_heisenbergNilmanifold`

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

/-! ### 1. Lower Central Filtration of a Lie Algebra -/

namespace LieAlgebra

/-- Lower central filtration $\gamma_i(\mathfrak{g})$ of a Lie algebra $L$ over $R$:
$\gamma_0(L) = \top$, $\gamma_1(L) = \top$, and $\gamma_{i+1}(L) = [L, \gamma_i(L)]$ for $i \ge 1$,
matching `Group.lowerCentralFiltration`. -/
def lowerCentralFiltration (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    ℕ → LieIdeal R L
  | 0 => ⊤
  | i + 1 => LieModule.lowerCentralSeries R L L i

/-- Definitional unfolding of `LieAlgebra.lowerCentralFiltration`. -/
theorem lowerCentralFiltration_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    lowerCentralFiltration R L = fun n ↦ match n with
      | 0 => ⊤
      | i + 1 => LieModule.lowerCentralSeries R L L i := rfl

@[simp] theorem lowerCentralFiltration_zero (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : lowerCentralFiltration R L 0 = ⊤ := rfl

@[simp] theorem lowerCentralFiltration_one (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : lowerCentralFiltration R L 1 = ⊤ := rfl

@[simp] theorem lowerCentralFiltration_succ (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (i : ℕ) : lowerCentralFiltration R L (i + 1) = LieModule.lowerCentralSeries R L L i := rfl

/-- For $i \ge 1$, $\gamma_{i+1}(L) = [\top, \gamma_i(L)]$. -/
theorem lowerCentralFiltration_succ_of_pos {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : ℕ} (hi : 1 ≤ i) :
    lowerCentralFiltration R L (i + 1) =
      ⁅(⊤ : LieIdeal R L), lowerCentralFiltration R L i⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact LieModule.lowerCentralSeries_succ R L L k

private lemma lieLowerCentral_succ_le (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    ∀ i : ℕ, LieModule.lowerCentralSeries R L L (i + 1) ≤ LieModule.lowerCentralSeries R L L i
  | 0 => le_top
  | i + 1 => by
    intro x hx
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx ⊢
    refine Submodule.span_mono (fun _ hx' ↦ ?_) hx
    rcases hx' with ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, b, lieLowerCentral_succ_le R L i hb, h⟩

/-- `LieAlgebra.lowerCentralFiltration R L` is antitone in the filtration index. -/
theorem antitone_lowerCentralFiltration (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Antitone (lowerCentralFiltration R L) :=
  antitone_nat_of_succ_le fun
    | 0 => le_top
    | i + 1 => lieLowerCentral_succ_le R L i

/-- Every Lie-algebra homomorphism preserves `LieAlgebra.lowerCentralFiltration`. -/
theorem map_mem_lowerCentralFiltration {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (i : ℕ) {x : L₁} (hx : x ∈ lowerCentralFiltration R L₁ i) :
    f x ∈ lowerCentralFiltration R L₂ i := by
  rcases i with _ | k
  · trivial
  · induction k generalizing x with
    | zero => trivial
    | succ k ih =>
      rw [lowerCentralFiltration_succ, LieModule.lowerCentralSeries_succ] at hx ⊢
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx ⊢
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
      rintro _ ⟨a, -, b, hb, rfl⟩
      rw [f.map_lie]; exact Submodule.subset_span ⟨f a, trivial, f b, ih hb, rfl⟩

end LieAlgebra

/-! ### 2. Left-Coset Nilmanifolds, Quotient Coverings, and Metrizable ANRs -/

namespace LieGroup

section NilmanifoldTopology

/-- Left-coset space $N \backslash G$ modulo the left multiplication action of a subgroup
$N \le G$. When $G$ is a connected, simply connected nilpotent Lie group and $N$ is a uniform
lattice, `Nilmanifold N` is the compact nilmanifold with deck group $N$. -/
def Nilmanifold {G : Type*} [Group G] (N : Subgroup G) : Type _ :=
  Quotient (MulAction.orbitRel N G)

namespace Nilmanifold
section GroupOnly
variable {G : Type*} [Group G] (N : Subgroup G)

/-- Canonical projection $p_N \colon G \to N \backslash G$. -/
def mk : G → Nilmanifold N := Quotient.mk (MulAction.orbitRel N G)

instance instInhabited : Inhabited (Nilmanifold N) := ⟨mk N 1⟩

theorem mk_surjective : Function.Surjective (mk N) := Quotient.mk_surjective

@[simp] theorem mk_smul (γ : N) (x : G) : mk N (γ • x) = mk N x := Quotient.sound ⟨γ, rfl⟩

theorem mk_mul_mem {N : Subgroup G} {γ : G} (hγ : γ ∈ N) (x : G) : mk N (γ * x) = mk N x :=
  mk_smul N ⟨γ, hγ⟩ x

/-- Two group elements have the same image in $N \backslash G$ iff they lie in the same left
$N$-orbit $x = \gamma y$ ($\gamma \in N$). -/
theorem mk_eq_mk_iff {N : Subgroup G} {x y : G} :
    mk N x = mk N y ↔ ∃ γ ∈ N, x = γ * y := by
  change Quotient.mk (MulAction.orbitRel N G) x = Quotient.mk (MulAction.orbitRel N G) y ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨⟨γ, hγ⟩, h⟩ ↦ ⟨γ, hγ, h.symm⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h.symm⟩⟩

end GroupOnly

instance instTopologicalSpace {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) :
    TopologicalSpace (Nilmanifold N) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel N G)))

end Nilmanifold

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Group inversion $x \mapsto x^{-1}$ identifies the left-coset space `Nilmanifold N`
($N \backslash G$) homeomorphically with the right-action coset space `G ⧸ N`. -/
def nilmanifoldHomeomorphQuotient (N : Subgroup G) : Nilmanifold N ≃ₜ G ⧸ N where
  toFun := Quotient.lift (s := MulAction.orbitRel N G) (fun x : G ↦ (QuotientGroup.mk x⁻¹ : G ⧸ N))
    fun x y ⟨⟨γ, hγ⟩, hxy⟩ ↦ by
      rw [QuotientGroup.eq]
      have hx : γ * y = x := hxy
      have h : (x⁻¹)⁻¹ * y⁻¹ = γ := by rw [inv_inv, ← hx, mul_assoc, mul_inv_cancel, mul_one]
      exact h ▸ hγ
  invFun := Quotient.lift (s := QuotientGroup.leftRel N) (fun u : G ↦ Nilmanifold.mk N u⁻¹)
    fun u v huv ↦ Nilmanifold.mk_eq_mk_iff.mpr
      ⟨u⁻¹ * v, QuotientGroup.leftRel_apply.mp huv, by group⟩
  left_inv := Quotient.ind fun x ↦ congrArg (Nilmanifold.mk N) (inv_inv x)
  right_inv := Quotient.ind fun u ↦ congrArg QuotientGroup.mk (inv_inv u)
  continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_inv) _
  continuous_invFun := Continuous.quotient_lift (continuous_quot_mk.comp continuous_inv) _

theorem nilmanifoldHomeomorphQuotient_mk (N : Subgroup G) (x : G) :
    nilmanifoldHomeomorphQuotient N (Nilmanifold.mk N x) = (QuotientGroup.mk x⁻¹ : G ⧸ N) := rfl

theorem nilmanifoldHomeomorphQuotient_symm_mk (N : Subgroup G) (u : G) :
    (nilmanifoldHomeomorphQuotient N).symm (QuotientGroup.mk u : G ⧸ N) = Nilmanifold.mk N u⁻¹ :=
  rfl

namespace Nilmanifold

omit [IsTopologicalGroup G] in
/-- The canonical projection `Nilmanifold.mk N : G → Nilmanifold N` is a quotient map. -/
theorem isQuotientMap_mk (N : Subgroup G) : IsQuotientMap (mk N) :=
  isQuotientMap_quotient_mk'

/-- The canonical projection `Nilmanifold.mk N : G → Nilmanifold N` is an open quotient map. -/
theorem isOpenQuotientMap_mk (N : Subgroup G) : IsOpenQuotientMap (mk N) := by
  have hfac : mk N =
      (nilmanifoldHomeomorphQuotient N).symm ∘ QuotientGroup.mk (s := N) ∘ Homeomorph.inv G :=
    funext fun x ↦ congrArg (mk N) (inv_inv x).symm
  rw [hfac]
  exact (nilmanifoldHomeomorphQuotient N).symm.isOpenQuotientMap.comp
    (QuotientGroup.isOpenQuotientMap_mk.comp (Homeomorph.inv G).isOpenQuotientMap)

/-- When $N$ is discrete, `Nilmanifold.mk N : G → Nilmanifold N` is a regular quotient covering map
with deck group $N$. -/
theorem isQuotientCoveringMap_mk (N : Subgroup G) [DiscreteTopology N] :
    IsQuotientCoveringMap (mk N) N := by
  refine (isQuotientMap_mk N).isQuotientCoveringMap_of_subgroup N
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance) fun {x y} ↦ ?_
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨γ, hγ, hxy⟩ ↦ ?_, fun hyx ↦ ⟨(y * x⁻¹)⁻¹, inv_mem hyx, by group⟩⟩
  exact (show y * x⁻¹ = γ⁻¹ by rw [hxy]; group) ▸ inv_mem hγ

/-- When $N$ is discrete, `Nilmanifold.mk N` is a covering map. -/
theorem isCoveringMap_mk (N : Subgroup G) [DiscreteTopology N] : IsCoveringMap (mk N) :=
  (isQuotientCoveringMap_mk N).isCoveringMap

/-- When $N$ is discrete, `Nilmanifold.mk N` is a local homeomorphism. -/
theorem isLocalHomeomorph_mk (N : Subgroup G) [DiscreteTopology N] : IsLocalHomeomorph (mk N) :=
  (isQuotientCoveringMap_mk N).isLocalHomeomorph

/-- If $N$ is closed in $G$, then `Nilmanifold N` is Hausdorff. -/
theorem t2Space_of_isClosed {N : Subgroup G} (hN : IsClosed (N : Set G)) :
    T2Space (Nilmanifold N) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective N p; obtain ⟨y, rfl⟩ := mk_surjective N q
  have hnot : x * y⁻¹ ∉ (N : Set G) := fun h ↦
    hpq (mk_eq_mk_iff.mpr ⟨x * y⁻¹, h, (inv_mul_cancel_right x y).symm⟩)
  have hop : IsOpen ((fun z : G × G ↦ z.1 * z.2⁻¹) ⁻¹' (N : Set G)ᶜ) :=
    hN.isOpen_compl.preimage (continuous_fst.mul continuous_snd.inv)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hop x y hnot
  refine ⟨mk N '' U, mk N '' V, (isOpenQuotientMap_mk N).isOpenMap U hU,
    (isOpenQuotientMap_mk N).isOpenMap V hV, ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
  obtain ⟨γ, hγ, rfl⟩ := mk_eq_mk_iff.mp huv.symm
  exact hUV (Set.mk_mem_prod hu hv) (by simpa [mul_assoc] using hγ)

/-- When $G$ is Hausdorff and $N$ is discrete (in particular when
`[(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N)]`),
`Nilmanifold N` is Hausdorff. -/
instance instT2SpaceOfDiscrete (N : Subgroup G) [T2Space G] [DiscreteTopology N] :
    T2Space (Nilmanifold N) :=
  t2Space_of_isClosed Subgroup.isClosed_of_discreteTopology

/-- When $G$ is Hausdorff and $N$ is a uniform lattice, `Nilmanifold N` is compact. -/
instance instCompactSpaceOfIsUniformLattice (N : Subgroup G) [T2Space G]
  [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N)] :
    CompactSpace (Nilmanifold N) := by
  have
    : CompactSpace
    (G ⧸
    N) :=
    (_root_.Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient N).2
  exact (nilmanifoldHomeomorphQuotient N).symm.compactSpace

/-- When $G$ is second countable, `Nilmanifold N` is second countable. -/
instance instSecondCountableTopology (N : Subgroup G) [SecondCountableTopology G] :
    SecondCountableTopology (Nilmanifold N) :=
  (isOpenQuotientMap_mk N).secondCountableTopology

/-- When $G$ is Hausdorff and second countable and $N$ is a uniform lattice, `Nilmanifold N` is
metrizable. -/
instance instMetrizableSpaceOfIsUniformLattice (N : Subgroup G) [T2Space G]
    [SecondCountableTopology G] [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N)] :
      MetrizableSpace (Nilmanifold N) :=
  metrizableSpace_of_t3_secondCountable (Nilmanifold N)

/-- When $G$ is locally compact, Hausdorff, and second countable and $N$ is discrete,
`Nilmanifold N` is metrizable. -/
theorem metrizableSpace_of_locallyCompactSpace (N : Subgroup G) [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [DiscreteTopology N] : MetrizableSpace (Nilmanifold N) := by
  have : LocallyCompactSpace (Nilmanifold N) := (isOpenQuotientMap_mk N).locallyCompactSpace
  exact metrizableSpace_of_t3_secondCountable (Nilmanifold N)

end Nilmanifold

/-- Any topological space homeomorphic to $\mathbb{R}^d$ (`Fin d → ℝ`) is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_homeomorph_pi {X : Type*}
    [TopologicalSpace X] {d : ℕ} (e : X ≃ₜ (Fin d → ℝ)) :
    IsAbsoluteNeighborhoodRetractForMetrizable X :=
  ((isAbsoluteNeighborhoodRetractForMetrizable_of_convex
    (convex_univ : Convex ℝ (Set.univ : Set (Fin d → ℝ)))).of_homeomorph
    (Homeomorph.Set.univ (Fin d → ℝ))).of_homeomorph e.symm

/-- Every Hausdorff second-countable space charted on $\mathbb{R}^d$ is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_chartedSpace (d : ℕ) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :
    IsAbsoluteNeighborhoodRetractForMetrizable M := by
  have : LocallyCompactSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) M
  have : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  have hanr_model : IsAbsoluteNeighborhoodRetractForMetrizable (EuclideanSpace ℝ (Fin d)) :=
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex
      (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))).of_homeomorph
      (Homeomorph.Set.univ _)
  refine isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen.mpr fun x ↦ ?_
  let c := chartAt (EuclideanSpace ℝ (Fin d)) x
  exact ⟨c.source, c.open_source, mem_chart_source _ x,
    (c.open_target.isAbsoluteNeighborhoodRetractForMetrizable hanr_model).of_homeomorph
      c.toHomeomorphSourceTarget.symm⟩

namespace Nilmanifold

/-- If $G \simeq \mathbb{R}^d$ and $N \le G$ is discrete, then `Nilmanifold N` is a metrizable
ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_homeomorph_pi {d : ℕ} (N : Subgroup G)
    [DiscreteTopology N] (e : G ≃ₜ (Fin d → ℝ)) :
    IsAbsoluteNeighborhoodRetractForMetrizable (Nilmanifold N) := by
  have : T2Space G := e.symm.t2Space
  have : LocallyCompactSpace G := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.isInducing.secondCountableTopology
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  have : MetrizableSpace (Nilmanifold N) := metrizableSpace_of_locallyCompactSpace N
  exact ((isCoveringMap_mk N).isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective
    (mk_surjective N)).mp (LieGroup.isAbsoluteNeighborhoodRetractForMetrizable_of_homeomorph_pi e)

/-- If $G$ is Hausdorff, second countable, and charted on $\mathbb{R}^d$, and $N \le G$ is
discrete, then `Nilmanifold N` is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable (d : ℕ) (N : Subgroup G) [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [DiscreteTopology N] :
    IsAbsoluteNeighborhoodRetractForMetrizable (Nilmanifold N) := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  have : MetrizableSpace (Nilmanifold N) := metrizableSpace_of_locallyCompactSpace N
  exact ((isCoveringMap_mk N).isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective
    (mk_surjective N)).mp (isAbsoluteNeighborhoodRetractForMetrizable_of_chartedSpace d)

end Nilmanifold
end TopologicalGroup
end NilmanifoldTopology

/-! ### 3. Smooth Endomorphism Differentials and Inner Automorphisms -/

section DifferentialFunctor

/-- Automatic smoothness wrapper: every continuous group homomorphism between finite-dimensional
smooth real Lie groups is smooth (`C^∞`). -/
theorem contMDiff_of_continuous_hom {d₁ d₂ : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁]
    [LieGroup (𝓡 d₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂]
    [LieGroup (𝓡 d₂) ∞ G₂]
    (φ : G₁ →* G₂) (hφ : Continuous φ) :
    ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ φ :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom φ hφ

/-- Lie-algebra homomorphism $\varphi_* \colon \mathfrak{g}_1 \to \mathfrak{g}_2$ on left-invariant
derivations induced by a continuous Lie-group homomorphism $\varphi \colon G_1 \to G_2$. -/
noncomputable def differentialHom {d₁ d₂ : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁]
    [LieGroup (𝓡 d₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂]
    [LieGroup (𝓡 d₂) ∞ G₂]
    (φ : G₁ →* G₂) (hφ : Continuous φ) :
    LeftInvariantDerivation (𝓡 d₁) G₁ →ₗ⁅ℝ⁆ LeftInvariantDerivation (𝓡 d₂) G₂ :=
  lieMap (ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 d₁) (𝓡 d₂) ⟨φ, hφ⟩)

/-- Lie-algebra endomorphism $\varphi_* \colon \mathfrak{g} \to \mathfrak{g}$ induced by a
continuous endomorphism $\varphi \colon G \to G$. -/
noncomputable def differentialEnd {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G]
    (φ : G →* G) (hφ : Continuous φ) :
    LeftInvariantDerivation (𝓡 d) G →ₗ⁅ℝ⁆ LeftInvariantDerivation (𝓡 d) G :=
  differentialHom φ hφ

/-- Naturality of the Lie-group exponential with respect to `differentialHom`. -/
@[simp] theorem lieExp_differentialHom {d₁ d₂ : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁]
    [LieGroup (𝓡 d₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂]
    [LieGroup (𝓡 d₂) ∞ G₂]
    (φ : G₁ →* G₂) (hφ : Continuous φ) (v : LeftInvariantDerivation (𝓡 d₁) G₁) :
    lieExp (I := 𝓡 d₂) (differentialHom φ hφ v) = φ (lieExp (I := 𝓡 d₁) v) := by
  rw [differentialHom, ← map_lieExp, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]; rfl

/-- Naturality of the Lie-group exponential with respect to `differentialEnd`. -/
@[simp] theorem lieExp_differentialEnd {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G]
    (φ : G →* G) (hφ : Continuous φ) (v : LeftInvariantDerivation (𝓡 d) G) :
    lieExp (I := 𝓡 d) (differentialEnd φ hφ v) = φ (lieExp (I := 𝓡 d) v) :=
  lieExp_differentialHom φ hφ v

@[simp] theorem differentialHom_id {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (h : Continuous (MonoidHom.id G)) :
    differentialHom (d₁ := d) (d₂ := d) (MonoidHom.id G) h = LieHom.id := by
  have heq : ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 d) (𝓡 d) ⟨MonoidHom.id G, h⟩ =
      ContMDiffMonoidMorphism.id (I := 𝓡 d) (G := G) :=
    DFunLike.coe_injective (by ext x; simp)
  rw [differentialHom, heq, lieMap_id]; rfl

@[simp] theorem differentialEnd_id {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (h : Continuous (MonoidHom.id G)) :
    differentialEnd (d := d) (MonoidHom.id G) h = LieHom.id :=
  differentialHom_id h

theorem differentialHom_comp {d₁ d₂ d₃ : ℕ} {G₁ G₂ G₃ : Type*}
    [Group G₁] [TopologicalSpace G₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁]
    [LieGroup (𝓡 d₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂]
    [LieGroup (𝓡 d₂) ∞ G₂]
    [Group G₃] [TopologicalSpace G₃] [ChartedSpace (EuclideanSpace ℝ (Fin d₃)) G₃]
    [LieGroup (𝓡 d₃) ∞ G₃]
    (φ : G₁ →* G₂) (hφ : Continuous φ) (ψ : G₂ →* G₃) (hψ : Continuous ψ)
    (hψφ : Continuous (ψ.comp φ)) :
    differentialHom (d₁ := d₁) (d₂ := d₃) (ψ.comp φ) hψφ =
      (differentialHom (d₁ := d₂) (d₂ := d₃) ψ hψ).comp
        (differentialHom (d₁ := d₁) (d₂ := d₂) φ hφ) := by
  have heq : ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 d₁) (𝓡 d₃) ⟨ψ.comp φ, hψφ⟩ =
      (ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 d₂) (𝓡 d₃) ⟨ψ, hψ⟩).comp
        (ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 d₁) (𝓡 d₂) ⟨φ, hφ⟩) :=
    DFunLike.coe_injective (by ext x; simp)
  rw [differentialHom, heq, lieMap_comp]; rfl

theorem differentialEnd_comp {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G]
    (φ : G →* G) (hφ : Continuous φ) (ψ : G →* G) (hψ : Continuous ψ)
    (hψφ : Continuous (ψ.comp φ)) :
    differentialEnd (d := d) (ψ.comp φ) hψφ =
      (differentialEnd (d := d) ψ hψ).comp (differentialEnd (d := d) φ hφ) :=
  differentialHom_comp φ hφ ψ hψ hψφ

/-- `differentialHom φ hφ` maps $\gamma_i(\mathfrak{g}_1)$ into $\gamma_i(\mathfrak{g}_2)$ for
every $i \in \mathbb{N}$. -/
theorem differentialHom_mem_lowerCentralFiltration {d₁ d₂ : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁]
    [LieGroup (𝓡 d₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂]
    [LieGroup (𝓡 d₂) ∞ G₂]
    (φ : G₁ →* G₂) (hφ : Continuous φ) (i : ℕ)
    {v : LeftInvariantDerivation (𝓡 d₁) G₁}
    (hv : v ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d₁) G₁) i) :
    differentialHom φ hφ v ∈
      LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d₂) G₂) i :=
  LieAlgebra.map_mem_lowerCentralFiltration (differentialHom φ hφ) i hv

theorem differentialEnd_mem_lowerCentralFiltration {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G]
    (φ : G →* G) (hφ : Continuous φ) (i : ℕ)
    {v : LeftInvariantDerivation (𝓡 d) G}
    (hv : v ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i) :
    differentialEnd φ hφ v ∈
      LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i :=
  differentialHom_mem_lowerCentralFiltration φ hφ i hv

/-- For conjugation `MulAut.conj g` ($x \mapsto g x g^{-1}$), `differentialEnd` agrees with the
Lie-group adjoint `TauCeti.Lie.Ad g`. -/
theorem differentialEnd_conj_eq_Ad {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (g : G)
    (hconj : Continuous ((MulAut.conj g).toMonoidHom : G → G)) :
    differentialEnd (MulAut.conj g).toMonoidHom hconj = (TauCeti.Lie.Ad (I := 𝓡 d) g).toLieHom := by
  let _ : LieGroup (𝓡 d) (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup (𝓡 d) 1 G := LieGroup.of_le (I := 𝓡 d) (G := G) (m := 1) (n := ∞) (by simp)
  let h1 := ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G)
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra h1
  refine LieHom.ext fun D ↦ e.injective ?_
  change e (differentialEnd (MulAut.conj g).toMonoidHom hconj D) =
    e ((TauCeti.Lie.Ad (I := 𝓡 d) g).toLieHom D)
  have hL : e (differentialEnd (MulAut.conj g).toMonoidHom hconj D) =
      mfderiv (𝓡 d) (𝓡 d) (ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 d) (𝓡 d)
        ⟨(MulAut.conj g).toMonoidHom, hconj⟩) 1 (e D) :=
    leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap _ D
  have hR : e ((TauCeti.Lie.Ad (I := 𝓡 d) g).toLieHom D) =
      TauCeti.Lie.tangentAd (I := 𝓡 d) g (e D) :=
    TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g D
  rw [hL, hR, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, TauCeti.Lie.tangentAd_apply,
    TauCeti.Lie.adjointContinuousLinearMap_apply]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L (e D))
    (mfderiv_congr (I := 𝓡 d) (I' := 𝓡 d)
      (funext fun x ↦ by simp [TauCeti.Lie.conjDiffeomorph_apply]))

/-- **Inner-automorphism triviality on lower central quotients**: in any connected Hausdorff smooth
real Lie group $G$, conjugation by $g \in G$ induces the identity on
$\gamma_i(\mathfrak{g}) / \gamma_{i+1}(\mathfrak{g})$ for every $i \in \mathbb{N}$. -/
theorem differentialEnd_conj_sub_mem_lowerCentralFiltration {d : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] (g : G)
    (hconj : Continuous ((MulAut.conj g).toMonoidHom : G → G)) (i : ℕ)
    {Y : LeftInvariantDerivation (𝓡 d) G}
    (hY : Y ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i) :
    differentialEnd (MulAut.conj g).toMonoidHom hconj Y - Y ∈
      LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (i + 1) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : NormedAlgebra ℚ ℝ := TauCeti.normedAlgebraRatOfReal
  rw [differentialEnd_conj_eq_Ad g hconj]
  change TauCeti.Lie.Ad (I := 𝓡 d) g Y - Y ∈ _
  rcases i with _ | k
  · trivial
  · let F := fun m ↦ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) m
    let H : Subgroup G :=
      { carrier := {x : G | ∀ m : ℕ, ∀ Z ∈ F (m + 1),
          TauCeti.Lie.Ad (I := 𝓡 d) x Z - Z ∈ F (m + 2)}
        one_mem' := fun _ _ _ ↦ by simp
        mul_mem' := fun {x y} hx hy m Z hZ ↦ by
          have h1 := LieAlgebra.map_mem_lowerCentralFiltration
            (TauCeti.Lie.Ad (I := 𝓡 d) x).toLieHom (m + 2) (hy m Z hZ)
          have h2 := hx m Z hZ
          have hdecomp : TauCeti.Lie.Ad (I := 𝓡 d) (x * y) Z - Z =
              TauCeti.Lie.Ad (I := 𝓡 d) x (TauCeti.Lie.Ad (I := 𝓡 d) y Z - Z) +
                (TauCeti.Lie.Ad (I := 𝓡 d) x Z - Z) := by
            rw [map_mul, map_sub]; change (TauCeti.Lie.Ad (I := 𝓡 d) x)
              (TauCeti.Lie.Ad (I := 𝓡 d) y Z) - Z = _; abel
          exact hdecomp ▸ add_mem h1 h2
        inv_mem' := fun {x} hx m Z hZ ↦ by
          let W := TauCeti.Lie.Ad (I := 𝓡 d) x⁻¹ Z
          have hWZ := LieAlgebra.map_mem_lowerCentralFiltration
            (TauCeti.Lie.Ad (I := 𝓡 d) x⁻¹).toLieHom (m + 1) hZ
          have hxW := hx m W hWZ
          have hAdW : TauCeti.Lie.Ad (I := 𝓡 d) x W = Z := by
            dsimp only [W]
            change (TauCeti.Lie.Ad (I := 𝓡 d) x * TauCeti.Lie.Ad (I := 𝓡 d) x⁻¹) Z = Z
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hAdW] at hxW
          simpa only [W, neg_sub] using neg_mem hxW }
    have hexp_mem : Set.range (lieExp (I := 𝓡 d) (G := G)) ⊆ H := by
      rintro _ ⟨X, rfl⟩ m Z hZ
      rw [LeftInvariantDerivation.Ad_lieExp_apply]
      let A := LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) X)
      have hpow : ∀ n : ℕ, 1 ≤ n → (A ^ n) Z ∈ F (m + 2) := by
        intro n hn; obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
        induction l with
        | zero =>
          rw [zero_add, pow_one]; change ⁅X, Z⁆ ∈ F (m + 2)
          rw [show F (m + 2) = ⁅(⊤ : LieIdeal ℝ _), F (m + 1)⁆ from
            LieAlgebra.lowerCentralFiltration_succ_of_pos (Nat.succ_pos m)]
          exact LieSubmodule.lie_mem_lie trivial hZ
        | succ l ihl =>
          rw [Nat.succ_add, pow_succ']; change ⁅X, (A ^ (l + 1)) Z⁆ ∈ F (m + 2)
          refine LieAlgebra.antitone_lowerCentralFiltration _ _ (Nat.le_succ (m + 2)) ?_
          rw [LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega)]
          exact LieSubmodule.lie_mem_lie trivial (ihl (Nat.succ_pos l))
      have hclosed : IsClosed ((F (m + 2)).toSubmodule : Set (LeftInvariantDerivation (𝓡 d) G)) :=
        Submodule.isClosed_of_finiteDimensional _
      have hhasSum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (A ^ n)) Z)
          (NormedSpace.exp A Z) :=
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
          (ContinuousLinearMap.apply ℝ (LeftInvariantDerivation (𝓡 d) G) Z)
      have htail : Tendsto
          (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), ((n.factorial : ℝ)⁻¹ • (A ^ n)) Z) - Z)
          atTop (𝓝 (NormedSpace.exp A Z - Z)) :=
        (hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
      refine hclosed.mem_of_tendsto htail (Eventually.of_forall fun N ↦ ?_)
      have hsplit : (∑ n ∈ Finset.range (N + 1), ((n.factorial : ℝ)⁻¹ • (A ^ n)) Z) - Z =
          ∑ n ∈ Finset.Ico 1 (N + 1), (n.factorial : ℝ)⁻¹ • ((A ^ n) Z) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]; simp
      rw [hsplit]
      exact Submodule.sum_mem _ fun n hn ↦
        Submodule.smul_mem _ _ (hpow n (Finset.mem_Ico.mp hn).1)
    have htop : H = ⊤ := eq_top_iff.mpr <|
      TauCeti.closure_range_lieExp_eq_top (I := 𝓡 d) (G := G) ▸ (Subgroup.closure_le H).mpr hexp_mem
    exact (htop ▸ Subgroup.mem_top g : g ∈ H) k Y hY

end DifferentialFunctor

/-! ### 4. Block-Triangular Mal'cev Coordinate Calculus and Nonsingular Difference Bijectivity -/

section MalcevCoordinateCalculus

/-- Truncation of a coordinate tuple `x : Fin d → A` to indices strictly below `p : ℕ`. -/
def truncBefore {d : ℕ} {A : Type*} [Zero A] (p : ℕ) (x : Fin d → A) : Fin d → A :=
  fun a ↦ if a.val < p then x a else 0

@[simp] theorem truncBefore_apply_of_lt {d : ℕ} {A : Type*} [Zero A] {p : ℕ} {a : Fin d}
    (ha : a.val < p) (x : Fin d → A) : truncBefore p x a = x a := by simp [truncBefore, ha]

@[simp] theorem truncBefore_apply_of_le {d : ℕ} {A : Type*} [Zero A] {p : ℕ} {a : Fin d}
    (ha : p ≤ a.val) (x : Fin d → A) : truncBefore p x a = 0 := by simp [truncBefore, not_lt.mpr ha]

@[simp] theorem truncBefore_idem {d : ℕ} {A : Type*} [Zero A] (p : ℕ) (x : Fin d → A) :
    truncBefore p (truncBefore p x) = truncBefore p x := by
  ext a; by_cases ha : a.val < p <;> simp [truncBefore, ha]

/-- Coordinate characterization of `QuotientGroup.malcevTailSpan X j`. -/
theorem mem_malcevTailSpan_iff_repr {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [ContMDiffMul (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (j : ℕ) (v : LeftInvariantDerivation (𝓡 d) G) :
    v ∈ QuotientGroup.malcevTailSpan X j ↔ ∀ r : Fin d, r.val < j → X.repr v r = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [QuotientGroup.malcevTailSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy r hr ↦ by rw [map_add, add_apply, hx r hr, hy r hr, add_zero])
      (fun c x _ hx r hr ↦ by rw [map_smul, smul_apply, hx r hr, smul_zero]) hv
    rintro _ ⟨r', hr', rfl⟩ r hr
    simp [X.repr_self, show r' ≠ r from fun h ↦ by subst h; omega]
  · rw [← X.sum_repr v]; refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : j ≤ r.val
    · exact Submodule.smul_mem _ _ (QuotientGroup.basis_mem_malcevTailSpan X hr)
    · rw [hv r (not_le.mp hr), zero_smul]; exact Submodule.zero_mem _

/-- **Strictly lower-triangular polynomial conversion (`malcevToExp`)**: for each coordinate `r`,
`malcevToExp c t r = t r + MvPolynomial.eval (truncFin r t) (R r)`. -/
theorem malcevToExp_eq_add_mvPolynomial {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) :
    ∃ R : Fin d → MvPolynomial (Fin d) ℝ, ∀ (t : Fin d → ℝ) (r : Fin d),
      QuotientGroup.malcevToExp c t r =
        t r + MvPolynomial.eval (QuotientGroup.truncFin r t) (R r) := by
  refine ⟨fun r ↦ QuotientGroup.malcevToExp c
      (QuotientGroup.truncFin r (fun a : Fin d ↦ MvPolynomial.X a)) r, fun t r ↦ ?_⟩
  rw [QuotientGroup.malcevToExp_eq_add_rem hstrict t r]; congr 1
  let ev : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ :=
    { toRingHom := MvPolynomial.eval (QuotientGroup.truncFin r t), commutes' := fun _ ↦ by simp }
  have hmap := QuotientGroup.map_malcevToExp ev hstrict
    (QuotientGroup.truncFin r (fun a : Fin d ↦ MvPolynomial.X a)) r
  have hcomp : (ev ∘ QuotientGroup.truncFin r
      (fun a : Fin d ↦ (MvPolynomial.X a : MvPolynomial (Fin d) ℝ))) =
      QuotientGroup.truncFin r t := by
    ext a; by_cases ha : a.val < r.val
    · simp [ev, QuotientGroup.truncFin_apply_of_lt ha]
    · simp [ev, QuotientGroup.truncFin_apply_of_le (not_lt.mp ha)]
  rw [hcomp] at hmap; exact hmap.symm

/-- **Strictly lower-triangular polynomial conversion (`expToMalcev`)**: for each coordinate `r`,
`expToMalcev c x r = x r + MvPolynomial.eval (truncFin r x) (S r)`. -/
theorem expToMalcev_eq_add_mvPolynomial {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) :
    ∃ S : Fin d → MvPolynomial (Fin d) ℝ, ∀ (x : Fin d → ℝ) (r : Fin d),
      QuotientGroup.expToMalcev c x r =
        x r + MvPolynomial.eval (QuotientGroup.truncFin r x) (S r) := by
  refine ⟨fun r ↦ QuotientGroup.expToMalcev c
      (QuotientGroup.truncFin r (fun a : Fin d ↦ MvPolynomial.X a)) r, fun x r ↦ ?_⟩
  rw [QuotientGroup.expToMalcev_eq_add_rem c x r]; congr 1
  let ev : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ :=
    { toRingHom := MvPolynomial.eval (QuotientGroup.truncFin r x), commutes' := fun _ ↦ by simp }
  have hmap := QuotientGroup.map_expToMalcev ev hstrict
    (QuotientGroup.truncFin r (fun a : Fin d ↦ MvPolynomial.X a)) r
  have hcomp : (ev ∘ QuotientGroup.truncFin r
      (fun a : Fin d ↦ (MvPolynomial.X a : MvPolynomial (Fin d) ℝ))) =
      QuotientGroup.truncFin r x := by
    ext a; by_cases ha : a.val < r.val
    · simp [ev, QuotientGroup.truncFin_apply_of_lt ha]
    · simp [ev, QuotientGroup.truncFin_apply_of_le (not_lt.mp ha)]
  rw [hcomp] at hmap; exact hmap.symm

private lemma finsupp_sum_apply {ι α R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → α →₀ R) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma structConst_eq_zero_of_block {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    {k p q : ℕ} (hk : 1 ≤ k)
    (hp : (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) k).toSubmodule =
      QuotientGroup.malcevTailSpan X p)
    (hq : (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) (k + 1)).toSubmodule =
      QuotientGroup.malcevTailSpan X q)
    {a b r : Fin d} (hab : p ≤ max a.val b.val) (hr : r.val < q) :
    QuotientGroup.malcevStructConst X a b r = 0 := by
  have hmem_next : ⁅X a, X b⁆ ∈
      LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (k + 1) := by
    rw [LieAlgebra.lowerCentralFiltration_succ_of_pos hk]
    rcases max_choice a.val b.val with hmax | hmax
    · have ha : X a ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) k := by
        rw [← LieSubmodule.mem_toSubmodule, hp]
        exact QuotientGroup.basis_mem_malcevTailSpan X (hmax ▸ hab)
      rw [← lie_skew (X a) (X b)]; exact neg_mem (LieSubmodule.lie_mem_lie trivial ha)
    · have hb : X b ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) k := by
        rw [← LieSubmodule.mem_toSubmodule, hp]
        exact QuotientGroup.basis_mem_malcevTailSpan X (hmax ▸ hab)
      exact LieSubmodule.lie_mem_lie trivial hb
  have htail : ⁅X a, X b⁆ ∈ QuotientGroup.malcevTailSpan X q := by
    rwa [← hq, LieSubmodule.mem_toSubmodule]
  exact (mem_malcevTailSpan_iff_repr X q ⁅X a, X b⁆).mp htail r hr

private lemma bchCoord_eq_add_block_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) {p q : ℕ} (hpq : p ≤ q)
    (hblock : ∀ a b r : Fin d, p ≤ max a.val b.val → r.val < q → c a b r = 0)
    (x y : Fin d → A) {r : Fin d} (hpr : p ≤ r.val) (hrq : r.val < q) :
    QuotientGroup.bchCoord c x y r =
      x r + y r + QuotientGroup.bchCoord c (truncBefore p x) (truncBefore p y) r := by
  have had_lt : ∀ (U V : Fin d → Polynomial A) {s : Fin d}, s.val < q →
      QuotientGroup.adPoly c U V s =
        QuotientGroup.adPoly c (truncBefore p U) (truncBefore p V) s := by
    intro U V s hs; simp only [QuotientGroup.adPoly_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : p ≤ max a.val b.val
    · simp [hblock a b s hab hs]
    · rw [truncBefore_apply_of_lt (lt_of_le_of_lt (le_max_left a.val b.val) (not_le.mp hab)),
        truncBefore_apply_of_lt (lt_of_le_of_lt (le_max_right a.val b.val) (not_le.mp hab))]
  have hiter_lt : ∀ {m : ℕ}, 1 ≤ m → ∀ (U V : Fin d → Polynomial A) {s : Fin d}, s.val < q →
      QuotientGroup.iterAdPoly c U m V s =
        QuotientGroup.iterAdPoly c (truncBefore p U) m (truncBefore p V) s := by
    intro m hm; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction n with
    | zero =>
      intro U V s hs
      simpa only [zero_add, QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_zero] using
        had_lt U V hs
    | succ n ih =>
      intro U V s hs
      conv_lhs => rw [QuotientGroup.iterAdPoly_succ]
      conv_rhs => rw [QuotientGroup.iterAdPoly_succ]
      rw [had_lt U _ hs,
        had_lt (truncBefore p U)
          (QuotientGroup.iterAdPoly c (truncBefore p U) (n + 1) (truncBefore p V)) hs,
        truncBefore_idem]
      refine congrArg (fun W ↦ QuotientGroup.adPoly c (truncBefore p U) W s) (funext fun b ↦ ?_)
      by_cases hb : b.val < p
      · rw [truncBefore_apply_of_lt hb, truncBefore_apply_of_lt hb]
        exact ih (Nat.succ_pos n) U V (lt_of_lt_of_le hb hpq)
      · rw [truncBefore_apply_of_le (not_lt.mp hb), truncBefore_apply_of_le (not_lt.mp hb)]
  have htrunc_eq : ∀ {m : ℕ}, p ≤ m →
      truncBefore p (QuotientGroup.bchPolyAux c x y m) =
        truncBefore p (QuotientGroup.bchPolyAux c (truncBefore p x) (truncBefore p y) m) := by
    intro m hpm; induction m with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0; exact funext fun a ↦ by simp [truncBefore]
    | succ m ih =>
      rcases eq_or_lt_of_le hpm with hmeq | hmlt
      · subst hmeq; refine funext fun a ↦ ?_
        by_cases ha : a.val < m + 1
        · rw [truncBefore_apply_of_lt ha, truncBefore_apply_of_lt ha]
          have hxy := QuotientGroup.bchPolyAux_congr_lt hstrict (c := c) (m := m + 1)
            (x₁ := x) (x₂ := truncBefore (m + 1) x) (y₁ := y) (y₂ := truncBefore (m + 1) y)
            fun b hb ↦ ⟨(truncBefore_apply_of_lt hb x).symm, (truncBefore_apply_of_lt hb y).symm⟩
          exact congrFun hxy a
        · simp [truncBefore_apply_of_le (not_lt.mp ha)]
      · have hpm' : p ≤ m := Nat.lt_succ_iff.mp hmlt
        refine funext fun a ↦ ?_
        by_cases ha : a.val < p
        · have ham : a.val < m := lt_of_lt_of_le ha hpm'
          rw [truncBefore_apply_of_lt ha, truncBefore_apply_of_lt ha]
          simp only [QuotientGroup.bchPolyAux_succ, ham, ↓reduceIte]
          simpa only [truncBefore_apply_of_lt ha] using congrFun (ih hpm') a
        · simp [truncBefore_apply_of_le (not_lt.mp ha)]
  have hder_trunc : ∀ (U : Fin d → Polynomial A),
      truncBefore p (fun j ↦ (U j).derivative) =
        fun j ↦ ((truncBefore p U) j).derivative :=
    fun U ↦ funext fun j ↦ by by_cases hj : j.val < p <;> simp [truncBefore, hj]
  rw [QuotientGroup.bchCoord_def, QuotientGroup.bchCoord_def,
    QuotientGroup.bchPoly_eq_bchPolyAux, QuotientGroup.bchPoly_eq_bchPolyAux,
    QuotientGroup.bchPolyAux_succ, QuotientGroup.bchPolyAux_succ]
  simp only [lt_self_iff_false, ↓reduceIte,
    truncBefore_apply_of_le hpr, map_zero, zero_add, zero_sub]
  have hsum_eq : (∑ m ∈ Finset.Ico 1 d,
      Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))) *
        QuotientGroup.iterAdPoly c (QuotientGroup.bchPolyAux c x y r.val) m
          (fun j ↦ (QuotientGroup.bchPolyAux c x y r.val j).derivative) r) =
      ∑ m ∈ Finset.Ico 1 d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))) *
          QuotientGroup.iterAdPoly c
            (QuotientGroup.bchPolyAux c (truncBefore p x) (truncBefore p y) r.val) m
            (fun j ↦ (QuotientGroup.bchPolyAux c (truncBefore p x)
              (truncBefore p y) r.val j).derivative) r := by
    refine Finset.sum_congr rfl fun m hm ↦ congrArg (_ * ·) ?_
    rw [hiter_lt (Finset.mem_Ico.mp hm).1 _ _ hrq,
      hiter_lt (Finset.mem_Ico.mp hm).1
        (QuotientGroup.bchPolyAux c (truncBefore p x) (truncBefore p y) r.val) _ hrq,
      hder_trunc, hder_trunc, htrunc_eq hpr]
  rw [hsum_eq, QuotientGroup.integratePoly_sub, QuotientGroup.integratePoly_C]
  have hneg := QuotientGroup.integratePoly_sub (0 : Polynomial A) (∑ m ∈ Finset.Ico 1 d,
    Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))) *
      QuotientGroup.iterAdPoly c
        (QuotientGroup.bchPolyAux c (truncBefore p x) (truncBefore p y) r.val) m
        (fun j ↦ (QuotientGroup.bchPolyAux c (truncBefore p x)
          (truncBefore p y) r.val j).derivative) r)
  simp only [zero_sub, QuotientGroup.integratePoly_zero] at hneg
  rw [hneg]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one]; ring

private lemma malcevToExp_eq_add_block_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) {p q : ℕ} (hpq : p ≤ q)
    (hblock : ∀ a b r : Fin d, p ≤ max a.val b.val → r.val < q → c a b r = 0)
    (t : Fin d → A) {r : Fin d} (hpr : p ≤ r.val) (hrq : r.val < q) :
    QuotientGroup.malcevToExp c t r =
      t r + QuotientGroup.malcevToExp c (truncBefore p t) r := by
  have htrunc_const : ∀ m : ℕ, p ≤ m →
      QuotientGroup.malcevToExpAux c (truncBefore p t) m =
        QuotientGroup.malcevToExpAux c (truncBefore p t) p := by
    intro m hpm; induction m with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hpm with rfl | hlt
      · rfl
      · have hpm' : p ≤ m := Nat.lt_succ_iff.mp hlt
        rw [QuotientGroup.malcevToExpAux_succ]
        split_ifs with hm
        · rw [ih hpm', show (truncBefore p t) ⟨m, hm⟩ = 0 from truncBefore_apply_of_le hpm' t,
            Pi.single_zero, QuotientGroup.bchCoord_zero_right hstrict]
        · exact ih hpm'
  have hstep : ∀ m : ℕ, p ≤ m → m ≤ r.val + 1 →
      QuotientGroup.malcevToExpAux c t m r =
        (if r.val < m then t r else 0) +
          QuotientGroup.malcevToExpAux c (truncBefore p t) p r := by
    intro m hpm hmr; induction m with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0; simp [QuotientGroup.malcevToExpAux_zero]
    | succ m ih =>
      rcases eq_or_lt_of_le hpm with rfl | hlt
      · simp only [not_lt.mpr hpr, ↓reduceIte, zero_add]
        exact congrFun (QuotientGroup.malcevToExpAux_congr_lt c fun a ha ↦
          (truncBefore_apply_of_lt ha t).symm) r
      · have hpm' : p ≤ m := Nat.lt_succ_iff.mp hlt
        have hm_lt_d : m < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp hmr) r.isLt
        simp only [QuotientGroup.malcevToExpAux_succ, hm_lt_d, ↓reduceDIte]
        rw [bchCoord_eq_add_block_rem hstrict hpq hblock _ _ hpr hrq,
          show truncBefore p (Pi.single (M := fun _ : Fin d ↦ A) ⟨m, hm_lt_d⟩ (t ⟨m, hm_lt_d⟩)) =
              0 by
            ext a; by_cases ha : a.val < p
            · rw [truncBefore_apply_of_lt ha]
              exact Pi.single_eq_of_ne (fun h ↦ by subst h; dsimp at ha; omega) _
            · exact truncBefore_apply_of_le (not_lt.mp ha) _,
          QuotientGroup.bchCoord_zero_right hstrict, truncBefore_apply_of_le hpr, add_zero,
          ih hpm' (Nat.le_of_succ_le hmr)]
        by_cases hrm : r = ⟨m, hm_lt_d⟩
        · subst hrm; simp [add_comm]
        · have hiff : (r.val < m + 1) ↔ (r.val < m) :=
            ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun hv ↦ hrm (Fin.ext hv)),
              Nat.lt_succ_of_lt⟩
          simp [Pi.single_eq_of_ne hrm, hiff]
  have hr1 := hstep (r.val + 1) (Nat.le_succ_of_le hpr) le_rfl
  simp only [Nat.lt_succ_self, ↓reduceIte] at hr1
  rw [QuotientGroup.malcevToExp_def,
    QuotientGroup.malcevToExpAux_eq_of_lt hstrict t (Nat.lt_succ_self r.val) r.isLt, hr1,
    QuotientGroup.malcevToExp_def, htrunc_const d (hpr.trans r.isLt.le)]

private lemma expToMalcev_eq_add_block_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) {p q : ℕ} (hpq : p ≤ q)
    (hblock : ∀ a b r : Fin d, p ≤ max a.val b.val → r.val < q → c a b r = 0)
    (x : Fin d → A) {r : Fin d} (hpr : p ≤ r.val) (hrq : r.val < q) :
    QuotientGroup.expToMalcev c x r =
      x r + QuotientGroup.expToMalcev c (truncBefore p x) r := by
  have h1 := malcevToExp_eq_add_block_rem hstrict hpq hblock
    (QuotientGroup.expToMalcev c x) hpr hrq
  have h2 := malcevToExp_eq_add_block_rem hstrict hpq hblock
    (QuotientGroup.expToMalcev c (truncBefore p x)) hpr hrq
  rw [QuotientGroup.malcevToExp_expToMalcev hstrict] at h1 h2
  rw [truncBefore_apply_of_le hpr] at h2
  have htr : truncBefore p (QuotientGroup.expToMalcev c x) =
      truncBefore p (QuotientGroup.expToMalcev c (truncBefore p x)) := by
    ext a; by_cases ha : a.val < p
    · rw [truncBefore_apply_of_lt ha, truncBefore_apply_of_lt ha]
      exact QuotientGroup.expToMalcev_congr_le c fun b hb ↦
        (truncBefore_apply_of_lt (lt_of_le_of_lt hb ha) x).symm
    · simp [truncBefore_apply_of_le (not_lt.mp ha)]
  rw [htr] at h1; linear_combination -h1 + h2

private lemma malcevMul_eq_add_block_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) {p q : ℕ} (hpq : p ≤ q)
    (hblock : ∀ a b r : Fin d, p ≤ max a.val b.val → r.val < q → c a b r = 0)
    (t u : Fin d → A) {r : Fin d} (hpr : p ≤ r.val) (hrq : r.val < q) :
    QuotientGroup.malcevMul c t u r =
      t r + u r + QuotientGroup.malcevMul c (truncBefore p t) (truncBefore p u) r := by
  have heL := expToMalcev_eq_add_block_rem hstrict hpq hblock
    (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c t)
      (QuotientGroup.malcevToExp c u)) hpr hrq
  have heR := expToMalcev_eq_add_block_rem hstrict hpq hblock
    (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c (truncBefore p t))
      (QuotientGroup.malcevToExp c (truncBefore p u))) hpr hrq
  have htr_t : truncBefore p (QuotientGroup.malcevToExp c t) =
      truncBefore p (QuotientGroup.malcevToExp c (truncBefore p t)) := by
    ext i; by_cases hi : i.val < p
    · rw [truncBefore_apply_of_lt hi, truncBefore_apply_of_lt hi]
      exact QuotientGroup.malcevToExp_congr_le hstrict fun k hk ↦
        (truncBefore_apply_of_lt (lt_of_le_of_lt hk hi) t).symm
    · simp [truncBefore_apply_of_le (not_lt.mp hi)]
  have htr_u : truncBefore p (QuotientGroup.malcevToExp c u) =
      truncBefore p (QuotientGroup.malcevToExp c (truncBefore p u)) := by
    ext i; by_cases hi : i.val < p
    · rw [truncBefore_apply_of_lt hi, truncBefore_apply_of_lt hi]
      exact QuotientGroup.malcevToExp_congr_le hstrict fun k hk ↦
        (truncBefore_apply_of_lt (lt_of_le_of_lt hk hi) u).symm
    · simp [truncBefore_apply_of_le (not_lt.mp hi)]
  have htr_z : truncBefore p (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c t)
        (QuotientGroup.malcevToExp c u)) =
      truncBefore p (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c (truncBefore p t))
        (QuotientGroup.malcevToExp c (truncBefore p u))) := by
    ext i; by_cases hi : i.val < p
    · rw [truncBefore_apply_of_lt hi, truncBefore_apply_of_lt hi]
      refine QuotientGroup.bchCoord_congr_le hstrict fun j hj ↦ ?_
      have hjp : j.val < p := lt_of_le_of_lt hj hi
      exact ⟨by simpa [truncBefore_apply_of_lt hjp] using congrFun htr_t j,
        by simpa [truncBefore_apply_of_lt hjp] using congrFun htr_u j⟩
    · simp [truncBefore_apply_of_le (not_lt.mp hi)]
  have hbL := bchCoord_eq_add_block_rem hstrict hpq hblock
    (QuotientGroup.malcevToExp c t) (QuotientGroup.malcevToExp c u) hpr hrq
  have hbR := bchCoord_eq_add_block_rem hstrict hpq hblock
    (QuotientGroup.malcevToExp c (truncBefore p t))
    (QuotientGroup.malcevToExp c (truncBefore p u)) hpr hrq
  rw [QuotientGroup.malcevMul_def, QuotientGroup.malcevMul_def, heL, heR, htr_z, hbL, hbR,
    htr_t, htr_u, malcevToExp_eq_add_block_rem hstrict hpq hblock t hpr hrq,
    malcevToExp_eq_add_block_rem hstrict hpq hblock u hpr hrq]
  ring

private lemma malcevInv_eq_neg_block_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0) {p q : ℕ} (hpq : p ≤ q)
    (hblock : ∀ a b r : Fin d, p ≤ max a.val b.val → r.val < q → c a b r = 0)
    (t : Fin d → A) {r : Fin d} (hpr : p ≤ r.val) (hrq : r.val < q) :
    QuotientGroup.malcevInv c t r =
      -t r + QuotientGroup.malcevInv c (truncBefore p t) r := by
  have heL := expToMalcev_eq_add_block_rem hstrict hpq hblock
    (-QuotientGroup.malcevToExp c t) hpr hrq
  have heR := expToMalcev_eq_add_block_rem hstrict hpq hblock
    (-QuotientGroup.malcevToExp c (truncBefore p t)) hpr hrq
  have htr : truncBefore p (-QuotientGroup.malcevToExp c t) =
      truncBefore p (-QuotientGroup.malcevToExp c (truncBefore p t)) := by
    ext i; by_cases hi : i.val < p
    · rw [truncBefore_apply_of_lt hi, truncBefore_apply_of_lt hi, Pi.neg_apply, Pi.neg_apply]
      exact congrArg Neg.neg (QuotientGroup.malcevToExp_congr_le hstrict fun k hk ↦
        (truncBefore_apply_of_lt (lt_of_le_of_lt hk hi) t).symm)
    · simp [truncBefore_apply_of_le (not_lt.mp hi)]
  rw [QuotientGroup.malcevInv_def, QuotientGroup.malcevInv_def, heL, heR, htr, Pi.neg_apply,
    Pi.neg_apply, malcevToExp_eq_add_block_rem hstrict hpq hblock t hpr hrq]
  ring

/-- Every continuous endomorphism $\varphi \colon G \to G$ preserves any tail span matching a term
of `LieAlgebra.lowerCentralFiltration`. -/
theorem differentialEnd_mem_malcevTailSpan {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (φ : G →* G) (hφ : Continuous φ) {i j : ℕ}
    (hj : (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
      QuotientGroup.malcevTailSpan X j)
    {v : LeftInvariantDerivation (𝓡 d) G} (hv : v ∈ QuotientGroup.malcevTailSpan X j) :
    differentialEnd φ hφ v ∈ QuotientGroup.malcevTailSpan X j := by
  rw [← hj, LieSubmodule.mem_toSubmodule] at hv ⊢
  exact differentialEnd_mem_lowerCentralFiltration φ hφ i hv

/-- Block lower-triangularity of `differentialEnd φ hφ` wrt `X`: if $\gamma_i(\mathfrak{g}) =
\mathrm{span}\{X_s : j \le s\}$, then $X_a$ ($j \le a$) has zero coordinate at every $r < j$. -/
theorem differentialEnd_repr_eq_zero_of_lt {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (φ : G →* G) (hφ : Continuous φ) {i j : ℕ}
    (hj : (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
      QuotientGroup.malcevTailSpan X j)
    {a r : Fin d} (ha : j ≤ a.val) (hr : r.val < j) :
    X.repr (differentialEnd φ hφ (X a)) r = 0 :=
  (mem_malcevTailSpan_iff_repr X j _).mp
    (differentialEnd_mem_malcevTailSpan X φ hφ hj (QuotientGroup.basis_mem_malcevTailSpan X ha))
    r hr

/-- Second-kind Mal'cev coordinate representation $\Phi_\varphi \colon (\mathrm{Fin}\,d \to A) \to
(\mathrm{Fin}\,d \to A)$ of a continuous endomorphism $\varphi \colon G \to G$ over any commutative
$\mathbb{R}$-algebra $A$. -/
noncomputable def endomorphismMalcevCoord {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (φ : G →* G) (hφ : Continuous φ) (t : Fin d → A) : Fin d → A :=
  let c := QuotientGroup.malcevStructConst X
  QuotientGroup.expToMalcev c fun r ↦
    ∑ a : Fin d, algebraMap ℝ A (X.repr (differentialEnd φ hφ (X a)) r) *
      QuotientGroup.malcevToExp c t a

/-- `malcevCoordInv X` intertwines `endomorphismMalcevCoord X φ hφ` with $\varphi$. -/
theorem map_malcevCoordInv_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0)
    (φ : G →* G) (hφ : Continuous φ) (t : Fin d → ℝ) :
    φ (QuotientGroup.malcevCoordInv X t) =
      QuotientGroup.malcevCoordInv X (endomorphismMalcevCoord X φ hφ t) := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  rw [QuotientGroup.lieExp_malcevToExp X hstrict, QuotientGroup.lieExp_malcevToExp X hstrict,
    endomorphismMalcevCoord, QuotientGroup.malcevToExp_expToMalcev hstrict,
    ← lieExp_differentialEnd φ hφ]
  congr 1; rw [map_sum]
  conv_lhs =>
    arg 2; ext a
    rw [map_smul, ← X.sum_repr (differentialEnd φ hφ (X a)), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_smul, mul_comm]; rfl

/-- **Block-triangular decomposition of `endomorphismMalcevCoord`**: on a lower central block
$p \le r < q$ ($k \ge 1$), $\Phi_\varphi(t)_r$ equals the diagonal block action
$\sum_{p \le a < q} M_{r,a} t_a$ plus $\Phi_\varphi(\mathrm{truncBefore}\,p\,t)_r$. -/
theorem endomorphismMalcevCoord_block_decomp {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0)
    (φ : G →* G) (hφ : Continuous φ) {k p q : ℕ} (hk : 1 ≤ k) (hpq : p ≤ q)
    (hp : (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) k).toSubmodule =
      QuotientGroup.malcevTailSpan X p)
    (hq : (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) (k + 1)).toSubmodule =
      QuotientGroup.malcevTailSpan X q)
    (t : Fin d → ℝ) {r : Fin d} (hpr : p ≤ r.val) (hrq : r.val < q) :
    endomorphismMalcevCoord X φ hφ t r =
      (∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ p ≤ a.val ∧ a.val < q),
        X.repr (differentialEnd φ hφ (X a)) r * t a) +
        endomorphismMalcevCoord X φ hφ (truncBefore p t) r := by
  let c := QuotientGroup.malcevStructConst X
  let M : Fin d → Fin d → ℝ := fun s a ↦ X.repr (differentialEnd φ hφ (X a)) s
  have hblock : ∀ a b s : Fin d, p ≤ max a.val b.val → s.val < q → c a b s = 0 :=
    fun a b s hab hs ↦ structConst_eq_zero_of_block X hk hp hq hab hs
  let y : (Fin d → ℝ) → Fin d → ℝ := fun u s ↦ ∑ a : Fin d, M s a * QuotientGroup.malcevToExp c u a
  have htr_y : truncBefore p (y t) = truncBefore p (y (truncBefore p t)) := by
    ext s; by_cases hs : s.val < p
    · rw [truncBefore_apply_of_lt hs, truncBefore_apply_of_lt hs]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.val < p
      · rw [QuotientGroup.malcevToExp_congr_le hstrict (t₁ := t) (t₂ := truncBefore p t)
          fun b hb ↦ (truncBefore_apply_of_lt (lt_of_le_of_lt hb ha) t).symm]
      · dsimp only [M]
        rw [differentialEnd_repr_eq_zero_of_lt X φ hφ hp (not_lt.mp ha) hs, zero_mul, zero_mul]
    · simp [truncBefore_apply_of_le (not_lt.mp hs)]
  have he1 := expToMalcev_eq_add_block_rem hstrict hpq hblock (y t) hpr hrq
  have he2 := expToMalcev_eq_add_block_rem hstrict hpq hblock (y (truncBefore p t)) hpr hrq
  change QuotientGroup.expToMalcev c (y t) r =
    _ + QuotientGroup.expToMalcev c (y (truncBefore p t)) r
  rw [he1, he2, htr_y]
  have hy_diff : y t r - y (truncBefore p t) r =
      ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ p ≤ a.val ∧ a.val < q), M r a * t a := by
    dsimp only [y]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin d ↦ p ≤ a.val ∧ a.val < q)]
    have hzero_out : ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ ¬ (p ≤ a.val ∧ a.val < q)),
        (M r a * QuotientGroup.malcevToExp c t a -
          M r a * QuotientGroup.malcevToExp c (truncBefore p t) a) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hnot := (Finset.mem_filter.mp ha).2
      by_cases hap : a.val < p
      · rw [QuotientGroup.malcevToExp_congr_le hstrict (t₁ := t) (t₂ := truncBefore p t)
          fun b hb ↦ (truncBefore_apply_of_lt (lt_of_le_of_lt hb hap) t).symm, sub_self]
      · dsimp only [M]
        rw [differentialEnd_repr_eq_zero_of_lt X φ hφ hq (a := a) (r := r) (by omega) hrq]
        ring
    rw [hzero_out, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨hap, haq⟩ := (Finset.mem_filter.mp ha).2
    rw [malcevToExp_eq_add_block_rem hstrict hpq hblock t hap haq,
      malcevToExp_eq_add_block_rem hstrict hpq hblock (truncBefore p t) hap haq,
      truncBefore_idem, truncBefore_apply_of_le hap, zero_add]; ring
  linarith

/-- **Polynomial remainder form of `endomorphismMalcevCoord` on each filtration block**: on
$p \le r < q$ ($k \ge 1$), $\Phi_\varphi(t)_r = \sum_{p \le a < q} M_{r,a} t_a + P_r(t_{<p})$ for
explicit polynomials $P_r \in \mathbb{R}[X_0, \dots, X_{d-1}]$. -/
theorem exists_mvPolynomial_endomorphismMalcevCoord_block {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0)
    (φ : G →* G) (hφ : Continuous φ) {k p q : ℕ} (hk : 1 ≤ k) (hpq : p ≤ q)
    (hp : (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) k).toSubmodule =
      QuotientGroup.malcevTailSpan X p)
    (hq : (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) (k + 1)).toSubmodule =
      QuotientGroup.malcevTailSpan X q) :
    ∃ P : Fin d → MvPolynomial (Fin d) ℝ, ∀ (t : Fin d → ℝ) {r : Fin d},
      p ≤ r.val → r.val < q →
        endomorphismMalcevCoord X φ hφ t r =
          (∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ p ≤ a.val ∧ a.val < q),
            X.repr (differentialEnd φ hφ (X a)) r * t a) +
            MvPolynomial.eval (truncBefore p t) (P r) := by
  let P : Fin d → MvPolynomial (Fin d) ℝ :=
    endomorphismMalcevCoord X φ hφ (truncBefore p (fun a : Fin d ↦ MvPolynomial.X a))
  refine ⟨P, fun t r hpr hrq ↦ ?_⟩
  rw [endomorphismMalcevCoord_block_decomp X hstrict φ hφ hk hpq hp hq t hpr hrq]; congr 1
  let ev : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ :=
    { toRingHom := MvPolynomial.eval (truncBefore p t), commutes' := fun _ ↦ by simp }
  have hcomp : (ev ∘ truncBefore p (fun a : Fin d ↦ (MvPolynomial.X a : MvPolynomial (Fin d) ℝ))) =
      truncBefore p t := by
    ext a; by_cases ha : a.val < p <;> simp [ev, truncBefore, ha]
  have hmap : ev (P r) = endomorphismMalcevCoord X φ hφ (truncBefore p t) r := by
    dsimp only [P, endomorphismMalcevCoord]
    rw [QuotientGroup.map_expToMalcev ev hstrict]
    congr 1; ext s
    simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) ?_
    rw [QuotientGroup.map_malcevToExp ev hstrict, hcomp]
  exact hmap.symm

private lemma lowerCentralFiltration_le_malcevTailSpan_of_strict {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0) :
    ∀ m : ℕ, m ≤ d →
      (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (m + 1)).toSubmodule ≤
        QuotientGroup.malcevTailSpan X m := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [LieAlgebra.lowerCentralFiltration_succ_of_pos (Nat.succ_pos m),
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, -, v, hv, rfl⟩
    have hv_tail : v ∈ QuotientGroup.malcevTailSpan X m := ih (Nat.le_of_succ_le hm) hv
    rw [SetLike.mem_coe, mem_malcevTailSpan_iff_repr]
    intro r hr; rw [← X.sum_repr u, ← X.sum_repr v]
    have hl : ∀ (s : Finset (Fin d)) (f : Fin d → LeftInvariantDerivation (𝓡 d) G)
        (w : LeftInvariantDerivation (𝓡 d) G), ⁅∑ a ∈ s, f a, w⁆ = ∑ a ∈ s, ⁅f a, w⁆ := by
      intro s f w; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => rw [Finset.sum_insert ha, add_lie, ihs, Finset.sum_insert ha]
    have hr' : ∀ (s : Finset (Fin d)) (w : LeftInvariantDerivation (𝓡 d) G)
        (f : Fin d → LeftInvariantDerivation (𝓡 d) G), ⁅w, ∑ b ∈ s, f b⁆ = ∑ b ∈ s, ⁅w, f b⁆ := by
      intro s w f; induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ihs => rw [Finset.sum_insert hb, lie_add, ihs, Finset.sum_insert hb]
    rw [hl]
    simp_rw [hr', smul_lie, lie_smul, map_sum, map_smul, finsupp_sum_apply,
      smul_apply, smul_eq_mul, ← QuotientGroup.malcevStructConst_def]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbm : b.val < m
    · rw [(mem_malcevTailSpan_iff_repr X m v).mp hv_tail b hbm, zero_mul, mul_zero]
    · have hrm : r ≤ max a b := Fin.le_def.mpr (by have : m ≤ b.val := not_lt.mp hbm; simp; omega)
      rw [hstrict a b r hrm, mul_zero, mul_zero]

/-- **Nonsingular twisted-difference bijectivity**: if $\mathcal{X}$ is adapted to the lower
central filtration of $\mathfrak{g}$ with strictly upper-triangular structure constants and
bijective `malcevCoordInv X`, then for every continuous endomorphism $\varphi \colon G \to G$ with
$\det(\mathrm{id}_{\mathfrak{g}} - \varphi_*) \neq 0$, the map $x \mapsto \varphi(x) x^{-1}$ is
bijective on $G$. -/
theorem bijective_mul_inv_of_det_one_sub_ne_zero {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hadapt : ∀ i : ℕ, ∃ j ≤ d,
      (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
        QuotientGroup.malcevTailSpan X j)
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0)
    (hbij : Function.Bijective (QuotientGroup.malcevCoordInv X))
    (φ : G →* G) (hφ : Continuous φ)
    (hdet : LinearMap.det (LinearMap.id - (differentialEnd (d := d) φ hφ).toLinearMap) ≠ 0) :
    Function.Bijective (fun x : G ↦ φ x * x⁻¹) := by
  classical
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let c := QuotientGroup.malcevStructConst X
  let L := (differentialEnd (d := d) φ hφ).toLinearMap
  let T : LeftInvariantDerivation (𝓡 d) G →ₗ[ℝ] LeftInvariantDerivation (𝓡 d) G :=
    LinearMap.id - L
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp <|
    not_ne_iff.mp fun hne ↦ hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun t ↦
    QuotientGroup.malcevMul c (endomorphismMalcevCoord X φ hφ t) (QuotientGroup.malcevInv c t)
  have hconj_coord : ∀ t : Fin d → ℝ,
      (fun x : G ↦ φ x * x⁻¹) (QuotientGroup.malcevCoordInv X t) =
        QuotientGroup.malcevCoordInv X (F t) := fun t ↦ by
    dsimp only [F]
    rw [QuotientGroup.malcevCoordInv_malcevMul X hstrict,
      QuotientGroup.malcevCoordInv_malcevInv X hstrict, map_malcevCoordInv_eq X hstrict φ hφ]
  suffices hF_bij : Function.Bijective F by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨t₁, rfl⟩ := hbij.2 x₁; obtain ⟨t₂, rfl⟩ := hbij.2 x₂
      rw [hconj_coord, hconj_coord] at hx; rw [hF_bij.1 (hbij.1 hx)]
    · obtain ⟨w, rfl⟩ := hbij.2 y; obtain ⟨t, rfl⟩ := hF_bij.2 w
      exact ⟨QuotientGroup.malcevCoordInv X t, hconj_coord t⟩
  choose cut hcut_le hcut_eq using fun i : ℕ ↦ hadapt (i + 1)
  have hcut_zero : cut 0 = 0 := by
    by_contra hne
    have hpos : 0 < cut 0 := Nat.pos_of_ne_zero hne
    have hd_pos : 0 < d := lt_of_lt_of_le hpos (hcut_le 0)
    have hmem : X ⟨0, hd_pos⟩ ∈ QuotientGroup.malcevTailSpan X (cut 0) := by
      rw [← hcut_eq 0]; trivial
    simpa using (mem_malcevTailSpan_iff_repr X (cut 0) (X ⟨0, hd_pos⟩)).mp hmem ⟨0, hd_pos⟩ hpos
  have hcut_d : cut d = d := by
    have hbot : (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) (d + 1)).toSubmodule = ⊥ :=
      le_bot_iff.mp ((lowerCentralFiltration_le_malcevTailSpan_of_strict X hstrict d le_rfl).trans
        (QuotientGroup.malcevTailSpan_self X).le)
    by_contra hne
    have hlt : cut d < d := lt_of_le_of_ne (hcut_le d) hne
    have hmem : X ⟨cut d, hlt⟩ ∈
        (LieAlgebra.lowerCentralFiltration ℝ
          (LeftInvariantDerivation (𝓡 d) G) (d + 1)).toSubmodule := by
      rw [hcut_eq d]; exact QuotientGroup.basis_mem_malcevTailSpan X le_rfl
    rw [hbot, Submodule.mem_bot] at hmem; exact X.ne_zero ⟨cut d, hlt⟩ hmem
  have hcut_mono : ∀ k : ℕ, cut k ≤ cut (k + 1) := fun k ↦ by
    by_contra hgt
    have hlt : cut (k + 1) < cut k := not_le.mp hgt
    have hlt_d : cut (k + 1) < d := lt_of_lt_of_le hlt (hcut_le k)
    have hmem_succ : X ⟨cut (k + 1), hlt_d⟩ ∈ QuotientGroup.malcevTailSpan X (cut k) := by
      rw [← hcut_eq k, LieSubmodule.mem_toSubmodule]
      have hmem1 : X ⟨cut (k + 1), hlt_d⟩ ∈
          LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (k + 2) := by
        rw [← LieSubmodule.mem_toSubmodule, hcut_eq (k + 1)]
        exact QuotientGroup.basis_mem_malcevTailSpan X le_rfl
      exact LieAlgebra.antitone_lowerCentralFiltration _ _ (Nat.le_succ (k + 1)) hmem1
    simpa using (mem_malcevTailSpan_iff_repr X (cut k) _).mp hmem_succ ⟨cut (k + 1), hlt_d⟩ hlt
  have hend_trunc : ∀ (m : ℕ) {t₁ t₂ : Fin d → ℝ},
      truncBefore (cut m) t₁ = truncBefore (cut m) t₂ →
        truncBefore (cut m) (endomorphismMalcevCoord X φ hφ t₁) =
          truncBefore (cut m) (endomorphismMalcevCoord X φ hφ t₂) := by
    intro m t₁ t₂ htr; ext r; by_cases hr : r.val < cut m
    · rw [truncBefore_apply_of_lt hr, truncBefore_apply_of_lt hr]
      dsimp only [endomorphismMalcevCoord]
      refine QuotientGroup.expToMalcev_congr_le c fun s hs ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.val < cut m
      · rw [QuotientGroup.malcevToExp_congr_le hstrict (t₁ := t₁) (t₂ := t₂) fun b hb ↦ by
          simpa [truncBefore_apply_of_lt (lt_of_le_of_lt hb ha)] using congrFun htr b]
      · rw [differentialEnd_repr_eq_zero_of_lt X φ hφ (hcut_eq m) (not_lt.mp ha)
          (lt_of_le_of_lt hs hr), map_zero, zero_mul, zero_mul]
    · simp [truncBefore_apply_of_le (not_lt.mp hr)]
  have hinv_trunc : ∀ (p : ℕ) {t₁ t₂ : Fin d → ℝ},
      truncBefore p t₁ = truncBefore p t₂ →
        truncBefore p (QuotientGroup.malcevInv c t₁) =
          truncBefore p (QuotientGroup.malcevInv c t₂) := by
    intro p t₁ t₂ htr; ext r; by_cases hr : r.val < p
    · rw [truncBefore_apply_of_lt hr, truncBefore_apply_of_lt hr, QuotientGroup.malcevInv_def,
        QuotientGroup.malcevInv_def]
      refine QuotientGroup.expToMalcev_congr_le c fun s hs ↦ congrArg Neg.neg ?_
      exact QuotientGroup.malcevToExp_congr_le hstrict fun b hb ↦ by
        simpa [truncBefore_apply_of_lt (lt_of_le_of_lt (hb.trans hs) hr)] using congrFun htr b
    · simp [truncBefore_apply_of_le (not_lt.mp hr)]
  have hF_trunc : ∀ (m : ℕ) {t₁ t₂ : Fin d → ℝ},
      truncBefore (cut m) t₁ = truncBefore (cut m) t₂ →
        truncBefore (cut m) (F t₁) = truncBefore (cut m) (F t₂) := by
    intro m t₁ t₂ htr
    have he := hend_trunc m htr; have hi := hinv_trunc (cut m) htr
    ext r; by_cases hr : r.val < cut m
    · rw [truncBefore_apply_of_lt hr, truncBefore_apply_of_lt hr]
      exact QuotientGroup.malcevMul_congr_le hstrict
        (fun s hs ↦ by simpa [truncBefore_apply_of_lt (lt_of_le_of_lt hs hr)] using congrFun he s)
        (fun s hs ↦ by simpa [truncBefore_apply_of_lt (lt_of_le_of_lt hs hr)] using congrFun hi s)
    · simp [truncBefore_apply_of_le (not_lt.mp hr)]
  have hF_block : ∀ (k : ℕ) (t : Fin d → ℝ) {r : Fin d},
      cut k ≤ r.val → r.val < cut (k + 1) →
        F t r = (∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ cut k ≤ a.val ∧ a.val < cut (k + 1)),
          X.repr (differentialEnd φ hφ (X a)) r * t a - t r) + F (truncBefore (cut k) t) r := by
    intro k t r hpr hrq
    have hblock : ∀ a b s : Fin d, cut k ≤ max a.val b.val → s.val < cut (k + 1) → c a b s = 0 :=
      fun a b s hab hs ↦
        structConst_eq_zero_of_block X (Nat.succ_pos k) (hcut_eq k) (hcut_eq (k + 1)) hab hs
    have hpq := hcut_mono k
    have hm1 := malcevMul_eq_add_block_rem hstrict hpq hblock
      (endomorphismMalcevCoord X φ hφ t) (QuotientGroup.malcevInv c t) hpr hrq
    have hm2 := malcevMul_eq_add_block_rem hstrict hpq hblock
      (endomorphismMalcevCoord X φ hφ (truncBefore (cut k) t))
      (QuotientGroup.malcevInv c (truncBefore (cut k) t)) hpr hrq
    have he_tr := hend_trunc k (truncBefore_idem (cut k) t).symm
    have hi_tr := hinv_trunc (cut k) (truncBefore_idem (cut k) t).symm
    have he_blk := endomorphismMalcevCoord_block_decomp X hstrict φ hφ (Nat.succ_pos k) hpq
      (hcut_eq k) (hcut_eq (k + 1)) t hpr hrq
    have hi_blk := malcevInv_eq_neg_block_rem hstrict hpq hblock t hpr hrq
    have hi_blk0 := malcevInv_eq_neg_block_rem hstrict hpq hblock (truncBefore (cut k) t) hpr hrq
    rw [truncBefore_idem, truncBefore_apply_of_le hpr, neg_zero, zero_add] at hi_blk0
    dsimp only [F]; rw [hm1, hm2, he_tr, hi_tr, he_blk, hi_blk, hi_blk0]; ring
  have hblock_bij : ∀ k : ℕ,
      let Bk := {r : Fin d // cut k ≤ r.val ∧ r.val < cut (k + 1)}
      Function.Bijective (fun w : Bk → ℝ ↦ fun r : Bk ↦
        (∑ a : Bk, X.repr (differentialEnd φ hφ (X a.val)) r.val * w a) - w r) := by
    intro k Bk
    let opLin : (Bk → ℝ) →ₗ[ℝ] (Bk → ℝ) :=
      { toFun := fun w r ↦ (∑ a : Bk, X.repr (L (X a.val)) r.val * w a) - w r
        map_add' := fun w₁ w₂ ↦ by
          ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c₀ w ↦ by
          ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring }
    have hop_inj : Function.Injective opLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
      let Wnext := QuotientGroup.malcevTailSpan X (cut (k + 1))
      let TW : Wnext →ₗ[ℝ] Wnext := T.restrict fun u hu ↦
        Submodule.sub_mem _ hu (differentialEnd_mem_malcevTailSpan X φ hφ (hcut_eq (k + 1)) hu)
      have hTW_surj : Function.Surjective TW := LinearMap.injective_iff_surjective.mp
        (fun _ _ hu ↦ Subtype.ext (hT_inj (congrArg Subtype.val hu)))
      let v : LeftInvariantDerivation (𝓡 d) G := ∑ a : Bk, w a • X a.val
      have hv_U : v ∈ QuotientGroup.malcevTailSpan X (cut k) := Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (QuotientGroup.basis_mem_malcevTailSpan X a.property.1)
      have hTv_U : T v ∈ QuotientGroup.malcevTailSpan X (cut k) :=
        Submodule.sub_mem _ hv_U (differentialEnd_mem_malcevTailSpan X φ hφ (hcut_eq k) hv_U)
      have hTv_W : T v ∈ Wnext := by
        rw [mem_malcevTailSpan_iff_repr]; intro r hr
        by_cases hrk : r.val < cut k
        · exact (mem_malcevTailSpan_iff_repr X (cut k) (T v)).mp hTv_U r hrk
        · let rB : Bk := ⟨r, not_lt.mp hrk, hr⟩
          have hr0 : opLin w rB = 0 := congrFun hw rB
          have hrepr_v : ∀ s : Fin d,
              X.repr v s = if hs : cut k ≤ s.val ∧ s.val < cut (k + 1) then w ⟨s, hs⟩ else 0 := by
            intro s; dsimp only [v]; rw [map_sum, finsupp_sum_apply]
            by_cases hs : cut k ≤ s.val ∧ s.val < cut (k + 1)
            · rw [dite_eq_left hs, Finset.sum_eq_single ⟨s, hs⟩]
              · simp
              · intro a _ ha
                simp [X.repr_self, show a.val ≠ s from fun h ↦ ha (Subtype.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [dite_eq_right hs]; refine Finset.sum_eq_zero fun a _ ↦ ?_
              simp [X.repr_self, show a.val ≠ s from fun h ↦ hs (h ▸ a.property)]
          have hrepr_Lv : X.repr (L v) r = ∑ a : Bk, X.repr (L (X a.val)) r * w a := by
            dsimp only [v]; rw [map_sum, map_sum, finsupp_sum_apply]
            exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
          have hTv_r : X.repr (T v) r = w rB - ∑ a : Bk, X.repr (L (X a.val)) r * w a := by
            dsimp only [T]
            rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_apply, hrepr_v r,
              dite_eq_left rB.property, hrepr_Lv]
          dsimp only [opLin, LinearMap.coe_mk, AddHom.coe_mk] at hr0; linarith
      obtain ⟨⟨u, huW⟩, hu_eq⟩ := hTW_surj ⟨T v, hTv_W⟩
      have hvu : v = u := hT_inj (congrArg Subtype.val hu_eq).symm
      ext rB
      have hu0 := (mem_malcevTailSpan_iff_repr X (cut (k + 1)) u).mp huW rB.val rB.property.2
      rw [← hvu] at hu0; dsimp only [v] at hu0
      rw [map_sum, finsupp_sum_apply, Finset.sum_eq_single rB] at hu0
      · simpa using hu0
      · intro a _ ha
        simp [X.repr_self, show a.val ≠ rB.val from fun h ↦ ha (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact ⟨hop_inj, LinearMap.injective_iff_surjective.mp hop_inj⟩
  have hind : ∀ (m : ℕ), m ≤ d → ∀ y : Fin d → ℝ,
      ∃! t : Fin d → ℝ, truncBefore (cut m) t = t ∧
        truncBefore (cut m) (F t) = truncBefore (cut m) y := by
    intro m hm; induction m with
    | zero =>
      intro y; refine ⟨0, ⟨by ext a; simp [truncBefore, hcut_zero],
        by ext a; simp [truncBefore, hcut_zero]⟩, fun t ⟨ht0, _⟩ ↦ ?_⟩
      rw [← ht0]; ext a; simp [truncBefore, hcut_zero]
    | succ k ih =>
      intro y
      obtain ⟨t₀, ⟨ht₀_supp, ht₀_F⟩, ht₀_uniq⟩ := ih (Nat.le_of_succ_le hm) y
      let Bk := {r : Fin d // cut k ≤ r.val ∧ r.val < cut (k + 1)}
      have hsum_Bk : ∀ (u : Fin d → ℝ) (r : Bk),
          (∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ cut k ≤ a.val ∧ a.val < cut (k + 1)),
            X.repr (differentialEnd φ hφ (X a)) r.val * u a) =
          ∑ a : Bk, X.repr (differentialEnd φ hφ (X a.val)) r.val * u a.val :=
        fun u r ↦ Finset.sum_subtype
          (Finset.univ.filter fun a : Fin d ↦ cut k ≤ a.val ∧ a.val < cut (k + 1))
          (p := fun a : Fin d ↦ cut k ≤ a.val ∧ a.val < cut (k + 1))
          (fun _ ↦ by simp) (fun a ↦ X.repr (differentialEnd φ hφ (X a)) r.val * u a)
      obtain ⟨w, hw⟩ := (hblock_bij k).2 (fun r : Bk ↦ y r.val - F t₀ r.val)
      let t₁ : Fin d → ℝ := fun a ↦
        if ha : a.val < cut k then t₀ a
        else if hb : cut k ≤ a.val ∧ a.val < cut (k + 1) then w ⟨a, hb⟩ else 0
      have ht₁_tr_k : truncBefore (cut k) t₁ = t₀ := by
        ext a; by_cases ha : a.val < cut k
        · simp [truncBefore, t₁, ha]
        · rw [truncBefore_apply_of_le (not_lt.mp ha), ← ht₀_supp,
            truncBefore_apply_of_le (not_lt.mp ha)]
      have ht₁_supp : truncBefore (cut (k + 1)) t₁ = t₁ := by
        ext a; by_cases ha : a.val < cut (k + 1)
        · simp [truncBefore, ha]
        · have h1 : ¬ a.val < cut k := fun h ↦ ha (lt_of_lt_of_le h (hcut_mono k))
          simp [truncBefore, t₁, ha, h1]
      have ht₁_F : truncBefore (cut (k + 1)) (F t₁) = truncBefore (cut (k + 1)) y := by
        ext r; by_cases hr1 : r.val < cut (k + 1)
        · rw [truncBefore_apply_of_lt hr1, truncBefore_apply_of_lt hr1]
          by_cases hr0 : r.val < cut k
          · have hFk := congrFun (hF_trunc k (ht₁_tr_k.trans ht₀_supp.symm)) r
            have hyk := congrFun ht₀_F r
            simpa [truncBefore_apply_of_lt hr0] using hFk.trans hyk
          · let rB : Bk := ⟨r, not_lt.mp hr0, hr1⟩
            rw [hF_block k t₁ rB.property.1 rB.property.2, ht₁_tr_k, hsum_Bk t₁ rB]
            have hw_r := congrFun hw rB
            have ht₁_on_Bk : ∀ a : Bk, t₁ a.val = w a :=
                fun a ↦ by simp [t₁, not_lt.mpr a.property.1, a.property]
            simp_rw [ht₁_on_Bk]; linarith
        · simp [truncBefore_apply_of_le (not_lt.mp hr1)]
      refine ⟨t₁, ⟨ht₁_supp, ht₁_F⟩, fun t' ⟨ht'_supp, ht'_F⟩ ↦ ?_⟩
      have ht'_k_eq : truncBefore (cut k) t' = t₀ := by
        refine ht₀_uniq (truncBefore (cut k) t') ⟨truncBefore_idem _ _, ?_⟩
        rw [hF_trunc k (truncBefore_idem (cut k) t')]
        ext r; by_cases hr : r.val < cut k
        · simpa [truncBefore_apply_of_lt hr,
            truncBefore_apply_of_lt (lt_of_lt_of_le hr (hcut_mono k))] using congrFun ht'_F r
        · simp [truncBefore_apply_of_le (not_lt.mp hr)]
      have hw' : (fun a : Bk ↦ t' a.val) = w := by
        refine (hblock_bij k).1 (funext fun rB ↦ ?_)
        have h := congrFun ht'_F rB.val
        rw [truncBefore_apply_of_lt rB.property.2, truncBefore_apply_of_lt rB.property.2,
          hF_block k t' rB.property.1 rB.property.2, ht'_k_eq, hsum_Bk t' rB] at h
        have hw_r := congrFun hw rB; linarith
      ext a; by_cases ha0 : a.val < cut k
      · have h := congrFun ht'_k_eq a; rw [truncBefore_apply_of_lt ha0] at h; simp [t₁, ha0, h]
      · by_cases ha1 : a.val < cut (k + 1)
        · have hb : cut k ≤ a.val ∧ a.val < cut (k + 1) := ⟨not_lt.mp ha0, ha1⟩
          simpa [t₁, ha0, hb] using congrFun hw' ⟨a, hb⟩
        · rw [← ht'_supp, truncBefore_apply_of_le (not_lt.mp ha1)]
          simp [t₁, ha0, show ¬ (cut k ≤ a.val ∧ a.val < cut (k + 1)) from fun h ↦ ha1 h.2]
  have hall := hind d le_rfl
  have htr_d : ∀ u : Fin d → ℝ, truncBefore (cut d) u = u := fun u ↦ by
    ext a; rw [hcut_d]; exact truncBefore_apply_of_lt a.isLt u
  refine ⟨fun t₁ t₂ h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ := hall (F t₂)
    exact (huniq t₁ ⟨htr_d t₁, by rw [htr_d, htr_d, h]⟩).trans (huniq t₂ ⟨htr_d t₂, rfl⟩).symm
  · obtain ⟨t, ⟨-, htF⟩, -⟩ := hall y; rw [htr_d, htr_d] at htF; exact ⟨t, htF⟩

end MalcevCoordinateCalculus

/-! ### 5. Concrete Euclidean and Real Heisenberg Left-Coset Nilmanifold Witnesses -/

section ConcreteWitnesses

/-- The left-coset Euclidean torus $\mathbb{Z}^d \backslash \mathbb{R}^d$ has universal quotient
covering projection from `Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
theorem isQuotientCoveringMap_euclideanNilmanifold (d : ℕ) :
    IsQuotientCoveringMap (Nilmanifold.mk (QuotientGroup.euclideanIntLattice d))
      (QuotientGroup.euclideanIntLattice d) :=
  Nilmanifold.isQuotientCoveringMap_mk (QuotientGroup.euclideanIntLattice d)

/-- The left-coset Euclidean torus $\mathbb{Z}^d \backslash \mathbb{R}^d$ is a compact metrizable
ANR for every $d \ge 0$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_euclideanNilmanifold (d : ℕ) :
    CompactSpace (Nilmanifold (QuotientGroup.euclideanIntLattice d)) ∧
      IsAbsoluteNeighborhoodRetractForMetrizable
        (Nilmanifold (QuotientGroup.euclideanIntLattice d)) :=
  ⟨inferInstance, Nilmanifold.isAbsoluteNeighborhoodRetractForMetrizable d
    (QuotientGroup.euclideanIntLattice d)⟩

/-- The left-coset real Heisenberg nilmanifold
$\mathrm{Heis}_3(\mathbb{Z}) \backslash \mathrm{Heis}_3(\mathbb{R})$ has universal quotient
covering projection from `TauCeti.HeisenbergGroup ℝ`. -/
theorem isQuotientCoveringMap_heisenbergNilmanifold :
    IsQuotientCoveringMap (Nilmanifold.mk TauCeti.HeisenbergGroup.intLattice)
      TauCeti.HeisenbergGroup.intLattice :=
  Nilmanifold.isQuotientCoveringMap_mk TauCeti.HeisenbergGroup.intLattice

/-- The left-coset real Heisenberg nilmanifold
$\mathrm{Heis}_3(\mathbb{Z}) \backslash \mathrm{Heis}_3(\mathbb{R})$ is a compact metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_heisenbergNilmanifold :
    CompactSpace (Nilmanifold TauCeti.HeisenbergGroup.intLattice) ∧
      IsAbsoluteNeighborhoodRetractForMetrizable
        (Nilmanifold TauCeti.HeisenbergGroup.intLattice) := by
  let e : TauCeti.HeisenbergGroup ℝ ≃ₜ (Fin 3 → ℝ) :=
    TauCeti.HeisenbergGroup.homeomorphProd.trans
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        invFun := fun f ↦ (f 0, f 1, f 2)
        left_inv := fun ⟨_, _, _⟩ ↦ by simp
        right_inv := fun f ↦ by ext i; fin_cases i <;> simp
        continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
        continuous_invFun := by fun_prop }
  exact ⟨inferInstance,
    Nilmanifold.isAbsoluteNeighborhoodRetractForMetrizable_of_homeomorph_pi
      TauCeti.HeisenbergGroup.intLattice e⟩

end ConcreteWitnesses
end LieGroup
