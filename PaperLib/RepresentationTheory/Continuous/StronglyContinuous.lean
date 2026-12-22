module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.Transport

import Mathlib.Analysis.PSeries
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Strong Continuity, Orbit Geometry, and Topological Irreducibility

This module develops strong (joint) continuity, unitary orbit geometry, Koopman $\ell^2$
permutation representations, and topological irreducibility for continuous representations
(`ContRepresentation`), together with the Cantor sign-shift topological group counterexample
separating topological irreducibility from algebraic irreducibility in infinite dimensions.

## Main declarations

* `ContRepresentation.IsJointlyContinuous`: joint continuity of $(g, v) \mapsto \pi(g)v$ on
  $G \times E$, with restriction along `ContinuousMonoidHom`, transport along continuous linear
  equivalences, and automatic strong continuity of operator-norm continuous representations.
* `ContRepresentation.IsUnitary.tfae_isJointlyContinuous`: five-way `List.TFAE` equivalence for
  unitary representations on topological groups between joint continuity on $G \times H$,
  continuity at $(1, v)$, orbit continuity $g \mapsto \pi(g)v$, orbit continuity at $1 \in G$, and
  continuity of $g \mapsto \mathrm{Re}\langle \pi(g)v, v \rangle_{\mathbb{k}}$ at $1 \in G$.
* `ContRepresentation.IsUnitary.norm_sub_sq_eq`,
  `ContRepresentation.IsUnitary.norm_inner_mul_mul_sub_le`,
  `ContRepresentation.IsUnitary.exists_orbit_ball_iUnion_eq_univ`: unitary displacement identity,
  double-coset matrix-coefficient perturbation bounds, and separable orbit covering.
* `ContRepresentation.lpPerm`, `ContRepresentation.expAddCharRep`: Koopman unitary permutation
  representation on $\ell^2(\alpha, \mathbb{k})$ and Euclidean additive character representations
  on `Multiplicative ℝ`, providing positive and negative strong continuity witnesses.
* `ContRepresentation.IsTopIrreducible`,
  `ContRepresentation.isTopIrreducible_iff_isIrreducible`: topological irreducibility on nontrivial
  topological modules, equivalence invariance, and finite-dimensional agreement with algebraic
  irreducibility (`Representation.IsIrreducible`).
* `CantorSignShiftGroup`, `ContRepresentation.cantorSignShiftRep`,
  `ContRepresentation.lpIntFiniteSupportSubmodule`: the Cantor sign-shift topological group
  $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{Z}} \rtimes \mathbb{Z}$ and its strongly continuous unitary
  representation on $\ell^2(\mathbb{Z}, \mathbb{k})$, which is topologically irreducible yet not
  algebraically irreducible.

## References

* Jean-Pierre Gazeau, Mariano A. del Olmo, Hamed Pejhan, *Holomorphic Discrete Series of
  SU(1,1): Orthogonality Relations, Character Formulas, and Multiplicities in Tensor Product
  Decompositions*, arXiv:2504.03901 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Pointwise

/-! ### Strong continuity of continuous representations -/

namespace ContRepresentation

section StrongContinuityGeneral

variable {R G E : Type*} [Ring R] [Monoid G] [TopologicalSpace G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E]

/-- A continuous representation `π : ContRepresentation R G E` of a topological monoid `G` on a
topological `R`-module `E` is *strongly continuous* if the joint action map
`(g, v) ↦ π g v` is continuous on `G × E`. -/
def IsJointlyContinuous (π : ContRepresentation R G E) : Prop :=
  Continuous fun p : G × E ↦ π p.1 p.2

/-- Definitional characterization of `ContRepresentation.IsJointlyContinuous`. -/
@[simp, grind =]
lemma isJointlyContinuous_iff {π : ContRepresentation R G E} :
    π.IsJointlyContinuous ↔ Continuous fun p : G × E ↦ π p.1 p.2 :=
  Iff.rfl

/-- Compositional joint continuity of a strongly continuous representation. -/
@[fun_prop]
theorem IsJointlyContinuous.continuous_comp {X : Type*} [TopologicalSpace X]
    {π : ContRepresentation R G E} (hπ : π.IsJointlyContinuous)
    {f : X → G} {u : X → E} (hf : Continuous f) (hu : Continuous u) :
    Continuous fun x ↦ π (f x) (u x) :=
  hπ.comp (hf.prodMk hu)

/-- Every orbit map `g ↦ π g v` of a strongly continuous representation is continuous. -/
@[fun_prop]
theorem IsJointlyContinuous.continuous_apply {π : ContRepresentation R G E}
    (hπ : π.IsJointlyContinuous) (v : E) :
    Continuous fun g : G ↦ π g v :=
  hπ.comp (continuous_id.prodMk continuous_const)

/-- Every orbit map `g ↦ π g v` of a strongly continuous representation is continuous at `1`. -/
theorem IsJointlyContinuous.continuousAt_one {π : ContRepresentation R G E}
    (hπ : π.IsJointlyContinuous) (v : E) :
    ContinuousAt (fun g : G ↦ π g v) 1 :=
  (hπ.continuous_apply v).continuousAt

/-- Pulling back a strongly continuous representation along a continuous monoid homomorphism
`φ : G' →ₜ* G` preserves strong continuity. -/
theorem IsJointlyContinuous.restrict {G' : Type*} [Monoid G'] [TopologicalSpace G']
    {π : ContRepresentation R G E} (hπ : π.IsJointlyContinuous) (φ : G' →ₜ* G) :
    (π.restrict (φ : G' →* G)).IsJointlyContinuous :=
  hπ.comp (φ.continuous.prodMap continuous_id)

/-- Restricting a strongly continuous representation to an invariant submodule preserves strong
continuity. -/
theorem IsJointlyContinuous.subrepresentation {π : ContRepresentation R G E}
    (hπ : π.IsJointlyContinuous) (W : Submodule R E) (hW : ∀ g, ∀ w ∈ W, π g w ∈ W) :
    (π.subrepresentation W hW).IsJointlyContinuous := by
  rw [isJointlyContinuous_iff (π := π.subrepresentation W hW),
    Topology.IsInducing.subtypeVal.continuous_iff]
  exact (hπ.continuous_comp continuous_fst (continuous_subtypeVal.comp continuous_snd)).congr
    fun p ↦ (coe_subrepresentation_apply p.1 p.2).symm

/-- The trivial continuous representation of any topological monoid is strongly continuous. -/
theorem isJointlyContinuous_trivial : (ContRepresentation.trivial R G E).IsJointlyContinuous :=
  continuous_snd

/-- Transporting strong continuity along a continuous linear representation equivalence. -/
theorem Equiv.isJointlyContinuous_mp {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π : ContRepresentation R G E}
    {ρ : ContRepresentation R G F} (e : π.Equiv ρ) (hπ : π.IsJointlyContinuous) :
    ρ.IsJointlyContinuous := by
  have heq : (fun p : G × F ↦ ρ p.1 p.2) = fun p : G × F ↦ e (π p.1 (e.symm p.2)) := by
    ext ⟨g, y⟩; simpa using (e.toContIntertwiningMap.isIntertwining g (e.symm y)).symm
  rw [isJointlyContinuous_iff (π := ρ), heq]
  exact e.toContinuousLinearEquiv.continuous.comp
    (hπ.continuous_comp continuous_fst
      (e.toContinuousLinearEquiv.symm.continuous.comp continuous_snd))

/-- Strong continuity is invariant under continuous linear representation equivalences. -/
theorem Equiv.isJointlyContinuous_iff {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π : ContRepresentation R G E}
    {ρ : ContRepresentation R G F} (e : π.Equiv ρ) :
    π.IsJointlyContinuous ↔ ρ.IsJointlyContinuous :=
  ⟨e.isJointlyContinuous_mp, e.symm.isJointlyContinuous_mp⟩

end StrongContinuityGeneral

section StrongContinuityNormed

/-- Transporting a strongly continuous representation along a continuous linear equivalence
`e : E ≃L[𝕜] F` preserves strong continuity. -/
theorem IsJointlyContinuous.congr {𝕜 G E F : Type*} [NormedField 𝕜] [Monoid G]
    [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {π : ContRepresentation 𝕜 G E} (hπ : π.IsJointlyContinuous) (e : E ≃L[𝕜] F) :
    (ContinuousLinearEquiv.congr e π).IsJointlyContinuous :=
  (π.congrEquiv e).isJointlyContinuous_iff.mp hπ

/-- Every operator-norm continuous representation over a nontrivially normed field is strongly
continuous. -/
theorem IsJointlyContinuous.of_continuous {𝕜 G E : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {π : ContRepresentation 𝕜 G E} (hπ : Continuous π) :
    π.IsJointlyContinuous :=
  (hπ.comp continuous_fst).clm_apply continuous_snd

end StrongContinuityNormed

/-! ### Five-way equivalence of unitary strong continuity and orbit geometry -/

section UnitaryStrongContinuity

variable {𝕜 G H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Unitary displacement identity: for any unitary representation `π` of a monoid `G` on an inner
product space `H`, `‖π g η - η‖ ^ 2 = 2 * ‖η‖ ^ 2 - 2 * RCLike.re ⟪π g η, η⟫_𝕜`. -/
theorem IsUnitary.norm_sub_sq_eq [Monoid G] {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary)
    (g : G) (η : H) :
    ‖π g η - η‖ ^ 2 = 2 * ‖η‖ ^ 2 - 2 * RCLike.re ⟪π g η, η⟫_𝕜 := by
  rw [_root_.norm_sub_sq (𝕜 := 𝕜), hπ.norm_map g η]; ring

/-- For a unitary representation of a topological monoid `G` on `H`, continuity of the orbit map
`g ↦ π g v` at `1` is equivalent to continuity of the real diagonal matrix coefficient
`g ↦ RCLike.re ⟪π g v, v⟫_𝕜` at `1`. -/
theorem IsUnitary.continuousAt_one_iff_re_inner [Monoid G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary) (v : H) :
    ContinuousAt (fun g : G ↦ π g v) 1 ↔
      ContinuousAt (fun g : G ↦ RCLike.re ⟪π g v, v⟫_𝕜) 1 := by
  refine ⟨fun hc ↦ RCLike.continuous_re.continuousAt.comp (hc.inner continuousAt_const),
    fun hre ↦ ?_⟩
  rw [ContinuousAt, map_one, one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
  have hlim_re : Tendsto (fun g : G ↦ RCLike.re ⟪π g v, v⟫_𝕜) (𝓝 1) (𝓝 (‖v‖ ^ 2)) := by
    simpa [map_one, inner_self_eq_norm_sq (𝕜 := 𝕜)] using hre.tendsto
  have hlim_sq : Tendsto (fun g : G ↦ ‖π g v - v‖ ^ 2) (𝓝 1) (𝓝 0) := by
    have heq : (fun g : G ↦ ‖π g v - v‖ ^ 2) =
        fun g : G ↦ 2 * ‖v‖ ^ 2 - 2 * RCLike.re ⟪π g v, v⟫_𝕜 :=
      funext fun g ↦ hπ.norm_sub_sq_eq g v
    rw [heq, show (0 : ℝ) = 2 * ‖v‖ ^ 2 - 2 * ‖v‖ ^ 2 by ring]
    exact tendsto_const_nhds.sub (hlim_re.const_mul 2)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hlim_sq

/-- For a unitary representation of a topological monoid `G` on an inner product space `H`, strong
continuity is equivalent to continuity of every orbit map `g ↦ π g v`. -/
theorem IsUnitary.isJointlyContinuous_iff_forall_continuous_apply [Monoid G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary) :
    π.IsJointlyContinuous ↔ ∀ v : H, Continuous fun g : G ↦ π g v :=
  ⟨fun h v ↦ h.continuous_apply v, hπ.continuous_apply_prod⟩

/-- For a strongly continuous representation on an inner product space, every matrix coefficient
`g ↦ ⟪π g u, v⟫_𝕜` is continuous on `G`. -/
@[fun_prop]
theorem IsJointlyContinuous.continuous_inner_apply [Monoid G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G H} (hsc : π.IsJointlyContinuous) (u v : H) :
    Continuous fun g : G ↦ ⟪π g u, v⟫_𝕜 :=
  (hsc.continuous_apply u).inner continuous_const

/-- For a strongly continuous unitary group representation `π`, the inverse orbit map
`g ↦ π g⁻¹ v` is continuous on `G` (without assuming continuity of group inversion). -/
@[fun_prop]
theorem IsUnitary.continuous_inv_orbit [Group G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary) (hsc : π.IsJointlyContinuous) (v : H) :
    Continuous fun g : G ↦ π g⁻¹ v :=
  hπ.continuous_inv_apply hsc.continuous_apply v

/-- For a strongly continuous unitary group representation on a complete Hilbert space `H`, every
adjoint orbit map `g ↦ (π g).adjoint v` is continuous on `G`. -/
@[fun_prop]
theorem IsUnitary.continuous_adjoint_apply [Group G] [TopologicalSpace G] [CompleteSpace H]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary) (hsc : π.IsJointlyContinuous) (v : H) :
    Continuous fun g : G ↦ (π g).adjoint v := by
  simpa only [hπ.adjoint_eq_inv] using hπ.continuous_inv_orbit hsc v

section TopologicalGroup

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If every orbit map `g ↦ π g v` of a unitary representation on a topological group `G` is
continuous at `1`, then `π` is jointly continuous on `G × H`. -/
theorem IsUnitary.isJointlyContinuous_of_continuousAt_one {π : ContRepresentation 𝕜 G H}
    (hπ : π.IsUnitary) (hone : ∀ v : H, ContinuousAt (fun g : G ↦ π g v) 1) :
    π.IsJointlyContinuous := by
  refine hπ.continuous_apply_prod fun v ↦ continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  have hmul : Tendsto (fun g : G ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    rw [← inv_mul_cancel g₀]
    exact (continuous_const.mul continuous_id : Continuous fun g : G ↦ g₀⁻¹ * g).tendsto g₀
  have h1 : Tendsto (fun y : G ↦ π y v) (𝓝 1) (𝓝 v) := by simpa using (hone v).tendsto
  refine (((π g₀).continuous.tendsto v).comp (h1.comp hmul)).congr fun g ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    mul_inv_cancel_left]

/-- For a unitary representation of a topological group `G` on an inner product space `H`, strong
continuity is equivalent to continuity of every orbit map `g ↦ π g v` at `1`. -/
theorem IsUnitary.isJointlyContinuous_iff_forall_continuousAt_one {π : ContRepresentation 𝕜 G H}
    (hπ : π.IsUnitary) :
    π.IsJointlyContinuous ↔ ∀ v : H, ContinuousAt (fun g : G ↦ π g v) 1 :=
  ⟨fun h v ↦ h.continuousAt_one v, hπ.isJointlyContinuous_of_continuousAt_one⟩

/-- For a unitary representation `π` of a topological group whose orbit maps `g ↦ π g w` are
continuous at `1`, every matrix coefficient `g ↦ ⟪π g u, v⟫_𝕜` is continuous on `G`. -/
theorem IsUnitary.continuous_inner_apply {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary)
    (hone : ∀ w : H, ContinuousAt (fun g : G ↦ π g w) 1) (u v : H) :
    Continuous fun g : G ↦ ⟪π g u, v⟫_𝕜 :=
  ((hπ.isJointlyContinuous_of_continuousAt_one hone).continuous_apply u).inner continuous_const

/-- Five-way equivalence of unitary strong continuity on a topological group `G`:
1. `π` is strongly (jointly) continuous on `G × H`;
2. `(g, w) ↦ π g w` is continuous at `(1, v)` for every `v : H`;
3. every orbit map `g ↦ π g v` is continuous on `G`;
4. every orbit map `g ↦ π g v` is continuous at `1 : G`;
5. every real diagonal matrix coefficient `g ↦ RCLike.re ⟪π g v, v⟫_𝕜` is continuous at `1 : G`. -/
theorem IsUnitary.tfae_isJointlyContinuous {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary) :
    List.TFAE
      [π.IsJointlyContinuous,
       ∀ v : H, ContinuousAt (fun p : G × H ↦ π p.1 p.2) (1, v),
       ∀ v : H, Continuous fun g : G ↦ π g v,
       ∀ v : H, ContinuousAt (fun g : G ↦ π g v) 1,
       ∀ v : H, ContinuousAt (fun g : G ↦ RCLike.re ⟪π g v, v⟫_𝕜) 1] := by
  tfae_have 1 → 2 := fun h v ↦ h.continuousAt
  tfae_have 2 → 4 := fun h v ↦
    ContinuousAt.comp (f := fun g : G ↦ (g, v)) (h v) (continuousAt_id.prodMk continuousAt_const)
  tfae_have 4 → 5 := fun h v ↦ (hπ.continuousAt_one_iff_re_inner v).mp (h v)
  tfae_have 5 → 4 := fun h v ↦ (hπ.continuousAt_one_iff_re_inner v).mpr (h v)
  tfae_have 4 → 1 := hπ.isJointlyContinuous_of_continuousAt_one
  tfae_have 1 → 3 := fun h v ↦ h.continuous_apply v
  tfae_have 3 → 4 := fun h v ↦ (h v).continuousAt
  tfae_finish

end TopologicalGroup

section DoubleCosetOrbitCover

variable [Group G]

/-- Double-coset matrix-coefficient perturbation bound for a unitary group representation `π`:
`‖⟪π (s * g * t) η, ζ⟫_𝕜 - ⟪π g η, ζ⟫_𝕜‖ ≤ ‖π t η - η‖ * ‖ζ‖ + ‖η‖ * ‖π s⁻¹ ζ - ζ‖`. -/
theorem IsUnitary.norm_inner_mul_mul_sub_le {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary)
    (g s t : G) (η ζ : H) :
    ‖⟪π (s * g * t) η, ζ⟫_𝕜 - ⟪π g η, ζ⟫_𝕜‖ ≤
      ‖π t η - η‖ * ‖ζ‖ + ‖η‖ * ‖π s⁻¹ ζ - ζ‖ := by
  have hmul_apply : ∀ a b : G, ∀ v : H, π (a * b) v = π a (π b v) := fun a b v ↦ by
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have h1 : ⟪π (s * g * t) η, ζ⟫_𝕜 - ⟪π g η, ζ⟫_𝕜 =
      ⟪π g (π t η - η), π s⁻¹ ζ⟫_𝕜 + ⟪π g η, π s⁻¹ ζ - ζ⟫_𝕜 := by
    rw [mul_assoc, hmul_apply, hmul_apply, hπ.inner_map_left s, map_sub,
      inner_sub_left, inner_sub_right]
    ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      ‖⟪π g (π t η - η), π s⁻¹ ζ⟫_𝕜‖
        ≤ ‖π g (π t η - η)‖ * ‖π s⁻¹ ζ‖ := norm_inner_le_norm _ _
      _ = ‖π t η - η‖ * ‖ζ‖ := by rw [hπ.norm_map, hπ.norm_map]
  · calc
      ‖⟪π g η, π s⁻¹ ζ - ζ⟫_𝕜‖
        ≤ ‖π g η‖ * ‖π s⁻¹ ζ - ζ‖ := norm_inner_le_norm _ _
      _ = ‖η‖ * ‖π s⁻¹ ζ - ζ‖ := by rw [hπ.norm_map]

/-- Right-coset matrix-coefficient perturbation bound for a unitary group representation `π`. -/
theorem IsUnitary.norm_inner_mul_sub_le_right {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary)
    (g t : G) (η ζ : H) :
    ‖⟪π (g * t) η, ζ⟫_𝕜 - ⟪π g η, ζ⟫_𝕜‖ ≤ ‖π t η - η‖ * ‖ζ‖ := by
  simpa using hπ.norm_inner_mul_mul_sub_le g 1 t η ζ

/-- Left-coset matrix-coefficient perturbation bound for a unitary group representation `π`. -/
theorem IsUnitary.norm_inner_mul_sub_le_left {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary)
    (g s : G) (η ζ : H) :
    ‖⟪π (s * g) η, ζ⟫_𝕜 - ⟪π g η, ζ⟫_𝕜‖ ≤ ‖η‖ * ‖π s⁻¹ ζ - ζ‖ := by
  simpa using hπ.norm_inner_mul_mul_sub_le g s 1 η ζ

/-- Separable orbit covering: for any unitary representation `π` of a group `G` on a separable
inner product space `H`, every vector `η : H` and radius `r > 0` admit a sequence `s : ℕ → G` such
that `G = ⋃ n, s n • {g : G | ‖π g η - η‖ < r}`. -/
theorem IsUnitary.exists_orbit_ball_iUnion_eq_univ [TopologicalSpace.SeparableSpace H]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsUnitary) (η : H) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℕ → G, (⋃ n : ℕ, s n • {g : G | ‖π g η - η‖ < r}) = Set.univ := by
  let Orb : Set H := Set.range fun g : G ↦ π g η
  have : Nonempty Orb := ⟨⟨η, 1, by simp⟩⟩
  have : TopologicalSpace.SeparableSpace Orb := Topology.IsEmbedding.subtypeVal.separableSpace
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq Orb
  choose s hs using fun n : ℕ ↦ (u n).property
  refine ⟨s, eq_univ_iff_forall.mpr fun g ↦ mem_iUnion.mpr ?_⟩
  have h_ball_open : IsOpen ((↑) ⁻¹' Metric.ball (π g η) r : Set Orb) :=
    Metric.isOpen_ball.preimage continuous_subtypeVal
  have h_ball_ne : ((↑) ⁻¹' Metric.ball (π g η) r : Set Orb).Nonempty :=
    ⟨⟨π g η, g, rfl⟩, Metric.mem_ball_self hr⟩
  obtain ⟨y, hy_ball, ⟨n, rfl⟩⟩ := hu_dense.inter_open_nonempty _ h_ball_open h_ball_ne
  refine ⟨n, ?_⟩
  rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_ofPred_eq]
  have hdist : ‖π (s n) η - π g η‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm, hs n] using hy_ball
  rwa [← hπ.norm_map (s n) (π ((s n)⁻¹ * g) η - η), map_sub, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel_left, norm_sub_rev]

end DoubleCosetOrbitCover

end UnitaryStrongContinuity

/-! ### Koopman `ℓ²` permutation representation and strong continuity witnesses -/

section LpPermutationWitnesses

private lemma two_ennreal_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp

private lemma memℓp_comp_inv_smul {𝕜 G α : Type*} [RCLike 𝕜] [Group G] [MulAction G α]
    (g : G) (f : lp (fun _ : α ↦ 𝕜) 2) :
    Memℓp (fun a : α ↦ f (g⁻¹ • a)) 2 := by
  rw [memℓp_gen_iff two_ennreal_toReal_pos]
  exact (Equiv.summable_iff (f := fun a : α ↦ ‖f a‖ ^ (2 : ℝ≥0∞).toReal)
    (MulAction.toPerm g⁻¹)).mpr ((lp.memℓp f).summable two_ennreal_toReal_pos)

private noncomputable def lpPermLinearIsometry {𝕜 G α : Type*} [RCLike 𝕜] [Group G]
    [MulAction G α] (g : G) :
    lp (fun _ : α ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : α ↦ 𝕜) 2 where
  toFun f := ⟨fun a ↦ f (g⁻¹ • a), memℓp_comp_inv_smul g f⟩
  map_add' _ _ := by ext a; rfl
  map_smul' _ _ := by ext a; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_ennreal_toReal_pos, lp.norm_eq_tsum_rpow two_ennreal_toReal_pos]
    exact congrArg (· ^ _)
      (Equiv.tsum_eq (MulAction.toPerm g⁻¹) (fun a : α ↦ ‖f a‖ ^ (2 : ℝ≥0∞).toReal))

/-- The Koopman unitary permutation representation of a group `G` acting on a type `α` on the
Hilbert space `lp (fun _ : α ↦ 𝕜) 2`, acting via `(lpPerm 𝕜 G α g f) a = f (g⁻¹ • a)`. -/
noncomputable def lpPerm (𝕜 G α : Type*) [RCLike 𝕜] [Group G] [MulAction G α] :
    ContRepresentation 𝕜 G (lp (fun _ : α ↦ 𝕜) 2) :=
  .ofMonoidHom
    { toFun g := (lpPermLinearIsometry g).toContinuousLinearMap
      map_one' := by ext f a; simp [lpPermLinearIsometry]
      map_mul' g h := by ext f a; simp [lpPermLinearIsometry, mul_smul] }

/-- Definitional unfolding of `ContRepresentation.lpPerm`. -/
lemma lpPerm_def (𝕜 G α : Type*) [RCLike 𝕜] [Group G] [MulAction G α] (g : G)
    (f : lp (fun _ : α ↦ 𝕜) 2) :
    (lpPerm 𝕜 G α g f : α → 𝕜) = fun a ↦ f (g⁻¹ • a) := by
  rw [lpPerm]; rfl

/-- Pointwise evaluation formula for `ContRepresentation.lpPerm`. -/
@[simp, grind =]
lemma lpPerm_apply_apply {𝕜 G α : Type*} [RCLike 𝕜] [Group G] [MulAction G α]
    (g : G) (f : lp (fun _ : α ↦ 𝕜) 2) (a : α) :
    (lpPerm 𝕜 G α g f : α → 𝕜) a = f (g⁻¹ • a) := by
  rw [lpPerm_def]

/-- The Koopman permutation representation `lpPerm 𝕜 G α` is unitary. -/
theorem isUnitary_lpPerm (𝕜 G α : Type*) [RCLike 𝕜] [Group G] [MulAction G α] :
    (lpPerm 𝕜 G α).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g f ↦ (lpPermLinearIsometry g).norm_map f

/-- Under `lpPerm 𝕜 G α`, `g` maps `lp.single 2 a c` to `lp.single 2 (g • a) c`. -/
@[simp]
lemma lpPerm_single {𝕜 G α : Type*} [RCLike 𝕜] [Group G] [MulAction G α] [DecidableEq α]
    (g : G) (a : α) (c : 𝕜) :
    lpPerm 𝕜 G α g (lp.single 2 a c) = lp.single 2 (g • a) c := by
  ext x
  rw [lpPerm_apply_apply, lp.single_apply, lp.single_apply]
  by_cases hx : x = g • a
  · subst hx; simp
  · simp [hx, show g⁻¹ • x ≠ a from fun h ↦ hx (by rw [← h, smul_inv_smul])]

/-- Non-trivial action witness: `lpPerm 𝕜 (Equiv.Perm (Fin 2)) (Fin 2)` acts non-trivially at the
transposition `Equiv.swap 0 1`. -/
theorem lpPerm_swap_ne_id (𝕜 : Type*) [RCLike 𝕜] :
    lpPerm 𝕜 (Equiv.Perm (Fin 2)) (Fin 2) (Equiv.swap (0 : Fin 2) 1) ≠
      ContinuousLinearMap.id 𝕜 (lp (fun _ : Fin 2 ↦ 𝕜) 2) := by
  intro h
  have h1 := congrArg (fun u : lp (fun _ : Fin 2 ↦ 𝕜) 2 ↦ (u : Fin 2 → 𝕜) 0)
    (DFunLike.congr_fun h (lp.single 2 (0 : Fin 2) (1 : 𝕜)))
  rw [lpPerm_single, ContinuousLinearMap.id_apply, Equiv.Perm.smul_def,
    Equiv.swap_apply_left, lp.single_apply, lp.single_apply] at h1
  simp at h1

/-- One-dimensional continuous unitary additive character representation of `Multiplicative ℝ` on
`ℂ` with frequency `ξ : ℝ`, acting via `g ↦ exp (i * ξ * toAdd g) • id`. -/
noncomputable def expAddCharRep (ξ : ℝ) : ContRepresentation ℂ (Multiplicative ℝ) ℂ :=
  .ofMonoidHom
    { toFun g := Complex.exp (↑(ξ * Multiplicative.toAdd g) * Complex.I) •
        ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' g h := by ext; simp [mul_add, Complex.ofReal_add, Complex.exp_add, mul_comm] }

/-- Definitional unfolding of `ContRepresentation.expAddCharRep`. -/
lemma expAddCharRep_def (ξ : ℝ) (g : Multiplicative ℝ) :
    expAddCharRep ξ g =
      Complex.exp (↑(ξ * Multiplicative.toAdd g) * Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
  rw [expAddCharRep]; rfl

/-- Pointwise evaluation formula for `ContRepresentation.expAddCharRep`. -/
@[simp, grind =]
lemma expAddCharRep_apply (ξ : ℝ) (g : Multiplicative ℝ) (z : ℂ) :
    expAddCharRep ξ g z = Complex.exp (↑(ξ * Multiplicative.toAdd g) * Complex.I) * z := by
  rw [expAddCharRep_def]; rfl

/-- Every additive character representation `expAddCharRep ξ` is unitary. -/
theorem isUnitary_expAddCharRep (ξ : ℝ) : (expAddCharRep ξ).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g z ↦ by
    rw [expAddCharRep_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Every additive character representation `expAddCharRep ξ` is operator-norm continuous. -/
theorem continuous_expAddCharRep (ξ : ℝ) : Continuous (expAddCharRep ξ) := by
  have htoAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
  have hscalar : Continuous fun g : Multiplicative ℝ ↦
      Complex.exp (↑(ξ * Multiplicative.toAdd g) * Complex.I) := by fun_prop
  exact (hscalar.smul continuous_const).congr fun g ↦ (expAddCharRep_def ξ g).symm

/-- Positive strong continuity witness: `expAddCharRep ξ` is strongly continuous on
`Multiplicative ℝ`. -/
theorem isJointlyContinuous_expAddCharRep (ξ : ℝ) :
    (expAddCharRep ξ).IsJointlyContinuous :=
  IsJointlyContinuous.of_continuous (continuous_expAddCharRep ξ)

/-- Non-identity operator witness for `expAddCharRep`: at frequency `1` and `Real.pi`, the operator
is `-id ≠ id`. -/
theorem expAddCharRep_one_pi_ne_id :
    expAddCharRep 1 (Multiplicative.ofAdd Real.pi) ≠ ContinuousLinearMap.id ℂ ℂ := by
  intro h
  have h1 := DFunLike.congr_fun h (1 : ℂ)
  rw [expAddCharRep_apply, toAdd_ofAdd, one_mul, mul_one, Complex.exp_pi_mul_I,
    ContinuousLinearMap.id_apply] at h1
  norm_num at h1

/-- Negative strong continuity witness: the regular Koopman translation representation of Euclidean
`Multiplicative ℝ` on the uncountable discrete Hilbert space `lp (fun _ : Multiplicative ℝ ↦ 𝕜) 2`
is unitary yet *not* strongly continuous. -/
theorem not_isJointlyContinuous_lpPerm_real (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (lpPerm 𝕜 (Multiplicative ℝ) (Multiplicative ℝ)).IsJointlyContinuous := by
  classical
  intro hsc
  let e₁ : lp (fun _ : Multiplicative ℝ ↦ 𝕜) 2 := lp.single 2 (1 : Multiplicative ℝ) (1 : 𝕜)
  have hcont := Metric.tendsto_nhds.mp (hsc.continuousAt_one e₁).tendsto (1 / 2 : ℝ) (by norm_num)
  have hseq : Tendsto (fun n : ℕ ↦ Multiplicative.ofAdd (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (1 : Multiplicative ℝ)) :=
    continuous_ofAdd.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := (hseq.eventually hcont).exists
  let g : Multiplicative ℝ := Multiplicative.ofAdd (1 / ((N : ℝ) + 1))
  have hne : (1 : Multiplicative ℝ) ≠ g := fun h0 ↦
    (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1)).ne (congrArg Multiplicative.toAdd h0)
  have hlt : dist (lpPerm 𝕜 (Multiplicative ℝ) (Multiplicative ℝ) g e₁)
      (lpPerm 𝕜 (Multiplicative ℝ) (Multiplicative ℝ) 1 e₁) < 1 / 2 := hN
  rw [dist_eq_norm, map_one, one_apply_eq_self, lpPerm_single, smul_eq_mul, mul_one] at hlt
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (lp.single 2 g (1 : 𝕜) - e₁) (1 : Multiplicative ℝ)
  have heval : ((lp.single 2 g (1 : 𝕜) - e₁ : lp (fun _ : Multiplicative ℝ ↦ 𝕜) 2) :
      Multiplicative ℝ → 𝕜) 1 = -(1 : 𝕜) := by simp [e₁, lp.single_apply, Pi.single_eq_of_ne hne]
  rw [heval, norm_neg, norm_one] at hle
  linarith

end LpPermutationWitnesses

/-! ### Topological irreducibility -/

section TopologicalIrreducibility

section General

variable {R G E F : Type*} [Ring R] [Monoid G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module R F]

/-- A continuous representation `π : ContRepresentation R G E` is *topologically irreducible* if
`E` is nontrivial and every closed `π`-invariant `R`-submodule `W ≤ E` satisfies `W = ⊥ ∨ W = ⊤`. -/
def IsTopIrreducible (π : ContRepresentation R G E) : Prop :=
  Nontrivial E ∧
    ∀ W : Submodule R E, IsClosed (W : Set E) → (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Definitional characterization of `ContRepresentation.IsTopIrreducible`. -/
@[simp, grind =]
lemma isTopIrreducible_iff {π : ContRepresentation R G E} :
    π.IsTopIrreducible ↔ Nontrivial E ∧
      ∀ W : Submodule R E, IsClosed (W : Set E) → (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- A topologically irreducible representation has a nontrivial carrier. -/
theorem IsTopIrreducible.nontrivial {π : ContRepresentation R G E} (hπ : π.IsTopIrreducible) :
    Nontrivial E :=
  hπ.1

/-- Closed invariant submodule dichotomy for a topologically irreducible representation. -/
theorem IsTopIrreducible.eq_bot_or_eq_top {π : ContRepresentation R G E}
    (hπ : π.IsTopIrreducible) {W : Submodule R E} (hclosed : IsClosed (W : Set E))
    (hinv : ∀ g, ∀ w ∈ W, π g w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  hπ.2 W hclosed hinv

/-- Transporting topological irreducibility along a continuous linear representation equivalence. -/
theorem Equiv.isTopIrreducible_mp {π : ContRepresentation R G E} {ρ : ContRepresentation R G F}
    (e : π.Equiv ρ) (hπ : π.IsTopIrreducible) :
    ρ.IsTopIrreducible := by
  rcases hπ with ⟨hnt, hdich⟩
  have : Nontrivial E := hnt
  refine ⟨e.toContinuousLinearEquiv.symm.toEquiv.nontrivial, fun W hW_closed hW_inv ↦ ?_⟩
  let W' : Submodule R E := W.comap (e.toContinuousLinearEquiv : E →ₗ[R] F)
  have hW'_closed : IsClosed (W' : Set E) :=
    hW_closed.preimage e.toContinuousLinearEquiv.continuous
  have hW'_inv : ∀ g, ∀ v ∈ W', π g v ∈ W' := fun g v hv ↦ by
    change e (π g v) ∈ W
    rw [show e (π g v) = ρ g (e v) from e.toContIntertwiningMap.isIntertwining g v]
    exact hW_inv g (e v) hv
  have hmap : W'.map (e.toContinuousLinearEquiv : E →ₗ[R] F) = W :=
    Submodule.map_comap_eq_of_surjective e.toContinuousLinearEquiv.surjective W
  rcases hdich W' hW'_closed hW'_inv with hbot | htop
  · exact Or.inl (by rw [← hmap, hbot, Submodule.map_bot])
  · exact Or.inr (by rw [← hmap, htop, Submodule.map_top, LinearEquiv.range])

/-- Topological irreducibility is preserved under continuous linear representation equivalences. -/
theorem Equiv.isTopIrreducible_iff {π : ContRepresentation R G E} {ρ : ContRepresentation R G F}
    (e : π.Equiv ρ) :
    π.IsTopIrreducible ↔ ρ.IsTopIrreducible :=
  ⟨e.isTopIrreducible_mp, e.symm.isTopIrreducible_mp⟩

/-- No representation on a subsingleton module is topologically irreducible. -/
theorem not_isTopIrreducible_of_subsingleton [Subsingleton E] (π : ContRepresentation R G E) :
    ¬ π.IsTopIrreducible := fun h ↦ by
  have := h.nontrivial
  exact false_of_nontrivial_of_subsingleton E

/-- Zero-space vacuity contrast: on a subsingleton module `E`, every `π`-invariant submodule
satisfies `W = ⊥ ∨ W = ⊤` vacuously even though `π.IsTopIrreducible` fails. -/
theorem subsingleton_invariant_dichotomy [Subsingleton E] (π : ContRepresentation R G E) :
    (∀ W : Submodule R E, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤) ∧ ¬ π.IsTopIrreducible :=
  ⟨fun W _ ↦ Or.inl (Subsingleton.elim W ⊥), not_isTopIrreducible_of_subsingleton π⟩

end General

section NormedFiniteDimensional

/-- Transporting along a continuous linear equivalence `e : E ≃L[𝕜] F` preserves topological
irreducibility. -/
theorem IsTopIrreducible.congr {𝕜 G E F : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {π : ContRepresentation 𝕜 G E} (hπ : π.IsTopIrreducible) (e : E ≃L[𝕜] F) :
    (ContinuousLinearEquiv.congr e π).IsTopIrreducible :=
  (π.congrEquiv e).isTopIrreducible_iff.mp hπ

/-- Every algebraically irreducible continuous representation over a field is topologically
irreducible. -/
theorem IsTopIrreducible.of_isIrreducible {𝕜 G E : Type*} [Field 𝕜] [Monoid G]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
    {π : ContRepresentation 𝕜 G E} (hπ : π.toRepresentation.IsIrreducible) :
    π.IsTopIrreducible := by
  refine ⟨hπ.nontrivial, fun W _ hinv ↦ ?_⟩
  let σ : Subrepresentation π.toRepresentation :=
    { toSubmodule := W, apply_mem_toSubmodule := fun g v hv ↦ hinv g v hv }
  have : π.toRepresentation.IsIrreducible := hπ
  rcases IsSimpleOrder.eq_bot_or_eq_top σ with hbot | htop
  · exact Or.inl (by simpa using congrArg Subrepresentation.toSubmodule hbot)
  · exact Or.inr (by simpa using congrArg Subrepresentation.toSubmodule htop)

/-- On any finite-dimensional Hausdorff topological vector space `E` over a complete nontrivially
normed field `𝕜`, every `𝕜`-subspace is closed, so topological irreducibility coincides with
algebraic irreducibility (`π.toRepresentation.IsIrreducible`). -/
theorem isTopIrreducible_iff_isIrreducible {𝕜 G E : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
    (π : ContRepresentation 𝕜 G E) :
    π.IsTopIrreducible ↔ π.toRepresentation.IsIrreducible := by
  refine ⟨fun ⟨hnt, hdich⟩ ↦ ?_, IsTopIrreducible.of_isIrreducible⟩
  have : Nontrivial E := hnt
  refine { eq_bot_or_eq_top := fun σ ↦ ?_ }
  rcases hdich σ.toSubmodule σ.toSubmodule.isClosed_of_finiteDimensional
    (fun g w hw ↦ σ.apply_mem_toSubmodule g hw) with hbot | htop
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (hbot.trans Subrepresentation.toSubmodule_bot.symm))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (htop.trans Subrepresentation.toSubmodule_top.symm))

/-- Every continuous representation on a `1`-dimensional normed field `𝕜` over itself is
topologically irreducible. -/
theorem isTopIrreducible_self {𝕜 G : Type*} [NormedField 𝕜] [Monoid G]
    (π : ContRepresentation 𝕜 G 𝕜) :
    π.IsTopIrreducible :=
  IsTopIrreducible.of_isIrreducible
    (Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self 𝕜))

/-- Positive `[Nontrivial]` witness: every additive character representation `expAddCharRep ξ` on
`ℂ` is topologically irreducible. -/
theorem isTopIrreducible_expAddCharRep (ξ : ℝ) : (expAddCharRep ξ).IsTopIrreducible :=
  isTopIrreducible_self (expAddCharRep ξ)

/-- Negative `[Nontrivial]` witness: the trivial representation of any monoid `G` on the
`2`-dimensional Hilbert space `EuclideanSpace 𝕜 (Fin 2)` is reducible. -/
theorem not_isTopIrreducible_trivial_euclideanFinTwo (𝕜 G : Type*) [RCLike 𝕜] [Monoid G] :
    ¬ (ContRepresentation.trivial 𝕜 G (EuclideanSpace 𝕜 (Fin 2))).IsTopIrreducible := by
  intro hirr
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀}
  rcases hirr.eq_bot_or_eq_top W.isClosed_of_finiteDimensional (fun _ _ hw ↦ hw) with hbot | htop
  · have hm : e₀ ∈ (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton e₀)
    rw [Submodule.mem_bot] at hm
    have h0 : e₀ 0 = 0 := by rw [hm]; simp
    simp [e₀] at h0
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e₁ ∈ W)
    have hc1 := congrArg (fun u : EuclideanSpace 𝕜 (Fin 2) ↦ u 1) hc
    simp [e₀, e₁] at hc1

end NormedFiniteDimensional

end TopologicalIrreducibility

end ContRepresentation

/-! ### The Cantor sign-shift topological group and infinite-dimensional counterexample -/

/-- Locally compact topological group `(ℤ → Bool) ⋊ ℤ` of Cantor coordinate sign-flips and integer
translations acting on `ℤ`, with group law
`(s₁, k₁) * (s₂, k₂) = (n ↦ bne (s₁ n) (s₂ (n - k₁)), k₁ + k₂)`. -/
@[ext]
structure CantorSignShiftGroup where
  /-- Coordinate sign-flip configuration in the Cantor space `ℤ → Bool`. -/
  sign : ℤ → Bool
  /-- Integer translation offset in `ℤ`. -/
  shift : ℤ

namespace CantorSignShiftGroup

/-- Sign projection of `CantorSignShiftGroup.mk`. -/
@[simp] lemma mk_sign (sign : ℤ → Bool) (shift : ℤ) : (mk sign shift).sign = sign := rfl

/-- Shift projection of `CantorSignShiftGroup.mk`. -/
@[simp] lemma mk_shift (sign : ℤ → Bool) (shift : ℤ) : (mk sign shift).shift = shift := rfl

/-- Identity element `(fun _ ↦ false, 0)` of `CantorSignShiftGroup`. -/
instance instOne : One CantorSignShiftGroup where one := ⟨fun _ ↦ false, 0⟩

/-- Semidirect product multiplication on `CantorSignShiftGroup`. -/
instance instMul : Mul CantorSignShiftGroup where
  mul g h := ⟨fun n ↦ bne (g.sign n) (h.sign (n - g.shift)), g.shift + h.shift⟩

/-- Semidirect product inversion `(s, k)⁻¹ = (n ↦ s (n + k), -k)` on `CantorSignShiftGroup`. -/
instance instInv : Inv CantorSignShiftGroup where
  inv g := ⟨fun n ↦ g.sign (n + g.shift), -g.shift⟩

/-- Sign coordinate of `1 : CantorSignShiftGroup`. -/
@[simp, grind =] lemma one_sign (n : ℤ) : (1 : CantorSignShiftGroup).sign n = false := rfl

/-- Shift coordinate of `1 : CantorSignShiftGroup`. -/
@[simp, grind =] lemma one_shift : (1 : CantorSignShiftGroup).shift = 0 := rfl

/-- Sign coordinate of a product in `CantorSignShiftGroup`. -/
@[simp, grind =] lemma mul_sign (g h : CantorSignShiftGroup) (n : ℤ) :
    (g * h).sign n = bne (g.sign n) (h.sign (n - g.shift)) := rfl

/-- Shift coordinate of a product in `CantorSignShiftGroup`. -/
@[simp, grind =] lemma mul_shift (g h : CantorSignShiftGroup) :
    (g * h).shift = g.shift + h.shift := rfl

/-- Sign coordinate of an inverse in `CantorSignShiftGroup`. -/
@[simp, grind =] lemma inv_sign (g : CantorSignShiftGroup) (n : ℤ) :
    g⁻¹.sign n = g.sign (n + g.shift) := rfl

/-- Shift coordinate of an inverse in `CantorSignShiftGroup`. -/
@[simp, grind =] lemma inv_shift (g : CantorSignShiftGroup) : g⁻¹.shift = -g.shift := rfl

/-- Group structure on `CantorSignShiftGroup`. -/
instance instGroup : Group CantorSignShiftGroup where
  mul_assoc a b c := by
    ext n
    · simp only [mul_sign, mul_shift]
      rw [show n - a.shift - b.shift = n - (a.shift + b.shift) by ring, Bool.bne_assoc]
    · exact add_assoc _ _ _
  one_mul a := by ext n <;> simp
  mul_one a := by ext n <;> simp
  inv_mul_cancel a := by ext n <;> simp

/-- `CantorSignShiftGroup` is nontrivial. -/
instance instNontrivial : Nontrivial CantorSignShiftGroup :=
  ⟨⟨1, ⟨fun _ ↦ false, 1⟩, fun h ↦ by simpa using congrArg shift h⟩⟩

/-- Product topology on `CantorSignShiftGroup` induced from `(ℤ → Bool) × ℤ` (compact Cantor
topology on signs and discrete topology on integer shifts). -/
instance instTopologicalSpace : TopologicalSpace CantorSignShiftGroup :=
  TopologicalSpace.induced (fun g ↦ (g.sign, g.shift)) inferInstance

private lemma isInducing_prod :
    Topology.IsInducing (fun g : CantorSignShiftGroup ↦ (g.sign, g.shift)) := ⟨rfl⟩

/-- Continuity of the sign-configuration projection `CantorSignShiftGroup → (ℤ → Bool)`. -/
theorem continuous_sign : Continuous CantorSignShiftGroup.sign := isInducing_prod.continuous.fst

/-- Continuity of the integer-shift projection `CantorSignShiftGroup → ℤ`. -/
theorem continuous_shift : Continuous CantorSignShiftGroup.shift := isInducing_prod.continuous.snd

/-- The shift coordinate is locally constant in `CantorSignShiftGroup`. -/
theorem eventually_shift_eq (g₀ : CantorSignShiftGroup) :
    ∀ᶠ g : CantorSignShiftGroup in 𝓝 g₀, g.shift = g₀.shift :=
  continuous_shift.continuousAt.eventually
    (IsOpen.mem_nhds (isOpen_discrete ({g₀.shift} : Set ℤ)) rfl)

/-- `CantorSignShiftGroup` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup CantorSignShiftGroup where
  continuous_mul := by
    rw [isInducing_prod.continuous_iff]
    refine Continuous.prodMk ?_
      ((continuous_shift.comp continuous_fst).add (continuous_shift.comp continuous_snd))
    rw [continuous_pi_iff]
    intro n
    have h1 : Continuous fun p : CantorSignShiftGroup × CantorSignShiftGroup ↦ p.1.sign n :=
      (continuous_apply n).comp (continuous_sign.comp continuous_fst)
    have h2 : Continuous fun p : CantorSignShiftGroup × CantorSignShiftGroup ↦
        p.2.sign (n - p.1.shift) := by
      refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
      have hev : (fun p : CantorSignShiftGroup × CantorSignShiftGroup ↦
          p.2.sign (n - p.1.shift)) =ᶠ[𝓝 p₀] fun p ↦ p.2.sign (n - p₀.1.shift) :=
        (continuous_fst.continuousAt.eventually (eventually_shift_eq p₀.1)).mono
          fun p hp ↦ congrArg (fun k ↦ p.2.sign (n - k)) hp
      exact (((continuous_apply (n - p₀.1.shift)).comp
        (continuous_sign.comp continuous_snd)).continuousAt).congr hev.symm
    exact (continuous_of_discreteTopology (f := fun q : Bool × Bool ↦ bne q.1 q.2)).comp
      (h1.prodMk h2)
  continuous_inv := by
    rw [isInducing_prod.continuous_iff]
    refine Continuous.prodMk ?_ continuous_shift.neg
    rw [continuous_pi_iff]
    intro n
    refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
    have hev : (fun g : CantorSignShiftGroup ↦ g.sign (n + g.shift)) =ᶠ[𝓝 g₀]
        fun g ↦ g.sign (n + g₀.shift) :=
      (eventually_shift_eq g₀).mono fun g hg ↦ congrArg (fun k ↦ g.sign (n + k)) hg
    exact (((continuous_apply (n + g₀.shift)).comp continuous_sign).continuousAt).congr hev.symm

end CantorSignShiftGroup

namespace ContRepresentation

section CantorSignShift

/-- Canonical unit coordinate basis vector `δ_n` in `lp (fun _ : ℤ ↦ 𝕜) 2`. -/
noncomputable def lpIntBasisVec (𝕜 : Type*) [RCLike 𝕜] (n : ℤ) :
    lp (fun _ : ℤ ↦ 𝕜) 2 :=
  lp.single (E := fun _ : ℤ ↦ 𝕜) 2 n (1 : 𝕜)

/-- Definitional unfolding of `ContRepresentation.lpIntBasisVec`. -/
lemma lpIntBasisVec_def (𝕜 : Type*) [RCLike 𝕜] (n : ℤ) :
    lpIntBasisVec 𝕜 n = lp.single (E := fun _ : ℤ ↦ 𝕜) 2 n (1 : 𝕜) := by rw [lpIntBasisVec]

/-- Coordinate evaluation of `lpIntBasisVec 𝕜 n` at `m : ℤ`. -/
@[simp, grind =]
lemma lpIntBasisVec_apply (𝕜 : Type*) [RCLike 𝕜] (n m : ℤ) :
    (lpIntBasisVec 𝕜 n : ℤ → 𝕜) m = (Pi.single n (1 : 𝕜) : ℤ → 𝕜) m := by
  rw [lpIntBasisVec_def]; rfl

/-- Each coordinate basis vector `lpIntBasisVec 𝕜 n` has unit `ℓ²`-norm. -/
@[simp]
lemma norm_lpIntBasisVec (𝕜 : Type*) [RCLike 𝕜] (n : ℤ) :
    ‖lpIntBasisVec 𝕜 n‖ = 1 := by simp [lpIntBasisVec_def, lp.norm_single]

/-- Dense `𝕜`-submodule of `lp (fun _ : ℤ ↦ 𝕜) 2` spanned by the coordinate basis vectors
`lpIntBasisVec 𝕜 n` (`n : ℤ`), consisting of all finitely supported sequences. -/
noncomputable def lpIntFiniteSupportSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (lp (fun _ : ℤ ↦ 𝕜) 2) :=
  Submodule.span 𝕜 (Set.range (lpIntBasisVec 𝕜))

/-- Definitional unfolding of `ContRepresentation.lpIntFiniteSupportSubmodule`. -/
lemma lpIntFiniteSupportSubmodule_def (𝕜 : Type*) [RCLike 𝕜] :
    lpIntFiniteSupportSubmodule 𝕜 = Submodule.span 𝕜 (Set.range (lpIntBasisVec 𝕜)) := by
  rw [lpIntFiniteSupportSubmodule]

/-- Every coordinate basis vector `lpIntBasisVec 𝕜 n` lies in `lpIntFiniteSupportSubmodule 𝕜`. -/
lemma lpIntBasisVec_mem_lpIntFiniteSupportSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℤ) :
    lpIntBasisVec 𝕜 n ∈ lpIntFiniteSupportSubmodule 𝕜 :=
  Submodule.subset_span ⟨n, rfl⟩

/-- Every single-coordinate sequence `lp.single 2 n c` lies in `lpIntFiniteSupportSubmodule 𝕜`. -/
lemma single_mem_lpIntFiniteSupportSubmodule {𝕜 : Type*} [RCLike 𝕜] (n : ℤ) (c : 𝕜) :
    lp.single (E := fun _ : ℤ ↦ 𝕜) 2 n c ∈ lpIntFiniteSupportSubmodule 𝕜 := by
  have hsmul : c • lpIntBasisVec 𝕜 n = lp.single (E := fun _ : ℤ ↦ 𝕜) 2 n c := by
    ext m; simp [lpIntBasisVec_apply, lp.single_apply, Pi.single_apply]
  exact hsmul ▸ (lpIntFiniteSupportSubmodule 𝕜).smul_mem c
    (lpIntBasisVec_mem_lpIntFiniteSupportSubmodule 𝕜 n)

/-- Membership in `lpIntFiniteSupportSubmodule 𝕜` is equivalent to having finite support. -/
@[simp, grind =]
lemma mem_lpIntFiniteSupportSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    {f : lp (fun _ : ℤ ↦ 𝕜) 2} :
    f ∈ lpIntFiniteSupportSubmodule 𝕜 ↔ (Function.support (f : ℤ → 𝕜)).Finite := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, rfl⟩
      refine (Set.finite_singleton n).subset fun m hm ↦ by_contra fun hmn ↦ ?_
      rw [Function.mem_support, lpIntBasisVec_apply] at hm
      exact hm (Pi.single_eq_of_ne hmn _)
    · rw [FunLike.coe_zero]; simp
    · intro x y _ _ hx hy
      rw [FunLike.coe_add]; exact (hx.union hy).subset (Function.support_add _ _)
    · intro c x _ hx
      rw [FunLike.coe_smul]; exact hx.subset (Function.support_const_smul_subset c _)
  · intro hfin
    classical
    let S : Finset ℤ := hfin.toFinset
    have hsum_eq : ∑ n ∈ S, (f : ℤ → 𝕜) n • lpIntBasisVec 𝕜 n = f := by
      ext m
      have hcoe : ∀ T : Finset ℤ,
          ((∑ n ∈ T, (f : ℤ → 𝕜) n • lpIntBasisVec 𝕜 n : lp (fun _ : ℤ ↦ 𝕜) 2) : ℤ → 𝕜) m =
            ∑ n ∈ T, (f : ℤ → 𝕜) n * (Pi.single n (1 : 𝕜) : ℤ → 𝕜) m := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
            smul_eq_mul, lpIntBasisVec_apply, ih, Finset.sum_insert ha]
      rw [hcoe S]
      by_cases hm : m ∈ S
      · rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm; rw [Pi.single_eq_of_ne (Ne.symm hnm), mul_zero]
        · intro hm'; exact absurd hm hm'
      · have hfm : (f : ℤ → 𝕜) m = 0 := by_contra fun hne ↦
          hm (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
        rw [hfm, Finset.sum_eq_zero]
        intro n hn
        rw [Pi.single_eq_of_ne (fun h : m = n ↦ hm (h.symm ▸ hn)), mul_zero]
    exact hsum_eq ▸ Submodule.sum_mem _ fun n _ ↦
      (lpIntFiniteSupportSubmodule 𝕜).smul_mem _
        (lpIntBasisVec_mem_lpIntFiniteSupportSubmodule 𝕜 n)

/-- The finitely supported sequence submodule in `lp (fun _ : ℤ ↦ 𝕜) 2` is nonzero (`≠ ⊥`). -/
theorem lpIntFiniteSupportSubmodule_ne_bot (𝕜 : Type*) [RCLike 𝕜] :
    lpIntFiniteSupportSubmodule 𝕜 ≠ ⊥ := fun hbot ↦ by
  have hm : lpIntBasisVec 𝕜 0 = 0 := (Submodule.mem_bot 𝕜).mp
    (hbot ▸ lpIntBasisVec_mem_lpIntFiniteSupportSubmodule 𝕜 0)
  have h0 : (lpIntBasisVec 𝕜 0 : ℤ → 𝕜) 0 = 0 := by rw [hm]; rfl
  simp at h0

private lemma memℓp_lpIntHarmonicVec (𝕜 : Type*) [RCLike 𝕜] :
    Memℓp (fun n : ℤ ↦ RCLike.ofReal (K := 𝕜) (((n.natAbs : ℝ) + 1)⁻¹)) 2 := by
  have hnat : Summable fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ 2 :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun k ↦ by push_cast; rw [inv_pow]
  have hsum : Summable fun n : ℤ ↦ (((n.natAbs : ℝ) + 1)⁻¹) ^ 2 :=
    Summable.of_nat_of_neg (hnat.congr fun _ ↦ by simp) (hnat.congr fun _ ↦ by simp)
  rw [memℓp_gen_iff two_ennreal_toReal_pos]
  refine hsum.congr fun n ↦ ?_
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, RCLike.norm_ofReal, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (n.natAbs : ℝ) + 1)]

/-- Square-summable harmonic sequence `n ↦ (|n| + 1)⁻¹` in `lp (fun _ : ℤ ↦ 𝕜) 2`. -/
noncomputable def lpIntHarmonicVec (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℤ ↦ 𝕜) 2 :=
  ⟨fun n : ℤ ↦ RCLike.ofReal (K := 𝕜) (((n.natAbs : ℝ) + 1)⁻¹), memℓp_lpIntHarmonicVec 𝕜⟩

/-- Definitional unfolding of `ContRepresentation.lpIntHarmonicVec`. -/
lemma lpIntHarmonicVec_def (𝕜 : Type*) [RCLike 𝕜] :
    (lpIntHarmonicVec 𝕜 : ℤ → 𝕜) =
      fun n : ℤ ↦ RCLike.ofReal (K := 𝕜) (((n.natAbs : ℝ) + 1)⁻¹) := by
  rw [lpIntHarmonicVec, lp.coe_mk]

/-- Coordinate evaluation of `lpIntHarmonicVec 𝕜` at `n : ℤ`. -/
@[simp, grind =]
lemma lpIntHarmonicVec_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℤ) :
    (lpIntHarmonicVec 𝕜 : ℤ → 𝕜) n = RCLike.ofReal (K := 𝕜) (((n.natAbs : ℝ) + 1)⁻¹) := by
  rw [lpIntHarmonicVec_def]

/-- The finitely supported sequence submodule in `lp (fun _ : ℤ ↦ 𝕜) 2` is proper (`≠ ⊤`). -/
theorem lpIntFiniteSupportSubmodule_ne_top (𝕜 : Type*) [RCLike 𝕜] :
    lpIntFiniteSupportSubmodule 𝕜 ≠ ⊤ := fun htop ↦ by
  have hm := mem_lpIntFiniteSupportSubmodule_iff.mp
    (htop ▸ Submodule.mem_top : lpIntHarmonicVec 𝕜 ∈ lpIntFiniteSupportSubmodule 𝕜)
  have huniv : Function.support (lpIntHarmonicVec 𝕜 : ℤ → 𝕜) = Set.univ := by
    ext n
    simp only [Function.mem_support, Set.mem_univ, iff_true, lpIntHarmonicVec_apply]
    exact (RCLike.ofReal_ne_zero (K := 𝕜)).mpr (inv_pos.mpr (by positivity)).ne'
  exact Set.infinite_univ (huniv ▸ hm)

/-- The topological closure of `lpIntFiniteSupportSubmodule 𝕜` is `⊤`. -/
theorem topologicalClosure_lpIntFiniteSupportSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    (lpIntFiniteSupportSubmodule 𝕜).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  ext n
  have h0 := (Submodule.mem_orthogonal (lpIntFiniteSupportSubmodule 𝕜) u).mp hu _
    (single_mem_lpIntFiniteSupportSubmodule n 1)
  rw [lp.inner_single_left] at h0
  simpa using h0

/-- The finitely supported sequence submodule `lpIntFiniteSupportSubmodule 𝕜` is dense in
`lp (fun _ : ℤ ↦ 𝕜) 2`. -/
theorem dense_lpIntFiniteSupportSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Dense (lpIntFiniteSupportSubmodule 𝕜 : Set (lp (fun _ : ℤ ↦ 𝕜) 2)) :=
  (lpIntFiniteSupportSubmodule 𝕜).dense_iff_topologicalClosure_eq_top.mpr
    (topologicalClosure_lpIntFiniteSupportSubmodule 𝕜)

private lemma memℓp_cantorSignShift (𝕜 : Type*) [RCLike 𝕜] (g : CantorSignShiftGroup)
    (f : lp (fun _ : ℤ ↦ 𝕜) 2) :
    Memℓp (fun n : ℤ ↦ (if g.sign n then (-1 : 𝕜) else 1) * f (n - g.shift)) 2 := by
  rw [memℓp_gen_iff two_ennreal_toReal_pos]
  refine (Equiv.summable_iff
    (f := fun n : ℤ ↦ ‖(if g.sign n then (-1 : 𝕜) else 1) * f (n - g.shift)‖ ^ (2 : ℝ≥0∞).toReal)
    (Equiv.subRight g.shift).symm).mp ?_
  refine ((lp.memℓp f).summable two_ennreal_toReal_pos).congr fun n ↦ ?_
  dsimp [Equiv.subRight]; cases g.sign (n + g.shift) <;> simp

private lemma norm_cantorSignShift_eq (𝕜 : Type*) [RCLike 𝕜] (g : CantorSignShiftGroup)
    (f : lp (fun _ : ℤ ↦ 𝕜) 2) :
    ‖(⟨fun n : ℤ ↦ (if g.sign n then (-1 : 𝕜) else 1) * f (n - g.shift),
      memℓp_cantorSignShift 𝕜 g f⟩ : lp (fun _ : ℤ ↦ 𝕜) 2)‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow two_ennreal_toReal_pos, lp.norm_eq_tsum_rpow two_ennreal_toReal_pos]
  congr 1
  rw [← Equiv.tsum_eq (Equiv.subRight g.shift).symm]
  refine tsum_congr fun n ↦ ?_
  dsimp [Equiv.subRight]; cases g.sign (n + g.shift) <;> simp

private noncomputable def cantorSignShiftLinearIsometry (𝕜 : Type*) [RCLike 𝕜]
    (g : CantorSignShiftGroup) :
    lp (fun _ : ℤ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ℤ ↦ 𝕜) 2 where
  toFun f := ⟨fun n ↦ (if g.sign n then (-1 : 𝕜) else 1) * f (n - g.shift),
    memℓp_cantorSignShift 𝕜 g f⟩
  map_add' f₁ f₂ := by
    ext n
    exact mul_add (if g.sign n then (-1 : 𝕜) else 1) ((f₁ : ℤ → 𝕜) (n - g.shift))
      ((f₂ : ℤ → 𝕜) (n - g.shift))
  map_smul' c f := by
    ext n
    exact mul_left_comm (if g.sign n then (-1 : 𝕜) else 1) c ((f : ℤ → 𝕜) (n - g.shift))
  norm_map' f := norm_cantorSignShift_eq 𝕜 g f

/-- The Cantor sign-shift continuous representation of `CantorSignShiftGroup` on
`lp (fun _ : ℤ ↦ 𝕜) 2`, acting by
`(cantorSignShiftRep 𝕜 g f) n = (-1)^(g.sign n) * f (n - g.shift)`. -/
noncomputable def cantorSignShiftRep (𝕜 : Type*) [RCLike 𝕜] :
    ContRepresentation 𝕜 CantorSignShiftGroup (lp (fun _ : ℤ ↦ 𝕜) 2) :=
  .ofMonoidHom
    { toFun g := (cantorSignShiftLinearIsometry 𝕜 g).toContinuousLinearMap
      map_one' := by ext f n; simp [cantorSignShiftLinearIsometry]
      map_mul' g h := by
        ext f n
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, cantorSignShiftLinearIsometry,
          LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, lp.coe_mk,
          CantorSignShiftGroup.mul_sign, CantorSignShiftGroup.mul_shift]
        rw [show n - g.shift - h.shift = n - (g.shift + h.shift) by ring, ← mul_assoc]
        congr 1
        rcases Bool.dichotomy (g.sign n) with hs₁ | hs₁ <;>
          rcases Bool.dichotomy (h.sign (n - g.shift)) with hs₂ | hs₂ <;>
          simp [hs₁, hs₂] }

/-- Definitional unfolding of `ContRepresentation.cantorSignShiftRep`. -/
lemma cantorSignShiftRep_def (𝕜 : Type*) [RCLike 𝕜] (g : CantorSignShiftGroup)
    (f : lp (fun _ : ℤ ↦ 𝕜) 2) :
    (cantorSignShiftRep 𝕜 g f : ℤ → 𝕜) =
      fun n : ℤ ↦ (if g.sign n then (-1 : 𝕜) else 1) * f (n - g.shift) := by
  rw [cantorSignShiftRep]; rfl

/-- Coordinate evaluation of `ContRepresentation.cantorSignShiftRep`. -/
@[simp, grind =]
lemma cantorSignShiftRep_apply_apply (𝕜 : Type*) [RCLike 𝕜] (g : CantorSignShiftGroup)
    (f : lp (fun _ : ℤ ↦ 𝕜) 2) (n : ℤ) :
    (cantorSignShiftRep 𝕜 g f : ℤ → 𝕜) n =
      (if g.sign n then (-1 : 𝕜) else 1) * f (n - g.shift) := by
  rw [cantorSignShiftRep_def]

/-- The Cantor sign-shift representation `cantorSignShiftRep 𝕜` is unitary. -/
theorem isUnitary_cantorSignShiftRep (𝕜 : Type*) [RCLike 𝕜] :
    (cantorSignShiftRep 𝕜).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g f ↦ (cantorSignShiftLinearIsometry 𝕜 g).norm_map f

/-- The Cantor sign-shift representation `cantorSignShiftRep 𝕜` is strongly continuous. -/
theorem isJointlyContinuous_cantorSignShiftRep (𝕜 : Type*) [RCLike 𝕜] :
    (cantorSignShiftRep 𝕜).IsJointlyContinuous := by
  rw [(isUnitary_cantorSignShiftRep 𝕜).isJointlyContinuous_iff_forall_continuousAt_one]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw_mem, hdist⟩ :=
    Metric.mem_closure_iff.mp ((dense_lpIntFiniteSupportSubmodule 𝕜) f) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hdist
  have hfin := mem_lpIntFiniteSupportSubmodule_iff.mp hw_mem
  let S : Finset ℤ := hfin.toFinset
  have hopen_sign : ∀ᶠ g : CantorSignShiftGroup in 𝓝 1, ∀ n ∈ S, g.sign n = false :=
    (Filter.eventually_all_finset S).mpr fun n _ ↦
      (((continuous_apply n).comp CantorSignShiftGroup.continuous_sign).continuousAt).eventually
        (IsOpen.mem_nhds (isOpen_discrete {false}) rfl)
  filter_upwards [CantorSignShiftGroup.eventually_shift_eq 1, hopen_sign] with g hg_shift hg_sign
  have hfix : cantorSignShiftRep 𝕜 g w = w := by
    ext n
    rw [cantorSignShiftRep_apply_apply, hg_shift, CantorSignShiftGroup.one_shift, sub_zero]
    by_cases hnw : (w : ℤ → 𝕜) n = 0
    · simp [hnw]
    · simp [hg_sign n (hfin.mem_toFinset.mpr (Function.mem_support.mpr hnw))]
  rw [dist_eq_norm, map_one, one_apply_eq_self,
    show cantorSignShiftRep 𝕜 g f - f = cantorSignShiftRep 𝕜 g (f - w) - (f - w) by
      rw [map_sub, hfix, sub_sub_sub_cancel_right]]
  calc
    ‖cantorSignShiftRep 𝕜 g (f - w) - (f - w)‖
      ≤ ‖cantorSignShiftRep 𝕜 g (f - w)‖ + ‖f - w‖ := norm_sub_le _ _
    _ = ‖f - w‖ + ‖f - w‖ := by rw [(isUnitary_cantorSignShiftRep 𝕜).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
    _ = ε := add_halves ε

/-- The finitely supported sequence submodule `lpIntFiniteSupportSubmodule 𝕜` is invariant under
`cantorSignShiftRep 𝕜`. -/
theorem cantorSignShiftRep_mem_lpIntFiniteSupportSubmodule {𝕜 : Type*} [RCLike 𝕜]
    (g : CantorSignShiftGroup) {w : lp (fun _ : ℤ ↦ 𝕜) 2}
    (hw : w ∈ lpIntFiniteSupportSubmodule 𝕜) :
    cantorSignShiftRep 𝕜 g w ∈ lpIntFiniteSupportSubmodule 𝕜 := by
  have hle : lpIntFiniteSupportSubmodule 𝕜 ≤
      (lpIntFiniteSupportSubmodule 𝕜).comap (cantorSignShiftRep 𝕜 g :
        lp (fun _ : ℤ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) 2) := by
    rw [lpIntFiniteSupportSubmodule_def, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have heq : cantorSignShiftRep 𝕜 g (lpIntBasisVec 𝕜 m) =
        lp.single (E := fun _ : ℤ ↦ 𝕜) 2 (m + g.shift)
          (if g.sign (m + g.shift) then (-1 : 𝕜) else 1) := by
      ext n
      rw [cantorSignShiftRep_apply_apply, lpIntBasisVec_apply, lp.single_apply]
      by_cases hnm : n = m + g.shift
      · subst hnm; simp
      · simp [Pi.single_eq_of_ne hnm,
          Pi.single_eq_of_ne (fun h : n - g.shift = m ↦ hnm (by linarith))]
    exact heq ▸ single_mem_lpIntFiniteSupportSubmodule (m + g.shift) _
  exact hle hw

/-- The Cantor sign-shift representation `cantorSignShiftRep 𝕜` is topologically irreducible on
`lp (fun _ : ℤ ↦ 𝕜) 2`. -/
theorem isTopIrreducible_cantorSignShiftRep (𝕜 : Type*) [RCLike 𝕜] :
    (cantorSignShiftRep 𝕜).IsTopIrreducible := by
  refine ⟨⟨0, lpIntBasisVec 𝕜 0, fun h ↦ ?_⟩, fun W hclosed hinv ↦ ?_⟩
  · have h0 : (lpIntBasisVec 𝕜 0 : ℤ → 𝕜) 0 = 0 := by rw [← h]; rfl
    simp at h0
  · by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hex : ∃ m₀ : ℤ, (f : ℤ → 𝕜) m₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hf0 (by ext n; exact hall n)
      obtain ⟨m₀, hm₀⟩ := hex
      have hsingle : ∀ m : ℤ, lpIntBasisVec 𝕜 m ∈ W := fun m ↦ by
        let shift_g : CantorSignShiftGroup := ⟨fun _ ↦ false, m - m₀⟩
        obtain ⟨u, hu_def⟩ : ∃ u : lp (fun _ : ℤ ↦ 𝕜) 2,
            u = cantorSignShiftRep 𝕜 shift_g f := ⟨_, rfl⟩
        have huW : u ∈ W := hu_def ▸ hinv shift_g f hfW
        have hum : (u : ℤ → 𝕜) m = (f : ℤ → 𝕜) m₀ := by
          rw [hu_def, cantorSignShiftRep_apply_apply]; simp [shift_g]
        let flip_m : CantorSignShiftGroup := ⟨fun n ↦ decide (n = m), 0⟩
        have hdiff_mem : u - cantorSignShiftRep 𝕜 flip_m u ∈ W :=
          W.sub_mem huW (hinv flip_m u huW)
        have hdiff_eq : u - cantorSignShiftRep 𝕜 flip_m u =
            lp.single (E := fun _ : ℤ ↦ 𝕜) 2 m ((2 : 𝕜) * (f : ℤ → 𝕜) m₀) := by
          ext n
          rw [FunLike.coe_sub, Pi.sub_apply, cantorSignShiftRep_apply_apply, lp.single_apply]
          change (u : ℤ → 𝕜) n - (if decide (n = m) then (-1 : 𝕜) else 1) *
              (u : ℤ → 𝕜) (n - 0) =
            (Pi.single m ((2 : 𝕜) * (f : ℤ → 𝕜) m₀) : ℤ → 𝕜) n
          rw [sub_zero]
          by_cases hnm : n = m
          · subst hnm; simp [hum, two_mul]
          · simp [hnm]
        rw [hdiff_eq] at hdiff_mem
        have h2ne : (2 : 𝕜) * (f : ℤ → 𝕜) m₀ ≠ 0 := mul_ne_zero two_ne_zero hm₀
        have hscale := W.smul_mem (((2 : 𝕜) * (f : ℤ → 𝕜) m₀)⁻¹) hdiff_mem
        have hsmul_eq : ((2 : 𝕜) * (f : ℤ → 𝕜) m₀)⁻¹ •
            lp.single (E := fun _ : ℤ ↦ 𝕜) 2 m ((2 : 𝕜) * (f : ℤ → 𝕜) m₀) =
            lpIntBasisVec 𝕜 m := by
          ext n
          rw [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, lpIntBasisVec_apply]
          by_cases hnm : n = m
          · subst hnm; rw [Pi.single_eq_same, Pi.single_eq_same, smul_eq_mul, inv_mul_cancel₀ h2ne]
          · simp [Pi.single_eq_of_ne hnm]
        rwa [hsmul_eq] at hscale
      have hspan_le : lpIntFiniteSupportSubmodule 𝕜 ≤ W := by
        rw [lpIntFiniteSupportSubmodule_def, Submodule.span_le]
        rintro _ ⟨m, rfl⟩; exact hsingle m
      exact top_unique (topologicalClosure_lpIntFiniteSupportSubmodule 𝕜 ▸
        (lpIntFiniteSupportSubmodule 𝕜).topologicalClosure_minimal hspan_le hclosed)

/-- Infinite-dimensional separation of topological and algebraic irreducibility: although
`cantorSignShiftRep 𝕜` is unitary, strongly continuous, and topologically irreducible, its
underlying algebraic representation `(cantorSignShiftRep 𝕜).toRepresentation` is *not* irreducible
because `lpIntFiniteSupportSubmodule 𝕜` is invariant, nonzero, proper, and dense. -/
theorem not_isIrreducible_cantorSignShiftRep (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (cantorSignShiftRep 𝕜).toRepresentation.IsIrreducible := by
  intro hirr
  let σ : Subrepresentation (cantorSignShiftRep 𝕜).toRepresentation :=
    { toSubmodule := lpIntFiniteSupportSubmodule 𝕜
      apply_mem_toSubmodule := fun g _ hw ↦
        cantorSignShiftRep_mem_lpIntFiniteSupportSubmodule g hw }
  have : (cantorSignShiftRep 𝕜).toRepresentation.IsIrreducible := hirr
  rcases IsSimpleOrder.eq_bot_or_eq_top σ with hbot | htop
  · exact lpIntFiniteSupportSubmodule_ne_bot 𝕜
      (by simpa [σ] using congrArg Subrepresentation.toSubmodule hbot)
  · exact lpIntFiniteSupportSubmodule_ne_top 𝕜
      (by simpa [σ] using congrArg Subrepresentation.toSubmodule htop)

end CantorSignShift

end ContRepresentation
