module

public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Star

import PaperLib.Topology.LocallyCompactGroupLie.DirectProof
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Unitary Representations, Direct-Integral Decompositions, and Type I Groups

This module develops strongly continuous unitary group representations
(`ContRepresentation.IsStronglyContinuous`), their vector-integrated convolution operators on
$C_c(G, \mathbb{C})$ (`ContRepresentation.integratedOp`) bridged via `TauCeti.CStarAction`,
Schur–von Neumann bicommutant irreducibility criteria (`ContRepresentation.IsIrreducibleUnitary`)
and unitary equivalence (`ContRepresentation.IsUnitarilyEquiv`), irreducible direct-integral
decompositions (`ContRepresentation.AdmitsIrreducibleDirectIntegral`) with the canonical
Mautner–Segal megatheorem (`ContRepresentation.mautner_segal_admitsIrreducibleDirectIntegral`),
and Murray–von Neumann Type I topological groups (`TopologicalGroup.IsTypeIGroup`).

## Main declarations

- `ContRepresentation.IsStronglyContinuous`, `ContRepresentation.toScalarCovariantRep`,
  `ContRepresentation.integratedOp`, `ContRepresentation.integratedOp_convolution`,
  `ContRepresentation.integratedOp_twistedInvolution`: strongly continuous unitary representations
  and their integrated $*$-algebra homomorphisms on $C_c(G, \mathbb{C})$.
- `ContRepresentation.IsIrreducibleUnitary`,
  `ContRepresentation.isIrreducibleUnitary_iff_commutant_eq_bot`,
  `ContRepresentation.isIrreducibleUnitary_iff_adjoin_eq_top`,
  `ContRepresentation.IsIrreducibleUnitary.eq_bot_or_eq_top_of_isClosed_invariant`,
  `ContRepresentation.IsUnitarilyEquiv`: Schur irreducibility, von Neumann bicommutant equivalences,
  closed invariant subspace dichotomy, and unitary equivalence.
- `ContRepresentation.zmodTwoSign`, `ContRepresentation.zmodTwoSignRep`,
  `ContRepresentation.not_isUnitarilyEquiv_trivial_zmodTwoSignRep`,
  `ContRepresentation.onePlusSignZModTwo`, `ContRepresentation.circleCharRep`: the nontrivial
  unitary sign character representation of $\mathbb{Z}/2\mathbb{Z}$, the reducible representation
  $1 \oplus \mathrm{sign}$, and the tautological unitary character of the circle group.
- `ContRepresentation.AdmitsIrreducibleDirectIntegral`,
  `ContRepresentation.AdmitsIrreducibleDirectIntegral.norm_apply_le`,
  `ContRepresentation.AdmitsIrreducibleDirectIntegral.isUnitary`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_of_isIrreducibleUnitary`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_onePlusSignZModTwo`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_circleCharRep`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_trivial_euclideanSpace`,
  `ContRepresentation.exists_nontrivial_not_admitsIrreducibleDirectIntegral`,
  `ContRepresentation.not_admitsIrreducibleDirectIntegral_zmodTwoSignRep_top`,
  `ContRepresentation.mautner_segal_admitsIrreducibleDirectIntegral`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_iff_isUnitary`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_of_finiteDimensional`: irreducible
  direct-integral decompositions, base cases under standard Lean axioms and sharpness
  counterexamples, and the
  Mautner–Segal direct-integral megatheorem with its corollaries.
- `TopologicalGroup.IsTypeIGroup`, `TopologicalGroup.isTypeIGroup_of_commGroup`,
  `ContRepresentation.IsIrreducibleUnitary.isTypeI_adjoin`: Type I von Neumann algebra generation
  for irreducible unitary representations and Type I permanence for commutative groups.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology CompactlySupported InnerProductSpace ComplexConjugate Pointwise

namespace ContRepresentation

open MeasureTheory

universe u v

section StronglyContinuous

variable {R G V : Type*} [Ring R] [Monoid G] [TopologicalSpace G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]

/-- A continuous representation $\pi$ is **strongly continuous** when every orbit map
$g \mapsto \pi(g)v$ is continuous. -/
def IsStronglyContinuous (π : ContRepresentation R G V) : Prop :=
  ∀ v : V, Continuous fun g : G ↦ π g v

/-- Definitional characterization of `ContRepresentation.IsStronglyContinuous`. -/
lemma isStronglyContinuous_def (π : ContRepresentation R G V) :
    π.IsStronglyContinuous = ∀ v : V, Continuous fun g : G ↦ π g v := rfl

@[simp, grind =]
theorem isStronglyContinuous_iff (π : ContRepresentation R G V) :
    π.IsStronglyContinuous ↔ ∀ v : V, Continuous fun g : G ↦ π g v := Iff.rfl

/-- The trivial continuous representation is strongly continuous. -/
theorem isStronglyContinuous_trivial : (ContRepresentation.trivial R G V).IsStronglyContinuous :=
  fun _ ↦ continuous_const

end StronglyContinuous

section StronglyContinuousUnitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A strongly continuous unitary representation is jointly continuous on $G \times V$. -/
theorem IsStronglyContinuous.continuous_prod [Monoid G] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    Continuous fun p : G × V ↦ π p.1 p.2 := hπ.continuous_apply_prod hcont

/-- Inverse orbits $g \mapsto \pi(g^{-1})v$ of a strongly continuous unitary group representation
are continuous without assuming topological group inversion. -/
theorem IsStronglyContinuous.continuous_inv_apply [Group G] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) (v : V) :
    Continuous fun g : G ↦ π g⁻¹ v := hπ.continuous_inv_apply hcont v

end StronglyContinuousUnitary

section ScalarCovariant

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical covariant representation of the trivial $G$-action on $\mathbb{C}$ associated to a
strongly continuous unitary group representation $\pi$ on $H$. -/
def toScalarCovariantRep (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) :
    TauCeti.CStarAction.CovariantRepresentation
      (TauCeti.CStarAction.trivial (G := G) (A := ℂ)) H where
  coefficient :=
    { toFun := fun z ↦ z • ContinuousLinearMap.id ℂ H
      map_zero' := zero_smul ℂ _
      map_add' := fun x y ↦ add_smul x y _
      map_mul' := fun x y ↦ ContinuousLinearMap.ext fun v ↦ mul_smul x y v
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun v ↦ mul_smul c x v
      map_star' := fun x ↦ by
        change star x • (1 : H →L[ℂ] H) = star (x • (1 : H →L[ℂ] H))
        rw [star_smul, star_one] }
  group := π
  isUnitary := hπ
  continuous_orbit := hcont
  covariance := fun g a v ↦ by
    rw [TauCeti.CStarAction.trivial_apply]
    exact (π g).map_smul a v

/-- Definitional characterization of the group and scalar components of `toScalarCovariantRep`. -/
lemma toScalarCovariantRep_def (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) :
    (π.toScalarCovariantRep hπ hcont).group = π ∧
      ∀ z : ℂ, (π.toScalarCovariantRep hπ hcont).coefficient z = z • ContinuousLinearMap.id ℂ H :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem toScalarCovariantRep_group (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) :
    (π.toScalarCovariantRep hπ hcont).group = π := rfl

@[simp]
theorem toScalarCovariantRep_coefficient_apply (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (z : ℂ) (v : H) :
    (π.toScalarCovariantRep hπ hcont).coefficient z v = z • v := rfl

end ScalarCovariant

section IntegratedOp

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Vector-integrated representation operator** $\pi(f) = \int_G f(g)\,\pi(g)\,d\mu(g)$ of a
strongly continuous unitary representation $\pi$ on $C_c(G, \mathbb{C})$, obtained from
`TauCeti.CStarAction.CovariantRepresentation.integratedOperator`. -/
noncomputable def integratedOp {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    C_c(G, ℂ) →ₗ[ℂ] (H →L[ℂ] H) :=
  (π.toScalarCovariantRep hπ hcont).integratedOperator μ

/-- Definitional characterization of `integratedOp` via
`CovariantRepresentation.integratedOperator`. -/
lemma integratedOp_def {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    integratedOp hπ hcont μ = (π.toScalarCovariantRep hπ hcont).integratedOperator μ := rfl

@[simp, grind =]
theorem integratedOp_apply {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(G, ℂ)) (v : H) :
    integratedOp hπ hcont μ f v = ∫ g, f g • π g v ∂μ :=
  (π.toScalarCovariantRep hπ hcont).integratedOperator_apply μ f v

/-- Operator-norm bound $\|\pi(f)\| \le \int_G \|f(g)\|\,d\mu(g)$. -/
theorem norm_integratedOp_le {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(G, ℂ)) : ‖integratedOp hπ hcont μ f‖ ≤ ∫ g, ‖f g‖ ∂μ :=
  (π.toScalarCovariantRep hπ hcont).norm_integratedOperator_le μ f

/-- On the trivial representation, `integratedOp` acts by $\int_G f(g)\,d\mu(g)$. -/
@[simp, grind =]
theorem integratedOp_trivial {hπ : (ContRepresentation.trivial ℂ G H).IsUnitary}
    {hcont : (ContRepresentation.trivial ℂ G H).IsStronglyContinuous}
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) :
    integratedOp hπ hcont μ f = (∫ g, f g ∂μ) • ContinuousLinearMap.id ℂ H := by
  ext v
  simp only [integratedOp_apply, trivial_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    integral_smul_const]

/-- Finite-sum linearity of `integratedOp`. -/
theorem integratedOp_finset_sum {ι : Type*} {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (s : Finset ι) (φ : ι → C_c(G, ℂ)) :
    integratedOp hπ hcont μ (∑ i ∈ s, φ i) = ∑ i ∈ s, integratedOp hπ hcont μ (φ i) :=
  map_sum (integratedOp hπ hcont μ) φ s

/-- **Convolution Multiplicativity**: for any left-invariant Radon-type measure $\mu$,
$\pi(f_1 \star_\mu f_2) = \pi(f_1)\,\pi(f_2)$. -/
@[simp, grind =]
theorem integratedOp_convolution [IsTopologicalGroup G] [MeasurableMul G]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (f₁ f₂ : C_c(G, ℂ)) :
    integratedOp hπ hcont μ
      ((TauCeti.CStarAction.trivial (G := G) (A := ℂ)).convolution μ f₁ f₂) =
      integratedOp hπ hcont μ f₁ * integratedOp hπ hcont μ f₂ :=
  (π.toScalarCovariantRep hπ hcont).integratedOperator_convolution μ f₁ f₂

end IntegratedOp

section IntegratedOpInvolution

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- **Involutive Adjoint Law**: for any left Haar measure $\mu$ on a locally compact group $G$,
$\pi(f^*) = \pi(f)^*$ (incorporating the modular character on non-unimodular groups). -/
@[simp, grind =]
theorem integratedOp_twistedInvolution {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    integratedOp hπ hcont μ
      ((TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution f) =
      star (integratedOp hπ hcont μ f) :=
  (π.toScalarCovariantRep hπ hcont).integratedOperator_twistedInvolution μ f

end IntegratedOpInvolution

section Irreducibility

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A continuous representation $\pi$ of $G$ on $H$ is **irreducible unitary** when $H$ is
nontrivial, $\pi$ is unitary, and every bounded intertwining endomorphism is scalar. -/
def IsIrreducibleUnitary (π : ContRepresentation ℂ G H) : Prop :=
  Nontrivial H ∧ π.IsUnitary ∧
    ∀ T : H →L[ℂ] H, (∀ g : G, T ∘L π g = π g ∘L T) → ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H

/-- Definitional characterization of `IsIrreducibleUnitary`. -/
lemma isIrreducibleUnitary_def (π : ContRepresentation ℂ G H) :
    π.IsIrreducibleUnitary = (Nontrivial H ∧ π.IsUnitary ∧
      ∀ T : H →L[ℂ] H, (∀ g : G, T ∘L π g = π g ∘L T) →
        ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H) := rfl

/-- Characterization of `IsIrreducibleUnitary` in terms of nontriviality, unitarity, and scalar
intertwiners. -/
@[simp, grind =]
theorem isIrreducibleUnitary_iff (π : ContRepresentation ℂ G H) :
    π.IsIrreducibleUnitary ↔ Nontrivial H ∧ π.IsUnitary ∧
      ∀ T : H →L[ℂ] H, (∀ g : G, T ∘L π g = π g ∘L T) →
        ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H := Iff.rfl

/-- Any unitary representation of a group $G$ on $\mathbb{C}$ is irreducible. -/
theorem IsUnitary.isIrreducibleUnitary_complex {π : ContRepresentation ℂ G ℂ} (hπ : π.IsUnitary) :
    π.IsIrreducibleUnitary :=
  ⟨inferInstance, hπ, fun T _ ↦ ⟨T 1, ContinuousLinearMap.ext fun z ↦ by
    simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      mul_comm] using T.map_smul z (1 : ℂ)⟩⟩

section CompleteSpace

variable [CompleteSpace H]

/-- Unitary group representations map into a $*$-closed subset of $\mathcal{B}(H)$. -/
theorem IsUnitary.star_range_subset {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) :
    star (Set.range fun g : G ↦ (π g : H →L[ℂ] H)) ⊆ Set.range fun g : G ↦ (π g : H →L[ℂ] H) := by
  rintro x hx
  obtain ⟨g, hg⟩ := Set.mem_star.mp hx
  dsimp only at hg
  refine ⟨g⁻¹, ?_⟩
  dsimp only
  rw [← hπ.adjoint_eq_inv g, ← ContinuousLinearMap.star_eq_adjoint, hg, star_star]

/-- **Schur–von Neumann Commutant Equivalence**: on a complete complex Hilbert space $H$, $\pi$ is
irreducible unitary iff $H$ is nontrivial, $\pi$ is unitary, and $(\pi(G)'')' = \perp$. -/
theorem isIrreducibleUnitary_iff_commutant_eq_bot (π : ContRepresentation ℂ G H) :
    π.IsIrreducibleUnitary ↔ Nontrivial H ∧ π.IsUnitary ∧
      (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : H →L[ℂ] H))).commutant = ⊥ := by
  refine and_congr_right fun _ ↦ and_congr_right fun hπ ↦ ?_
  let S : Set (H →L[ℂ] H) := Set.range fun g : G ↦ (π g : H →L[ℂ] H)
  have hcomm_coe : ((VonNeumannAlgebra.adjoin S).commutant : Set (H →L[ℂ] H)) = S.centralizer := by
    rw [VonNeumannAlgebra.coe_commutant_adjoin, Set.union_eq_left.mpr hπ.star_range_subset]
  have hmem_comm (T : H →L[ℂ] H) :
      T ∈ (VonNeumannAlgebra.adjoin S).commutant ↔ ∀ g : G, T ∘L π g = π g ∘L T := by
    rw [← SetLike.mem_coe, hcomm_coe, Set.mem_centralizer_iff]
    exact ⟨fun h g ↦ (h (π g) ⟨g, rfl⟩).symm, by rintro h _ ⟨g, rfl⟩; exact (h g).symm⟩
  rw [eq_bot_iff, ← SetLike.coe_subset_coe]
  exact ⟨fun hschur T hT ↦ by
      obtain ⟨c, rfl⟩ := hschur T ((hmem_comm T).mp hT)
      exact VonNeumannAlgebra.mem_bot.mpr ⟨c, Algebra.algebraMap_eq_smul_one c⟩,
    fun hbot T hT ↦ by
      obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp (hbot ((hmem_comm T).mpr hT))
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩⟩

/-- **Schur–von Neumann Bicommutant Density Equivalence**: on a complete complex Hilbert space $H$,
$\pi$ is irreducible unitary if and only if $H$ is nontrivial, $\pi$ is unitary, and
$\pi(G)'' = \top$. -/
theorem isIrreducibleUnitary_iff_adjoin_eq_top (π : ContRepresentation ℂ G H) :
    π.IsIrreducibleUnitary ↔ Nontrivial H ∧ π.IsUnitary ∧
      VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : H →L[ℂ] H)) = ⊤ := by
  rw [isIrreducibleUnitary_iff_commutant_eq_bot, VonNeumannAlgebra.commutant_eq_bot_iff]

/-- Every closed $\pi$-invariant subspace of an irreducible unitary representation on a complete
Hilbert space is either $\perp$ or $\top$. -/
theorem IsIrreducibleUnitary.eq_bot_or_eq_top_of_isClosed_invariant {π : ContRepresentation ℂ G H}
    (hπ : π.IsIrreducibleUnitary) (K : Submodule ℂ H) (hK_closed : IsClosed (K : Set H))
    (hK_inv : ∀ g : G, ∀ v ∈ K, π g v ∈ K) : K = ⊥ ∨ K = ⊤ := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hKorth_inv (g : G) {w : H} (hw : w ∈ Kᗮ) : π g w ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal'] at hw ⊢
    intro u hu; rw [hπ.2.1.inner_map_left]; exact hw (π g⁻¹ u) (hK_inv g⁻¹ u hu)
  have hproj_orth {w : H} (hw : w ∈ Kᗮ) : K.starProjection w = 0 := by
    have hsub : (K.starProjection w : H) = w - (w - K.starProjection w) :=
      (sub_sub_cancel _ _).symm
    have hmem : K.starProjection w ∈ Kᗮ :=
      hsub ▸ Submodule.sub_mem _ hw (Submodule.sub_starProjection_mem_orthogonal w)
    exact inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal' K _).mp hmem _ (Submodule.starProjection_apply_mem K w))
  have hcomm (g : G) : K.starProjection ∘L π g = π g ∘L K.starProjection := by
    ext v; simp only [ContinuousLinearMap.comp_apply]
    have hv : v = (K.starProjection v : H) + (v - K.starProjection v) := (add_sub_cancel _ _).symm
    have hmem₁ : π g (K.starProjection v) ∈ K :=
      hK_inv g _ (Submodule.starProjection_apply_mem K v)
    conv_lhs => rw [hv, map_add, map_add]
    rw [Submodule.starProjection_eq_self_iff.mpr hmem₁,
      hproj_orth (hKorth_inv g (Submodule.sub_starProjection_mem_orthogonal v)), add_zero]
  obtain ⟨c, hc⟩ := hπ.2.2 K.starProjection hcomm
  rw [or_iff_not_imp_left]; intro hne_bot
  obtain ⟨v₀, hv₀K, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hc1 : c = 1 := by
    have hcv := congrArg (· v₀) hc
    simp only [Submodule.starProjection_eq_self_iff.mpr hv₀K, _root_.smul_apply,
      ContinuousLinearMap.id_apply] at hcv
    have hsub : (c - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← hcv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne)
  rw [hc1, one_smul] at hc; rw [Submodule.eq_top_iff']; intro x
  have hx := Submodule.starProjection_apply_mem K x; rwa [hc] at hx

/-- For an irreducible unitary representation $\pi$ on a complete Hilbert space, $\pi(G)''$ has
Type I. -/
theorem IsIrreducibleUnitary.isTypeI_adjoin {π : ContRepresentation ℂ G H}
    (hπ : π.IsIrreducibleUnitary) :
    (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : H →L[ℂ] H))).IsTypeI := by
  rw [((isIrreducibleUnitary_iff_adjoin_eq_top π).mp hπ).2.2]
  exact VonNeumannAlgebra.isTypeI_top

end CompleteSpace

end Irreducibility

/-- The trivial representation of $G$ on $\mathbb{C}$ is irreducible unitary. -/
theorem isIrreducibleUnitary_trivial_complex (G : Type*) [Group G] :
    (ContRepresentation.trivial ℂ G ℂ).IsIrreducibleUnitary :=
  (ContRepresentation.isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ)).isIrreducibleUnitary_complex

/-- On `EuclideanSpace ℂ (Fin 2)`, the trivial representation of $G$ is reducible. -/
theorem not_isIrreducibleUnitary_trivial_fin_two (G : Type*) [Group G] :
    ¬ (ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 2))).IsIrreducibleUnitary := by
  intro hirr
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℂ)).smulRight e₀
  obtain ⟨c, hc⟩ := hirr.2.2 P fun _ ↦ by ext; simp
  have h0 := congrArg (fun S ↦ (S e₀).ofLp 0) hc
  have h1 := congrArg (fun S ↦ (S e₁).ofLp 1) hc
  simp [P, e₀, e₁] at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

section UnitaryEquiv

variable {G H₁ H₂ H₃ : Type*} [Group G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- **Unitary equivalence** between two continuous representations $\pi_1, \pi_2$. -/
def IsUnitarilyEquiv (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v)

/-- Definitional characterization of `IsUnitarilyEquiv`. -/
lemma isUnitarilyEquiv_def (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    π₁.IsUnitarilyEquiv π₂ = ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v) :=
  rfl

@[simp, grind =]
theorem isUnitarilyEquiv_iff (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    π₁.IsUnitarilyEquiv π₂ ↔ ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v) :=
  Iff.rfl

/-- Unitary equivalence of continuous representations is reflexive. -/
theorem IsUnitarilyEquiv.refl (π : ContRepresentation ℂ G H₁) : π.IsUnitarilyEquiv π :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, fun _ _ ↦ rfl⟩

/-- Unitary equivalence of continuous representations is symmetric. -/
theorem IsUnitarilyEquiv.symm {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h : π₁.IsUnitarilyEquiv π₂) : π₂.IsUnitarilyEquiv π₁ := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U.symm, fun g w ↦ U.injective (by rw [U.apply_symm_apply, hU, U.apply_symm_apply])⟩

/-- Unitary equivalence of continuous representations is transitive. -/
theorem IsUnitarilyEquiv.trans {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    {π₃ : ContRepresentation ℂ G H₃}
    (h₁₂ : π₁.IsUnitarilyEquiv π₂) (h₂₃ : π₂.IsUnitarilyEquiv π₃) :
    π₁.IsUnitarilyEquiv π₃ := by
  obtain ⟨U₁, hU₁⟩ := h₁₂; obtain ⟨U₂, hU₂⟩ := h₂₃
  exact ⟨U₁.trans U₂, fun g v ↦ by simp only [LinearIsometryEquiv.trans_apply, hU₁, hU₂]⟩

private lemma IsUnitarilyEquiv.isIrreducibleUnitary {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h : π₁.IsUnitarilyEquiv π₂)
    (h₁ : π₁.IsIrreducibleUnitary) : π₂.IsIrreducibleUnitary := by
  obtain ⟨U, hU⟩ := h; obtain ⟨hnt₁, hun₁, hirr₁⟩ := h₁
  obtain ⟨v₁, v₂, hv₁₂⟩ := hnt₁
  have hnt₂ : Nontrivial H₂ := ⟨⟨U v₁, U v₂, U.injective.ne hv₁₂⟩⟩
  have hun₂ : π₂.IsUnitary := (ContRepresentation.isUnitary_iff_norm_map π₂).mpr fun g v ↦ by
    conv_lhs => rw [← U.apply_symm_apply v]
    rw [← hU, U.norm_map, hun₁.norm_map, U.symm.norm_map]
  refine ⟨hnt₂, hun₂, fun T₂ hT₂ ↦ ?_⟩
  let uCLM : H₁ →L[ℂ] H₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
  let uSymmCLM : H₂ →L[ℂ] H₁ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm₁ (g : G) : (uSymmCLM ∘L T₂ ∘L uCLM) ∘L π₁ g = π₁ g ∘L (uSymmCLM ∘L T₂ ∘L uCLM) := by
    ext v
    have hT₂g := congrArg (· (U v)) (hT₂ g)
    simp only [ContinuousLinearMap.comp_apply] at hT₂g
    change U.symm (T₂ (U (π₁ g v))) = π₁ g (U.symm (T₂ (U v)))
    rw [hU, hT₂g]; exact U.injective (by rw [U.apply_symm_apply, hU, U.apply_symm_apply])
  obtain ⟨c, hc⟩ := hirr₁ (uSymmCLM ∘L T₂ ∘L uCLM) hcomm₁
  refine ⟨c, ContinuousLinearMap.ext fun w ↦ U.symm.injective ?_⟩
  simpa [uCLM, uSymmCLM] using congrArg (· (U.symm w)) hc

/-- Unitary equivalence preserves irreducible unitarity. -/
theorem IsUnitarilyEquiv.isIrreducibleUnitary_iff {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h : π₁.IsUnitarilyEquiv π₂) :
    π₁.IsIrreducibleUnitary ↔ π₂.IsIrreducibleUnitary :=
  ⟨h.isIrreducibleUnitary, h.symm.isIrreducibleUnitary⟩

end UnitaryEquiv

section DirectIntegralDecomposition

/-- A continuous representation $\pi$ of $G$ on $V$ **admits an irreducible direct-integral
decomposition** when it is unitarily equivalent to $\int_X^\oplus \rho_x\,d\nu(x)$ over a standard
Borel $s$-finite measure space $(X, \nu)$ with complete Hilbert fibers $H(x)$ and $\nu$-almost
everywhere irreducible strongly continuous unitary representations $\rho_x$. -/
def AdmitsIrreducibleDirectIntegral {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ G V) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X) (_ : SFinite ν)
    (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
    (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
    (he : MeasureTheory.IsFundamentalMeasurableSeq e) (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
    (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e ν (fun x ↦ ρ x g)),
    (∀ x, (ρ x).IsStronglyContinuous ∧ (ρ x).IsUnitary) ∧
      (∀ᵐ x ∂ν, (ρ x).IsIrreducibleUnitary) ∧
      ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he ν,
        ∀ (g : G) (v : V),
          U (π g v) = MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v)

/-- Definitional characterization of `AdmitsIrreducibleDirectIntegral`. -/
lemma admitsIrreducibleDirectIntegral_def {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) :
    π.AdmitsIrreducibleDirectIntegral =
      ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X)
        (_ : SFinite ν) (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
        (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
        (e : ℕ → ∀ x : X, H x) (he : MeasureTheory.IsFundamentalMeasurableSeq e)
        (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
        (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e ν (fun x ↦ ρ x g)),
        (∀ x, (ρ x).IsStronglyContinuous ∧ (ρ x).IsUnitary) ∧
          (∀ᵐ x ∂ν, (ρ x).IsIrreducibleUnitary) ∧
          ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he ν,
            ∀ (g : G) (v : V),
              U (π g v) = MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v) := rfl

@[simp, grind =]
theorem admitsIrreducibleDirectIntegral_iff {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) :
    π.AdmitsIrreducibleDirectIntegral ↔
      ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X)
        (_ : SFinite ν) (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
        (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
        (e : ℕ → ∀ x : X, H x) (he : MeasureTheory.IsFundamentalMeasurableSeq e)
        (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
        (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e ν (fun x ↦ ρ x g)),
        (∀ x, (ρ x).IsStronglyContinuous ∧ (ρ x).IsUnitary) ∧
          (∀ᵐ x ∂ν, (ρ x).IsIrreducibleUnitary) ∧
          ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he ν,
            ∀ (g : G) (v : V),
              U (π g v) = MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v) :=
  Iff.rfl

/-- Every continuous representation admitting an irreducible unitary direct-integral decomposition
acts by contractions: $\|\pi(g)v\| \le \|v\|$ for all $g \in G$ and $v \in V$. -/
theorem AdmitsIrreducibleDirectIntegral.norm_apply_le {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (h : π.AdmitsIrreducibleDirectIntegral) (g : G) (v : V) :
    ‖π g v‖ ≤ ‖v‖ := by
  obtain ⟨X, _, _, ν, _, H, _, _, _, e, he, ρ, hbd, hscu, _, U, hU⟩ := h
  have hnorm_op : ‖MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g)‖ ≤ 1 :=
    MeasureTheory.norm_decomposableOp_le he ν (fun x ↦ ρ x g) (hbd g) zero_le_one
      (Eventually.of_forall fun x ↦ (hscu x).2.norm_le_one g)
  calc
    ‖π g v‖ = ‖U (π g v)‖ := (U.norm_map _).symm
    _ = ‖MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v)‖ := by rw [hU]
    _ ≤ ‖MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g)‖ * ‖U v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖U v‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
    _ = ‖v‖ := by rw [one_mul, U.norm_map]

/-- Every continuous representation admitting an irreducible unitary direct-integral decomposition
is unitary. -/
theorem AdmitsIrreducibleDirectIntegral.isUnitary {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (h : π.AdmitsIrreducibleDirectIntegral) :
    π.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g v ↦
    le_antisymm (h.norm_apply_le g v) <| by
      have hinv := h.norm_apply_le g⁻¹ (π g v)
      have hcancel : π g⁻¹ (π g v) = v := by
        change (π g⁻¹ * π g) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rwa [hcancel] at hinv

/-- Base case (under standard Lean axioms): every strongly continuous irreducible unitary
representation on a
separable complete complex Hilbert space admits an irreducible direct-integral decomposition over
the one-point Dirac measure space. -/
theorem admitsIrreducibleDirectIntegral_of_isIrreducibleUnitary {G : Type u} [Group G]
    [TopologicalSpace G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [SeparableSpace V] {π : ContRepresentation ℂ G V}
    (hirr : π.IsIrreducibleUnitary) (hcont : π.IsStronglyContinuous) :
    π.AdmitsIrreducibleDirectIntegral := by
  let ν : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
  obtain ⟨f, hf⟩ := @TopologicalSpace.exists_dense_seq V _ _ hirr.1.to_nonempty
  let e : ℕ → PUnit.{u + 1} → V := fun n _ ↦ f n
  have he : IsFundamentalMeasurableSeq e :=
    ⟨fun _ ↦ hf.mono Submodule.subset_span, fun _ _ ↦ Measurable.of_discrete⟩
  let ρ : PUnit.{u + 1} → ContRepresentation ℂ G V := fun _ ↦ π
  have hbd (g : G) : IsBoundedMeasurableOpField e ν (fun _ ↦ π g) :=
    ⟨fun _ _ _ ↦ Measurable.of_discrete, 1, zero_le_one,
      Eventually.of_forall fun _ ↦ hirr.2.1.norm_le_one g⟩
  have hsq_sec (s : PUnit.{u + 1} → V) : IsSquareIntegrableSection e ν s :=
    ⟨fun _ ↦ Measurable.of_discrete, Integrable.of_finite⟩
  let toSec : V →ₗᵢ[ℂ] DirectIntegralL2 he ν :=
    { toFun := fun v ↦ DirectIntegralL2.mk he ν (fun _ ↦ v) (hsq_sec _)
      map_add' := fun u w ↦ by
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun _ ↦ rfl
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun _ ↦ rfl
      norm_map' := fun v ↦ by
        change ‖DirectIntegralL2.mk he ν (fun _ ↦ v) (hsq_sec _)‖ = ‖v‖
        rw [norm_mk, integral_dirac]
        exact Real.sqrt_sq (norm_nonneg v) }
  have hsurj : Function.Surjective toSec := fun q ↦
    Quotient.inductionOn q fun s ↦ by
      refine ⟨s.val PUnit.unit, ?_⟩
      change DirectIntegralL2.mk he ν (fun _ ↦ s.val PUnit.unit) (hsq_sec _) =
        DirectIntegralL2.mk he ν s.val s.property
      rw [DirectIntegralL2.mk_eq_mk_iff]
      exact Eventually.of_forall fun x ↦ congrArg s.val (Subsingleton.elim PUnit.unit x)
  let U : V ≃ₗᵢ[ℂ] DirectIntegralL2 he ν := LinearIsometryEquiv.ofSurjective toSec hsurj
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, ν, inferInstance, fun _ ↦ V,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    e, he, ρ, hbd, fun _ ↦ ⟨hcont, hirr.2.1⟩, Eventually.of_forall fun _ ↦ hirr, U, fun g v ↦ ?_⟩
  change DirectIntegralL2.mk he ν (fun _ ↦ π g v) (hsq_sec _) =
    decomposableOp he ν (fun _ ↦ π g) (hbd g) (DirectIntegralL2.mk he ν (fun _ ↦ v) (hsq_sec _))
  rw [decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun _ ↦ rfl

private lemma mul_zmod_two_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz (Multiplicative.toAdd g) with h | h
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · exact Or.inr (Multiplicative.toAdd.injective h)

/-- Sign character $g \mapsto \pm 1 \in \mathbb{C}$ of `Multiplicative (ZMod 2)`. -/
def zmodTwoSign (g : Multiplicative (ZMod 2)) : ℂ :=
  if Multiplicative.toAdd g = 0 then 1 else -1

/-- Definitional characterization of `zmodTwoSign`. -/
lemma zmodTwoSign_def (g : Multiplicative (ZMod 2)) :
    zmodTwoSign g = if Multiplicative.toAdd g = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem zmodTwoSign_one : zmodTwoSign 1 = 1 := rfl

@[simp, grind =]
theorem zmodTwoSign_ofAdd_one : zmodTwoSign (Multiplicative.ofAdd 1) = -1 :=
  ite_eq_right_iff.mpr (by decide)

@[simp]
theorem zmodTwoSign_mul (g h : Multiplicative (ZMod 2)) :
    zmodTwoSign (g * h) = zmodTwoSign g * zmodTwoSign h := by
  rcases mul_zmod_two_cases g with rfl | rfl <;> rcases mul_zmod_two_cases h with rfl | rfl
  · simp
  · simp
  · simp
  · have hgg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
      rw [← ofAdd_add]; rfl
    simp [hgg]

@[simp]
theorem norm_zmodTwoSign (g : Multiplicative (ZMod 2)) : ‖zmodTwoSign g‖ = 1 := by
  rcases mul_zmod_two_cases g with rfl | rfl <;> simp

/-- One-dimensional sign representation $g \mapsto \chi_{\mathrm{sgn}}(g)\,\mathrm{id}_{\mathbb{C}}$
of `Multiplicative (ZMod 2)` on $\mathbb{C}$. -/
noncomputable def zmodTwoSignRep : ContRepresentation ℂ (Multiplicative (ZMod 2)) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ zmodTwoSign g • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by rw [zmodTwoSign_one, one_smul]
      map_mul' := fun g h ↦ by rw [zmodTwoSign_mul, smul_mul_smul_comm, mul_one, mul_smul] }

/-- Definitional characterization of `zmodTwoSignRep` on group elements. -/
lemma zmodTwoSignRep_def (g : Multiplicative (ZMod 2)) :
    zmodTwoSignRep g = zmodTwoSign g • (1 : ℂ →L[ℂ] ℂ) := rfl

@[simp, grind =]
theorem zmodTwoSignRep_apply (g : Multiplicative (ZMod 2)) (z : ℂ) :
    zmodTwoSignRep g z = zmodTwoSign g * z := rfl

/-- The sign representation `zmodTwoSignRep` of `Multiplicative (ZMod 2)` on $\mathbb{C}$ is
unitary. -/
theorem isUnitary_zmodTwoSignRep : zmodTwoSignRep.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map zmodTwoSignRep).mpr fun g z ↦ by
    simp [zmodTwoSignRep_apply, norm_zmodTwoSign]

/-- On any discrete topology on `Multiplicative (ZMod 2)`, `zmodTwoSignRep` is strongly
continuous. -/
theorem isStronglyContinuous_zmodTwoSignRep
    {τ : TopologicalSpace (Multiplicative (ZMod 2))}
    [@DiscreteTopology (Multiplicative (ZMod 2)) τ] :
    @IsStronglyContinuous ℂ (Multiplicative (ZMod 2)) ℂ _ _ τ _ _ _ _ zmodTwoSignRep := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := τ
  exact fun _ ↦ continuous_of_discreteTopology

/-- Equipped with the indiscrete (`⊤`) topology on `Multiplicative (ZMod 2)`, `zmodTwoSignRep` is
not strongly continuous because its orbit at $1 \in \mathbb{C}$ takes two distinct Hausdorff values
$\pm 1$. -/
theorem not_isStronglyContinuous_zmodTwoSignRep_top :
    ¬ @IsStronglyContinuous ℂ (Multiplicative (ZMod 2)) ℂ _ _ ⊤ _ _ _ _ zmodTwoSignRep := by
  let topG : TopologicalSpace (Multiplicative (ZMod 2)) := ⊤
  intro hsc
  have hcont : @Continuous (Multiplicative (ZMod 2)) ℂ topG _ (fun g ↦ zmodTwoSignRep g (1 : ℂ)) :=
    hsc 1
  have hne : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  have hopen : @IsOpen (Multiplicative (ZMod 2)) topG
      ((fun g ↦ zmodTwoSignRep g (1 : ℂ)) ⁻¹' ({(-1 : ℂ)}ᶜ)) :=
    isClosed_singleton.isOpen_compl.preimage hcont
  rcases (@isOpen_top_iff (Multiplicative (ZMod 2)) _).mp hopen with hemp | huniv
  · have hmem1 : (1 : Multiplicative (ZMod 2)) ∈
        (fun g ↦ zmodTwoSignRep g (1 : ℂ)) ⁻¹' ({(-1 : ℂ)}ᶜ) := by
      simp [hne]
    exact Set.notMem_empty _ (hemp ▸ hmem1)
  · have hmemg : Multiplicative.ofAdd (1 : ZMod 2) ∈
        (fun g ↦ zmodTwoSignRep g (1 : ℂ)) ⁻¹' ({(-1 : ℂ)}ᶜ) :=
      huniv ▸ Set.mem_univ _
    simp at hmemg

/-- Negative `[Nontrivial]` witness for `IsUnitarilyEquiv`: the trivial representation and the sign
representation of `Multiplicative (ZMod 2)` on $\mathbb{C}$ are not unitarily equivalent. -/
theorem not_isUnitarilyEquiv_trivial_zmodTwoSignRep :
    ¬ (ContRepresentation.trivial ℂ (Multiplicative (ZMod 2)) ℂ).IsUnitarilyEquiv
      zmodTwoSignRep := by
  rintro ⟨U, hU⟩
  have h1 := hU (Multiplicative.ofAdd 1) (1 : ℂ)
  simp only [trivial_apply, zmodTwoSignRep_apply, zmodTwoSign_ofAdd_one, neg_one_mul] at h1
  have htwo : (2 : ℂ) * U 1 = 0 := by
    calc
      (2 : ℂ) * U 1 = U 1 + U 1 := two_mul (U 1)
      _ = -U 1 + U 1 := by nth_rw 1 [h1]
      _ = 0 := neg_add_cancel (U 1)
  have hU0 : U 1 = 0 := (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hnorm : ‖U (1 : ℂ)‖ = 1 := by rw [U.norm_map, norm_one]
  rw [hU0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Reducible $1 \oplus \mathrm{sign}$ unitary representation of `Multiplicative (ZMod 2)` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def onePlusSignZModTwo :
    ContRepresentation ℂ (Multiplicative (ZMod 2)) (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℂ)).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
          zmodTwoSign g •
            (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℂ)).smulRight
              (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      map_one' := by ext v i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
      map_mul' := fun g h ↦ by
        ext v i
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp [zmodTwoSign_mul, mul_assoc] }

/-- Definitional characterization of `onePlusSignZModTwo` on group elements. -/
lemma onePlusSignZModTwo_def (g : Multiplicative (ZMod 2)) :
    onePlusSignZModTwo g =
      (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℂ)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
        zmodTwoSign g •
          (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℂ)).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := rfl

@[simp]
private lemma onePlusSignZModTwo_ofLp_zero (g : Multiplicative (ZMod 2))
    (v : EuclideanSpace ℂ (Fin 2)) :
    (onePlusSignZModTwo g v).ofLp 0 = v.ofLp 0 := by
  rw [onePlusSignZModTwo_def]
  simp

@[simp]
private lemma onePlusSignZModTwo_ofLp_one (g : Multiplicative (ZMod 2))
    (v : EuclideanSpace ℂ (Fin 2)) :
    (onePlusSignZModTwo g v).ofLp 1 = zmodTwoSign g * v.ofLp 1 := by
  rw [onePlusSignZModTwo_def]
  simp

/-- Concrete `[Nontrivial]` witness: the reducible $1 \oplus \mathrm{sign}$ representation of
`Multiplicative (ZMod 2)` on `EuclideanSpace ℂ (Fin 2)` decomposes explicitly as a direct integral
over `(Bool, Measure.count)` into the trivial and sign representations on $\mathbb{C}$. -/
theorem admitsIrreducibleDirectIntegral_onePlusSignZModTwo
    {τ : TopologicalSpace (Multiplicative (ZMod 2))}
    [@DiscreteTopology (Multiplicative (ZMod 2)) τ] :
    ¬ onePlusSignZModTwo.IsIrreducibleUnitary ∧
      @AdmitsIrreducibleDirectIntegral (Multiplicative (ZMod 2)) _ τ _ _ _ onePlusSignZModTwo := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := τ
  constructor
  · intro hirr
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℂ)).smulRight e₀
    have hcomm (g : Multiplicative (ZMod 2)) :
        P ∘L onePlusSignZModTwo g = onePlusSignZModTwo g ∘L P := by
      ext v i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [P, e₀]
    obtain ⟨c, hc⟩ := hirr.2.2 P hcomm
    have h0 := congrArg (fun S ↦ (S e₀).ofLp 0) hc
    have h1 := congrArg (fun S ↦ (S e₁).ofLp 1) hc
    simp [P, e₀, e₁] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)
  · let ν : Measure Bool := Measure.count
    let e : ℕ → Bool → ℂ := fun _ _ ↦ (1 : ℂ)
    have he : IsFundamentalMeasurableSeq e := isFundamentalMeasurableSeq_const_complex Bool
    let ρ : Bool → ContRepresentation ℂ (Multiplicative (ZMod 2)) ℂ :=
      fun b ↦ if b then zmodTwoSignRep else ContRepresentation.trivial ℂ (Multiplicative (ZMod 2)) ℂ
    have hρ_unitary (b : Bool) : (ρ b).IsUnitary := by
      cases b
      · exact ContRepresentation.isUnitary_trivial
      · exact isUnitary_zmodTwoSignRep
    have hbd (g : Multiplicative (ZMod 2)) :
        IsBoundedMeasurableOpField e ν (fun b ↦ ρ b g) :=
      ⟨fun _ _ _ ↦ Measurable.of_discrete, 1, zero_le_one,
        Eventually.of_forall fun b ↦ (hρ_unitary b).norm_le_one g⟩
    have hsq_sec (s : Bool → ℂ) : IsSquareIntegrableSection e ν s :=
      ⟨fun _ ↦ Measurable.of_discrete, Integrable.of_finite⟩
    have hint_bool (f : Bool → ℝ) : ∫ b, f b ∂ν = f false + f true := by
      have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
      rw [integral_fintype Integrable.of_finite, huniv, Finset.sum_pair Bool.false_ne_true]
      simp [ν, Measure.real]
    let toSec : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] DirectIntegralL2 he ν :=
      { toFun := fun v ↦ DirectIntegralL2.mk he ν
          (fun b : Bool ↦ if b then v.ofLp 1 else v.ofLp 0) (hsq_sec _)
        map_add' := fun u w ↦ by
          rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
          exact Eventually.of_forall fun b ↦ by cases b <;> simp
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
          exact Eventually.of_forall fun b ↦ by cases b <;> simp
        norm_map' := fun v ↦ by
          change ‖DirectIntegralL2.mk he ν (fun b : Bool ↦ if b then v.ofLp 1 else v.ofLp 0)
            (hsq_sec _)‖ = ‖v‖
          rw [norm_mk, hint_bool, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp }
    have hsurj : Function.Surjective toSec := fun q ↦
      Quotient.inductionOn q fun s ↦ by
        let v₀ : EuclideanSpace ℂ (Fin 2) :=
          s.val false • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
            s.val true • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
        refine ⟨v₀, ?_⟩
        change DirectIntegralL2.mk he ν (fun b : Bool ↦ if b then v₀.ofLp 1 else v₀.ofLp 0)
          (hsq_sec _) = DirectIntegralL2.mk he ν s.val s.property
        rw [DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun b ↦ by cases b <;> simp [v₀]
    let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] DirectIntegralL2 he ν :=
      LinearIsometryEquiv.ofSurjective toSec hsurj
    refine ⟨Bool, inferInstance, inferInstance, ν, inferInstance, fun _ ↦ ℂ,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      e, he, ρ, hbd,
      fun b ↦ ⟨fun _ ↦ continuous_of_discreteTopology, hρ_unitary b⟩,
      Eventually.of_forall fun b ↦ (hρ_unitary b).isIrreducibleUnitary_complex,
      U, fun g v ↦ ?_⟩
    change DirectIntegralL2.mk he ν (fun b : Bool ↦
      if b then (onePlusSignZModTwo g v).ofLp 1 else (onePlusSignZModTwo g v).ofLp 0)
      (hsq_sec _) = decomposableOp he ν (fun b ↦ ρ b g) (hbd g)
        (DirectIntegralL2.mk he ν (fun b : Bool ↦ if b then v.ofLp 1 else v.ofLp 0) (hsq_sec _))
    rw [decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    refine Eventually.of_forall fun b ↦ ?_
    cases b <;> simp [ρ]

/-- Negative `[Nontrivial]` witness for `AdmitsIrreducibleDirectIntegral`: on the discrete
topological group `Multiplicative ℤ` and nontrivial Hilbert space $\mathbb{C}$, the strongly
continuous non-unitary scaling representation $g \mapsto 2^{\mathrm{toAdd}(g)}\,\mathrm{id}$ does
not admit an irreducible unitary direct-integral decomposition. -/
theorem exists_nontrivial_not_admitsIrreducibleDirectIntegral :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : CompleteSpace V) (_ : Nontrivial V) (π : ContRepresentation ℂ G V),
      π.IsStronglyContinuous ∧ ¬ π.AdmitsIrreducibleDirectIntegral := by
  let π : ContRepresentation ℂ (Multiplicative ℤ) ℂ :=
    ContRepresentation.ofMonoidHom
      { toFun := fun g ↦ (((2 : ℝ) ^ Multiplicative.toAdd g : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
        map_one' := by simp
        map_mul' := fun g h ↦ by
          simp only [toAdd_mul, zpow_add₀ (two_ne_zero (α := ℝ)), Complex.ofReal_mul,
            smul_mul_smul_comm, mul_one, mul_smul] }
  have hntG : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ), fun h ↦
      zero_ne_one (Multiplicative.ofAdd.injective h)⟩⟩
  refine ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, hntG,
    ℂ, inferInstance, inferInstance, inferInstance, inferInstance, π,
    fun _ ↦ continuous_of_discreteTopology, fun hadm ↦ ?_⟩
  have hle := hadm.norm_apply_le (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ)
  have hval : π (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ) = (2 : ℂ) := by
    change ((((2 : ℝ) ^ (1 : ℤ) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (1 : ℂ) = (2 : ℂ)
    norm_num
  rw [hval] at hle
  norm_num at hle

/-- Tautological unitary character representation $z \mapsto z \cdot \mathrm{id}_{\mathbb{C}}$ of
the compact Lie group `Circle` on $\mathbb{C}$. -/
noncomputable def circleCharRep : ContRepresentation ℂ Circle ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun z ↦ (z : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by rw [Circle.coe_one, one_smul]
      map_mul' := fun z w ↦ by rw [Circle.coe_mul, smul_mul_smul_comm, mul_one, mul_smul] }

/-- Definitional characterization of `circleCharRep` on circle elements. -/
lemma circleCharRep_def (z : Circle) :
    circleCharRep z = (z : ℂ) • (1 : ℂ →L[ℂ] ℂ) := rfl

@[simp, grind =]
theorem circleCharRep_apply (z : Circle) (w : ℂ) :
    circleCharRep z w = (z : ℂ) * w := rfl

/-- The tautological character representation `circleCharRep` of `Circle` on $\mathbb{C}$ is
unitary. -/
theorem isUnitary_circleCharRep : circleCharRep.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map circleCharRep).mpr fun z w ↦ by
    simp [circleCharRep_apply, Circle.norm_coe]

/-- The tautological character representation `circleCharRep` of `Circle` on $\mathbb{C}$ is
strongly continuous. -/
theorem isStronglyContinuous_circleCharRep : circleCharRep.IsStronglyContinuous :=
  fun w ↦ by
    have h : Continuous fun z : Circle ↦ z • w := continuous_id.smul continuous_const
    simpa only [circleCharRep_apply, Circle.smul_def, smul_eq_mul] using h

/-- Compact Lie base case (under standard Lean axioms): the tautological character representation
`circleCharRep`
of `Circle` on $\mathbb{C}$ unconditionally admits an irreducible direct-integral decomposition. -/
theorem admitsIrreducibleDirectIntegral_circleCharRep :
    circleCharRep.AdmitsIrreducibleDirectIntegral :=
  admitsIrreducibleDirectIntegral_of_isIrreducibleUnitary
    isUnitary_circleCharRep.isIrreducibleUnitary_complex isStronglyContinuous_circleCharRep

/-- Euclidean base case (under standard Lean axioms): for every dimension $d \in \mathbb{N}$, the
trivial
representation of `Multiplicative (EuclideanSpace ℝ (Fin d))` on $\mathbb{C}$ unconditionally
admits an irreducible direct-integral decomposition. -/
theorem admitsIrreducibleDirectIntegral_trivial_euclideanSpace (d : ℕ) :
    AdmitsIrreducibleDirectIntegral
      (ContRepresentation.trivial ℂ (Multiplicative (EuclideanSpace ℝ (Fin d))) ℂ) :=
  admitsIrreducibleDirectIntegral_of_isIrreducibleUnitary
    (isIrreducibleUnitary_trivial_complex _) isStronglyContinuous_trivial

/-- Sharpness of strong continuity for `AdmitsIrreducibleDirectIntegral`: equipped with the
indiscrete (`⊤`) topology on `Multiplicative (ZMod 2)`, the unitary sign representation
`zmodTwoSignRep` does not admit an irreducible direct-integral decomposition. -/
theorem not_admitsIrreducibleDirectIntegral_zmodTwoSignRep_top :
    ¬ @AdmitsIrreducibleDirectIntegral (Multiplicative (ZMod 2)) _ ⊤ _ _ _ zmodTwoSignRep := by
  let topG : TopologicalSpace (Multiplicative (ZMod 2)) := ⊤
  rintro ⟨X, _, _, ν, _, H, _, _, _, e, he, ρ, hbd, hscu, _, U, hU⟩
  have hρ_eq (x : X) (w : H x) : ρ x (Multiplicative.ofAdd 1) w = ρ x 1 w := by
    by_contra hne
    have hcont : @Continuous (Multiplicative (ZMod 2)) (H x) topG _ (fun g ↦ ρ x g w) :=
      (hscu x).1 w
    have hopen : @IsOpen (Multiplicative (ZMod 2)) topG
        ((fun g ↦ ρ x g w) ⁻¹' ({ρ x 1 w}ᶜ)) :=
      isClosed_singleton.isOpen_compl.preimage hcont
    rcases (@isOpen_top_iff (Multiplicative (ZMod 2)) _).mp hopen with hemp | huniv
    · have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (fun g ↦ ρ x g w) ⁻¹' ({ρ x 1 w}ᶜ) := hne
      exact Set.notMem_empty _ (hemp ▸ hmem)
    · have hmem : (1 : Multiplicative (ZMod 2)) ∈ (fun g ↦ ρ x g w) ⁻¹' ({ρ x 1 w}ᶜ) :=
        huniv ▸ Set.mem_univ _
      exact hmem rfl
  have hdec_eq : decomposableOp he ν (fun x ↦ ρ x (Multiplicative.ofAdd 1))
        (hbd (Multiplicative.ofAdd 1)) (U (1 : ℂ)) =
      decomposableOp he ν (fun x ↦ ρ x 1) (hbd 1) (U (1 : ℂ)) := by
    refine Quotient.inductionOn (U (1 : ℂ)) fun s ↦ ?_
    change decomposableOp he ν (fun x ↦ ρ x (Multiplicative.ofAdd 1))
        (hbd (Multiplicative.ofAdd 1)) (DirectIntegralL2.mk he ν s.val s.property) =
      decomposableOp he ν (fun x ↦ ρ x 1) (hbd 1) (DirectIntegralL2.mk he ν s.val s.property)
    rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ hρ_eq x (s.val x)
  have hU_eq : U (zmodTwoSignRep (Multiplicative.ofAdd 1) (1 : ℂ)) =
      U (zmodTwoSignRep 1 (1 : ℂ)) := by
    rw [hU (Multiplicative.ofAdd 1) (1 : ℂ), hU 1 (1 : ℂ), hdec_eq]
  have hval := U.injective hU_eq
  simp only [zmodTwoSignRep_apply, zmodTwoSign_ofAdd_one, zmodTwoSign_one, mul_one] at hval
  norm_num at hval

/-- **Mautner–Segal Direct-Integral Decomposition Theorem** (Mautner 1950; Segal 1951): every
strongly continuous unitary representation of a second-countable locally compact Hausdorff
topological group $G$ on a separable nontrivial complete complex Hilbert space $V$ admits a
direct-integral decomposition into irreducible unitary representations over a standard Borel
$s$-finite measure space.

In the Mautner–Segal proof, Zorn's lemma selects a maximal abelian von Neumann subalgebra
$\mathcal{A} \subseteq \pi(G)'$, spectral diagonalization identifies $\mathcal{A}$ with
$L^\infty(X, \nu)$ on a direct integral $\int_X^\oplus H(x)\,d\nu(x)$ over a standard Borel
space, a countable norm-dense $*$-subalgebra of $L^1(G, \mu)$ disintegrates into measurable fiber
representations $\rho_x$, and measurable selection rules out non-scalar commutants on sets of
positive $\nu$-measure by maximality of $\mathcal{A}$. -/
theorem mautner_segal_admitsIrreducibleDirectIntegral
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    π.AdmitsIrreducibleDirectIntegral := by
  have _ : T2Space G := inferInstance
  exact exists_irreducible_directIntegral hπ hcont

/-- On a second-countable locally compact Hausdorff topological group $G$ and a separable
nontrivial complete complex Hilbert space $V$, a strongly continuous representation admits an
irreducible direct-integral decomposition if and only if it is unitary. -/
theorem admitsIrreducibleDirectIntegral_iff_isUnitary
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hcont : π.IsStronglyContinuous) :
    π.AdmitsIrreducibleDirectIntegral ↔ π.IsUnitary :=
  ⟨AdmitsIrreducibleDirectIntegral.isUnitary,
    fun hπ ↦ mautner_segal_admitsIrreducibleDirectIntegral hπ hcont⟩

/-- Finite-dimensional specialization of Mautner–Segal: every strongly continuous unitary
representation of a second-countable locally compact Hausdorff topological group $G$ on a
nontrivial finite-dimensional complex inner-product space $V$ admits an irreducible
direct-integral decomposition. -/
theorem admitsIrreducibleDirectIntegral_of_finiteDimensional
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    π.AdmitsIrreducibleDirectIntegral := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  exact mautner_segal_admitsIrreducibleDirectIntegral hπ hcont

end DirectIntegralDecomposition

end ContRepresentation

namespace TopologicalGroup

universe u

/-- A topological group $G$ is a **Type I group** (postliminal / GCR) when for every strongly
continuous unitary representation $\pi$ of $G$ on a complete complex Hilbert space $H$, the
generated von Neumann algebra $\pi(G)''$ has Murray–von Neumann Type I. -/
def IsTypeIGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H),
    π.IsUnitary → π.IsStronglyContinuous →
      (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : H →L[ℂ] H))).IsTypeI

/-- Definitional characterization of `TopologicalGroup.IsTypeIGroup`. -/
lemma isTypeIGroup_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsTypeIGroup G =
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H),
        π.IsUnitary → π.IsStronglyContinuous →
          (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : H →L[ℂ] H))).IsTypeI := rfl

@[simp, grind =]
theorem isTypeIGroup_iff (G : Type u) [Group G] [TopologicalSpace G] :
    IsTypeIGroup G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H),
        π.IsUnitary → π.IsStronglyContinuous →
          (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : H →L[ℂ] H))).IsTypeI := Iff.rfl

/-- Every commutative topological group $G$ is unconditionally a **Type I group**: for any unitary
representation $\pi$ of $G$, the generated von Neumann algebra $\pi(G)''$ is commutative and hence
Type I. -/
theorem isTypeIGroup_of_commGroup (G : Type u) [CommGroup G] [TopologicalSpace G] :
    IsTypeIGroup G := by
  intro H _ _ _ π hπ _
  let S : Set (H →L[ℂ] H) := Set.range fun g : G ↦ (π g : H →L[ℂ] H)
  let M : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin S
  have hS_comm : S ⊆ (M.commutant : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_commutant_adjoin, Set.union_eq_left.mpr hπ.star_range_subset]
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hM_le : M ≤ M.commutant := VonNeumannAlgebra.adjoin_le_iff.mpr hS_comm
  exact VonNeumannAlgebra.isTypeI_of_mul_comm M fun x y ↦
    Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.mp (hM_le y.property) x.val x.property)

end TopologicalGroup
