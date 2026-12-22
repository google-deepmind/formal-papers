module

public import PaperLib.Algebra.AlgebraVariety.FamilyDegeneration
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Krull Dimension of Algebra Varieties, Orbit Closures, and Rational Parametrizations

Krull dimension foundations on finite-dimensional algebra varieties `AlgStruct K n`:

1. **Nullstellensatz spectrum bridge and coordinate-ring Krull dimension**: Componentwise supremum
   `topologicalKrullDim_eq_iSup_irreducibleComponentsIn`, canonical evaluation map
   `toPrimeSpectrumQuot`, order isomorphisms `closedsOrderIsoPrimeSpectrum` and
   `irreducibleClosedsOrderIsoPrimeSpectrum`, and equality `topologicalKrullDim_eq_ringKrullDim`.
2. **Exact Krull dimension of single orbit closures in characteristic zero**: Via the affine chart
   `D₊(snd) ≅ Spec K[X_{i,j,k}]` of the projective completion `ℙ(Hom(V ⊗ V, V) × K)` and the
   differentiated `GL_n`-action whose kernel is `derivationLieAlgebra K c.Alg`, every orbit closure
   has dimension `n ^ 2 - dim_K Der(c.Alg)` (`topologicalKrullDim_zariskiClosure_orbit`), yielding
   the non-rigidity criterion `not_isRigidIn_of_lt_topologicalKrullDim` and strict orbit-union
   growth `topologicalKrullDim_zariskiClosure_orbitUnion_ge_of_not_degeneratesTo`.
3. **Rational-parametrization dimension upper bound**: Any subset `Z ⊆ AlgStruct K n` contained in
   the Zariski closure of a `d`-parameter rational family `rationalFamily num D` (`D ≠ 0`) has
   topological Krull dimension at most `d`
   (`topologicalKrullDim_le_of_subset_zariskiClosure_rationalFamily`).
4. **Concrete non-vacuity witnesses**: Exact derivation and orbit-closure Krull dimensions for the
   3-dimensional Lie algebra `heisenbergLieStruct K` (`dim Der = 6`, `dim Ō = 3`) and the
   3-dimensional Novikov algebra `nullFiliformNovikovStruct K` (`dim Der = 3`, `dim Ō = 6`).

## Main declarations

- `AlgebraVariety.topologicalKrullDim_eq_iSup_irreducibleComponentsIn`,
  `AlgebraVariety.toPrimeSpectrumQuot`, `AlgebraVariety.closedsOrderIsoPrimeSpectrum`,
  `AlgebraVariety.irreducibleClosedsOrderIsoPrimeSpectrum`,
  `AlgebraVariety.topologicalKrullDim_eq_ringKrullDim`
- `AlgebraVariety.topologicalKrullDim_zariskiClosure_orbit`,
  `AlgebraVariety.topologicalKrullDim_zariskiClosure_orbit_add_finrank`,
  `AlgebraVariety.not_isRigidIn_of_lt_topologicalKrullDim`,
  `AlgebraVariety.topologicalKrullDim_zariskiClosure_orbitUnion_ge_of_not_degeneratesTo`
- `AlgebraVariety.rationalFamily`,
  `AlgebraVariety.topologicalKrullDim_zariskiClosure_rationalFamily_le`,
  `AlgebraVariety.topologicalKrullDim_le_of_subset_zariskiClosure_rationalFamily`,
  `AlgebraVariety.topologicalKrullDim_le_of_zariskiClosure_rationalFamily_eq`
- `AlgebraVariety.heisenbergLieStruct`,
  `AlgebraVariety.finrank_derivationLieAlgebra_heisenbergLieStruct`,
  `AlgebraVariety.topologicalKrullDim_zariskiClosure_orbit_heisenbergLieStruct`,
  `AlgebraVariety.finrank_derivationLieAlgebra_nullFiliformNovikovStruct`,
  `AlgebraVariety.topologicalKrullDim_zariskiClosure_orbit_nullFiliformNovikovStruct`

## References

* Jobir Adashev, Ivan Kaygorodov, Abror Khudoyberdiyev, Aloberdi Sattarov, *The algebraic and
  geometric classification of nilpotent left-symmetric algebras*, arXiv:2106.00336 (2021)
  (source licensed under CC0 1.0).
-/

open scoped Matrix TensorProduct

namespace AlgebraVariety

universe u

@[expose] public section

/-! ### 1. Nullstellensatz Spectrum Bridge and Coordinate-Ring Krull Dimension -/

section NullstellensatzAndKrullDim

/-- For any subset `V ⊆ AlgStruct K n` equipped with the subspace Zariski topology, its
topological Krull dimension equals the supremum over `irreducibleComponentsIn V`. -/
theorem topologicalKrullDim_eq_iSup_irreducibleComponentsIn {K : Type*} [Field K] {n : ℕ}
    (V : Set (AlgStruct K n)) :
    let _ := zariskiTopology K n
    topologicalKrullDim V = ⨆ W : irreducibleComponentsIn V, topologicalKrullDim W.val := by
  dsimp only; let _ := zariskiTopology K n
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine le_antisymm (iSup_le fun C ↦ ?_) (iSup_le fun W ↦ ?_)
  · let img : Set (AlgStruct K n) := (Subtype.val : ↥V → AlgStruct K n) '' C.val
    have himg : img ∈ irreducibleComponentsIn V := by
      rw [irreducibleComponentsIn_def]; exact ⟨C.val, C.property, rfl⟩
    have h := (Topology.IsEmbedding.subtypeVal (p := (· ∈ V))).topologicalKrullDim_preimage img
    rw [Set.preimage_image_eq _ Subtype.val_injective, Subtype.range_val,
      Set.inter_eq_left.mpr (Subtype.coe_image_subset V C.val)] at h
    rw [h]; exact le_iSup_of_le ⟨img, himg⟩ le_rfl
  · have hmem : W.val ∈ (fun S : Set ↥V ↦ (Subtype.val : ↥V → AlgStruct K n) '' S) ''
        irreducibleComponents ↥V := by simpa only [irreducibleComponentsIn_def] using W.property
    rcases hmem with ⟨S, hS, hEq⟩; dsimp only at hEq
    have h := (Topology.IsEmbedding.subtypeVal (p := (· ∈ V))).topologicalKrullDim_preimage
      ((Subtype.val : ↥V → AlgStruct K n) '' S)
    rw [Set.preimage_image_eq _ Subtype.val_injective, Subtype.range_val,
      Set.inter_eq_left.mpr (Subtype.coe_image_subset V S), hEq] at h
    rw [← h]; exact le_iSup_of_le ⟨S, hS⟩ le_rfl

section AlgClosedSpectrum
variable {K : Type*} [Field K] {n : ℕ}

/-- Canonical map sending a point `c : ↥V` to the maximal ideal of
`MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V` given by evaluation. -/
noncomputable def toPrimeSpectrumQuot (V : Set (AlgStruct K n)) (c : ↥V) :
    PrimeSpectrum (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) :=
  let ev : (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) →+* K :=
    Ideal.Quotient.lift (MvPolynomial.vanishingIdeal K V) (MvPolynomial.aeval c.val).toRingHom
      fun _ hp ↦ MvPolynomial.mem_vanishingIdeal_iff.mp hp c.val c.property
  ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩

theorem toPrimeSpectrumQuot_def (V : Set (AlgStruct K n)) (c : ↥V) :
    toPrimeSpectrumQuot V c =
      ⟨RingHom.ker (Ideal.Quotient.lift (MvPolynomial.vanishingIdeal K V)
        (MvPolynomial.aeval c.val).toRingHom
        fun _ hp ↦ MvPolynomial.mem_vanishingIdeal_iff.mp hp c.val c.property),
       RingHom.ker_isPrime _⟩ := rfl

@[simp, grind =] theorem mem_asIdeal_toPrimeSpectrumQuot_iff {V : Set (AlgStruct K n)} {c : ↥V}
    {p : MvPolynomial (Fin n × Fin n × Fin n) K} :
    Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K V) p ∈
        (toPrimeSpectrumQuot V c).asIdeal ↔ MvPolynomial.aeval c.val p = 0 := Iff.rfl

/-- `toPrimeSpectrumQuot V` is continuous with respect to the subspace Zariski topology on `V`. -/
theorem continuous_toPrimeSpectrumQuot (V : Set (AlgStruct K n)) :
    let _ := zariskiTopology K n
    Continuous (toPrimeSpectrumQuot V) := by
  dsimp only; let _ := zariskiTopology K n
  rw [continuous_iff_isClosed]; intro S hS
  obtain ⟨E, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hS
  rw [isClosed_induced_iff]
  refine ⟨MvPolynomial.zeroLocus K
      (Ideal.span (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K V) ⁻¹' E)),
    isClosed_zariskiTopology_iff.mpr (isZariskiClosed_zeroLocus _), ?_⟩
  ext c; rw [MvPolynomial.zeroLocus_span]
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.subset_def, Set.mem_ofPred_eq]
  refine ⟨fun hc x hx ↦ ?_, fun hc p hp ↦ hc _ hp⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; exact hc p hx

section IsAlgClosedBridge
variable [IsAlgClosed K]

/-- **Nullstellensatz closed-set lattice isomorphism.** Over an algebraically closed field `K`,
for any Zariski-closed set `V ⊆ AlgStruct K n`, `Closeds ↥V` is order-isomorphic to
`Closeds (PrimeSpectrum (MvPolynomial _ K ⧸ MvPolynomial.vanishingIdeal K V))`. -/
noncomputable def closedsOrderIsoPrimeSpectrum {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V) :
    let _ := zariskiTopology K n
    TopologicalSpace.Closeds ↥V ≃o
      TopologicalSpace.Closeds
        (PrimeSpectrum
          (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  let π := Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K V)
  let fwd (D : TopologicalSpace.Closeds ↥V) :
      TopologicalSpace.Closeds
        (PrimeSpectrum
          (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) :=
    ⟨PrimeSpectrum.zeroLocus
      ((MvPolynomial.vanishingIdeal K ((Subtype.val : ↥V →
          AlgStruct K n) '' D.carrier)).map π : Set _),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let bwd (C : TopologicalSpace.Closeds
        (PrimeSpectrum
          (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V))) :
      TopologicalSpace.Closeds ↥V :=
    ⟨toPrimeSpectrumQuot V ⁻¹' C.carrier, C.isClosed'.preimage (continuous_toPrimeSpectrumQuot V)⟩
  have hD_closed (D : TopologicalSpace.Closeds ↥V) :
      IsZariskiClosed ((Subtype.val : ↥V → AlgStruct K n) '' D.carrier) := by
    rcases isClosed_induced_iff.mp D.isClosed' with ⟨C₀, hC₀, hEq⟩
    rw [← hEq, Subtype.image_preimage_coe, ← isClosed_zariskiTopology_iff]
    exact (isClosed_zariskiTopology_iff.mpr hV).inter hC₀
  have hleft (D : TopologicalSpace.Closeds ↥V) : bwd (fwd D) = D := by
    apply SetLike.ext; intro c
    let W := (Subtype.val : ↥V → AlgStruct K n) '' D.carrier
    have hW : MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K W) = W := by
      have hc := (hD_closed D).closure_eq; rwa [MvPolynomial.zariskiClosure_apply] at hc
    change toPrimeSpectrumQuot V c ∈
      PrimeSpectrum.zeroLocus ((MvPolynomial.vanishingIdeal K W).map π : Set _) ↔ c ∈ D.carrier
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
    have hiff : MvPolynomial.vanishingIdeal K W ≤
        (toPrimeSpectrumQuot V c).asIdeal.comap π ↔
          c.val ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K W) :=
      ⟨fun h q hq ↦ mem_asIdeal_toPrimeSpectrumQuot_iff.mp (h hq),
       fun h q hq ↦ mem_asIdeal_toPrimeSpectrumQuot_iff.mpr (h q hq)⟩
    rw [hiff, hW]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ Subtype.ext hEq ▸ hx, fun hc ↦ ⟨c, hc, rfl⟩⟩
  have hright (C : TopologicalSpace.Closeds
      (PrimeSpectrum
        (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V))) :
      fwd (bwd C) = C := by
    let J := PrimeSpectrum.vanishingIdeal C.carrier
    have hCJ : PrimeSpectrum.zeroLocus (J : Set _) = C.carrier := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, C.isClosed'.closure_eq]
    have hJrad : J.IsRadical := PrimeSpectrum.isRadical_vanishingIdeal C.carrier
    let I := J.comap π
    have hIrad : I.radical = I := (hJrad.comap π).radical
    have hVI : MvPolynomial.vanishingIdeal K V ≤ I := by
      rw [← Ideal.mk_ker (I := MvPolynomial.vanishingIdeal K V)]; exact Ideal.ker_le_comap π
    have himg : (Subtype.val : ↥V →
        AlgStruct K n) '' (bwd C).carrier = MvPolynomial.zeroLocus K I := by
      apply Set.Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩ q hq
        have hyC : toPrimeSpectrumQuot V y ∈ PrimeSpectrum.zeroLocus (J : Set _) := by
          rw [hCJ]; exact hy
        exact hyC hq
      · intro x hx
        have hxV : x ∈ V := by
          rw [← hV.closure_eq, MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
          exact fun q hq ↦ hx q (hVI hq)
        refine ⟨⟨x, hxV⟩, ?_, rfl⟩
        change toPrimeSpectrumQuot V ⟨x, hxV⟩ ∈ C.carrier
        rw [← hCJ, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
        intro y hy; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y; exact hx q hy
    apply SetLike.ext; intro q
    change q ∈ PrimeSpectrum.zeroLocus
      ((MvPolynomial.vanishingIdeal K ((Subtype.val : ↥V →
          AlgStruct K n) '' (bwd C).carrier)).map π :
        Set _) ↔ q ∈ C.carrier
    rw [himg, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hIrad,
      Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective, hCJ]
  exact
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      map_rel_iff' := @fun D₁ D₂ ↦ ⟨fun h ↦ by
          rw [← hleft D₁, ← hleft D₂]; exact fun x hx ↦ h hx,
        fun h ↦ PrimeSpectrum.zeroLocus_anti_mono
          (Ideal.map_mono (MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono h)))⟩ }

@[simp] theorem closedsOrderIsoPrimeSpectrum_symm_apply {V : Set (AlgStruct K n)}
    (hV : IsZariskiClosed V)
    (C : TopologicalSpace.Closeds
      (PrimeSpectrum
        (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V))) :
    let _ := zariskiTopology K n
    ((closedsOrderIsoPrimeSpectrum hV).symm C : Set V) = toPrimeSpectrumQuot V ⁻¹' (C : Set _) := by
  dsimp only; rfl

/-- Characterization of irreducible closed sets in `TopologicalSpace.Closeds`. -/
theorem isIrreducible_closeds_iff {X : Type*} [TopologicalSpace X]
    (C : TopologicalSpace.Closeds X) :
    IsIrreducible C.carrier ↔
      C ≠ ⊥ ∧ ∀ C₁ C₂ : TopologicalSpace.Closeds X, C ≤ C₁ ⊔ C₂ → C ≤ C₁ ∨ C ≤ C₂ := by
  refine ⟨fun ⟨hne, hpre⟩ ↦ ⟨by rintro rfl; exact Set.not_nonempty_empty hne,
      fun C₁ C₂ hle ↦ isPreirreducible_iff_isClosed_union_isClosed.mp hpre C₁ C₂ C₁.isClosed'
          C₂.isClosed' hle⟩,
    fun ⟨hne, hjoin⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mp fun h0 ↦ hne (SetLike.ext' h0),
      isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hle ↦
        hjoin ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩ hle⟩⟩

/-- **Nullstellensatz `IrreducibleCloseds` to `PrimeSpectrum` order isomorphism.** Over an
algebraically closed field `K`, for any Zariski-closed set `V ⊆ AlgStruct K n`, the dual of
`IrreducibleCloseds ↥V` is order-isomorphic to
`PrimeSpectrum (MvPolynomial _ K ⧸ MvPolynomial.vanishingIdeal K V)`. -/
noncomputable def irreducibleClosedsOrderIsoPrimeSpectrum {V : Set (AlgStruct K n)}
    (hV : IsZariskiClosed V) :
    let _ := zariskiTopology K n
    (TopologicalSpace.IrreducibleCloseds ↥V)ᵒᵈ ≃o
      PrimeSpectrum
        (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  let eCl := closedsOrderIsoPrimeSpectrum hV
  have hirr (D : TopologicalSpace.Closeds ↥V) :
      IsIrreducible D.carrier ↔ IsIrreducible (eCl D).carrier := by
    rw [isIrreducible_closeds_iff, isIrreducible_closeds_iff]
    refine and_congr (not_congr ⟨fun h ↦ by rw [h, map_bot],
        fun h ↦ eCl.injective (h.trans (map_bot eCl).symm)⟩)
      ⟨fun h C₁ C₂ hle ↦ ?_, fun h D₁ D₂ hle ↦ ?_⟩
    · have hle' : D ≤ eCl.symm C₁ ⊔ eCl.symm C₂ := by
        rw [← map_sup eCl.symm, eCl.le_symm_apply]; exact hle
      exact (h _ _ hle').imp (fun h1 ↦ eCl.le_symm_apply.mp h1) (fun h2 ↦ eCl.le_symm_apply.mp h2)
    · have hle' : eCl D ≤ eCl D₁ ⊔ eCl D₂ := by rw [← map_sup eCl]; exact eCl.monotone hle
      exact (h _ _ hle').imp (fun h1 ↦ eCl.map_rel_iff.mp h1) (fun h2 ↦ eCl.map_rel_iff.mp h2)
  let eIrr : TopologicalSpace.IrreducibleCloseds ↥V ≃o
      TopologicalSpace.IrreducibleCloseds
        (PrimeSpectrum
          (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) :=
    { toFun := fun Z ↦ ⟨(eCl ⟨Z.carrier, Z.isClosed'⟩).carrier,
        (hirr ⟨Z.carrier, Z.isClosed'⟩).mp Z.isIrreducible',
            (eCl ⟨Z.carrier, Z.isClosed'⟩).isClosed'⟩
      invFun := fun W ↦ ⟨(eCl.symm ⟨W.carrier, W.isClosed'⟩).carrier,
        (hirr (eCl.symm ⟨W.carrier, W.isClosed'⟩)).mpr (by simpa using W.isIrreducible'),
            (eCl.symm ⟨W.carrier, W.isClosed'⟩).isClosed'⟩
      left_inv := fun Z ↦ TopologicalSpace.IrreducibleCloseds.ext <|
        congrArg TopologicalSpace.Closeds.carrier (eCl.symm_apply_apply ⟨Z.carrier, Z.isClosed'⟩)
      right_inv := fun W ↦ TopologicalSpace.IrreducibleCloseds.ext <|
        congrArg TopologicalSpace.Closeds.carrier (eCl.apply_symm_apply ⟨W.carrier, W.isClosed'⟩)
      map_rel_iff' := @fun Z₁ Z₂ ↦ eCl.map_rel_iff (a := ⟨Z₁.carrier, Z₁.isClosed'⟩) (b :=
          ⟨Z₂.carrier, Z₂.isClosed'⟩) }
  exact eIrr.dual.trans (PrimeSpectrum.pointsEquivIrreducibleCloseds _).symm

/-- **Topological vs. coordinate-ring Krull dimension.** Over an algebraically closed field `K`,
every Zariski-closed set `V ⊆ AlgStruct K n` has topological Krull dimension equal to the ring
Krull dimension of `MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V`. -/
theorem topologicalKrullDim_eq_ringKrullDim {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V) :
    let _ := zariskiTopology K n
    topologicalKrullDim V =
      ringKrullDim
        (MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) := by
  dsimp only; let _ := zariskiTopology K n
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥V) = _
  rw [← Order.krullDim_orderDual]
  exact Order.krullDim_eq_of_orderIso (irreducibleClosedsOrderIsoPrimeSpectrum hV)
end IsAlgClosedBridge
end AlgClosedSpectrum
end NullstellensatzAndKrullDim

end

/-! ### 2. Exact Krull Dimension of Single Orbit Closures in Characteristic Zero -/

section OrbitClosureDimension

open CategoryTheory AlgebraicGeometry HomogeneousLocalization WithConv
  TauCeti.Comodule TauCeti.GeneralLinear

private abbrev TensorHomSpace (K : Type u) [Field K] (n : ℕ) : Type u :=
  ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K] (Fin n → K)

section ComoduleChartHelpers
variable {K H V W : Type u} [Field K] [CommRing H] [HopfAlgebra K H]
  [AddCommGroup V] [Module K V] [TauCeti.Comodule K H V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [TauCeti.Comodule K H W]

attribute [local instance] dual tensor linearHom

private lemma basePointsRep_linearHom_apply (g : WithConv (H →ₐ[K] K)) (f : V →ₗ[K] W) (v : V) :
    basePointsRepresentation (H := H) (V →ₗ[K] W) g f v =
      basePointsRepresentation (H := H) W g (f (basePointsRepresentation (H := H) V g⁻¹ v)) := by
  have hv := LinearMap.congr_fun
    (baseChangeTensorHom_endOfPoint_linearHom (R := K) (H := H) (M := V) (N := W) (A := K)
      g (1 ⊗ₜ[K] f)) (1 ⊗ₜ[K] v)
  simp only [LinearMap.comp_apply, endOfPoint_tmul, one_smul,
    endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
    LinearMap.baseChangeTensorHom_tmul, LinearMap.baseChange_tmul] at hv
  simpa using congrArg (TensorProduct.lid K W) hv

private lemma diff_linearHom_apply
    (d : Derivation K H (TauCeti.Bialgebra.CounitAlgebra K H K)) (f : V →ₗ[K] W) (v : V) :
    differential (R := K) (H := H) (M := V →ₗ[K] W) d f v =
      differential (R := K) (H := H) (M := W) d (f v) -
        f (differential (R := K) (H := H) (M := V) d v) := by
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv K V W).surjective f
  rw [differential_apply, linearHom_coact, LinearEquiv.symm_apply_apply,
    LinearMap.tensorComponent_map, LinearMap.comp_id,
    ← differential_apply (R := K) (H := H) (M := Module.Dual K V ⊗[K] W)]
  have hval (x : Module.Dual K V ⊗[K] W) :
      dualTensorHomEquiv K V W x = dualTensorHom K V W x := by
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv]
  simp only [hval]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | tmul φ w =>
      rw [differential_tensor_tmul, map_add, LinearMap.add_apply,
        dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply,
        differential_dual_apply, neg_smul, map_smul, add_comm, sub_eq_add_neg]
end ComoduleChartHelpers

section AbstractProjectiveOrbitChart

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Abstract affine-chart orbit-closure dimension formula.** Given any finite-dimensional
comodule `M` over a finitely generated commutative Hopf algebra `H` over an algebraically closed
field `K` of characteristic zero, if `eB : M ≃ₗ[K] (σ → K)` is a finite coordinate equivalence and
`pts : ι → WithConv (H →ₐ[K] K)` separates elements of `H`, then the vanishing ideal in
`MvPolynomial σ K` of the rational orbit `i ↦ eB (pts i • v)` has quotient Krull dimension
`finrank_K(range(d ↦ d • v))`. -/
private lemma ringKrullDim_quotient_orbit_vanishingIdeal
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {H M : Type u} [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
    [AddCommGroup M] [Module K M] [TauCeti.Comodule K H M] [Module.Finite K M]
    {σ : Type*} [Finite σ] (eB : M ≃ₗ[K] (σ → K))
    {ι : Type*} (pts : ι → WithConv (H →ₐ[K] K))
    (hsep : ∀ x y : H, (∀ i, (pts i).ofConv x = (pts i).ofConv y) → x = y)
    (v : M) :
    ringKrullDim (MvPolynomial σ K ⧸
      MvPolynomial.vanishingIdeal K
        (Set.range fun i ↦ eB (basePointsRepresentation (H := H) M (pts i) v))) =
      Module.finrank K
        (LinearMap.range ((differential (R := K) (H := H) (M := M)).toLinearMap.flip v)) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let _ : TauCeti.Comodule K H (M × K) := prodTrivial K H
  let N := Module.Dual K (M × K)
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K N
  let φ : N := LinearMap.snd K M K
  let t := SymmetricAlgebra.ι K N φ
  have ht : t ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N φ
  have hm : Module.IsUnimodular K ((v, (1 : K)) : M × K) := Module.isUnimodular_mk_one v
  have hmc : matrixCoefficient (C := H) φ ((v, (1 : K)) : M × K) = 1 := by
    rw [matrixCoefficient_prodTrivial]; simp [φ]
  have hgunit : IsUnit ((AlgHom.id K H) (matrixCoefficient (C := H) φ (v, (1 : K)))) := by
    rw [hmc]; exact isUnit_one
  have hgunit' : IsUnit (((AlgHom.id K H).comp
      (orbitCoordinates (H := H) (v, (1 : K)))).toRingHom t) := by
    change IsUnit ((AlgHom.id K H) (orbitCoordinates (H := H) (v, 1) t))
    rw [orbitCoordinates_ι]; exact hgunit
  have hchart := projectiveOrbitMap_SpecMap_eq_awayLift (H := H)
    (v, (1 : K)) hm (AlgHom.id K H) φ hgunit
  have hid : Spec.map (CommRingCat.ofHom (AlgHom.id K H).toRingHom) = 𝟙 (Spec (.of H)) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id H)) = _; rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [hid, Category.id_comp] at hchart
  let orbAway : Away 𝒜 t →+* H :=
    Away.lift 𝒜 ((AlgHom.id K H).comp (orbitCoordinates (H := H) (v, (1 : K)))).toRingHom hgunit'
  let coord (p : σ) : N := (LinearMap.proj p).comp (eB.toLinearMap.comp (LinearMap.fst K M K))
  let c₀ : N →ₗ[K] K := Module.Dual.eval K (M × K) (0, 1)
  let coeff : N →ₗ[K] (σ → K) :=
    LinearMap.pi fun p ↦ Module.Dual.eval K (M × K) (eB.symm (Pi.single p 1), 0)
  have hdecomp (Φ : N) : Φ = (∑ p, coeff Φ p • coord p) + c₀ Φ • φ := by
    apply LinearMap.ext; intro x
    have hx1 : x.1 = ∑ p, eB x.1 p • eB.symm (Pi.single p 1) := by
      apply eB.injective; rw [map_sum]; ext q; simp [Pi.single_apply]
    have hpair : x = (∑ p, eB x.1 p • (eB.symm (Pi.single p 1), (0 : K))) + x.2 • (0, (1 : K)) := by
      ext1
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]; exact hx1
      · simp [Prod.snd_sum]
    conv_lhs => rw [hpair]
    rw [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [map_smul, smul_eq_mul, coord, coeff, c₀, φ, LinearMap.pi_apply, LinearMap.snd_apply]
    rw [mul_comm (x.2)]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  let deh : SymmetricAlgebra K N →ₐ[K] MvPolynomial σ K :=
    SymmetricAlgebra.lift
      { toFun := fun Φ ↦
          (∑ p, MvPolynomial.C (coeff Φ p) * MvPolynomial.X p) + MvPolynomial.C (c₀ Φ)
        map_add' := fun Φ Ψ ↦ by
          simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; abel
        map_smul' := fun r Φ ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
            ← Finset.mul_sum, ← mul_add, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hdeh_t : deh t = 1 := by
    have hφc : coeff φ = 0 := by ext p; rfl
    have hφ0 : c₀ φ = 1 := rfl
    simp [deh, t, hφc, hφ0]
  have hunit_d : IsUnit (deh.toRingHom t) := by
    change IsUnit (deh t); rw [hdeh_t]; exact isUnit_one
  have hu1 : hunit_d.unit = 1 := Units.ext hdeh_t
  let fwd : Away 𝒜 t →+* MvPolynomial σ K := Away.lift 𝒜 deh.toRingHom hunit_d
  let bwd : MvPolynomial σ K →ₐ[K] Away 𝒜 t :=
    MvPolynomial.aeval fun p ↦ Away.mk 𝒜 ht 1 (SymmetricAlgebra.ι K N (coord p))
      (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N _)
  have hfb : ∀ f, fwd (bwd f) = f := fun f ↦ by
    suffices fwd.comp bwd.toRingHom = RingHom.id _ from RingHom.congr_fun this f
    apply MvPolynomial.ringHom_ext
    · intro r; change fwd (bwd (MvPolynomial.C r)) = MvPolynomial.C r
      rw [MvPolynomial.aeval_C, algebraMap_eq_comp, RingHom.comp_apply,
        ← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap]
      change deh (algebraMap K _ r) = MvPolynomial.C r
      rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · intro p; change fwd (MvPolynomial.aeval _ (MvPolynomial.X p)) = MvPolynomial.X p
      rw [MvPolynomial.aeval_X, Away.lift_mk, hu1]
      simp only [one_pow, inv_one, Units.val_one, mul_one]
      change deh (SymmetricAlgebra.ι K N (coord p)) = MvPolynomial.X p
      have hc0 : c₀ (coord p) = 0 := by
        change eB (0 : M) p = 0; simp
      have hcc (q : σ) : coeff (coord p) q = if q = p then 1 else 0 := by
        change eB (eB.symm (Pi.single q (1 : K))) p = _
        simp [Pi.single_apply, eq_comm]
      simp only [deh, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, hc0,
        map_zero, add_zero, hcc]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne; simp [hne]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
  have h1 : Away.mk 𝒜 ht 1 t (by rw [one_smul]; exact ht) = 1 := by
    apply val_injective; simp
  have hι (Φ : N) : bwd (deh (SymmetricAlgebra.ι K N Φ)) =
      Away.mk 𝒜 ht 1 (SymmetricAlgebra.ι K N Φ)
        (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N Φ) := by
    have hlin (Ψ : N) : Away.mk 𝒜 ht 1 (SymmetricAlgebra.ι K N Ψ)
        (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N Ψ) =
      Away.mkLinearMap ht 1 ⟨SymmetricAlgebra.ι K N Ψ,
        by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N Ψ⟩ := by
      rw [Away.mkLinearMap_apply]
    simp only [deh, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_sum, map_mul, bwd, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      ← Algebra.smul_def]
    have hconst : c₀ Φ • (1 : Away 𝒜 t) =
        Away.mkLinearMap ht 1 (c₀ Φ • ⟨t, by rw [one_smul]; exact ht⟩) := by
      rw [map_smul, Away.mkLinearMap_apply, h1]
    have hterm (p : σ) : coeff Φ p • Away.mk 𝒜 ht 1 (SymmetricAlgebra.ι K N (coord p))
          (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N _) =
        Away.mkLinearMap ht 1 (coeff Φ p • ⟨SymmetricAlgebra.ι K N (coord p),
          by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N _⟩) := by
      rw [map_smul, hlin]
    simp_rw [hterm, ← map_sum (Away.mkLinearMap ht 1),
      show algebraMap K (Away 𝒜 t) (c₀ Φ) = c₀ Φ • (1 : Away 𝒜 t) by
        rw [Algebra.algebraMap_eq_smul_one], hconst, ← map_add (Away.mkLinearMap ht 1), hlin]
    congr 1; apply Subtype.ext
    conv_rhs => rw [hdecomp Φ]
    simp [map_add, map_sum, map_smul, t]
  have hgen : ∀ (d : ℕ) (u : SymmetricAlgebra K N) (hu : u ∈ 𝒜 d),
      bwd (deh u) = Away.mk 𝒜 ht d u (by rwa [smul_eq_mul, mul_one]) := by
    intro d u hu
    induction hu using Submodule.pow_induction_on_left' with
    | algebraMap r =>
        rw [AlgHom.commutes, AlgHom.commutes]; apply val_injective
        rw [val_algebraMap, Away.val_mk,
          IsScalarTower.algebraMap_apply K (SymmetricAlgebra K N) (Localization.Away t) r,
          ← Localization.mk_one_eq_algebraMap]
        exact congrArg _ (Subtype.ext (pow_zero t).symm)
    | add u₁ u₂ i hu₁ hu₂ ih₁ ih₂ =>
        have hadd : Away.mk 𝒜 ht i (u₁ + u₂) (by simpa using add_mem hu₁ hu₂) =
            Away.mk 𝒜 ht i u₁ (by simpa using hu₁) +
              Away.mk 𝒜 ht i u₂ (by simpa using hu₂) := by
          apply val_injective; simp [Away.val_mk, Localization.add_mk_self]
        rw [map_add, map_add, ih₁, ih₂, hadd]
    | mem_mul y hy i u₀ hu₀ ih =>
        obtain ⟨Φ, rfl⟩ := hy
        have hΦ1 : SymmetricAlgebra.ι K N Φ ∈ 𝒜 (1 • 1) := by
          rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N Φ
        have hu₀' : u₀ ∈ 𝒜 (i • 1) := by simpa using hu₀
        have hΦ_u₀ : SymmetricAlgebra.ι K N Φ * u₀ ∈ 𝒜 ((i + 1) • 1) := by
          simpa [add_comm] using SetLike.mul_mem_graded
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N Φ) hu₀
        have hmul_mk : Away.mk 𝒜 ht (i + 1) (SymmetricAlgebra.ι K N Φ * u₀) hΦ_u₀ =
            Away.mk 𝒜 ht 1 _ hΦ1 * Away.mk 𝒜 ht i u₀ hu₀' := by
          apply val_injective; simp [Away.val_mk, Localization.mk_mul, pow_succ']
        rw [map_mul, map_mul, hι Φ, ih, hmul_mk]
  have hbf : ∀ z, bwd (fwd z) = z := fun z ↦ by
    obtain ⟨m, s, hs, rfl⟩ := Away.mk_surjective 𝒜 ht z
    rw [Away.lift_mk, hu1]; simp only [one_pow, inv_one, Units.val_one, mul_one]
    exact hgen m s (by simpa using hs)
  let eChart : Away 𝒜 t ≃+* MvPolynomial σ K :=
    { toFun := fwd, invFun := bwd, left_inv := hbf, right_inv := hfb,
      map_mul' := map_mul _, map_add' := map_add _ }
  let orbPoly : MvPolynomial σ K →+* H := orbAway.comp bwd.toRingHom
  let chartEmb : PrimeSpectrum (MvPolynomial σ K) → Proj 𝒜 :=
    (Proj.awayι 𝒜 t ht one_pos) ∘ PrimeSpectrum.comap fwd
  have hOpenEmb : Topology.IsOpenEmbedding chartEmb :=
    (Proj.awayι 𝒜 t ht one_pos).isOpenEmbedding.comp
      (PrimeSpectrum.homeomorphOfRingEquiv eChart).symm.isOpenEmbedding
  have hpt (x : Spec (.of H)) :
      projectiveOrbitMap (H := H) (v, (1 : K)) hm x =
        chartEmb (PrimeSpectrum.comap orbPoly x) := by
    have h1 := congrArg (fun f : Spec (.of H) ⟶ Proj 𝒜 ↦ f x) hchart
    rw [Scheme.Hom.comp_apply, Spec.map_apply, CommRingCat.hom_ofHom] at h1
    have hcomp : orbPoly.comp fwd = orbAway := RingHom.ext fun z ↦ congrArg orbAway (hbf z)
    refine h1.trans (congrArg (Proj.awayι 𝒜 t ht one_pos) ?_)
    let x' : PrimeSpectrum H := x
    change PrimeSpectrum.comap orbAway x' = PrimeSpectrum.comap fwd (PrimeSpectrum.comap orbPoly x')
    rw [← PrimeSpectrum.comap_comp_apply, hcomp]
  let Oproj := Set.range (projectiveOrbitMap (H := H) (v, (1 : K)) hm)
  have hOproj_eq : Oproj = chartEmb '' Set.range (PrimeSpectrum.comap orbPoly) := by
    ext y; simp only [Oproj, Set.mem_range, Set.mem_image, hpt]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨PrimeSpectrum.comap orbPoly x, ⟨x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  have hpre : chartEmb ⁻¹' closure Oproj = PrimeSpectrum.zeroLocus (RingHom.ker orbPoly) := by
    rw [hOproj_eq, ← hOpenEmb.isInducing.closure_eq_preimage_closure_image]
    have h0 : Set.range (PrimeSpectrum.comap orbPoly) =
        PrimeSpectrum.comap orbPoly '' PrimeSpectrum.zeroLocus (⊥ : Ideal H) := by
      rw [PrimeSpectrum.zeroLocus_bot, Set.image_univ]
    rw [h0, PrimeSpectrum.closure_image_comap_zeroLocus]; rfl
  have hker : RingHom.ker orbPoly = MvPolynomial.vanishingIdeal K
      (Set.range fun i ↦ eB (basePointsRepresentation (H := H) M (pts i) v)) := by
    have hg1 : hgunit'.unit = 1 := by
      ext; change (AlgHom.id K H) (orbitCoordinates (H := H) (v, 1) t) = 1
      rw [orbitCoordinates_ι, hmc]; rfl
    have hev (i : ι) :
        (pts i).ofConv.toRingHom.comp orbPoly =
          (MvPolynomial.aeval (eB (basePointsRepresentation (H := H) M (pts i) v))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; change (pts i).ofConv (orbAway (bwd (MvPolynomial.C r))) =
          MvPolynomial.aeval (eB (basePointsRepresentation (H := H) M (pts i) v)) (MvPolynomial.C r)
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          algebraMap_eq_comp, RingHom.comp_apply, ← HomogeneousLocalization.algebraMap_eq,
          Away.lift_algebraMap]
        change (pts i).ofConv (orbitCoordinates (H := H) ((v, 1) : M × K) (algebraMap K _ r)) = r
        rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      · intro p; change (pts i).ofConv (orbAway (bwd (MvPolynomial.X p))) =
          MvPolynomial.aeval (eB (basePointsRepresentation (H := H) M (pts i) v)) (MvPolynomial.X p)
        rw [MvPolynomial.aeval_X (eB (basePointsRepresentation (H := H) M (pts i) v)) p,
          show bwd (MvPolynomial.X p) = Away.mk 𝒜 ht 1 (SymmetricAlgebra.ι K N (coord p))
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N _) from
              MvPolynomial.aeval_X _ p]
        simp only [orbAway, Away.lift_mk, hg1, one_pow, inv_one, Units.val_one, mul_one]
        change (pts i).ofConv (orbitCoordinates (H := H) ((v, 1) : M × K)
          (SymmetricAlgebra.ι K N (coord p))) =
          eB (basePointsRepresentation (H := H) M (pts i) v) p
        have hpt_orb := AlgHom.congr_fun
          (comp_orbitCoordinates (H := H) ((v, 1) : M × K) (pts i))
          (SymmetricAlgebra.ι K N (coord p))
        rw [AlgHom.comp_apply, basePointsRepresentation_prodTrivial,
          SymmetricAlgebra.lift_ι_apply] at hpt_orb
        exact hpt_orb
    ext f; rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
    refine ⟨fun hf x ⟨i, hx⟩ ↦ ?_, fun hf ↦ hsep _ _ fun i ↦ ?_⟩
    · subst hx
      have h := RingHom.congr_fun (hev i) f
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [← h, hf, map_zero]
    · have h := RingHom.congr_fun (hev i) f
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [map_zero, h]; exact hf _ ⟨i, rfl⟩
  have hdim_sub : topologicalKrullDim ↥(closure Oproj ∩ Set.range chartEmb) =
      topologicalKrullDim Oproj := by
    have hsub1 : Oproj ⊆ closure Oproj ∩ Set.range chartEmb :=
      fun y hy ↦ ⟨subset_closure hy, by rw [hOproj_eq] at hy; exact ⟨_, hy.choose_spec.2⟩⟩
    have hle1 : topologicalKrullDim ↥(closure Oproj ∩ Set.range chartEmb) ≤
        topologicalKrullDim ↥(closure Oproj) :=
      (Topology.IsEmbedding.inclusion Set.inter_subset_left).isInducing.topologicalKrullDim_le
    exact le_antisymm
      (hle1.trans_eq (topologicalKrullDim_closure_range_projectiveOrbitMap (H := H) (v, 1) hm))
      (Topology.IsEmbedding.inclusion hsub1).isInducing.topologicalKrullDim_le
  rw [← Ideal.topologicalKrullDim_zeroLocus, ← hker, ← hpre,
    hOpenEmb.isEmbedding.topologicalKrullDim_preimage, hdim_sub,
    topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range]

end AbstractProjectiveOrbitChart

variable {K : Type u} [Field K] {n : ℕ}

variable (K n) in
private noncomputable abbrev stdComod :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) (Fin n → K) := standardComodule K n

variable (K n) in
private noncomputable abbrev sqComod :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) ((Fin n → K) ⊗[K] (Fin n → K)) :=
  let _ := stdComod K n; tensor K (coordinateHopfAlgebra K n) (Fin n → K) (Fin n → K)

variable (K n) in
private noncomputable abbrev homComod :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) (TensorHomSpace K n) :=
  let _ := stdComod K n; let _ := sqComod K n; linearHom

attribute [local instance] stdComod sqComod homComod
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma basePointsRep_toTensorHom (g : Matrix.GeneralLinearGroup (Fin n) K)
    (c : AlgStruct K n) :
    basePointsRepresentation (H := coordinateHopfAlgebra K n) (TensorHomSpace K n)
        (generalLinearToPoint n g) c.toTensorHom = (conjAction g c).toTensorHom := by
  apply TensorProduct.ext'; intro x y
  rw [basePointsRep_linearHom_apply, basePointsRepresentation_tensor_tmul]
  have hinv : (generalLinearToPoint (R := K) n g)⁻¹ = generalLinearToPoint (R := K) n g⁻¹ := by
    simpa only [pointsMulEquiv_symm_apply] using
      ((pointsMulEquiv (R := K) (A := K) n).symm.map_inv g).symm
  rw [hinv, basePointsRepresentation_eq_mulVec, basePointsRepresentation_eq_mulVec,
    basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint,
    pointToGeneralLinear_generalLinearToPoint]
  simp [AlgStruct.toTensorHom_tmul, conjAction_toBilinMap]

private noncomputable def kerDiffEquivDerivation (c : AlgStruct K n) :
    LinearMap.ker ((differential (R := K) (H := coordinateHopfAlgebra K n)
      (M := TensorHomSpace K n)).toLinearMap.flip c.toTensorHom) ≃ₗ[K]
      TauCeti.derivationLieAlgebra K c.Alg := by
  let eAll :
      Derivation K (coordinateHopfAlgebra K n)
          (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K) ≃ₗ[K]
        Module.End K c.Alg :=
    (tangentLinearEquivMatrix n).trans
      ((Matrix.toLin').trans (LinearMap.toBilinAlg c.toBilinMap).conj)
  have hsymm (z : c.Alg) : (LinearMap.toBilinAlg c.toBilinMap).symm z = z.val :=
    LinearMap.ofBilinAlg_apply z
  have hstd (d : Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K)) (v : Fin n → K) :
      differential (R := K) (H := coordinateHopfAlgebra K n) (M := Fin n → K) d v =
        (tangentMatrix n d) *ᵥ v := by
    rw [differential_apply, LinearMap.tensorComponent_def, standardComodule_coact]
    have h := LinearMap.congr_fun (rid_lTensor_comp_standardCoact K n
      ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K
        (coordinateHopfAlgebra K n) K).toLinearMap ∘ₗ d.toLinearMap)) v
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply] at h
    refine h.trans ?_; congr 1; ext i j; rw [tangentMatrix_apply]; rfl
  have htmul (d : Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K)) (x y : Fin n → K) :
      differential (R := K) (H := coordinateHopfAlgebra K n) (M := TensorHomSpace K n)
          d c.toTensorHom (x ⊗ₜ[K] y) =
        (tangentMatrix n d) *ᵥ c.toBilinMap x y -
          c.toBilinMap ((tangentMatrix n d) *ᵥ x) y -
          c.toBilinMap x ((tangentMatrix n d) *ᵥ y) := by
    rw [diff_linearHom_apply, differential_tensor_tmul, map_add,
      AlgStruct.toTensorHom_tmul, AlgStruct.toTensorHom_tmul, AlgStruct.toTensorHom_tmul,
      hstd, hstd, hstd, sub_add_eq_sub_sub]
  have hmem (d : Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K)) :
      d ∈ LinearMap.ker ((differential (R := K) (H := coordinateHopfAlgebra K n)
          (M := TensorHomSpace K n)).toLinearMap.flip c.toTensorHom) ↔
        eAll d ∈ TauCeti.derivationLieAlgebra K c.Alg := by
    rw [LinearMap.mem_ker, LinearMap.flip_apply, LieHom.coe_toLinearMap,
      TauCeti.mem_derivationLieAlgebra]
    refine ⟨fun hd x y ↦ ?_, fun hD ↦ TensorProduct.ext' fun x y ↦ ?_⟩
    · have h0 := LinearMap.congr_fun hd (x.val ⊗ₜ[K] y.val)
      rw [htmul, LinearMap.zero_apply, sub_sub, sub_eq_zero] at h0
      ext k; simpa [eAll, hsymm, LinearMap.BilinAlg.mul_val] using congrFun h0 k
    · rw [htmul, LinearMap.zero_apply, sub_sub, sub_eq_zero]
      have hxy := congrArg LinearMap.BilinAlg.val
        (hD (LinearMap.toBilinAlg c.toBilinMap x) (LinearMap.toBilinAlg c.toBilinMap y))
      simpa [eAll, hsymm, LinearMap.BilinAlg.mul_val] using hxy
  exact
    { toFun := fun d ↦ ⟨eAll d.val, (hmem d.val).mp d.property⟩
      invFun := fun D ↦ ⟨eAll.symm D.val, (hmem (eAll.symm D.val)).mpr (by simp)⟩
      left_inv := fun d ↦ Subtype.ext (eAll.symm_apply_apply d.val)
      right_inv := fun D ↦ Subtype.ext (eAll.apply_symm_apply D.val)
      map_add' := fun d₁ d₂ ↦ Subtype.ext (map_add eAll d₁.val d₂.val)
      map_smul' := fun r d ↦ Subtype.ext (map_smul eAll r d.val) }

/-- **Exact Krull dimension of single orbit closures in characteristic zero.** Over an
algebraically closed field `K` of characteristic zero, the topological Krull dimension of
`MvPolynomial.zariskiClosure K (orbit c)` equals `n ^ 2 - dim_K Der(c.Alg)`. -/
public theorem topologicalKrullDim_zariskiClosure_orbit [IsAlgClosed K] [CharZero K]
    (c : AlgStruct K n) :
    let _ := zariskiTopology K n
    topologicalKrullDim (MvPolynomial.zariskiClosure K (orbit c)) =
      (n ^ 2 - Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) : ℕ) := by
  dsimp only; let _ := zariskiTopology K n
  have horb : (Set.range fun g : Matrix.GeneralLinearGroup (Fin n) K ↦
      (algStructEquivTensorHom K n).symm
        (basePointsRepresentation (H := coordinateHopfAlgebra K n) (TensorHomSpace K n)
          (generalLinearToPoint n g) c.toTensorHom)) = orbit c := by
    ext d; simp only [Set.mem_range, mem_orbit_iff, basePointsRep_toTensorHom]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
    · rw [← hg]; exact ((algStructEquivTensorHom K n).symm_apply_apply (conjAction g c)).symm
    · rw [← hg]; exact (algStructEquivTensorHom K n).symm_apply_apply (conjAction g c)
  rw [topologicalKrullDim_eq_ringKrullDim ((MvPolynomial.zariskiClosure K).isClosed_closure _),
    MvPolynomial.vanishingIdeal_zariskiClosure, ← horb,
    ringKrullDim_quotient_orbit_vanishingIdeal (algStructEquivTensorHom K n).symm
      (generalLinearToPoint (R := K) n)
      (fun _ _ h ↦ eq_of_forall_generalLinearToPoint_apply_eq h) c.toTensorHom]
  congr 1
  have hrk := LinearMap.finrank_range_add_finrank_ker
    ((differential (R := K) (H := coordinateHopfAlgebra K n)
      (M := TensorHomSpace K n)).toLinearMap.flip c.toTensorHom)
  have hdom : Module.finrank K (Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K)) = n ^ 2 := by
    rw [(tangentLinearEquivMatrix (R := K) (B := K) n).finrank_eq,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hker_eq := (kerDiffEquivDerivation c).finrank_eq
  rw [hdom] at hrk
  have hrk' : Module.finrank K (LinearMap.range
      ((differential (R := K) (H := coordinateHopfAlgebra K n)
        (M := TensorHomSpace K n)).toLinearMap.flip c.toTensorHom)) +
      Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) = n ^ 2 := by
    rwa [← hker_eq]
  exact Nat.eq_sub_of_add_eq hrk'

/-- Additive form of the orbit-closure dimension formula:
`topologicalKrullDim (zariskiClosure (orbit c)) + finrank Der(c) = n ^ 2`. -/
public theorem topologicalKrullDim_zariskiClosure_orbit_add_finrank
    [IsAlgClosed K] [CharZero K] (c : AlgStruct K n) :
    let _ := zariskiTopology K n
    topologicalKrullDim (MvPolynomial.zariskiClosure K (orbit c)) +
      Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) = (n ^ 2 : ℕ) := by
  dsimp only; let _ := zariskiTopology K n
  rw [topologicalKrullDim_zariskiClosure_orbit c]
  have hle := finrank_derivationLieAlgebra_le_sq c
  norm_cast; omega

/-- **Dimension non-rigidity criterion.** Over an algebraically closed field `K` of characteristic
zero, if `V` is Zariski-closed and `GL_n(K)`-invariant and every irreducible component
`W ∈ irreducibleComponentsIn V` has Krull dimension strictly larger than
`n ^ 2 - finrank Der(c.Alg)`, then `c` is not rigid in `V`. -/
public theorem not_isRigidIn_of_lt_topologicalKrullDim [IsAlgClosed K] [CharZero K]
    {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V)
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    {c : AlgStruct K n}
    (hlt : ∀ W ∈ irreducibleComponentsIn V,
      let _ := zariskiTopology K n
      ((n ^ 2 - Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) : ℕ) : WithBot ℕ∞) <
        topologicalKrullDim W) :
    ¬ IsRigidIn V c := by
  let _ := zariskiTopology K n
  intro hrig
  have h := hlt _ (hrig.zariskiClosure_orbit_mem_irreducibleComponentsIn hV hinv)
  dsimp only at h; rw [topologicalKrullDim_zariskiClosure_orbit c] at h; exact lt_irrefl _ h

/-- If the Zariski closure of `orbitUnion μ I` is irreducible and contains `μ a₁, μ a₂`
(`a₁, a₂ ∈ I`) with `¬ DegeneratesTo (μ a₁) (μ a₂)`, then its topological Krull dimension is at
least `n ^ 2 - finrank Der(μ a₁) + 1`. -/
public theorem topologicalKrullDim_zariskiClosure_orbitUnion_ge_of_not_degeneratesTo
    [IsAlgClosed K] [CharZero K] {α : Type*} {μ : α → AlgStruct K n} {I : Set α}
    (hirr : @IsIrreducible _ (zariskiTopology K n)
      (MvPolynomial.zariskiClosure K (orbitUnion μ I)))
    {a₁ a₂ : α} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hndeg : ¬ DegeneratesTo (μ a₁) (μ a₂)) :
    let _ := zariskiTopology K n
    ((n ^ 2 - Module.finrank K (TauCeti.derivationLieAlgebra K (μ a₁).Alg) + 1 : ℕ) :
      WithBot ℕ∞) ≤ topologicalKrullDim (MvPolynomial.zariskiClosure K (orbitUnion μ I)) := by
  dsimp only; let _ := zariskiTopology K n
  have hsub : MvPolynomial.zariskiClosure K (orbit (μ a₁)) ⊂
      MvPolynomial.zariskiClosure K (orbitUnion μ I) :=
    Set.ssubset_iff_subset_ne.mpr
      ⟨(MvPolynomial.zariskiClosure K).monotone (orbit_subset_orbitUnion ha₁), fun hEq ↦ hndeg <| by
        rw [degeneratesTo_def, hEq]; exact FamilyDegeneratesTo.self_of_mem ha₂⟩
  have hle := hirr.topologicalKrullDim_add_one_le
    (isClosed_zariskiTopology_iff.mpr ((MvPolynomial.zariskiClosure K).isClosed_closure _)) hsub
  rw [topologicalKrullDim_zariskiClosure_orbit (μ a₁)] at hle
  simpa only [Nat.cast_add, Nat.cast_one] using hle

end OrbitClosureDimension

/-! ### 3. Rational-Parametrization Dimension Upper Bound -/

@[expose] public section

section RationalParametrization

/-- Rational family of `n`-dimensional structure constant tensors with numerators `num` and common
denominator `D`, evaluated by `MvPolynomial.aeval y (num ijk) / MvPolynomial.aeval y D`. -/
noncomputable def rationalFamily {K σ : Type*} [Field K] {n : ℕ}
    (num : (Fin n × Fin n × Fin n) → MvPolynomial σ K) (D : MvPolynomial σ K)
    (y : σ → K) : AlgStruct K n :=
  fun ijk ↦ MvPolynomial.aeval y (num ijk) / MvPolynomial.aeval y D

theorem rationalFamily_def {K σ : Type*} [Field K] {n : ℕ}
    (num : (Fin n × Fin n × Fin n) → MvPolynomial σ K) (D : MvPolynomial σ K) (y : σ → K) :
    rationalFamily num D y =
      fun ijk ↦ MvPolynomial.aeval y (num ijk) / MvPolynomial.aeval y D := rfl

@[simp, grind =] theorem rationalFamily_apply {K σ : Type*} [Field K] {n : ℕ}
    (num : (Fin n × Fin n × Fin n) → MvPolynomial σ K) (D : MvPolynomial σ K) (y : σ → K)
    (ijk : Fin n × Fin n × Fin n) :
    rationalFamily num D y ijk = MvPolynomial.aeval y (num ijk) / MvPolynomial.aeval y D := rfl

/-- **Rational-parametrization Krull dimension upper bound (closure form).** Over an algebraically
closed field `K`, for any `d : ℕ`, nonzero denominator `D : MvPolynomial (Fin d) K`, and numerators
`num`, the Zariski closure of `rationalFamily num D '' {y : Fin d → K | aeval y D ≠ 0}` has
topological Krull dimension at most `d`. -/
theorem topologicalKrullDim_zariskiClosure_rationalFamily_le
    {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (num : (Fin n × Fin n × Fin n) → MvPolynomial (Fin d) K)
    {D : MvPolynomial (Fin d) K} (hD : D ≠ 0) :
    let _ := zariskiTopology K n
    topologicalKrullDim (MvPolynomial.zariskiClosure K
      (rationalFamily num D '' {y : Fin d → K | MvPolynomial.aeval y D ≠ 0})) ≤ d := by
  dsimp only; let _ := zariskiTopology K n
  let S := rationalFamily num D '' {y : Fin d → K | MvPolynomial.aeval y D ≠ 0}
  let Z₀ := MvPolynomial.zariskiClosure K S
  rw [topologicalKrullDim_eq_ringKrullDim ((MvPolynomial.zariskiClosure K).isClosed_closure S)]
  let B := Localization.Away D
  let φ : MvPolynomial (Fin n × Fin n × Fin n) K →ₐ[K] B :=
    MvPolynomial.aeval fun ijk ↦
      algebraMap (MvPolynomial (Fin d) K) B (num ijk) * IsLocalization.Away.invSelf (S := B) D
  have hker : RingHom.ker φ.toRingHom = MvPolynomial.vanishingIdeal K Z₀ := by
    rw [MvPolynomial.vanishingIdeal_zariskiClosure]
    have hev (y : Fin d → K) (hy : MvPolynomial.aeval y D ≠ 0) :
        (IsLocalization.Away.liftAlgHom (A := K) (S := B) D
          (f := MvPolynomial.aeval y) (isUnit_iff_ne_zero.mpr hy)).comp φ =
          MvPolynomial.aeval (rationalFamily num D y) := by
      let evy : B →ₐ[K] K := IsLocalization.Away.liftAlgHom (A := K) (S := B) D
        (f := MvPolynomial.aeval y) (isUnit_iff_ne_zero.mpr hy)
      apply MvPolynomial.algHom_ext; intro ijk
      change evy (φ (MvPolynomial.X ijk)) =
        MvPolynomial.aeval (rationalFamily num D y) (MvPolynomial.X ijk)
      rw [MvPolynomial.aeval_X (rationalFamily num D y) ijk, rationalFamily_apply,
        show φ (MvPolynomial.X ijk) =
          algebraMap (MvPolynomial (Fin d) K) B (num ijk) *
            IsLocalization.Away.invSelf (S := B) D from MvPolynomial.aeval_X _ ijk,
        map_mul]
      have hnum : evy (algebraMap (MvPolynomial (Fin d) K) B (num ijk)) =
          MvPolynomial.aeval y (num ijk) :=
        IsLocalization.Away.lift_eq (S := B) D (isUnit_iff_ne_zero.mpr hy) (num ijk)
      have hden : evy (algebraMap (MvPolynomial (Fin d) K) B D) = MvPolynomial.aeval y D :=
        IsLocalization.Away.lift_eq (S := B) D (isUnit_iff_ne_zero.mpr hy) D
      have hinv : evy (IsLocalization.Away.invSelf (S := B) D) = (MvPolynomial.aeval y D)⁻¹ := by
        apply mul_left_cancel₀ hy
        rw [mul_inv_cancel₀ hy, ← hden, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [hnum, hinv, div_eq_mul_inv]
    ext f; rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
    refine ⟨fun hf x ⟨y, hy, hEq⟩ ↦ ?_, fun hf ↦ ?_⟩
    · subst hEq
      let evy : B →ₐ[K] K := IsLocalization.Away.liftAlgHom (A := K) (S := B) D
        (f := MvPolynomial.aeval y) (isUnit_iff_ne_zero.mpr hy)
      have h : evy (φ f) = MvPolynomial.aeval (rationalFamily num D y) f :=
        AlgHom.congr_fun (hev y hy) f
      rw [← h]; exact (congrArg evy hf).trans (map_zero evy)
    · obtain ⟨⟨q, ⟨_, m, rfl⟩⟩, hqm⟩ := IsLocalization.surj (Submonoid.powers D) (φ f)
      have hqvan : q ∈ MvPolynomial.vanishingIdeal K
          {y : Fin d → K | MvPolynomial.aeval y D ≠ 0} := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]; intro y hy
        let evy : B →ₐ[K] K := IsLocalization.Away.liftAlgHom (A := K) (S := B) D
          (f := MvPolynomial.aeval y) (isUnit_iff_ne_zero.mpr hy)
        have h1 := congrArg evy hqm
        have heq (p : MvPolynomial (Fin d) K) :
            evy (algebraMap (MvPolynomial (Fin d) K) B p) = MvPolynomial.aeval y p :=
          IsLocalization.Away.lift_eq (S := B) D (isUnit_iff_ne_zero.mpr hy) p
        rw [map_mul, heq, heq] at h1
        have h0 : evy (φ f) = 0 := by
          have h2 : evy (φ f) = MvPolynomial.aeval (rationalFamily num D y) f :=
            AlgHom.congr_fun (hev y hy) f
          rw [h2]; exact hf _ ⟨y, hy, rfl⟩
        rw [h0, zero_mul] at h1; exact h1.symm
      rw [vanishingIdeal_aeval_ne_zero hD, Ideal.mem_bot] at hqvan
      rw [hqvan, map_zero] at hqm
      exact (IsLocalization.map_units B (⟨D ^ m, m, rfl⟩ : Submonoid.powers D)).mul_left_eq_zero.mp
        hqm
  let A := MvPolynomial (Fin n × Fin n × Fin n) K ⧸ MvPolynomial.vanishingIdeal K Z₀
  let ψ : A →ₐ[K] B := Ideal.Quotient.liftₐ (MvPolynomial.vanishingIdeal K Z₀) φ
    fun p hp ↦ by
      have hp' : p ∈ RingHom.ker φ.toRingHom := hker ▸ hp
      exact hp'
  have hψinj : Function.Injective ψ := by
    rw [← AlgHom.coe_toRingHom, RingHom.injective_iff_ker_eq_bot]; ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ p = 0 ↔ Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K Z₀) p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker, RingHom.mem_ker]; rfl
  have hBdom : IsDomain B :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  have hAdom : IsDomain A := hψinj.isDomain ψ.toRingHom
  have hBft : Algebra.FiniteType K B := inferInstance
  have hdimB : (Algebra.trdeg K B).toNat = d := by
    have h := (TauCeti.ringKrullDim_eq_toNat_trdeg K B).symm.trans <| by
      rw [TauCeti.ringKrullDim_localization_away K hD B,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    norm_cast at h
  have hnat_le : (Algebra.trdeg K A).toNat ≤ d :=
    hdimB ▸ Cardinal.toNat_le_toNat (trdeg_le_of_injective ψ hψinj)
      (trdeg_lt_aleph0_of_finiteType (R := K) (S := B))
  rw [show ringKrullDim A = (Algebra.trdeg K A).toNat from TauCeti.ringKrullDim_eq_toNat_trdeg K A]
  exact_mod_cast hnat_le

/-- **Rational-parametrization Krull dimension upper bound (inclusion form).** -/
theorem topologicalKrullDim_le_of_subset_zariskiClosure_rationalFamily
    {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ} {Z : Set (AlgStruct K n)}
    (num : (Fin n × Fin n × Fin n) → MvPolynomial (Fin d) K)
    {D : MvPolynomial (Fin d) K} (hD : D ≠ 0)
    (hZ : Z ⊆ MvPolynomial.zariskiClosure K
      (rationalFamily num D '' {y : Fin d → K | MvPolynomial.aeval y D ≠ 0})) :
    let _ := zariskiTopology K n
    topologicalKrullDim Z ≤ d := by
  dsimp only; let _ := zariskiTopology K n
  exact (Topology.IsEmbedding.inclusion hZ).isInducing.topologicalKrullDim_le.trans
    (topologicalKrullDim_zariskiClosure_rationalFamily_le num hD)

/-- **Rational-parametrization Krull dimension upper bound (equality form).** -/
theorem topologicalKrullDim_le_of_zariskiClosure_rationalFamily_eq
    {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ} {Z : Set (AlgStruct K n)}
    (num : (Fin n × Fin n × Fin n) → MvPolynomial (Fin d) K)
    {D : MvPolynomial (Fin d) K} (hD : D ≠ 0)
    (hZ : MvPolynomial.zariskiClosure K
      (rationalFamily num D '' {y : Fin d → K | MvPolynomial.aeval y D ≠ 0}) = Z) :
    let _ := zariskiTopology K n
    topologicalKrullDim Z ≤ d :=
  topologicalKrullDim_le_of_subset_zariskiClosure_rationalFamily num hD hZ.symm.subset
end RationalParametrization

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Direct pattern-matched presentation of the 3-dimensional Heisenberg Lie algebra
(`e₀ * e₁ = e₂`, `e₁ * e₀ = -e₂`) over `R`. -/
def heisenbergLieStruct (R : Type*) [CommRing R] : AlgStruct R 3
  | (0, 1, 2) => 1
  | (1, 0, 2) => -1
  | _ => 0

theorem heisenbergLieStruct_def (R : Type*) [CommRing R] (ijk : Fin 3 × Fin 3 × Fin 3) :
    heisenbergLieStruct R ijk =
      if ijk = (0, 1, 2) then 1 else if ijk = (1, 0, 2) then -1 else 0 := by
  rcases ijk with ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

@[simp, grind =] theorem heisenbergLieStruct_apply (R : Type*) [CommRing R] (i j k : Fin 3) :
    heisenbergLieStruct R (i, j, k) =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Over any field `K`, the derivation Lie algebra of `heisenbergLieStruct K` has dimension `6`. -/
theorem finrank_derivationLieAlgebra_heisenbergLieStruct (K : Type*) [Field K] :
    Module.finrank K (TauCeti.derivationLieAlgebra K (heisenbergLieStruct K).Alg) = 6 := by
  rw [(derivationLieAlgebraEquivKer (heisenbergLieStruct K)).finrank_eq]
  let mkVec (u : Fin 6 → K) : Fin 3 × Fin 3 → K := fun pq ↦
    match pq.1, pq.2 with
    | 0, 0 => u 0 | 0, 1 => u 1 | 0, 2 => 0
    | 1, 0 => u 2 | 1, 1 => u 3 | 1, 2 => 0
    | 2, 0 => u 4 | 2, 1 => u 5 | 2, 2 => u 0 + u 3
  have hmem (u : Fin 6 → K) :
      mkVec u ∈ LinearMap.ker (derivationSystemMatrix (heisenbergLieStruct K)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨i, j, k⟩
    let D : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q ↦ mkVec u (p, q)
    change (derivationSystemMatrix (heisenbergLieStruct K) *ᵥ fun pq ↦ D pq.1 pq.2) (i, j, k) = 0
    rw [derivationSystemMatrix_mulVec]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.sum_univ_three, D, Matrix.of_apply, mkVec, heisenbergLieStruct_apply,
        Fin.isValue] <;> norm_num
  have hker (v : Fin 3 × Fin 3 → K)
      (hv : v ∈ LinearMap.ker (derivationSystemMatrix (heisenbergLieStruct K)).mulVecLin) :
      mkVec ![v (0, 0), v (0, 1), v (1, 0), v (1, 1), v (2, 0), v (2, 1)] = v := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let D : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q ↦ v (p, q)
    have h0 (i j k : Fin 3) :
        (derivationSystemMatrix (heisenbergLieStruct K) *ᵥ fun pq ↦ D pq.1 pq.2) (i, j, k) = 0 :=
      congrFun hv (i, j, k)
    have h02 : v (0, 2) = 0 := by
      have h := h0 0 1 0; rw [derivationSystemMatrix_mulVec] at h
      simpa [D, heisenbergLieStruct_apply] using h
    have h12 : v (1, 2) = 0 := by
      have h := h0 0 1 1; rw [derivationSystemMatrix_mulVec] at h
      simpa [D, heisenbergLieStruct_apply] using h
    have h22 : v (2, 2) = v (0, 0) + v (1, 1) := by
      have h := h0 0 1 2; rw [derivationSystemMatrix_mulVec] at h
      have h' : v (2, 2) - v (0, 0) - v (1, 1) = 0 := by
        simpa [Fin.sum_univ_three, D, heisenbergLieStruct_apply] using h
      exact eq_of_sub_eq_zero (by rw [← h']; ring)
    ext ⟨p, q⟩; fin_cases p <;> fin_cases q <;> simp [mkVec, h02, h12, h22]
  let e : (Fin 6 → K) ≃ₗ[K]
      LinearMap.ker (derivationSystemMatrix (heisenbergLieStruct K)).mulVecLin :=
    { toFun := fun u ↦ ⟨mkVec u, hmem u⟩
      invFun := fun v ↦ ![v.val (0, 0), v.val (0, 1), v.val (1, 0), v.val (1, 1), v.val
          (2, 0), v.val (2, 1)]
      left_inv := fun u ↦ by ext m; fin_cases m <;> rfl
      right_inv := fun v ↦ Subtype.ext (hker v.val v.property)
      map_add' := fun u₁ u₂ ↦ Subtype.ext <| funext fun ⟨p, q⟩ ↦ by
        fin_cases p <;> fin_cases q <;> simp [mkVec, add_add_add_comm]
      map_smul' := fun r u ↦ Subtype.ext <| funext fun ⟨p, q⟩ ↦ by
        fin_cases p <;> fin_cases q <;> simp [mkVec, mul_add] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Over an algebraically closed field `K` of characteristic zero, the Zariski closure of the
`GL_3(K)`-orbit of `heisenbergLieStruct K` has topological Krull dimension `3` (`= 3^2 - 6`). -/
theorem topologicalKrullDim_zariskiClosure_orbit_heisenbergLieStruct
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    let _ := zariskiTopology K 3
    topologicalKrullDim (MvPolynomial.zariskiClosure K (orbit (heisenbergLieStruct K))) = 3 := by
  dsimp only; let _ := zariskiTopology K 3
  rw [topologicalKrullDim_zariskiClosure_orbit (heisenbergLieStruct K),
    finrank_derivationLieAlgebra_heisenbergLieStruct K]
  rfl

/-- Over any field `K`, the derivation Lie algebra of `nullFiliformNovikovStruct K` has dimension
`3`. -/
theorem finrank_derivationLieAlgebra_nullFiliformNovikovStruct (K : Type*) [Field K] :
    Module.finrank K (TauCeti.derivationLieAlgebra K (nullFiliformNovikovStruct K).Alg) = 3 := by
  rw [(derivationLieAlgebraEquivKer (nullFiliformNovikovStruct K)).finrank_eq]
  let mkVec (u : Fin 3 → K) : Fin 3 × Fin 3 → K := fun pq ↦
    match pq.1, pq.2 with
    | 0, 0 => u 0 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => u 1 | 1, 1 => 2 * u 0 | 1, 2 => 0
    | 2, 0 => u 2 | 2, 1 => 2 * u 1 | 2, 2 => 3 * u 0
  have hmem (u : Fin 3 → K) :
      mkVec u ∈ LinearMap.ker (derivationSystemMatrix (nullFiliformNovikovStruct K)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨i, j, k⟩
    let D : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q ↦ mkVec u (p, q)
    change (derivationSystemMatrix (nullFiliformNovikovStruct K) *ᵥ fun pq ↦ D pq.1 pq.2)
      (i, j, k) = 0
    rw [derivationSystemMatrix_mulVec]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.sum_univ_three, D, Matrix.of_apply, mkVec, nullFiliformNovikovStruct_apply,
        Fin.isValue] <;> norm_num <;> ring
  have hker (v : Fin 3 × Fin 3 → K)
      (hv : v ∈ LinearMap.ker (derivationSystemMatrix (nullFiliformNovikovStruct K)).mulVecLin) :
      mkVec ![v (0, 0), v (1, 0), v (2, 0)] = v := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let D : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q ↦ v (p, q)
    have h0 (i j k : Fin 3) :
        (derivationSystemMatrix (nullFiliformNovikovStruct K) *ᵥ fun pq ↦ D pq.1 pq.2)
          (i, j, k) = 0 := congrFun hv (i, j, k)
    have eq01 : v (0, 1) = 0 := by
      have h := h0 0 0 0; rw [derivationSystemMatrix_mulVec] at h
      simpa [D, nullFiliformNovikovStruct_apply] using h
    have eq11 : v (1, 1) = 2 * v (0, 0) := by
      have h := h0 0 0 1; rw [derivationSystemMatrix_mulVec] at h
      have h' : v (1, 1) - v (0, 0) - v (0, 0) = 0 := by
        simpa [Fin.sum_univ_three, D, nullFiliformNovikovStruct_apply] using h
      exact eq_of_sub_eq_zero (by rw [← h']; ring)
    have eq21 : v (2, 1) = 2 * v (1, 0) := by
      have h := h0 0 0 2; rw [derivationSystemMatrix_mulVec] at h
      have h' : v (2, 1) - v (1, 0) - v (1, 0) = 0 := by
        simpa [Fin.sum_univ_three, D, nullFiliformNovikovStruct_apply] using h
      exact eq_of_sub_eq_zero (by rw [← h']; ring)
    have eq02 : v (0, 2) = 0 := by
      have h := h0 0 1 0; rw [derivationSystemMatrix_mulVec] at h
      simpa [D, nullFiliformNovikovStruct_apply] using h
    have eq12 : v (1, 2) = 0 := by
      have h := h0 0 1 1; rw [derivationSystemMatrix_mulVec] at h
      simpa [Fin.sum_univ_three, D, nullFiliformNovikovStruct_apply, eq01] using h
    have eq22 : v (2, 2) = 3 * v (0, 0) := by
      have h := h0 0 1 2; rw [derivationSystemMatrix_mulVec] at h
      have h' : v (2, 2) - v (0, 0) - 2 * v (0, 0) = 0 := by
        simpa [Fin.sum_univ_three, D, nullFiliformNovikovStruct_apply, eq11] using h
      exact eq_of_sub_eq_zero (by rw [← h']; ring)
    ext ⟨p, q⟩
    fin_cases p <;> fin_cases q <;> simp [mkVec, eq01, eq11, eq21, eq02, eq12, eq22]
  let e : (Fin 3 → K) ≃ₗ[K]
      LinearMap.ker (derivationSystemMatrix (nullFiliformNovikovStruct K)).mulVecLin :=
    { toFun := fun u ↦ ⟨mkVec u, hmem u⟩
      invFun := fun v ↦ ![v.val (0, 0), v.val (1, 0), v.val (2, 0)]
      left_inv := fun u ↦ by ext m; fin_cases m <;> rfl
      right_inv := fun v ↦ Subtype.ext (hker v.val v.property)
      map_add' := fun u₁ u₂ ↦ Subtype.ext <| funext fun ⟨p, q⟩ ↦ by
        fin_cases p <;> fin_cases q <;> simp [mkVec, mul_add]
      map_smul' := fun r u ↦ Subtype.ext <| funext fun ⟨p, q⟩ ↦ by
        fin_cases p <;> fin_cases q <;> simp [mkVec, mul_left_comm] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Over an algebraically closed field `K` of characteristic zero, the Zariski closure of the
`GL_3(K)`-orbit of `nullFiliformNovikovStruct K` has topological Krull dimension `6` (`= 3^2 - 3`).
-/
theorem topologicalKrullDim_zariskiClosure_orbit_nullFiliformNovikovStruct
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    let _ := zariskiTopology K 3
    topologicalKrullDim
      (MvPolynomial.zariskiClosure K (orbit (nullFiliformNovikovStruct K))) = 6 := by
  dsimp only; let _ := zariskiTopology K 3
  rw [topologicalKrullDim_zariskiClosure_orbit (nullFiliformNovikovStruct K),
    finrank_derivationLieAlgebra_nullFiliformNovikovStruct K]
  rfl

end Witnesses

end

end AlgebraVariety
