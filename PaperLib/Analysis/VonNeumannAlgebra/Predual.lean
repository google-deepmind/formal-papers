module

public import PaperLib.Analysis.VonNeumannAlgebra.PredualRepresentation

/-!
# Von Neumann Algebra Preduals, Self-Adjoint Preduals, and Sakai Duality

This module defines the standalone Banach predual $M_*$ (`VonNeumannAlgebra.Predual M`) of a
concrete von Neumann algebra $M \subseteq \mathcal{B}(\mathcal{H})$ and its real Banach
subspace $M_{*,\mathrm{sa}}$ of Hermitian ultraweakly continuous functionals
(`VonNeumannAlgebra.SelfAdjointPredual M`), establishes the $\ell^2(\mathbb{N}, \mathcal{H})$
vector-series and Cartesian decompositions, and derives Sakai's isometric predual-dual isomorphism
$(M_*)^* \simeq_{\mathbb{C}} M$ together with its real self-adjoint counterpart
$(M_{*,\mathrm{sa}})^* \cong M_{\mathrm{sa}}$.

## Main declarations

* `VonNeumannAlgebra.Predual`, `VonNeumannAlgebra.Predual.toStrongDual`,
  `VonNeumannAlgebra.Predual.mem_predualSubmodule`,
  `VonNeumannAlgebra.Predual.toStrongDualHom`,
  `VonNeumannAlgebra.Predual.toPredualSubmoduleEquiv`,
  `VonNeumannAlgebra.Predual.isometry_toStrongDual`,
  `VonNeumannAlgebra.Predual.continuous_toStrongDual`,
  `VonNeumannAlgebra.instCompleteSpacePredual`: the standalone Banach predual $M_*$ equipped with
  direct Banach and scalar-tower instances.
* `VonNeumannAlgebra.Predual.vectorSeries`, `VonNeumannAlgebra.Predual.vector`,
  `VonNeumannAlgebra.Predual.exists_vectorSeries_eq`, `VonNeumannAlgebra.Predual.adjoint`:
  $\ell^2(\mathbb{N}, \mathcal{H})$ and rank-one vector functionals in `Predual M` and the
  isometric Hermitian involution $f \mapsto f^*$.
* `VonNeumannAlgebra.selfAdjointPredualSubmodule`,
  `VonNeumannAlgebra.isClosed_selfAdjointPredualSubmodule`, `VonNeumannAlgebra.SelfAdjointPredual`,
  `VonNeumannAlgebra.SelfAdjointPredual.toPredualHom`,
  `VonNeumannAlgebra.SelfAdjointPredual.isometry_toPredual`,
  `VonNeumannAlgebra.SelfAdjointPredual.isInducing_toPredual`,
  `VonNeumannAlgebra.SelfAdjointPredual.continuous_toPredual`,
  `VonNeumannAlgebra.SelfAdjointPredual.toPredualCLM`,
  `VonNeumannAlgebra.instCompleteSpaceSelfAdjointPredual`: the standalone real Banach space
  $M_{*,\mathrm{sa}}$ of Hermitian normal functionals and its isometric embedding into $M_*$.
* `VonNeumannAlgebra.Predual.rePart`, `VonNeumannAlgebra.Predual.imPart`,
  `VonNeumannAlgebra.Predual.rePart_add_I_smul_imPart`, `VonNeumannAlgebra.Predual.norm_rePart_le`,
  `VonNeumannAlgebra.Predual.norm_imPart_le`: the Cartesian decomposition
  $f = \mathrm{Re}(f) + i\,\mathrm{Im}(f)$ in `SelfAdjointPredual M`.
* `VonNeumannAlgebra.predualDualEquiv`, `VonNeumannAlgebra.predualDualEquiv_apply`,
  `VonNeumannAlgebra.predualDualEquiv_symm_apply`,
  `VonNeumannAlgebra.existsUnique_eq_apply_of_strongDual_predual`,
  `VonNeumannAlgebra.existsUnique_isSelfAdjoint_eq_re_apply_of_strongDual_selfAdjointPredual`:
  Sakai's predual-dual isometric isomorphism $(M_*)^* \simeq_{\mathbb{C}} M$ and its real
  self-adjoint counterpart $(M_{*,\mathrm{sa}})^* \cong M_{\mathrm{sa}}$.

## References

* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Collective order boundedness of
  sets of operators between ordered vector spaces*, arXiv:2410.17030 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal lp

namespace VonNeumannAlgebra

section PredualAndDuality

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Standalone Banach Predual `VonNeumannAlgebra.Predual M` -/

/-- The Banach predual `M_*` of a concrete von Neumann algebra `M : VonNeumannAlgebra H`, realized
as a standalone type wrapping ultraweakly continuous functionals in `StrongDual ℂ M` with direct
Banach and scalar-tower instances. -/
@[ext]
structure Predual (M : VonNeumannAlgebra H) where
  /-- The underlying bounded `ℂ`-linear functional in `StrongDual ℂ M`. -/
  toStrongDual : StrongDual ℂ M
  /-- Ultraweak continuity of `toStrongDual` on `M`. -/
  isUltraweakContinuous : M.IsUltraweakContinuousFunctional toStrongDual

/-- Membership of `f.toStrongDual` in `M.predualSubmodule`. -/
theorem Predual.mem_predualSubmodule {M : VonNeumannAlgebra H} (f : Predual M) :
    f.toStrongDual ∈ M.predualSubmodule :=
  f.isUltraweakContinuous

namespace Predual

variable {M : VonNeumannAlgebra H}

theorem toStrongDual_injective :
    Function.Injective (toStrongDual (M := M)) := fun _ _ h ↦ Predual.ext h

noncomputable instance instZero : Zero (Predual M) := ⟨⟨0, M.predualSubmodule.zero_mem⟩⟩

noncomputable instance instAdd : Add (Predual M) :=
  ⟨fun f g ↦ ⟨f.toStrongDual +
      g.toStrongDual, M.predualSubmodule.add_mem f.isUltraweakContinuous g.isUltraweakContinuous⟩⟩

noncomputable instance instNeg : Neg (Predual M) :=
  ⟨fun f ↦ ⟨-f.toStrongDual, M.predualSubmodule.neg_mem f.isUltraweakContinuous⟩⟩

noncomputable instance instSub : Sub (Predual M) :=
  ⟨fun f g ↦ ⟨f.toStrongDual -
      g.toStrongDual, M.predualSubmodule.sub_mem f.isUltraweakContinuous g.isUltraweakContinuous⟩⟩

noncomputable instance instSMulNat : SMul ℕ (Predual M) :=
  ⟨fun n f ↦ ⟨(n : ℂ) • f.toStrongDual, M.predualSubmodule.smul_mem
      (n : ℂ) f.isUltraweakContinuous⟩⟩

noncomputable instance instSMulInt : SMul ℤ (Predual M) :=
  ⟨fun z f ↦ ⟨(z : ℂ) • f.toStrongDual, M.predualSubmodule.smul_mem
      (z : ℂ) f.isUltraweakContinuous⟩⟩

noncomputable instance instSMulReal : SMul ℝ (Predual M) :=
  ⟨fun r f ↦ ⟨(r : ℂ) • f.toStrongDual, M.predualSubmodule.smul_mem
      (r : ℂ) f.isUltraweakContinuous⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (Predual M) :=
  ⟨fun c f ↦ ⟨c • f.toStrongDual, M.predualSubmodule.smul_mem c f.isUltraweakContinuous⟩⟩

@[simp] theorem toStrongDual_zero : (0 : Predual M).toStrongDual = 0 := rfl

@[simp] theorem toStrongDual_add (f g : Predual M) :
    (f + g).toStrongDual = f.toStrongDual + g.toStrongDual := rfl

@[simp] theorem toStrongDual_neg (f : Predual M) : (-f).toStrongDual = -f.toStrongDual := rfl

@[simp] theorem toStrongDual_sub (f g : Predual M) :
    (f - g).toStrongDual = f.toStrongDual - g.toStrongDual := rfl

@[simp] theorem toStrongDual_smul (c : ℂ) (f : Predual M) :
    (c • f).toStrongDual = c • f.toStrongDual := rfl

theorem toStrongDual_smul_real (r : ℝ) (f : Predual M) :
    (r • f).toStrongDual = (r : ℂ) • f.toStrongDual := rfl

theorem smul_real_eq_complex (r : ℝ) (f : Predual M) : r • f = (r : ℂ) • f := rfl

noncomputable instance instAddCommGroup : AddCommGroup (Predual M) :=
  toStrongDual_injective.addCommGroup _ toStrongDual_zero toStrongDual_add toStrongDual_neg
    toStrongDual_sub
    (fun f n ↦ by
      change ((n : ℂ) • f.toStrongDual) = n • f.toStrongDual
      rw [← Nat.cast_smul_eq_nsmul ℂ n f.toStrongDual])
    (fun f z ↦ by
      change ((z : ℂ) • f.toStrongDual) = z • f.toStrongDual
      rw [← Int.cast_smul_eq_zsmul ℂ z f.toStrongDual])

/-- Additive group embedding `Predual M →+ StrongDual ℂ M`. -/
@[expose] noncomputable def toStrongDualHom (M : VonNeumannAlgebra H) :
    Predual M →+ StrongDual ℂ M where
  toFun := toStrongDual
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance instModuleComplex : Module ℂ (Predual M) :=
  toStrongDual_injective.module ℂ (toStrongDualHom M) fun _ _ ↦ rfl

noncomputable instance instModuleReal : Module ℝ (Predual M) :=
  toStrongDual_injective.module ℝ (toStrongDualHom M) fun _ _ ↦ rfl

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (Predual M) where
  smul_assoc r c f := toStrongDual_injective (by
    simp only [toStrongDual_smul_real, toStrongDual_smul]
    exact (smul_smul (r : ℂ) c f.toStrongDual).symm)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Predual M) :=
  NormedAddCommGroup.induced (Predual M) (StrongDual ℂ M)
    (toStrongDualHom M) toStrongDual_injective

theorem norm_def (f : Predual M) : ‖f‖ = ‖f.toStrongDual‖ := rfl

/-- The map `Predual.toStrongDual` is an isometry into `StrongDual ℂ M`. -/
theorem isometry_toStrongDual (M : VonNeumannAlgebra H) :
    Isometry (toStrongDual (M := M)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Continuity of `Predual.toStrongDual : Predual M → StrongDual ℂ M`. -/
theorem continuous_toStrongDual (M : VonNeumannAlgebra H) :
    Continuous (toStrongDual (M := M)) :=
  (isometry_toStrongDual M).continuous

noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (Predual M) where
  norm_smul_le c f := norm_smul_le c f.toStrongDual

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (Predual M) where
  norm_smul_le r f := by
    change ‖(r : ℂ) • f.toStrongDual‖ ≤ ‖r‖ * ‖f.toStrongDual‖
    exact (norm_smul_le (r : ℂ) f.toStrongDual).trans_eq (by rw [Complex.norm_real])

/-- Canonical `ℂ`-linear isometric equivalence between `Predual M` and `M.predualSubmodule`. -/
@[expose] noncomputable def toPredualSubmoduleEquiv (M : VonNeumannAlgebra H) :
    Predual M ≃ₗᵢ[ℂ] M.predualSubmodule where
  toFun f := ⟨f.toStrongDual, f.isUltraweakContinuous⟩
  invFun g := ⟨g.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem toPredualSubmoduleEquiv_apply (M : VonNeumannAlgebra H) (f : Predual M) :
    (toPredualSubmoduleEquiv M f : StrongDual ℂ M) = f.toStrongDual := rfl

@[simp]
theorem toPredualSubmoduleEquiv_symm_apply (M : VonNeumannAlgebra H) (g : M.predualSubmodule) :
    ((toPredualSubmoduleEquiv M).symm g).toStrongDual = g.val := rfl

end Predual

/-- The predual `Predual M` is a complete normed space (Banach space). -/
instance instCompleteSpacePredual (M : VonNeumannAlgebra H) : CompleteSpace (Predual M) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hcf : CauchySeq fun n ↦ (f n).toStrongDual :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hf ε hε
  obtain ⟨g, hg⟩ := CompleteSpace.complete hcf
  have hg_mem : g ∈ (M.predualSubmodule : Set (StrongDual ℂ M)) :=
    (isClosed_predualSubmodule M).mem_of_tendsto hg (Filter.Eventually.of_forall fun n ↦
        (f n).isUltraweakContinuous)
  exact ⟨⟨g, hg_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hg ε hε⟩

namespace Predual

/-- Construct an element of `Predual M` from a pair `ξ η : lp (fun _ : ℕ ↦ H) 2`. -/
@[expose] noncomputable def vectorSeries (M : VonNeumannAlgebra H)
    (ξ η : lp (fun _ : ℕ ↦ H) 2) : Predual M :=
  ⟨vectorSeriesFunctional M ξ η, isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ η⟩

@[simp]
theorem vectorSeries_apply (M : VonNeumannAlgebra H) (ξ η : lp (fun _ : ℕ ↦ H) 2) (x : M) :
    (vectorSeries M ξ η).toStrongDual x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ :=
  vectorSeriesFunctional_apply M ξ η x

/-- Operator-norm bound `‖Predual.vectorSeries M ξ η‖ ≤ ‖ξ‖ * ‖η‖`. -/
theorem norm_vectorSeries_le (M : VonNeumannAlgebra H) (ξ η : lp (fun _ : ℕ ↦ H) 2) :
    ‖vectorSeries M ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  norm_vectorSeriesFunctional_le M ξ η

/-- Construct an element of `Predual M` from a rank-one vector pair `ξ η : H`. -/
@[expose] noncomputable def vector (M : VonNeumannAlgebra H) (ξ η : H) : Predual M :=
  ⟨rankOneVectorFunctional M ξ η, isUltraweakContinuousFunctional_rankOneVectorFunctional M ξ η⟩

@[simp]
theorem vector_apply (M : VonNeumannAlgebra H) (ξ η : H) (x : M) :
    (vector M ξ η).toStrongDual x = ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ := rfl

/-- Operator-norm bound `‖Predual.vector M ξ η‖ ≤ ‖ξ‖ * ‖η‖`. -/
theorem norm_vector_le (M : VonNeumannAlgebra H) (ξ η : H) :
    ‖vector M ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  norm_rankOneVectorFunctional_le M ξ η

/-- Every normal functional `f : Predual M` admits a square-summable representation
`f.toStrongDual x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ` with
`ξ η : lp (fun _ : ℕ ↦ H) 2`. -/
theorem exists_vectorSeries_eq {M : VonNeumannAlgebra H} (f : Predual M) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ∀ x : M,
      f.toStrongDual x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ :=
  exists_vectorSeries_of_mem_predualSubmodule f.isUltraweakContinuous

/-- The Hermitian adjoint functional `f*` defined by `f* x = star (f (star x))`. -/
@[expose] noncomputable def adjoint {M : VonNeumannAlgebra H} (f : Predual M) : Predual M :=
  ⟨LinearMap.mkContinuous
      { toFun := fun x ↦ star (f.toStrongDual (star x))
        map_add' := fun x y ↦ by rw [star_add, map_add, star_add]
        map_smul' := fun c x ↦ by
          rw [star_smul, map_smul, smul_eq_mul, star_mul, star_star, RingHom.id_apply, smul_eq_mul]
          ring }
      ‖f‖
      fun x ↦ by
        calc ‖star (f.toStrongDual (star x))‖ = ‖f.toStrongDual (star x)‖ := norm_star _
          _ ≤ ‖f.toStrongDual‖ * ‖star x‖ := f.toStrongDual.le_opNorm _
          _ = ‖f‖ * ‖x‖ := by rw [norm_star]; rfl,
    continuous_star.comp (f.isUltraweakContinuous.comp continuous_star)⟩

@[simp] theorem adjoint_apply {M : VonNeumannAlgebra H} (f : Predual M) (x : M) :
    (adjoint f).toStrongDual x = star (f.toStrongDual (star x)) := rfl

@[simp] theorem adjoint_adjoint {M : VonNeumannAlgebra H} (f : Predual M) :
    adjoint (adjoint f) = f :=
  Predual.ext (ContinuousLinearMap.ext fun x ↦ by simp)

@[simp] theorem adjoint_add {M : VonNeumannAlgebra H} (f g : Predual M) :
    adjoint (f + g) = adjoint f + adjoint g :=
  Predual.ext (ContinuousLinearMap.ext fun x ↦ by simp)

@[simp] theorem adjoint_sub {M : VonNeumannAlgebra H} (f g : Predual M) :
    adjoint (f - g) = adjoint f - adjoint g :=
  Predual.ext (ContinuousLinearMap.ext fun x ↦ by simp)

@[simp] theorem adjoint_smul {M : VonNeumannAlgebra H} (c : ℂ) (f : Predual M) :
    adjoint (c • f) = star c • adjoint f :=
  Predual.ext (ContinuousLinearMap.ext fun x ↦ by simp)

/-- The Hermitian adjoint is isometric on `Predual M`. -/
theorem norm_adjoint {M : VonNeumannAlgebra H} (f : Predual M) : ‖adjoint f‖ = ‖f‖ := by
  have hle : ∀ g : Predual M, ‖adjoint g‖ ≤ ‖g‖ := fun g ↦
    ContinuousLinearMap.opNorm_le_bound (adjoint g).toStrongDual (norm_nonneg g) fun x ↦ by
      rw [adjoint_apply, norm_star]
      calc ‖g.toStrongDual (star x)‖ ≤ ‖g.toStrongDual‖ * ‖star x‖ := g.toStrongDual.le_opNorm _
        _ = ‖g‖ * ‖x‖ := by rw [norm_star]; rfl
  exact le_antisymm (hle f) (by simpa [adjoint_adjoint] using hle (adjoint f))

end Predual

/-! ### 2. Self-Adjoint Predual `VonNeumannAlgebra.SelfAdjointPredual M` and Cartesian Split -/

/-- The `ℝ`-submodule of self-adjoint (Hermitian) normal functionals in `Predual M`. -/
@[expose] noncomputable def selfAdjointPredualSubmodule (M : VonNeumannAlgebra H) :
    Submodule ℝ (Predual M) where
  carrier := { f : Predual M | ∀ x : M, f.toStrongDual (star x) = star (f.toStrongDual x) }
  zero_mem' x := by simp
  add_mem' hf hg x := by simp [hf x, hg x]
  smul_mem' c f hf x := by
    change ((c : ℂ) • f.toStrongDual) (star x) = star (((c : ℂ) • f.toStrongDual) x)
    simp [hf x, Complex.conj_ofReal]

/-- `selfAdjointPredualSubmodule M` is norm-closed in `Predual M`. -/
theorem isClosed_selfAdjointPredualSubmodule (M : VonNeumannAlgebra H) :
    IsClosed (M.selfAdjointPredualSubmodule : Set (Predual M)) := by
  have heq : (M.selfAdjointPredualSubmodule : Set (Predual M)) =
      ⋂ x : M, { f : Predual M | f.toStrongDual (star x) = star (f.toStrongDual x) } := by
    ext f; simp [selfAdjointPredualSubmodule]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ (continuous_star.comp ?_)
  · exact ((ContinuousLinearMap.apply ℂ ℂ (star x)).continuous).comp
      (Predual.continuous_toStrongDual M)
  · exact ((ContinuousLinearMap.apply ℂ ℂ x).continuous).comp (Predual.continuous_toStrongDual M)

/-- The real Banach space `M_{*,sa}` of Hermitian ultraweakly continuous functionals on `M`,
realized as a standalone structure over `Predual M` with direct Banach and module instances. -/
@[ext]
structure SelfAdjointPredual (M : VonNeumannAlgebra H) where
  /-- The underlying Hermitian functional in `Predual M`. -/
  toPredual : Predual M
  /-- Hermitian symmetry `f(x*) = star (f x)` for all `x : M`. -/
  map_star' : ∀ x : M, toPredual.toStrongDual (star x) = star (toPredual.toStrongDual x)

namespace SelfAdjointPredual

instance instCoeOutPredual {M : VonNeumannAlgebra H} :
    CoeOut (SelfAdjointPredual M) (Predual M) :=
  ⟨SelfAdjointPredual.toPredual⟩

theorem toPredual_injective {M : VonNeumannAlgebra H} :
    Function.Injective (toPredual (M := M)) := fun _ _ h ↦ SelfAdjointPredual.ext h

theorem mem_selfAdjointPredualSubmodule {M : VonNeumannAlgebra H} (f : SelfAdjointPredual M) :
    f.toPredual ∈ M.selfAdjointPredualSubmodule :=
  f.map_star'

noncomputable instance instZero {M : VonNeumannAlgebra H} :
    Zero (SelfAdjointPredual M) :=
  ⟨⟨0, fun _ ↦ by simp⟩⟩

noncomputable instance instAdd {M : VonNeumannAlgebra H} :
    Add (SelfAdjointPredual M) :=
  ⟨fun f g ↦ ⟨f.toPredual + g.toPredual, fun x ↦ by simp [f.map_star' x, g.map_star' x]⟩⟩

noncomputable instance instNeg {M : VonNeumannAlgebra H} :
    Neg (SelfAdjointPredual M) :=
  ⟨fun f ↦ ⟨-f.toPredual, fun x ↦ by simp [f.map_star' x]⟩⟩

noncomputable instance instSub {M : VonNeumannAlgebra H} :
    Sub (SelfAdjointPredual M) :=
  ⟨fun f g ↦ ⟨f.toPredual - g.toPredual, fun x ↦ by simp [f.map_star' x, g.map_star' x]⟩⟩

noncomputable instance instSMulNat {M : VonNeumannAlgebra H} :
    SMul ℕ (SelfAdjointPredual M) :=
  ⟨fun n f ↦ ⟨n • f.toPredual, fun x ↦ by
    change ((n : ℂ) • f.toPredual.toStrongDual) (star x) =
      star (((n : ℂ) • f.toPredual.toStrongDual) x)
    simp [f.map_star' x]⟩⟩

noncomputable instance instSMulInt {M : VonNeumannAlgebra H} :
    SMul ℤ (SelfAdjointPredual M) :=
  ⟨fun z f ↦ ⟨z • f.toPredual, fun x ↦ by
    change ((z : ℂ) • f.toPredual.toStrongDual) (star x) =
      star (((z : ℂ) • f.toPredual.toStrongDual) x)
    simp [f.map_star' x]⟩⟩

noncomputable instance instSMulReal {M : VonNeumannAlgebra H} :
    SMul ℝ (SelfAdjointPredual M) :=
  ⟨fun r f ↦ ⟨r • f.toPredual, fun x ↦ by
    change ((r : ℂ) • f.toPredual.toStrongDual) (star x) =
      star (((r : ℂ) • f.toPredual.toStrongDual) x)
    simp [f.map_star' x, Complex.conj_ofReal]⟩⟩

@[simp] theorem toPredual_zero {M : VonNeumannAlgebra H} :
    (0 : SelfAdjointPredual M).toPredual = 0 := rfl

@[simp] theorem toPredual_add {M : VonNeumannAlgebra H} (f g : SelfAdjointPredual M) :
    (f + g).toPredual = f.toPredual + g.toPredual := rfl

@[simp] theorem toPredual_neg {M : VonNeumannAlgebra H} (f : SelfAdjointPredual M) :
    (-f).toPredual = -f.toPredual := rfl

@[simp] theorem toPredual_sub {M : VonNeumannAlgebra H} (f g : SelfAdjointPredual M) :
    (f - g).toPredual = f.toPredual - g.toPredual := rfl

@[simp] theorem toPredual_smul {M : VonNeumannAlgebra H} (r : ℝ) (f : SelfAdjointPredual M) :
    (r • f).toPredual = r • f.toPredual := rfl

noncomputable instance instAddCommGroup {M : VonNeumannAlgebra H} :
    AddCommGroup (SelfAdjointPredual M) :=
  toPredual_injective.addCommGroup _ toPredual_zero toPredual_add toPredual_neg
    toPredual_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group embedding `SelfAdjointPredual M →+ Predual M`. -/
@[expose] noncomputable def toPredualHom (M : VonNeumannAlgebra H) :
    SelfAdjointPredual M →+ Predual M where
  toFun := toPredual
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance instModuleReal {M : VonNeumannAlgebra H} :
    Module ℝ (SelfAdjointPredual M) :=
  toPredual_injective.module ℝ (toPredualHom M) fun _ _ ↦ rfl

noncomputable instance instNormedAddCommGroup {M : VonNeumannAlgebra H} :
    NormedAddCommGroup (SelfAdjointPredual M) :=
  NormedAddCommGroup.induced (SelfAdjointPredual M) (Predual M)
    (toPredualHom M) toPredual_injective

theorem norm_def {M : VonNeumannAlgebra H} (f : SelfAdjointPredual M) :
    ‖f‖ = ‖f.toPredual‖ := rfl

/-- The map `SelfAdjointPredual.toPredual` is an isometry into `Predual M`. -/
theorem isometry_toPredual (M : VonNeumannAlgebra H) :
    Isometry (toPredual (M := M)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The map `SelfAdjointPredual.toPredual` is topologically inducing into `Predual M`. -/
theorem isInducing_toPredual (M : VonNeumannAlgebra H) :
    IsInducing (toPredual (M := M)) :=
  (isometry_toPredual M).isUniformInducing.isInducing

/-- Continuity of `SelfAdjointPredual.toPredual : SelfAdjointPredual M → Predual M`. -/
theorem continuous_toPredual (M : VonNeumannAlgebra H) :
    Continuous (toPredual (M := M)) :=
  (isometry_toPredual M).continuous

noncomputable instance instNormedSpaceReal {M : VonNeumannAlgebra H} :
    NormedSpace ℝ (SelfAdjointPredual M) where
  norm_smul_le r f := norm_smul_le r f.toPredual

/-- Canonical isometric `ℝ`-linear embedding `SelfAdjointPredual M →L[ℝ] Predual M`. -/
@[expose] noncomputable def toPredualCLM (M : VonNeumannAlgebra H) :
    SelfAdjointPredual M →L[ℝ] Predual M :=
  LinearMap.mkContinuous
    { toFun := toPredual
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by rw [one_mul]; exact le_rfl

@[simp] theorem toPredualCLM_apply (M : VonNeumannAlgebra H) (f : SelfAdjointPredual M) :
    toPredualCLM M f = f.toPredual := rfl

end SelfAdjointPredual

/-- The self-adjoint predual `SelfAdjointPredual M` is a complete real normed space. -/
instance instCompleteSpaceSelfAdjointPredual (M : VonNeumannAlgebra H) :
    CompleteSpace (SelfAdjointPredual M) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hcf : CauchySeq fun n ↦ (f n).toPredual :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hf ε hε
  obtain ⟨g, hg⟩ := CompleteSpace.complete hcf
  have hg_mem : g ∈ (M.selfAdjointPredualSubmodule : Set (Predual M)) :=
    (isClosed_selfAdjointPredualSubmodule M).mem_of_tendsto hg
      (Filter.Eventually.of_forall fun n ↦ (f n).map_star')
  exact ⟨⟨g, hg_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hg ε hε⟩

/-- Real part `rePart f = (1/2)(f + f*)` in `SelfAdjointPredual M`. -/
@[expose] noncomputable def Predual.rePart {M : VonNeumannAlgebra H} (f : Predual M) :
    SelfAdjointPredual M :=
  ⟨(1 / 2 : ℂ) • (f + Predual.adjoint f), fun x ↦ by
    simp only [toStrongDual_smul, toStrongDual_add, smul_apply, add_apply, Predual.adjoint_apply,
      star_star, smul_eq_mul, star_mul, star_add, star_div₀, star_one, star_ofNat]
    ring⟩

/-- Imaginary part `imPart f = (-I/2)(f - f*)` in `SelfAdjointPredual M`. -/
@[expose] noncomputable def Predual.imPart {M : VonNeumannAlgebra H} (f : Predual M) :
    SelfAdjointPredual M :=
  ⟨(-Complex.I / 2 : ℂ) • (f - Predual.adjoint f), fun x ↦ by
    have hI : star Complex.I = -Complex.I := by simp
    simp only [toStrongDual_smul, toStrongDual_sub, smul_apply, sub_apply, Predual.adjoint_apply,
      star_star, smul_eq_mul, star_mul, star_sub, star_div₀, star_neg, hI, star_ofNat]
    ring⟩

/-- Cartesian decomposition `f = rePart f + I • imPart f` for every `f : Predual M`. -/
theorem Predual.rePart_add_I_smul_imPart {M : VonNeumannAlgebra H} (f : Predual M) :
    (Predual.rePart f : Predual M) + Complex.I • (Predual.imPart f : Predual M) = f := by
  refine Predual.ext (ContinuousLinearMap.ext fun x ↦ ?_)
  simp only [Predual.rePart, Predual.imPart, Predual.toStrongDual_add, Predual.toStrongDual_sub,
    Predual.toStrongDual_smul, add_apply, sub_apply, smul_apply, Predual.adjoint_apply, smul_eq_mul]
  linear_combination (-(1 / 2 : ℂ) * (f.toStrongDual x - star (f.toStrongDual (star x)))) *
    Complex.I_mul_I

/-- Norm bound `‖Predual.rePart f‖ ≤ ‖f‖`. -/
theorem Predual.norm_rePart_le {M : VonNeumannAlgebra H} (f : Predual M) :
    ‖Predual.rePart f‖ ≤ ‖f‖ := by
  rw [SelfAdjointPredual.norm_def]
  change ‖(1 / 2 : ℂ) • (f + Predual.adjoint f)‖ ≤ ‖f‖
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc (1 / 2 : ℝ) * ‖f + Predual.adjoint f‖
      ≤ (1 / 2 : ℝ) * (‖f‖ + ‖Predual.adjoint f‖) := by gcongr; exact norm_add_le _ _
    _ = ‖f‖ := by rw [Predual.norm_adjoint]; ring

/-- Norm bound `‖Predual.imPart f‖ ≤ ‖f‖`. -/
theorem Predual.norm_imPart_le {M : VonNeumannAlgebra H} (f : Predual M) :
    ‖Predual.imPart f‖ ≤ ‖f‖ := by
  rw [SelfAdjointPredual.norm_def]
  change ‖(-Complex.I / 2 : ℂ) • (f - Predual.adjoint f)‖ ≤ ‖f‖
  rw [norm_smul, show ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 by
    rw [norm_div, norm_neg, Complex.norm_I]; norm_num]
  calc (1 / 2 : ℝ) * ‖f - Predual.adjoint f‖
      ≤ (1 / 2 : ℝ) * (‖f‖ + ‖Predual.adjoint f‖) := by gcongr; exact norm_sub_le _ _
    _ = ‖f‖ := by rw [Predual.norm_adjoint]; ring

/-! ### 3. Sakai's Predual-Dual Isomorphism `(Predual M)* ≃ₗᵢ[ℂ] M` and Real Duality -/

private noncomputable def toPredualSubCLM (M : VonNeumannAlgebra H) :
    Predual M →L[ℂ] M.predualSubmodule :=
  (Predual.toPredualSubmoduleEquiv M).toLinearIsometry.toContinuousLinearMap

private noncomputable def ofPredualSubCLM (M : VonNeumannAlgebra H) :
    M.predualSubmodule →L[ℂ] Predual M :=
  (Predual.toPredualSubmoduleEquiv M).symm.toLinearIsometry.toContinuousLinearMap

/-- **Sakai's predual-dual isometric isomorphism** `StrongDual ℂ (Predual M) ≃ₗᵢ[ℂ] M`, sending
`Φ : StrongDual ℂ (Predual M)` to the unique `a : M` with
`∀ f : Predual M, Φ f = f.toStrongDual a`. -/
noncomputable def predualDualEquiv (M : VonNeumannAlgebra H) :
    StrongDual ℂ (Predual M) ≃ₗᵢ[ℂ] M where
  toFun Φ := predualSubmoduleDualEquiv M (Φ.comp (ofPredualSubCLM M))
  invFun a := ((predualSubmoduleDualEquiv M).symm a).comp (toPredualSubCLM M)
  left_inv Φ := ContinuousLinearMap.ext fun f ↦ by
    change ((predualSubmoduleDualEquiv M).symm (predualSubmoduleDualEquiv M
      (Φ.comp (ofPredualSubCLM M)))) (toPredualSubCLM M f) = Φ f
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  right_inv a := by
    have hEq : (((predualSubmoduleDualEquiv M).symm a).comp (toPredualSubCLM M)).comp
        (ofPredualSubCLM M) = (predualSubmoduleDualEquiv M).symm a :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    change predualSubmoduleDualEquiv M _ = a
    rw [hEq, LinearIsometryEquiv.apply_symm_apply]
  map_add' Φ Ψ := by
    have hcomp : (Φ + Ψ).comp (ofPredualSubCLM M) =
        Φ.comp (ofPredualSubCLM M) + Ψ.comp (ofPredualSubCLM M) := rfl
    rw [hcomp, map_add]
  map_smul' c Φ := by
    have hcomp : (c • Φ).comp (ofPredualSubCLM M) = c • Φ.comp (ofPredualSubCLM M) := rfl
    rw [hcomp, map_smul, RingHom.id_apply]
  norm_map' Φ := by
    let Φ' := Φ.comp (ofPredualSubCLM M)
    change ‖predualSubmoduleDualEquiv M Φ'‖ = ‖Φ‖
    rw [LinearIsometryEquiv.norm_map]
    exact le_antisymm
      (Φ'.opNorm_le_bound (norm_nonneg Φ) fun g ↦ (Φ.le_opNorm _).trans_eq rfl)
      (Φ.opNorm_le_bound (norm_nonneg Φ') fun f ↦
        (Φ'.le_opNorm (Predual.toPredualSubmoduleEquiv M f)).trans_eq rfl)

/-- Evaluation identity `f.toStrongDual (predualDualEquiv M Φ) = Φ f`. -/
@[simp]
theorem predualDualEquiv_apply (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℂ (Predual M)) (f : Predual M) :
    f.toStrongDual (predualDualEquiv M Φ) = Φ f := by
  change (Predual.toPredualSubmoduleEquiv M f).val (predualSubmoduleDualEquiv M
    (Φ.comp (ofPredualSubCLM M))) = Φ f
  rw [predualSubmoduleDualEquiv_apply]
  rfl

/-- Inverse evaluation identity `(predualDualEquiv M).symm a f = f.toStrongDual a`. -/
@[simp]
theorem predualDualEquiv_symm_apply (M : VonNeumannAlgebra H) (a : M) (f : Predual M) :
    (predualDualEquiv M).symm a f = f.toStrongDual a := by
  rw [← predualDualEquiv_apply M ((predualDualEquiv M).symm a) f,
    LinearIsometryEquiv.apply_symm_apply]

/-- Every `Φ : StrongDual ℂ (Predual M)` is represented by a unique `a : M`. -/
theorem existsUnique_eq_apply_of_strongDual_predual (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℂ (Predual M)) :
    ∃! a : M, ∀ f : Predual M, Φ f = f.toStrongDual a := by
  refine ⟨predualDualEquiv M Φ, fun f ↦ (predualDualEquiv_apply M Φ f).symm, fun a ha ↦ ?_⟩
  apply (predualDualEquiv M).symm.injective
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [predualDualEquiv_symm_apply, predualDualEquiv_symm_apply, predualDualEquiv_apply, ha f]

private lemma selfAdjointPredual_ext_eval {M : VonNeumannAlgebra H} {f g : SelfAdjointPredual M}
    (h : ∀ x : M, f.toPredual.toStrongDual x = g.toPredual.toStrongDual x) : f = g :=
  SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext h))

@[simp] theorem Predual.rePart_add {M : VonNeumannAlgebra H} (f g : Predual M) :
    Predual.rePart (f + g) = Predual.rePart f + Predual.rePart g :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.rePart, SelfAdjointPredual.toPredual_add, Predual.toStrongDual_smul,
      Predual.toStrongDual_add, smul_apply, add_apply, Predual.adjoint_add, smul_eq_mul]; ring

@[simp] theorem Predual.imPart_add {M : VonNeumannAlgebra H} (f g : Predual M) :
    Predual.imPart (f + g) = Predual.imPart f + Predual.imPart g :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.imPart, SelfAdjointPredual.toPredual_add, Predual.toStrongDual_smul,
      Predual.toStrongDual_add, Predual.toStrongDual_sub, smul_apply, add_apply, sub_apply,
      Predual.adjoint_add, smul_eq_mul]; ring

theorem Predual.rePart_ofReal_smul {M : VonNeumannAlgebra H} (r : ℝ) (f : Predual M) :
    Predual.rePart ((r : ℂ) • f) = r • Predual.rePart f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.rePart, SelfAdjointPredual.toPredual_smul, Predual.toStrongDual_smul_real,
      Predual.toStrongDual_smul, Predual.toStrongDual_add, smul_apply, add_apply,
      Predual.adjoint_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; ring

theorem Predual.imPart_ofReal_smul {M : VonNeumannAlgebra H} (r : ℝ) (f : Predual M) :
    Predual.imPart ((r : ℂ) • f) = r • Predual.imPart f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.imPart, SelfAdjointPredual.toPredual_smul, Predual.toStrongDual_smul_real,
      Predual.toStrongDual_smul, Predual.toStrongDual_sub, smul_apply, sub_apply,
      Predual.adjoint_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; ring

@[simp] theorem Predual.rePart_I_smul {M : VonNeumannAlgebra H} (f : Predual M) :
    Predual.rePart (Complex.I • f) = -Predual.imPart f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.rePart, Predual.imPart, SelfAdjointPredual.toPredual_neg,
      Predual.toStrongDual_neg, Predual.toStrongDual_smul, Predual.toStrongDual_add,
      Predual.toStrongDual_sub, neg_apply, smul_apply, add_apply, sub_apply,
      Predual.adjoint_smul, Complex.star_def, Complex.conj_I, smul_eq_mul]; ring

@[simp] theorem Predual.imPart_I_smul {M : VonNeumannAlgebra H} (f : Predual M) :
    Predual.imPart (Complex.I • f) = Predual.rePart f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.rePart, Predual.imPart, Predual.toStrongDual_smul, Predual.toStrongDual_add,
      Predual.toStrongDual_sub, smul_apply, add_apply, sub_apply, Predual.adjoint_smul,
      Complex.star_def, Complex.conj_I, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * (f.toStrongDual x + (Predual.adjoint f).toStrongDual x)) *
      Complex.I_mul_I

@[simp] theorem Predual.rePart_adjoint {M : VonNeumannAlgebra H} (f : Predual M) :
    Predual.rePart (Predual.adjoint f) = Predual.rePart f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.rePart, Predual.toStrongDual_smul, Predual.toStrongDual_add, smul_apply,
      add_apply, Predual.adjoint_adjoint, smul_eq_mul]; ring

@[simp] theorem Predual.imPart_adjoint {M : VonNeumannAlgebra H} (f : Predual M) :
    Predual.imPart (Predual.adjoint f) = -Predual.imPart f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.imPart, SelfAdjointPredual.toPredual_neg, Predual.toStrongDual_neg,
      Predual.toStrongDual_smul, Predual.toStrongDual_sub, neg_apply, smul_apply, sub_apply,
      Predual.adjoint_adjoint, smul_eq_mul]; ring

@[simp] theorem Predual.rePart_coe {M : VonNeumannAlgebra H} (f : SelfAdjointPredual M) :
    Predual.rePart (f : Predual M) = f :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.rePart, Predual.toStrongDual_smul, Predual.toStrongDual_add, smul_apply,
      add_apply, Predual.adjoint_apply, f.map_star' x, star_star, smul_eq_mul]; ring

@[simp] theorem Predual.imPart_coe {M : VonNeumannAlgebra H} (f : SelfAdjointPredual M) :
    Predual.imPart (f : Predual M) = 0 :=
  selfAdjointPredual_ext_eval fun x ↦ by
    simp only [Predual.imPart, SelfAdjointPredual.toPredual_zero, Predual.toStrongDual_zero,
      Predual.toStrongDual_smul, Predual.toStrongDual_sub, zero_apply, smul_apply, sub_apply,
      Predual.adjoint_apply, f.map_star' x, star_star, smul_eq_mul]; ring

private noncomputable def complexifySelfAdjointDualLin (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℝ (SelfAdjointPredual M)) : Predual M →ₗ[ℂ] ℂ where
  toFun f := (Φ (Predual.rePart f) : ℂ) + Complex.I * (Φ (Predual.imPart f) : ℂ)
  map_add' f g := by
    simp only [Predual.rePart_add, Predual.imPart_add, map_add, Complex.ofReal_add]; ring
  map_smul' c f := by
    have hc : c • f = (c.re : ℂ) • f + (c.im : ℂ) • (Complex.I • f) := by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
    rw [hc]
    simp only [Predual.rePart_add, Predual.imPart_add, Predual.rePart_ofReal_smul,
      Predual.imPart_ofReal_smul, Predual.rePart_I_smul, Predual.imPart_I_smul,
      map_add, map_smul, map_neg, RingHom.id_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    push_cast
    linear_combination -((Φ (Predual.imPart f) : ℂ) * (c.im : ℂ) * Complex.I_mul_I)

private noncomputable def complexifySelfAdjointDual (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℝ (SelfAdjointPredual M)) : StrongDual ℂ (Predual M) :=
  (complexifySelfAdjointDualLin M Φ).mkContinuous (2 * ‖Φ‖) fun f ↦ by
    have h1 : ‖(Φ (Predual.rePart f) : ℂ)‖ ≤ ‖Φ‖ * ‖f‖ :=
      (Complex.norm_real _).trans_le <|
        (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Predual.norm_rePart_le f) (norm_nonneg Φ))
    have h2 : ‖Complex.I * (Φ (Predual.imPart f) : ℂ)‖ ≤ ‖Φ‖ * ‖f‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (Φ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (Predual.norm_imPart_le f) (norm_nonneg Φ))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma inner_star_self_eq_star (M : VonNeumannAlgebra H) (x : M) (v : H) :
    ⟪v, ((star x : M) : H →L[ℂ] H) v⟫_ℂ = star ⟪v, (x : H →L[ℂ] H) v⟫_ℂ := by
  change ⟪v, (x : H →L[ℂ] H).adjoint v⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply]

omit [CompleteSpace H] in
private lemma clm_eq_zero_of_inner_self_eq_zero (T : H →L[ℂ] H)
    (h : ∀ v : H, ⟪v, T v⟫_ℂ = 0) : T = 0 := by
  ext v; refine ext_inner_left ℂ fun u ↦ ?_
  have hpol : (4 : ℂ) * ⟪u, T v⟫_ℂ =
      ⟪u + v, T (u + v)⟫_ℂ - ⟪u - v, T (u - v)⟫_ℂ -
        Complex.I * ⟪u + Complex.I • v, T (u + Complex.I • v)⟫_ℂ +
        Complex.I * ⟪u - Complex.I • v, T (u - Complex.I • v)⟫_ℂ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [h (u + v), h (u - v), h (u + Complex.I • v), h (u - Complex.I • v)] at hpol
  simp only [mul_zero, sub_self, add_zero] at hpol
  rw [zero_apply, inner_zero_right]
  exact (mul_eq_zero.mp hpol).resolve_left (by norm_num)

private lemma isSelfAdjoint_of_predualDualEquiv_complexify
    (M : VonNeumannAlgebra H) (Φ : StrongDual ℝ (SelfAdjointPredual M)) (a : M)
    (ha : ∀ g : Predual M,
      g.toStrongDual a = (Φ (Predual.rePart g) : ℂ) + Complex.I * (Φ (Predual.imPart g) : ℂ)) :
    IsSelfAdjoint a := by
  rw [IsSelfAdjoint]
  apply (predualDualEquiv M).symm.injective
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 : (predualDualEquiv M).symm (star a) f = f.toStrongDual (star a) :=
    predualDualEquiv_symm_apply M (star a) f
  have h2 : (predualDualEquiv M).symm a f = f.toStrongDual a :=
    predualDualEquiv_symm_apply M a f
  rw [h1, h2, show f.toStrongDual (star a) = star ((Predual.adjoint f).toStrongDual a) by simp,
    ha f, ha (Predual.adjoint f), congrArg Φ (Predual.rePart_adjoint f),
    (congrArg Φ (Predual.imPart_adjoint f)).trans (map_neg Φ (Predual.imPart f))]
  rw [Complex.star_def, map_add (starRingEnd ℂ), map_mul (starRingEnd ℂ),
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Real Sakai duality: every `Φ : StrongDual ℝ (SelfAdjointPredual M)` is represented by a unique
self-adjoint element `a : M` (`IsSelfAdjoint a`) via `Φ f = (f.toPredual.toStrongDual a).re`. -/
theorem existsUnique_isSelfAdjoint_eq_re_apply_of_strongDual_selfAdjointPredual
    (M : VonNeumannAlgebra H) (Φ : StrongDual ℝ (SelfAdjointPredual M)) :
    ∃! a : M, IsSelfAdjoint a ∧
      ∀ f : SelfAdjointPredual M, Φ f = (f.toPredual.toStrongDual a).re := by
  let Φ_c : StrongDual ℂ (Predual M) := complexifySelfAdjointDual M Φ
  let a : M := predualDualEquiv M Φ_c
  have ha : ∀ g : Predual M,
      g.toStrongDual a = (Φ (Predual.rePart g) : ℂ) + Complex.I * (Φ (Predual.imPart g) : ℂ) :=
    fun g ↦ predualDualEquiv_apply M Φ_c g
  have ha_sa : IsSelfAdjoint a := isSelfAdjoint_of_predualDualEquiv_complexify M Φ a ha
  have ha_apply : ∀ f : SelfAdjointPredual M, Φ f = (f.toPredual.toStrongDual a).re := fun f ↦ by
    have hΦc : f.toPredual.toStrongDual a = Φ_c f.toPredual :=
      predualDualEquiv_apply M Φ_c f.toPredual
    have hre_val : (Φ_c f.toPredual).re = Φ f := by
      dsimp [Φ_c, complexifySelfAdjointDual, complexifySelfAdjointDualLin]
      simp [Predual.rePart_coe, Predual.imPart_coe]
    rw [← hre_val, ← hΦc]
  refine ⟨a, ⟨ha_sa, ha_apply⟩, fun b ⟨hb_sa, hb_apply⟩ ↦ ?_⟩
  refine Subtype.ext (sub_eq_zero.mp (clm_eq_zero_of_inner_self_eq_zero _ fun v ↦ ?_))
  let ωv : SelfAdjointPredual M :=
    ⟨Predual.vector M v v, fun x ↦ by
      rw [Predual.vector_apply]; exact inner_star_self_eq_star M x v⟩
  have hstar :
      star ⟪v, ((b - a : M) : H →L[ℂ] H) v⟫_ℂ = ⟪v, ((b - a : M) : H →L[ℂ] H) v⟫_ℂ := by
    rw [← inner_star_self_eq_star M (b - a) v, (hb_sa.sub ha_sa).star_eq]
  have him0 : (⟪v, ((b - a : M) : H →L[ℂ] H) v⟫_ℂ).im = 0 := by
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hstar; exact hstar
  have hre0 : (⟪v, ((b - a : M) : H →L[ℂ] H) v⟫_ℂ).re = 0 := by
    change (ωv.toPredual.toStrongDual (b - a)).re = 0
    rw [map_sub, Complex.sub_re, ← hb_apply ωv, ← ha_apply ωv, sub_self]
  exact Complex.ext hre0 him0

end PredualAndDuality

end VonNeumannAlgebra
