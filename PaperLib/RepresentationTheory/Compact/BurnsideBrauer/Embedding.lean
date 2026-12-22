module

public import PaperLib.RepresentationTheory.Compact.BurnsideBrauer.TensorPower
public import PaperLib.RepresentationTheory.Continuous.CharacterFaithfulness
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import PaperLib.RepresentationTheory.Compact.BurnsideBrauer.Fusion
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.Topology.Instances.Matrix

/-!
# Compact Burnside–Brauer–Rieffel Embedding and Projective Unitary Dual Embedding

Uniform density of `ContRepresentation.mixedTensorPowStarSubalgebra` in `C(G, ℂ)` for faithful
representations, the Compact Burnside–Brauer–Rieffel tensor generation theorem and its
real-character refinement with `AddCircle` sharpness witnesses, and the canonical projective
unitary dual embedding and countable-dual metrizability equivalence for compact Hausdorff groups.

## Main declarations

* `ContRepresentation.separatesPoints_mixedTensorPowStarSubalgebra`,
  `ContRepresentation.mixedTensorPowStarSubalgebra_topologicalClosure_eq_top`,
  `ContRepresentation.dense_mixedTensorPowSubmodule`: point separation and uniform density of
  the Burnside–Brauer–Rieffel `⋆`-subalgebra.
* `ContRepresentation.exists_injective_contIntertwiningMap_mixedTensorPow`,
  `ContRepresentation.exists_injective_contIntertwiningMap_tensorPow_of_im_character_eq_zero`:
  compact Burnside–Brauer–Rieffel tensor generation and real-character refinement.
* `ContRepresentation.exists_injective_contIntertwiningMap_fourierRep_mixedTensorPow`,
  `ContRepresentation.contIntertwiningMap_fourierRep_neg_one_tensorPow_eq_zero`: `AddCircle`
  mixed- vs. pure-tensor sharpness witnesses.
* `TauCeti.irrepDualEval`, `TauCeti.irrepDualEval_def`, `TauCeti.irrepDualEval_apply`,
  `TauCeti.continuous_irrepDualEval`, `TauCeti.irrepDualEval_injective`,
  `TauCeti.isClosedEmbedding_irrepDualEval`,
  `TauCeti.secondCountableTopology_iff_countable_irrepClass`,
  `TauCeti.metrizableSpace_iff_countable_irrepClass`: canonical projective unitary dual embedding
  and countable-dual second-countability / metrizability equivalences.
-/

open MeasureTheory Set
open scoped InnerProductSpace TensorProduct Matrix

namespace ContRepresentation

section BurnsideBrauer

universe v

section DensityAndEmbedding

variable {ι G : Type*} {V : Type v} [Fintype ι] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- If `π` is faithful (`Function.Injective π`), `mixedTensorPowStarSubalgebra e π hπ` separates
points of `G`. -/
public theorem separatesPoints_mixedTensorPowStarSubalgebra (e : OrthonormalBasis ι ℂ V)
    {π : ContRepresentation ℂ G V} (hπ : Continuous π) (hfaith : Function.Injective π) :
    (mixedTensorPowStarSubalgebra e π hπ).SeparatesPoints := by
  intro x y hxy
  obtain ⟨v, hv⟩ : ∃ v : V, π x v ≠ π y v := by
    by_contra hall; push Not at hall; exact hxy (hfaith (ContinuousLinearMap.ext hall))
  set u := π x v - π y v
  refine ⟨⇑(matrixCoeff π hπ v u), ⟨matrixCoeff π hπ v u,
    mem_mixedTensorPowStarSubalgebra_iff.2 (matrixCoeff_mem_mixedTensorPowSubmodule e π hπ v u),
    rfl⟩, fun heq ↦ sub_ne_zero.2 hv <| (@inner_self_eq_zero ℂ V _ _ _ u).1 ?_⟩
  rw [inner_sub_left, ← matrixCoeff_apply π hπ v u x, ← matrixCoeff_apply π hπ v u y,
    sub_eq_zero.2 heq]

/-- **Compact Burnside–Brauer–Rieffel Uniform Density (`⋆`-subalgebra form)**. -/
public theorem mixedTensorPowStarSubalgebra_topologicalClosure_eq_top [CompactSpace G]
    (e : OrthonormalBasis ι ℂ V) {π : ContRepresentation ℂ G V} (hπ : Continuous π)
    (hfaith : Function.Injective π) :
    (mixedTensorPowStarSubalgebra e π hπ).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (separatesPoints_mixedTensorPowStarSubalgebra e hπ hfaith)

/-- **Compact Burnside–Brauer–Rieffel Uniform Density (span form)**. -/
public theorem dense_mixedTensorPowSubmodule [CompactSpace G] (e : OrthonormalBasis ι ℂ V)
    {π : ContRepresentation ℂ G V} (hπ : Continuous π) (hfaith : Function.Injective π) :
    Dense (mixedTensorPowSubmodule e π hπ : Set C(G, ℂ)) := by
  have htop := mixedTensorPowStarSubalgebra_topologicalClosure_eq_top e hπ hfaith
  have hcoe : (mixedTensorPowStarSubalgebra e π hπ : Set C(G, ℂ)) =
      (mixedTensorPowSubmodule e π hπ : Set C(G, ℂ)) :=
    Set.ext fun _ ↦ mem_mixedTensorPowStarSubalgebra_iff
  rw [dense_iff_closure_eq, ← hcoe, ← StarSubalgebra.topologicalClosure_coe, htop,
    StarSubalgebra.coe_top]

omit [TopologicalSpace G] in
private lemma injective_of_ne_zero_of_isIrreducible {W U : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {σ : ContRepresentation ℂ G W} {ρ : ContRepresentation ℂ G U}
    (hirr : σ.toRepresentation.IsIrreducible) {φ : ContIntertwiningMap σ ρ} (hφ : φ ≠ 0) :
    Function.Injective φ := by
  let _ : σ.toRepresentation.IsIrreducible := hirr
  exact (Representation.IsIrreducible.injective_or_eq_zero φ.toIntertwiningMap).resolve_right
    fun h0 ↦ hφ (ContIntertwiningMap.toIntertwiningMap_injective h0)

/-- **Compact Burnside–Brauer–Rieffel Tensor Generation Theorem**: for a faithful
finite-dimensional continuous unitary representation `π` of a compact group `G`, every
finite-dimensional irreducible continuous representation `σ` of `G` admits an injective continuous
intertwiner into `mixedTensorPow e π p q` for some `(p, q) ∈ ℕ × ℕ`. -/
public theorem exists_injective_contIntertwiningMap_mixedTensorPow [IsTopologicalGroup G]
    [CompactSpace G] [FiniteDimensional ℂ V] (e : OrthonormalBasis ι ℂ V)
    {π : ContRepresentation ℂ G V} (hπ : Continuous π) (hunit : π.IsUnitary)
    (hfaith : Function.Injective π) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (σ : ContRepresentation ℂ G W) (hσ : Continuous σ)
    (hirr : σ.toRepresentation.IsIrreducible) :
    ∃ (p q : ℕ) (φ : ContIntertwiningMap σ (mixedTensorPow e π p q)), Function.Injective φ := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  by_contra hnone; push Not at hnone
  have hzero : ∀ (p q : ℕ) (φ : ContIntertwiningMap σ (mixedTensorPow e π p q)),
      φ.toContinuousLinearMap = 0 := fun p q φ ↦ by
    by_cases hφ : φ = 0
    · rw [hφ]; rfl
    · exact False.elim (hnone p q φ (injective_of_ne_zero_of_isIrreducible hirr hφ))
  have horth : ∀ f ∈ mixedTensorPowSubmodule e π hπ,
      ∀ v w : W, ⟪matrixCoeffLp σ hσ v w, ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f⟫_ℂ = 0 := by
    intro f hf v w; rw [mixedTensorPowSubmodule_def] at hf
    induction hf using Submodule.span_induction with
    | mem _ hz =>
        obtain ⟨p, q, x, y, rfl⟩ := hz
        have _ : CompleteSpace (TensorPow ℂ V p ⊗[ℂ] TensorPow ℂ V q) :=
          FiniteDimensional.completeSpace ℂ _
        rw [← matrixCoeffLp_def]
        exact schur_orthogonality_distinct σ hσ (mixedTensorPow e π p q)
          (continuous_mixedTensorPow e hπ p q) (isUnitary_mixedTensorPow e hunit p q)
          (hzero p q) v w x y
    | zero => simp
    | add _ _ _ _ hf₁ hf₂ => rw [map_add, inner_add_right, hf₁, hf₂, add_zero]
    | smul _ _ _ hf₁ => rw [map_smul, inner_smul_right, hf₁, mul_zero]
  have hd_lp := (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (TauCeti.haarProb G) ℂ
    (by simp)).dense_image (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ).continuous
    (dense_mixedTensorPowSubmodule e hπ hfaith)
  have hcoeff_zero : ∀ v w : W, matrixCoeffLp σ hσ v w = 0 := fun v w ↦ by
    set u := matrixCoeffLp σ hσ v w
    have hsub := closure_minimal
      (show ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ ''
        (mixedTensorPowSubmodule e π hπ : Set C(G, ℂ)) ⊆ {z | ⟪u, z⟫_ℂ = 0} from
        fun _ ⟨f, hf, hfz⟩ ↦ hfz ▸ horth f hf v w)
      (isClosed_eq (innerSL ℂ u).continuous continuous_const)
    rw [hd_lp.closure_eq] at hsub; exact inner_self_eq_zero.1 (hsub (mem_univ u))
  have hnorm1 := character_orthonormal_self σ hσ hirr
  have hnorm0 : ⟪characterLp σ hσ, characterLp σ hσ⟫_ℂ = 0 := by
    rw [inner_characterLp_eq_sum σ hσ σ hσ (stdOrthonormalBasis ℂ W) (stdOrthonormalBasis ℂ W)]
    simp [hcoeff_zero]
  exact zero_ne_one (hnorm0 ▸ hnorm1)

/-- **Real-Character Refinement of Compact Burnside–Brauer**: if `∀ g, (character π hπ g).im = 0`,
then every finite-dimensional irreducible continuous `σ` already embeds into `tensorPow π n`. -/
public theorem exists_injective_contIntertwiningMap_tensorPow_of_im_character_eq_zero
    [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : Continuous π) (hunit : π.IsUnitary)
    (hfaith : Function.Injective π) (hreal : ∀ g : G, (character π hπ g).im = 0)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (σ : ContRepresentation ℂ G W) (hσ : Continuous σ)
    (hirr : σ.toRepresentation.IsIrreducible) :
    ∃ (n : ℕ) (φ : ContIntertwiningMap σ (tensorPow π n)), Function.Injective φ := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  set e := stdOrthonormalBasis ℂ V
  obtain ⟨p, q, φ₀, hφ₀_inj⟩ :=
    exists_injective_contIntertwiningMap_mixedTensorPow e hπ hunit hfaith σ hσ hirr
  have hφ₀_ne : φ₀.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
    have _ : Nontrivial W := Representation.IsIrreducible.nontrivial hirr
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw (hφ₀_inj (show φ₀ w = φ₀ 0 by rw [map_zero]; exact DFunLike.congr_fun h0 w))
  have hint_ne : ∫ g, character σ hσ g⁻¹ *
      character (mixedTensorPow e π p q) (continuous_mixedTensorPow e hπ p q) g
        ∂TauCeti.haarProb G ≠ 0 :=
    fun h0 ↦ hφ₀_ne ((integral_character_mul_eq_zero_iff σ _ hσ _).mp h0 φ₀)
  have hint_eq : ∫ g, character σ hσ g⁻¹ *
      character (tensorPow π (p + q)) (continuous_tensorPow hπ (p + q)) g
        ∂TauCeti.haarProb G =
      ∫ g, character σ hσ g⁻¹ *
        character (mixedTensorPow e π p q) (continuous_mixedTensorPow e hπ p q) g
          ∂TauCeti.haarProb G :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      dsimp only
      rw [character_tensorPow π hπ (p + q), pow_apply,
        character_mixedTensorPow_apply e π hπ p q g, Complex.conj_eq_iff_im.2 (hreal g),
        ← pow_add])
  have hex : ∃ φ : ContIntertwiningMap σ (tensorPow π (p + q)),
      φ.toContinuousLinearMap ≠ 0 := by
    by_contra hall; push Not at hall
    exact hint_ne (hint_eq ▸ (integral_character_mul_eq_zero_iff σ _ hσ _).mpr hall)
  obtain ⟨φ, hφ_ne⟩ := hex
  exact ⟨p + q, φ, injective_of_ne_zero_of_isIrreducible hirr fun h0 ↦ hφ_ne (by rw [h0]; rfl)⟩

end DensityAndEmbedding

/-! ### Sharpness witness on `Multiplicative (AddCircle (1 : ℝ))` -/

section CircleSharpness

/-- Positive `(0, 1)` mixed-tensor witness on `Multiplicative (AddCircle (1 : ℝ))`. -/
public theorem exists_injective_contIntertwiningMap_fourierRep_mixedTensorPow :
    ∃ φ : ContIntertwiningMap (TauCeti.fourierRep 1 (-1))
      (mixedTensorPow (stdOrthonormalBasis ℂ ℂ) (TauCeti.fourierRep 1 1) 0 1),
      Function.Injective φ := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set e := stdOrthonormalBasis ℂ ℂ
  have hdim_eq : (Module.finrank ℂ (ContIntertwiningMap (TauCeti.fourierRep 1 (-1))
      (mixedTensorPow e (TauCeti.fourierRep 1 1) 0 1)) : ℂ) = 1 := by
    rw [← inner_characterLp_eq_finrank_contIntertwiningMap
      (TauCeti.fourierRep 1 (-1)) (mixedTensorPow e (TauCeti.fourierRep 1 1) 0 1)
      (TauCeti.continuous_fourierRep 1 (-1))
      (continuous_mixedTensorPow e (TauCeti.continuous_fourierRep 1 1) 0 1)
      (TauCeti.isUnitary_fourierRep 1 (-1))]
    have hchar : characterLp (mixedTensorPow e (TauCeti.fourierRep 1 1) 0 1)
          (continuous_mixedTensorPow e (TauCeti.continuous_fourierRep 1 1) 0 1) =
        characterLp (TauCeti.fourierRep 1 (-1)) (TauCeti.continuous_fourierRep 1 (-1)) := by
      rw [characterLp_def, characterLp_def]; congr 1; ext x
      rw [character_mixedTensorPow_apply e (TauCeti.fourierRep 1 1)
          (TauCeti.continuous_fourierRep 1 1) 0 1 x, pow_zero, one_mul, pow_one,
        congrFun (congrArg DFunLike.coe (TauCeti.character_fourierRep 1 1)) x,
        congrFun (congrArg DFunLike.coe (TauCeti.character_fourierRep 1 (-1))) x]
      exact (AddCircle.fourier_neg
        (T := (1 : ℝ)) (n := (1 : ℤ)) (x := Multiplicative.toAdd x)).symm
    rw [hchar, TauCeti.inner_characterLp_fourierRep 1 (-1) (-1), ite_eq_left rfl]
  have h1 : Module.finrank ℂ (ContIntertwiningMap (TauCeti.fourierRep 1 (-1))
      (mixedTensorPow e (TauCeti.fourierRep 1 1) 0 1)) = 1 := by exact_mod_cast hdim_eq
  have _ : Nontrivial (ContIntertwiningMap (TauCeti.fourierRep 1 (-1))
      (mixedTensorPow e (TauCeti.fourierRep 1 1) 0 1)) :=
    Module.nontrivial_of_finrank_pos (h1.symm ▸ Nat.zero_lt_one)
  obtain ⟨φ, hφ_ne⟩ := exists_ne (0 : ContIntertwiningMap (TauCeti.fourierRep 1 (-1))
      (mixedTensorPow e (TauCeti.fourierRep 1 1) 0 1))
  exact ⟨φ, injective_of_ne_zero_of_isIrreducible (TauCeti.isIrreducible_fourierRep 1 (-1)) hφ_ne⟩

/-- **Pure-tensor sharpness witness on `Multiplicative (AddCircle (1 : ℝ))`**: for every `n : ℕ`,
every continuous intertwiner `TauCeti.fourierRep 1 (-1) → tensorPow (TauCeti.fourierRep 1 1) n`
vanishes (`φ = 0`). -/
public theorem contIntertwiningMap_fourierRep_neg_one_tensorPow_eq_zero (n : ℕ)
    (φ : ContIntertwiningMap (TauCeti.fourierRep 1 (-1))
      (tensorPow (TauCeti.fourierRep 1 1) n)) : φ = 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hchar_eq : characterLp (tensorPow (TauCeti.fourierRep 1 1) n)
        (continuous_tensorPow (TauCeti.continuous_fourierRep 1 1) n) =
      characterLp (TauCeti.fourierRep 1 (n : ℤ)) (TauCeti.continuous_fourierRep 1 (n : ℤ)) := by
    rw [characterLp_def, characterLp_def]; congr 1; ext x
    rw [character_tensorPow (TauCeti.fourierRep 1 1) (TauCeti.continuous_fourierRep 1 1) n,
      pow_apply,
      congrFun (congrArg DFunLike.coe (TauCeti.character_fourierRep 1 1)) x,
      congrFun (congrArg DFunLike.coe (TauCeti.character_fourierRep 1 (n : ℤ))) x]
    change AddCircle.fourier (1 : ℤ) (Multiplicative.toAdd x) ^ n =
      AddCircle.fourier (n : ℤ) (Multiplicative.toAdd x)
    rw [AddCircle.fourier_one, AddCircle.fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow]
  have hint_zero : ∫ g, character (TauCeti.fourierRep 1 (-1))
      (TauCeti.continuous_fourierRep 1 (-1)) g⁻¹ *
      character (tensorPow (TauCeti.fourierRep 1 1) n)
        (continuous_tensorPow (TauCeti.continuous_fourierRep 1 1) n) g
        ∂TauCeti.haarProb _ = 0 := by
    simp_rw [character_apply_inv _ _ (TauCeti.isUnitary_fourierRep 1 (-1))]
    rw [integral_star_character_mul_eq_finrank_contIntertwiningMap
        (TauCeti.fourierRep 1 (-1)) (tensorPow (TauCeti.fourierRep 1 1) n)
        (TauCeti.continuous_fourierRep 1 (-1))
        (continuous_tensorPow (TauCeti.continuous_fourierRep 1 1) n)
        (TauCeti.isUnitary_fourierRep 1 (-1)),
      ← inner_characterLp_eq_finrank_contIntertwiningMap
        (TauCeti.fourierRep 1 (-1)) (tensorPow (TauCeti.fourierRep 1 1) n)
        (TauCeti.continuous_fourierRep 1 (-1))
        (continuous_tensorPow (TauCeti.continuous_fourierRep 1 1) n)
        (TauCeti.isUnitary_fourierRep 1 (-1)), hchar_eq,
      TauCeti.inner_characterLp_fourierRep 1 (-1) (n : ℤ),
      ite_eq_right (by omega : (-1 : ℤ) ≠ (n : ℤ))]
  exact ContIntertwiningMap.ext ((integral_character_mul_eq_zero_iff _ _ _ _).mp hint_zero φ)

end CircleSharpness

end BurnsideBrauer

end ContRepresentation

/-! ### Canonical projective unitary dual embedding and countable-dual metrizability -/

namespace TauCeti

section UnitaryDualEmbedding

/-- **Canonical unitary dual evaluation homomorphism** into `∏ i, unitaryGroup (Fin d_i) ℂ`. -/
@[expose] public noncomputable def irrepDualEval (G : Type*) [Group G] [TopologicalSpace G] :
    G →* ∀ i : IrrepClass ℂ G, Matrix.unitaryGroup (Fin (IrrepClass.model i).dim) ℂ :=
  MonoidHom.pi fun i : IrrepClass ℂ G ↦
    (ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary).toMonoidHom

/-- Definitional unfolding of `TauCeti.irrepDualEval`. -/
public theorem irrepDualEval_def (G : Type*) [Group G] [TopologicalSpace G] :
    irrepDualEval G = MonoidHom.pi fun i : IrrepClass ℂ G ↦
      (ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary).toMonoidHom := (rfl)

/-- Coordinate evaluation of `TauCeti.irrepDualEval` at `g : G` and `i : IrrepClass ℂ G`. -/
@[simp]
public theorem irrepDualEval_apply (G : Type*) [Group G] [TopologicalSpace G] (g : G)
    (i : IrrepClass ℂ G) :
    irrepDualEval G g i =
      ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary g := (rfl)

/-- Continuity of the canonical unitary dual evaluation map `irrepDualEval G`. -/
public theorem continuous_irrepDualEval (G : Type*) [Group G] [TopologicalSpace G] :
    Continuous (irrepDualEval G) :=
  continuous_pi fun i ↦
    (ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary).continuous

section CompactHausdorff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- **Joint faithfulness of the unitary dual**: `irrepDualEval G` is injective on compact
Hausdorff `G`. -/
public theorem irrepDualEval_injective : Function.Injective (irrepDualEval G) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  rw [MonoidHom.mem_ker] at hg
  have hrep_one : ∀ i : IrrepClass ℂ G, (IrrepClass.model i).rep g = 1 := fun i ↦ by
    have hmat : ((ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary g :
          Matrix.unitaryGroup (Fin (IrrepClass.model i).dim) ℂ) :
          Matrix (Fin (IrrepClass.model i).dim) (Fin (IrrepClass.model i).dim) ℂ) = 1 :=
      congrArg Subtype.val (congrFun hg i)
    rw [ContRepresentation.coe_toUnitaryMatrixHom_apply] at hmat
    simpa [ContinuousLinearMap.one_def] using
      congrArg (Matrix.toEuclideanCLM (n := Fin (IrrepClass.model i).dim) (𝕜 := ℂ)) hmat
  obtain ⟨f, hf_rep, hfg1⟩ := exists_isRepresentative_apply_ne (𝕜 := ℂ) g 1 hg1
  obtain ⟨n, π, hπ, hu, v, w, rfl⟩ := isRepresentative_iff_exists_isUnitary.1 hf_rep
  obtain ⟨m, U, hirr, -, hint, -⟩ := hu.exists_orthogonal_irreducible_decomposition
  have hU_eq : ∀ (r : Fin m) (x : EuclideanSpace ℂ (Fin n)),
      x ∈ (U r).toSubmodule → π g x = x := fun r x hx ↦ by
    have hinv : ∀ h : G, ∀ y ∈ (U r).toSubmodule, π h y ∈ (U r).toSubmodule :=
      fun h _ hy ↦ (U r).apply_mem_toSubmodule h hy
    set π_r := ContRepresentation.subrepresentation π (U r).toSubmodule hinv
    have hπ_r : Continuous π_r := ContRepresentation.continuous_subrepresentation hπ
    have hirr_r : π_r.toRepresentation.IsIrreducible := by
      rw [ContRepresentation.toRepresentation_subrepresentation]; exact hirr r
    set b_r := (stdOrthonormalBasis ℂ (U r).toSubmodule).repr
    obtain ⟨i, e', hi⟩ := (isIrrepSkeleton_model ℂ G).exists_congr_eq _
      (ContinuousLinearEquiv.congr b_r.toContinuousLinearEquiv π_r)
      (ContinuousLinearEquiv.continuous_congr _ hπ_r) ((hu.subrepresentation hinv).congr b_r)
      (ContinuousLinearEquiv.isIrreducible_congr _ hirr_r)
    have hmodel_g : ContinuousLinearEquiv.congr e'.toContinuousLinearEquiv
        (ContinuousLinearEquiv.congr b_r.toContinuousLinearEquiv π_r) g = 1 := by
      rw [hi, hrep_one i]
    have hπ_r_g : π_r g = 1 := ContinuousLinearMap.ext fun y ↦ by
      have h1 := congrArg
        (ContinuousLinearEquiv.conjContinuousAlgEquiv b_r.symm.toContinuousLinearEquiv)
        (congrArg (ContinuousLinearEquiv.conjContinuousAlgEquiv e'.symm.toContinuousLinearEquiv)
          hmodel_g)
      simpa [ContinuousLinearEquiv.congr_apply, ContinuousLinearMap.one_def] using
        congrArg (fun L : (U r).toSubmodule →L[ℂ] (U r).toSubmodule ↦ L y) h1
    rw [← ContRepresentation.coe_subrepresentation_apply (hW := hinv) g ⟨x, hx⟩,
      hπ_r_g, one_apply_eq_self]
  set S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.ker ((π g).toLinearMap - LinearMap.id)
  have htop : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) ≤ S :=
    hint.submodule_iSup_eq_top ▸ iSup_le fun r x hx ↦
      show π g x - x = 0 by rw [hU_eq r x hx, sub_self]
  have hvg : π g v = v := sub_eq_zero.1 (htop Submodule.mem_top)
  exact hfg1 (by rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply,
    hvg, map_one, one_apply_eq_self])

/-- **Canonical Projective Unitary Embedding** of compact Hausdorff `G` via `irrepDualEval G`. -/
public theorem isClosedEmbedding_irrepDualEval : Topology.IsClosedEmbedding (irrepDualEval G) :=
  (continuous_irrepDualEval G).isClosedEmbedding irrepDualEval_injective

/-- **Countable-Dual Second-Countability Equivalence**: compact Hausdorff `G` is second-countable
if and only if `IrrepClass ℂ G` is countable. -/
public theorem secondCountableTopology_iff_countable_irrepClass :
    SecondCountableTopology G ↔ Countable (IrrepClass ℂ G) := by
  constructor
  · intro _
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    have _ : TopologicalSpace.SeparableSpace (Lp ℂ 2 (haarProb G)) :=
      (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (haarProb G) ℂ (by simp)).separableSpace
        (ContinuousMap.toLp 2 (haarProb G) ℂ).continuous
    have horth : Orthonormal ℂ (stdCharacterBasis ℂ G) := (stdCharacterBasis ℂ G).orthonormal
    let χ : IrrepClass ℂ G → Lp ℂ 2 (haarProb G) := fun i ↦
      (stdCharacterBasis ℂ G i : classFunctionLp ℂ ℂ 2 (haarProb G))
    have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Metric.ball (χ i) (1 / 2)) := by
      intro i j hij
      refine Metric.ball_disjoint_ball ?_
      have hinner : ⟪χ i, χ j⟫_ℂ = 0 := by rw [← Submodule.coe_inner]; exact horth.2 hij
      have hsq : ‖χ i - χ j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), show ‖χ i‖ = 1 from horth.1 i, show ‖χ j‖ = 1 from horth.1 j,
          hinner, map_zero, mul_zero]; norm_num
      have hge1 : (1 : ℝ) ≤ dist (χ i) (χ j) := by
        rw [dist_eq_norm]; nlinarith [norm_nonneg (χ i - χ j)]
      linarith
    exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun _ ↦ Metric.nonempty_ball.2 (by norm_num))
  · intro _
    have _ : ∀ i : IrrepClass ℂ G,
        SecondCountableTopology (Matrix.unitaryGroup (Fin (IrrepClass.model i).dim) ℂ) :=
      fun _ ↦ Topology.IsInducing.subtypeVal.secondCountableTopology
    exact isClosedEmbedding_irrepDualEval.toIsEmbedding.secondCountableTopology

/-- **Countable-Dual Metrizability Equivalence**: compact Hausdorff `G` is metrizable if and only
if `IrrepClass ℂ G` is countable. -/
public theorem metrizableSpace_iff_countable_irrepClass :
    TopologicalSpace.MetrizableSpace G ↔ Countable (IrrepClass ℂ G) := by
  rw [← secondCountableTopology_iff_countable_irrepClass]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end CompactHausdorff

end UnitaryDualEmbedding

end TauCeti
