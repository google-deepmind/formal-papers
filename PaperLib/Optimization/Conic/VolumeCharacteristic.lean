module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.VectorPreorder
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cone Partial Orders, Limits to Cone Infinity, and the Volume Characteristic Property

This module develops cone-induced partial orders, order intervals, limits to cone infinity and
their cone-infinity filter, discrete lattice index sets, Euclidean interval volumes, the volume
characteristic property for positive symmetric cones, and non-symmetric sectorial and circular
cones.

## Main declarations

- `PaperLib.ProperCone.ConeLe`, `PaperLib.ProperCone.coneInterval`,
  `PaperLib.ProperCone.discreteConeInterval`, `PaperLib.ProperCone.TendstoConeInfty`,
  `PaperLib.ProperCone.atConeInfty`, `PaperLib.ProperCone.instNeBotAtConeInfty`,
  `PaperLib.ProperCone.tendstoConeInfty_iff_tendsto_atConeInfty`.
- `PaperLib.ProperCone.mem_atConeInfty_nonnegOrthant_iff`,
  `PaperLib.ProperCone.tendstoConeInfty_nonnegOrthant_iff`,
  `PaperLib.ProperCone.mem_atConeInfty_secondOrderCone_iff`,
  `PaperLib.ProperCone.tendstoConeInfty_secondOrderCone_iff`,
  `PaperLib.ProperCone.mem_atConeInfty_psdCone_iff_forall_eigenvalues`,
  `PaperLib.ProperCone.tendstoConeInfty_psdCone_iff_forall_eigenvalues`,
  `PaperLib.ProperCone.mem_atConeInfty_psdCone_iff_min_eigenvalue`,
  `PaperLib.ProperCone.tendstoConeInfty_psdCone_iff_min_eigenvalue`.
- `PaperLib.ProperCone.HasVolumeCharacteristic`, `PaperLib.ProperCone.sectorialCone`,
  `PaperLib.ProperCone.circularCone`,
  `PaperLib.ProperCone.sectorialCone_basisFun_eq_nonnegOrthant`,
  `PaperLib.ProperCone.circularCone_pi_div_four`.
- `PaperLib.Optimization.Conic.orthantDiscreteSet`,
  `PaperLib.Optimization.Conic.lorentzDiscreteSet`,
  `PaperLib.Optimization.Conic.psdDiscreteSet`,
  `PaperLib.Optimization.Conic.orthantVolume`, `PaperLib.Optimization.Conic.lorentzUnitApex`,
  `PaperLib.Optimization.Conic.lorentzUnitVolume`, `PaperLib.Optimization.Conic.lorentzVolume`,
  `PaperLib.Optimization.Conic.psdUnitApex`, `PaperLib.Optimization.Conic.psdUnitVolume`,
  `PaperLib.Optimization.Conic.psdVolume`,
  `PaperLib.Optimization.Conic.orthantVolume_eq_volume_coneInterval`,
  `PaperLib.Optimization.Conic.lorentzVolume_one_eq_volume_coneInterval`,
  `PaperLib.Optimization.Conic.psdVolume_eq_prod_eigenvalues`.
- `PaperLib.Optimization.Conic.volumeCharOrthant`,
  `PaperLib.Optimization.Conic.volumeCharLorentz`, `PaperLib.Optimization.Conic.volumeCharPsd`,
  `PaperLib.Optimization.Conic.volumeCharacteristic_real_nonneg`,
  `PaperLib.Optimization.Conic.hasVolumeCharacteristic_nonnegOrthant`,
  `PaperLib.Optimization.Conic.hasVolumeCharacteristic_secondOrderCone_one`.

## References

* Lahcen Oussi, Janusz Wysoczański, *Analogues of Poisson type limit theorems in discrete
  bm-Fock spaces*, arXiv:2210.12559 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ProperCone

/-! ### Cone partial order, intervals, discrete intervals, and limits to cone infinity -/

section GeneralConeOrder
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- The cone-induced relation `x ⪯_K y` defined by `y - x ∈ K`. -/
@[expose] def ConeLe (K : _root_.ProperCone ℝ E) (x y : E) : Prop :=
  (K : PointedCone ℝ E).ConeLe x y

lemma coneLe_def (K : _root_.ProperCone ℝ E) (x y : E) : ConeLe K x y = (y - x ∈ K) := rfl

@[simp, grind =] lemma coneLe_iff {K : _root_.ProperCone ℝ E} {x y : E} :
    ConeLe K x y ↔ y - x ∈ K := .rfl

/-- Reflexivity of `PaperLib.ProperCone.ConeLe`. -/
theorem coneLe_refl (K : _root_.ProperCone ℝ E) (x : E) : ConeLe K x x :=
  PointedCone.coneLe_refl (K : PointedCone ℝ E) x

/-- Transitivity of `PaperLib.ProperCone.ConeLe`. -/
theorem coneLe_trans {K : _root_.ProperCone ℝ E} {x y z : E}
    (hxy : ConeLe K x y) (hyz : ConeLe K y z) : ConeLe K x z :=
  PointedCone.coneLe_trans hxy hyz

/-- Antisymmetry of `PaperLib.ProperCone.ConeLe` for any salient proper cone `K`. -/
theorem coneLe_antisymm {K : _root_.ProperCone ℝ E} (hK : K.IsSalient) {x y : E}
    (hxy : ConeLe K x y) (hyx : ConeLe K y x) : x = y :=
  PointedCone.coneLe_antisymm (_root_.ProperCone.isSalient_iff_salient_toConvexCone.mp hK) hxy hyx

lemma zero_coneLe_iff {K : _root_.ProperCone ℝ E} {x : E} : ConeLe K 0 x ↔ x ∈ K :=
  PointedCone.zero_coneLe_iff

/-- The cone order interval `[0, ξ]_K = {ρ ∈ K | ρ ⪯_K ξ}`. -/
@[expose] def coneInterval (K : _root_.ProperCone ℝ E) (ξ : E) : Set E :=
  (K : PointedCone ℝ E).coneInterval ξ

lemma coneInterval_def (K : _root_.ProperCone ℝ E) (ξ : E) :
    coneInterval K ξ = {ρ | ρ ∈ K ∧ ConeLe K ρ ξ} := rfl

@[simp, grind =] lemma mem_coneInterval_iff {K : _root_.ProperCone ℝ E} {ξ ρ : E} :
    ρ ∈ coneInterval K ξ ↔ ρ ∈ K ∧ ConeLe K ρ ξ := .rfl

/-- `0` belongs to `coneInterval K ξ` whenever `ξ ∈ K`. -/
theorem zero_mem_coneInterval {K : _root_.ProperCone ℝ E} {ξ : E} (hξ : ξ ∈ K) :
    0 ∈ coneInterval K ξ :=
  PointedCone.zero_mem_coneInterval hξ

/-- `ξ` belongs to `coneInterval K ξ` whenever `ξ ∈ K`. -/
theorem self_mem_coneInterval {K : _root_.ProperCone ℝ E} {ξ : E} (hξ : ξ ∈ K) :
    ξ ∈ coneInterval K ξ :=
  PointedCone.self_mem_coneInterval hξ

/-- In a topological group with continuous subtraction, `coneInterval K ξ` is closed. -/
theorem isClosed_coneInterval [ContinuousSub E] (K : _root_.ProperCone ℝ E) (ξ : E) :
    IsClosed (coneInterval K ξ) := by
  rw [show coneInterval K ξ = (K : Set E) ∩ (fun ρ ↦ ξ - ρ) ⁻¹' (K : Set E) by ext; rfl]
  exact K.isClosed.inter (K.isClosed.preimage (continuous_const.sub continuous_id))

/-- The discrete cone interval `[0, ξ]_I = [0, ξ]_K ∩ I` relative to a subset `I ⊆ E`. -/
@[expose] def discreteConeInterval (K : _root_.ProperCone ℝ E) (I : Set E) (ξ : E) : Set E :=
  coneInterval K ξ ∩ I

lemma discreteConeInterval_def (K : _root_.ProperCone ℝ E) (I : Set E) (ξ : E) :
    discreteConeInterval K I ξ = coneInterval K ξ ∩ I := rfl

@[simp, grind =] lemma mem_discreteConeInterval_iff
    {K : _root_.ProperCone ℝ E} {I : Set E} {ξ ρ : E} :
    ρ ∈ discreteConeInterval K I ξ ↔ ρ ∈ coneInterval K ξ ∧ ρ ∈ I := .rfl

/-- Convergence of `f : E → ℝ` to `α : ℝ` along cone infinity `ρ →_K ∞`. -/
@[expose] def TendstoConeInfty (K : _root_.ProperCone ℝ E) (f : E → ℝ) (α : ℝ) : Prop :=
  ∀ ε > 0, ∃ μ ∈ K, ∀ ρ ∈ K, ConeLe K μ ρ → |f ρ - α| < ε

lemma tendstoConeInfty_def (K : _root_.ProperCone ℝ E) (f : E → ℝ) (α : ℝ) :
    TendstoConeInfty K f α =
      (∀ ε > 0, ∃ μ ∈ K, ∀ ρ ∈ K, ConeLe K μ ρ → |f ρ - α| < ε) := rfl

@[grind =] lemma tendstoConeInfty_iff {K : _root_.ProperCone ℝ E} {f : E → ℝ} {α : ℝ} :
    TendstoConeInfty K f α ↔ ∀ ε > 0, ∃ μ ∈ K, ∀ ρ ∈ K, ConeLe K μ ρ → |f ρ - α| < ε := .rfl

/-- The cone-infinity filter along a proper cone `K`, whose sets contain some upper cone tail
`{ρ ∈ K | ConeLe K μ ρ}` with `μ ∈ K`. -/
@[expose] def atConeInfty (K : _root_.ProperCone ℝ E) : Filter E where
  sets := {S | ∃ μ ∈ K, ∀ ρ ∈ K, ConeLe K μ ρ → ρ ∈ S}
  univ_sets := ⟨0, K.zero_mem, fun _ _ _ ↦ trivial⟩
  sets_of_superset := fun ⟨μ, hμ, hS⟩ hST ↦ ⟨μ, hμ, fun ρ hρ hle ↦ hST (hS ρ hρ hle)⟩
  inter_sets := fun ⟨μ₁, hμ₁, hS₁⟩ ⟨μ₂, hμ₂, hS₂⟩ ↦
    ⟨μ₁ + μ₂, K.add_mem hμ₁ hμ₂, fun ρ hρ hle ↦
      ⟨hS₁ ρ hρ (by
          rw [coneLe_iff, show ρ - μ₁ = (ρ - (μ₁ + μ₂)) + μ₂ by abel]; exact K.add_mem hle hμ₂),
       hS₂ ρ hρ (by
          rw [coneLe_iff, show ρ - μ₂ = (ρ - (μ₁ + μ₂)) + μ₁ by abel]; exact K.add_mem hle hμ₁)⟩⟩

lemma atConeInfty_def (K : _root_.ProperCone ℝ E) :
    (atConeInfty K).sets = {S | ∃ μ ∈ K, ∀ ρ ∈ K, ConeLe K μ ρ → ρ ∈ S} := rfl

@[grind =] lemma mem_atConeInfty_iff {K : _root_.ProperCone ℝ E} {S : Set E} :
    S ∈ atConeInfty K ↔ ∃ μ ∈ K, ∀ ρ ∈ K, ConeLe K μ ρ → ρ ∈ S := .rfl

/-- `PaperLib.ProperCone.atConeInfty K` is nontrivial (`Filter.NeBot`), as every upper tail
contains its basepoint `μ ∈ K`. -/
instance instNeBotAtConeInfty (K : _root_.ProperCone ℝ E) : Filter.NeBot (atConeInfty K) :=
  Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨μ, hμ, hμ_empty⟩ :=
      mem_atConeInfty_iff.mp (hbot.symm ▸ (Filter.mem_bot : (∅ : Set E) ∈ ⊥))
    exact hμ_empty μ hμ (coneLe_refl K μ)

/-- Equivalence between `TendstoConeInfty` and Mathlib's `Filter.Tendsto` along `atConeInfty`. -/
theorem tendstoConeInfty_iff_tendsto_atConeInfty {K : _root_.ProperCone ℝ E} {f : E → ℝ} {α : ℝ} :
    TendstoConeInfty K f α ↔ Filter.Tendsto f (atConeInfty K) (nhds α) := by
  rw [Metric.tendsto_nhds, tendstoConeInfty_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  simp only [Filter.Eventually, mem_atConeInfty_iff, Set.mem_ofPred_eq, Real.dist_eq]

/-- Constant functions converge to their constant value along cone infinity. -/
theorem tendstoConeInfty_const (K : _root_.ProperCone ℝ E) (c : ℝ) :
    TendstoConeInfty K (fun _ ↦ c) c :=
  tendstoConeInfty_iff_tendsto_atConeInfty.mpr tendsto_const_nhds

/-- Sum rule for limits along cone infinity `TendstoConeInfty`. -/
theorem TendstoConeInfty.add {K : _root_.ProperCone ℝ E} {f g : E → ℝ} {α β : ℝ}
    (hf : TendstoConeInfty K f α) (hg : TendstoConeInfty K g β) :
    TendstoConeInfty K (fun ρ ↦ f ρ + g ρ) (α + β) :=
  tendstoConeInfty_iff_tendsto_atConeInfty.mpr
    ((tendstoConeInfty_iff_tendsto_atConeInfty.mp hf).add
      (tendstoConeInfty_iff_tendsto_atConeInfty.mp hg))

/-- Scalar multiplication rule for limits along cone infinity `TendstoConeInfty`. -/
theorem TendstoConeInfty.const_mul {K : _root_.ProperCone ℝ E} {f : E → ℝ} {α : ℝ}
    (c : ℝ) (hf : TendstoConeInfty K f α) :
    TendstoConeInfty K (fun ρ ↦ c * f ρ) (c * α) :=
  tendstoConeInfty_iff_tendsto_atConeInfty.mpr
    ((tendstoConeInfty_iff_tendsto_atConeInfty.mp hf).const_mul c)

/-- Uniqueness of limits along cone infinity `TendstoConeInfty`. -/
theorem TendstoConeInfty.unique {K : _root_.ProperCone ℝ E} {f : E → ℝ} {α β : ℝ}
    (hα : TendstoConeInfty K f α) (hβ : TendstoConeInfty K f β) : α = β :=
  tendsto_nhds_unique (tendstoConeInfty_iff_tendsto_atConeInfty.mp hα)
    (tendstoConeInfty_iff_tendsto_atConeInfty.mp hβ)

end GeneralConeOrder

/-! ### Exact characterizations of `TendstoConeInfty` on the three symmetric cones -/

section SymmetricConeInfty

/-- Coordinatewise characterization of the cone order on `ProperCone.nonnegOrthant n`. -/
theorem coneLe_nonnegOrthant_iff {n : Type*} {ρ ξ : EuclideanSpace ℝ n} :
    ConeLe (_root_.ProperCone.nonnegOrthant n) ρ ξ ↔ ∀ j, ρ.ofLp j ≤ ξ.ofLp j :=
  PointedCone.nonnegOrthant_coneLe_iff

/-- Membership in `atConeInfty (nonnegOrthant n)` for finite `n` holds iff a property holds
whenever all coordinates exceed a uniform threshold `M`. -/
theorem mem_atConeInfty_nonnegOrthant_iff {n : Type*} [Finite n]
    {S : Set (EuclideanSpace ℝ n)} :
    S ∈ atConeInfty (_root_.ProperCone.nonnegOrthant n) ↔
      ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.nonnegOrthant n, (∀ j, M ≤ ρ.ofLp j) → ρ ∈ S := by
  let _ := Fintype.ofFinite n
  rw [mem_atConeInfty_iff]
  refine ⟨fun ⟨μ, hμ, hS⟩ ↦ ⟨∑ j : n, μ.ofLp j, fun ρ hρ hM ↦ hS ρ hρ <|
      coneLe_nonnegOrthant_iff.mpr fun j ↦ (Finset.single_le_sum
        (fun k _ ↦ _root_.ProperCone.mem_nonnegOrthant_iff.mp hμ k)
        (Finset.mem_univ j)).trans (hM j)⟩,
    fun ⟨M, hM⟩ ↦ ⟨WithLp.toLp 2 fun _ : n ↦ max M 0,
      _root_.ProperCone.mem_nonnegOrthant_iff.mpr fun _ ↦ le_max_right M 0, fun ρ hρ hle ↦
        hM ρ hρ fun j ↦ (le_max_left M 0).trans (coneLe_nonnegOrthant_iff.mp hle j)⟩⟩

/-- Characterization of convergence to cone infinity on `ProperCone.nonnegOrthant n` for finite
`n`: all coordinates tend simultaneously to `∞`. -/
theorem tendstoConeInfty_nonnegOrthant_iff {n : Type*} [Finite n]
    {f : EuclideanSpace ℝ n → ℝ} {α : ℝ} :
    TendstoConeInfty (_root_.ProperCone.nonnegOrthant n) f α ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.nonnegOrthant n,
        (∀ j, M ≤ ρ.ofLp j) → |f ρ - α| < ε := by
  rw [tendstoConeInfty_iff_tendsto_atConeInfty, Metric.tendsto_nhds]
  simp_rw [Filter.Eventually, mem_atConeInfty_nonnegOrthant_iff, Set.mem_ofPred_eq, Real.dist_eq]

/-- Norm characterization of the cone order on `ProperCone.secondOrderCone E`. -/
theorem coneLe_secondOrderCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ ξ : WithLp 2 (ℝ × E)} :
    ConeLe (_root_.ProperCone.secondOrderCone E) ρ ξ ↔ ‖ξ.snd - ρ.snd‖ ≤ ξ.fst - ρ.fst := by
  rw [coneLe_iff, _root_.ProperCone.mem_secondOrderCone_iff, WithLp.sub_snd, WithLp.sub_fst]

/-- Euclidean coordinate form of the Lorentz light-cone partial order on
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem coneLe_secondOrderCone_euclidean_iff {d : ℕ}
    {ρ ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    ConeLe (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))) ρ ξ ↔
      √(∑ i : Fin d, (ξ.snd.ofLp i - ρ.snd.ofLp i) ^ 2) ≤ ξ.fst - ρ.fst := by
  rw [coneLe_secondOrderCone_iff, EuclideanSpace.norm_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Membership in `atConeInfty (secondOrderCone E)` holds iff a property holds whenever the
lower Jordan spectral value `socEigenMin ρ = ρ.fst - ‖ρ.snd‖` exceeds a threshold `M`. -/
theorem mem_atConeInfty_secondOrderCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (WithLp 2 (ℝ × E))} :
    S ∈ atConeInfty (_root_.ProperCone.secondOrderCone E) ↔
      ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.secondOrderCone E,
        M ≤ _root_.ProperCone.socEigenMin ρ → ρ ∈ S := by
  rw [mem_atConeInfty_iff]
  refine ⟨fun ⟨μ, _, hS⟩ ↦ ⟨_root_.ProperCone.socEigenMax μ, fun ρ hρ hM ↦
      hS ρ hρ (coneLe_secondOrderCone_iff.mpr ?_)⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rw [_root_.ProperCone.socEigenMax_apply, _root_.ProperCone.socEigenMin_apply] at hM
    linarith [norm_sub_le ρ.snd μ.snd]
  · let μ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (max M 0, (0 : E))
    refine ⟨μ, by rw [_root_.ProperCone.mem_secondOrderCone_iff]; simp [μ],
      fun ρ hρ hle ↦ hM ρ hρ ?_⟩
    rw [coneLe_secondOrderCone_iff] at hle
    simp only [μ, WithLp.toLp_snd, WithLp.toLp_fst, sub_zero] at hle
    rw [_root_.ProperCone.socEigenMin_apply]; linarith [le_max_left M 0]

/-- Characterization of convergence to cone infinity on `ProperCone.secondOrderCone E`:
the lower Jordan spectral value `socEigenMin ρ = ρ.fst - ‖ρ.snd‖` tends to `∞`. -/
theorem tendstoConeInfty_secondOrderCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : WithLp 2 (ℝ × E) → ℝ} {α : ℝ} :
    TendstoConeInfty (_root_.ProperCone.secondOrderCone E) f α ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.secondOrderCone E,
        M ≤ _root_.ProperCone.socEigenMin ρ → |f ρ - α| < ε := by
  rw [tendstoConeInfty_iff_tendsto_atConeInfty, Metric.tendsto_nhds]
  simp_rw [Filter.Eventually, mem_atConeInfty_secondOrderCone_iff, Set.mem_ofPred_eq, Real.dist_eq]

/-- Loewner order characterization of `ConeLe` on `ProperCone.psdCone n`. -/
theorem coneLe_psdCone_iff {n : Type*} [Fintype n] {ρ ξ : Matrix.SymmFrobenius n} :
    ConeLe (_root_.ProperCone.psdCone n) ρ ξ ↔ (ξ.toMatrix - ρ.toMatrix).PosSemidef := by
  rw [coneLe_iff, _root_.ProperCone.mem_psdCone_iff, map_sub]

private lemma posSemidef_add_smul_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • A + b • (1 : Matrix n n ℝ)).PosSemidef ↔ ∀ i, 0 ≤ a * hA.eigenvalues i + b := by
  let U := star hA.eigenvectorUnitary
  have hdiag : Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (a • A + b • (1 : Matrix n n ℝ)) =
      Matrix.diagonal (fun i ↦ a * hA.eigenvalues i + b) := by
    rw [map_add, map_smul, map_smul, map_one, hA.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hiff : (a • A + b • (1 : Matrix n n ℝ)).PosSemidef ↔
      (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (a • A + b • (1 : Matrix n n ℝ))).PosSemidef := by
    rw [Unitary.conjStarAlgAut_apply]
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).symm
  rw [hiff, hdiag, Matrix.posSemidef_diagonal_iff]

/-- Membership in `atConeInfty (psdCone n)` holds iff a property holds whenever all eigenvalues of
`ρ` exceed a uniform threshold `M`. -/
theorem mem_atConeInfty_psdCone_iff_forall_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (Matrix.SymmFrobenius n)} :
    S ∈ atConeInfty (_root_.ProperCone.psdCone n) ↔
      ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.psdCone n,
        (∀ j, M ≤ ρ.isHermitian_toMatrix.eigenvalues j) → ρ ∈ S := by
  rw [mem_atConeInfty_iff]
  refine ⟨fun ⟨μ, hμ, hS⟩ ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · let M : ℝ := ∑ j : n, μ.isHermitian_toMatrix.eigenvalues j
    have hμ_le : (M • (1 : Matrix n n ℝ) - μ.toMatrix).PosSemidef := by
      rw [show M • (1 : Matrix n n ℝ) - μ.toMatrix = (-1 : ℝ) • μ.toMatrix + M • 1 by module]
      refine (posSemidef_add_smul_one_iff μ.isHermitian_toMatrix (-1) M).mpr fun j ↦ ?_
      linarith [Finset.single_le_sum
        (fun k _ ↦ (_root_.ProperCone.mem_psdCone_iff.mp hμ).eigenvalues_nonneg k)
        (Finset.mem_univ j)]
    refine ⟨M, fun ρ hρ hM ↦ hS ρ hρ (coneLe_psdCone_iff.mpr ?_)⟩
    have hρ_ge : (ρ.toMatrix - M • (1 : Matrix n n ℝ)).PosSemidef := by
      rw [show ρ.toMatrix - M • (1 : Matrix n n ℝ) = (1 : ℝ) • ρ.toMatrix + (-M) • 1 by module]
      exact (posSemidef_add_smul_one_iff ρ.isHermitian_toMatrix 1 (-M)).mpr fun j ↦ by
        linarith [hM j]
    rw [show ρ.toMatrix - μ.toMatrix =
      (ρ.toMatrix - M • (1 : Matrix n n ℝ)) + (M • (1 : Matrix n n ℝ) - μ.toMatrix) by abel]
    exact hρ_ge.add hμ_le
  · let μ : Matrix.SymmFrobenius n :=
      Matrix.SymmFrobenius.ofIsSymm (max M 0 • (1 : Matrix n n ℝ)) (Matrix.isSymm_one.smul _)
    refine ⟨μ, by
        rw [_root_.ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        exact Matrix.PosSemidef.one.smul (le_max_right M 0),
      fun ρ hρ hle ↦ hM ρ hρ fun j ↦ ?_⟩
    rw [coneLe_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      show ρ.toMatrix - max M 0 • (1 : Matrix n n ℝ) =
        (1 : ℝ) • ρ.toMatrix + (-max M 0) • 1 by module,
      posSemidef_add_smul_one_iff ρ.isHermitian_toMatrix 1 (-max M 0)] at hle
    linarith [hle j, le_max_left M 0]

/-- Characterization of convergence to cone infinity on `ProperCone.psdCone n`:
all eigenvalues of `ρ` tend simultaneously to `∞`. -/
theorem tendstoConeInfty_psdCone_iff_forall_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {f : Matrix.SymmFrobenius n → ℝ} {α : ℝ} :
    TendstoConeInfty (_root_.ProperCone.psdCone n) f α ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.psdCone n,
        (∀ j, M ≤ ρ.isHermitian_toMatrix.eigenvalues j) → |f ρ - α| < ε := by
  rw [tendstoConeInfty_iff_tendsto_atConeInfty, Metric.tendsto_nhds]
  simp_rw [Filter.Eventually, mem_atConeInfty_psdCone_iff_forall_eigenvalues, Set.mem_ofPred_eq,
    Real.dist_eq]

/-- Smallest-eigenvalue characterization of membership in `atConeInfty (psdCone n)` for nonempty
finite index types `n`. -/
theorem mem_atConeInfty_psdCone_iff_min_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {S : Set (Matrix.SymmFrobenius n)} :
    S ∈ atConeInfty (_root_.ProperCone.psdCone n) ↔
      ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.psdCone n,
        M ≤ Finset.univ.inf' Finset.univ_nonempty ρ.isHermitian_toMatrix.eigenvalues → ρ ∈ S := by
  rw [mem_atConeInfty_psdCone_iff_forall_eigenvalues]
  refine exists_congr fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [Finset.le_inf'_iff]; simp only [Finset.mem_univ, forall_true_left]

/-- Smallest-eigenvalue characterization of convergence to cone infinity on `ProperCone.psdCone n`
for nonempty finite index types `n` (such as `Fin d` with `0 < d`). -/
theorem tendstoConeInfty_psdCone_iff_min_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {f : Matrix.SymmFrobenius n → ℝ} {α : ℝ} :
    TendstoConeInfty (_root_.ProperCone.psdCone n) f α ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ ρ ∈ _root_.ProperCone.psdCone n,
        M ≤ Finset.univ.inf' Finset.univ_nonempty ρ.isHermitian_toMatrix.eigenvalues →
          |f ρ - α| < ε := by
  rw [tendstoConeInfty_iff_tendsto_atConeInfty, Metric.tendsto_nhds]
  simp_rw [Filter.Eventually, mem_atConeInfty_psdCone_iff_min_eigenvalue, Set.mem_ofPred_eq,
    Real.dist_eq]

end SymmetricConeInfty

/-! ### Volume characteristic property on proper cones -/

section VolumeCharacteristicPred

/-- A proper cone `K` with measure `μ` and volume function `v : E → ℝ` satisfies the *volume
characteristic property* with sequence `γ : ℕ → ℝ` if `v` agrees with `μ.real (coneInterval K ·)`
on `K`, is strictly positive at some `ξ ∈ K`, and satisfies
`(v ξ ^ m)⁻¹ * ∫ ρ in coneInterval K ξ, v ρ ^ (m - 1) ∂μ = γ m` for all `ξ ∈ K` with `0 < v ξ`
and all `m ≥ 1`. -/
@[expose] def HasVolumeCharacteristic {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [MeasurableSpace E] (K : _root_.ProperCone ℝ E) (μ : MeasureTheory.Measure E)
    (v : E → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∃ ξ ∈ K, 0 < v ξ) ∧
    (∀ ρ ∈ K, v ρ = μ.real (coneInterval K ρ)) ∧
      ∀ ξ ∈ K, 0 < v ξ → ∀ m : ℕ, 1 ≤ m →
        (v ξ ^ m)⁻¹ * ∫ ρ in coneInterval K ξ, v ρ ^ (m - 1) ∂μ = γ m

lemma hasVolumeCharacteristic_def {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    [MeasurableSpace E] (K : _root_.ProperCone ℝ E) (μ : MeasureTheory.Measure E)
    (v : E → ℝ) (γ : ℕ → ℝ) :
    HasVolumeCharacteristic K μ v γ =
      ((∃ ξ ∈ K, 0 < v ξ) ∧
        (∀ ρ ∈ K, v ρ = μ.real (coneInterval K ρ)) ∧
          ∀ ξ ∈ K, 0 < v ξ → ∀ m : ℕ, 1 ≤ m →
            (v ξ ^ m)⁻¹ * ∫ ρ in coneInterval K ξ, v ρ ^ (m - 1) ∂μ = γ m) := rfl

lemma hasVolumeCharacteristic_iff {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [Module ℝ E] [MeasurableSpace E] {K : _root_.ProperCone ℝ E}
    {μ : MeasureTheory.Measure E} {v : E → ℝ} {γ : ℕ → ℝ} :
    HasVolumeCharacteristic K μ v γ ↔
      (∃ ξ ∈ K, 0 < v ξ) ∧
        (∀ ρ ∈ K, v ρ = μ.real (coneInterval K ρ)) ∧
          ∀ ξ ∈ K, 0 < v ξ → ∀ m : ℕ, 1 ≤ m →
            (v ξ ^ m)⁻¹ * ∫ ρ in coneInterval K ξ, v ρ ^ (m - 1) ∂μ = γ m := .rfl

end VolumeCharacteristicPred

/-! ### Non-symmetric positive cones: sectorial and circular cones -/

section NonSymmetricCones

private lemma sectorialCone_mem_iff_basis_repr {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (hu : LinearIndependent ℝ u)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • u j = x) ↔
      ∀ j, 0 ≤ (basisOfLinearIndependentOfCardEqFinrank' u hu
        (by simp [finrank_euclideanSpace])).repr x j := by
  let b := basisOfLinearIndependentOfCardEqFinrank' u hu (by simp [finrank_euclideanSpace])
  have hb : ∀ j, b j = u j := fun j ↦ by simp [b]
  refine ⟨fun ⟨a, ha, hsum⟩ j ↦ ?_, fun hrepr ↦ ⟨fun j ↦ b.repr x j, hrepr, by
    simpa only [← hb] using b.sum_repr x⟩⟩
  let g : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm a
  have hsymm : b.repr.symm g = x := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype g (fun i c ↦ c • b i) (fun _ ↦ zero_smul ℝ _)]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hb]; rfl).trans hsum
  rw [show b.repr x = g by rw [← hsymm, LinearEquiv.apply_symm_apply]]; exact ha j

/-- The *sectorial cone* $\Omega_{\mathbf{u}}^n = \{\sum_j a_j u_j : a_j \ge 0\}$ generated by
a linearly independent family `u : Fin n → EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def sectorialCone {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) : _root_.ProperCone ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • u j = x}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun j ↦ a j + b j, fun j ↦ add_nonneg (ha j) (hb j), by
      simp only [add_smul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, fun _ ↦ le_rfl, by simp⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    exact ⟨fun j ↦ (c : ℝ) * a j, fun j ↦ mul_nonneg c.val_nonneg (ha j), by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul (c : ℝ) (a j) (u j)⟩
  isClosed' := by
    let b := basisOfLinearIndependentOfCardEqFinrank' u hu (by simp [finrank_euclideanSpace])
    rw [show {x : EuclideanSpace ℝ (Fin n) |
        ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • u j = x} =
        ⋂ j : Fin n, {x | 0 ≤ b.repr x j} by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact sectorialCone_mem_iff_basis_repr u hu x]
    exact isClosed_iInter fun j ↦ isClosed_Ici.preimage
      (b.coord j).continuous_of_finiteDimensional

lemma sectorialCone_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) :
    (sectorialCone u hu : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • u j = x} := rfl

@[grind =] lemma mem_sectorialCone_iff {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    {hu : LinearIndependent ℝ u} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sectorialCone u hu ↔ ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • u j = x := .rfl

/-- Every sectorial cone `PaperLib.ProperCone.sectorialCone u hu` is convex. -/
theorem convex_sectorialCone {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) :
    Convex ℝ (sectorialCone u hu : Set (EuclideanSpace ℝ (Fin n))) := (sectorialCone u hu).convex

/-- Uniqueness of conic coordinates in `PaperLib.ProperCone.sectorialCone u hu`. -/
theorem sectorialCone_coord_unique {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) {a a' : Fin n → ℝ}
    (h : ∑ j, a j • u j = ∑ j, a' j • u j) : a = a' := by
  ext j
  have hzero : ∑ k, (a k - a' k) • u k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu (fun k ↦ a k - a' k) hzero j)

/-- Every sectorial cone `PaperLib.ProperCone.sectorialCone u hu` is salient. -/
theorem isSalient_sectorialCone {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) : (sectorialCone u hu).IsSalient := by
  rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hneg⟩
  have hab : ∀ j, a j + b j = 0 := Fintype.linearIndependent_iff.mp hu _ (by
    simp only [add_smul, Finset.sum_add_distrib, hneg, add_neg_cancel])
  have ha0 : ∀ j, a j = 0 := fun j ↦ by linarith [ha j, hb j, hab j]
  simp [ha0]

/-- The sectorial cone generated by the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`
equals `ProperCone.nonnegOrthant (Fin n)`. -/
theorem sectorialCone_basisFun_eq_nonnegOrthant (n : ℕ) :
    sectorialCone (EuclideanSpace.basisFun (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent =
        _root_.ProperCone.nonnegOrthant (Fin n) := by
  ext x; rw [mem_sectorialCone_iff, _root_.ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun ⟨a, ha, hsum⟩ j ↦ ?_, fun hx ↦ ⟨fun j ↦ x.ofLp j, hx, ?_⟩⟩
  · rw [← hsum]; simpa [EuclideanSpace.basisFun_apply, Pi.single_apply] using ha j
  · ext j; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- The *circular cone* $C_\theta^d = \{(t; x) \in \mathbb{R}_+ \times \mathbb{R}^d :
\|x\| \le t \tan \theta\}$ inside `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
@[expose] noncomputable def circularCone (d : ℕ) (θ : ℝ) :
    _root_.ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) where
  carrier := {z | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ z.fst * Real.tan θ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at ha hb ⊢
    refine ⟨add_nonneg ha.1 hb.1, (norm_add_le a.snd b.snd).trans ?_⟩
    linarith [ha.2, hb.2]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ c.val * a.fst ∧ ‖c.val • a.snd‖ ≤ (c.val * a.fst) * Real.tan θ
    refine ⟨mul_nonneg c.val_nonneg ha.1, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg c.val_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ha.2 c.val_nonneg
  isClosed' := by
    rw [show {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        0 ≤ z.fst ∧ ‖z.snd‖ ≤ z.fst * Real.tan θ} =
        {z | 0 ≤ z.fst} ∩ {z | ‖z.snd‖ ≤ z.fst * Real.tan θ} by ext; rfl]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))

lemma circularCone_def (d : ℕ) (θ : ℝ) :
    (circularCone d θ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      {z | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ z.fst * Real.tan θ} := rfl

@[simp, grind =] lemma mem_circularCone_iff {d : ℕ} {θ : ℝ}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    z ∈ circularCone d θ ↔ 0 ≤ z.fst ∧ ‖z.snd‖ ≤ z.fst * Real.tan θ := .rfl

/-- Every circular cone `PaperLib.ProperCone.circularCone d θ` is convex. -/
theorem convex_circularCone (d : ℕ) (θ : ℝ) :
    Convex ℝ (circularCone d θ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :=
  (circularCone d θ).convex

/-- Every circular cone `PaperLib.ProperCone.circularCone d θ` is salient. -/
theorem isSalient_circularCone (d : ℕ) (θ : ℝ) : (circularCone d θ).IsSalient := by
  intro z hz hnz
  rw [mem_circularCone_iff] at hz hnz; rw [WithLp.neg_fst] at hnz
  have hfst : z.fst = 0 := by linarith
  exact (WithLp.equiv 2 _).injective
    (Prod.ext hfst (norm_le_zero_iff.mp (by simpa [hfst] using hz.2)))

/-- For `0 < θ < π / 2`, `PaperLib.ProperCone.circularCone d θ` is solid. -/
theorem isSolid_circularCone {d : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    (circularCone d θ).IsSolid := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  rw [_root_.ProperCone.isSolid_iff]
  refine ⟨WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin d))), mem_interior.mpr ?_⟩
  refine ⟨{z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      0 < z.fst ∧ ‖z.snd‖ < z.fst * Real.tan θ}, fun z hz ↦ ⟨hz.1.le, hz.2.le⟩, ?_, by simp [htan]⟩
  exact (isOpen_lt continuous_const (by fun_prop) :
      IsOpen {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | 0 < z.fst}).inter
    (isOpen_lt (by fun_prop) (by fun_prop) :
      IsOpen {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | ‖z.snd‖ < z.fst * Real.tan θ})

/-- At opening half-angle $\theta = \pi / 4$, `PaperLib.ProperCone.circularCone` equals
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem circularCone_pi_div_four (d : ℕ) :
    circularCone d (Real.pi / 4) =
      _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  ext z; rw [mem_circularCone_iff, _root_.ProperCone.mem_secondOrderCone_iff,
    Real.tan_pi_div_four, mul_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(norm_nonneg z.snd).trans h, h⟩⟩

/-- Set-level equality `(circularCone d (π / 4) : Set _) = (secondOrderCone _ : Set _)`. -/
theorem coe_circularCone_pi_div_four (d : ℕ) :
    (circularCone d (Real.pi / 4) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) :=
  congrArg SetLike.coe (circularCone_pi_div_four d)

end NonSymmetricCones

end ProperCone

namespace Optimization.Conic

open PaperLib.ProperCone

/-! ### Discrete index sets and canonical Euclidean interval volumes -/

section DiscreteAndVolumes

/-- Discrete lattice subset $\mathbb{N}^n \subset \mathbb{R}_+^n$. -/
@[expose] def orthantDiscreteSet (n : Type*) : Set (EuclideanSpace ℝ n) :=
  {ρ | ∀ j, ∃ k : ℕ, ρ.ofLp j = (k : ℝ)}

lemma orthantDiscreteSet_def (n : Type*) :
    orthantDiscreteSet n = {ρ | ∀ j, ∃ k : ℕ, ρ.ofLp j = (k : ℝ)} := rfl

@[grind =] lemma mem_orthantDiscreteSet_iff {n : Type*} {ρ : EuclideanSpace ℝ n} :
    ρ ∈ orthantDiscreteSet n ↔ ∀ j, ∃ k : ℕ, ρ.ofLp j = (k : ℝ) := .rfl

/-- `orthantDiscreteSet n` is contained in `ProperCone.nonnegOrthant n`. -/
theorem orthantDiscreteSet_subset_nonnegOrthant (n : Type*) :
    orthantDiscreteSet n ⊆
      (_root_.ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) := by
  intro ρ hρ j; obtain ⟨k, hk⟩ := hρ j; rw [hk]; exact Nat.cast_nonneg k

/-- Discrete lattice subset $(\mathbb{N} \times \mathbb{Z}^n) \cap \Lambda_n^1$. -/
@[expose] def lorentzDiscreteSet (n : Type*) [Fintype n] :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ n)) :=
  {ρ | ρ ∈ _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ n) ∧
    (∃ t : ℕ, ρ.fst = (t : ℝ)) ∧ ∀ j, ∃ k : ℤ, ρ.snd.ofLp j = (k : ℝ)}

lemma lorentzDiscreteSet_def (n : Type*) [Fintype n] :
    lorentzDiscreteSet n =
      {ρ | ρ ∈ _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ n) ∧
        (∃ t : ℕ, ρ.fst = (t : ℝ)) ∧ ∀ j, ∃ k : ℤ, ρ.snd.ofLp j = (k : ℝ)} := rfl

@[grind =] lemma mem_lorentzDiscreteSet_iff {n : Type*} [Fintype n]
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ n)} :
    ρ ∈ lorentzDiscreteSet n ↔
      ρ ∈ _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ n) ∧
        (∃ t : ℕ, ρ.fst = (t : ℝ)) ∧ ∀ j, ∃ k : ℤ, ρ.snd.ofLp j = (k : ℝ) := .rfl

/-- `lorentzDiscreteSet n` is contained in `ProperCone.secondOrderCone (EuclideanSpace ℝ n)`. -/
theorem lorentzDiscreteSet_subset_secondOrderCone (n : Type*) [Fintype n] :
    lorentzDiscreteSet n ⊆
      (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ n) : Set _) :=
  fun _ h ↦ h.1

/-- Discrete lattice subset $\mathrm{Symm}_n^+(\mathbb{Z}) \subset \mathbb{S}_+^n$. -/
@[expose] def psdDiscreteSet (n : Type*) [Fintype n] : Set (Matrix.SymmFrobenius n) :=
  {ρ | ρ ∈ _root_.ProperCone.psdCone n ∧ ∀ i j, ∃ k : ℤ, ρ.toMatrix i j = (k : ℝ)}

lemma psdDiscreteSet_def (n : Type*) [Fintype n] :
    psdDiscreteSet n =
      {ρ | ρ ∈ _root_.ProperCone.psdCone n ∧ ∀ i j, ∃ k : ℤ, ρ.toMatrix i j = (k : ℝ)} := rfl

@[grind =] lemma mem_psdDiscreteSet_iff {n : Type*} [Fintype n] {ρ : Matrix.SymmFrobenius n} :
    ρ ∈ psdDiscreteSet n ↔
      ρ ∈ _root_.ProperCone.psdCone n ∧ ∀ i j, ∃ k : ℤ, ρ.toMatrix i j = (k : ℝ) := .rfl

/-- `psdDiscreteSet n` is contained in `ProperCone.psdCone n`. -/
theorem psdDiscreteSet_subset_psdCone (n : Type*) [Fintype n] :
    psdDiscreteSet n ⊆ (_root_.ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
  fun _ h ↦ h.1

/-- Euclidean interval volume $\mathtt{v}(\rho) = \prod_j \rho_j$ on the nonnegative orthant. -/
@[expose] def orthantVolume {n : Type*} [Fintype n] (ρ : EuclideanSpace ℝ n) : ℝ := ∏ j, ρ.ofLp j

lemma orthantVolume_def (n : Type*) [Fintype n] :
    orthantVolume (n := n) = fun ρ ↦ ∏ j, ρ.ofLp j := rfl

@[simp, grind =] lemma orthantVolume_apply {n : Type*} [Fintype n] (ρ : EuclideanSpace ℝ n) :
    orthantVolume ρ = ∏ j, ρ.ofLp j := rfl

/-- `orthantVolume ρ` is nonnegative on `ProperCone.nonnegOrthant n`. -/
theorem orthantVolume_nonneg {n : Type*} [Fintype n] {ρ : EuclideanSpace ℝ n}
    (hρ : ρ ∈ _root_.ProperCone.nonnegOrthant n) : 0 ≤ orthantVolume ρ :=
  Finset.prod_nonneg fun j _ ↦ _root_.ProperCone.mem_nonnegOrthant_iff.mp hρ j

/-- For `ρ ∈ ProperCone.nonnegOrthant n`, `0 < orthantVolume ρ` iff every coordinate is positive. -/
theorem orthantVolume_pos_iff {n : Type*} [Fintype n] {ρ : EuclideanSpace ℝ n}
    (hρ : ρ ∈ _root_.ProperCone.nonnegOrthant n) :
    0 < orthantVolume ρ ↔ ∀ j, 0 < ρ.ofLp j := by
  refine ⟨fun hpos j ↦ lt_of_le_of_ne (_root_.ProperCone.mem_nonnegOrthant_iff.mp hρ j)
    fun h0 ↦ ?_, fun hpos ↦ Finset.prod_pos fun j _ ↦ hpos j⟩
  rw [orthantVolume_apply] at hpos; linarith [Finset.prod_eq_zero (Finset.mem_univ j) h0.symm]

/-- Exact Lebesgue volume of the orthant order interval `[0, ρ]`:
`volume.real (coneInterval (nonnegOrthant n) ρ) = orthantVolume ρ` for `ρ ∈ nonnegOrthant n`. -/
theorem orthantVolume_eq_volume_coneInterval {n : Type*} [Fintype n]
    {ρ : EuclideanSpace ℝ n} (hρ : ρ ∈ _root_.ProperCone.nonnegOrthant n) :
    MeasureTheory.volume.real (coneInterval (_root_.ProperCone.nonnegOrthant n) ρ) =
      orthantVolume ρ := by
  have hpre : coneInterval (_root_.ProperCone.nonnegOrthant n) ρ =
      (@WithLp.ofLp 2 (n → ℝ)) ⁻¹' (Set.univ.pi fun j : n ↦ Set.Icc (0 : ℝ) (ρ.ofLp j)) := by
    ext x
    simp only [mem_coneInterval_iff, _root_.ProperCone.mem_nonnegOrthant_iff,
      coneLe_nonnegOrthant_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    exact ⟨fun ⟨h₁, h₂⟩ j ↦ ⟨h₁ j, h₂ j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [MeasureTheory.measureReal_def, hpre,
    (PiLp.volume_preserving_ofLp n).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg
      (fun j _ ↦ _root_.ProperCone.mem_nonnegOrthant_iff.mp hρ j),
    ← orthantVolume_apply, ENNReal.toReal_ofReal (orthantVolume_nonneg hρ)]

private lemma volume_real_pos_of_ball_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasureTheory.MeasureSpace E] [ProperSpace E]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    {S : Set E} {c : E} {r R : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ S) (hclosed : S ⊆ Metric.closedBall 0 R) :
    0 < MeasureTheory.volume.real S := by
  have hpos : 0 < MeasureTheory.volume S :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr hr))
      (MeasureTheory.measure_mono hball)
  have hlt : MeasureTheory.volume S < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hclosed) MeasureTheory.measure_closedBall_lt_top
  rw [MeasureTheory.measureReal_def]; exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Unit Jordan apex `e₀ = (1, 0)` of the Lorentz light cone $\Lambda_d^1$. -/
@[expose] def lorentzUnitApex (d : ℕ) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))

lemma lorentzUnitApex_def (d : ℕ) :
    lorentzUnitApex d = WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) := rfl

@[simp, grind =] lemma lorentzUnitApex_fst (d : ℕ) : (lorentzUnitApex d).fst = 1 := rfl

@[simp, grind =] lemma lorentzUnitApex_snd (d : ℕ) : (lorentzUnitApex d).snd = 0 := rfl

/-- The unit apex `lorentzUnitApex d` belongs to `secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem lorentzUnitApex_mem_secondOrderCone (d : ℕ) :
    lorentzUnitApex d ∈ _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  rw [_root_.ProperCone.mem_secondOrderCone_iff, lorentzUnitApex_snd, lorentzUnitApex_fst,
    norm_zero]
  exact zero_le_one

/-- Canonical unit order-interval volume $\alpha_d = \mathrm{vol}([0, e_0]_{\Lambda_d^1})$ of the
Lorentz light cone $\Lambda_d^1$. -/
@[expose] noncomputable def lorentzUnitVolume (d : ℕ) : ℝ :=
  MeasureTheory.volume.real
    (coneInterval (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)))
      (lorentzUnitApex d))

lemma lorentzUnitVolume_def (d : ℕ) :
    lorentzUnitVolume d =
      MeasureTheory.volume.real
        (coneInterval (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)))
          (lorentzUnitApex d)) := rfl

/-- The canonical unit Lorentz order-interval volume $\alpha_d$ is strictly positive. -/
theorem lorentzUnitVolume_pos (d : ℕ) : 0 < lorentzUnitVolume d := by
  let c : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 ((1 / 2 : ℝ), 0)
  refine volume_real_pos_of_ball_subset_closedBall (c := c) (r := 1 / 4) (R := 2) (by norm_num)
    (fun z hz ↦ ?_) (fun z ⟨hz, hle⟩ ↦ ?_)
  · have hdist : ‖z - c‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsq : ‖z - c‖ ^ 2 = ‖z.fst - 1 / 2‖ ^ 2 + ‖z.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [c]
    have hfst_abs : |z.fst - 1 / 2| < 1 / 4 := by
      rw [← Real.norm_eq_abs]
      nlinarith [norm_nonneg (z - c), norm_nonneg (z.fst - 1 / 2), norm_nonneg z.snd]
    have hsnd_lt : ‖z.snd‖ < 1 / 4 := by
      nlinarith [norm_nonneg (z - c), norm_nonneg (z.fst - 1 / 2), norm_nonneg z.snd]
    have hfst_bounds := abs_lt.mp hfst_abs
    refine ⟨_root_.ProperCone.mem_secondOrderCone_iff.mpr (by linarith),
      coneLe_secondOrderCone_iff.mpr ?_⟩
    rw [lorentzUnitApex_snd, lorentzUnitApex_fst, zero_sub, norm_neg]; linarith
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hz1 : ‖z.snd‖ ≤ z.fst := _root_.ProperCone.mem_secondOrderCone_iff.mp hz
    have hz2 : ‖z.snd‖ ≤ 1 - z.fst := by
      have h := coneLe_secondOrderCone_iff.mp hle
      rwa [lorentzUnitApex_snd, lorentzUnitApex_fst, zero_sub, norm_neg] at h
    have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
    rw [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [norm_nonneg z, norm_nonneg z.snd]

/-- Canonical Euclidean interval volume
$\mathtt{v}(\rho) = \alpha_d (t^2 - \|x\|^2)^{(d+1)/2}$ on $\Lambda_d^1$. -/
@[expose] noncomputable def lorentzVolume {d : ℕ}
    (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ :=
  lorentzUnitVolume d * (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ (((d : ℝ) + 1) / 2)

lemma lorentzVolume_def (d : ℕ) :
    lorentzVolume (d := d) =
      fun ρ ↦ lorentzUnitVolume d * (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ (((d : ℝ) + 1) / 2) := rfl

@[simp, grind =] lemma lorentzVolume_apply {d : ℕ}
    (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    lorentzVolume ρ = lorentzUnitVolume d * (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ (((d : ℝ) + 1) / 2) := rfl

/-- Unit Jordan apex $I_n$ of the positive semidefinite cone $\mathbb{S}_+^n$. -/
@[expose] def psdUnitApex (n : Type*) [DecidableEq n] : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one

lemma psdUnitApex_def (n : Type*) [DecidableEq n] :
    psdUnitApex n = Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one := rfl

@[simp, grind =] lemma psdUnitApex_toMatrix (n : Type*) [DecidableEq n] :
    (psdUnitApex n).toMatrix = 1 := rfl

/-- The unit apex `psdUnitApex n` belongs to `ProperCone.psdCone n`. -/
theorem psdUnitApex_mem_psdCone (n : Type*) [Fintype n] [DecidableEq n] :
    psdUnitApex n ∈ _root_.ProperCone.psdCone n := by
  rw [_root_.ProperCone.mem_psdCone_iff, psdUnitApex_toMatrix]; exact Matrix.PosSemidef.one

/-- Canonical unit Frobenius Haar-Lebesgue order-interval volume
$\beta_n = \mathrm{vol}_F([0, I_n]_{\mathbb{S}_+^n})$ of the positive semidefinite cone
$\mathbb{S}_+^n$. -/
noncomputable def psdUnitVolume (n : Type*) [Fintype n] [DecidableEq n] : ℝ :=
  let _ : MeasurableSpace (Matrix.SymmFrobenius n) := borel (Matrix.SymmFrobenius n)
  have _ : BorelSpace (Matrix.SymmFrobenius n) := ⟨rfl⟩
  MeasureTheory.volume.real (coneInterval (_root_.ProperCone.psdCone n) (psdUnitApex n))

/-- Compatibility of `psdUnitVolume n` with any `BorelSpace` measurable structure on
`Matrix.SymmFrobenius n`. -/
theorem psdUnitVolume_eq_volume_coneInterval (n : Type*) [Fintype n] [DecidableEq n]
    [m : MeasurableSpace (Matrix.SymmFrobenius n)] [hB : BorelSpace (Matrix.SymmFrobenius n)] :
    psdUnitVolume n =
      MeasureTheory.volume.real (coneInterval (_root_.ProperCone.psdCone n) (psdUnitApex n)) := by
  cases hB.measurable_eq
  rfl

/-- The canonical unit PSD order-interval volume $\beta_n$ is strictly positive for every finite
index type `n`. -/
theorem psdUnitVolume_pos (n : Type*) [Fintype n] [DecidableEq n] : 0 < psdUnitVolume n := by
  let _ : MeasurableSpace (Matrix.SymmFrobenius n) := borel (Matrix.SymmFrobenius n)
  have _ : BorelSpace (Matrix.SymmFrobenius n) := ⟨rfl⟩
  change 0 < MeasureTheory.volume.real
    (coneInterval (_root_.ProperCone.psdCone n) (psdUnitApex n))
  let c : Matrix.SymmFrobenius n := (1 / 2 : ℝ) • psdUnitApex n
  refine volume_real_pos_of_ball_subset_closedBall (c := c) (r := 1 / 4)
    (R := ‖psdUnitApex n‖) (by norm_num) (fun X hX ↦ ?_) (fun X hX_int ↦ ?_)
  · have hnorm_Y : ‖X - c‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hX
    have houter_c : ∀ v : EuclideanSpace ℝ n,
        inner ℝ (Matrix.SymmFrobenius.outerSelf v) c = (1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
      rw [show c = (1 / 2 : ℝ) • psdUnitApex n from rfl, inner_smul_right,
        Matrix.SymmFrobenius.inner_outerSelf_left, psdUnitApex_toMatrix, Matrix.one_mulVec,
        EuclideanSpace.norm_sq_eq, dotProduct]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
    have hbound : ∀ v : EuclideanSpace ℝ n,
        |inner ℝ (Matrix.SymmFrobenius.outerSelf v) (X - c)| ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
      calc |inner ℝ (Matrix.SymmFrobenius.outerSelf v) (X - c)|
          ≤ ‖Matrix.SymmFrobenius.outerSelf v‖ * ‖X - c‖ := abs_real_inner_le_norm _ _
        _ = ‖v‖ ^ 2 * ‖X - c‖ := by rw [Matrix.SymmFrobenius.norm_outerSelf]
        _ ≤ ‖v‖ ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hnorm_Y.le (sq_nonneg _)
        _ = (1 / 4 : ℝ) * ‖v‖ ^ 2 := mul_comm _ _
    rw [mem_coneInterval_iff]
    refine ⟨?_, ?_⟩
    · rw [_root_.ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
      intro v
      have hv := (abs_le.mp (hbound v)).1
      rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
        show X = c + (X - c) by abel, inner_add_right, houter_c]
      nlinarith [sq_nonneg ‖v‖]
    · rw [coneLe_iff, _root_.ProperCone.mem_psdCone_iff,
        Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
      intro v
      have hv := (abs_le.mp (hbound v)).2
      rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
        show psdUnitApex n - X = c - (X - c) by dsimp [c]; module, inner_sub_right, houter_c]
      nlinarith [sq_nonneg ‖v‖]
  · obtain ⟨hX, hle⟩ := mem_coneInterval_iff.mp hX_int
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr : 0 ≤ (X.toMatrix * (psdUnitApex n - X).toMatrix).trace :=
      Matrix.PosSemidef.trace_mul_nonneg (_root_.ProperCone.mem_psdCone_iff.mp hX)
        (_root_.ProperCone.mem_psdCone_iff.mp hle)
    have hsq : ‖X‖ ^ 2 ≤ inner ℝ (psdUnitApex n) X := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.inner_eq_trace_mul,
        psdUnitApex_toMatrix, Matrix.one_mul]
      rw [map_sub, psdUnitApex_toMatrix, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at htr
      linarith
    nlinarith [real_inner_le_norm (psdUnitApex n) X, norm_nonneg X, norm_nonneg (psdUnitApex n)]

/-- Canonical Euclidean interval volume
$\mathtt{v}(\rho) = \beta_n (\det \rho)^{(|n|+1)/2}$ on $\mathbb{S}_+^n$. -/
@[expose] noncomputable def psdVolume {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix.SymmFrobenius n) : ℝ :=
  psdUnitVolume n * (ρ.toMatrix.det) ^ (((Fintype.card n : ℝ) + 1) / 2)

lemma psdVolume_def (n : Type*) [Fintype n] [DecidableEq n] :
    psdVolume (n := n) =
      fun ρ ↦ psdUnitVolume n * (ρ.toMatrix.det) ^ (((Fintype.card n : ℝ) + 1) / 2) := rfl

@[simp, grind =] lemma psdVolume_apply {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix.SymmFrobenius n) :
    psdVolume ρ = psdUnitVolume n * (ρ.toMatrix.det) ^ (((Fintype.card n : ℝ) + 1) / 2) := rfl

/-- Spectral product formula for `psdVolume`:
`psdVolume ρ = psdUnitVolume n * (∏ j, λ_j) ^ ((|n| + 1) / 2)`. -/
theorem psdVolume_eq_prod_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix.SymmFrobenius n) :
    psdVolume ρ =
      psdUnitVolume n *
        (∏ j : n, ρ.isHermitian_toMatrix.eigenvalues j) ^ (((Fintype.card n : ℝ) + 1) / 2) := by
  rw [psdVolume_apply, ρ.isHermitian_toMatrix.det_eq_prod_eigenvalues]; simp

end DiscreteAndVolumes

/-! ### Explicit volume characteristic sequences and low-dimensional derivations -/

section VolumeCharacteristic

/-- Volume characteristic sequence $\gamma_m(\mathbb{R}_+^d) = m^{-d}$ of $\mathbb{R}_+^d$. -/
@[expose] noncomputable def volumeCharOrthant (d m : ℕ) : ℝ := (m : ℝ)⁻¹ ^ d

lemma volumeCharOrthant_def (d : ℕ) : volumeCharOrthant d = fun m : ℕ ↦ (m : ℝ)⁻¹ ^ d := rfl

@[simp, grind =] lemma volumeCharOrthant_apply (d m : ℕ) :
    volumeCharOrthant d m = (m : ℝ)⁻¹ ^ d := rfl

/-- General-dimension volume characteristic sequence
$$\gamma_m(\Lambda_d^1) = \frac{d!}{m \prod_{k=1}^d \left(\frac{d+1}{2}(m-1) + k\right)}$$
of the $(d+1)$-dimensional Lorentz light cone $\Lambda_d^1$. -/
@[expose] noncomputable def volumeCharLorentz (d m : ℕ) : ℝ :=
  (d.factorial : ℝ) /
    ((m : ℝ) * ∏ k ∈ Finset.Icc 1 d, (((d : ℝ) + 1) / 2 * ((m : ℝ) - 1) + (k : ℝ)))

lemma volumeCharLorentz_def (d : ℕ) :
    volumeCharLorentz d = fun m : ℕ ↦
      (d.factorial : ℝ) /
        ((m : ℝ) * ∏ k ∈ Finset.Icc 1 d, (((d : ℝ) + 1) / 2 * ((m : ℝ) - 1) + (k : ℝ))) := rfl

@[simp, grind =] lemma volumeCharLorentz_apply (d m : ℕ) :
    volumeCharLorentz d m =
      (d.factorial : ℝ) /
        ((m : ℝ) * ∏ k ∈ Finset.Icc 1 d, (((d : ℝ) + 1) / 2 * ((m : ℝ) - 1) + (k : ℝ))) := rfl

/-- The $(1+1)$ Lorentz cone $\Lambda_1^1$ and $\mathbb{R}_+^2$ share the same sequence. -/
theorem volumeCharLorentz_one_eq_volumeCharOrthant_two :
    volumeCharLorentz 1 = volumeCharOrthant 2 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [volumeCharLorentz_apply, volumeCharOrthant_apply, Nat.factorial_one, Nat.cast_one,
      Finset.Icc_self, Finset.prod_singleton, Nat.cast_one]
    have hlin : (1 + 1 : ℝ) / 2 * ((m : ℝ) - 1) + 1 = (m : ℝ) := by ring
    rw [hlin, ← sq, one_div, inv_pow]

/-- Explicit rational formula for `volumeCharLorentz 2`:
$\gamma_m(\Lambda_2^1) = \frac{24}{(3m - 1)(3m)(3m + 1)}$. -/
theorem volumeCharLorentz_two_eq (m : ℕ) :
    volumeCharLorentz 2 m =
      24 / ((3 * (m : ℝ) - 1) * (3 * (m : ℝ)) * (3 * (m : ℝ) + 1)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hprod : ∏ k ∈ Finset.Icc (1 : ℕ) 2,
        ((((2 : ℕ) : ℝ) + 1) / 2 * ((m : ℝ) - 1) + (k : ℝ)) =
        ((3 * (m : ℝ) - 1) / 2) * ((3 * (m : ℝ) + 1) / 2) := by
      rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.prod_pair (by decide)]
      push_cast; ring
    rw [volumeCharLorentz_apply, hprod]
    have h3m1 : 3 * (m : ℝ) - 1 ≠ 0 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      linarith
    have h3m2 : 3 * (m : ℝ) + 1 ≠ 0 := by positivity
    norm_num [Nat.factorial]
    field_simp [hm_ne, h3m1, h3m2]; ring

/-- General-dimension volume characteristic sequence
$$\gamma_m(\mathbb{S}_+^d) = \prod_{j=0}^{d-1}
  \frac{\Gamma\bigl(\frac{d+1}{2} m - \frac{j}{2}\bigr)\,\Gamma\bigl(d + 1 - \frac{j}{2}\bigr)}
       {\Gamma\bigl(\frac{d+1}{2} - \frac{j}{2}\bigr)\,
        \Gamma\bigl(\frac{d+1}{2}(m+1) - \frac{j}{2}\bigr)}$$
of the $d \times d$ positive semidefinite cone $\mathbb{S}_+^d$. -/
@[expose] noncomputable def volumeCharPsd (d m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d,
    (Real.Gamma (((d : ℝ) + 1) / 2 * (m : ℝ) - (j : ℝ) / 2) *
      Real.Gamma ((d : ℝ) + 1 - (j : ℝ) / 2)) /
    (Real.Gamma (((d : ℝ) + 1) / 2 - (j : ℝ) / 2) *
      Real.Gamma (((d : ℝ) + 1) / 2 * ((m : ℝ) + 1) - (j : ℝ) / 2))

lemma volumeCharPsd_def (d : ℕ) :
    volumeCharPsd d = fun m : ℕ ↦
      ∏ j ∈ Finset.range d,
        (Real.Gamma (((d : ℝ) + 1) / 2 * (m : ℝ) - (j : ℝ) / 2) *
          Real.Gamma ((d : ℝ) + 1 - (j : ℝ) / 2)) /
        (Real.Gamma (((d : ℝ) + 1) / 2 - (j : ℝ) / 2) *
          Real.Gamma (((d : ℝ) + 1) / 2 * ((m : ℝ) + 1) - (j : ℝ) / 2)) := rfl

@[simp, grind =] lemma volumeCharPsd_apply (d m : ℕ) :
    volumeCharPsd d m =
      ∏ j ∈ Finset.range d,
        (Real.Gamma (((d : ℝ) + 1) / 2 * (m : ℝ) - (j : ℝ) / 2) *
          Real.Gamma ((d : ℝ) + 1 - (j : ℝ) / 2)) /
        (Real.Gamma (((d : ℝ) + 1) / 2 - (j : ℝ) / 2) *
          Real.Gamma (((d : ℝ) + 1) / 2 * ((m : ℝ) + 1) - (j : ℝ) / 2)) := rfl

/-- In dimension `d = 2`, `volumeCharPsd 2 m` equals `volumeCharLorentz 2 m` for all `m ≥ 1`. -/
theorem volumeCharPsd_two_eq {m : ℕ} (hm : 1 ≤ m) :
    volumeCharPsd 2 m = volumeCharLorentz 2 m := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h0 : 0 < (3 : ℝ) / 2 * (m : ℝ) - 1 / 2 := by linarith
  have h1 : 0 < (3 : ℝ) / 2 * (m : ℝ) := by linarith
  have h2 : 0 < (3 : ℝ) / 2 * (m : ℝ) + 1 / 2 := by linarith
  have h32 : 0 < (3 : ℝ) / 2 := by norm_num
  have hG0 : Real.Gamma ((3 : ℝ) / 2 * (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hGm : Real.Gamma ((3 : ℝ) / 2 * (m : ℝ) - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos h0).ne'
  have hG32 : Real.Gamma ((3 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos h32).ne'
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 : ℝ) / 2 * Real.Gamma ((3 : ℝ) / 2) := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one h32.ne']
  rw [volumeCharPsd_apply, Finset.prod_range_succ, Finset.prod_range_one, volumeCharLorentz_two_eq]
  norm_num [Real.Gamma_one]
  rw [show (3 : ℝ) / 2 * ((m : ℝ) + 1) - 1 / 2 = (3 : ℝ) / 2 * (m : ℝ) + 1 by ring,
    Real.Gamma_add_one h1.ne',
    show (3 : ℝ) / 2 * ((m : ℝ) + 1) = ((3 : ℝ) / 2 * (m : ℝ) + 1 / 2) + 1 by ring,
    Real.Gamma_add_one h2.ne',
    show (3 : ℝ) / 2 * (m : ℝ) + 1 / 2 = ((3 : ℝ) / 2 * (m : ℝ) - 1 / 2) + 1 by ring,
    Real.Gamma_add_one h0.ne',
    show (3 : ℝ) / 2 * (m : ℝ) - 1 / 2 + 1 = (3 : ℝ) / 2 * (m : ℝ) + 1 / 2 by ring,
    hG52]
  have hGm' : Real.Gamma ((3 * (m : ℝ) - 1) / 2) ≠ 0 := by convert hGm using 2; ring
  have h3m : 3 * (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hG0, hGm, hGm', hG32, h0.ne', h1.ne', h2.ne', h3m]
  norm_num

/-- One-dimensional volume characteristic identity on $\mathbb{R}_+$:
for `0 < x` and `1 ≤ m`, `(x ^ m)⁻¹ * ∫ y in Set.Icc 0 x, y ^ (m - 1) = (m : ℝ)⁻¹`. -/
theorem volumeCharacteristic_real_nonneg {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    (x ^ m)⁻¹ * ∫ y in Set.Icc (0 : ℝ) x, y ^ (m - 1) = (m : ℝ)⁻¹ := by
  have hint : ∫ y in Set.Icc (0 : ℝ) x, y ^ (m - 1) = x ^ m / (m : ℝ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.le,
      integral_pow, Nat.sub_add_cancel hm, zero_pow (Nat.one_le_iff_ne_zero.mp hm), sub_zero]
    simp [Nat.cast_sub hm]
  rw [hint, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_pos hx m).ne', one_mul]

/-- **Volume characteristic theorem for nonnegative orthants $\mathbb{R}_+^n$**:
for every finite index type `n`, `ProperCone.nonnegOrthant n` with Lebesgue measure and
`orthantVolume` has volume characteristic sequence `volumeCharOrthant (Fintype.card n)`. -/
theorem hasVolumeCharacteristic_nonnegOrthant (n : Type*) [Fintype n] :
    HasVolumeCharacteristic (_root_.ProperCone.nonnegOrthant n) MeasureTheory.volume
      orthantVolume (volumeCharOrthant (Fintype.card n)) := by
  refine ⟨⟨WithLp.toLp 2 (fun _ : n ↦ 1),
      _root_.ProperCone.mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one,
      by simp [orthantVolume_apply]⟩,
    fun ρ hρ ↦ (orthantVolume_eq_volume_coneInterval hρ).symm, ?_⟩
  intro ξ hξ hvol m hm
  have hpos : ∀ j : n, 0 < ξ.ofLp j := (orthantVolume_pos_iff hξ).mp hvol
  let s : n → Set ℝ := fun j ↦ Set.Icc (0 : ℝ) (ξ.ofLp j)
  have hpre : coneInterval (_root_.ProperCone.nonnegOrthant n) ξ =
      (@WithLp.ofLp 2 (n → ℝ)) ⁻¹' (Set.univ.pi s) := by
    ext x
    simp only [mem_coneInterval_iff, _root_.ProperCone.mem_nonnegOrthant_iff,
      coneLe_nonnegOrthant_iff, Set.mem_preimage, Set.mem_univ_pi, s, Set.mem_Icc]
    exact ⟨fun ⟨h₁, h₂⟩ j ↦ ⟨h₁ j, h₂ j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hmeas_s : ∀ j, MeasurableSet (s j) := fun _ ↦ measurableSet_Icc
  have hint_eq : ∫ ρ in coneInterval (_root_.ProperCone.nonnegOrthant n) ξ,
      orthantVolume ρ ^ (m - 1) = ∏ j : n, ∫ y in s j, y ^ (m - 1) := by
    rw [hpre]
    have hcomp := (PiLp.volume_preserving_ofLp n).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (n → ℝ)).symm.measurableEmbedding
      (fun x : n → ℝ ↦ (∏ j : n, x j) ^ (m - 1)) (Set.univ.pi s)
    change ∫ ρ in (@WithLp.ofLp 2 (n → ℝ)) ⁻¹' (Set.univ.pi s),
      (fun x : n → ℝ ↦ (∏ j : n, x j) ^ (m - 1)) (WithLp.ofLp ρ) = _
    rw [hcomp, ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi hmeas_s)]
    have hind : (Set.univ.pi s).indicator (fun x : n → ℝ ↦ (∏ j : n, x j) ^ (m - 1)) =
        fun x : n → ℝ ↦ ∏ j : n, (s j).indicator (fun y : ℝ ↦ y ^ (m - 1)) (x j) := by
      ext x; by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦
          (Set.indicator_of_mem (hx j (Set.mem_univ j)) _).symm
      · rw [Set.indicator_of_notMem hx]
        obtain ⟨j₀, hj₀⟩ := by simpa [Set.mem_univ_pi] using hx
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
    rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_congr rfl fun j _ ↦ MeasureTheory.integral_indicator (hmeas_s j)
  rw [hint_eq, orthantVolume_apply, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  simpa [volumeCharOrthant_apply] using
    Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) ↦
      volumeCharacteristic_real_nonneg (hpos j) hm

/-! ### Volume characteristic of the $(1+1)$ Lorentz light cone $\Lambda_1^1$ -/

private def lorentzOneLinear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 0 - v 1, v 0 + v 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private lemma det_lorentzOneLinear : LinearMap.det lorentzOneLinear = 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [lorentzOneLinear]; norm_num

private noncomputable def lorentzOneCoordEquiv :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) ≃ᵐ (Fin 2 → ℝ) :=
  ((MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)))).trans
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm

private noncomputable def lorentzOneToOrthant :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
  fun ρ ↦ WithLp.toLp 2 (lorentzOneLinear (lorentzOneCoordEquiv ρ))

private lemma measurable_lorentzOneToOrthant : Measurable lorentzOneToOrthant :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
    (lorentzOneLinear.continuous_of_finiteDimensional.measurable.comp
      lorentzOneCoordEquiv.measurable)

private lemma map_lorentzOneToOrthant_volume :
    MeasureTheory.Measure.map lorentzOneToOrthant MeasureTheory.volume =
      ENNReal.ofReal (1 / 2) • MeasureTheory.volume := by
  have hdet : LinearMap.det lorentzOneLinear ≠ 0 := by rw [det_lorentzOneLinear]; norm_num
  have hlin : Measurable lorentzOneLinear :=
    lorentzOneLinear.continuous_of_finiteDimensional.measurable
  have htoLp : Measurable (@WithLp.toLp 2 (Fin 2 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  have hcoord : MeasureTheory.MeasurePreserving lorentzOneCoordEquiv
      MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.comp <|
      ((MeasureTheory.MeasurePreserving.id
          (MeasureTheory.volume : MeasureTheory.Measure ℝ)).prod
        ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)))).comp
        (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (EuclideanSpace ℝ (Fin 1)))
  calc MeasureTheory.Measure.map lorentzOneToOrthant MeasureTheory.volume
      = MeasureTheory.Measure.map (@WithLp.toLp 2 (Fin 2 → ℝ))
          (MeasureTheory.Measure.map lorentzOneLinear
            (MeasureTheory.Measure.map lorentzOneCoordEquiv MeasureTheory.volume)) := by
          rw [MeasureTheory.Measure.map_map hlin lorentzOneCoordEquiv.measurable,
            MeasureTheory.Measure.map_map htoLp (hlin.comp lorentzOneCoordEquiv.measurable)]; rfl
    _ = ENNReal.ofReal (1 / 2) • MeasureTheory.volume := by
          rw [hcoord.map_eq,
            MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar MeasureTheory.volume hdet,
            det_lorentzOneLinear, MeasureTheory.Measure.map_smul _ htoLp.aemeasurable,
            (PiLp.volume_preserving_toLp (Fin 2)).map_eq]; norm_num

private lemma lorentzOneToOrthant_mem_nonnegOrthant_iff
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))} :
    lorentzOneToOrthant ρ ∈ _root_.ProperCone.nonnegOrthant (Fin 2) ↔
      ρ ∈ _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1)) := by
  rw [_root_.ProperCone.mem_nonnegOrthant_iff, _root_.ProperCone.mem_secondOrderCone_iff,
    Fin.forall_fin_two, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  change (0 ≤ ρ.fst - ρ.snd.ofLp 0 ∧ 0 ≤ ρ.fst + ρ.snd.ofLp 0) ↔ _
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma lorentzOneToOrthant_coneInterval_preimage
    (ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :
    lorentzOneToOrthant ⁻¹'
        (coneInterval (_root_.ProperCone.nonnegOrthant (Fin 2)) (lorentzOneToOrthant ξ)) =
      coneInterval (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))) ξ := by
  ext ρ
  simp only [Set.mem_preimage, mem_coneInterval_iff, lorentzOneToOrthant_mem_nonnegOrthant_iff,
    coneLe_nonnegOrthant_iff, coneLe_secondOrderCone_iff, Fin.forall_fin_two,
    EuclideanSpace.norm_eq, Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  change (ρ ∈ _root_.ProperCone.secondOrderCone _ ∧
      ρ.fst - ρ.snd.ofLp 0 ≤ ξ.fst - ξ.snd.ofLp 0 ∧
      ρ.fst + ρ.snd.ofLp 0 ≤ ξ.fst + ξ.snd.ofLp 0) ↔ _
  constructor <;> rintro ⟨hρ, h1, h2⟩ <;> exact ⟨hρ, by linarith, by linarith⟩

private lemma lorentzOneUnit_eq_one_one :
    lorentzOneToOrthant (lorentzUnitApex 1) = !₂[1, 1] := by
  have hcoord : lorentzOneCoordEquiv (lorentzUnitApex 1) = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  ext i; fin_cases i <;> simp [lorentzOneToOrthant, hcoord, lorentzOneLinear]

/-- Exact evaluation $\alpha_1 = 1 / 2$ of `lorentzUnitVolume 1`. -/
theorem lorentzUnitVolume_one : lorentzUnitVolume 1 = 1 / 2 := by
  let S := coneInterval (_root_.ProperCone.nonnegOrthant (Fin 2))
    (lorentzOneToOrthant (lorentzUnitApex 1))
  have hmap : MeasureTheory.volume (lorentzOneToOrthant ⁻¹' S) =
      ENNReal.ofReal (1 / 2) * MeasureTheory.volume S := by
    rw [← MeasureTheory.Measure.map_apply measurable_lorentzOneToOrthant
      (isClosed_coneInterval _ _).measurableSet, map_lorentzOneToOrthant_volume]; rfl
  rw [lorentzUnitVolume_def, ← lorentzOneToOrthant_coneInterval_preimage (lorentzUnitApex 1),
    MeasureTheory.measureReal_def, hmap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ← MeasureTheory.measureReal_def,
    orthantVolume_eq_volume_coneInterval
      (lorentzOneToOrthant_mem_nonnegOrthant_iff.mpr (lorentzUnitApex_mem_secondOrderCone 1)),
    lorentzOneUnit_eq_one_one, orthantVolume_apply, Fin.prod_univ_two]
  norm_num

/-- Simplified formula `lorentzVolume ρ = (1 / 2) * (ρ.fst ^ 2 - ρ.snd.ofLp 0 ^ 2)` in `d = 1`. -/
theorem lorentzVolume_one_apply (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :
    lorentzVolume ρ = (1 / 2 : ℝ) * (ρ.fst ^ 2 - ρ.snd.ofLp 0 ^ 2) := by
  rw [lorentzVolume_apply, lorentzUnitVolume_one,
    show (((1 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma lorentzVolume_one_eq_half_orthantVolume
    (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :
    lorentzVolume ρ = (1 / 2 : ℝ) * orthantVolume (lorentzOneToOrthant ρ) := by
  rw [lorentzVolume_one_apply, orthantVolume_apply, Fin.prod_univ_two]
  change (1 / 2 : ℝ) * (ρ.fst ^ 2 - ρ.snd.ofLp 0 ^ 2) =
    (1 / 2 : ℝ) * ((ρ.fst - ρ.snd.ofLp 0) * (ρ.fst + ρ.snd.ofLp 0)); ring

/-- Exact Lebesgue volume of the $(1+1)$ Lorentz light-cone order interval `[0, ρ]`:
`volume.real (coneInterval (secondOrderCone _) ρ) = lorentzVolume ρ`
for `ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 1))`. -/
theorem lorentzVolume_one_eq_volume_coneInterval
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))}
    (hρ : ρ ∈ _root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))) :
    MeasureTheory.volume.real
        (coneInterval (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))) ρ) =
      lorentzVolume ρ := by
  let S := coneInterval (_root_.ProperCone.nonnegOrthant (Fin 2)) (lorentzOneToOrthant ρ)
  have hmap : MeasureTheory.volume (lorentzOneToOrthant ⁻¹' S) =
      ENNReal.ofReal (1 / 2) * MeasureTheory.volume S := by
    rw [← MeasureTheory.Measure.map_apply measurable_lorentzOneToOrthant
      (isClosed_coneInterval _ _).measurableSet, map_lorentzOneToOrthant_volume]; rfl
  rw [← lorentzOneToOrthant_coneInterval_preimage ρ, MeasureTheory.measureReal_def, hmap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← MeasureTheory.measureReal_def,
    orthantVolume_eq_volume_coneInterval (lorentzOneToOrthant_mem_nonnegOrthant_iff.mpr hρ),
    lorentzVolume_one_eq_half_orthantVolume]

/-- **Volume characteristic theorem for the $(1+1)$ Lorentz light cone $\Lambda_1^1$**:
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))` with Lebesgue measure and
`lorentzVolume` has volume characteristic sequence `volumeCharLorentz 1`. -/
theorem hasVolumeCharacteristic_secondOrderCone_one :
    HasVolumeCharacteristic (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1)))
      MeasureTheory.volume lorentzVolume (volumeCharLorentz 1) := by
  refine ⟨⟨lorentzUnitApex 1, lorentzUnitApex_mem_secondOrderCone 1, by
      rw [lorentzVolume_one_apply]; norm_num⟩,
    fun ρ hρ ↦ (lorentzVolume_one_eq_volume_coneInterval hρ).symm, ?_⟩
  intro ξ hξ hvol m hm
  let ξ' := lorentzOneToOrthant ξ
  have hξ' : ξ' ∈ _root_.ProperCone.nonnegOrthant (Fin 2) :=
    lorentzOneToOrthant_mem_nonnegOrthant_iff.mpr hξ
  have hvol' : 0 < orthantVolume ξ' := by
    rw [lorentzVolume_one_eq_half_orthantVolume] at hvol; linarith
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ orthantVolume y ^ (m - 1)) := by
    simp only [orthantVolume_apply]; fun_prop
  have hint_change :
      ∫ ρ in coneInterval (_root_.ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))) ξ,
        lorentzVolume ρ ^ (m - 1) =
        ((1 / 2 : ℝ) ^ (m - 1)) * ((1 / 2 : ℝ) *
          ∫ y in coneInterval (_root_.ProperCone.nonnegOrthant (Fin 2)) ξ',
            orthantVolume y ^ (m - 1)) := by
    simp_rw [lorentzVolume_one_eq_half_orthantVolume, mul_pow]
    rw [MeasureTheory.integral_const_mul, ← lorentzOneToOrthant_coneInterval_preimage ξ,
      ← MeasureTheory.setIntegral_map (isClosed_coneInterval _ _).measurableSet
        hcont.aestronglyMeasurable measurable_lorentzOneToOrthant.aemeasurable,
      map_lorentzOneToOrthant_volume, MeasureTheory.Measure.restrict_smul,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul]
  rw [hint_change, lorentzVolume_one_eq_half_orthantVolume, mul_pow, mul_inv]
  have hpow : (((1 / 2 : ℝ) ^ m)⁻¹) * ((1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ)) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hm]; exact inv_mul_cancel₀ (by positivity)
  have horth := (hasVolumeCharacteristic_nonnegOrthant (Fin 2)).2.2 ξ' hξ' hvol' m hm
  rw [Fintype.card_fin] at horth
  rw [show ((1 / 2 : ℝ) ^ m)⁻¹ * (orthantVolume ξ' ^ m)⁻¹ *
      ((1 / 2 : ℝ) ^ (m - 1) * ((1 / 2 : ℝ) *
        ∫ y in coneInterval (_root_.ProperCone.nonnegOrthant (Fin 2)) ξ',
          orthantVolume y ^ (m - 1))) =
      (((1 / 2 : ℝ) ^ m)⁻¹ * ((1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ))) *
        ((orthantVolume ξ' ^ m)⁻¹ *
          ∫ y in coneInterval (_root_.ProperCone.nonnegOrthant (Fin 2)) ξ',
            orthantVolume y ^ (m - 1)) by ring,
    hpow, one_mul, horth, ← volumeCharLorentz_one_eq_volumeCharOrthant_two]

end VolumeCharacteristic

/-! ### Non-vacuity and non-tautology checks on `Fin 2` -/

example :
    ConeLe (_root_.ProperCone.nonnegOrthant (Fin 2))
      (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[2, 3] ∧
    ¬ ConeLe (_root_.ProperCone.nonnegOrthant (Fin 2))
      (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 3] := by
  rw [coneLe_nonnegOrthant_iff, coneLe_nonnegOrthant_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  norm_num

example :
    TendstoConeInfty (_root_.ProperCone.nonnegOrthant (Fin 2)) (fun ρ ↦ (1 + ρ.ofLp 0)⁻¹) 0 := by
  rw [tendstoConeInfty_nonnegOrthant_iff]; intro ε hε
  refine ⟨ε⁻¹, fun ρ hρ hM ↦ ?_⟩
  have hpos : 0 < 1 + ρ.ofLp 0 := by linarith [_root_.ProperCone.mem_nonnegOrthant_iff.mp hρ 0]
  rw [sub_zero, abs_of_pos (inv_pos.mpr hpos)]
  exact (inv_lt_comm₀ hpos hε).mpr (by linarith [hM 0])

example (α : ℝ) :
    ¬ TendstoConeInfty (_root_.ProperCone.nonnegOrthant (Fin 2)) (fun ρ ↦ ρ.ofLp 0) α := by
  rw [tendstoConeInfty_nonnegOrthant_iff]; push Not
  refine ⟨1, zero_lt_one, fun M ↦ ?_⟩
  let r : ℝ := max (max M 0) (|α| + 2)
  refine ⟨WithLp.toLp 2 fun _ ↦ r,
    _root_.ProperCone.mem_nonnegOrthant_iff.mpr fun _ ↦ (le_max_right M 0).trans (le_max_left _ _),
    fun _ ↦ (le_max_left M 0).trans (le_max_left _ _),
    (by linarith [le_max_right (max M 0) (|α| + 2), le_abs_self α] : 1 ≤ r - α).trans
      (le_abs_self (r - α))⟩

example :
    HasVolumeCharacteristic (_root_.ProperCone.nonnegOrthant (Fin 2)) MeasureTheory.volume
      orthantVolume (volumeCharOrthant 2) ∧
    ¬ HasVolumeCharacteristic (_root_.ProperCone.nonnegOrthant (Fin 2)) MeasureTheory.volume
      orthantVolume (fun _ ↦ 0) := by
  refine ⟨by simpa [Fintype.card_fin] using hasVolumeCharacteristic_nonnegOrthant (Fin 2),
    fun h ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hξ : ξ ∈ _root_.ProperCone.nonnegOrthant (Fin 2) := by
    rw [_root_.ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num [ξ]
  have hvol : 0 < orthantVolume ξ := by
    rw [orthantVolume_apply, Fin.prod_univ_two]; norm_num [ξ]
  have h0 := h.2.2 ξ hξ hvol 1 le_rfl
  have hpos := (hasVolumeCharacteristic_nonnegOrthant (Fin 2)).2.2 ξ hξ hvol 1 le_rfl
  rw [Fintype.card_fin] at hpos
  rw [hpos] at h0
  norm_num [volumeCharOrthant_apply] at h0

example :
    (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) ∈ orthantDiscreteSet (Fin 2) ∧
    (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ orthantDiscreteSet (Fin 2) := by
  refine ⟨fun j ↦ by fin_cases j <;> [exact ⟨1, by norm_num⟩; exact ⟨2, by norm_num⟩], fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := h 0
  have hk' : (k : ℝ) = 1 / 2 := by simpa using hk.symm
  have h2 : (2 * k : ℕ) = 1 := by exact_mod_cast (show ((2 * k : ℕ) : ℝ) = 1 by push_cast; linarith)
  omega

example :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]
    ∃ hu : LinearIndependent ℝ u,
      (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) ∈ sectorialCone u hu ∧
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∉ sectorialCone u hu := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, u, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  refine ⟨hu, ⟨![1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩, fun ⟨a, ha, hsum⟩ ↦ ?_⟩
  · ext j; fin_cases j <;> simp [Fin.sum_univ_two]; norm_num
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hsum
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hsum
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith [ha 0, ha 1]

example :
    WithLp.toLp 2 ((2 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      circularCone 2 (Real.pi / 4) ∧
    WithLp.toLp 2 ((1 : ℝ), (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))) ∉
      circularCone 2 (Real.pi / 4) := by
  have hnorm1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hnorm2 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  rw [mem_circularCone_iff, mem_circularCone_iff, Real.tan_pi_div_four]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, mul_one, hnorm1, hnorm2]; norm_num

end Optimization.Conic

end PaperLib
