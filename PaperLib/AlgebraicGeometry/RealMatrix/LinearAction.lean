module

public import PaperLib.AlgebraicGeometry.RealMatrix.Zariski
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real Matrix Compact Factors, Strong Irreducibility, and Direct-Sum Irreducibility

This module develops boundedness criteria for real matrices (entrywise, Frobenius, and `L∞`
operator norms), absence of compact algebraic factors for subgroups of `GL (Fin N) ℝ`, subspace
stabilizers, irreducible and strongly irreducible linear actions, direct-sum irreducibility, the
algebraic Borel-density transfer interface, and explicit `[Nontrivial]` separation witnesses.

## Main declarations

* `RealMatrix.isBounded_matrix_iff`, `RealMatrix.isBounded_matrix_iff_frobenius`,
  `RealMatrix.isBounded_matrix_iff_linftyOp`: equivalence of `Bornology.IsBounded` in
  `Matrix (Fin N) (Fin N) ℝ` with uniform entrywise, Frobenius, and `L∞` operator norm bounds.
* `RealMatrix.HasNoCompactFactors`,
  `RealMatrix.hasNoCompactFactors_zariskiClosure_image_of_isPolyGroupHom`: absence of nontrivial
  bounded polynomial homomorphisms and its stability under polynomial group homomorphisms.
* `RealMatrix.stabilizerSubmodule`, `RealMatrix.isMatrixZariskiClosed_stabilizerSubmodule`,
  `RealMatrix.IsIrreducibleLinearAction`, `RealMatrix.IsStronglyIrreducible`,
  `RealMatrix.isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction`: Zariski
  closedness of subspace stabilizers and strong irreducibility from Zariski connectedness and
  irreducibility of the Zariski closure.
* `RealMatrix.isIrreducibleLinearAction_directSum`: general direct-sum irreducibility criterion
  for a subgroup `G ≤ GL(V × W)` containing a product `H × K` of irreducible actions with
  `1 < finrank ℝ W` and neither summand `G`-invariant.
* `RealMatrix.BorelDensityProp`: algebraic Zariski-density interface and transfer theorems for
  connectedness, strong irreducibility, infiniteness, finite-index subgroups, and polynomial images.
* Separation witnesses: `RealMatrix.upperUnitriangularTwo`, `RealMatrix.soTwoSubgroup`,
  `RealMatrix.slTwoSubgroup`, `RealMatrix.monomialTwoSubgroup`.
-/

@[expose] public section

namespace RealMatrix

open Matrix MvPolynomial

/-! ## Boundedness, Compact Factors, and Polynomial Homomorphism Transfer -/

section CompactFactors

open scoped Matrix.Norms.Elementwise

variable {N : ℕ}

/-- Boundedness in `Matrix (Fin N) (Fin N) ℝ` (elementwise norm) is equivalent to a uniform
entrywise bound. -/
theorem isBounded_matrix_iff {S : Set (Matrix (Fin N) (Fin N) ℝ)} :
    Bornology.IsBounded S ↔ ∃ C : ℝ, ∀ A ∈ S, ∀ i j : Fin N, |A i j| ≤ C := by
  constructor
  · intro hS
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin N) (Fin N) ℝ)).1 hS
    refine ⟨max C 0, fun A hA i j ↦ ?_⟩
    have hle : ‖A‖ ≤ max C 0 := by
      simpa using (Metric.mem_closedBall.1 (hC hA)).trans (le_max_left C 0)
    have h1 : ‖A i j‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
    exact (Real.norm_eq_abs (A i j) ▸ h1).trans hle
  · rintro ⟨C, hC⟩
    refine (Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin N) (Fin N) ℝ)).2
      ⟨max C 0, fun A hA ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun j ↦ ?_
    simpa [Real.norm_eq_abs] using (hC A hA i j).trans (le_max_left C 0)

/-- Boundedness in `Matrix (Fin N) (Fin N) ℝ` is equivalent to a uniform Frobenius norm bound. -/
theorem isBounded_matrix_iff_frobenius {S : Set (Matrix (Fin N) (Fin N) ℝ)} :
    Bornology.IsBounded S ↔
      ∃ C : ℝ, ∀ A ∈ S, @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A ≤ C := by
  refine ⟨fun hS ↦ ?_, fun ⟨C, hC⟩ ↦ isBounded_matrix_iff.2 ⟨C, fun A hA i j ↦ by
    simpa [Real.norm_eq_abs] using
      (@Matrix.norm_apply_le_frobenius_norm (Fin N) (Fin N) ℝ _ _ _ A i j).trans (hC A hA)⟩⟩
  obtain ⟨C, hC⟩ := isBounded_matrix_iff.1 hS; have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨(N : ℝ) * max C 0, fun A hA ↦ ?_⟩
  have hsum : ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ (2 : ℝ) ≤ (N : ℝ) ^ 2 * (max C 0) ^ 2 := by
    have hle : ∀ i j : Fin N, ‖A i j‖ ^ (2 : ℝ) ≤ (max C 0) ^ 2 := fun i j ↦ by
      have hij : |A i j| ≤ max C 0 := (hC A hA i j).trans (le_max_left _ _)
      have habs : 0 ≤ |A i j| := abs_nonneg _
      simpa [Real.norm_eq_abs, Real.rpow_two] using sq_le_sq' (by linarith) hij
    calc ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ (2 : ℝ)
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (max C 0) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
      _ = (N : ℝ) ^ 2 * (max C 0) ^ 2 := by simp [sq]; ring
  rw [@Matrix.frobenius_norm_def (Fin N) (Fin N) ℝ _ _ _ A]
  calc (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((N : ℝ) ^ 2 * (max C 0) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          hsum (by norm_num)
    _ = Real.sqrt (((N : ℝ) * max C 0) ^ 2) := by rw [← Real.sqrt_eq_rpow, mul_pow]
    _ = (N : ℝ) * max C 0 := Real.sqrt_sq (by positivity)

/-- Boundedness in `Matrix (Fin N) (Fin N) ℝ` is equivalent to a uniform `L∞` operator norm
bound. -/
theorem isBounded_matrix_iff_linftyOp {S : Set (Matrix (Fin N) (Fin N) ℝ)} :
    Bornology.IsBounded S ↔
      ∃ C : ℝ, ∀ A ∈ S, @Norm.norm _ Matrix.linftyOpNormedAddCommGroup.toNorm A ≤ C := by
  refine ⟨fun hS ↦ ?_, fun ⟨C, hC⟩ ↦ isBounded_matrix_iff.2 ⟨C, fun A hA i j ↦ by
    simpa [Real.norm_eq_abs] using
      (@Matrix.norm_apply_le_linfty_opNorm (Fin N) (Fin N) ℝ _ _ _ A i j).trans (hC A hA)⟩⟩
  obtain ⟨C, hC⟩ := isBounded_matrix_iff.1 hS; have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨(N : ℝ) * max C 0, fun A hA ↦ ?_⟩
  rw [@Matrix.linfty_opNorm_def (Fin N) (Fin N) ℝ _ _ _ A]
  have hle : (Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖A i j‖₊ : NNReal) ≤
      ⟨(N : ℝ) * max C 0, by positivity⟩ :=
    Finset.sup_le fun i _ ↦ (Finset.sum_le_sum (g := fun _ ↦ (⟨max C 0, hC0⟩ : NNReal))
      fun j _ ↦ NNReal.coe_le_coe.1 <| by
        change |A i j| ≤ max C 0; exact (hC A hA i j).trans (le_max_left _ _)).trans_eq
      (Nonneg.ext (by simp))
  exact_mod_cast hle

/-- A subgroup `G ≤ GL (Fin N) ℝ` has no compact factors if every polynomial group homomorphism
`ρ : G →* GL (Fin r) ℝ` with bounded image in `Matrix (Fin r) (Fin r) ℝ` is trivial. -/
def HasNoCompactFactors (G : Subgroup (GL (Fin N) ℝ)) : Prop :=
  ∀ (r : ℕ) (ρ : G →* GL (Fin r) ℝ), IsPolyGroupHom ρ →
    Bornology.IsBounded (Set.range fun g : G ↦ (ρ g : Matrix (Fin r) (Fin r) ℝ)) →
    ∀ g : G, ρ g = 1

lemma hasNoCompactFactors_def (G : Subgroup (GL (Fin N) ℝ)) :
    HasNoCompactFactors G = (∀ (r : ℕ) (ρ : G →* GL (Fin r) ℝ), IsPolyGroupHom ρ →
      Bornology.IsBounded (Set.range fun g : G ↦ (ρ g : Matrix (Fin r) (Fin r) ℝ)) →
      ∀ g : G, ρ g = 1) := rfl

/-- Characterization of `HasNoCompactFactors` using `glMatrixSet ρ.range`. -/
theorem hasNoCompactFactors_iff {G : Subgroup (GL (Fin N) ℝ)} :
    HasNoCompactFactors G ↔ ∀ (r : ℕ) (ρ : G →* GL (Fin r) ℝ), IsPolyGroupHom ρ →
      Bornology.IsBounded (glMatrixSet ρ.range) → ∀ g : G, ρ g = 1 := by
  refine forall₂_congr fun r ρ ↦ forall_congr' fun _ ↦ ?_
  have hrange : glMatrixSet ρ.range =
      Set.range fun g : G ↦ (ρ g : Matrix (Fin r) (Fin r) ℝ) := by ext; simp
  rw [hrange]

/-- If `G` has no compact factors and `Γ ≤ G ≤ zariskiClosureGL Γ`, then the Zariski closure of
the image of `Γ` under a polynomial homomorphism `ρ : G →* GL (Fin r) ℝ` has no compact factors. -/
theorem hasNoCompactFactors_zariskiClosure_image_of_isPolyGroupHom {r : ℕ}
    {G Γ : Subgroup (GL (Fin N) ℝ)} (hGncf : HasNoCompactFactors G)
    (hΓG : Γ ≤ G) (hGΓ : G ≤ zariskiClosureGL Γ)
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ) :
    HasNoCompactFactors (zariskiClosureGL ((Γ.subgroupOf G).map ρ)) := by
  let H := zariskiClosureGL ((Γ.subgroupOf G).map ρ)
  have hρH : ∀ g : G, ρ g ∈ H := fun g ↦
    hρ.image_matrixZariskiClosure_subset hΓG hGΓ ⟨ρ g, ⟨g, rfl⟩, rfl⟩
  intro D κ hκ hbdd h
  let ψ : G →* GL (Fin D) ℝ := κ.comp (ρ.codRestrict H hρH)
  have hψ_triv : ∀ g : G, ψ g = 1 :=
    hGncf D ψ (hκ.comp hρ hρH) (hbdd.subset fun _ ⟨g, hg⟩ ↦ ⟨⟨ρ g, hρH g⟩, hg⟩)
  obtain ⟨U, hU, hUiff⟩ := hκ.preimage_isClosed
    (isMatrixZariskiClosed_singleton (1 : Matrix (Fin D) (Fin D) ℝ))
  have hΓU : glMatrixSet ((Γ.subgroupOf G).map ρ) ⊆ U := by
    rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
    rw [← hUiff ⟨ρ g, hρH g⟩]; simpa [ψ] using hψ_triv g
  exact Units.ext ((hUiff h).2 (matrixZariskiClosure_minimal hΓU hU h.property))

end CompactFactors

/-! ## Subspace Stabilizers, Irreducibility, Strong Irreducibility, and Direct Sums -/

section Irreducibility

variable {N : ℕ}

/-- The set of real `N × N` matrices leaving a linear subspace `W ≤ (Fin N → ℝ)` invariant. -/
def stabilizerSubmodule (W : Submodule ℝ (Fin N → ℝ)) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {A : Matrix (Fin N) (Fin N) ℝ | ∀ v ∈ W, A *ᵥ v ∈ W}

lemma stabilizerSubmodule_def (W : Submodule ℝ (Fin N → ℝ)) :
    stabilizerSubmodule W = {A : Matrix (Fin N) (Fin N) ℝ | ∀ v ∈ W, A *ᵥ v ∈ W} := rfl

@[simp, grind =] theorem mem_stabilizerSubmodule_iff {W : Submodule ℝ (Fin N → ℝ)}
    {A : Matrix (Fin N) (Fin N) ℝ} : A ∈ stabilizerSubmodule W ↔ ∀ v ∈ W, A *ᵥ v ∈ W := Iff.rfl

/-- The stabilizer of any linear subspace `W ≤ (Fin N → ℝ)` is Zariski closed. -/
theorem isMatrixZariskiClosed_stabilizerSubmodule (W : Submodule ℝ (Fin N → ℝ)) :
    IsMatrixZariskiClosed (stabilizerSubmodule W) := by
  let P : Set (MvPolynomial (Fin N × Fin N) ℝ) :=
    {p | ∃ (v : Fin N → ℝ) (φ : (Fin N → ℝ) →ₗ[ℝ] ℝ), v ∈ W ∧ W ≤ LinearMap.ker φ ∧
      p = ∑ i : Fin N, ∑ j : Fin N, C (φ (Pi.single i 1) * v j) * X (i, j)}
  have heval : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (φ : (Fin N → ℝ) →ₗ[ℝ] ℝ),
      matrixEval A (∑ i : Fin N, ∑ j : Fin N, C (φ (Pi.single i 1) * v j) * X (i, j)) =
        φ (A *ᵥ v) := fun A v φ ↦ by
    have hmulVec : A *ᵥ v = ∑ i : Fin N, (∑ j : Fin N, A i j * v j) • Pi.single i (1 : ℝ) := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hmulVec, map_sum]
    simp only [matrixEval_sum, matrixEval_mul, matrixEval_C, matrixEval_X, map_smul, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hset : stabilizerSubmodule W = {A | ∀ p ∈ P, matrixEval A p = 0} := by
    ext A; refine ⟨fun hA _ ⟨v, φ, hv, hker, hEq⟩ ↦ hEq ▸ (heval A v φ).symm ▸ hker (hA v hv), ?_⟩
    intro hA v hv; by_contra hnot
    obtain ⟨φ, hφne, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    exact hφne ((heval A v φ).symm.trans (hA _ ⟨v, φ, hv, hker, rfl⟩))
  rw [hset]; exact isMatrixZariskiClosed_setOf_eval_eq_zero P

/-- A subgroup `G ≤ GL (Fin N) ℝ` acts irreducibly on `ℝ^N` if `0 < N` and the only
`G`-invariant linear subspaces of `Fin N → ℝ` are `⊥` and `⊤`. -/
def IsIrreducibleLinearAction (G : Subgroup (GL (Fin N) ℝ)) : Prop :=
  0 < N ∧ ∀ W : Submodule ℝ (Fin N → ℝ), glMatrixSet G ⊆ stabilizerSubmodule W → W = ⊥ ∨ W = ⊤

lemma isIrreducibleLinearAction_def (G : Subgroup (GL (Fin N) ℝ)) :
    IsIrreducibleLinearAction G = (0 < N ∧ ∀ W : Submodule ℝ (Fin N → ℝ),
      glMatrixSet G ⊆ stabilizerSubmodule W → W = ⊥ ∨ W = ⊤) := rfl

@[simp, grind =] theorem isIrreducibleLinearAction_iff {G : Subgroup (GL (Fin N) ℝ)} :
    IsIrreducibleLinearAction G ↔ 0 < N ∧ ∀ W : Submodule ℝ (Fin N → ℝ),
      (∀ g ∈ G, ∀ v ∈ W, (g : Matrix (Fin N) (Fin N) ℝ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  simp [isIrreducibleLinearAction_def, Set.subset_def]

/-- Irreducibility of a linear action passes to supergroups. -/
theorem IsIrreducibleLinearAction.mono {G H : Subgroup (GL (Fin N) ℝ)} (hGH : G ≤ H)
    (hG : IsIrreducibleLinearAction G) : IsIrreducibleLinearAction H :=
  ⟨hG.1, fun W hW ↦ hG.2 W ((glMatrixSet_mono hGH).trans hW)⟩

/-- A subgroup `Γ ≤ GL (Fin N) ℝ` is strongly irreducible if every finite-index subgroup of `Γ`
acts irreducibly on `ℝ^N`. -/
def IsStronglyIrreducible (Γ : Subgroup (GL (Fin N) ℝ)) : Prop :=
  ∀ Γ' : Subgroup (GL (Fin N) ℝ), Γ' ≤ Γ → Γ'.relIndex Γ ≠ 0 → IsIrreducibleLinearAction Γ'

lemma isStronglyIrreducible_def (Γ : Subgroup (GL (Fin N) ℝ)) :
    IsStronglyIrreducible Γ = (∀ Γ' : Subgroup (GL (Fin N) ℝ), Γ' ≤ Γ → Γ'.relIndex Γ ≠ 0 →
      IsIrreducibleLinearAction Γ') := rfl

/-- Strong irreducibility implies irreducibility. -/
theorem IsStronglyIrreducible.isIrreducibleLinearAction {Γ : Subgroup (GL (Fin N) ℝ)}
    (hΓ : IsStronglyIrreducible Γ) : IsIrreducibleLinearAction Γ := hΓ Γ le_rfl (by simp)

/-- If the Zariski closure of `Γ` is Zariski connected and acts irreducibly on `ℝ^N`, then `Γ` is
strongly irreducible. -/
theorem isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction
    {Γ : Subgroup (GL (Fin N) ℝ)} (hc : IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ)))
    (hirr : IsIrreducibleLinearAction (zariskiClosureGL Γ)) : IsStronglyIrreducible Γ := by
  intro Γ' hle hfin
  have hcl := zariskiClosureGL_eq_of_isZariskiConnected_of_relIndex_ne_zero hle hfin hc
  refine ⟨hirr.1, fun W hW ↦ hirr.2 W ?_⟩
  rw [← hcl]; rintro _ ⟨g, hg, rfl⟩
  exact matrixZariskiClosure_minimal hW (isMatrixZariskiClosed_stabilizerSubmodule W) hg

/-- General direct-sum irreducibility criterion: if `H ≤ GL(V)` and `K ≤ GL(W)` act irreducibly on
`V` and `W` with `1 < finrank 𝕜 W`, and a subgroup `G ≤ GL(V × W)` contains the block-diagonal
product `H × K` while preserving neither `V × {0}` nor `{0} × W`, then `G` acts irreducibly on
`V × W`. -/
theorem isIrreducibleLinearAction_directSum {𝕜 V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    {H : Subgroup (V ≃ₗ[𝕜] V)} {K : Subgroup (W ≃ₗ[𝕜] W)}
    {G : Subgroup ((V × W) ≃ₗ[𝕜] (V × W))}
    (hWdim : 1 < Module.finrank 𝕜 W)
    (hH : ∀ U : Submodule 𝕜 V, (∀ h ∈ H, ∀ v ∈ U, h v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hK : ∀ U : Submodule 𝕜 W, (∀ k ∈ K, ∀ w ∈ U, k w ∈ U) → U = ⊥ ∨ U = ⊤)
    (hHK : ∀ h ∈ H, ∀ k ∈ K, h.prodCongr k ∈ G)
    (hV_not_inv : ¬ ∀ g ∈ G, ∀ v : V, (g (v, 0)).2 = 0)
    (hW_not_inv : ¬ ∀ g ∈ G, ∀ w : W, (g (0, w)).1 = 0)
    (M : Submodule 𝕜 (V × W)) (hM : ∀ g ∈ G, ∀ x ∈ M, g x ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x₀, hx₀M, hx₀ne⟩ := (Submodule.ne_bot_iff M).1 hbot
    let U₁ : Submodule 𝕜 V := M.comap (LinearMap.inl 𝕜 V W)
    have hU₁_inv : ∀ h ∈ H, ∀ v ∈ U₁, h v ∈ U₁ := fun h hh v hv ↦ by
      simpa [U₁] using hM _ (hHK h hh 1 K.one_mem) (v, 0) hv
    have hx₁_ex : ∃ x₁ ∈ M, x₁.2 ≠ 0 := by
      by_cases hx₀2 : x₀.2 = 0
      · have hx₀1 : x₀.1 ≠ 0 := fun h ↦ hx₀ne (Prod.ext h hx₀2)
        have hU₁_ne_bot : U₁ ≠ ⊥ := fun hU ↦ hx₀1 <| by
          have hmem : x₀.1 ∈ U₁ := (Prod.ext rfl hx₀2.symm : (x₀.1, (0 : W)) = x₀) ▸ hx₀M
          rw [hU] at hmem; exact hmem
        have hU₁_top : U₁ = ⊤ := (hH U₁ hU₁_inv).resolve_left hU₁_ne_bot
        push Not at hV_not_inv; obtain ⟨g, hgG, v, hv⟩ := hV_not_inv
        exact ⟨g (v, 0), hM g hgG _ (hU₁_top ▸ Submodule.mem_top : v ∈ U₁), hv⟩
      · exact ⟨x₀, hx₀M, hx₀2⟩
    obtain ⟨x₁, hx₁M, hx₁2⟩ := hx₁_ex
    have hk_ex : ∃ k ∈ K, k x₁.2 ≠ x₁.2 := by
      by_contra hfix; push Not at hfix
      let L : Submodule 𝕜 W := Submodule.span 𝕜 {x₁.2}
      have hL_inv : ∀ k ∈ K, ∀ w ∈ L, k w ∈ L := fun k hk w hw ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [map_smul, hfix k hk]
        exact Submodule.smul_mem L c (Submodule.subset_span (Set.mem_singleton x₁.2))
      have hL_ne_bot : L ≠ ⊥ := fun hL ↦ hx₁2 <| by
        exact (hL ▸ Submodule.subset_span (Set.mem_singleton x₁.2) : x₁.2 ∈ (⊥ : Submodule 𝕜 W))
      have hL_top : L = ⊤ := (hK L hL_inv).resolve_left hL_ne_bot
      have hle : Module.finrank 𝕜 W ≤ 1 := by
        simpa [finrank_top] using (hL_top ▸ (finrank_span_singleton hx₁2).le :
          Module.finrank 𝕜 (⊤ : Submodule 𝕜 W) ≤ 1)
      omega
    obtain ⟨k₁, hk₁K, hk₁ne⟩ := hk_ex
    have hW_sub : ∀ w : W, ((0 : V), w) ∈ M := by
      let U₂ : Submodule 𝕜 W := M.comap (LinearMap.inr 𝕜 V W)
      have hU₂_inv : ∀ k ∈ K, ∀ w ∈ U₂, k w ∈ U₂ := fun k hk w hw ↦ by
        simpa [U₂] using hM _ (hHK 1 H.one_mem k hk) (0, w) hw
      have hdiff_mem : x₁.2 - k₁ x₁.2 ∈ U₂ := by
        change ((0 : V), x₁.2 - k₁ x₁.2) ∈ M
        exact (Prod.ext (sub_self x₁.1) rfl :
          x₁ - ((LinearEquiv.refl 𝕜 V).prodCongr k₁) x₁ = (0, x₁.2 - k₁ x₁.2)) ▸
          M.sub_mem hx₁M (hM _ (hHK 1 H.one_mem k₁ hk₁K) x₁ hx₁M)
      have hU₂_ne_bot : U₂ ≠ ⊥ := fun hU ↦ hk₁ne <| by
        rw [hU] at hdiff_mem; exact (sub_eq_zero.1 hdiff_mem).symm
      have hU₂_top : U₂ = ⊤ := (hK U₂ hU₂_inv).resolve_left hU₂_ne_bot
      exact fun w ↦ (hU₂_top ▸ Submodule.mem_top : w ∈ U₂)
    have hV_sub : ∀ v : V, (v, (0 : W)) ∈ M := by
      push Not at hW_not_inv; obtain ⟨g, hgG, w, hgw⟩ := hW_not_inv
      have hv₃M : ((g (0, w)).1, (0 : W)) ∈ M :=
        (Prod.ext (sub_zero _) (sub_self _) :
          g (0, w) - (0, (g (0, w)).2) = ((g (0, w)).1, (0 : W))) ▸
          M.sub_mem (hM g hgG _ (hW_sub w)) (hW_sub (g (0, w)).2)
      have hU₁_ne_bot : U₁ ≠ ⊥ := fun hU ↦ hgw <| by
        have : (g (0, w)).1 ∈ U₁ := hv₃M; rw [hU] at this; exact this
      have hU₁_top : U₁ = ⊤ := (hH U₁ hU₁_inv).resolve_left hU₁_ne_bot
      exact fun v ↦ (hU₁_top ▸ Submodule.mem_top : v ∈ U₁)
    rw [eq_top_iff]; rintro ⟨v, w⟩ -
    exact (Prod.ext (add_zero v).symm (zero_add w).symm : (v, w) = (v, 0) + (0, w)) ▸
      M.add_mem (hV_sub v) (hW_sub w)

end Irreducibility

/-! ## Algebraic Borel Density Interface and Transfer Theorems -/

section BorelDensity

variable {N : ℕ}

/-- Algebraic Zariski-density interface between `Γ` and `G` inside `GL (Fin N) ℝ`. -/
def BorelDensityProp (G Γ : Subgroup (GL (Fin N) ℝ)) : Prop := Γ ≤ G ∧ G ≤ zariskiClosureGL Γ

lemma borelDensityProp_def (G Γ : Subgroup (GL (Fin N) ℝ)) :
    BorelDensityProp G Γ = (Γ ≤ G ∧ G ≤ zariskiClosureGL Γ) := rfl

@[simp, grind =] theorem borelDensityProp_iff {G Γ : Subgroup (GL (Fin N) ℝ)} :
    BorelDensityProp G Γ ↔ Γ ≤ G ∧ G ≤ zariskiClosureGL Γ := Iff.rfl

/-- Every subgroup satisfies `BorelDensityProp` inside its Zariski closure. -/
theorem borelDensityProp_zariskiClosureGL (Γ : Subgroup (GL (Fin N) ℝ)) :
    BorelDensityProp (zariskiClosureGL Γ) Γ := ⟨le_zariskiClosureGL Γ, le_rfl⟩

/-- `BorelDensityProp G Γ` forces `zariskiClosureGL Γ = zariskiClosureGL G`. -/
theorem BorelDensityProp.zariskiClosureGL_eq' {G Γ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) : zariskiClosureGL Γ = zariskiClosureGL G :=
  le_antisymm (zariskiClosureGL_mono h.1)
    ((zariskiClosureGL_mono h.2).trans (zariskiClosureGL_zariskiClosureGL Γ).le)

/-- `BorelDensityProp G Γ` yields `zariskiClosureGL Γ = G` when `G` is Zariski closed. -/
theorem BorelDensityProp.zariskiClosureGL_eq {G Γ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) (hG : zariskiClosureGL G = G) : zariskiClosureGL Γ = G :=
  h.zariskiClosureGL_eq'.trans hG

/-- Zariski connectedness of `G` transfers to `zariskiClosureGL Γ` under `BorelDensityProp G Γ`. -/
theorem BorelDensityProp.isZariskiConnected_zariskiClosureGL {G Γ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) (hGc : IsZariskiConnected (glMatrixSet G)) :
    IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ)) :=
  hGc.of_subset_closure (glMatrixSet_mono h.2) fun _ ⟨_, hg, hEq⟩ ↦
    hEq ▸ matrixZariskiClosure_mono (glMatrixSet_mono h.1) hg

/-- Under `BorelDensityProp G Γ`, Zariski connectedness and irreducibility of `G` imply strong
irreducibility of `Γ`. -/
theorem BorelDensityProp.isStronglyIrreducible {G Γ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) (hGc : IsZariskiConnected (glMatrixSet G))
    (hGirr : IsIrreducibleLinearAction G) : IsStronglyIrreducible Γ :=
  isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction
    (h.isZariskiConnected_zariskiClosureGL hGc) (hGirr.mono h.2)

/-- Under `BorelDensityProp G Γ` with `G` Zariski connected, any nontrivial `Γ` is infinite. -/
theorem BorelDensityProp.infinite_of_nontrivial {G Γ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) (hnt : Nontrivial Γ) (hGc : IsZariskiConnected (glMatrixSet G)) :
    Infinite Γ :=
  infinite_of_nontrivial_of_isZariskiConnected_zariskiClosure hnt
    (h.isZariskiConnected_zariskiClosureGL hGc)

/-- Passing to a finite-index subgroup preserves `BorelDensityProp` when `G` is Zariski
connected. -/
theorem BorelDensityProp.of_relIndex_ne_zero {G Γ Γ₀ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) (hGc : IsZariskiConnected (glMatrixSet G))
    (hΓ₀ : Γ₀ ≤ Γ) (hfin : Γ₀.relIndex Γ ≠ 0) : BorelDensityProp G Γ₀ :=
  ⟨hΓ₀.trans h.1, h.2.trans
    (zariskiClosureGL_eq_of_isZariskiConnected_of_relIndex_ne_zero hΓ₀ hfin
      (h.isZariskiConnected_zariskiClosureGL hGc)).symm.le⟩

/-- Polynomial homomorphisms transfer `BorelDensityProp` to images. -/
theorem BorelDensityProp.range_of_isPolyGroupHom {r : ℕ} {G Γ : Subgroup (GL (Fin N) ℝ)}
    (h : BorelDensityProp G Γ) {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ) :
    BorelDensityProp ρ.range ((Γ.subgroupOf G).map ρ) :=
  ⟨fun _ ⟨g, _, hEq⟩ ↦ ⟨g, hEq⟩,
    fun _ ⟨g, hEq⟩ ↦ hEq ▸ hρ.image_matrixZariskiClosure_subset h.1 h.2 ⟨ρ g, ⟨g, rfl⟩, rfl⟩⟩

end BorelDensity

/-! ## Explicit `[Nontrivial]` Separation Witnesses -/

section Witnesses

open scoped Matrix.Norms.Elementwise

/-- The `2 × 2` upper unitriangular matrix with off-diagonal entry `t`. -/
def utMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then t else if i = j then 1 else 0

private lemma utMat_mul (s t : ℝ) : utMat s * utMat t = utMat (s + t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [utMat, Matrix.mul_apply]; ring

/-- The `2 × 2` upper unitriangular element of `GL (Fin 2) ℝ`. -/
def utGL (t : ℝ) : GL (Fin 2) ℝ :=
  ⟨utMat t, utMat (-t),
    by rw [utMat_mul, add_neg_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [utMat],
    by rw [utMat_mul, neg_add_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [utMat]⟩

private lemma utGL_zero : utGL 0 = 1 :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [utGL, utMat])

private def ltMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then t else if i = j then 1 else 0

private lemma ltMat_mul (s t : ℝ) : ltMat s * ltMat t = ltMat (s + t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ltMat, Matrix.mul_apply]

private def ltGL (t : ℝ) : GL (Fin 2) ℝ :=
  ⟨ltMat t, ltMat (-t),
    by rw [ltMat_mul, add_neg_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [ltMat],
    by rw [ltMat_mul, neg_add_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [ltMat]⟩

private lemma ltGL_zero : ltGL 0 = 1 :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [ltGL, ltMat])

private def swapMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

private def swapGL : GL (Fin 2) ℝ :=
  ⟨swapMat, swapMat,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply]⟩

private lemma polynomial_eq_C_of_abs_eval_le {P : Polynomial ℝ} {C : ℝ}
    (hP : ∀ t : ℝ, |P.eval t| ≤ C) : P = Polynomial.C (P.eval 0) := by
  have hdeg : ¬ 0 < P.degree := fun hpos ↦ by
    have htend : Filter.Tendsto (fun t : ℝ ↦ ‖P.eval t‖) Filter.atTop Filter.atTop :=
      P.tendsto_norm_atTop hpos tendsto_norm_atTop_atTop
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.1 htend (C + 1)).exists
    exact absurd (ht.trans (by simpa [Real.norm_eq_abs] using hP t)) (by linarith)
  have hC := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hdeg)
  have h0 : P.eval 0 = P.coeff 0 := by conv_lhs => rw [hC]; simp
  rw [h0]; exact hC

private theorem isZariskiConnected_univ_finOne :
    IsZariskiConnected (Set.univ : Set (Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine ⟨⟨0, Set.mem_univ _⟩, fun U V hU hV hsub _ ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨A, -, hAU⟩ := Set.not_subset.1 hnot.1; obtain ⟨B, -, hBV⟩ := Set.not_subset.1 hnot.2
  have hAnU : A ∉ matrixZariskiClosure U := by rw [hU.closure_eq]; exact hAU
  have hBnV : B ∉ matrixZariskiClosure V := by rw [hV.closure_eq]; exact hBV
  rw [mem_matrixZariskiClosure_iff] at hAnU hBnV; push Not at hAnU hBnV
  obtain ⟨p, hpU, hpA⟩ := hAnU; obtain ⟨q, hqV, hqB⟩ := hBnV
  let toPoly : MvPolynomial (Fin 1 × Fin 1) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  have heval_poly : ∀ (r : MvPolynomial (Fin 1 × Fin 1) ℝ) (t : ℝ),
      matrixEval (Matrix.of fun _ _ : Fin 1 ↦ t) r = (toPoly r).eval t := fun r t ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simp [toPoly]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | mul_X _ ij h₁ => simp [toPoly, h₁, ij.1.eq_zero, ij.2.eq_zero]
  have hP0 : toPoly p ≠ 0 := fun h ↦ hpA <| by
    rw [show A = Matrix.of fun _ _ ↦ A 0 0 from Matrix.ext fun i j ↦ by simp [i.eq_zero, j.eq_zero],
      heval_poly p (A 0 0), h, Polynomial.eval_zero]
  have hQ0 : toPoly q ≠ 0 := fun h ↦ hqB <| by
    rw [show B = Matrix.of fun _ _ ↦ B 0 0 from Matrix.ext fun i j ↦ by simp [i.eq_zero, j.eq_zero],
      heval_poly q (B 0 0), h, Polynomial.eval_zero]
  refine Set.infinite_univ.not_finite
    (((toPoly p).roots ∪ (toPoly q).roots).toFinset.finite_toSet.subset fun t _ ↦ ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_union, Polynomial.mem_roots hP0,
    Polynomial.mem_roots hQ0, Polynomial.IsRoot, Polynomial.IsRoot]
  rcases hsub (Set.mem_univ (Matrix.of fun _ _ ↦ t)) with htU | htV
  · exact Or.inl ((heval_poly p t).symm.trans (hpU _ htU))
  · exact Or.inr ((heval_poly q t).symm.trans (hqV _ htV))

private lemma poly_curve_eq_one_of_isBounded {r : ℕ} {G : Subgroup (GL (Fin 2) ℝ)}
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ)
    (hbdd : Bornology.IsBounded (Set.range fun g : G ↦ (ρ g : Matrix (Fin r) (Fin r) ℝ)))
    (γ : ℝ → GL (Fin 2) ℝ) (hγG : ∀ t : ℝ, γ t ∈ G) (hγ0 : γ 0 = 1)
    (hγpoly : ∃ a b c d : Polynomial ℝ, ∀ t : ℝ,
      (γ t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a.eval t ∧
      (γ t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b.eval t ∧
      (γ t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c.eval t ∧
      (γ t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d.eval t) :
    ∀ t : ℝ, ρ ⟨γ t, hγG t⟩ = 1 := by
  obtain ⟨_, ⟨P, hP⟩, heq⟩ := hρ; obtain ⟨C, hC⟩ := isBounded_matrix_iff.1 hbdd
  obtain ⟨a, b, c, d, hγabcd⟩ := hγpoly; intro t
  apply Matrix.GeneralLinearGroup.ext; intro i j
  let toP : MvPolynomial (Fin 2 × Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C fun kl : Fin 2 × Fin 2 ↦
      if kl = (0, 0) then a else if kl = (0, 1) then b else if kl = (1, 0) then c else d
  have hq_eval : ∀ (q : MvPolynomial (Fin 2 × Fin 2) ℝ) (s : ℝ),
      matrixEval (γ s : Matrix (Fin 2) (Fin 2) ℝ) q = (toP q).eval s := by
    intro q s; obtain ⟨h00, h01, h10, h11⟩ := hγabcd s
    induction q using MvPolynomial.induction_on with
    | C _ => simp [toP]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | mul_X _ kl h₁ =>
      rcases kl with ⟨k, l⟩; fin_cases k <;> fin_cases l <;>
        simp [toP, h₁, h00, h01, h10, h11]
  have hconst : toP (P i j) = Polynomial.C ((toP (P i j)).eval 0) :=
    polynomial_eq_C_of_abs_eval_le fun s ↦ by
      rw [← hq_eval (P i j) s, ← hP _ i j, ← heq ⟨γ s, hγG s⟩]
      exact hC _ ⟨⟨γ s, hγG s⟩, rfl⟩ i j
  have hval : (toP (P i j)).eval t = (toP (P i j)).eval 0 := by
    conv_lhs => rw [hconst]; rw [Polynomial.eval_C]
  calc (ρ ⟨γ t, hγG t⟩ : Matrix (Fin r) (Fin r) ℝ) i j
      = (toP (P i j)).eval t := by rw [heq ⟨γ t, hγG t⟩, hP _ i j, hq_eval (P i j) t]
    _ = (toP (P i j)).eval 0 := hval
    _ = (ρ ⟨γ 0, hγG 0⟩ : Matrix (Fin r) (Fin r) ℝ) i j := by
      rw [heq ⟨γ 0, hγG 0⟩, hP _ i j, hq_eval (P i j) 0]
    _ = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
      rw [show (⟨γ 0, hγG 0⟩ : G) = 1 from Subtype.ext hγ0, map_one, Units.val_one]

/-- The 2 × 2 upper unitriangular subgroup of `GL (Fin 2) ℝ`. -/
def upperUnitriangularTwo : Subgroup (GL (Fin 2) ℝ) where
  carrier := Set.range utGL
  one_mem' := ⟨0, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [utGL, utMat])⟩
  mul_mem' := by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, Units.ext (utMat_mul s t).symm⟩
  inv_mem' := by rintro _ ⟨t, rfl⟩; exact ⟨-t, Units.ext rfl⟩

instance : Nontrivial upperUnitriangularTwo := ⟨⟨⟨utGL 1, 1, rfl⟩, 1, fun h ↦ by
  have := congrArg (fun x : upperUnitriangularTwo ↦ (x.val : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  simp [utGL, utMat] at this⟩⟩

/-- `upperUnitriangularTwo` is Zariski connected. -/
theorem isZariskiConnected_upperUnitriangularTwo :
    IsZariskiConnected (glMatrixSet upperUnitriangularTwo) := by
  let φ : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun A ↦ utMat (A 0 0)
  have hφ : IsPolyMatrixMap φ :=
    ⟨fun i j ↦ if i = 0 ∧ j = 1 then X (0, 0) else if i = j then 1 else 0,
      fun A i j ↦ by fin_cases i <;> fin_cases j <;> simp [φ, utMat]⟩
  have him : glMatrixSet upperUnitriangularTwo = φ '' Set.univ := by
    ext A; simp only [mem_glMatrixSet_iff, upperUnitriangularTwo, Subgroup.mem_mk,
      Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, hA⟩ ↦ ⟨Matrix.of fun _ _ ↦ t, hA⟩,
      fun ⟨B, hB⟩ ↦ ⟨utGL (B 0 0), ⟨B 0 0, rfl⟩, hB⟩⟩
  rw [him]; exact hφ.isZariskiConnected_image isZariskiConnected_univ_finOne

/-- `upperUnitriangularTwo` has no compact factors. -/
theorem hasNoCompactFactors_upperUnitriangularTwo :
    HasNoCompactFactors upperUnitriangularTwo := by
  intro r ρ hρ hbdd ⟨_, t, rfl⟩
  exact poly_curve_eq_one_of_isBounded hρ hbdd utGL (fun s ↦ ⟨s, rfl⟩)
    utGL_zero ⟨1, Polynomial.X, 0, 1, fun s ↦ by simp [utGL, utMat]⟩ t

/-- `upperUnitriangularTwo` does not act irreducibly on `ℝ^2`. -/
theorem not_isIrreducibleLinearAction_upperUnitriangularTwo :
    ¬ IsIrreducibleLinearAction upperUnitriangularTwo := by
  intro ⟨_, hirr⟩
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e0}
  have hW : glMatrixSet upperUnitriangularTwo ⊆ stabilizerSubmodule W := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Matrix.mulVec_smul]; refine Submodule.smul_mem W c ?_
    have heq : (utGL t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e0 = e0 := by
      ext i; fin_cases i <;> simp [utGL, utMat, e0, Matrix.mulVec, dotProduct]
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton e0)
  rcases hirr W hW with hbot | htop
  · have he0 : e0 ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) := hbot ▸ Submodule.subset_span rfl
    have := congrFun he0 0; simp [e0] at this
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (htop ▸ Submodule.mem_top : (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ∈ W)
    have := congrFun hc 1; simp [e0] at this

/-- `upperUnitriangularTwo` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_upperUnitriangularTwo :
    ¬ IsStronglyIrreducible upperUnitriangularTwo :=
  fun h ↦ not_isIrreducibleLinearAction_upperUnitriangularTwo h.isIrreducibleLinearAction

/-- The special orthogonal group `SO(2)` embedded in `GL (Fin 2) ℝ`. -/
def soTwoSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ | g 0 0 = g 1 1 ∧ g 1 0 = -g 0 1 ∧ g 0 0 ^ 2 + g 0 1 ^ 2 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
    have ha3' : a 1 1 ^ 2 + a 0 1 ^ 2 = 1 := ha1 ▸ ha3
    have hb3' : b 1 1 ^ 2 + b 0 1 ^ 2 = 1 := hb1 ▸ hb3
    simp only [Set.mem_ofPred_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, ha1, ha2, hb1, hb2]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination (b 1 1 ^ 2 + b 0 1 ^ 2) * ha3' + hb3'
  inv_mem' {a} ha := by
    rcases ha with ⟨ha1, ha2, ha3⟩
    have ha3' : a 1 1 ^ 2 + a 0 1 ^ 2 = 1 := ha1 ▸ ha3
    have hT : (a : Matrix (Fin 2) (Fin 2) ℝ) * (a : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, ha1, ha2] <;> nlinarith [ha3']
    have hinv : ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (a : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
      calc ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
          = ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
              ((a : Matrix (Fin 2) (Fin 2) ℝ) * (a : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) := by
            rw [hT, mul_one]
        _ = (a : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    simp [hinv, ha1, ha2]; linarith [ha3']

private def rot90GL : GL (Fin 2) ℝ :=
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  ⟨M, Mᵀ, by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Function.swap],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Function.swap]⟩

instance : Nontrivial soTwoSubgroup :=
  ⟨⟨⟨rot90GL, by simp [soTwoSubgroup, rot90GL]⟩, 1, fun h ↦ by
    have := congrArg (fun x : soTwoSubgroup ↦ (x.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h
    simp [rot90GL] at this⟩⟩

/-- `SO(2)` fails `HasNoCompactFactors`. -/
theorem not_hasNoCompactFactors_soTwoSubgroup : ¬ HasNoCompactFactors soTwoSubgroup := by
  intro hncf
  have hbdd : Bornology.IsBounded
      (Set.range fun g : soTwoSubgroup ↦ (soTwoSubgroup.subtype g : Matrix (Fin 2) (Fin 2) ℝ)) :=
    isBounded_matrix_iff.2 ⟨1, by
      rintro _ ⟨⟨g, hg1, hg2, hg3⟩, rfl⟩ i j
      change |(g : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1
      have h00 : |g 0 0| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (g 0 1)],
        by nlinarith [sq_nonneg (g 0 1)]⟩
      have h01 : |g 0 1| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (g 0 0)],
        by nlinarith [sq_nonneg (g 0 0)]⟩
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · simpa [hg2] using h01
      · simpa [← hg1] using h00⟩
  have htriv := hncf 2 soTwoSubgroup.subtype (isPolyGroupHom_subtype soTwoSubgroup) hbdd
  have := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
    (htriv ⟨rot90GL, by simp [soTwoSubgroup, rot90GL]⟩)
  simp [rot90GL] at this

/-- The special linear group `SL(2, ℝ)` embedded in `GL (Fin 2) ℝ`. -/
def slTwoSubgroup : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℝ →* GL (Fin 2) ℝ).range

private lemma mem_slTwoSubgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ slTwoSubgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [slTwoSubgroup, Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker,
    Units.ext_iff]; rfl

private lemma utGL_mem_slTwo (t : ℝ) : utGL t ∈ slTwoSubgroup :=
  mem_slTwoSubgroup_iff.2 (by simp [utGL, utMat, Matrix.det_fin_two])

private lemma ltGL_mem_slTwo (t : ℝ) : ltGL t ∈ slTwoSubgroup :=
  mem_slTwoSubgroup_iff.2 (by simp [ltGL, ltMat, Matrix.det_fin_two])

instance : Nontrivial slTwoSubgroup := ⟨⟨⟨utGL 1, utGL_mem_slTwo 1⟩, 1, fun h ↦ by
  have := congrArg (fun x : slTwoSubgroup ↦ (x.val : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  simp [utGL, utMat] at this⟩⟩

private lemma slTwo_closure_eq :
    Subgroup.closure (Set.range utGL ∪ Set.range ltGL) = slTwoSubgroup := by
  refine le_antisymm ((Subgroup.closure_le slTwoSubgroup).2 (Set.union_subset
    (Set.range_subset_iff.2 utGL_mem_slTwo) (Set.range_subset_iff.2 ltGL_mem_slTwo))) ?_
  intro g hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using mem_slTwoSubgroup_iff.1 hg
  have hdiag : ∀ a : ℝ, a ≠ 0 →
      (utGL a * ltGL (-a⁻¹) * utGL a) * (utGL (-1) * ltGL 1 * utGL (-1)) ∈
        Subgroup.closure (Set.range utGL ∪ Set.range ltGL) := fun a _ ↦
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)) (Subgroup.subset_closure (Or.inr ⟨-a⁻¹, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))) (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl ⟨-1, rfl⟩)) (Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨-1, rfl⟩)))
  have hnz : ∀ h : GL (Fin 2) ℝ, (h : Matrix (Fin 2) (Fin 2) ℝ).det = 1 → h 0 0 ≠ 0 →
      h ∈ Subgroup.closure (Set.range utGL ∪ Set.range ltGL) := by
    intro h hdh ha
    have hdh' : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdh
    have heq : h = ltGL (h 1 0 / h 0 0) * ((utGL (h 0 0) * ltGL (-(h 0 0)⁻¹) * utGL (h 0 0)) *
        (utGL (-1) * ltGL 1 * utGL (-1))) * utGL (h 0 1 / h 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ltGL, ltMat, utGL, utMat, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [ha]; left; ring
      · field_simp [ha]; ring
      · field_simp [ha]; ring
      · field_simp [ha]; linear_combination hdh'
    rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inr ⟨_, rfl⟩)) (hdiag _ ha))
      (Subgroup.subset_closure (Or.inl ⟨_, rfl⟩))
  by_cases ha : g 0 0 = 0
  · have hc : g 1 0 ≠ 0 := fun h ↦ by
      rw [ha, h, zero_mul, mul_zero, sub_self] at hdet; norm_num at hdet
    have hdet' : ((utGL 1 * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul,
        mem_slTwoSubgroup_iff.1 (utGL_mem_slTwo 1), mem_slTwoSubgroup_iff.1 hg, one_mul]
    have hprod := hnz (utGL 1 * g) hdet' (by
      simpa [utGL, utMat, Matrix.mul_apply, Fin.sum_univ_two, ha] using hc)
    have hinv : utGL (-1) * utGL 1 = 1 := Units.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [utGL, utMat, Matrix.mul_apply])
    simpa [← mul_assoc, hinv] using
      Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨-1, rfl⟩)) hprod
  · exact hnz g (mem_slTwoSubgroup_iff.1 hg) ha

/-- `SL(2, ℝ)` is Zariski closed in `GL (Fin 2) ℝ`. -/
theorem zariskiClosureGL_slTwoSubgroup : zariskiClosureGL slTwoSubgroup = slTwoSubgroup := by
  refine zariskiClosureGL_eq_self_of_isClosed ?_
  have h : glMatrixSet slTwoSubgroup = {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} := by
    ext A; refine ⟨fun ⟨_, hg, hEq⟩ ↦ hEq ▸ mem_slTwoSubgroup_iff.1 hg,
      fun hA ↦ ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (hA ▸ one_ne_zero),
        mem_slTwoSubgroup_iff.2 hA, rfl⟩⟩
  rw [h]; exact isMatrixZariskiClosed_det_eq_one

/-- `SL(2, ℝ)` is Zariski connected. -/
theorem isZariskiConnected_slTwoSubgroup : IsZariskiConnected (glMatrixSet slTwoSubgroup) := by
  refine ⟨glMatrixSet_nonempty slTwoSubgroup, fun U V hU hV hsub hdisj ↦ ?_⟩
  have hphi_u : IsPolyMatrixMap (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ utMat (A 0 0)) :=
    ⟨fun i j ↦ if i = 0 ∧ j = 1 then X (0, 0) else if i = j then 1 else 0,
      fun A i j ↦ by fin_cases i <;> fin_cases j <;> simp [utMat]⟩
  have hphi_l : IsPolyMatrixMap (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ ltMat (A 0 0)) :=
    ⟨fun i j ↦ if i = 1 ∧ j = 0 then X (0, 0) else if i = j then 1 else 0,
      fun A i j ↦ by fin_cases i <;> fin_cases j <;> simp [ltMat]⟩
  have hcurve : ∀ {W : Set (Matrix (Fin 2) (Fin 2) ℝ)}, (W = U ∨ W = V) →
      ∀ k ∈ slTwoSubgroup, ∀ (x : ℝ → GL (Fin 2) ℝ)
        (M : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsPolyMatrixMap M → (∀ t, x t ∈ slTwoSubgroup) → x 0 = 1 →
      (∀ A, M A = (k : Matrix (Fin 2) (Fin 2) ℝ) * (x (A 0 0) : Matrix (Fin 2) (Fin 2) ℝ)) →
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ W →
      ∀ t : ℝ, ((k * x t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∈ W := by
    intro W hWUV k hkSL x M hM hxSL hx0 hMeq hkW t
    have him_sub : M '' Set.univ ⊆ glMatrixSet slTwoSubgroup := fun _ ⟨A, _, hA⟩ ↦
      ⟨k * x (A 0 0), slTwoSubgroup.mul_mem hkSL (hxSL _), hA ▸ (hMeq A).symm⟩
    have hdisjM := hdisj.mono (Set.inter_subset_inter_left U him_sub)
      (Set.inter_subset_inter_left V him_sub)
    have hkM : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ M '' Set.univ :=
      ⟨0, Set.mem_univ _, by rw [hMeq]; simp [hx0]⟩
    have hktM : ((k * x t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∈ M '' Set.univ :=
      ⟨Matrix.of fun _ _ ↦ t, Set.mem_univ _, by rw [hMeq]; rfl⟩
    rcases (hM.isZariskiConnected_image isZariskiConnected_univ_finOne).2 U V hU hV
        (him_sub.trans hsub) hdisjM with hMU | hMV
    · rcases hWUV with rfl | rfl
      · exact hMU hktM
      · exact absurd hkW (fun hk ↦ Set.disjoint_left.1 hdisjM ⟨hkM, hMU hkM⟩ ⟨hkM, hk⟩)
    · rcases hWUV with rfl | rfl
      · exact absurd hkW (fun hk ↦ Set.disjoint_left.1 hdisjM ⟨hkM, hk⟩ ⟨hkM, hMV hkM⟩)
      · exact hMV hktM
  have hstep : ∀ {W : Set (Matrix (Fin 2) (Fin 2) ℝ)}, (W = U ∨ W = V) →
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ W → glMatrixSet slTwoSubgroup ⊆ W := by
    intro W hWUV h1W _ ⟨g, hg, hAg⟩; subst hAg
    let S : Subgroup (GL (Fin 2) ℝ) :=
      { carrier := {y : GL (Fin 2) ℝ | y ∈ slTwoSubgroup ∧ ∀ k ∈ slTwoSubgroup,
          ((k : Matrix (Fin 2) (Fin 2) ℝ) ∈ W ↔
            ((k * y : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∈ W)}
        one_mem' := ⟨slTwoSubgroup.one_mem, fun _ _ ↦ by simp⟩
        mul_mem' := fun {y₁ y₂} ⟨hy₁, h₁⟩ ⟨hy₂, h₂⟩ ↦ ⟨slTwoSubgroup.mul_mem hy₁ hy₂,
          fun k hk ↦ (h₁ k hk).trans (by
            simpa [mul_assoc] using h₂ (k * y₁) (slTwoSubgroup.mul_mem hk hy₁))⟩
        inv_mem' := fun {y} ⟨hy, hy_iff⟩ ↦ ⟨slTwoSubgroup.inv_mem hy, fun k hk ↦ by
          simpa [mul_assoc] using (hy_iff (k * y⁻¹)
            (slTwoSubgroup.mul_mem hk (slTwoSubgroup.inv_mem hy))).symm⟩ }
    have hS : slTwoSubgroup ≤ S := by
      rw [← slTwo_closure_eq, Subgroup.closure_le]
      rintro y (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨utGL_mem_slTwo t, fun k hk ↦ ⟨fun hkW ↦
          hcurve hWUV k hk utGL _ ((isPolyMatrixMap_mul_left _).comp hphi_u)
            utGL_mem_slTwo utGL_zero (fun _ ↦ rfl) hkW t, fun hktW ↦ by
          have hinv : utGL t * utGL (-t) = 1 := Units.ext (utGL t).val_inv
          simpa [mul_assoc, hinv] using hcurve hWUV (k * utGL t)
            (slTwoSubgroup.mul_mem hk (utGL_mem_slTwo t)) utGL _
            ((isPolyMatrixMap_mul_left _).comp hphi_u) utGL_mem_slTwo utGL_zero (fun _ ↦ rfl)
            hktW (-t)⟩⟩
      · refine ⟨ltGL_mem_slTwo t, fun k hk ↦ ⟨fun hkW ↦
          hcurve hWUV k hk ltGL _ ((isPolyMatrixMap_mul_left _).comp hphi_l)
            ltGL_mem_slTwo ltGL_zero (fun _ ↦ rfl) hkW t, fun hktW ↦ by
          have hinv : ltGL t * ltGL (-t) = 1 := Units.ext (ltGL t).val_inv
          simpa [mul_assoc, hinv] using hcurve hWUV (k * ltGL t)
            (slTwoSubgroup.mul_mem hk (ltGL_mem_slTwo t)) ltGL _
            ((isPolyMatrixMap_mul_left _).comp hphi_l) ltGL_mem_slTwo ltGL_zero (fun _ ↦ rfl)
            hktW (-t)⟩⟩
    simpa using (hS hg).2 1 slTwoSubgroup.one_mem |>.1 h1W
  exact (hsub ⟨1, slTwoSubgroup.one_mem, rfl⟩).imp (hstep (Or.inl rfl)) (hstep (Or.inr rfl))

/-- `SL(2, ℝ)` has no compact factors. -/
theorem hasNoCompactFactors_slTwoSubgroup : HasNoCompactFactors slTwoSubgroup := by
  intro r ρ hρ hbdd ⟨g, hg⟩
  have hker : Subgroup.closure (Set.range utGL ∪ Set.range ltGL) ≤
      ρ.ker.map slTwoSubgroup.subtype := by
    rw [Subgroup.closure_le]
    rintro y (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨⟨utGL t, utGL_mem_slTwo t⟩, poly_curve_eq_one_of_isBounded hρ hbdd utGL
        utGL_mem_slTwo utGL_zero ⟨1, Polynomial.X, 0, 1, fun s ↦ by simp [utGL, utMat]⟩ t, rfl⟩
    · exact ⟨⟨ltGL t, ltGL_mem_slTwo t⟩, poly_curve_eq_one_of_isBounded hρ hbdd ltGL
        ltGL_mem_slTwo ltGL_zero ⟨1, 0, Polynomial.X, 1, fun s ↦ by simp [ltGL, ltMat]⟩ t, rfl⟩
  obtain ⟨x, hxker, hx⟩ := hker (slTwo_closure_eq.symm ▸ hg)
  exact (Subtype.ext hx.symm : (⟨g, hg⟩ : slTwoSubgroup) = x) ▸ hxker

/-- `SL(2, ℝ)` acts irreducibly on `ℝ^2`. -/
theorem isIrreducibleLinearAction_slTwoSubgroup : IsIrreducibleLinearAction slTwoSubgroup := by
  refine ⟨by decide, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have hw_ex : ∃ w ∈ W, w 0 ≠ 0 := by
      by_cases hv00 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
        exact ⟨utMat 1 *ᵥ v, hW ⟨utGL 1, utGL_mem_slTwo 1, rfl⟩ v hvW, by
          simpa [utMat, Matrix.mulVec, dotProduct, hv00] using hv1⟩
      · exact ⟨v, hvW, hv00⟩
    obtain ⟨w, hwW, hw0⟩ := hw_ex
    have he0 : e0 ∈ W := by
      have hlt := hW ⟨ltGL (-w 1 / w 0), ltGL_mem_slTwo _, rfl⟩ w hwW
      have hsmul : (w 0)⁻¹ • (ltMat (-w 1 / w 0) *ᵥ w) = e0 := by
        ext i; fin_cases i
        · simp [e0, ltMat, Matrix.mulVec, dotProduct, hw0]
        · simp [e0, ltMat, Matrix.mulVec, dotProduct]; field_simp [hw0]; right; ring
      exact hsmul ▸ W.smul_mem _ hlt
    have he1 : e1 ∈ W := by
      have heq : ltMat 1 *ᵥ e0 - e0 = e1 := by
        ext i; fin_cases i <;> simp [e0, e1, ltMat, Matrix.mulVec, dotProduct]
      exact heq ▸ W.sub_mem (hW ⟨ltGL 1, ltGL_mem_slTwo 1, rfl⟩ e0 he0) he0
    rw [eq_top_iff]; intro x _
    rw [show x = x 0 • e0 + x 1 • e1 by ext i; fin_cases i <;> simp [e0, e1]]
    exact W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)

/-- `SL(2, ℝ)` is strongly irreducible. -/
theorem isStronglyIrreducible_slTwoSubgroup : IsStronglyIrreducible slTwoSubgroup :=
  isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction
    (by rw [zariskiClosureGL_slTwoSubgroup]; exact isZariskiConnected_slTwoSubgroup)
    (by rw [zariskiClosureGL_slTwoSubgroup]; exact isIrreducibleLinearAction_slTwoSubgroup)

/-- Entry-zero preservation under matrix inversion for diagonal and anti-diagonal `2 × 2`
invertible matrices. -/
theorem inv_zero_entries_of_mul_eq_one (a : GL (Fin 2) ℝ) :
    (a 0 1 = 0 ∧ a 1 0 = 0 →
        ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) ∧
    (a 0 0 = 0 ∧ a 1 1 = 0 →
        ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 ∧
        ((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0) := by
  have hm00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) a.inv_mul
  have hm01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) a.inv_mul
  have hm10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) a.inv_mul
  have hm11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) a.inv_mul
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hm00 hm01 hm10 hm11
  refine ⟨fun ⟨h01, h10⟩ ↦ ?_, fun ⟨h00, h11⟩ ↦ ?_⟩
  · simp only [h01, h10, mul_zero, add_zero, zero_add] at hm00 hm01 hm10 hm11
    exact ⟨(mul_eq_zero.1 hm01).resolve_right (right_ne_zero_of_mul_eq_one hm11),
      (mul_eq_zero.1 hm10).resolve_right (right_ne_zero_of_mul_eq_one hm00)⟩
  · simp only [h00, h11, mul_zero, add_zero, zero_add] at hm00 hm01 hm10 hm11
    exact ⟨(mul_eq_zero.1 hm01).resolve_right (right_ne_zero_of_mul_eq_one hm11),
      (mul_eq_zero.1 hm10).resolve_right (right_ne_zero_of_mul_eq_one hm00)⟩

/-- The monomial subgroup of `GL (Fin 2) ℝ` consisting of diagonal and anti-diagonal matrices. -/
def monomialTwoSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ | (g 0 1 = 0 ∧ g 1 0 = 0) ∨ (g 0 0 = 0 ∧ g 1 1 = 0)}
  one_mem' := Or.inl ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha01, ha10⟩ | ⟨ha00, ha11⟩ <;> rcases hb with ⟨hb01, hb10⟩ | ⟨hb00, hb11⟩
    · left; simp [Matrix.mul_apply, ha01, ha10, hb01, hb10]
    · right; simp [Matrix.mul_apply, ha01, ha10, hb00, hb11]
    · right; simp [Matrix.mul_apply, ha00, ha11, hb01, hb10]
    · left; simp [Matrix.mul_apply, ha00, ha11, hb00, hb11]
  inv_mem' {a} ha := ha.imp (inv_zero_entries_of_mul_eq_one a).1
    (inv_zero_entries_of_mul_eq_one a).2

instance : Nontrivial monomialTwoSubgroup :=
  ⟨⟨⟨swapGL, Or.inr ⟨by simp [swapGL, swapMat], by simp [swapGL, swapMat]⟩⟩, 1, fun h ↦ by
    have := congrArg (fun x : monomialTwoSubgroup ↦ (x.val : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp [swapGL, swapMat] at this⟩⟩

/-- `monomialTwoSubgroup` acts irreducibly on `ℝ^2`. -/
theorem isIrreducibleLinearAction_monomialTwoSubgroup :
    IsIrreducibleLinearAction monomialTwoSubgroup := by
  let dMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let dGL : GL (Fin 2) ℝ :=
    { val := dMat, inv := dMat
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, Matrix.mul_apply] }
  have hd : dGL ∈ monomialTwoSubgroup := Or.inl ⟨by simp [dGL, dMat], by simp [dGL, dMat]⟩
  have hsw : swapGL ∈ monomialTwoSubgroup :=
    Or.inr ⟨by simp [swapGL, swapMat], by simp [swapGL, swapMat]⟩
  refine ⟨by decide, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have he_pair : e0 ∈ W ∧ e1 ∈ W := by
      have hv0_mem : v 0 • e0 ∈ W := by
        have h : (2 : ℝ)⁻¹ • (v + dMat *ᵥ v) = v 0 • e0 := by
          ext i; fin_cases i <;> simp [e0, dMat, Matrix.mulVec, dotProduct]; ring
        exact h ▸ W.smul_mem _ (W.add_mem hvW (hW ⟨dGL, hd, rfl⟩ v hvW))
      have hv1_mem : v 1 • e1 ∈ W := by
        have h : (2 : ℝ)⁻¹ • (v - dMat *ᵥ v) = v 1 • e1 := by
          ext i; fin_cases i <;> simp [e1, dMat, Matrix.mulVec, dotProduct]; ring
        exact h ▸ W.smul_mem _ (W.sub_mem hvW (hW ⟨dGL, hd, rfl⟩ v hvW))
      have hsw0 : swapMat *ᵥ e0 = e1 := by
        ext i; fin_cases i <;> simp [e0, e1, swapMat, Matrix.mulVec, dotProduct]
      have hsw1 : swapMat *ᵥ e1 = e0 := by
        ext i; fin_cases i <;> simp [e0, e1, swapMat, Matrix.mulVec, dotProduct]
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
        have he1 : e1 ∈ W := by simpa [h1] using W.smul_mem (v 1)⁻¹ hv1_mem
        exact ⟨hsw1 ▸ hW ⟨swapGL, hsw, rfl⟩ e1 he1, he1⟩
      · have he0 : e0 ∈ W := by simpa [h0] using W.smul_mem (v 0)⁻¹ hv0_mem
        exact ⟨he0, hsw0 ▸ hW ⟨swapGL, hsw, rfl⟩ e0 he0⟩
    rw [eq_top_iff]; intro x _
    rw [show x = x 0 • e0 + x 1 • e1 by ext i; fin_cases i <;> simp [e0, e1]]
    exact W.add_mem (W.smul_mem _ he_pair.1) (W.smul_mem _ he_pair.2)

/-- `monomialTwoSubgroup` is not Zariski connected. -/
theorem not_isZariskiConnected_monomialTwoSubgroup :
    ¬ IsZariskiConnected (glMatrixSet monomialTwoSubgroup) := by
  intro hc
  let U : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {A | matrixEval A (X (0, 1)) = matrixEval A 0} ∩ {A | matrixEval A (X (1, 0)) = matrixEval A 0}
  let V : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {A | matrixEval A (X (0, 0)) = matrixEval A 0} ∩ {A | matrixEval A (X (1, 1)) = matrixEval A 0}
  have hU : IsMatrixZariskiClosed U :=
    (isMatrixZariskiClosed_eq_of_poly _ _).inter (isMatrixZariskiClosed_eq_of_poly _ _)
  have hV : IsMatrixZariskiClosed V :=
    (isMatrixZariskiClosed_eq_of_poly _ _).inter (isMatrixZariskiClosed_eq_of_poly _ _)
  have hcov : glMatrixSet monomialTwoSubgroup ⊆ U ∪ V := fun _ ⟨_, hg, hEq⟩ ↦
    hEq ▸ hg.imp (fun h ↦ by simpa [U] using h) (fun h ↦ by simpa [V] using h)
  have hdisj : Disjoint (glMatrixSet monomialTwoSubgroup ∩ U)
      (glMatrixSet monomialTwoSubgroup ∩ V) := by
    refine Set.disjoint_left.2 fun _ ⟨⟨g, _, hAg⟩, hgU⟩ ⟨_, hgV⟩ ↦ ?_
    subst hAg
    have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) g.mul_inv
    simp only [U, V, Set.mem_inter_iff, Set.mem_ofPred_eq, matrixEval_X, matrixEval_zero] at hgU hgV
    simp [Matrix.mul_apply, hgU.1, hgV.1] at hm
  rcases hc.2 U V hU hV hcov hdisj with hUsub | hVsub
  · have hmem : (swapGL : Matrix (Fin 2) (Fin 2) ℝ) ∈ U :=
      hUsub ⟨swapGL, Or.inr ⟨by simp [swapGL, swapMat], by simp [swapGL, swapMat]⟩, rfl⟩
    simp [U, swapGL, swapMat] at hmem
  · have hmem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ V := hVsub ⟨1, monomialTwoSubgroup.one_mem, rfl⟩
    simp [V] at hmem

/-- `monomialTwoSubgroup` is not strongly irreducible despite acting irreducibly on `ℝ^2`. -/
theorem not_isStronglyIrreducible_monomialTwoSubgroup :
    ¬ IsStronglyIrreducible monomialTwoSubgroup := by
  intro hsi
  let diagTwo : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := {g : GL (Fin 2) ℝ | g 0 1 = 0 ∧ g 1 0 = 0}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {a b} ⟨ha01, ha10⟩ ⟨hb01, hb10⟩ ↦ by
        simp [Matrix.mul_apply, ha01, ha10, hb01, hb10]
      inv_mem' := fun {a} ha ↦ (inv_zero_entries_of_mul_eq_one a).1 ha }
  have hsw : swapGL ∈ monomialTwoSubgroup :=
    Or.inr ⟨by simp [swapGL, swapMat], by simp [swapGL, swapMat]⟩
  let φ : Bool → (monomialTwoSubgroup ⧸ diagTwo.subgroupOf monomialTwoSubgroup) :=
    fun b ↦ if b then QuotientGroup.mk ⟨swapGL, hsw⟩ else QuotientGroup.mk 1
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rcases g.property with hdiag | hoff
    · exact ⟨false, QuotientGroup.eq.2 <| by
        change ((1 : monomialTwoSubgroup)⁻¹ * g).val ∈ diagTwo; simpa [diagTwo] using hdiag⟩
    · exact ⟨true, QuotientGroup.eq.2 <| by
        change (swapGL⁻¹ * g.val) ∈ diagTwo
        simp [diagTwo, Matrix.mul_apply, hoff.1, hoff.2, swapGL, swapMat]⟩
  have : Finite (monomialTwoSubgroup ⧸ diagTwo.subgroupOf monomialTwoSubgroup) :=
    Finite.of_surjective φ hφ_surj
  have ⟨_, hirr⟩ := hsi diagTwo (fun _ hg ↦ Or.inl hg)
    (Subgroup.index_ne_zero_of_finite (H := diagTwo.subgroupOf monomialTwoSubgroup))
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e0}
  have hW : glMatrixSet diagTwo ⊆ stabilizerSubmodule W := by
    rintro _ ⟨g, ⟨_, hg10⟩, rfl⟩ v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Matrix.mulVec_smul]; refine Submodule.smul_mem W c ?_
    have heq : (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e0 = g 0 0 • e0 := by
      ext i; fin_cases i <;> simp [e0, Matrix.mulVec, dotProduct, hg10]
    exact heq ▸ W.smul_mem _ (Submodule.subset_span (Set.mem_singleton e0))
  rcases hirr W hW with hbot | htop
  · have := congrFun (hbot ▸ Submodule.subset_span rfl : e0 ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ))) 0
    simp [e0] at this
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (htop ▸ Submodule.mem_top : (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ∈ W)
    have := congrFun hc 1; simp [e0] at this

end Witnesses

end RealMatrix
