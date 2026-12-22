module

public import PaperLib.Analysis.CStarModelTheory.Bidual
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumGromovHausdorff
public import PaperLib.Analysis.OperatorSpace.CommutativeCompletelyPositive

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Kerr's Matricial and Complete Quantum Gromov–Hausdorff Distance

David Kerr's matrix-state-space refinement of Rieffel's quantum Gromov–Hausdorff distance
(*Matricial quantum Gromov–Hausdorff distance*, J. Funct. Anal. 205 (2003), 132–167). Replacing
scalar state spaces with the $k \times k$ matrix state spaces $\mathrm{UCP}(A, M_k(\mathbb{C}))$ of
unital completely positive maps retains complete order information across all matrix levels:

1. **Matrix State Space Monge–Kantorovich Metric**: `ExtendedLipSeminorm.ucpMongeKantorovichEDist`
   and `ucpMongeKantorovichDist` on `UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)`, comparison within a
   factor of $2$ with `L.selfAdjointUnitBall`, point separation under norm-density, a uniform
   $k$-independent diameter bound under `L.IsLipNorm`, and an isometric bijection at level $k = 1$
   with `(TauCeti.stateSpace A, L.mongeKantorovichEDist)`.
2. **Coordinate UCP Pullbacks on Couplings**: isometric embeddings `prodFstUCP` and `prodSndUCP`
   into `UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ)` for `L ∈ couplingLipSeminorms L_A L_B`.
3. **Order-$k$ Matricial and Complete Quantum Gromov–Hausdorff Distances**:
   `couplingUCPHausdorffEDist`, `matricialQuantumGromovHausdorffEDist`, and
   `completeQuantumGromovHausdorffEDist` (plus real-valued forms), monotonicity, uniform finiteness,
   symmetry, and state-space Gromov–Hausdorff comparison.
4. **Unital Completely Positive Splitting Estimates, Commutative Splittings, and Reflexivity**:
   quantitative $2 \gamma$ upper bounds on `completeQuantumGromovHausdorffDist` from Lip-contractive
   unital $*$-homomorphisms admitting unital completely positive splittings (and automatically from
   unital positive splittings out of $C(X, \mathbb{C})$ via Paulsen's theorem), reflexivity, and
   quantitative separation between `(ℂ × ℂ, twoPointLipSeminorm)` and `(ℂ, 0)`.

## Main declarations

* `CStarAlgebra.ExtendedLipSeminorm.ucpMongeKantorovichEDist`,
  `CStarAlgebra.ExtendedLipSeminorm.ucpMongeKantorovichDist`,
  `CStarAlgebra.ExtendedLipSeminorm.exists_ucpMongeKantorovichEDist_le`,
  `CStarAlgebra.ExtendedLipSeminorm.ucpMongeKantorovichEDist_eq_zero_iff`: matrix-state
  Monge–Kantorovich metric, uniform $k$-independent Lip-norm diameter bound, and separation.
* `CStarAlgebra.stateScalarUCP`, `CStarAlgebra.ucpMap_cstarMatrix_nonempty`,
  `CStarAlgebra.stateSpaceEquivUCPFinOne`,
  `CStarAlgebra.ExtendedLipSeminorm.ucpMongeKantorovichEDist_one_stateSpaceEquivUCPFinOne`:
  scalar-matrix state embeddings and level-$1$ isometric correspondence with `TauCeti.stateSpace A`.
* `CStarAlgebra.prodFstUCP`, `CStarAlgebra.prodSndUCP`,
  `CStarAlgebra.ExtendedLipSeminorm.ucpMongeKantorovichEDist_prodFstUCP`,
  `CStarAlgebra.ExtendedLipSeminorm.ucpMongeKantorovichEDist_prodSndUCP`: isometric coordinate UCP
  pullbacks under admissible couplings.
* `CStarAlgebra.couplingUCPHausdorffEDist`, `CStarAlgebra.matricialQuantumGromovHausdorffEDist`,
  `CStarAlgebra.matricialQuantumGromovHausdorffDist`,
  `CStarAlgebra.completeQuantumGromovHausdorffEDist`,
  `CStarAlgebra.completeQuantumGromovHausdorffDist`: order-$k$ matricial and complete quantum
  Gromov–Hausdorff distances, monotonicity, finiteness, and symmetry.
* `CStarAlgebra.completeQuantumGromovHausdorffEDist_le_of_ucp_splitting`,
  `CStarAlgebra.completeQuantumGromovHausdorffDist_le_of_ucp_splitting`,
  `CStarAlgebra.completeQuantumGromovHausdorffDist_le_of_continuousMap_splitting`,
  `CStarAlgebra.completeQuantumGromovHausdorffEDist_self`,
  `CStarAlgebra.completeQuantumGromovHausdorffDist_self`,
  `CStarAlgebra.completeQuantumGromovHausdorffDist_twoPoint_complex_mem_Icc`: UCP splitting bounds,
  Paulsen commutative splitting corollary, reflexivity, and two-point separation benchmark.

## References

* Tirthankar Bhattacharyya, Sushil Singla, *Sequences of operator algebras converging to odd
  spheres in the quantum Gromov-Hausdorff distance*, arXiv:2211.04321 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter WeakDual
open scoped ENNReal NNReal Topology Uniformity ComplexOrder ComplexStarModule CStarAlgebra

namespace CStarAlgebra

/-! ### 1. Matrix state spaces and the UCP Monge–Kantorovich metric -/

private lemma subsingleton_cstarMatrix_fin_zero :
    Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
  ⟨fun M N ↦ by ext i; exact i.elim0⟩

namespace ExtendedLipSeminorm

section UCPMetric
variable {A : Type*} [CStarAlgebra A]

/-- The **level-$k$ matricial Monge–Kantorovich extended pseudometric**
$\rho_{L, k}(\varphi, \psi) = \sup\{\|\varphi(a) - \psi(a)\|_{M_k(\mathbb{C})} : L(a) \le 1\}$
on unital completely positive maps `UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)`. -/
def ucpMongeKantorovichEDist (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) : ℝ≥0∞ :=
  sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.closedUnitBall)

/-- Definitional characterization of `ExtendedLipSeminorm.ucpMongeKantorovichEDist`. -/
theorem ucpMongeKantorovichEDist_def (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k φ ψ =
      sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.closedUnitBall) := by rfl

/-- The **real-valued level-$k$ matricial Monge–Kantorovich distance** on
`UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)`. -/
def ucpMongeKantorovichDist (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) : ℝ :=
  (L.ucpMongeKantorovichEDist k φ ψ).toReal

/-- Definitional characterization of `ExtendedLipSeminorm.ucpMongeKantorovichDist`. -/
theorem ucpMongeKantorovichDist_def (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichDist k φ ψ = (L.ucpMongeKantorovichEDist k φ ψ).toReal := by rfl

/-- Nonnegativity of `ExtendedLipSeminorm.ucpMongeKantorovichDist`. -/
theorem ucpMongeKantorovichDist_nonneg (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    0 ≤ L.ucpMongeKantorovichDist k φ ψ := ENNReal.toReal_nonneg

/-- Matrix-norm differences on `L.closedUnitBall` are bounded above by
`L.ucpMongeKantorovichEDist k φ ψ`. -/
theorem nnnorm_sub_apply_le_ucpMongeKantorovichEDist {L : ExtendedLipSeminorm A} {k : ℕ}
    {φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)} {a : A} (ha : a ∈ L.closedUnitBall) :
    (‖φ a - ψ a‖₊ : ℝ≥0∞) ≤ L.ucpMongeKantorovichEDist k φ ψ := le_sSup ⟨a, ha, rfl⟩

/-- Reflexivity $\rho_{L, k}(\varphi, \varphi) = 0$ of `ucpMongeKantorovichEDist`. -/
@[simp, grind =] theorem ucpMongeKantorovichEDist_self (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k φ φ = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨_, _, rfl⟩; simp

/-- Reflexivity of `ExtendedLipSeminorm.ucpMongeKantorovichDist`. -/
@[simp, grind =] theorem ucpMongeKantorovichDist_self (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichDist k φ φ = 0 := by simp [ucpMongeKantorovichDist_def]

/-- Symmetry $\rho_{L, k}(\varphi, \psi) = \rho_{L, k}(\psi, \varphi)$ of
`ucpMongeKantorovichEDist`. -/
theorem ucpMongeKantorovichEDist_comm (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k φ ψ = L.ucpMongeKantorovichEDist k ψ φ := by
  have h : (fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) = (fun a : A ↦ (‖ψ a - φ a‖₊ : ℝ≥0∞)) := by
    ext a; rw [← nnNorm_neg, neg_sub]
  rw [ucpMongeKantorovichEDist_def, ucpMongeKantorovichEDist_def, h]

/-- Symmetry of `ExtendedLipSeminorm.ucpMongeKantorovichDist`. -/
theorem ucpMongeKantorovichDist_comm (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichDist k φ ψ = L.ucpMongeKantorovichDist k ψ φ := by
  rw [ucpMongeKantorovichDist_def, ucpMongeKantorovichDist_def, ucpMongeKantorovichEDist_comm]

/-- Triangle inequality $\rho_{L, k}(\varphi, \chi) \le \rho_{L, k}(\varphi, \psi) +
\rho_{L, k}(\psi, \chi)$. -/
theorem ucpMongeKantorovichEDist_triangle (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ χ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k φ χ ≤
      L.ucpMongeKantorovichEDist k φ ψ + L.ucpMongeKantorovichEDist k ψ χ := by
  refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩; dsimp only
  have h1 : ‖φ a - χ a‖₊ ≤ ‖φ a - ψ a‖₊ + ‖ψ a - χ a‖₊ := by
    simpa [sub_add_sub_cancel] using nnNorm_add_le (φ a - ψ a) (ψ a - χ a)
  exact (mod_cast h1 : (‖φ a - χ a‖₊ : ℝ≥0∞) ≤ _).trans
    (add_le_add (nnnorm_sub_apply_le_ucpMongeKantorovichEDist ha)
      (nnnorm_sub_apply_le_ucpMongeKantorovichEDist ha))

/-- Lipschitz pairing estimate for UCP maps: whenever `0 < L a` and `L a < ⊤`,
`‖φ a - ψ a‖₊ ≤ L a * L.ucpMongeKantorovichEDist k φ ψ`. -/
theorem nnnorm_sub_apply_le_mul_ucpMongeKantorovichEDist (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) {a : A} (ha_pos : 0 < L a)
    (ha_top : L a < ⊤) :
    (‖φ a - ψ a‖₊ : ℝ≥0∞) ≤ L a * L.ucpMongeKantorovichEDist k φ ψ := by
  set r : ℝ≥0 := (L a).toNNReal
  have hr_coe : (r : ℝ≥0∞) = L a := ENNReal.coe_toNNReal ha_top.ne
  have hr_pos : 0 < r := by exact_mod_cast hr_coe.symm ▸ ha_pos
  have hrc_ne : ((r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hr_pos.ne')
  let b : A := (((r : ℝ) : ℂ)⁻¹) • a
  have hnorm_r : ‖((r : ℝ) : ℂ)‖₊ = r := by ext; simp
  have hb : b ∈ L.closedUnitBall := by
    rw [mem_closedUnitBall_iff, L.map_smul, nnNorm_inv, hnorm_r, ENNReal.coe_inv hr_pos.ne',
      hr_coe, ENNReal.inv_mul_cancel ha_pos.ne' ha_top.ne]
  have hab : a = ((r : ℝ) : ℂ) • b := by simp [b, smul_smul, mul_inv_cancel₀ hrc_ne]
  have hmap : φ a - ψ a = ((r : ℝ) : ℂ) • (φ b - ψ b) := by
    rw [hab, LinearMapClass.map_smul φ, LinearMapClass.map_smul ψ, smul_sub]
  rw [hmap, nnNorm_smul, hnorm_r, ENNReal.coe_mul, hr_coe]
  exact mul_le_mul_right (nnnorm_sub_apply_le_ucpMongeKantorovichEDist hb) (L a)

/-- At matrix level `k = 0`, `CStarMatrix (Fin 0) (Fin 0) ℂ` is trivial, so
`L.ucpMongeKantorovichEDist 0 φ ψ = 0`. -/
@[simp, grind =] theorem ucpMongeKantorovichEDist_zero_level (L : ExtendedLipSeminorm A)
    (φ ψ : UCPMap A (CStarMatrix (Fin 0) (Fin 0) ℂ)) :
    L.ucpMongeKantorovichEDist 0 φ ψ = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨a, _, rfl⟩
  simp [@Subsingleton.elim _ subsingleton_cstarMatrix_fin_zero (φ a) (ψ a)]

/-- If `L.ucpMongeKantorovichEDist k φ ψ < ⊤` and `L a = 0`, then `φ a = ψ a`. -/
theorem apply_eq_of_ucpMongeKantorovichEDist_lt_top (L : ExtendedLipSeminorm A) {k : ℕ}
    {φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)}
    (hdist : L.ucpMongeKantorovichEDist k φ ψ < ⊤) {a : A} (ha : L a = 0) :
    φ a = ψ a := by
  by_contra hne
  have hnn_ne : (‖φ a - ψ a‖₊ : ℝ≥0∞) ≠ 0 := by simp [sub_ne_zero.mpr hne]
  obtain ⟨n : ℕ, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hdist.ne hnn_ne).ne
  have hle := nnnorm_sub_apply_le_ucpMongeKantorovichEDist (φ := φ) (ψ := ψ)
    (show (n : ℂ) • a ∈ L.closedUnitBall by simp [ha])
  have h1 : (‖φ ((n : ℂ) • a) - ψ ((n : ℂ) • a)‖₊ : ℝ≥0∞) =
      (n : ℝ≥0∞) * (‖φ a - ψ a‖₊ : ℝ≥0∞) := by
    rw [LinearMapClass.map_smul φ, LinearMapClass.map_smul ψ, ← smul_sub, nnNorm_smul,
      ENNReal.coe_mul]
    simp
  exact not_lt_of_ge (h1 ▸ hle)
    ((ENNReal.div_lt_iff (Or.inl hnn_ne) (Or.inl ENNReal.coe_ne_top)).mp hn)

/-- Point separation on `UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)`: when `L.lipschitzSubmodule` is
norm-dense in `A`, `L.ucpMongeKantorovichEDist k φ ψ = 0` if and only if `φ = ψ`. -/
theorem ucpMongeKantorovichEDist_eq_zero_iff {L : ExtendedLipSeminorm A}
    (hdense : Dense (L.lipschitzSubmodule : Set A)) {k : ℕ}
    {φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)} :
    L.ucpMongeKantorovichEDist k φ ψ = 0 ↔ φ = ψ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ L.ucpMongeKantorovichEDist_self k φ⟩
  have htop : L.ucpMongeKantorovichEDist k φ ψ < ⊤ := by rw [h0]; exact ENNReal.zero_lt_top
  have heq_on : EqOn φ.toContinuousLinearMap ψ.toContinuousLinearMap
      (L.lipschitzSubmodule : Set A) := fun a ha ↦ by
    have ha' : L a < ⊤ := ha
    rcases eq_zero_or_pos (L a) with ha0 | hapos
    · exact apply_eq_of_ucpMongeKantorovichEDist_lt_top L htop ha0
    · have hle := nnnorm_sub_apply_le_mul_ucpMongeKantorovichEDist L k φ ψ hapos ha'
      rwa [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero, sub_eq_zero]
        at hle
  have heq_univ : EqOn φ.toContinuousLinearMap ψ.toContinuousLinearMap univ := by
    rw [← hdense.closure_eq]
    exact heq_on.closure φ.toContinuousLinearMap.continuous ψ.toContinuousLinearMap.continuous
  exact UCPMap.ext fun a ↦ heq_univ (mem_univ a)

/-- The `PseudoEMetricSpace` structure on `UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)` induced by
`L.ucpMongeKantorovichEDist k`. -/
@[instance_reducible]
def ucpPseudoEMetricSpace (L : ExtendedLipSeminorm A) (k : ℕ) :
    PseudoEMetricSpace (UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  PseudoEMetricSpace.ofEDist (L.ucpMongeKantorovichEDist k) (L.ucpMongeKantorovichEDist_self k)
    (L.ucpMongeKantorovichEDist_comm k) (L.ucpMongeKantorovichEDist_triangle k)

/-- The `EMetricSpace` structure on `UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)` induced by
`L.ucpMongeKantorovichEDist k` when `L.lipschitzSubmodule` is norm-dense. -/
@[instance_reducible]
def ucpEMetricSpace {L : ExtendedLipSeminorm A}
    (hdense : Dense (L.lipschitzSubmodule : Set A)) (k : ℕ) :
    EMetricSpace (UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  { L.ucpPseudoEMetricSpace k with
    eq_of_edist_eq_zero := (L.ucpMongeKantorovichEDist_eq_zero_iff hdense).mp }

/-- Lower comparison with the self-adjoint Lip-unit ball: the supremum over `L.selfAdjointUnitBall`
is at most `L.ucpMongeKantorovichEDist k φ ψ`. -/
theorem sSup_selfAdjointUnitBall_le_ucpMongeKantorovichEDist (L : ExtendedLipSeminorm A) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) ≤
      L.ucpMongeKantorovichEDist k φ ψ :=
  sSup_le fun _ ⟨_, ha, h⟩ ↦ h ▸ nnnorm_sub_apply_le_ucpMongeKantorovichEDist ha.2

/-- Upper comparison with the self-adjoint Lip-unit ball: by Cartesian decomposition into real and
imaginary parts, `L.ucpMongeKantorovichEDist k φ ψ` is at most twice the supremum over
`L.selfAdjointUnitBall`. -/
theorem ucpMongeKantorovichEDist_le_two_mul_sSup_selfAdjointUnitBall (L : ExtendedLipSeminorm A)
    (k : ℕ) (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k φ ψ ≤
      2 * sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) := by
  rw [two_mul]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩; dsimp only
  have hre_mem : (ℜ a : A) ∈ L.selfAdjointUnitBall :=
    ⟨(ℜ a).property, (L.map_realPart_le a).trans ha⟩
  have him_mem : (ℑ a : A) ∈ L.selfAdjointUnitBall :=
    ⟨(ℑ a).property, (L.map_imaginaryPart_le a).trans ha⟩
  have hdecomp : φ a - ψ a =
      (φ (ℜ a : A) - ψ (ℜ a : A)) + Complex.I • (φ (ℑ a : A) - ψ (ℑ a : A)) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
    rw [map_add, map_add, LinearMapClass.map_smul φ, LinearMapClass.map_smul ψ, smul_sub]
    abel
  have hnn : ‖φ a - ψ a‖₊ ≤ ‖φ (ℜ a : A) - ψ (ℜ a : A)‖₊ + ‖φ (ℑ a : A) - ψ (ℑ a : A)‖₊ := by
    rw [hdecomp]
    refine (nnNorm_add_le _ _).trans ?_
    rw [nnNorm_smul, Complex.nnNorm_I, one_mul]
  calc (‖φ a - ψ a‖₊ : ℝ≥0∞)
      ≤ ((‖φ (ℜ a : A) - ψ (ℜ a : A)‖₊ + ‖φ (ℑ a : A) - ψ (ℑ a : A)‖₊ : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr hnn
    _ = (‖φ (ℜ a : A) - ψ (ℜ a : A)‖₊ : ℝ≥0∞) + (‖φ (ℑ a : A) - ψ (ℑ a : A)‖₊ : ℝ≥0∞) :=
        ENNReal.coe_add _ _
    _ ≤ sSup ((fun b : A ↦ (‖φ b - ψ b‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) +
          sSup ((fun b : A ↦ (‖φ b - ψ b‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) :=
        add_le_add (le_sSup ⟨(ℜ a : A), hre_mem, rfl⟩) (le_sSup ⟨(ℑ a : A), him_mem, rfl⟩)

end UCPMetric

section LipNormDiameter
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Uniform $k$-independent matrix-state diameter bound**: if `L` is a Lip-norm on a unital
$C^*$-algebra `A`, there exists `D : ℝ≥0` independent of `k`, `φ`, and `ψ` such that
`L.ucpMongeKantorovichEDist k φ ψ ≤ D` for all `k : ℕ` and all
`φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)`. -/
theorem exists_ucpMongeKantorovichEDist_le {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) :
    ∃ D : ℝ≥0, ∀ (k : ℕ) (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)),
      L.ucpMongeKantorovichEDist k φ ψ ≤ D := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨0, fun k φ ψ ↦ ?_⟩
    rw [ucpMongeKantorovichEDist_def]
    refine sSup_le ?_; rintro _ ⟨a, _, rfl⟩; simp [Subsingleton.elim a 0]
  · obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := A)
    have htb := L.totallyBounded_of_isCompactQuantumMetric hL.isCompactQuantumMetric hμ
    obtain ⟨C, hC⟩ := htb.isBounded.subset_closedBall (0 : A)
    let R : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
    refine ⟨4 * R, fun k φ ψ ↦ ?_⟩
    have hsa_le : sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) ≤
        ((2 * R : ℝ≥0) : ℝ≥0∞) := by
      refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩; dsimp only
      set x : A := a - μ a • (1 : A)
      have hx_mem : x ∈ Metric.closedBall (0 : A) C := hC ⟨a, ha, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx_mem
      have hxR : ‖x‖ ≤ R := hx_mem.trans (le_max_left C 0)
      have hdiff : φ a - ψ a = φ x - ψ x := by
        simp only [x, map_sub, LinearMapClass.map_smul, UCPMap.map_one]; abel
      have hnorm : ‖φ a - ψ a‖ ≤ (2 * R : ℝ≥0) := by
        rw [hdiff]
        calc ‖φ x - ψ x‖ ≤ ‖φ x‖ + ‖ψ x‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖x‖ := add_le_add (φ.norm_apply_le x) (ψ.norm_apply_le x)
          _ ≤ (R : ℝ) + R := add_le_add hxR hxR
          _ = ((2 * R : ℝ≥0) : ℝ) := by push_cast; ring
      exact ENNReal.coe_le_coe.mpr hnorm
    calc L.ucpMongeKantorovichEDist k φ ψ
        ≤ 2 * sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) :=
          L.ucpMongeKantorovichEDist_le_two_mul_sSup_selfAdjointUnitBall k φ ψ
      _ ≤ 2 * ((2 * R : ℝ≥0) : ℝ≥0∞) := mul_le_mul_right hsa_le 2
      _ = ((4 * R : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; congr 1; ring

/-- For any Lip-norm `L` on `A`, `L.ucpMongeKantorovichEDist k φ ψ` is finite (`< ⊤`). -/
theorem ucpMongeKantorovichEDist_lt_top {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) (k : ℕ)
    (φ ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k φ ψ < ⊤ := by
  obtain ⟨D, hD⟩ := exists_ucpMongeKantorovichEDist_le hL
  exact (hD k φ ψ).trans_lt ENNReal.coe_lt_top

/-- Triangle inequality for the real-valued `ucpMongeKantorovichDist` under `L.IsLipNorm`. -/
theorem ucpMongeKantorovichDist_triangle {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) (k : ℕ)
    (φ ψ χ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichDist k φ χ ≤
      L.ucpMongeKantorovichDist k φ ψ + L.ucpMongeKantorovichDist k ψ χ := by
  have h1 := (L.ucpMongeKantorovichEDist_lt_top hL k φ ψ).ne
  have h2 := (L.ucpMongeKantorovichEDist_lt_top hL k ψ χ).ne
  rw [ucpMongeKantorovichDist_def, ucpMongeKantorovichDist_def, ucpMongeKantorovichDist_def,
    ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (L.ucpMongeKantorovichEDist_triangle k φ ψ χ)

end LipNormDiameter

end ExtendedLipSeminorm

/-! ### Level-$1$ correspondence with `TauCeti.stateSpace` and general-$k$ inhabitation -/

section StateSpaceCorrespondence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def evalUnitStarAlgHom : C(Unit, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun f := f ()
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private def scalarMatrixStarAlgHom (k : ℕ) : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ where
  toFun c := c • 1
  map_one' := one_smul ℂ 1
  map_mul' c d := by rw [smul_mul_smul_comm, one_mul, mul_smul]
  map_zero' := zero_smul ℂ 1
  map_add' c d := add_smul c d 1
  commutes' c := (Algebra.algebraMap_eq_smul_one c).symm
  map_star' c := by rw [star_smul, star_one]

private def statePositiveMapUnit (φ : TauCeti.stateSpace A) : A →ₚ[ℂ] C(Unit, ℂ) :=
  PositiveLinearMap.mk₀
    { toFun a := ContinuousMap.const Unit (φ.val a)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    fun _ ha ↦ ContinuousMap.nonneg_iff.mpr fun _ ↦ TauCeti.map_nonneg_of_mem_stateSpace
        φ.property ha

private lemma statePositiveMapUnit_apply (φ : TauCeti.stateSpace A) (a : A) :
    statePositiveMapUnit φ a = ContinuousMap.const Unit (φ.val a) := rfl

private def stateToUCPComplex (φ : TauCeti.stateSpace A) : UCPMap A ℂ :=
  (UCPMap.ofStarAlgHom evalUnitStarAlgHom).comp
    (UCPMap.ofCompletelyPositiveMap
      (statePositiveMapUnit φ).toCompletelyPositiveMapOfContinuousMapTarget
      (by
        rw [PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapTarget_apply,
          statePositiveMapUnit_apply, TauCeti.map_one_of_mem_stateSpace φ.property]
        rfl))

private lemma stateToUCPComplex_apply (φ : TauCeti.stateSpace A) (a : A) :
    stateToUCPComplex φ a = φ.val a := by
  simp [stateToUCPComplex, evalUnitStarAlgHom, statePositiveMapUnit_apply]; rfl

/-- Embed a scalar state `φ : TauCeti.stateSpace A` into `UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)`
via scalar multiples of the $k \times k$ identity matrix (`a ↦ φ a • 1`). -/
def stateScalarUCP (k : ℕ) (φ : TauCeti.stateSpace A) :
    UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ) :=
  (UCPMap.ofStarAlgHom (scalarMatrixStarAlgHom k)).comp (stateToUCPComplex φ)

/-- Evaluation formula for `stateScalarUCP`. -/
@[simp, grind =] theorem stateScalarUCP_apply (k : ℕ) (φ : TauCeti.stateSpace A) (a : A) :
    stateScalarUCP k φ a = φ.val a • (1 : CStarMatrix (Fin k) (Fin k) ℂ) := by
  simp [stateScalarUCP, scalarMatrixStarAlgHom, stateToUCPComplex_apply]

/-- On any nontrivial unital $C^*$-algebra `A`, the matrix state space
`UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)` is nonempty for every `k : ℕ`. -/
theorem ucpMap_cstarMatrix_nonempty [Nontrivial A] (k : ℕ) :
    Nonempty (UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) := by
  obtain ⟨φ, hφ⟩ := TauCeti.stateSpace_nonempty (A := A)
  exact ⟨stateScalarUCP k ⟨φ, hφ⟩⟩

variable (A) in
/-- **Canonical bijection between `TauCeti.stateSpace A` and level-$1$ UCP maps**
`UCPMap A (CStarMatrix (Fin 1) (Fin 1) ℂ)`, identifying states with $1 \times 1$ matrix states via
Paulsen's commutative-target theorem and `CStarMatrix.toOneByOne`. -/
def stateSpaceEquivUCPFinOne :
    TauCeti.stateSpace A ≃ UCPMap A (CStarMatrix (Fin 1) (Fin 1) ℂ) where
  toFun φ := (UCPMap.ofStarAlgHom (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toStarAlgHom).comp
    (stateToUCPComplex φ)
  invFun ψ :=
    let ψ₀ : UCPMap A ℂ :=
      (UCPMap.ofStarAlgHom (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.toStarAlgHom).comp ψ
    ⟨StrongDual.toWeakDual ψ₀.toContinuousLinearMap,
      TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ψ₀.map_nonneg ha, ψ₀.map_one⟩⟩
  left_inv φ := by
    apply Subtype.ext
    refine DFunLike.ext _ _ fun a ↦ ?_
    change (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
      (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (stateToUCPComplex φ a)) = φ.val a
    rw [(CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm_apply_apply, stateToUCPComplex_apply]
  right_inv ψ := UCPMap.ext fun a ↦ by
    change CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (stateToUCPComplex _ a) = ψ a
    rw [stateToUCPComplex_apply]
    exact (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).apply_symm_apply (ψ a)

/-- Forward evaluation of `stateSpaceEquivUCPFinOne`. -/
@[simp, grind =] theorem stateSpaceEquivUCPFinOne_apply (φ : TauCeti.stateSpace A) (a : A) :
    stateSpaceEquivUCPFinOne A φ a = CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (φ.val a) := by
  simp [stateSpaceEquivUCPFinOne, stateToUCPComplex_apply]; rfl

/-- Entrywise evaluation of `(stateSpaceEquivUCPFinOne A).symm`. -/
@[simp, grind =] theorem stateSpaceEquivUCPFinOne_symm_apply
    (ψ : UCPMap A (CStarMatrix (Fin 1) (Fin 1) ℂ)) (a : A) :
    ((stateSpaceEquivUCPFinOne A).symm ψ).val a =
      (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm (ψ a) := by
  rfl

/-- **Level-$1$ Monge–Kantorovich isometry**: `stateSpaceEquivUCPFinOne A` is an isometry from
`(TauCeti.stateSpace A, L.mongeKantorovichEDist)` onto
`(UCPMap A (CStarMatrix (Fin 1) (Fin 1) ℂ), L.ucpMongeKantorovichEDist 1)`. -/
theorem ExtendedLipSeminorm.ucpMongeKantorovichEDist_one_stateSpaceEquivUCPFinOne
    (L : ExtendedLipSeminorm A) (φ₁ φ₂ : TauCeti.stateSpace A) :
    L.ucpMongeKantorovichEDist 1 (stateSpaceEquivUCPFinOne A φ₁) (stateSpaceEquivUCPFinOne A φ₂) =
      L.mongeKantorovichEDist φ₁.val φ₂.val := by
  set e := CStarMatrix.toOneByOne (Fin 1) ℂ ℂ
  have hfun : (fun a : A ↦ (‖stateSpaceEquivUCPFinOne A φ₁ a -
        stateSpaceEquivUCPFinOne A φ₂ a‖₊ : ℝ≥0∞)) =
      fun a : A ↦ (‖φ₁.val a - φ₂.val a‖₊ : ℝ≥0∞) := by
    ext a
    simp only [stateSpaceEquivUCPFinOne_apply, ENNReal.coe_inj]
    change ‖e.toStarAlgHom (φ₁.val a) - e.toStarAlgHom (φ₂.val a)‖₊ = ‖φ₁.val a - φ₂.val a‖₊
    rw [← map_sub e.toStarAlgHom]
    exact NNReal.eq (NonUnitalStarAlgHom.norm_map e.toStarAlgHom e.injective
      (φ₁.val a - φ₂.val a))
  rw [ExtendedLipSeminorm.ucpMongeKantorovichEDist_def,
    ExtendedLipSeminorm.mongeKantorovichEDist_def, hfun]

/-- Inverse level-$1$ Monge–Kantorovich isometry for `(stateSpaceEquivUCPFinOne A).symm`. -/
theorem ExtendedLipSeminorm.mongeKantorovichEDist_stateSpaceEquivUCPFinOne_symm
    (L : ExtendedLipSeminorm A) (ψ₁ ψ₂ : UCPMap A (CStarMatrix (Fin 1) (Fin 1) ℂ)) :
    L.mongeKantorovichEDist ((stateSpaceEquivUCPFinOne A).symm ψ₁).val
        ((stateSpaceEquivUCPFinOne A).symm ψ₂).val =
      L.ucpMongeKantorovichEDist 1 ψ₁ ψ₂ := by
  conv_rhs =>
    rw [← (stateSpaceEquivUCPFinOne A).apply_symm_apply ψ₁,
      ← (stateSpaceEquivUCPFinOne A).apply_symm_apply ψ₂]
  exact (L.ucpMongeKantorovichEDist_one_stateSpaceEquivUCPFinOne _ _).symm

end StateSpaceCorrespondence

/-! ### 2. Coordinate UCP pullbacks on `A × B` and isometric embedding -/

section Pullbacks

/-- Pullback of a level-$k$ UCP map `φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)` along
`StarAlgHom.fst ℂ A B`. -/
def prodFstUCP (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    (φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ) :=
  φ.comp (UCPMap.ofStarAlgHom (StarAlgHom.fst ℂ A B))

/-- Definitional characterization of `prodFstUCP`. -/
theorem prodFstUCP_def (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    (φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    prodFstUCP A B φ = φ.comp (UCPMap.ofStarAlgHom (StarAlgHom.fst ℂ A B)) := by rfl

/-- Evaluation formula for `prodFstUCP`. -/
@[simp, grind =] theorem prodFstUCP_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    (φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) (p : A × B) :
    prodFstUCP A B φ p = φ p.1 := by rfl

/-- Pullback of a level-$k$ UCP map `ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)` along
`StarAlgHom.snd ℂ A B`. -/
def prodSndUCP (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    (ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)) :
    UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ) :=
  ψ.comp (UCPMap.ofStarAlgHom (StarAlgHom.snd ℂ A B))

/-- Definitional characterization of `prodSndUCP`. -/
theorem prodSndUCP_def (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    (ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)) :
    prodSndUCP A B ψ = ψ.comp (UCPMap.ofStarAlgHom (StarAlgHom.snd ℂ A B)) := by rfl

/-- Evaluation formula for `prodSndUCP`. -/
@[simp, grind =] theorem prodSndUCP_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {k : ℕ}
    (ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)) (p : A × B) :
    prodSndUCP A B ψ p = ψ p.2 := by rfl

end Pullbacks

namespace ExtendedLipSeminorm

section UCPPullbackIsometry
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Pullback along `prodFstUCP A B` is isometric for `ucpMongeKantorovichEDist` whenever
`∀ a, (⨅ b, L (a, b)) = L_A a` holds. -/
theorem ucpMongeKantorovichEDist_prodFstUCP_of_iInf_eq {L_A : ExtendedLipSeminorm A}
    {L : ExtendedLipSeminorm (A × B)} (hquot : ∀ a : A, (⨅ b : B, L (a, b)) = L_A a) (k : ℕ)
    (φ₁ φ₂ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k (prodFstUCP A B φ₁) (prodFstUCP A B φ₂) =
      L_A.ucpMongeKantorovichEDist k φ₁ φ₂ := by
  refine le_antisymm ?_ ?_
  · rw [ucpMongeKantorovichEDist_def]; refine sSup_le ?_
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩; simp only [prodFstUCP_apply]
    exact nnnorm_sub_apply_le_ucpMongeKantorovichEDist
      (mem_closedUnitBall_iff.mpr (by rw [← hquot a]; exact (iInf_le _ b).trans hp))
  · rw [ucpMongeKantorovichEDist_def]; refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩; dsimp only
    rcases eq_or_ne (φ₁ a - φ₂ a) 0 with h0 | hne
    · simp [h0]
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      rcases le_or_gt r 0 with hr0 | _
      · exact (nonpos_iff_eq_zero.mp hr0) ▸ bot_le
      · set t : ℝ≥0 := r.toNNReal / ‖φ₁ a - φ₂ a‖₊
        have hr_coe : (r.toNNReal : ℝ≥0∞) = r :=
          ENNReal.coe_toNNReal (hr.trans_le ENNReal.coe_lt_top.le).ne
        have htn : (‖((t : ℝ) : ℂ)‖₊ : ℝ≥0∞) = t := by congr 1; ext; simp
        have ht_lt_one : (t : ℝ≥0∞) < 1 := by
          rw [ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hne), hr_coe]
          exact ENNReal.div_lt_of_lt_mul (by simpa using hr)
        have hLA_lt : L_A (((t : ℝ) : ℂ) • a) < 1 := by
          rw [L_A.map_smul, htn]
          exact (mul_le_mul_right ha _).trans_lt (by simpa using ht_lt_one)
        rw [← hquot (((t : ℝ) : ℂ) • a), iInf_lt_iff] at hLA_lt
        obtain ⟨b, hb⟩ := hLA_lt
        have hle := L.nnnorm_sub_apply_le_ucpMongeKantorovichEDist
          (φ := prodFstUCP A B φ₁) (ψ := prodFstUCP A B φ₂)
          (a := (((t : ℝ) : ℂ) • a, b)) hb.le
        have hval : (‖prodFstUCP A B φ₁ (((t : ℝ) : ℂ) • a, b) -
            prodFstUCP A B φ₂ (((t : ℝ) : ℂ) • a, b)‖₊ : ℝ≥0∞) = r := by
          simp only [prodFstUCP_apply, LinearMapClass.map_smul, ← smul_sub, nnNorm_smul,
            ENNReal.coe_mul]
          rw [htn, ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hne), hr_coe]
          exact ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hne))
            ENNReal.coe_ne_top
        exact hval ▸ hle

/-- Pullback along `prodSndUCP A B` is isometric for `ucpMongeKantorovichEDist` whenever
`∀ b, (⨅ a, L (a, b)) = L_B b` holds. -/
theorem ucpMongeKantorovichEDist_prodSndUCP_of_iInf_eq {L_B : ExtendedLipSeminorm B}
    {L : ExtendedLipSeminorm (A × B)} (hquot : ∀ b : B, (⨅ a : A, L (a, b)) = L_B b) (k : ℕ)
    (ψ₁ ψ₂ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k (prodSndUCP A B ψ₁) (prodSndUCP A B ψ₂) =
      L_B.ucpMongeKantorovichEDist k ψ₁ ψ₂ := by
  let Lswap : ExtendedLipSeminorm (B × A) :=
    { toFun p := L (p.2, p.1), map_zero' := L.map_zero,
      map_add_le' p q := L.map_add_le (p.2, p.1) (q.2, q.1),
      map_smul_eq_mul' c p := L.map_smul c (p.2, p.1), map_star' p := L.map_star (p.2, p.1) }
  rw [← ucpMongeKantorovichEDist_prodFstUCP_of_iInf_eq (L := Lswap) hquot k ψ₁ ψ₂,
    ucpMongeKantorovichEDist_def, ucpMongeKantorovichEDist_def]
  congr 1; ext r; exact ⟨fun ⟨⟨a, b⟩, hp, hr⟩ ↦ ⟨(b, a), hp, hr⟩,
    fun ⟨⟨b, a⟩, hp, hr⟩ ↦ ⟨(a, b), hp, hr⟩⟩

/-- For any admissible coupling `L ∈ couplingLipSeminorms L_A L_B`, `prodFstUCP A B` is isometric
with respect to `ucpMongeKantorovichEDist`. -/
theorem ucpMongeKantorovichEDist_prodFstUCP [PartialOrder A] [PartialOrder B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) (k : ℕ)
    (φ₁ φ₂ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k (prodFstUCP A B φ₁) (prodFstUCP A B φ₂) =
      L_A.ucpMongeKantorovichEDist k φ₁ φ₂ :=
  ucpMongeKantorovichEDist_prodFstUCP_of_iInf_eq
    (isCouplingLipSeminorm_iff.mp (mem_couplingLipSeminorms_iff.mp hL)).2.1 k φ₁ φ₂

/-- For any admissible coupling `L ∈ couplingLipSeminorms L_A L_B`, `prodSndUCP A B` is isometric
with respect to `ucpMongeKantorovichEDist`. -/
theorem ucpMongeKantorovichEDist_prodSndUCP [PartialOrder A] [PartialOrder B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) (k : ℕ)
    (ψ₁ ψ₂ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)) :
    L.ucpMongeKantorovichEDist k (prodSndUCP A B ψ₁) (prodSndUCP A B ψ₂) =
      L_B.ucpMongeKantorovichEDist k ψ₁ ψ₂ :=
  ucpMongeKantorovichEDist_prodSndUCP_of_iInf_eq
    (isCouplingLipSeminorm_iff.mp (mem_couplingLipSeminorms_iff.mp hL)).2.2 k ψ₁ ψ₂

end UCPPullbackIsometry

end ExtendedLipSeminorm

/-! ### 3. Order-$k$ matricial and complete quantum Gromov–Hausdorff distances -/

section CouplingHausdorff
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Hausdorff extended distance at matrix level `k` between the pulled-back matrix state spaces
`Set.range (prodFstUCP A B (k := k))` and `Set.range (prodSndUCP A B (k := k))` inside
`(UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ), L.ucpMongeKantorovichEDist k)`. -/
def couplingUCPHausdorffEDist (L : ExtendedLipSeminorm (A × B)) (k : ℕ) : ℝ≥0∞ :=
  @Metric.hausdorffEDist (UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ))
    (L.ucpPseudoEMetricSpace k)
    (Set.range (prodFstUCP A B (k := k))) (Set.range (prodSndUCP A B (k := k)))

/-- Definitional characterization of `couplingUCPHausdorffEDist`. -/
theorem couplingUCPHausdorffEDist_def (L : ExtendedLipSeminorm (A × B)) (k : ℕ) :
    couplingUCPHausdorffEDist L k =
      @Metric.hausdorffEDist (UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ))
        (L.ucpPseudoEMetricSpace k)
        (Set.range (prodFstUCP A B (k := k))) (Set.range (prodSndUCP A B (k := k))) := by rfl

/-- Symmetric matching criterion bounding `couplingUCPHausdorffEDist L k` from above by `r`. -/
theorem couplingUCPHausdorffEDist_le_of_forall (L : ExtendedLipSeminorm (A × B)) (k : ℕ) {r : ℝ≥0∞}
    (hAB : ∀ φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ),
      ∃ ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ),
        L.ucpMongeKantorovichEDist k (prodFstUCP A B φ) (prodSndUCP A B ψ) ≤ r)
    (hBA : ∀ ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ),
      ∃ φ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ),
        L.ucpMongeKantorovichEDist k (prodSndUCP A B ψ) (prodFstUCP A B φ) ≤ r) :
    couplingUCPHausdorffEDist L k ≤ r :=
  @Metric.hausdorffEDist_le_of_mem_edist _ (L.ucpPseudoEMetricSpace k) _ _ r
    (fun _ ⟨φ, hφ⟩ ↦ let ⟨ψ, hψ⟩ := hAB φ; ⟨prodSndUCP A B ψ, mem_range_self ψ, hφ ▸ hψ⟩)
    (fun _ ⟨ψ, hψ⟩ ↦ let ⟨φ, hφ⟩ := hBA ψ; ⟨prodFstUCP A B φ, mem_range_self φ, hψ ▸ hφ⟩)

private def zeroLevelUCP (E : Type*) [CStarAlgebra E] :
    UCPMap E (CStarMatrix (Fin 0) (Fin 0) ℂ) where
  toLinearMap := 0
  map_one' := @Subsingleton.elim _ subsingleton_cstarMatrix_fin_zero _ _
  map_cstarMatrix_nonneg' _ M _ := by
    have hM0 : M.map (0 : E →ₗ[ℂ] CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by
      ext p q i; exact i.elim0
    rw [hM0]

/-- At matrix level `k = 0`, `couplingUCPHausdorffEDist L 0 = 0`. -/
@[simp, grind =] theorem couplingUCPHausdorffEDist_zero (L : ExtendedLipSeminorm (A × B)) :
    couplingUCPHausdorffEDist L 0 = 0 :=
  le_antisymm (couplingUCPHausdorffEDist_le_of_forall L 0
    (fun _ ↦ ⟨zeroLevelUCP B, by simp⟩) (fun _ ↦ ⟨zeroLevelUCP A, by simp⟩)) bot_le

private def swapStarAlgEquiv : A × B ≃⋆ₐ[ℂ] B × A where
  toFun p := (p.2, p.1)
  invFun q := (q.2, q.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private def swapExtendedLipSeminorm (L : ExtendedLipSeminorm (A × B)) :
    ExtendedLipSeminorm (B × A) where
  toFun p := L (p.2, p.1)
  map_zero' := L.map_zero
  map_add_le' p q := L.map_add_le (p.2, p.1) (q.2, q.1)
  map_smul_eq_mul' c p := L.map_smul c (p.2, p.1)
  map_star' p := L.map_star (p.2, p.1)

private lemma couplingUCPHausdorffEDist_swap (L : ExtendedLipSeminorm (A × B)) (k : ℕ) :
    couplingUCPHausdorffEDist (swapExtendedLipSeminorm L) k = couplingUCPHausdorffEDist L k := by
  let pmAB := L.ucpPseudoEMetricSpace k
  let pmBA := (swapExtendedLipSeminorm L).ucpPseudoEMetricSpace k
  let S : UCPMap (B × A) (A × B) := UCPMap.ofStarAlgHom swapStarAlgEquiv.symm.toStarAlgHom
  let Φ : UCPMap (A × B) (CStarMatrix (Fin k) (Fin k) ℂ) →
      UCPMap (B × A) (CStarMatrix (Fin k) (Fin k) ℂ) := fun ω ↦ ω.comp S
  have hΦ_iso : @Isometry _ _ pmAB pmBA Φ := fun ω₁ ω₂ ↦ by
    change (swapExtendedLipSeminorm L).ucpMongeKantorovichEDist k (Φ ω₁) (Φ ω₂) =
      L.ucpMongeKantorovichEDist k ω₁ ω₂
    rw [ExtendedLipSeminorm.ucpMongeKantorovichEDist_def,
      ExtendedLipSeminorm.ucpMongeKantorovichEDist_def]
    congr 1; ext r; exact ⟨fun ⟨⟨b, a⟩, hp, hr⟩ ↦ ⟨(a, b), hp, hr⟩,
      fun ⟨⟨a, b⟩, hp, hr⟩ ↦ ⟨(b, a), hp, hr⟩⟩
  have hfst : Φ '' Set.range (prodFstUCP A B (k := k)) =
      Set.range (prodSndUCP B A (k := k)) := by
    ext η; simp only [mem_image, mem_range]; constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; exact ⟨φ, UCPMap.ext fun _ ↦ rfl⟩
    · rintro ⟨φ, rfl⟩; exact ⟨prodFstUCP A B φ, ⟨φ, rfl⟩, UCPMap.ext fun _ ↦ rfl⟩
  have hsnd : Φ '' Set.range (prodSndUCP A B (k := k)) =
      Set.range (prodFstUCP B A (k := k)) := by
    ext η; simp only [mem_image, mem_range]; constructor
    · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩; exact ⟨ψ, UCPMap.ext fun _ ↦ rfl⟩
    · rintro ⟨ψ, rfl⟩; exact ⟨prodSndUCP A B ψ, ⟨ψ, rfl⟩, UCPMap.ext fun _ ↦ rfl⟩
  change @Metric.hausdorffEDist _ pmBA _ _ = @Metric.hausdorffEDist _ pmAB _ _
  rw [← hsnd, ← hfst, @Metric.hausdorffEDist_comm _ pmBA,
    @Metric.hausdorffEDist_image _ _ pmAB pmBA _ _ _ hΦ_iso]

end CouplingHausdorff

section MatricialAndCompleteDefs
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

/-- **Kerr's order-$k$ matricial quantum Gromov–Hausdorff extended distance**
$\mathrm{dist}_{\mathrm{cq}}^{(k)}((A, L_A), (B, L_B))$ valued in `ℝ≥0∞`. -/
def matricialQuantumGromovHausdorffEDist (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) : ℝ≥0∞ :=
  ⨅ L ∈ couplingLipSeminorms L_A L_B, couplingUCPHausdorffEDist L k

/-- Definitional characterization of `matricialQuantumGromovHausdorffEDist`. -/
theorem matricialQuantumGromovHausdorffEDist_def (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_B k =
      ⨅ L ∈ couplingLipSeminorms L_A L_B, couplingUCPHausdorffEDist L k := by rfl

/-- Real-valued order-$k$ matricial quantum Gromov–Hausdorff distance. -/
def matricialQuantumGromovHausdorffDist (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) : ℝ :=
  (matricialQuantumGromovHausdorffEDist L_A L_B k).toReal

/-- Definitional characterization of `matricialQuantumGromovHausdorffDist`. -/
theorem matricialQuantumGromovHausdorffDist_def (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    matricialQuantumGromovHausdorffDist L_A L_B k =
      (matricialQuantumGromovHausdorffEDist L_A L_B k).toReal := by rfl

/-- Nonnegativity of `matricialQuantumGromovHausdorffDist`. -/
theorem matricialQuantumGromovHausdorffDist_nonneg (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    0 ≤ matricialQuantumGromovHausdorffDist L_A L_B k := ENNReal.toReal_nonneg

/-- Every admissible coupling `L ∈ couplingLipSeminorms L_A L_B` bounds
`matricialQuantumGromovHausdorffEDist L_A L_B k` from above. -/
theorem matricialQuantumGromovHausdorffEDist_le_of_mem {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_B k ≤ couplingUCPHausdorffEDist L k :=
  iInf₂_le L hL

/-- **Kerr's complete quantum Gromov–Hausdorff extended distance**
$\mathrm{dist}_{\mathrm{cq}}((A, L_A), (B, L_B)) =
\inf_{L \in \mathcal{M}(L_A, L_B)} \sup_{k \in \mathbb{N}} \mathrm{dist}_H^{\rho_{L, k}}$. -/
def completeQuantumGromovHausdorffEDist (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) : ℝ≥0∞ :=
  ⨅ L ∈ couplingLipSeminorms L_A L_B, ⨆ k : ℕ, couplingUCPHausdorffEDist L k

/-- Definitional characterization of `completeQuantumGromovHausdorffEDist`. -/
theorem completeQuantumGromovHausdorffEDist_def (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    completeQuantumGromovHausdorffEDist L_A L_B =
      ⨅ L ∈ couplingLipSeminorms L_A L_B, ⨆ k : ℕ, couplingUCPHausdorffEDist L k := by rfl

/-- **Kerr's real-valued complete quantum Gromov–Hausdorff distance**, defined as
`(completeQuantumGromovHausdorffEDist L_A L_B).toReal`. -/
def completeQuantumGromovHausdorffDist (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) : ℝ :=
  (completeQuantumGromovHausdorffEDist L_A L_B).toReal

/-- Definitional characterization of `completeQuantumGromovHausdorffDist`. -/
theorem completeQuantumGromovHausdorffDist_def (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    completeQuantumGromovHausdorffDist L_A L_B =
      (completeQuantumGromovHausdorffEDist L_A L_B).toReal := by rfl

/-- Nonnegativity of `completeQuantumGromovHausdorffDist`. -/
theorem completeQuantumGromovHausdorffDist_nonneg (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    0 ≤ completeQuantumGromovHausdorffDist L_A L_B := ENNReal.toReal_nonneg

/-- Every admissible coupling `L ∈ couplingLipSeminorms L_A L_B` bounds
`completeQuantumGromovHausdorffEDist L_A L_B` by `⨆ k : ℕ, couplingUCPHausdorffEDist L k`. -/
theorem completeQuantumGromovHausdorffEDist_le_of_mem {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) :
    completeQuantumGromovHausdorffEDist L_A L_B ≤ ⨆ k : ℕ, couplingUCPHausdorffEDist L k :=
  iInf₂_le L hL

/-- Each order-$k$ matricial quantum Gromov–Hausdorff extended distance is bounded above by the
complete quantum Gromov–Hausdorff extended distance. -/
theorem matricialQuantumGromovHausdorffEDist_le_complete (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_B k ≤
      completeQuantumGromovHausdorffEDist L_A L_B :=
  iInf₂_mono fun L _ ↦ le_iSup (fun m ↦ couplingUCPHausdorffEDist L m) k

/-- Real comparison `matricialQuantumGromovHausdorffDist L_A L_B k ≤
completeQuantumGromovHausdorffDist L_A L_B` whenever `completeQuantumGromovHausdorffEDist` is
finite. -/
theorem matricialQuantumGromovHausdorffDist_le_complete_of_lt_top {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} (hfin : completeQuantumGromovHausdorffEDist L_A L_B < ⊤)
    (k : ℕ) :
    matricialQuantumGromovHausdorffDist L_A L_B k ≤
      completeQuantumGromovHausdorffDist L_A L_B := by
  rw [matricialQuantumGromovHausdorffDist_def, completeQuantumGromovHausdorffDist_def]
  exact ENNReal.toReal_mono hfin.ne (matricialQuantumGromovHausdorffEDist_le_complete L_A L_B k)

end MatricialAndCompleteDefs

section Properties
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- At matrix level `k = 1`, `couplingUCPHausdorffEDist L 1` coincides with the Hausdorff extended
distance between the pulled-back state spaces inside `(TauCeti.stateSpace (A × B), ρ_L)`. -/
theorem couplingUCPHausdorffEDist_one_eq_stateSpace (L : ExtendedLipSeminorm (A × B)) :
    couplingUCPHausdorffEDist L 1 =
      @Metric.hausdorffEDist (TauCeti.stateSpace (A × B)) L.stateSpacePseudoEMetric
        (Set.range fun φ : TauCeti.stateSpace A ↦
          ⟨prodFstPullback φ.val, prodFstPullback_mem_stateSpace φ.property⟩)
        (Set.range fun ψ : TauCeti.stateSpace B ↦
          ⟨prodSndPullback ψ.val, prodSndPullback_mem_stateSpace ψ.property⟩) := by
  let pmS := L.stateSpacePseudoEMetric
  let pmU := L.ucpPseudoEMetricSpace 1
  let ΦA : TauCeti.stateSpace A → TauCeti.stateSpace (A × B) :=
    fun φ ↦ ⟨prodFstPullback φ.val, prodFstPullback_mem_stateSpace φ.property⟩
  let ΦB : TauCeti.stateSpace B → TauCeti.stateSpace (A × B) :=
    fun ψ ↦ ⟨prodSndPullback ψ.val, prodSndPullback_mem_stateSpace ψ.property⟩
  have heq_iso : @Isometry _ _ pmS pmU (stateSpaceEquivUCPFinOne (A × B)) := fun ω₁ ω₂ ↦
    L.ucpMongeKantorovichEDist_one_stateSpaceEquivUCPFinOne ω₁ ω₂
  have hSA : stateSpaceEquivUCPFinOne (A × B) '' Set.range ΦA =
      Set.range (prodFstUCP A B (k := 1)) := by
    ext Φ; constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨stateSpaceEquivUCPFinOne A φ, UCPMap.ext fun p ↦ ?_⟩
      simp [ΦA]
    · rintro ⟨φ₀, rfl⟩
      let φ := (stateSpaceEquivUCPFinOne A).symm φ₀
      have hφ : stateSpaceEquivUCPFinOne A φ = φ₀ :=
        (stateSpaceEquivUCPFinOne A).apply_symm_apply φ₀
      refine ⟨ΦA φ, mem_range_self φ, UCPMap.ext fun p ↦ ?_⟩
      simp [ΦA, ← hφ]
  have hSB : stateSpaceEquivUCPFinOne (A × B) '' Set.range ΦB =
      Set.range (prodSndUCP A B (k := 1)) := by
    ext Ψ; constructor
    · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
      refine ⟨stateSpaceEquivUCPFinOne B ψ, UCPMap.ext fun p ↦ ?_⟩
      simp [ΦB]
    · rintro ⟨ψ₀, rfl⟩
      let ψ := (stateSpaceEquivUCPFinOne B).symm ψ₀
      have hψ : stateSpaceEquivUCPFinOne B ψ = ψ₀ :=
        (stateSpaceEquivUCPFinOne B).apply_symm_apply ψ₀
      refine ⟨ΦB ψ, mem_range_self ψ, UCPMap.ext fun p ↦ ?_⟩
      simp [ΦB, ← hψ]
  rw [couplingUCPHausdorffEDist_def, ← hSA, ← hSB,
    @Metric.hausdorffEDist_image _ _ pmS pmU _ _ _ heq_iso]

/-- **Uniform finiteness of Kerr's complete quantum Gromov–Hausdorff distance**: for any Lip-norms
`L_A` and `L_B` on nontrivial unital $C^*$-algebras `A` and `B`,
`completeQuantumGromovHausdorffEDist L_A L_B < ⊤`. -/
theorem completeQuantumGromovHausdorffEDist_lt_top [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) :
    completeQuantumGromovHausdorffEDist L_A L_B < ⊤ := by
  obtain ⟨L, hL⟩ := couplingLipSeminorms_nonempty hLA hLB
  have hLip : L.IsLipNorm :=
    (ExtendedLipSeminorm.isCouplingLipSeminorm_iff.mp (mem_couplingLipSeminorms_iff.mp hL)).1
  obtain ⟨D, hD⟩ := ExtendedLipSeminorm.exists_ucpMongeKantorovichEDist_le hLip
  have hsup : (⨆ k : ℕ, couplingUCPHausdorffEDist L k) ≤ (D : ℝ≥0∞) := by
    refine iSup_le fun k ↦ ?_
    obtain ⟨φ₀⟩ := ucpMap_cstarMatrix_nonempty (A := A) k
    obtain ⟨ψ₀⟩ := ucpMap_cstarMatrix_nonempty (A := B) k
    exact couplingUCPHausdorffEDist_le_of_forall L k
      (fun φ ↦ ⟨ψ₀, hD k (prodFstUCP A B φ) (prodSndUCP A B ψ₀)⟩)
      (fun ψ ↦ ⟨φ₀, hD k (prodSndUCP A B ψ) (prodFstUCP A B φ₀)⟩)
  exact (completeQuantumGromovHausdorffEDist_le_of_mem hL).trans_lt
    (hsup.trans_lt ENNReal.coe_lt_top)

/-- Finiteness of `matricialQuantumGromovHausdorffEDist L_A L_B k` for Lip-norms on nontrivial
unital $C^*$-algebras. -/
theorem matricialQuantumGromovHausdorffEDist_lt_top [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_B k < ⊤ :=
  (matricialQuantumGromovHausdorffEDist_le_complete L_A L_B k).trans_lt
    (completeQuantumGromovHausdorffEDist_lt_top hLA hLB)

/-- At level `k = 0`, `matricialQuantumGromovHausdorffEDist L_A L_B 0 = 0` for Lip-norms on
nontrivial unital $C^*$-algebras. -/
theorem matricialQuantumGromovHausdorffEDist_zero [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) :
    matricialQuantumGromovHausdorffEDist L_A L_B 0 = 0 := by
  obtain ⟨L, hL⟩ := couplingLipSeminorms_nonempty hLA hLB
  refine le_antisymm ((matricialQuantumGromovHausdorffEDist_le_of_mem hL 0).trans ?_) bot_le
  simp

/-- Real comparison `matricialQuantumGromovHausdorffDist L_A L_B k ≤
completeQuantumGromovHausdorffDist L_A L_B` for Lip-norms on nontrivial unital $C^*$-algebras. -/
theorem matricialQuantumGromovHausdorffDist_le_complete [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) (k : ℕ) :
    matricialQuantumGromovHausdorffDist L_A L_B k ≤
      completeQuantumGromovHausdorffDist L_A L_B :=
  matricialQuantumGromovHausdorffDist_le_complete_of_lt_top
    (completeQuantumGromovHausdorffEDist_lt_top hLA hLB) k

/-- Classical Gromov–Hausdorff distance between compact Monge–Kantorovich state spaces is bounded
above by `matricialQuantumGromovHausdorffDist L_A L_B 1`. -/
theorem ghDist_stateSpace_le_matricialQuantumGromovHausdorffDist_one [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) :
    @GromovHausdorff.ghDist (TauCeti.stateSpace A) (TauCeti.stateSpace B)
      hLA.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        hLA.compactSpace_stateSpaceMetricSpace
      hLB.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        hLB.compactSpace_stateSpaceMetricSpace ≤
      matricialQuantumGromovHausdorffDist L_A L_B 1 := by
  set gh := @GromovHausdorff.ghDist (TauCeti.stateSpace A) (TauCeti.stateSpace B)
    hLA.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
      hLA.compactSpace_stateSpaceMetricSpace
    hLB.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
      hLB.compactSpace_stateSpaceMetricSpace
  rcases lt_or_ge gh 0 with hneg | hgh0
  · exact hneg.le.trans (matricialQuantumGromovHausdorffDist_nonneg L_A L_B 1)
  · have hle_edist : ENNReal.ofReal gh ≤ matricialQuantumGromovHausdorffEDist L_A L_B 1 := by
      refine le_iInf₂ fun L hL ↦ ?_
      obtain ⟨hLip, hqA, hqB⟩ :=
        ExtendedLipSeminorm.isCouplingLipSeminorm_iff.mp (mem_couplingLipSeminorms_iff.mp hL)
      let Φ : TauCeti.stateSpace A → TauCeti.stateSpace (A × B) :=
        fun φ ↦ ⟨prodFstPullback φ.val, prodFstPullback_mem_stateSpace φ.property⟩
      let Ψ : TauCeti.stateSpace B → TauCeti.stateSpace (A × B) :=
        fun ψ ↦ ⟨prodSndPullback ψ.val, prodSndPullback_mem_stateSpace ψ.property⟩
      have hΦ : @Isometry _ _ hLA.stateSpaceMetricSpace.toPseudoEMetricSpace
          hLip.stateSpaceMetricSpace.toPseudoEMetricSpace Φ :=
        fun φ₁ φ₂ ↦ ExtendedLipSeminorm.mongeKantorovichEDist_prodFstPullback hqA φ₁.val φ₂.val
      have hΨ : @Isometry _ _ hLB.stateSpaceMetricSpace.toPseudoEMetricSpace
          hLip.stateSpaceMetricSpace.toPseudoEMetricSpace Ψ :=
        fun ψ₁ ψ₂ ↦ ExtendedLipSeminorm.mongeKantorovichEDist_prodSndPullback hqB ψ₁.val ψ₂.val
      have hgh := @GromovHausdorff.ghDist_le_hausdorffDist
        (TauCeti.stateSpace A) hLA.stateSpaceMetricSpace
          hLA.compactSpace_stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        (TauCeti.stateSpace B) hLB.stateSpaceMetricSpace
          hLB.compactSpace_stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        (TauCeti.stateSpace (A × B)) hLip.stateSpaceMetricSpace Φ Ψ hΦ hΨ
      have hgh' : gh ≤ (couplingUCPHausdorffEDist L 1).toReal := by
        rw [couplingUCPHausdorffEDist_one_eq_stateSpace]; exact hgh
      obtain ⟨D, hD⟩ := ExtendedLipSeminorm.exists_ucpMongeKantorovichEDist_le hLip
      obtain ⟨φ₀⟩ := ucpMap_cstarMatrix_nonempty (A := A) 1
      obtain ⟨ψ₀⟩ := ucpMap_cstarMatrix_nonempty (A := B) 1
      have hfin : couplingUCPHausdorffEDist L 1 < ⊤ :=
        (couplingUCPHausdorffEDist_le_of_forall L 1
          (fun φ ↦ ⟨ψ₀, hD 1 _ _⟩) (fun ψ ↦ ⟨φ₀, hD 1 _ _⟩)).trans_lt ENNReal.coe_lt_top
      exact (ENNReal.ofReal_le_ofReal hgh').trans_eq (ENNReal.ofReal_toReal hfin.ne)
    rw [matricialQuantumGromovHausdorffDist_def, ← ENNReal.toReal_ofReal hgh0]
    exact ENNReal.toReal_mono (matricialQuantumGromovHausdorffEDist_lt_top hLA hLB 1).ne hle_edist

/-- Classical Gromov–Hausdorff distance between compact Monge–Kantorovich state spaces is bounded
above by `completeQuantumGromovHausdorffDist L_A L_B`. -/
theorem ghDist_stateSpace_le_completeQuantumGromovHausdorffDist [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) :
    @GromovHausdorff.ghDist (TauCeti.stateSpace A) (TauCeti.stateSpace B)
      hLA.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        hLA.compactSpace_stateSpaceMetricSpace
      hLB.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        hLB.compactSpace_stateSpaceMetricSpace ≤
      completeQuantumGromovHausdorffDist L_A L_B :=
  (ghDist_stateSpace_le_matricialQuantumGromovHausdorffDist_one hLA hLB).trans
    (matricialQuantumGromovHausdorffDist_le_complete hLA hLB 1)

private lemma swap_mem_couplingLipSeminorms {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) :
    swapExtendedLipSeminorm L ∈ couplingLipSeminorms L_B L_A := by
  rw [mem_couplingLipSeminorms_iff, ExtendedLipSeminorm.isCouplingLipSeminorm_iff,
    ExtendedLipSeminorm.isLipNorm_iff] at hL ⊢
  obtain ⟨⟨h1, hdense, hcqms⟩, hqA, hqB⟩ := hL
  have hhdense_BA : Dense ((swapExtendedLipSeminorm L).lipschitzSubmodule : Set (B × A)) := by
    rw [dense_iff_closure_eq]; ext ⟨b, a⟩
    simp only [mem_univ, iff_true, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨⟨a', b'⟩, hp', hd⟩ := Metric.mem_closure_iff.mp
      (hdense.closure_eq ▸ mem_univ (a, b)) ε hε
    refine ⟨(b', a'), hp', ?_⟩; rw [Prod.dist_eq] at hd ⊢; simpa [max_comm] using hd
  refine ⟨⟨?_, hhdense_BA, ?_⟩, hqB, hqA⟩
  · rw [ExtendedLipSeminorm.vanishesOnScalars_iff] at h1 ⊢; exact h1
  · rcases isEmpty_or_nonempty (TauCeti.stateSpace (B × A)) with hemp | ⟨⟨μ, hμ⟩⟩
    · rw [ExtendedLipSeminorm.isCompactQuantumMetric_iff]
      exact ⟨fun φ hφ _ _ ↦ (hemp.false ⟨φ, hφ⟩).elim,
        TopologicalSpace.ext_nhds fun s ↦ (hemp.false s).elim⟩
    · let S : (A × B) ≃ₗᵢ[ℂ] (B × A) :=
        { toFun p := (p.2, p.1), invFun q := (q.2, q.1), left_inv _ := rfl, right_inv _ := rfl,
          map_add' _ _ := rfl, map_smul' _ _ := rfl,
          norm_map' p := by change max ‖p.2‖ ‖p.1‖ = max ‖p.1‖ ‖p.2‖; exact max_comm _ _ }
      let μ' : WeakDual ℂ (A × B) := StrongDual.toWeakDual
        ((toStrongDual μ).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
      have hμ' : μ' ∈ TauCeti.stateSpace (A × B) :=
        TauCeti.mem_stateSpace_iff_map_one.mpr
          ⟨fun _ hp ↦ TauCeti.map_nonneg_of_mem_stateSpace hμ ⟨hp.2, hp.1⟩,
            by change μ (1 : B × A) = 1; exact TauCeti.map_one_of_mem_stateSpace hμ⟩
      have htb_AB := L.totallyBounded_of_isCompactQuantumMetric hcqms hμ'
      rw [(swapExtendedLipSeminorm L).isCompactQuantumMetric_iff_totallyBounded hhdense_BA hμ]
      have himg : (swapExtendedLipSeminorm L).centeredSelfAdjointUnitBall μ =
          S '' (L.centeredSelfAdjointUnitBall μ') := by
        ext ⟨b, a⟩; constructor
        · rintro ⟨⟨b₀, a₀⟩, ⟨hsa, hle⟩, hsub⟩
          refine ⟨(a₀, b₀) - μ' (a₀, b₀) • (1 : A × B), ⟨(a₀, b₀), ⟨?_, hle⟩, rfl⟩, ?_⟩
          · exact Prod.ext (congrArg Prod.snd hsa) (congrArg Prod.fst hsa)
          · rw [← hsub]; ext <;> rfl
        · rintro ⟨_, ⟨⟨a₀, b₀⟩, ⟨hsa, hle⟩, rfl⟩, hS⟩
          refine ⟨(b₀, a₀), ⟨?_, hle⟩, ?_⟩
          · exact Prod.ext (congrArg Prod.snd hsa) (congrArg Prod.fst hsa)
          · rw [← hS]; ext <;> rfl
      rw [himg]; exact htb_AB.image S.isometry.uniformContinuous

private lemma matricialQuantumGromovHausdorffEDist_comm_le (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_B L_A k ≤
      matricialQuantumGromovHausdorffEDist L_A L_B k :=
  le_iInf₂ fun L hL ↦ by
    rw [← couplingUCPHausdorffEDist_swap L k]
    exact matricialQuantumGromovHausdorffEDist_le_of_mem (swap_mem_couplingLipSeminorms hL) k

/-- **Symmetry of Kerr's order-$k$ matricial quantum Gromov–Hausdorff extended distance**. -/
theorem matricialQuantumGromovHausdorffEDist_comm (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_B k =
      matricialQuantumGromovHausdorffEDist L_B L_A k :=
  le_antisymm (matricialQuantumGromovHausdorffEDist_comm_le L_B L_A k)
    (matricialQuantumGromovHausdorffEDist_comm_le L_A L_B k)

/-- **Symmetry of Kerr's real-valued order-$k$ matricial quantum Gromov–Hausdorff distance**. -/
theorem matricialQuantumGromovHausdorffDist_comm (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (k : ℕ) :
    matricialQuantumGromovHausdorffDist L_A L_B k =
      matricialQuantumGromovHausdorffDist L_B L_A k := by
  rw [matricialQuantumGromovHausdorffDist_def, matricialQuantumGromovHausdorffDist_def,
    matricialQuantumGromovHausdorffEDist_comm]

private lemma completeQuantumGromovHausdorffEDist_comm_le (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    completeQuantumGromovHausdorffEDist L_B L_A ≤
      completeQuantumGromovHausdorffEDist L_A L_B :=
  le_iInf₂ fun L hL ↦ by
    have hsup : (⨆ k : ℕ, couplingUCPHausdorffEDist (swapExtendedLipSeminorm L) k) =
        ⨆ k : ℕ, couplingUCPHausdorffEDist L k := by simp_rw [couplingUCPHausdorffEDist_swap]
    rw [← hsup]
    exact completeQuantumGromovHausdorffEDist_le_of_mem (swap_mem_couplingLipSeminorms hL)

/-- **Symmetry of Kerr's complete quantum Gromov–Hausdorff extended distance**. -/
theorem completeQuantumGromovHausdorffEDist_comm (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    completeQuantumGromovHausdorffEDist L_A L_B =
      completeQuantumGromovHausdorffEDist L_B L_A :=
  le_antisymm (completeQuantumGromovHausdorffEDist_comm_le L_B L_A)
    (completeQuantumGromovHausdorffEDist_comm_le L_A L_B)

/-- **Symmetry of Kerr's real-valued complete quantum Gromov–Hausdorff distance**. -/
theorem completeQuantumGromovHausdorffDist_comm (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    completeQuantumGromovHausdorffDist L_A L_B =
      completeQuantumGromovHausdorffDist L_B L_A := by
  rw [completeQuantumGromovHausdorffDist_def, completeQuantumGromovHausdorffDist_def,
    completeQuantumGromovHausdorffEDist_comm]

end Properties

/-! ### 4. UCP splitting estimates, commutative splittings, reflexivity, and benchmark -/

section BridgeEstimates
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- For `L = bridgeLipSeminorm L_A L_B (surjectiveBridgeSeminorm π γ)` with `0 < γ`, pulling back
any matrix state `ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)` along `π : A →⋆ₐ[ℂ] B` stays
within `ENNReal.ofReal γ` of `ψ`. -/
theorem ucpMongeKantorovichEDist_bridge_pullback_hom_le (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (π : A →⋆ₐ[ℂ] B) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (bridgeLipSeminorm L_A L_B (surjectiveBridgeSeminorm π γ)).ucpMongeKantorovichEDist k
        (prodFstUCP A B (ψ.comp (UCPMap.ofStarAlgHom π))) (prodSndUCP A B ψ) ≤
      ENNReal.ofReal γ := by
  rw [ExtendedLipSeminorm.ucpMongeKantorovichEDist_def]
  refine sSup_le ?_; rintro _ ⟨⟨a, b⟩, hle, rfl⟩
  rw [ExtendedLipSeminorm.mem_closedUnitBall_iff, bridgeLipSeminorm_apply,
    surjectiveBridgeSeminorm_apply] at hle
  have hπab : ‖π a - b‖ ≤ γ := by
    simpa using (inv_mul_le_iff₀ hγ).mp (ENNReal.ofReal_le_one.mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans hle))
  have hnorm : ‖prodFstUCP A B (ψ.comp (UCPMap.ofStarAlgHom π)) (a, b) -
      prodSndUCP A B ψ (a, b)‖ ≤ γ := by
    change ‖ψ (π a) - ψ b‖ ≤ γ; rw [← map_sub]; exact (ψ.norm_apply_le (π a - b)).trans hπab
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hnorm)

/-- For `L = bridgeLipSeminorm L_A L_B (surjectiveBridgeSeminorm π γ)` with `0 < γ` and
`σ : UCPMap B A` satisfying `‖a - σ (π a)‖ ≤ γ * (L_A a).toReal` on `L_A.lipschitzSubmodule`,
pulling back `ν : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)` along `σ` stays within
`ENNReal.ofReal (2 * γ)` of `ν`. -/
theorem ucpMongeKantorovichEDist_bridge_pullback_splitting_le (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (π : A →⋆ₐ[ℂ] B) (σ : UCPMap B A) {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) (k : ℕ)
    (ν : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (bridgeLipSeminorm L_A L_B (surjectiveBridgeSeminorm π γ)).ucpMongeKantorovichEDist k
        (prodFstUCP A B ν) (prodSndUCP A B (ν.comp σ)) ≤
      ENNReal.ofReal (2 * γ) := by
  rw [ExtendedLipSeminorm.ucpMongeKantorovichEDist_def]
  refine sSup_le ?_; rintro _ ⟨⟨a, b⟩, hle, rfl⟩
  rw [ExtendedLipSeminorm.mem_closedUnitBall_iff, bridgeLipSeminorm_apply,
    surjectiveBridgeSeminorm_apply] at hle
  have ha1 : L_A a ≤ 1 := (le_max_left _ _).trans hle
  have ha_rem : ‖a - σ (π a)‖ ≤ γ := by
    refine (hrem a (ha1.trans_lt ENNReal.one_lt_top)).trans ?_
    have hle1 : (L_A a).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha1
    nlinarith
  have hπab : ‖π a - b‖ ≤ γ := by
    simpa using (inv_mul_le_iff₀ hγ).mp (ENNReal.ofReal_le_one.mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans hle))
  have hnorm : ‖prodFstUCP A B ν (a, b) - prodSndUCP A B (ν.comp σ) (a, b)‖ ≤ 2 * γ := by
    change ‖ν a - ν (σ b)‖ ≤ 2 * γ; rw [← map_sub]
    calc ‖ν (a - σ b)‖ ≤ ‖a - σ b‖ := ν.norm_apply_le (a - σ b)
      _ = ‖(a - σ (π a)) + σ (π a - b)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖a - σ (π a)‖ + ‖σ (π a - b)‖ := norm_add_le _ _
      _ ≤ ‖a - σ (π a)‖ + ‖π a - b‖ := add_le_add le_rfl (σ.norm_apply_le (π a - b))
      _ ≤ γ + γ := add_le_add ha_rem hπab
      _ = 2 * γ := by ring
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hnorm)

end BridgeEstimates

section UCPSplitting
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Kerr's unital completely positive splitting estimate** (`ℝ≥0∞` form): if `π : A →⋆ₐ[ℂ] B`
admits a unital completely positive right inverse `σ : UCPMap B A` (`π ∘ σ = id`) such that both
`π` and `σ` are Lip-contractive and `‖a - σ (π a)‖ ≤ γ * (L_A a).toReal` on the Lipschitz domain of
`L_A` for `γ > 0`, then `completeQuantumGromovHausdorffEDist L_A L_B ≤ ENNReal.ofReal (2 * γ)`. -/
theorem completeQuantumGromovHausdorffEDist_le_of_ucp_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : UCPMap B A) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) :
    completeQuantumGromovHausdorffEDist L_A L_B ≤ ENNReal.ofReal (2 * γ) := by
  have hbridge : ExtendedLipSeminorm.IsBridge L_A L_B (surjectiveBridgeSeminorm π γ) :=
    isBridge_surjectiveBridgeSeminorm π hγ hπ_lip fun b _ _ ↦
      ⟨σ b, hπσ b, (hσ_lip b).trans le_self_add⟩
  set L := bridgeLipSeminorm L_A L_B (surjectiveBridgeSeminorm π γ)
  refine (completeQuantumGromovHausdorffEDist_le_of_mem
    (bridgeLipSeminorm_mem_couplingLipSeminorms hLA hLB hbridge)).trans (iSup_le fun k ↦ ?_)
  refine couplingUCPHausdorffEDist_le_of_forall L k
    (fun ν ↦ ⟨ν.comp σ, ucpMongeKantorovichEDist_bridge_pullback_splitting_le L_A L_B π σ hγ
      hrem k ν⟩)
    (fun ψ ↦ ⟨ψ.comp (UCPMap.ofStarAlgHom π), ?_⟩)
  rw [L.ucpMongeKantorovichEDist_comm]
  exact (ucpMongeKantorovichEDist_bridge_pullback_hom_le L_A L_B π hγ k ψ).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Kerr's unital completely positive splitting estimate** (real-valued form). -/
theorem completeQuantumGromovHausdorffDist_le_of_ucp_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : UCPMap B A) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) :
    completeQuantumGromovHausdorffDist L_A L_B ≤ 2 * γ := by
  have hle := completeQuantumGromovHausdorffEDist_le_of_ucp_splitting hLA hLB π σ hπσ hπ_lip
    hσ_lip hγ hrem
  rw [completeQuantumGromovHausdorffDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Order-$k$ matricial quantum Gromov–Hausdorff splitting estimate (`ℝ≥0∞` form). -/
theorem matricialQuantumGromovHausdorffEDist_le_of_ucp_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : UCPMap B A) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_B k ≤ ENNReal.ofReal (2 * γ) :=
  (matricialQuantumGromovHausdorffEDist_le_complete L_A L_B k).trans
    (completeQuantumGromovHausdorffEDist_le_of_ucp_splitting hLA hLB π σ hπσ hπ_lip hσ_lip hγ hrem)

/-- Order-$k$ matricial quantum Gromov–Hausdorff splitting estimate (real-valued form). -/
theorem matricialQuantumGromovHausdorffDist_le_of_ucp_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : UCPMap B A) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) (k : ℕ) :
    matricialQuantumGromovHausdorffDist L_A L_B k ≤ 2 * γ :=
  (matricialQuantumGromovHausdorffDist_le_complete hLA hLB k).trans
    (completeQuantumGromovHausdorffDist_le_of_ucp_splitting hLA hLB π σ hπσ hπ_lip hσ_lip hγ hrem)

end UCPSplitting

section CommutativeSplitting
variable {A X : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X]

/-- **Commutative-quotient complete quantum Gromov–Hausdorff splitting estimate**: when the target
is `C(X, ℂ)` over a nonempty compact space `X`, any unital positive linear splitting
`σ : C(X, ℂ) →ₚ[ℂ] A` (`σ 1 = 1`) is automatically completely positive by Paulsen's theorem,
yielding `completeQuantumGromovHausdorffEDist L_A L_X ≤ ENNReal.ofReal (2 * γ)`. -/
theorem completeQuantumGromovHausdorffEDist_le_of_continuousMap_splitting [Nontrivial A]
    {L_A : ExtendedLipSeminorm A} {L_X : ExtendedLipSeminorm C(X, ℂ)}
    (hLA : L_A.IsLipNorm) (hLX : L_X.IsLipNorm)
    (π : A →⋆ₐ[ℂ] C(X, ℂ)) (σ : C(X, ℂ) →ₚ[ℂ] A) (hσ_one : σ 1 = 1)
    (hπσ : ∀ f : C(X, ℂ), π (σ f) = f)
    (hπ_lip : ∀ a : A, L_X (π a) ≤ L_A a) (hσ_lip : ∀ f : C(X, ℂ), L_A (σ f) ≤ L_X f)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) :
    completeQuantumGromovHausdorffEDist L_A L_X ≤ ENNReal.ofReal (2 * γ) :=
  completeQuantumGromovHausdorffEDist_le_of_ucp_splitting hLA hLX π
    (UCPMap.ofPositiveLinearMapContinuousMap σ hσ_one)
    (fun f ↦ by simpa using hπσ f) hπ_lip (fun f ↦ by simpa using hσ_lip f) hγ
    (fun a ha ↦ by simpa using hrem a ha)

/-- Real-valued commutative-quotient complete quantum Gromov–Hausdorff splitting estimate. -/
theorem completeQuantumGromovHausdorffDist_le_of_continuousMap_splitting [Nontrivial A]
    {L_A : ExtendedLipSeminorm A} {L_X : ExtendedLipSeminorm C(X, ℂ)}
    (hLA : L_A.IsLipNorm) (hLX : L_X.IsLipNorm)
    (π : A →⋆ₐ[ℂ] C(X, ℂ)) (σ : C(X, ℂ) →ₚ[ℂ] A) (hσ_one : σ 1 = 1)
    (hπσ : ∀ f : C(X, ℂ), π (σ f) = f)
    (hπ_lip : ∀ a : A, L_X (π a) ≤ L_A a) (hσ_lip : ∀ f : C(X, ℂ), L_A (σ f) ≤ L_X f)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) :
    completeQuantumGromovHausdorffDist L_A L_X ≤ 2 * γ :=
  completeQuantumGromovHausdorffDist_le_of_ucp_splitting hLA hLX π
    (UCPMap.ofPositiveLinearMapContinuousMap σ hσ_one)
    (fun f ↦ by simpa using hπσ f) hπ_lip (fun f ↦ by simpa using hσ_lip f) hγ
    (fun a ha ↦ by simpa using hrem a ha)

end CommutativeSplitting

section ReflexivityAndBenchmark

/-- **Reflexivity of Kerr's complete quantum Gromov–Hausdorff extended distance**. -/
theorem completeQuantumGromovHausdorffEDist_self {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {L_A : ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm) :
    completeQuantumGromovHausdorffEDist L_A L_A = 0 := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have hemp_AA : IsEmpty (TauCeti.stateSpace (A × A)) := ⟨fun ω ↦
      (zero_ne_one (α := ℝ)) (by simpa [Subsingleton.elim (toStrongDual ω.val) 0] using
        TauCeti.norm_toStrongDual_of_mem_stateSpace ω.property)⟩
    have h0_mem : (0 : ExtendedLipSeminorm (A × A)) ∈ couplingLipSeminorms L_A L_A := by
      rw [mem_couplingLipSeminorms_iff, ExtendedLipSeminorm.isCouplingLipSeminorm_iff,
        ExtendedLipSeminorm.isLipNorm_iff]
      exact ⟨⟨by simp, by
          rw [dense_iff_closure_eq, show ((0 : ExtendedLipSeminorm (A × A)).lipschitzSubmodule :
            Set (A × A)) = univ by ext; simp, closure_univ],
        ExtendedLipSeminorm.isCompactQuantumMetric_iff.mpr
          ⟨fun φ hφ _ _ ↦ (hemp_AA.false ⟨φ, hφ⟩).elim,
            TopologicalSpace.ext_nhds fun s ↦ (hemp_AA.false s).elim⟩⟩,
        fun a ↦ by rw [Subsingleton.elim a 0, L_A.map_zero]; simp,
        fun b ↦ by rw [Subsingleton.elim b 0, L_A.map_zero]; simp⟩
    refine le_antisymm ((completeQuantumGromovHausdorffEDist_le_of_mem h0_mem).trans
      (iSup_le fun k ↦ ?_)) bot_le
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have : NeZero k := ⟨hk⟩
      have hemp_ucp : IsEmpty (UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) := ⟨fun φ ↦ by
        have h01 : (0 : CStarMatrix (Fin k) (Fin k) ℂ) = 1 := by
          calc (0 : CStarMatrix (Fin k) (Fin k) ℂ) = φ 0 := (map_zero φ).symm
            _ = φ 1 := congrArg φ (Subsingleton.elim 0 1)
            _ = 1 := φ.map_one
        exact zero_ne_one h01⟩
      have hr : Set.range (prodFstUCP A A (k := k)) = ∅ := eq_empty_of_forall_notMem
        fun _ ⟨φ, _⟩ ↦ hemp_ucp.false φ
      have hs : Set.range (prodSndUCP A A (k := k)) = ∅ := eq_empty_of_forall_notMem
        fun _ ⟨ψ, _⟩ ↦ hemp_ucp.false ψ
      simp [couplingUCPHausdorffEDist_def, hr, hs]
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    have hγ : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    have hle := completeQuantumGromovHausdorffEDist_le_of_ucp_splitting hLA hLA
      (StarAlgHom.id ℂ A) (UCPMap.id A) (fun _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hγ
      fun a _ ↦ by
        change ‖a - a‖ ≤ _; rw [sub_self, norm_zero]
        exact mul_nonneg hγ.le ENNReal.toReal_nonneg
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ), ENNReal.ofReal_coe_nnreal] using hle

/-- **Reflexivity of Kerr's real-valued complete quantum Gromov–Hausdorff distance**. -/
theorem completeQuantumGromovHausdorffDist_self {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {L_A : ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm) :
    completeQuantumGromovHausdorffDist L_A L_A = 0 := by
  simp [completeQuantumGromovHausdorffDist_def, completeQuantumGromovHausdorffEDist_self hLA]

/-- **Reflexivity of Kerr's order-$k$ matricial quantum Gromov–Hausdorff extended distance**. -/
theorem matricialQuantumGromovHausdorffEDist_self {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {L_A : ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm) (k : ℕ) :
    matricialQuantumGromovHausdorffEDist L_A L_A k = 0 :=
  le_antisymm ((matricialQuantumGromovHausdorffEDist_le_complete L_A L_A k).trans_eq
    (completeQuantumGromovHausdorffEDist_self hLA)) bot_le

/-- **Reflexivity of Kerr's real-valued order-$k$ matricial quantum Gromov–Hausdorff distance**. -/
theorem matricialQuantumGromovHausdorffDist_self {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {L_A : ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm) (k : ℕ) :
    matricialQuantumGromovHausdorffDist L_A L_A k = 0 := by
  simp [matricialQuantumGromovHausdorffDist_def, matricialQuantumGromovHausdorffEDist_self hLA k]

/-- Quantitative separation and finiteness witness between `(ℂ × ℂ, twoPointLipSeminorm)` and
`(ℂ, 0)`: Kerr's complete quantum Gromov–Hausdorff distance lies in `[1 / 2, 2]`. -/
theorem completeQuantumGromovHausdorffDist_twoPoint_complex_mem_Icc :
    completeQuantumGromovHausdorffDist twoPointLipSeminorm (0 : ExtendedLipSeminorm ℂ) ∈
      Set.Icc (1 / 2 : ℝ) 2 := by
  constructor
  · have hle_edist : ENNReal.ofReal (1 / 2 : ℝ) ≤
        matricialQuantumGromovHausdorffEDist twoPointLipSeminorm (0 : ExtendedLipSeminorm ℂ) 1 := by
      refine le_iInf₂ fun L hL ↦ ?_
      let pm := L.ucpPseudoEMetricSpace 1
      let idState : TauCeti.stateSpace ℂ :=
        ⟨StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ), by simp [TauCeti.stateSpace_complex]⟩
      let δ₁ : UCPMap (ℂ × ℂ) (CStarMatrix (Fin 1) (Fin 1) ℂ) :=
        stateSpaceEquivUCPFinOne (ℂ × ℂ) ⟨fstTwoPointState, fstTwoPointState_mem_stateSpace⟩
      let δ₂ : UCPMap (ℂ × ℂ) (CStarMatrix (Fin 1) (Fin 1) ℂ) :=
        stateSpaceEquivUCPFinOne (ℂ × ℂ) ⟨sndTwoPointState, sndTwoPointState_mem_stateSpace⟩
      let η : UCPMap ℂ (CStarMatrix (Fin 1) (Fin 1) ℂ) := stateSpaceEquivUCPFinOne ℂ idState
      have hsnd : Set.range (prodSndUCP (ℂ × ℂ) ℂ (k := 1)) = {prodSndUCP (ℂ × ℂ) ℂ η} := by
        ext Ψ; simp only [mem_range, mem_singleton_iff]; constructor
        · rintro ⟨ψ, rfl⟩
          have hsub : ((stateSpaceEquivUCPFinOne ℂ).symm ψ) = idState := by
            apply Subtype.ext
            let μ : WeakDual ℂ ℂ := ((stateSpaceEquivUCPFinOne ℂ).symm ψ).val
            have hmem : μ ∈ TauCeti.stateSpace ℂ := ((stateSpaceEquivUCPFinOne ℂ).symm ψ).property
            rw [TauCeti.stateSpace_complex, mem_singleton_iff] at hmem
            exact hmem
          have hψ : ψ = η := by
            rw [← (stateSpaceEquivUCPFinOne ℂ).apply_symm_apply ψ, hsub]
          rw [hψ]
        · rintro rfl; exact ⟨η, rfl⟩
      have h1 : @Metric.infEDist _ pm (prodFstUCP (ℂ × ℂ) ℂ δ₁)
          (Set.range (prodSndUCP (ℂ × ℂ) ℂ (k := 1))) ≤ couplingUCPHausdorffEDist L 1 :=
        @Metric.infEDist_le_hausdorffEDist_of_mem _ pm _ _ _ (mem_range_self δ₁)
      have h2 : @Metric.infEDist _ pm (prodFstUCP (ℂ × ℂ) ℂ δ₂)
          (Set.range (prodSndUCP (ℂ × ℂ) ℂ (k := 1))) ≤ couplingUCPHausdorffEDist L 1 :=
        @Metric.infEDist_le_hausdorffEDist_of_mem _ pm _ _ _ (mem_range_self δ₂)
      rw [hsnd, @Metric.infEDist_singleton _ pm] at h1 h2
      have htri : (1 : ℝ≥0∞) ≤ 2 * couplingUCPHausdorffEDist L 1 := by
        calc (1 : ℝ≥0∞)
            = twoPointLipSeminorm.mongeKantorovichEDist fstTwoPointState sndTwoPointState :=
              mongeKantorovichEDist_twoPointLipSeminorm_fst_snd.symm
          _ = twoPointLipSeminorm.ucpMongeKantorovichEDist 1 δ₁ δ₂ :=
              (twoPointLipSeminorm.ucpMongeKantorovichEDist_one_stateSpaceEquivUCPFinOne
                ⟨fstTwoPointState, fstTwoPointState_mem_stateSpace⟩
                ⟨sndTwoPointState, sndTwoPointState_mem_stateSpace⟩).symm
          _ = L.ucpMongeKantorovichEDist 1 (prodFstUCP (ℂ × ℂ) ℂ δ₁)
                (prodFstUCP (ℂ × ℂ) ℂ δ₂) :=
              (ExtendedLipSeminorm.ucpMongeKantorovichEDist_prodFstUCP hL 1 δ₁ δ₂).symm
          _ ≤ L.ucpMongeKantorovichEDist 1 (prodFstUCP (ℂ × ℂ) ℂ δ₁) (prodSndUCP (ℂ × ℂ) ℂ η) +
              L.ucpMongeKantorovichEDist 1 (prodSndUCP (ℂ × ℂ) ℂ η)
                (prodFstUCP (ℂ × ℂ) ℂ δ₂) :=
              L.ucpMongeKantorovichEDist_triangle 1 (prodFstUCP (ℂ × ℂ) ℂ δ₁)
                (prodSndUCP (ℂ × ℂ) ℂ η) (prodFstUCP (ℂ × ℂ) ℂ δ₂)
          _ = @edist _ pm.toEDist (prodFstUCP (ℂ × ℂ) ℂ δ₁) (prodSndUCP (ℂ × ℂ) ℂ η) +
              @edist _ pm.toEDist (prodFstUCP (ℂ × ℂ) ℂ δ₂) (prodSndUCP (ℂ × ℂ) ℂ η) := by
              rw [L.ucpMongeKantorovichEDist_comm 1 (prodSndUCP (ℂ × ℂ) ℂ η)
                (prodFstUCP (ℂ × ℂ) ℂ δ₂)]; rfl
          _ ≤ couplingUCPHausdorffEDist L 1 + couplingUCPHausdorffEDist L 1 := add_le_add h1 h2
          _ = 2 * couplingUCPHausdorffEDist L 1 := (two_mul _).symm
      calc ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * couplingUCPHausdorffEDist L 1) := by
              simpa [mul_one] using mul_le_mul_right htri (2 : ℝ≥0∞)⁻¹
        _ = couplingUCPHausdorffEDist L 1 := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    have h1_le : (1 / 2 : ℝ) ≤
        matricialQuantumGromovHausdorffDist twoPointLipSeminorm (0 : ExtendedLipSeminorm ℂ) 1 := by
      rw [matricialQuantumGromovHausdorffDist_def,
        ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.toReal_mono (matricialQuantumGromovHausdorffEDist_lt_top
        isLipNorm_twoPointLipSeminorm isLipNorm_zero_complex 1).ne hle_edist
    exact h1_le.trans (matricialQuantumGromovHausdorffDist_le_complete
      isLipNorm_twoPointLipSeminorm isLipNorm_zero_complex 1)
  · let diagHom : ℂ →⋆ₐ[ℂ] ℂ × ℂ := (StarAlgHom.id ℂ ℂ).prod (StarAlgHom.id ℂ ℂ)
    simpa using completeQuantumGromovHausdorffDist_le_of_ucp_splitting
      isLipNorm_twoPointLipSeminorm isLipNorm_zero_complex (StarAlgHom.fst ℂ ℂ ℂ)
      (UCPMap.ofStarAlgHom diagHom) (fun _ ↦ rfl) (fun _ ↦ bot_le)
      (fun z ↦ by change twoPointLipSeminorm (z, z) ≤ 0; simp) zero_lt_one fun p _ ↦ by
        change ‖(p.1 - p.1, p.2 - p.1)‖ ≤ 1 * (‖p.1 - p.2‖₊ : ℝ≥0∞).toReal
        simp [Prod.norm_def, norm_sub_rev]

end ReflexivityAndBenchmark

end CStarAlgebra

end
