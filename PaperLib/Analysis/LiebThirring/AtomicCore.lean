module

public import PaperLib.Analysis.LiebThirring.AntisymmetricSpace
public import PaperLib.Analysis.UnboundedOperator.Friedrichs

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Compactly Supported Fermionic Atomic Core

This module defines the single-nucleus $N$-electron Coulomb potential
$$V_{N,Z}(\mathbf{x}) = -\sum_{n=1}^N \frac{Z}{\|\mathbf{x}_n\|}
  + \sum_{1 \le m < n \le N} \frac{1}{\|\mathbf{x}_m - \mathbf{x}_n\|}$$
on `CoulombEigenfunction.Config N`, constructs the smooth compactly supported antisymmetric core
`LiebThirring.atomicCore N q Z` of the non-relativistic $N$-fermion ($q$-spin) atomic Schrödinger
operator on `LiebThirring.AntisymmetricSpace N q`, proves density of `(atomicCore N q Z).domain`,
establishes the orthonormal-basis Dirichlet–Coulomb integration-by-parts identity
`LiebThirring.inner_atomicCore_eq_sum`, and deduces formal self-adjointness (symmetry) of
`atomicCore N q Z`.

## Main declarations

* `LiebThirring.atomicCoulombPotential`, `LiebThirring.atomicCoulombPotential_def`,
  `LiebThirring.atomicCoulombPotential_eq`, `LiebThirring.atomicCoulombPotential_zero_zero`:
  single-nucleus $N$-electron Coulomb potential and its explicit sum expansion.
* `LiebThirring.IsSmoothCompactAntisym`, `LiebThirring.isSmoothCompactAntisym_def`,
  `LiebThirring.isSmoothCompactAntisym_iff`: predicate for smooth compactly supported antisymmetric
  wavefunctions on `ManyBodySpinConfig N q`.
* `LiebThirring.atomicCore`, `LiebThirring.mem_atomicCore_domain_iff`,
  `LiebThirring.coe_atomicCore_apply_ae`: smooth compactly supported antisymmetric partial linear
  core $\mathring{H}_{N,Z} = -\frac{1}{2}\Delta + V_{N,Z}$ on `AntisymmetricSpace N q`.
* `LiebThirring.dense_atomicCore_domain`, `LiebThirring.inner_atomicCore_eq_sum`,
  `LiebThirring.isFormalAdjoint_atomicCore`: density of the core domain, Dirichlet–Coulomb
  sesquilinear form identity along any orthonormal basis of `Config N`, and formal
  self-adjointness.

## References

* T. Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*, Trans. Amer.
  Math. Soc. **70** (1951), 195–211.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapters 2–3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace LinearPMap

namespace LiebThirring

/-! ### Atomic Coulomb Potential and Smooth Compactly Supported Antisymmetric Core -/

/-- Single-nucleus $N$-electron Coulomb potential with nuclear charge `Z` at the origin:
$$V_{N,Z}(\mathbf{x}) = -\sum_{n=1}^N \frac{Z}{\|\mathbf{x}_n\|} +
  \sum_{1 \le m < n \le N} \frac{1}{\|\mathbf{x}_m - \mathbf{x}_n\|}.$$ -/
def atomicCoulombPotential (N : ℕ) (Z : ℝ) (x : CoulombEigenfunction.Config N) : ℝ :=
  CoulombEigenfunction.coulombPotential (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ Z) x

/-- Definitional unfolding of `LiebThirring.atomicCoulombPotential`. -/
theorem atomicCoulombPotential_def (N : ℕ) (Z : ℝ) (x : CoulombEigenfunction.Config N) :
    atomicCoulombPotential N Z x =
      CoulombEigenfunction.coulombPotential (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ Z) x := by
  rw [atomicCoulombPotential]

/-- Explicit sum formula for `atomicCoulombPotential N Z x`. -/
theorem atomicCoulombPotential_eq (N : ℕ) (Z : ℝ) (x : CoulombEigenfunction.Config N) :
    atomicCoulombPotential N Z x =
      -∑ n : Fin N, Z / ‖x n‖ +
        ∑ m : Fin N, ∑ n : Fin N, if m < n then (1 : ℝ) / ‖x m - x n‖ else 0 := by
  simp [atomicCoulombPotential_def, CoulombEigenfunction.coulombPotential_def]

@[simp]
theorem atomicCoulombPotential_zero_zero (x : CoulombEigenfunction.Config 0) :
    atomicCoulombPotential 0 0 x = 0 := by
  simp [atomicCoulombPotential_eq]

/-- Predicate for smooth, compactly supported, antisymmetric wavefunctions on
`ManyBodySpinConfig N q`. -/
def IsSmoothCompactAntisym (N q : ℕ) (Φ : ManyBodySpinConfig N q → ℂ) : Prop :=
  (∀ s : Fin N → Fin q, ContDiff ℝ ∞ (fun x ↦ Φ (x, s))) ∧
    (∀ s : Fin N → Fin q, HasCompactSupport (fun x ↦ Φ (x, s))) ∧
    ∀ (π : Equiv.Perm (Fin N)) (x : CoulombEigenfunction.Config N) (s : Fin N → Fin q),
      Φ (CoulombEigenfunction.permConfig π x, s ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ (x, s)

/-- Definitional unfolding of `LiebThirring.IsSmoothCompactAntisym`. -/
theorem isSmoothCompactAntisym_def (N q : ℕ) (Φ : ManyBodySpinConfig N q → ℂ) :
    IsSmoothCompactAntisym N q Φ ↔
      (∀ s : Fin N → Fin q, ContDiff ℝ ∞ (fun x ↦ Φ (x, s))) ∧
        (∀ s : Fin N → Fin q, HasCompactSupport (fun x ↦ Φ (x, s))) ∧
        ∀ (π : Equiv.Perm (Fin N)) (x : CoulombEigenfunction.Config N) (s : Fin N → Fin q),
          Φ (CoulombEigenfunction.permConfig π x, s ∘ π) =
            ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ (x, s) := by
  rw [IsSmoothCompactAntisym]

@[simp, grind =]
theorem isSmoothCompactAntisym_iff {N q : ℕ} {Φ : ManyBodySpinConfig N q → ℂ} :
    IsSmoothCompactAntisym N q Φ ↔
      (∀ s : Fin N → Fin q, ContDiff ℝ ∞ (fun x ↦ Φ (x, s))) ∧
        (∀ s : Fin N → Fin q, HasCompactSupport (fun x ↦ Φ (x, s))) ∧
        ∀ (π : Equiv.Perm (Fin N)) (x : CoulombEigenfunction.Config N) (s : Fin N → Fin q),
          Φ (CoulombEigenfunction.permConfig π x, s ∘ π) =
            ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ (x, s) :=
  isSmoothCompactAntisym_def N q Φ

private def smoothCompactAntisymSubmodule (N q : ℕ) :
    Submodule ℂ (ManyBodySpinConfig N q → ℂ) where
  carrier := {Φ | IsSmoothCompactAntisym N q Φ}
  zero_mem' := ⟨fun _ ↦ contDiff_const, fun _ ↦ HasCompactSupport.zero, fun _ _ _ ↦ by simp⟩
  add_mem' {Φ Ψ} hΦ hΨ :=
    ⟨fun s ↦ (hΦ.1 s).add (hΨ.1 s), fun s ↦ (hΦ.2.1 s).add (hΨ.2.1 s),
     fun π x s ↦ by simp only [Pi.add_apply, hΦ.2.2 π x s, hΨ.2.2 π x s, mul_add]⟩
  smul_mem' c {Φ} hΦ :=
    ⟨fun s ↦ (ContinuousLinearMap.mul ℝ ℂ c).contDiff.comp (hΦ.1 s), fun s ↦ (hΦ.2.1 s).smul_left,
     fun π x s ↦ by simp only [Pi.smul_apply, smul_eq_mul, hΦ.2.2 π x s]; ring⟩

private lemma memLp_of_isSmoothCompactAntisym {N q : ℕ} {Φ : ManyBodySpinConfig N q → ℂ}
    (hΦ : IsSmoothCompactAntisym N q Φ) : MemLp Φ 2 (manyBodyMeasure N q) :=
  memLp_two_manyBodyMeasure_of_forall fun s ↦
    (hΦ.1 s).continuous.memLp_of_hasCompactSupport (hΦ.2.1 s)

private lemma toLp_mem_antisymmetricSubspace {N q : ℕ} {Φ : ManyBodySpinConfig N q → ℂ}
    (hΦ : IsSmoothCompactAntisym N q Φ) :
    (memLp_of_isSmoothCompactAntisym hΦ).toLp Φ ∈ AntisymmetricSubspace N q := by
  let hlp := memLp_of_isSmoothCompactAntisym hΦ
  rw [mem_antisymmetricSubspace_iff]
  intro π
  apply Lp.ext
  filter_upwards [coeFn_permManyBodyLIE N q π (hlp.toLp Φ),
    (measurePreserving_permSpinConfig N q π).quasiMeasurePreserving.ae_eq_comp hlp.coeFn_toLp,
    Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (hlp.toLp Φ),
    hlp.coeFn_toLp] with p hp1 hp2 hp3 hp4
  dsimp only [Function.comp_apply] at hp2
  rw [hp1, ← permSpinConfig_def N q π p, hp2, permSpinConfig_def, hΦ.2.2 π p.1 p.2,
    hp3, Pi.smul_apply, hp4, smul_eq_mul]

private def toAntisymLinear (N q : ℕ) :
    smoothCompactAntisymSubmodule N q →ₗ[ℂ] AntisymmetricSpace N q where
  toFun Φ := ⟨(memLp_of_isSmoothCompactAntisym Φ.property).toLp Φ.val,
      toLp_mem_antisymmetricSubspace Φ.property⟩
  map_add' Φ Ψ := by
    apply Subtype.ext
    change (memLp_of_isSmoothCompactAntisym (Φ + Ψ).property).toLp (Φ + Ψ).val =
      (memLp_of_isSmoothCompactAntisym Φ.property).toLp Φ.val +
        (memLp_of_isSmoothCompactAntisym Ψ.property).toLp Ψ.val
    apply Lp.ext
    filter_upwards [(memLp_of_isSmoothCompactAntisym (Φ + Ψ).property).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_isSmoothCompactAntisym Φ.property).toLp Φ.val)
        ((memLp_of_isSmoothCompactAntisym Ψ.property).toLp Ψ.val),
      (memLp_of_isSmoothCompactAntisym Φ.property).coeFn_toLp,
      (memLp_of_isSmoothCompactAntisym Ψ.property).coeFn_toLp] with p hp1 hp2 hp3 hp4
    rw [hp1, Submodule.coe_add, Pi.add_apply, hp2, Pi.add_apply, hp3, hp4]
  map_smul' c Φ := by
    apply Subtype.ext
    change (memLp_of_isSmoothCompactAntisym (c • Φ).property).toLp (c • Φ).val =
      c • (memLp_of_isSmoothCompactAntisym Φ.property).toLp Φ.val
    apply Lp.ext
    filter_upwards [(memLp_of_isSmoothCompactAntisym (c • Φ).property).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_isSmoothCompactAntisym Φ.property).toLp Φ.val),
      (memLp_of_isSmoothCompactAntisym Φ.property).coeFn_toLp] with p hp1 hp2 hp3
    rw [hp1, Submodule.coe_smul, Pi.smul_apply, hp2, Pi.smul_apply, hp3]

private lemma toAntisymLinear_injective (N q : ℕ) :
    Function.Injective (toAntisymLinear N q) := by
  rw [injective_iff_map_eq_zero]
  intro Φ hΦ0
  have hΦ : IsSmoothCompactAntisym N q Φ.val := Φ.property
  have hlp0 : (memLp_of_isSmoothCompactAntisym Φ.property).toLp Φ.val = 0 :=
      congrArg Subtype.val hΦ0
  have hae0 : Φ.val =ᵐ[manyBodyMeasure N q] 0 :=
    (memLp_of_isSmoothCompactAntisym Φ.property).coeFn_toLp.symm.trans
      (hlp0 ▸ Lp.coeFn_zero ℂ 2 (manyBodyMeasure N q))
  apply Subtype.ext; ext ⟨x, s⟩
  exact congrFun ((hΦ.1 s).continuous.ae_eq_iff_eq volume continuous_const
    |>.mp ((ae_manyBodyMeasure_iff.mp hae0) s)) x

private def coreActionFun (N q : ℕ) (Z : ℝ) (Φ : ManyBodySpinConfig N q → ℂ)
    (p : ManyBodySpinConfig N q) : ℂ :=
  -(1 / 2 : ℂ) * Δ (fun x ↦ Φ (x, p.2)) p.1 + (atomicCoulombPotential N Z p.1 : ℂ) * Φ p

private lemma memLp_coreActionFun {N q : ℕ} (Z : ℝ) {Φ : ManyBodySpinConfig N q → ℂ}
    (hΦ : IsSmoothCompactAntisym N q Φ) :
    MemLp (coreActionFun N q Z Φ) 2 (manyBodyMeasure N q) := by
  refine memLp_two_manyBodyMeasure_of_forall fun s ↦ ?_
  have hkin : MemLp (fun x : CoulombEigenfunction.Config N ↦
      -(1 / 2 : ℂ) * Δ (fun y ↦ Φ (y, s)) x) 2 volume :=
    (continuous_const.mul ((hΦ.1 s).of_le (by simp)).continuous_laplacian)
      |>.memLp_of_hasCompactSupport ((hΦ.2.1 s).laplacian.mul_left)
  have hpot_meas : AEStronglyMeasurable (fun x : CoulombEigenfunction.Config N ↦
      (atomicCoulombPotential N Z x : ℂ) * Φ (x, s)) volume := by
    have hV_meas : AEStronglyMeasurable
        (fun x : CoulombEigenfunction.Config N ↦ (atomicCoulombPotential N Z x : ℂ)) volume := by
      simp only [atomicCoulombPotential_eq]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable (by fun_prop)
    exact hV_meas.mul (hΦ.1 s).continuous.aestronglyMeasurable
  have hpot : MemLp (fun x : CoulombEigenfunction.Config N ↦
      (atomicCoulombPotential N Z x : ℂ) * Φ (x, s)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hpot_meas]
    have hloc := CoulombEigenfunction.locallyIntegrable_coulombPotential_sq (N := N)
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ Z)
    have hsq_cont : Continuous (fun x : CoulombEigenfunction.Config N ↦ ‖Φ (x, s)‖ ^ 2) :=
      (hΦ.1 s).continuous.norm.pow 2
    have hsq_cpt : HasCompactSupport (fun x : CoulombEigenfunction.Config N ↦ ‖Φ (x, s)‖ ^ 2) :=
      (hΦ.2.1 s).comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
    refine (hloc.integrable_smul_left_of_hasCompactSupport hsq_cont hsq_cpt).congr
      (ae_of_all _ fun x ↦ ?_)
    simp [atomicCoulombPotential_def, mul_pow, mul_comm]
  exact hkin.add hpot

private lemma coreActionFun_perm {N q : ℕ} (Z : ℝ) {Φ : ManyBodySpinConfig N q → ℂ}
    (hΦ : IsSmoothCompactAntisym N q Φ) (π : Equiv.Perm (Fin N)) (p : ManyBodySpinConfig N q) :
    coreActionFun N q Z Φ (permSpinConfig N q π p) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * coreActionFun N q Z Φ p := by
  rcases p with ⟨x, s⟩
  rw [permSpinConfig_apply]
  dsimp only [coreActionFun]
  let c : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)
  have hlap1 : Δ (fun y ↦ Φ (y, s ∘ π)) (CoulombEigenfunction.permConfig π x) =
      Δ (fun y ↦ Φ (CoulombEigenfunction.permConfig π y, s ∘ π)) x :=
    (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right
      (CoulombEigenfunction.permConfig π) (fun y ↦ Φ (y, s ∘ π))) x).symm
  have hfun : (fun y ↦ Φ (CoulombEigenfunction.permConfig π y, s ∘ π)) =
      (ContinuousLinearMap.mul ℝ ℂ c) ∘ (fun y ↦ Φ (y, s)) := funext fun y ↦ hΦ.2.2 π y s
  have hlap2 : Δ (fun y ↦ Φ (CoulombEigenfunction.permConfig π y, s ∘ π)) x =
      c * Δ (fun y ↦ Φ (y, s)) x := by
    rw [hfun]
    exact ((hΦ.1 s).contDiffAt.of_le (by simp)).laplacian_CLM_comp_left
      (l := ContinuousLinearMap.mul ℝ ℂ c)
  have hpot : atomicCoulombPotential N Z (CoulombEigenfunction.permConfig π x) =
      atomicCoulombPotential N Z x := by
    simp only [atomicCoulombPotential_def, CoulombEigenfunction.coulombPotential_perm]
  rw [hlap1, hlap2, hpot, hΦ.2.2 π x s]; ring

private lemma coreActionFun_mem_antisym {N q : ℕ} (Z : ℝ) {Φ : ManyBodySpinConfig N q → ℂ}
    (hΦ : IsSmoothCompactAntisym N q Φ) :
    (memLp_coreActionFun Z hΦ).toLp (coreActionFun N q Z Φ) ∈ AntisymmetricSubspace N q := by
  let hlp := memLp_coreActionFun Z hΦ
  rw [mem_antisymmetricSubspace_iff]
  intro π; apply Lp.ext
  filter_upwards [coeFn_permManyBodyLIE N q π (hlp.toLp (coreActionFun N q Z Φ)),
    (measurePreserving_permSpinConfig N q π).quasiMeasurePreserving.ae_eq_comp hlp.coeFn_toLp,
    Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (hlp.toLp (coreActionFun N q Z Φ)),
    hlp.coeFn_toLp] with p hp1 hp2 hp3 hp4
  dsimp only [Function.comp_apply] at hp2
  rw [hp1, ← permSpinConfig_def N q π p, hp2, coreActionFun_perm Z hΦ π p,
    hp3, Pi.smul_apply, hp4, smul_eq_mul]

private def coreActionLinear (N q : ℕ) (Z : ℝ) :
    smoothCompactAntisymSubmodule N q →ₗ[ℂ] AntisymmetricSpace N q where
  toFun Φ :=
    ⟨(memLp_coreActionFun Z Φ.property).toLp
        (coreActionFun N q Z Φ.val), coreActionFun_mem_antisym Z Φ.property⟩
  map_add' Φ Ψ := by
    have hΦ : IsSmoothCompactAntisym N q Φ.val := Φ.property
    have hΨ : IsSmoothCompactAntisym N q Ψ.val := Ψ.property
    apply Subtype.ext
    change (memLp_coreActionFun Z (Φ + Ψ).property).toLp (coreActionFun N q Z (Φ + Ψ).val) =
      (memLp_coreActionFun Z Φ.property).toLp (coreActionFun N q Z Φ.val) +
        (memLp_coreActionFun Z Ψ.property).toLp (coreActionFun N q Z Ψ.val)
    apply Lp.ext
    filter_upwards [(memLp_coreActionFun Z (Φ + Ψ).property).coeFn_toLp,
      Lp.coeFn_add ((memLp_coreActionFun Z Φ.property).toLp (coreActionFun N q Z Φ.val))
        ((memLp_coreActionFun Z Ψ.property).toLp (coreActionFun N q Z Ψ.val)),
      (memLp_coreActionFun Z Φ.property).coeFn_toLp,
      (memLp_coreActionFun Z Ψ.property).coeFn_toLp] with p hp1 hp2 hp3 hp4
    rw [hp1, hp2, Pi.add_apply, hp3, hp4]
    dsimp only [coreActionFun, Submodule.coe_add, Pi.add_apply]
    have hlap := ((hΦ.1 p.2).contDiffAt.of_le (by simp)).laplacian_add
      ((hΨ.1 p.2).contDiffAt.of_le (by simp)) (x := p.1)
    change -(1 / 2 : ℂ) * Δ ((fun x ↦ Φ.val (x, p.2)) + (fun x ↦ Ψ.val (x, p.2))) p.1 +
        (atomicCoulombPotential N Z p.1 : ℂ) * (Φ.val p + Ψ.val p) = _
    rw [hlap]; ring
  map_smul' c Φ := by
    have hΦ : IsSmoothCompactAntisym N q Φ.val := Φ.property
    apply Subtype.ext
    change (memLp_coreActionFun Z (c • Φ).property).toLp (coreActionFun N q Z (c • Φ).val) =
      c • (memLp_coreActionFun Z Φ.property).toLp (coreActionFun N q Z Φ.val)
    apply Lp.ext
    filter_upwards [(memLp_coreActionFun Z (c • Φ).property).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_coreActionFun Z Φ.property).toLp (coreActionFun N q Z Φ.val)),
      (memLp_coreActionFun Z Φ.property).coeFn_toLp] with p hp1 hp2 hp3
    rw [hp1, hp2, Pi.smul_apply, hp3, smul_eq_mul]
    dsimp only [coreActionFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hlap := ((hΦ.1 p.2).contDiffAt.of_le (by simp)).laplacian_CLM_comp_left
      (l := ContinuousLinearMap.mul ℝ ℂ c) (x := p.1)
    change -(1 / 2 : ℂ) * Δ ((ContinuousLinearMap.mul ℝ ℂ c) ∘ (fun x ↦ Φ.val (x, p.2))) p.1 +
        (atomicCoulombPotential N Z p.1 : ℂ) * (c * Φ.val p) = _
    rw [hlap]
    simp only [Function.comp_apply, ContinuousLinearMap.mul_apply']
    ring

/-- The smooth compactly supported antisymmetric core of the $N$-electron ($q$-spin) atomic
Schrödinger operator with nuclear charge `Z`. -/
def atomicCore (N q : ℕ) (Z : ℝ) : AntisymmetricSpace N q →ₗ.[ℂ] AntisymmetricSpace N q where
  domain := LinearMap.range (toAntisymLinear N q)
  toFun := (coreActionLinear N q Z).comp
    (LinearEquiv.ofInjective (toAntisymLinear N q) (toAntisymLinear_injective N q)).symm.toLinearMap

/-- Characterization of `(atomicCore N q Z).domain` via smooth compactly supported antisymmetric
representatives. -/
theorem mem_atomicCore_domain_iff {N q : ℕ} {Z : ℝ} {ψ : AntisymmetricSpace N q} :
    ψ ∈ (atomicCore N q Z).domain ↔
      ∃ Φ : ManyBodySpinConfig N q → ℂ,
        IsSmoothCompactAntisym N q Φ ∧
          (((ψ : AntisymmetricSpace N q) : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ)
            =ᵐ[manyBodyMeasure N q] Φ := by
  change ψ ∈ LinearMap.range (toAntisymLinear N q) ↔ _
  constructor
  · rintro ⟨⟨Φ, hΦ⟩, rfl⟩
    exact ⟨Φ, hΦ, (memLp_of_isSmoothCompactAntisym hΦ).coeFn_toLp⟩
  · rintro ⟨Φ, hΦ, hae⟩
    exact ⟨⟨Φ, hΦ⟩, Subtype.ext (Lp.ext ((memLp_of_isSmoothCompactAntisym hΦ).coeFn_toLp.trans
      hae.symm))⟩

/-- Pointwise almost-everywhere action of `atomicCore N q Z` on a smooth compactly supported
antisymmetric representative `Φ`. -/
theorem coe_atomicCore_apply_ae {N q : ℕ} {Z : ℝ} (ψ : (atomicCore N q Z).domain)
    {Φ : ManyBodySpinConfig N q → ℂ} (hΦ : IsSmoothCompactAntisym N q Φ)
    (hψ : (((ψ : AntisymmetricSpace N q) : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ)
      =ᵐ[manyBodyMeasure N q] Φ) :
    (((atomicCore N q Z ψ : AntisymmetricSpace N q) : ManyBodySpace N q) :
        ManyBodySpinConfig N q → ℂ)
      =ᵐ[manyBodyMeasure N q]
      fun p ↦ -(1 / 2 : ℂ) * Δ (fun x ↦ Φ (x, p.2)) p.1 +
        (atomicCoulombPotential N Z p.1 : ℂ) * Φ p := by
  have heq : toAntisymLinear N q ⟨Φ, hΦ⟩ = (ψ : AntisymmetricSpace N q) :=
    Subtype.ext (Lp.ext ((memLp_of_isSmoothCompactAntisym hΦ).coeFn_toLp.trans hψ.symm))
  let ψ' : LinearMap.range (toAntisymLinear N q) :=
    ⟨(ψ : AntisymmetricSpace N q), by simpa only [atomicCore] using ψ.property⟩
  let e := LinearEquiv.ofInjective (toAntisymLinear N q) (toAntisymLinear_injective N q)
  have hsymm : e.symm ψ' = ⟨Φ, hΦ⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext heq.symm
  have happ : atomicCore N q Z ψ = coreActionLinear N q Z ⟨Φ, hΦ⟩ := by
    change coreActionLinear N q Z (e.symm ψ') = _
    rw [hsymm]
  rw [happ]
  exact (memLp_coreActionFun Z hΦ).coeFn_toLp

/-! ### Density of the Core Domain -/

private lemma exists_contDiff_hasCompactSupport_toLp_lt {N : ℕ}
    (g : Lp ℂ 2 (volume : Measure (CoulombEigenfunction.Config N))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : CoulombEigenfunction.Config N → ℂ) (hφ : MemLp φ 2 volume),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ‖g - hφ.toLp φ‖ < ε := by
  obtain ⟨u, hu_ball, φ, hu_ae, hφ_cpt, hφ_cd⟩ := Metric.dense_iff.mp
    (Lp.dense_hasCompactSupport_contDiff (p := 2) ENNReal.ofNat_ne_top) g ε hε
  have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cpt
  have hu_eq : u = hφ_mem.toLp φ := Lp.ext (hu_ae.trans hφ_mem.coeFn_toLp.symm)
  rw [hu_eq, mem_ball, dist_comm, dist_eq_norm] at hu_ball
  exact ⟨φ, hφ_mem, hφ_cd, hφ_cpt, hu_ball⟩

private lemma contDiff_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using contDiff_const
  | cons a S ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma hasCompactSupport_sum_apply {ι X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    (S : Finset ι) {f : ι → X → Y} (hf : ∀ i ∈ S, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty =>
    change HasCompactSupport (0 : X → Y)
    exact HasCompactSupport.zero
  | cons a S ha ih =>
    simp_rw [Finset.sum_cons]
    change HasCompactSupport (f a + fun x ↦ ∑ i ∈ S, f i x)
    exact (hf a (Finset.mem_cons_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma coeFn_sum_lp {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (S : Finset ι)
    (g : ι → Lp ℂ 2 μ) :
    ⇑(∑ i ∈ S, g i) =ᵐ[μ] fun p ↦ ∑ i ∈ S, g i p := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | cons a S ha ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ S, g i), ih] with p hp1 hp2
    rw [hp1, Pi.add_apply, hp2, Finset.sum_cons]

/-- `(atomicCore N q Z).domain` is dense in `AntisymmetricSpace N q`. -/
theorem dense_atomicCore_domain (N q : ℕ) (Z : ℝ) :
    Dense ((atomicCore N q Z).domain : Set (AntisymmetricSpace N q)) := by
  rw [Metric.dense_iff]
  intro ψ ε hε
  by_cases hemp : IsEmpty (Fin N → Fin q)
  · refine ⟨0, ?_, (atomicCore N q Z).domain.zero_mem⟩
    rw [mem_ball, dist_zero_left]
    have hψ0 : ψ = 0 :=
      Subtype.ext (Lp.ext (ae_manyBodyMeasure_iff.mpr fun s ↦ (hemp.false s).elim))
    simpa [hψ0] using hε
  · rw [not_isEmpty_iff] at hemp
    have hcard_pos : 0 < Fintype.card (Fin N → Fin q) := Fintype.card_pos_iff.mpr hemp
    let δ : ℝ := ε / Real.sqrt (Fintype.card (Fin N → Fin q) : ℝ)
    have hδ : 0 < δ := by positivity
    choose φ hφ_mem hφ_cd hφ_cpt hφ_lt using fun s : Fin N → Fin q ↦
      exists_contDiff_hasCompactSupport_toLp_lt
        ((memLp_two_slice_of_manyBodyMeasure (Lp.memLp (ψ : ManyBodySpace N q)) s).toLp
          (fun x ↦ (ψ : ManyBodySpace N q) (x, s))) hδ
    let Φ₀ : ManyBodySpinConfig N q → ℂ := fun p ↦ φ p.2 p.1
    have hΦ₀_mem : MemLp Φ₀ 2 (manyBodyMeasure N q) := memLp_two_manyBodyMeasure_of_forall hφ_mem
    have hnorm_Φ₀ : ‖(ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀‖ < ε := by
      have hsq : ‖(ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀‖ ^ 2 < ε ^ 2 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
          ← integral_re (L2.integrable_inner _ _),
          integral_manyBodyMeasure (L2.integrable_inner _ _).re]
        have hslice : ∀ s : Fin N → Fin q,
            (∫ x : CoulombEigenfunction.Config N,
              RCLike.re ⟪((ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀) (x, s),
                ((ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀) (x, s)⟫_ℂ ∂volume) < δ ^ 2 := by
          intro s
          let gs := (memLp_two_slice_of_manyBodyMeasure (Lp.memLp (ψ : ManyBodySpace N q)) s).toLp
            (fun x ↦ (ψ : ManyBodySpace N q) (x, s))
          have hlt_sq : ‖gs - (hφ_mem s).toLp (φ s)‖ ^ 2 < δ ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (gs - (hφ_mem s).toLp (φ s))]) (hφ_lt s)
          rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
            ← integral_re (L2.integrable_inner _ _)] at hlt_sq
          refine lt_of_eq_of_lt (integral_congr_ae ?_) hlt_sq
          filter_upwards [(ae_manyBodyMeasure_iff.mp
              (Lp.coeFn_sub (ψ : ManyBodySpace N q) (hΦ₀_mem.toLp Φ₀))) s,
            (ae_manyBodyMeasure_iff.mp hΦ₀_mem.coeFn_toLp) s,
            Lp.coeFn_sub gs ((hφ_mem s).toLp (φ s)),
            (memLp_two_slice_of_manyBodyMeasure (Lp.memLp (ψ : ManyBodySpace N q)) s).coeFn_toLp,
            (hφ_mem s).coeFn_toLp] with x hx1 hx2 hx3 hx4 hx5
          rw [hx1, Pi.sub_apply, hx2, hx3, Pi.sub_apply, hx4, hx5]
        calc (∑ s : Fin N → Fin q, ∫ x : CoulombEigenfunction.Config N,
                RCLike.re ⟪((ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀) (x, s),
                  ((ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀) (x, s)⟫_ℂ ∂volume)
            < ∑ _s : Fin N → Fin q, δ ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hslice s
          _ = ε ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp [δ]
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
                mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard_pos.ne')]
      nlinarith [norm_nonneg ((ψ : ManyBodySpace N q) - hΦ₀_mem.toLp Φ₀)]
    let Φ : ManyBodySpinConfig N q → ℂ := fun p ↦
      ((Nat.factorial N : ℂ)⁻¹) *
        ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ₀ (permSpinConfig N q π p)
    have hΦ_sca : IsSmoothCompactAntisym N q Φ := by
      refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun σ x s ↦ ?_⟩
      · refine contDiff_const.mul (contDiff_sum_apply Finset.univ fun π _ ↦ contDiff_const.mul ?_)
        simp_rw [permSpinConfig_apply]
        exact (hφ_cd (s ∘ π)).comp (CoulombEigenfunction.permConfig π).contDiff
      · refine HasCompactSupport.mul_left
          (hasCompactSupport_sum_apply Finset.univ fun π _ ↦ HasCompactSupport.mul_left ?_)
        simp_rw [permSpinConfig_apply]
        exact (hφ_cpt (s ∘ π)).comp_homeomorph (CoulombEigenfunction.permConfig π).toHomeomorph
      · dsimp only [Φ]
        have hsum : (∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
              Φ₀ (permSpinConfig N q π (CoulombEigenfunction.permConfig σ x, s ∘ σ))) =
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ τ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign τ : ℤ) : ℂ) * Φ₀ (permSpinConfig N q τ (x, s)) := by
          simp_rw [← permSpinConfig_apply N q σ x s]
          rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          change ((Equiv.Perm.sign (σ⁻¹ * τ) : ℤ) : ℂ) *
              Φ₀ (permSpinConfig N q (σ⁻¹ * τ) (permSpinConfig N q σ (x, s))) = _
          rw [← permSpinConfig_mul, mul_inv_cancel_left, map_mul, Equiv.Perm.sign_inv,
            Units.val_mul, Int.cast_mul, mul_assoc]
        rw [hsum]; ring
    let η : AntisymmetricSpace N q := toAntisymLinear N q ⟨Φ, hΦ_sca⟩
    have hη_mem : η ∈ (atomicCore N q Z).domain := ⟨⟨Φ, hΦ_sca⟩, rfl⟩
    have hη_coe : (η : ManyBodySpace N q) = antisymmetrizeCLM N q (hΦ₀_mem.toLp Φ₀) := by
      apply Lp.ext
      have hsum_ae : ⇑(antisymmetrizeCLM N q (hΦ₀_mem.toLp Φ₀)) =ᵐ[manyBodyMeasure N q] Φ := by
        rw [antisymmetrizeCLM_def, smul_apply, sum_apply]
        let term : Equiv.Perm (Fin N) → ManyBodySpace N q := fun π ↦
          (((Equiv.Perm.sign π : ℤ) : ℂ) •
            (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap) (hΦ₀_mem.toLp Φ₀)
        filter_upwards [Lp.coeFn_smul ((Nat.factorial N : ℂ)⁻¹) (∑ π, term π),
          coeFn_sum_lp Finset.univ term,
          ae_all_iff.mpr fun π : Equiv.Perm (Fin N) ↦
            Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ)
              (permManyBodyLIE N q π (hΦ₀_mem.toLp Φ₀)),
          ae_all_iff.mpr fun π : Equiv.Perm (Fin N) ↦
            coeFn_permManyBodyLIE N q π (hΦ₀_mem.toLp Φ₀),
          ae_all_iff.mpr fun π : Equiv.Perm (Fin N) ↦
            (measurePreserving_permSpinConfig N q π).quasiMeasurePreserving.ae_eq_comp
              hΦ₀_mem.coeFn_toLp] with p hp_smul hp_sum hp_psmul hp_perm hp_comp
        rw [hp_smul, Pi.smul_apply, hp_sum, smul_eq_mul]
        dsimp only [Φ]
        congr 1
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        dsimp only [term]
        simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry]
        have hcomp_π := hp_comp π
        dsimp only [Function.comp_apply] at hcomp_π
        rw [hp_psmul π, Pi.smul_apply, smul_eq_mul, hp_perm π]
        congr 1
        rw [← permSpinConfig_def]
        exact hcomp_π
      exact (memLp_of_isSmoothCompactAntisym hΦ_sca).coeFn_toLp.trans hsum_ae.symm
    refine ⟨η, ?_, hη_mem⟩
    rw [mem_ball, dist_comm, dist_eq_norm]
    change ‖((ψ - η : AntisymmetricSpace N q) : ManyBodySpace N q)‖ < ε
    rw [Submodule.coe_sub, hη_coe, ← antisymmetrizeCLM_eq_self ψ.property, ← map_sub]
    exact (norm_antisymmetrizeCLM_apply_le _).trans_lt hnorm_Φ₀

/-! ### Dirichlet–Coulomb Sesquilinear Form Identity and Symmetry -/

private lemma integral_conj_mul_neg_laplacian {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u v : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ x : E, starRingEnd ℂ (u x) * (-Δ v x) =
      ∑ i : ι, ∫ x : E, starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i) := by
  let c : E → ℂ := fun x ↦ Complex.conjCLE (u x)
  have hc_cd : ContDiff ℝ ∞ c := Complex.conjCLE.contDiff.comp hu
  have hc_cpt : HasCompactSupport c := huc.comp_left (map_zero _)
  let w : ι → E → ℂ := fun i x ↦ fderiv ℝ v x (b i)
  have hw_cd : ∀ i, ContDiff ℝ ∞ (w i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℂ (b i)).contDiff.comp (hv.fderiv_right (m := ∞) (by simp))
  have hw_cpt : ∀ i, HasCompactSupport (w i) := fun i ↦
    (hvc.fderiv ℝ).comp_left (g := ContinuousLinearMap.apply ℝ ℂ (b i)) (map_zero _)
  have hterm : ∀ i : ι,
      (∫ x : E, starRingEnd ℂ (u x) * (-fderiv ℝ (w i) x (b i))) =
        ∫ x : E, starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i) := fun i ↦ by
    let g : E → ℂ := fun x ↦ c x • w i x
    have hg_cd : ContDiff ℝ 1 g := (hc_cd.smul (hw_cd i)).of_le (by simp)
    have hg_cpt : HasCompactSupport g := hc_cpt.smul_right
    have hzero : ∫ x : E, fderiv ℝ g x (b i) = 0 :=
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hg_cd hg_cpt (b i)
    have hint_g : Integrable (fun x : E ↦ fderiv ℝ g x (b i)) volume :=
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport hg_cd hg_cpt (b i)
    have hleib : ∀ x : E, fderiv ℝ g x (b i) =
        c x * fderiv ℝ (w i) x (b i) +
          starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i) := fun x ↦ by
      have hfd := fderiv_fun_smul (hc_cd.differentiable (by simp) x)
        ((hw_cd i).differentiable (by simp) x)
      have hfc : fderiv ℝ c x (b i) = starRingEnd ℂ (fderiv ℝ u x (b i)) := by
        have hcomp : HasFDerivAt c
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
          Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
            (hu.differentiable (by simp) x).hasFDerivAt
        simpa using congrArg (fun L : E →L[ℝ] ℂ ↦ L (b i)) hcomp.fderiv
      have happ := congrArg (fun L : E →L[ℝ] ℂ ↦ L (b i)) hfd
      simpa only [g, w, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, hfc] using happ
    have hint_grad : Integrable
        (fun x : E ↦ starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i)) volume :=
      ((Complex.continuous_conj.comp ((ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp
        (hu.continuous_fderiv (by simp)))).mul (hw_cd i).continuous)
        |>.integrable_of_hasCompactSupport (hw_cpt i).mul_left
    calc ∫ x : E, starRingEnd ℂ (u x) * (-fderiv ℝ (w i) x (b i))
        = ∫ x : E, (starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i) -
            fderiv ℝ g x (b i)) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [hleib x]
          dsimp only [c, Complex.conjCLE_apply]
          ring
      _ = (∫ x : E, starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i)) -
            ∫ x : E, fderiv ℝ g x (b i) := integral_sub hint_grad hint_g
      _ = ∫ x : E, starRingEnd ℂ (fderiv ℝ u x (b i)) * fderiv ℝ v x (b i) := by
          rw [hzero, sub_zero]
  have hsum_int : ∀ i : ι, Integrable
      (fun x : E ↦ starRingEnd ℂ (u x) * (-fderiv ℝ (w i) x (b i))) volume := fun i ↦
    (hc_cd.continuous.mul (((ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp
      ((hw_cd i).continuous_fderiv (by simp))).neg)).integrable_of_hasCompactSupport
      hc_cpt.mul_right
  have hpt : ∀ x : E, starRingEnd ℂ (u x) * (-Δ v x) =
      ∑ i : ι, starRingEnd ℂ (u x) * (-fderiv ℝ (w i) x (b i)) := fun x ↦ by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)]
    simp only [w, ← Finset.sum_neg_distrib, Finset.mul_sum]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Along any orthonormal basis `b` of `CoulombEigenfunction.Config N`, the sesquilinear form
`⟪ψ₁, atomicCore N q Z ψ₂⟫_ℂ` decomposes into the spin-summed Dirichlet directional-derivative
form plus the Coulomb potential expectation. -/
theorem inner_atomicCore_eq_sum {N q : ℕ} {Z : ℝ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (CoulombEigenfunction.Config N))
    (ψ₁ ψ₂ : (atomicCore N q Z).domain) {Φ₁ Φ₂ : ManyBodySpinConfig N q → ℂ}
    (hΦ₁ : IsSmoothCompactAntisym N q Φ₁) (hΦ₂ : IsSmoothCompactAntisym N q Φ₂)
    (hψ₁ : (((ψ₁ : AntisymmetricSpace N q) : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ)
      =ᵐ[manyBodyMeasure N q] Φ₁)
    (hψ₂ : (((ψ₂ : AntisymmetricSpace N q) : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ)
      =ᵐ[manyBodyMeasure N q] Φ₂) :
    ⟪(ψ₁ : AntisymmetricSpace N q), atomicCore N q Z ψ₂⟫_ℂ =
      ∑ s : Fin N → Fin q,
        ((1 / 2 : ℂ) *
            (∑ i : ι, ∫ x : CoulombEigenfunction.Config N,
              starRingEnd ℂ (fderiv ℝ (fun y ↦ Φ₁ (y, s)) x (b i)) *
                fderiv ℝ (fun y ↦ Φ₂ (y, s)) x (b i)) +
          ∫ x : CoulombEigenfunction.Config N,
            (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (Φ₁ (x, s)) * Φ₂ (x, s)) := by
  have hae₂ := coe_atomicCore_apply_ae ψ₂ hΦ₂ hψ₂
  change ⟪((ψ₁ : AntisymmetricSpace N q) : ManyBodySpace N q),
    ((atomicCore N q Z ψ₂ : AntisymmetricSpace N q) : ManyBodySpace N q)⟫_ℂ = _
  rw [L2.inner_def, integral_manyBodyMeasure (L2.integrable_inner _ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcongr : (∫ x : CoulombEigenfunction.Config N,
      ⟪((ψ₁ : AntisymmetricSpace N q) : ManyBodySpace N q) (x, s),
        ((atomicCore N q Z ψ₂ : AntisymmetricSpace N q) : ManyBodySpace N q) (x, s)⟫_ℂ) =
      ∫ x : CoulombEigenfunction.Config N,
        ((1 / 2 : ℂ) * (starRingEnd ℂ (Φ₁ (x, s)) * (-Δ (fun y ↦ Φ₂ (y, s)) x)) +
          (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (Φ₁ (x, s)) * Φ₂ (x, s)) := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_manyBodyMeasure_iff.mp hψ₁) s,
      (ae_manyBodyMeasure_iff.mp hae₂) s] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply']; ring
  have hkin_int : Integrable (fun x : CoulombEigenfunction.Config N ↦
      (1 / 2 : ℂ) * (starRingEnd ℂ (Φ₁ (x, s)) * (-Δ (fun y ↦ Φ₂ (y, s)) x))) volume :=
    (continuous_const.mul ((Complex.continuous_conj.comp (hΦ₁.1 s).continuous).mul
      ((hΦ₂.1 s).of_le (by simp)).continuous_laplacian.neg)).integrable_of_hasCompactSupport
      (((hΦ₁.2.1 s).comp_left (map_zero _)).mul_right.mul_left)
  have hpot_int : Integrable (fun x : CoulombEigenfunction.Config N ↦
      (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (Φ₁ (x, s)) * Φ₂ (x, s)) volume := by
    have hconj_lp : MemLp (fun x : CoulombEigenfunction.Config N ↦ starRingEnd ℂ (Φ₁ (x, s)))
        2 volume :=
      (Complex.continuous_conj.comp (hΦ₁.1 s).continuous).memLp_of_hasCompactSupport
        ((hΦ₁.2.1 s).comp_left (map_zero _))
    simpa only [atomicCoulombPotential_def] using
      CoulombEigenfunction.integrable_coulombPotential_mul_of_memLp
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ Z) hconj_lp (hΦ₂.1 s).continuous (hΦ₂.2.1 s)
  rw [hcongr, integral_add hkin_int hpot_int, integral_const_mul,
    integral_conj_mul_neg_laplacian b (hΦ₁.1 s) (hΦ₁.2.1 s) (hΦ₂.1 s) (hΦ₂.2.1 s)]

/-- `atomicCore N q Z` is symmetric (`IsFormalAdjoint`) on `AntisymmetricSpace N q`. -/
theorem isFormalAdjoint_atomicCore (N q : ℕ) (Z : ℝ) :
    (atomicCore N q Z).IsFormalAdjoint (atomicCore N q Z) := by
  intro ψ₁ ψ₂
  obtain ⟨Φ₁, hΦ₁, hψ₁⟩ := mem_atomicCore_domain_iff.mp ψ₁.property
  obtain ⟨Φ₂, hΦ₂, hψ₂⟩ := mem_atomicCore_domain_iff.mp ψ₂.property
  let b := stdOrthonormalBasis ℝ (CoulombEigenfunction.Config N)
  have h12 := inner_atomicCore_eq_sum b ψ₁ ψ₂ hΦ₁ hΦ₂ hψ₁ hψ₂
  have h21 := inner_atomicCore_eq_sum b ψ₂ ψ₁ hΦ₂ hΦ₁ hψ₂ hψ₁
  rw [← inner_conj_symm (atomicCore N q Z ψ₁) (ψ₂ : AntisymmetricSpace N q)]
  change starRingEnd ℂ ⟪(ψ₂ : AntisymmetricSpace N q), atomicCore N q Z ψ₁⟫_ℂ = _
  rw [h21, h12, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, map_add, map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  · rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring

end LiebThirring

end
