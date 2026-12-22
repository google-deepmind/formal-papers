module

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import TauCeti.Geometry.Contact.Contactomorphism

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Forced Nonholonomic Variational Integrators and Discrete Contact Integrators

Variational mechanics with external discrete forces, affine nonholonomic velocity constraints,
discrete Herglotz action principles for dissipative/contact systems, and contactomorphism
preservation bridged to `TauCeti.innerProductContactForm`:
1. Forced discrete Lagrange–d'Alembert principle (`↔`) on real normed spaces `E`, a rank-free
   finite-dimensional matrix annihilator equivalence on `Fin n → ℝ`, discrete affine nonholonomic
   constraint maps, admissible variations, and the forced nonholonomic discrete Lagrange–d'Alembert
   equivalence (`↔`).
2. Discrete Herglotz variational mechanics for action-dependent discrete Lagrangians
   `Ld : E → E → ℝ → ℝ → ℝ`: partial Fréchet/scalar derivatives, coordinate-partial evaluation on
   `Fin n → ℝ`, implicit-function-theorem existence of perturbed discrete action families, exact
   first-variation recurrences, local and terminal discrete Herglotz variational principles (`↔`),
   and the action-explicit (`D₄ = 0`) specialization.
3. Discrete contact momenta, momentum-matching equivalence (`↔`), and conformal pullback /
   contactomorphism / coorientation-preservation theorems for smooth discrete contact steps on
   `V × V × ℝ` equipped with `TauCeti.innerProductContactForm V`.
4. Concrete positive and negative benchmark witnesses: an explicit global contactomorphism for the
   damped free-particle midpoint contact integrator on `ℝ × ℝ × ℝ` with conformal factor `1 / 3`,
   and a non-stationary spike counterexample.

## Main declarations
- Forced & nonholonomic mechanics: `IsForcedDiscreteEulerLagrange`,
  `isStationary_forcedDiscreteLA_iff_isForcedDiscreteEulerLagrange`,
  `exists_transpose_mulVec_iff_forall_mulVec_eq_zero`, `discreteConstraintMap`,
  `discreteConstraintSet`, `mem_discreteConstraintSet_diag`, `IsAdmissibleVariation`,
  `IsNonholonomicForcedDiscreteEL`, `isStationary_nonholonomicForcedDiscreteLA_iff`.
- Discrete Herglotz principle: `discreteHerglotzD1`, `discreteHerglotzD2`,
  `discreteHerglotzD3`, `discreteHerglotzD4`, `discreteHerglotzD1_single`,
  `discreteHerglotzD2_single`, `IsDiscreteHerglotzAction`, `IsDiscreteHerglotzEL`,
  `exists_discreteHerglotzAction_family`, `hasDerivAt_discreteHerglotzAction_succ`,
  `hasDerivAt_discreteHerglotzAction_single`,
  `hasDerivAt_discreteHerglotzAction_last_of_pairing_zero`,
  `isDiscreteHerglotzLocalStationary_iff_isDiscreteHerglotzEL`,
  `isDiscreteHerglotzStationary_iff_isDiscreteHerglotzEL`,
  `isDiscreteHerglotzEL_of_indep_sndAction`.
- Contact momenta & contactomorphisms: `discreteContactMomentumMinus`,
  `discreteContactMomentumPlus`, `isDiscreteHerglotzEL_iff_contactMomentum_match`,
  `mpullback_innerProductContactForm_of_discreteHerglotzStep`,
  `isContactomorphism_of_discreteHerglotzStep`,
  `preservesCoorientation_of_discreteHerglotzStep`.
- Witnesses: `dampedFreeParticleContactStep`,
  `isContactomorphism_dampedFreeParticleContactStep`,
  `preservesCoorientation_dampedFreeParticleContactStep`,
  `not_isDiscreteHerglotzStationary_dampedFreeParticle_spike`.

## References

* Elias Maciel, Inocencio Ortiz, Christian E. Schaerer, *A Herglotz-based integrator for
  nonholonomic mechanical systems*, arXiv:2210.07388 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace VariationalIntegrator

/-! ### Shared Calculus and Summation Helpers -/

private lemma sum_by_parts_fin' {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), (a j + b j)) =
      a 0 + b (Fin.last N) + ∑ k : Fin N, (b k.castSucc + a k.succ) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring

private lemma sum_fin_single_succ' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ}
    (F : Fin M → StrongDual ℝ E) {j : Fin (M + 1)} (hj : j.val + 1 < M + 1) (v : E) :
    (∑ k : Fin M, F k ((Pi.single j.succ v : Fin (M + 2) → E) k.castSucc.succ)) =
      F ⟨j.val, by omega⟩ v := by
  let k₀ : Fin M := ⟨j.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · rw [(Fin.ext rfl : k₀.castSucc.succ = j.succ), Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne (fun h ↦ hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))), map_zero]
  · intro hk0; exact absurd (Finset.mem_univ k₀) hk0

private lemma sum_forcedVirtualWork_of_fix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {FdMinus FdPlus : E → E → StrongDual ℝ E} {M : ℕ} (q δq : Fin (M + 2) → E)
    (hfix : IsFixedEndpointVariation δq) :
    (∑ j : Fin (M + 1), (FdMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
      FdPlus (q j.castSucc) (q j.succ) (δq j.succ))) =
      ∑ k : Fin M, (FdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
        FdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ) := by
  rw [sum_by_parts_fin']
  simp only [Fin.castSucc_zero, Fin.succ_last, hfix.1, hfix.2, map_zero, add_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [add_apply, Fin.succ_castSucc]

private lemma strongDual_pi_apply {n : ℕ} (φ : StrongDual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    φ v = ∑ i : Fin n, φ (Pi.single i 1) * v i := by
  have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-! ### 1. Forced and Nonholonomic Discrete Lagrange–d'Alembert Mechanics -/

section ForcedLagrangeDAlembert
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Forced discrete Euler–Lagrange equations on `E`: at every interior node `q_{j+1}`,
`D₂ Ld(q_j, q_{j+1}) + D₁ Ld(q_{j+1}, q_{j+2}) + Fd⁺(q_j, q_{j+1}) + Fd⁻(q_{j+1}, q_{j+2}) = 0`. -/
def IsForcedDiscreteEulerLagrange (Ld : E → E → ℝ) (FdMinus FdPlus : E → E → StrongDual ℝ E)
    {N : ℕ} (q : Fin (N + 1) → E) : Prop :=
  ∀ (j : Fin N) (hj : j.val + 1 < N),
    fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
      fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) +
      FdPlus (q j.castSucc) (q j.succ) + FdMinus (q j.succ) (q ⟨j.val + 2, by omega⟩) = 0

@[simp, grind =] lemma isForcedDiscreteEulerLagrange_iff {Ld : E → E → ℝ}
    {FdMinus FdPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E} :
    IsForcedDiscreteEulerLagrange Ld FdMinus FdPlus q ↔
      ∀ (j : Fin N) (hj : j.val + 1 < N),
        fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
          fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) +
          FdPlus (q j.castSucc) (q j.succ) + FdMinus (q j.succ) (q ⟨j.val + 2, by omega⟩) = 0 :=
  Iff.rfl

private lemma forcedDiscreteLA_single_eval {Ld : E → E → ℝ}
    {FdMinus FdPlus : E → E → StrongDual ℝ E} {M : ℕ} {q : Fin (M + 2) → E}
    (hLd : ∀ j : Fin (M + 1), DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    {j : Fin (M + 1)} (hj : j.val + 1 < M + 1) {v : E}
    (hstat : HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε •
        (Pi.single j.succ v : Fin (M + 2) → E) i))
      (-(∑ k : Fin (M + 1), (FdMinus (q k.castSucc) (q k.succ)
          ((Pi.single j.succ v : Fin (M + 2) → E) k.castSucc) +
        FdPlus (q k.castSucc) (q k.succ)
          ((Pi.single j.succ v : Fin (M + 2) → E) k.succ)))) 0) :
    (fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
      fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) +
      FdPlus (q j.castSucc) (q j.succ) + FdMinus (q j.succ) (q ⟨j.val + 2, by omega⟩)) v = 0 := by
  have hfix : IsFixedEndpointVariation (Pi.single j.succ v : Fin (M + 2) → E) :=
    isFixedEndpointVariation_single (by simp [Fin.val_succ]) (by simpa [Fin.val_succ] using hj) v
  have heq := (hasDerivAt_discreteActionSum_of_isFixedEndpointVariation q
    (Pi.single j.succ v) hLd hfix).unique hstat
  rw [sum_forcedVirtualWork_of_fix q (Pi.single j.succ v) hfix, eq_neg_iff_add_eq_zero,
    ← Finset.sum_add_distrib] at heq
  have hcomb : (∑ k : Fin M,
      ((fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
          fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ)) +
        (FdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
          FdMinus (q k.castSucc.succ) (q k.succ.succ)))
        ((Pi.single j.succ v : Fin (M + 2) → E) k.castSucc.succ)) = 0 := by
    simpa [add_apply] using heq
  rw [sum_fin_single_succ' _ hj v] at hcomb
  simpa [(Fin.ext rfl : (⟨j.val, by omega⟩ : Fin M).castSucc = j),
    (Fin.ext rfl : (⟨j.val, by omega⟩ : Fin M).succ = (⟨j.val + 1, hj⟩ : Fin (M + 1))),
    (Fin.ext rfl : (⟨j.val, by omega⟩ : Fin M).succ.succ = (⟨j.val + 2, by omega⟩ : Fin (M + 2))),
    add_assoc] using hcomb

private lemma forcedDiscreteLA_of_pairing_zero {Ld : E → E → ℝ}
    {FdMinus FdPlus : E → E → StrongDual ℝ E} {M : ℕ} {q δq : Fin (M + 2) → E}
    (hLd : ∀ j : Fin (M + 1), DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hfix : IsFixedEndpointVariation δq)
    (hpair : ∀ (j : Fin (M + 1)) (hj : j.val + 1 < M + 1),
      (fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) +
        FdPlus (q j.castSucc) (q j.succ) +
        FdMinus (q j.succ) (q ⟨j.val + 2, by omega⟩)) (δq j.succ) = 0) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (-(∑ j : Fin (M + 1), (FdMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
        FdPlus (q j.castSucc) (q j.succ) (δq j.succ)))) 0 := by
  convert hasDerivAt_discreteActionSum_of_isFixedEndpointVariation q δq hLd hfix using 1
  rw [sum_forcedVirtualWork_of_fix q δq hfix, eq_comm, eq_neg_iff_add_eq_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : k.castSucc.val < M := k.isLt; have hkel := hpair k.castSucc (by omega)
  rw [(Fin.ext rfl : (⟨k.castSucc.val + 2, by omega⟩ : Fin (M + 2)) = k.succ.succ)] at hkel
  simpa [add_apply, add_assoc] using hkel

/-- Forced Discrete Lagrange–d'Alembert Principle: stationarity of the discrete action variation
balanced by discrete virtual work under all fixed-endpoint variations is equivalent to
`IsForcedDiscreteEulerLagrange`. -/
theorem isStationary_forcedDiscreteLA_iff_isForcedDiscreteEulerLagrange
    {Ld : E → E → ℝ} {FdMinus FdPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
        (-(∑ j : Fin N, (FdMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
          FdPlus (q j.castSucc) (q j.succ) (δq j.succ)))) 0) ↔
      IsForcedDiscreteEulerLagrange Ld FdMinus FdPlus q := by
  cases N with
  | zero =>
    exact ⟨fun _ j _ ↦ Fin.elim0 j,
      fun _ _ _ ↦ by simpa [discreteActionSum_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  | succ M =>
    exact ⟨fun hstat j hj ↦ ContinuousLinearMap.ext fun v ↦
      forcedDiscreteLA_single_eval hLd hj (hstat (Pi.single j.succ v)
        (isFixedEndpointVariation_single (by simp [Fin.val_succ])
          (by simpa [Fin.val_succ] using hj) v)),
      fun hel δq hfix ↦ forcedDiscreteLA_of_pairing_zero hLd hfix fun j hj ↦ by
        rw [hel j hj, zero_apply]⟩
end ForcedLagrangeDAlembert

section NonholonomicMechanics
/-- Finite-dimensional matrix annihilator lemma on `Fin n → ℝ` without any full-row-rank
hypothesis: `w` lies in the column space of `Aᵀ` iff `w` annihilates `ker A`. -/
theorem exists_transpose_mulVec_iff_forall_mulVec_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    (∃ lam : Fin m → ℝ, w = Aᵀ.mulVec lam) ↔
      ∀ v : Fin n → ℝ, A.mulVec v = 0 → ∑ i, w i * v i = 0 := by
  constructor
  · rintro ⟨lam, rfl⟩ v hv
    have hdot : ∑ i : Fin n, Aᵀ.mulVec lam i * v i = ∑ r : Fin m, lam r * A.mulVec v r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdot]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hv]; simp
  · intro hann
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin A
    let φ : Module.Dual ℝ (Fin n → ℝ) :=
      { toFun := fun v ↦ ∑ i : Fin n, w i * v i
        map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    have hφmem : φ ∈ (LinearMap.ker f).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator φ).mpr fun v hv ↦ hann v hv
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker f] at hφmem
    obtain ⟨ψ, hψ⟩ := hφmem
    refine ⟨fun r ↦ ψ (Pi.single r 1), funext fun i ↦ ?_⟩
    have hψi : ψ (A.mulVec (Pi.single i 1)) = w i := by
      simpa [f, Matrix.mulVecLin_apply, φ, Pi.single_apply] using
        DFunLike.congr_fun hψ (Pi.single i 1)
    have hcol : A.mulVec (Pi.single i 1) =
        ∑ r : Fin m, A r i • (Pi.single r (1 : ℝ) : Fin m → ℝ) := by
      ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [hcol, map_sum] at hψi; rw [← hψi]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_smul, smul_eq_mul]

private lemma exists_transpose_mulVec_strongDual_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (φ : StrongDual ℝ (Fin n → ℝ)) :
    (∃ lam : Fin m → ℝ, ∀ i : Fin n, φ (Pi.single i 1) = Aᵀ.mulVec lam i) ↔
      ∀ v : Fin n → ℝ, A.mulVec v = 0 → φ v = 0 :=
  (exists_congr fun _ ↦ funext_iff).symm.trans
    ((exists_transpose_mulVec_iff_forall_mulVec_eq_zero A (fun i ↦ φ (Pi.single i 1))).trans
      (forall₂_congr fun v _ ↦ by rw [strongDual_pi_apply]))

/-- Discrete affine nonholonomic constraint map
`(q, q') ↦ A(Ψ₁(q, q')₁) Ψ₁(q, q')₂ + b(Ψ₁(q, q')₁)` on `Fin n → ℝ`. -/
def discreteConstraintMap {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q q' : Fin n → ℝ) : Fin m → ℝ :=
  (A (Ψ₁ q q').1).mulVec (Ψ₁ q q').2 + b (Ψ₁ q q').1

lemma discreteConstraintMap_def {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) (q q' : Fin n → ℝ) :
    discreteConstraintMap A b Ψ₁ q q' =
      (A (Ψ₁ q q').1).mulVec (Ψ₁ q q').2 + b (Ψ₁ q q').1 := rfl

@[simp, grind =] lemma discreteConstraintMap_apply {m n : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q q' : Fin n → ℝ) (r : Fin m) :
    discreteConstraintMap A b Ψ₁ q q' r =
      (A (Ψ₁ q q').1).mulVec (Ψ₁ q q').2 r + b (Ψ₁ q q').1 r := rfl

/-- Discrete constraint submanifold `{ (q, q') | discreteConstraintMap A b Ψ₁ q q' = 0 }`. -/
def discreteConstraintSet {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | discreteConstraintMap A b Ψ₁ p.1 p.2 = 0}

lemma discreteConstraintSet_def {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) :
    discreteConstraintSet A b Ψ₁ = {p | discreteConstraintMap A b Ψ₁ p.1 p.2 = 0} := rfl

@[simp, grind =] lemma mem_discreteConstraintSet_iff {m n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteConstraintSet A b Ψ₁ ↔ discreteConstraintMap A b Ψ₁ p.1 p.2 = 0 := Iff.rfl

/-- Diagonal membership in `discreteConstraintSet`: if `(Ψ₁ q q).2 = 0` and `b (Ψ₁ q q).1 = 0`,
then `(q, q) ∈ discreteConstraintSet A b Ψ₁`. -/
theorem mem_discreteConstraintSet_diag {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin n → ℝ) (hvel : (Ψ₁ q q).2 = 0) (hb : b (Ψ₁ q q).1 = 0) :
    (q, q) ∈ discreteConstraintSet A b Ψ₁ := by
  simp [mem_discreteConstraintSet_iff, discreteConstraintMap_def, hvel, hb]

/-- Admissible nonholonomic variation predicate: fixed-endpoint variation `δq` lying in
`ker A(q_i)` at every node `i`. -/
def IsAdmissibleVariation {m n N : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (q δq : Fin (N + 1) → Fin n → ℝ) : Prop :=
  IsFixedEndpointVariation δq ∧ ∀ i : Fin (N + 1), (A (q i)).mulVec (δq i) = 0

lemma isAdmissibleVariation_def {m n N : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (q δq : Fin (N + 1) → Fin n → ℝ) :
    IsAdmissibleVariation A q δq =
      (IsFixedEndpointVariation δq ∧ ∀ i : Fin (N + 1), (A (q i)).mulVec (δq i) = 0) := rfl

@[simp, grind =] lemma isAdmissibleVariation_iff {m n N : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {q δq : Fin (N + 1) → Fin n → ℝ} :
    IsAdmissibleVariation A q δq ↔
      IsFixedEndpointVariation δq ∧ ∀ i : Fin (N + 1), (A (q i)).mulVec (δq i) = 0 := Iff.rfl

private lemma isAdmissibleVariation_single {m n N : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {q : Fin (N + 1) → Fin n → ℝ}
    {i : Fin (N + 1)} (hi0 : 0 < i.val) (hiN : i.val < N) {v : Fin n → ℝ}
    (hv : (A (q i)).mulVec v = 0) : IsAdmissibleVariation A q (Pi.single i v) :=
  ⟨isFixedEndpointVariation_single hi0 hiN v, fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using hv
    · simp [Pi.single_eq_of_ne hk]⟩

/-- Forced nonholonomic discrete Euler–Lagrange equations on `Fin n → ℝ`: every panel satisfies
`discreteConstraintMap = 0`, and at every interior node `q_{j+1}` the forced Euler–Lagrange
residual lies in the column space of `A(q_{j+1})ᵀ`. -/
def IsNonholonomicForcedDiscreteEL {m n N : ℕ} (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin (N + 1) → Fin n → ℝ) : Prop :=
  (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
    ∀ (j : Fin N) (hj : j.val + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
      (fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) +
        FdPlus (q j.castSucc) (q j.succ) + FdMinus (q j.succ) (q ⟨j.val + 2, by omega⟩))
        (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i

@[simp, grind =] lemma isNonholonomicForcedDiscreteEL_iff {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} :
    IsNonholonomicForcedDiscreteEL Ld FdMinus FdPlus A b Ψ₁ q ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.val + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          (fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
            fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) +
            FdPlus (q j.castSucc) (q j.succ) + FdMinus (q j.succ) (q ⟨j.val + 2, by omega⟩))
            (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i := Iff.rfl

/-- Forced Nonholonomic Discrete Lagrange–d'Alembert Theorem: discrete constraint feasibility
together with stationarity under all admissible variations `IsAdmissibleVariation A q δq` is
equivalent to `IsNonholonomicForcedDiscreteEL` (with no full-row-rank assumption on `A`). -/
theorem isStationary_nonholonomicForcedDiscreteLA_iff {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ δq : Fin (N + 1) → Fin n → ℝ, IsAdmissibleVariation A q δq →
        HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
          (-(∑ j : Fin N, (FdMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
            FdPlus (q j.castSucc) (q j.succ) (δq j.succ)))) 0) ↔
      IsNonholonomicForcedDiscreteEL Ld FdMinus FdPlus A b Ψ₁ q := by
  refine and_congr_right fun _ ↦ ?_
  cases N with
  | zero =>
    exact ⟨fun _ j _ ↦ Fin.elim0 j,
      fun _ _ _ ↦ by simpa [discreteActionSum_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  | succ M =>
    exact ⟨fun hstat j hj ↦ (exists_transpose_mulVec_strongDual_iff _ _).mpr fun v hv ↦
      forcedDiscreteLA_single_eval hLd hj (hstat (Pi.single j.succ v)
        (isAdmissibleVariation_single (by simp [Fin.val_succ])
          (by simpa [Fin.val_succ] using hj) hv)),
      fun hel δq hadm ↦ forcedDiscreteLA_of_pairing_zero hLd hadm.1 fun j hj ↦
        (exists_transpose_mulVec_strongDual_iff _ _).mp (hel j hj) (δq j.succ) (hadm.2 j.succ)⟩
end NonholonomicMechanics

/-! ### 2. Discrete Herglotz Variational Principle and Generalized Euler–Lagrange Equations -/

section DiscreteHerglotzBasic
variable {E : Type*} (Ld : E → E → ℝ → ℝ → ℝ)
/-- First action partial derivative `∂₃ Ld(q₀, q₁, z₀, z₁)` with respect to `z₀`. -/
noncomputable def discreteHerglotzD3 (q₀ q₁ : E) (z₀ z₁ : ℝ) : ℝ := deriv (fun w ↦ Ld q₀ q₁ w z₁) z₀

lemma discreteHerglotzD3_def (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteHerglotzD3 Ld q₀ q₁ z₀ z₁ = deriv (fun w ↦ Ld q₀ q₁ w z₁) z₀ := rfl

/-- Second action partial derivative `∂₄ Ld(q₀, q₁, z₀, z₁)` with respect to `z₁`. -/
noncomputable def discreteHerglotzD4 (q₀ q₁ : E) (z₀ z₁ : ℝ) : ℝ := deriv (fun w ↦ Ld q₀ q₁ z₀ w) z₁

lemma discreteHerglotzD4_def (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteHerglotzD4 Ld q₀ q₁ z₀ z₁ = deriv (fun w ↦ Ld q₀ q₁ z₀ w) z₁ := rfl

/-- Discrete Herglotz action evolution `z_{j+1} - z_j = h * Ld(q_j, q_{j+1}, z_j, z_{j+1})`. -/
def IsDiscreteHerglotzAction (h : ℝ) {N : ℕ} (q : Fin (N + 1) → E) (z : Fin (N + 1) → ℝ) : Prop :=
  ∀ j : Fin N, z j.succ - z j.castSucc = h * Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)

lemma isDiscreteHerglotzAction_def (h : ℝ) {N : ℕ} (q : Fin (N + 1) → E) (z : Fin (N + 1) → ℝ) :
    IsDiscreteHerglotzAction Ld h q z = (∀ j : Fin N,
      z j.succ - z j.castSucc = h * Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) := rfl

@[simp, grind =] lemma isDiscreteHerglotzAction_iff {Ld} {h : ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} {z : Fin (N + 1) → ℝ} :
    IsDiscreteHerglotzAction Ld h q z ↔ ∀ j : Fin N,
      z j.succ - z j.castSucc = h * Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) :=
  Iff.rfl
end DiscreteHerglotzBasic

section DiscreteHerglotz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- First spatial partial Fréchet derivative `D₁ Ld(q₀, q₁, z₀, z₁)`. -/
noncomputable def discreteHerglotzD1 (Ld : E → E → ℝ → ℝ → ℝ) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    StrongDual ℝ E := fderiv ℝ (fun x ↦ Ld x q₁ z₀ z₁) q₀

lemma discreteHerglotzD1_def (Ld : E → E → ℝ → ℝ → ℝ) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ = fderiv ℝ (fun x ↦ Ld x q₁ z₀ z₁) q₀ := rfl

@[simp, grind =] lemma discreteHerglotzD1_apply (Ld : E → E → ℝ → ℝ → ℝ)
    (q₀ q₁ : E) (z₀ z₁ : ℝ) (v : E) :
    discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ v = fderiv ℝ (fun x ↦ Ld x q₁ z₀ z₁) q₀ v := rfl

/-- Second spatial partial Fréchet derivative `D₂ Ld(q₀, q₁, z₀, z₁)`. -/
noncomputable def discreteHerglotzD2 (Ld : E → E → ℝ → ℝ → ℝ) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    StrongDual ℝ E := fderiv ℝ (fun y ↦ Ld q₀ y z₀ z₁) q₁

lemma discreteHerglotzD2_def (Ld : E → E → ℝ → ℝ → ℝ) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ = fderiv ℝ (fun y ↦ Ld q₀ y z₀ z₁) q₁ := rfl

@[simp, grind =] lemma discreteHerglotzD2_apply (Ld : E → E → ℝ → ℝ → ℝ)
    (q₀ q₁ : E) (z₀ z₁ : ℝ) (v : E) :
    discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ v = fderiv ℝ (fun y ↦ Ld q₀ y z₀ z₁) q₁ v := rfl

private lemma fderiv_pi_single_eq_deriv_update {n : ℕ} {f : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ f q (Pi.single i 1) = deriv (fun x ↦ f (Function.update q i x)) (q i) := by
  have hupd : HasDerivAt (fun x : ℝ ↦ Function.update q i x) (Pi.single i 1) (q i) := by
    have heq : (fun x : ℝ ↦ Function.update q i x) =
        fun x : ℝ ↦ q + (x - q i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      funext x; ext k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [heq]; simpa using (((hasDerivAt_id (q i)).sub_const (q i)).smul_const
      (Pi.single i (1 : ℝ) : Fin n → ℝ)).const_add q
  have hf' : HasFDerivAt f (fderiv ℝ f q) (Function.update q i (q i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (q i) hupd).deriv.symm

/-- Coordinate partial evaluation of `discreteHerglotzD1` on `Fin n → ℝ` along `Pi.single i 1`. -/
theorem discreteHerglotzD1_single {n : ℕ} {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ}
    {q₀ q₁ : Fin n → ℝ} {z₀ z₁ : ℝ} (i : Fin n)
    (hLd : DifferentiableAt ℝ (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q₀, q₁, z₀, z₁)) :
    discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ (Pi.single i 1) =
      deriv (fun x ↦ Ld (Function.update q₀ i x) q₁ z₀ z₁) (q₀ i) :=
  fderiv_pi_single_eq_deriv_update i (hLd.comp (f := fun x : Fin n → ℝ ↦ (x, q₁, z₀, z₁)) q₀
    (differentiableAt_id.prodMk (differentiableAt_const (q₁, z₀, z₁))))

/-- Coordinate partial evaluation of `discreteHerglotzD2` on `Fin n → ℝ` along `Pi.single i 1`. -/
theorem discreteHerglotzD2_single {n : ℕ} {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ}
    {q₀ q₁ : Fin n → ℝ} {z₀ z₁ : ℝ} (i : Fin n)
    (hLd : DifferentiableAt ℝ (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q₀, q₁, z₀, z₁)) :
    discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ (Pi.single i 1) =
      deriv (fun x ↦ Ld q₀ (Function.update q₁ i x) z₀ z₁) (q₁ i) :=
  fderiv_pi_single_eq_deriv_update i (hLd.comp (f := fun y : Fin n → ℝ ↦ (q₀, y, z₀, z₁)) q₁
    ((differentiableAt_const q₀).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const (z₀, z₁)))))

/-- Discrete generalized (Herglotz) Euler–Lagrange equations on a real normed space `E`. -/
def IsDiscreteHerglotzEL (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) (z : Fin (N + 1) → ℝ) : Prop :=
  ∀ (j : Fin N) (hj : j.val + 1 < N),
    discreteHerglotzD1 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
        (z j.succ) (z ⟨j.val + 2, by omega⟩) +
      ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
          (z j.succ) (z ⟨j.val + 2, by omega⟩)) /
        (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
          (z j.castSucc) (z j.succ))) •
        discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) = 0

@[simp, grind =] lemma isDiscreteHerglotzEL_iff {Ld : E → E → ℝ → ℝ → ℝ} {h : ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} {z : Fin (N + 1) → ℝ} :
    IsDiscreteHerglotzEL Ld h q z ↔
      ∀ (j : Fin N) (hj : j.val + 1 < N),
        discreteHerglotzD1 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
            (z j.succ) (z ⟨j.val + 2, by omega⟩) +
          ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
              (z j.succ) (z ⟨j.val + 2, by omega⟩)) /
            (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
              (z j.castSucc) (z j.succ))) •
            discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) = 0 :=
  Iff.rfl

private lemma fderiv_discreteHerglotz_apply {Ld : E → E → ℝ → ℝ → ℝ} {q₀ q₁ : E} {z₀ z₁ : ℝ}
    {L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q₀, q₁, z₀, z₁)) (u₀ u₁ : E) (w₀ w₁ : ℝ) :
    L' (u₀, u₁, w₀, w₁) =
      discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ u₀ + discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ u₁ +
        discreteHerglotzD3 Ld q₀ q₁ z₀ z₁ * w₀ + discreteHerglotzD4 Ld q₀ q₁ z₀ z₁ * w₁ := by
  have h1' : HasFDerivAt (fun x : E ↦ Ld x q₁ z₀ z₁) _ q₀ :=
    hL.comp (f := fun x : E ↦ (x, q₁, z₀, z₁)) q₀
      ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const (q₁, z₀, z₁) q₀))
  have h2' : HasFDerivAt (fun y : E ↦ Ld q₀ y z₀ z₁) _ q₁ :=
    hL.comp (f := fun y : E ↦ (q₀, y, z₀, z₁)) q₁
      ((hasFDerivAt_const q₀ q₁).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) q₁).prodMk (hasFDerivAt_const (z₀, z₁) q₁)))
  have h3' : HasFDerivAt (fun w : ℝ ↦ Ld q₀ q₁ w z₁) _ z₀ :=
    hL.comp (f := fun w : ℝ ↦ (q₀, q₁, w, z₁)) z₀
      ((hasFDerivAt_const q₀ z₀).prodMk ((hasFDerivAt_const q₁ z₀).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) z₀).prodMk (hasFDerivAt_const z₁ z₀))))
  have h4' : HasFDerivAt (fun w : ℝ ↦ Ld q₀ q₁ z₀ w) _ z₁ :=
    hL.comp (f := fun w : ℝ ↦ (q₀, q₁, z₀, w)) z₁
      ((hasFDerivAt_const q₀ z₁).prodMk ((hasFDerivAt_const q₁ z₁).prodMk
        ((hasFDerivAt_const z₀ z₁).prodMk (hasFDerivAt_id (𝕜 := ℝ) z₁))))
  have hd1 : discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ u₀ = L' (u₀, 0, 0, 0) := by
    rw [discreteHerglotzD1_apply, h1'.fderiv]; rfl
  have hd2 : discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ u₁ = L' (0, u₁, 0, 0) := by
    rw [discreteHerglotzD2_apply, h2'.fderiv]; rfl
  have hd3 : discreteHerglotzD3 Ld q₀ q₁ z₀ z₁ = L' (0, 0, 1, 0) := by
    rw [discreteHerglotzD3_def, h3'.hasDerivAt.deriv]; rfl
  have hd4 : discreteHerglotzD4 Ld q₀ q₁ z₀ z₁ = L' (0, 0, 0, 1) := by
    rw [discreteHerglotzD4_def, h4'.hasDerivAt.deriv]; rfl
  rw [hd1, hd2, hd3, hd4, mul_comm (L' (0, 0, 1, 0)) w₀, mul_comm (L' (0, 0, 0, 1)) w₁,
    ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add]
  congr 1; ext <;> simp

private lemma exists_discreteHerglotzAction_step {Ld : E → E → ℝ → ℝ → ℝ} {h : ℝ}
    {q₀ q₁ δq₀ δq₁ : E} {z₀ z₁ : ℝ} {z₀Fam : ℝ → ℝ} {dz₀ : ℝ →L[ℝ] ℝ}
    (hact : z₁ - z₀ = h * Ld q₀ q₁ z₀ z₁) (hz₀0 : z₀Fam 0 = z₀)
    (hz₀d : HasStrictFDerivAt z₀Fam dz₀ 0) {L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ}
    (hLd : HasStrictFDerivAt (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q₀, q₁, z₀, z₁)) (hD4 : 1 - h * discreteHerglotzD4 Ld q₀ q₁ z₀ z₁ ≠ 0) :
    ∃ (z₁Fam : ℝ → ℝ) (dz₁ : ℝ →L[ℝ] ℝ), z₁Fam 0 = z₁ ∧
      (∀ᶠ ε in 𝓝 0, z₁Fam ε - z₀Fam ε =
        h * Ld (q₀ + ε • δq₀) (q₁ + ε • δq₁) (z₀Fam ε) (z₁Fam ε)) ∧
      HasStrictFDerivAt z₁Fam dz₁ 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    p.2 - z₀Fam p.1 - h * Ld (q₀ + p.1 • δq₀) (q₁ + p.1 • δq₁) (z₀Fam p.1) p.2
  have hg1 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ q₀ + p.1 • δq₀)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight δq₀) (0, z₁) := by
    simpa using ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), z₁))).smul_const δq₀).const_add q₀
  have hg2 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ q₁ + p.1 • δq₁)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight δq₁) (0, z₁) := by
    simpa using ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), z₁))).smul_const δq₁).const_add q₁
  have hg3 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ z₀Fam p.1)
      (dz₀.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, z₁) :=
    hz₀d.comp (0, z₁) (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hLd0 : HasStrictFDerivAt (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q₀ + (0 : ℝ) • δq₀, q₁ + (0 : ℝ) • δq₁, z₀Fam 0, z₁) := by simpa [hz₀0] using hLd
  let F' : (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ - dz₀.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
      h • (L'.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight δq₀).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight δq₁).prod
          ((dz₀.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))))
  have hF : HasStrictFDerivAt F F' (0, z₁) :=
    (hasStrictFDerivAt_snd.sub hg3).sub
      ((hLd0.comp (0, z₁) (hg1.prodMk (hg2.prodMk (hg3.prodMk hasStrictFDerivAt_snd)))).const_mul h)
  have hinv : (F' ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hD4), ContinuousLinearMap.ext fun w ↦ ?_⟩
    have hL4 := fderiv_discreteHerglotz_apply hLd.hasFDerivAt 0 0 0 w
    simp only [map_zero, zero_add, mul_zero] at hL4; simp [F', hL4]; ring
  refine ⟨hF.implicitFunctionOfProdDomain hinv, _,
    (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl, ?_,
    hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv⟩
  filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hinv] with ε hε
  have hF0 : F (0, z₁) = 0 := by simp [F, hz₀0, hact]
  rw [hF0] at hε; exact sub_eq_zero.mp hε

private lemma exists_discreteHerglotzAction_family_strict {Ld : E → E → ℝ → ℝ → ℝ} {h : ℝ} :
    ∀ {N : ℕ} {q : Fin (N + 1) → E} {z : Fin (N + 1) → ℝ}, IsDiscreteHerglotzAction Ld h q z →
      (∀ j : Fin N, ∃ L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
        (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
        (q j.castSucc, q j.succ, z j.castSucc, z j.succ)) →
      (∀ j : Fin N,
        1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) →
      ∀ δq : Fin (N + 1) → E, ∃ zFam : ℝ → Fin (N + 1) → ℝ, zFam 0 = z ∧ (∀ ε, zFam ε 0 = z 0) ∧
        (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) ∧
        (∀ i, ∃ dz : ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun ε ↦ zFam ε i) dz 0)
  | 0, q, z, _, _, _, _ =>
    ⟨fun _ _ ↦ z 0, funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl,
      Eventually.of_forall fun _ j ↦ Fin.elim0 j, fun _ ↦ ⟨0, hasStrictFDerivAt_const _ _⟩⟩
  | N + 1, q, z, hact, hLd, hD4, δq => by
    obtain ⟨zPrev, hzPrev0, hzPrevInit, hzPrevAct, hzPrevDiff⟩ :=
      exists_discreteHerglotzAction_family_strict
        (q := fun i : Fin (N + 1) ↦ q i.castSucc) (z := fun i : Fin (N + 1) ↦ z i.castSucc)
        (fun j ↦ by simpa only [Fin.succ_castSucc] using hact j.castSucc)
        (fun j ↦ by simpa only [Fin.succ_castSucc] using hLd j.castSucc)
        (fun j ↦ by simpa only [Fin.succ_castSucc] using hD4 j.castSucc)
        (fun i : Fin (N + 1) ↦ δq i.castSucc)
    obtain ⟨dzPrev, hdzPrev⟩ := hzPrevDiff (Fin.last N); obtain ⟨L', hL'⟩ := hLd (Fin.last N)
    obtain ⟨zLast, dzLast, hzLast0, hzLastAct, hdzLast⟩ := exists_discreteHerglotzAction_step
      (by simpa only [Fin.succ_last] using hact (Fin.last N)) (congrFun hzPrev0 (Fin.last N))
      hdzPrev (by simpa only [Fin.succ_last] using hL')
      (by simpa only [Fin.succ_last] using hD4 (Fin.last N))
    refine ⟨fun ε ↦ Fin.lastCases (zLast ε) (zPrev ε), ?_, ?_, ?_, ?_⟩
    · ext i; exact Fin.lastCases (by simp [hzLast0]) (fun k ↦ by simpa using congrFun hzPrev0 k) i
    · intro ε; change Fin.lastCases (zLast ε) (zPrev ε) (0 : Fin (N + 1)).castSucc =
        z (0 : Fin (N + 1)).castSucc; rw [Fin.lastCases_castSucc]; exact hzPrevInit ε
    · filter_upwards [hzPrevAct, hzLastAct] with ε hprev hlast j
      exact Fin.lastCases
        (by simpa only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc] using hlast)
        (fun k ↦ by simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using hprev k) j
    · exact fun i ↦
        Fin.lastCases ⟨dzLast, by simpa using hdzLast⟩ (fun k ↦ by simpa using hzPrevDiff k) i

section HerglotzPrinciple
variable {Ld : E → E → ℝ → ℝ → ℝ} {h : ℝ} {N : ℕ} {q : Fin (N + 1) → E} {z : Fin (N + 1) → ℝ}

/-- Existence of a differentiable perturbed discrete Herglotz action family via the Implicit
Function Theorem: for any perturbation `δq` of a discrete Herglotz trajectory `(q, z)` with
nondegenerate panels `1 - h * ∂₄ Ld ≠ 0`, there exists `zFam : ℝ → Fin (N + 1) → ℝ` solving the
perturbed action equations near `ε = 0` with fixed initial action `zFam ε 0 = z 0`. -/
theorem exists_discreteHerglotzAction_family (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (δq : Fin (N + 1) → E) :
    ∃ zFam : ℝ → Fin (N + 1) → ℝ, zFam 0 = z ∧ (∀ ε, zFam ε 0 = z 0) ∧
      (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) ∧
      (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) := by
  obtain ⟨zFam, h0, hinit, hact', hstrict⟩ :=
    exists_discreteHerglotzAction_family_strict hact hLd hD4 δq
  exact ⟨zFam, h0, hinit, hact', fun i ↦ (hstrict i).choose_spec.hasFDerivAt.differentiableAt⟩

private lemma deriv_discreteHerglotzAction_relation {δq : Fin (N + 1) → E}
    {zFam : ℝ → Fin (N + 1) → ℝ} (hz0 : zFam 0 = z)
    (hact : ∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0)
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (fun t : E × E × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q j.castSucc, q j.succ, z j.castSucc, z j.succ)) (j : Fin N) :
    (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) *
        deriv (fun ε ↦ zFam ε j.succ) 0 =
      (1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) *
          deriv (fun ε ↦ zFam ε j.castSucc) 0 +
        h * (discreteHerglotzD1 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
              (δq j.castSucc) +
            discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
              (δq j.succ)) := by
  have h1 : HasFDerivAt (fun ε : ℝ ↦ q j.castSucc + ε • δq j.castSucc)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (δq j.castSucc)) 0 := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (δq j.castSucc)).const_add
      (q j.castSucc)
  have h2 : HasFDerivAt (fun ε : ℝ ↦ q j.succ + ε • δq j.succ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (δq j.succ)) 0 := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (δq j.succ)).const_add (q j.succ)
  have hcurve := h1.prodMk (h2.prodMk
    ((hdiff j.castSucc).hasFDerivAt.prodMk (hdiff j.succ).hasFDerivAt))
  have hL0 : HasFDerivAt (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fderiv ℝ (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
        (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
      (q j.castSucc + (0 : ℝ) • δq j.castSucc, q j.succ + (0 : ℝ) • δq j.succ,
        zFam 0 j.castSucc, zFam 0 j.succ) := by simpa [hz0] using (hLd j).hasFDerivAt
  have heq : (fun ε ↦ zFam ε j.succ - zFam ε j.castSucc) =ᶠ[𝓝 0]
      fun ε ↦ h * Ld (q j.castSucc + ε • δq j.castSucc) (q j.succ + ε • δq j.succ)
        (zFam ε j.castSucc) (zFam ε j.succ) := hact.mono fun ε hε ↦ hε j
  have hcomp := hL0.comp 0 hcurve
  have hrhs : HasDerivAt (fun ε ↦ h * Ld (q j.castSucc + ε • δq j.castSucc)
      (q j.succ + ε • δq j.succ) (zFam ε j.castSucc) (zFam ε j.succ)) _ 0 :=
    (hcomp.const_mul h).hasDerivAt
  have hval := (heq.hasDerivAt_iff.mp ((hdiff j.succ).hasDerivAt.sub
    (hdiff j.castSucc).hasDerivAt)).unique hrhs
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, smul_eq_mul]
    at hval
  change deriv (fun ε ↦ zFam ε j.succ) 0 - deriv (fun ε ↦ zFam ε j.castSucc) 0 =
    h * fderiv ℝ (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ)
      (δq j.castSucc, δq j.succ,
        deriv (fun ε ↦ zFam ε j.castSucc) 0, deriv (fun ε ↦ zFam ε j.succ) 0) at hval
  rw [fderiv_discreteHerglotz_apply (hLd j).hasFDerivAt] at hval; linarith

/-- Exact one-step first-variation recurrence for a differentiable discrete Herglotz action family
at panel `j : Fin N` under `1 - h * ∂₄ Ld ≠ 0`. -/
theorem hasDerivAt_discreteHerglotzAction_succ {δq : Fin (N + 1) → E} {zFam : ℝ → Fin (N + 1) → ℝ}
    (hz0 : zFam 0 = z)
    (hact : ∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0)
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (fun t : E × E × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q j.castSucc, q j.succ, z j.castSucc, z j.succ)) (j : Fin N)
    (hD4 : 1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    HasDerivAt (fun ε ↦ zFam ε j.succ)
      (((1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) *
          deriv (fun ε ↦ zFam ε j.castSucc) 0 +
        h * (discreteHerglotzD1 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
              (δq j.castSucc) +
            discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
              (δq j.succ))) /
        (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))) 0 := by
  have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd j
  have hdiv : deriv (fun ε ↦ zFam ε j.succ) 0 =
      ((1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) *
          deriv (fun ε ↦ zFam ε j.castSucc) 0 +
        h * (discreteHerglotzD1 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
              (δq j.castSucc) +
            discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
              (δq j.succ))) /
        (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) :=
    (eq_div_iff_mul_eq hD4).mpr (by linarith)
  exact hdiv ▸ (hdiff j.succ).hasDerivAt

/-- Exact first variation of the discrete Herglotz action under a single-node interior bump
`δq = Pi.single j.succ v`: evaluates the derivatives at `j.succ`, `⟨j.val + 2, _⟩`, and the
terminal node `Fin.last N`. -/
theorem hasDerivAt_discreteHerglotzAction_single {j : Fin N} (hj : j.val + 1 < N) (v : E)
    {zFam : ℝ → Fin (N + 1) → ℝ} (hz0 : zFam 0 = z) (hinit : ∀ ε, zFam ε 0 = z 0)
    (hact : ∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
      (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → E) i) (zFam ε))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0)
    (hLd : ∀ k : Fin N, DifferentiableAt ℝ (fun t : E × E × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q k.castSucc, q k.succ, z k.castSucc, z k.succ))
    (hD4 : ∀ k : Fin N,
      1 - h * discreteHerglotzD4 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ) ≠ 0) :
    let res : StrongDual ℝ E :=
      discreteHerglotzD1 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
          (z j.succ) (z ⟨j.val + 2, by omega⟩) +
        ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
            (z j.succ) (z ⟨j.val + 2, by omega⟩)) /
          (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
            (z j.castSucc) (z j.succ))) •
          discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
    let j1 : Fin N := ⟨j.val + 1, hj⟩
    HasDerivAt (fun ε ↦ zFam ε j.succ)
      ((h / (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))) *
        discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) v) 0 ∧
    HasDerivAt (fun ε ↦ zFam ε ⟨j.val + 2, by omega⟩)
      ((h / (1 - h * discreteHerglotzD4 Ld (q j1.castSucc) (q j1.succ)
          (z j1.castSucc) (z j1.succ))) * res v) 0 ∧
    HasDerivAt (fun ε ↦ zFam ε (Fin.last N))
      ((∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val + 1 < k.val),
          (1 + h * discreteHerglotzD3 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ)) /
            (1 - h * discreteHerglotzD4 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ))) *
        ((h / (1 - h * discreteHerglotzD4 Ld (q j1.castSucc) (q j1.succ)
          (z j1.castSucc) (z j1.succ))) * res v)) 0 := by
  intro res j1
  have hsingle : ∀ {i : Fin (N + 1)}, i.val ≠ j.val + 1 →
      (Pi.single j.succ v : Fin (N + 1) → E) i = 0 := fun {i} hi ↦
    Pi.single_eq_of_ne (M := fun _ : Fin (N + 1) ↦ E)
      (fun (heq : i = j.succ) ↦ hi (by simpa using congrArg Fin.val heq)) v
  have hzero : ∀ (i : Fin (N + 1)), i.val ≤ j.val → deriv (fun ε ↦ zFam ε i) 0 = 0 := by
    intro ⟨i, hi⟩; induction i with
    | zero => intro _; rw [(funext hinit : (fun ε ↦ zFam ε ⟨0, hi⟩) = fun _ ↦ z 0), deriv_const]
    | succ r ih =>
      intro hr; let k : Fin N := ⟨r, by omega⟩; have hr' : r + 1 ≤ j.val := hr
      have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd k
      have hk0 : deriv (fun ε ↦ zFam ε k.castSucc) 0 = 0 :=
        ih (by omega) (by change r ≤ j.val; omega)
      rw [hk0, hsingle (by change r ≠ j.val + 1; omega),
        hsingle (by change r + 1 ≠ j.val + 1; omega),
        mul_zero, map_zero, map_zero, add_zero, mul_zero, add_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (hD4 k)
  have hdj : deriv (fun ε ↦ zFam ε j.succ) 0 =
      (h / (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))) *
        discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) v := by
    have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd j
    rw [hzero j.castSucc (by simp), hsingle (by simp), Pi.single_eq_same, mul_zero, map_zero,
      zero_add, zero_add] at hrel
    have hD4j := hD4 j; field_simp [hD4j]; linarith
  have hdj2 : deriv (fun ε ↦ zFam ε ⟨j.val + 2, by omega⟩) 0 =
      (h / (1 - h * discreteHerglotzD4 Ld (q j1.castSucc) (q j1.succ)
        (z j1.castSucc) (z j1.succ))) * res v := by
    have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd j1
    have hj1c : j1.castSucc = j.succ := Fin.ext rfl
    have hj1s : j1.succ = ⟨j.val + 2, by omega⟩ := Fin.ext rfl
    have hs1 : (Pi.single j.succ v : Fin (N + 1) → E) j1.succ = 0 := hsingle (by simp [j1])
    rw [hs1, map_zero, add_zero, hj1c, Pi.single_eq_same, hdj, hj1s] at hrel
    have hD4j := hD4 j; have hD4j1 := hD4 j1
    simp only [res, add_apply, smul_apply, smul_eq_mul]
    rw [hj1c, hj1s] at hD4j1 ⊢; field_simp [hD4j, hD4j1] at hrel ⊢; linarith
  have htail : ∀ (r : ℕ) (hr : j.val + 2 + r ≤ N),
      deriv (fun ε ↦ zFam ε ⟨j.val + 2 + r, by omega⟩) 0 =
        (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val + 1 < k.val ∧ k.val < j.val + 2 + r),
          (1 + h * discreteHerglotzD3 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ)) /
            (1 - h * discreteHerglotzD4 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ))) *
          deriv (fun ε ↦ zFam ε ⟨j.val + 2, by omega⟩) 0 := by
    intro r; induction r with
    | zero =>
      intro hr
      have : Finset.univ.filter (fun k : Fin N ↦
          j.val + 1 < k.val ∧ k.val < j.val + 2 + 0) = ∅ := by
        ext k; simp; omega
      rw [this, Finset.prod_empty, one_mul]
    | succ r ih =>
      intro hr; let k₀ : Fin N := ⟨j.val + 2 + r, by omega⟩
      have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd k₀
      rw [hsingle (by simp [k₀]; omega), hsingle (by simp [k₀]; omega),
        map_zero, map_zero, add_zero, mul_zero, add_zero] at hrel
      have hstep : deriv (fun ε ↦ zFam ε k₀.succ) 0 =
          ((1 + h * discreteHerglotzD3 Ld (q k₀.castSucc) (q k₀.succ)
              (z k₀.castSucc) (z k₀.succ)) /
            (1 - h * discreteHerglotzD4 Ld (q k₀.castSucc) (q k₀.succ)
              (z k₀.castSucc) (z k₀.succ))) * deriv (fun ε ↦ zFam ε k₀.castSucc) 0 := by
        have hD4k := hD4 k₀; field_simp [hD4k]; linarith
      have hfilt : Finset.univ.filter (fun k : Fin N ↦
            j.val + 1 < k.val ∧ k.val < j.val + 2 + (r + 1)) =
          insert k₀ (Finset.univ.filter (fun k : Fin N ↦
            j.val + 1 < k.val ∧ k.val < j.val + 2 + r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]; omega
      rw [hfilt, Finset.prod_insert (by simp [k₀]), mul_assoc, ← ih (by omega)]
      simpa [k₀, Nat.add_assoc] using hstep
  have hlast : deriv (fun ε ↦ zFam ε (Fin.last N)) 0 =
      (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val + 1 < k.val),
        (1 + h * discreteHerglotzD3 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ)) /
          (1 - h * discreteHerglotzD4 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ))) *
      ((h / (1 - h * discreteHerglotzD4 Ld (q j1.castSucc) (q j1.succ)
        (z j1.castSucc) (z j1.succ))) * res v) := by
    have hN := htail (N - (j.val + 2)) (by omega)
    have hflt : Finset.univ.filter (fun k : Fin N ↦ j.val + 1 < k.val ∧
        k.val < j.val + 2 + (N - (j.val + 2))) =
        Finset.univ.filter (fun k : Fin N ↦ j.val + 1 < k.val) := by ext k; simp; omega
    rw [(Fin.ext (by simp; omega) : (⟨j.val + 2 + (N - (j.val + 2)), by omega⟩ : Fin (N + 1)) =
      Fin.last N), hflt, hdj2] at hN; exact hN
  exact ⟨hdj ▸ (hdiff j.succ).hasDerivAt, hdj2 ▸ (hdiff ⟨j.val + 2, by omega⟩).hasDerivAt,
    hlast ▸ (hdiff (Fin.last N)).hasDerivAt⟩

/-- Vanishing-pairing terminal variation criterion: for any fixed-endpoint variation `δq` along
which the discrete Herglotz Euler–Lagrange residual annihilates `δq j.succ` at every interior node,
the terminal action derivative `z_N'(0)` vanishes. -/
theorem hasDerivAt_discreteHerglotzAction_last_of_pairing_zero {δq : Fin (N + 1) → E}
    {zFam : ℝ → Fin (N + 1) → ℝ} (hz0 : zFam 0 = z) (hinit : ∀ ε, zFam ε 0 = z 0)
    (hact : ∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0)
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (fun t : E × E × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hfix : IsFixedEndpointVariation δq)
    (hpair : ∀ (j : Fin N) (hj : j.val + 1 < N),
      (discreteHerglotzD1 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
          (z j.succ) (z ⟨j.val + 2, by omega⟩) +
        ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
            (z j.succ) (z ⟨j.val + 2, by omega⟩)) /
          (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
            (z j.castSucc) (z j.succ))) •
          discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))
        (δq j.succ) = 0) : HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0 := by
  cases N with
  | zero =>
    rw [(funext hinit : (fun ε ↦ zFam ε (Fin.last 0)) = fun _ ↦ z 0)]
    exact hasDerivAt_const (0 : ℝ) (z 0)
  | succ M =>
    have hstep : ∀ (r : ℕ) (hr : r < M + 1),
        deriv (fun ε ↦ zFam ε (⟨r, hr⟩ : Fin (M + 1)).succ) 0 =
          (h / (1 - h * discreteHerglotzD4 Ld (q (⟨r, hr⟩ : Fin (M + 1)).castSucc)
              (q (⟨r, hr⟩ : Fin (M + 1)).succ) (z (⟨r, hr⟩ : Fin (M + 1)).castSucc)
              (z (⟨r, hr⟩ : Fin (M + 1)).succ))) *
            discreteHerglotzD2 Ld (q (⟨r, hr⟩ : Fin (M + 1)).castSucc)
              (q (⟨r, hr⟩ : Fin (M + 1)).succ) (z (⟨r, hr⟩ : Fin (M + 1)).castSucc)
              (z (⟨r, hr⟩ : Fin (M + 1)).succ) (δq (⟨r, hr⟩ : Fin (M + 1)).succ) := by
      intro r; induction r with
      | zero =>
        intro hr; have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd ⟨0, hr⟩
        have h0c : (⟨0, hr⟩ : Fin (M + 1)).castSucc = 0 := Fin.ext rfl
        have hd0 : deriv (fun ε ↦ zFam ε (⟨0, hr⟩ : Fin (M + 1)).castSucc) 0 = 0 := by
          rw [h0c, (funext hinit : (fun ε ↦ zFam ε 0) = fun _ ↦ z 0), deriv_const]
        have hδ0 : δq (⟨0, hr⟩ : Fin (M + 1)).castSucc = 0 := by rw [h0c]; exact hfix.1
        rw [hd0, hδ0, mul_zero, map_zero, zero_add, zero_add] at hrel
        have hD4j := hD4 ⟨0, hr⟩; field_simp [hD4j]; linarith
      | succ r ih =>
        intro hr; let jp : Fin (M + 1) := ⟨r, by omega⟩; let j : Fin (M + 1) := ⟨r + 1, hr⟩
        have hrel := deriv_discreteHerglotzAction_relation hz0 hact hdiff hLd j
        have hjc : j.castSucc = jp.succ := Fin.ext rfl
        have hjp2 : jp.val + 2 < M + 2 := by change r + 2 < M + 2; omega
        have hjs : j.succ = ⟨jp.val + 2, hjp2⟩ := Fin.ext rfl
        have hp := hpair jp (by change r + 1 < M + 1; exact hr)
        simp only [add_apply, smul_apply, smul_eq_mul] at hp
        have hprev : deriv (fun ε ↦ zFam ε jp.succ) 0 = _ := ih (by omega)
        rw [hjc, hjs, hprev] at hrel
        have hD4j : 1 - h * discreteHerglotzD4 Ld (q jp.succ) (q ⟨jp.val + 2, hjp2⟩)
            (z jp.succ) (z ⟨jp.val + 2, hjp2⟩) ≠ 0 := by simpa [hjc, hjs] using hD4 j
        have hzeroTerm :
            (1 + h * discreteHerglotzD3 Ld (q jp.succ) (q ⟨jp.val + 2, hjp2⟩)
                (z jp.succ) (z ⟨jp.val + 2, hjp2⟩)) *
              ((h / (1 - h * discreteHerglotzD4 Ld (q jp.castSucc) (q jp.succ)
                  (z jp.castSucc) (z jp.succ))) *
                discreteHerglotzD2 Ld (q jp.castSucc) (q jp.succ)
                  (z jp.castSucc) (z jp.succ) (δq jp.succ)) +
            h * discreteHerglotzD1 Ld (q jp.succ) (q ⟨jp.val + 2, hjp2⟩)
                (z jp.succ) (z ⟨jp.val + 2, hjp2⟩) (δq jp.succ) = 0 := by
          have hmul := congrArg (fun t ↦ h * t) hp; simp only [mul_zero] at hmul
          rw [← hmul]; ring
        rw [mul_add, ← add_assoc, hzeroTerm, zero_add] at hrel
        change deriv (fun ε ↦ zFam ε j.succ) 0 =
          (h / (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
              (z j.castSucc) (z j.succ))) *
            discreteHerglotzD2 Ld (q j.castSucc) (q j.succ)
              (z j.castSucc) (z j.succ) (δq j.succ)
        rw [hjc, hjs, div_mul_eq_mul_div, eq_div_iff_mul_eq hD4j]; linarith
    have hlast := hstep M (Nat.lt_succ_self M)
    rw [(Fin.ext rfl : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).succ = Fin.last (M + 1)),
      hfix.2, map_zero, mul_zero] at hlast
    have hd := (hdiff (Fin.last (M + 1))).hasDerivAt; rwa [hlast] at hd

private lemma discreteHerglotz_res_eq_zero_of_local (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    {j : Fin N} (hj : j.val + 1 < N) {v : E}
    (hstat : ∀ zFam : ℝ → Fin (N + 1) → ℝ, zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
      (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
        (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → E) i) (zFam ε)) →
      (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
      HasDerivAt (fun ε ↦ zFam ε ⟨j.val + 2, by omega⟩) 0 0) :
    (discreteHerglotzD1 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
        (z j.succ) (z ⟨j.val + 2, by omega⟩) +
      ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
          (z j.succ) (z ⟨j.val + 2, by omega⟩)) /
        (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
          (z j.castSucc) (z j.succ))) •
        discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) v = 0 := by
  obtain ⟨zFam, hz0, hinit, hact', hdiff⟩ :=
    exists_discreteHerglotzAction_family hact hLd hD4 (Pi.single j.succ v)
  obtain ⟨_, h2, _⟩ := hasDerivAt_discreteHerglotzAction_single hj v hz0 hinit hact' hdiff
    (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4
  exact (mul_eq_zero.mp (h2.unique (hstat zFam hz0 hinit hact' hdiff))).resolve_left
    (div_ne_zero hh (hD4 ⟨j.val + 1, hj⟩))

private lemma discreteHerglotz_res_eq_zero_of_terminal (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD3 : ∀ j : Fin N,
      1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    {j : Fin N} (hj : j.val + 1 < N) {v : E}
    (hstat : ∀ zFam : ℝ → Fin (N + 1) → ℝ, zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
      (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
        (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → E) i) (zFam ε)) →
      (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
      HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) :
    (discreteHerglotzD1 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
        (z j.succ) (z ⟨j.val + 2, by omega⟩) +
      ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
          (z j.succ) (z ⟨j.val + 2, by omega⟩)) /
        (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
          (z j.castSucc) (z j.succ))) •
        discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)) v = 0 := by
  obtain ⟨zFam, hz0, hinit, hact', hdiff⟩ :=
    exists_discreteHerglotzAction_family hact hLd hD4 (Pi.single j.succ v)
  obtain ⟨_, _, hlast⟩ := hasDerivAt_discreteHerglotzAction_single hj v hz0 hinit hact' hdiff
    (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4
  have hprod : (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val + 1 < k.val),
      (1 + h * discreteHerglotzD3 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ)) /
        (1 - h * discreteHerglotzD4 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hD3 k) (hD4 k)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp
    (hlast.unique (hstat zFam hz0 hinit hact' hdiff))).resolve_left hprod)).resolve_left
    (div_ne_zero hh (hD4 ⟨j.val + 1, hj⟩))

/-- Local Discrete Herglotz Variational Principle: under `h ≠ 0`, strict differentiability of `Ld`
on panels, and `1 - h * ∂₄ Ld ≠ 0`, stationarity of `z_{j+2}` under every single-node variation
`Pi.single j.succ v` is equivalent to `IsDiscreteHerglotzEL`. -/
theorem isDiscreteHerglotzLocalStationary_iff_isDiscreteHerglotzEL (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    (∀ (j : Fin N) (hj : j.val + 1 < N) (v : E) (zFam : ℝ → Fin (N + 1) → ℝ),
      zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
      (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
        (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → E) i) (zFam ε)) →
      (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
      HasDerivAt (fun ε ↦ zFam ε ⟨j.val + 2, by omega⟩) 0 0) ↔
      IsDiscreteHerglotzEL Ld h q z :=
  ⟨fun hstat j hj ↦ ContinuousLinearMap.ext fun v ↦
      discreteHerglotz_res_eq_zero_of_local hh hact hLd hD4 hj (hstat j hj v),
   fun hel j hj v zFam hz0 hinit hact' hdiff ↦ by
      obtain ⟨_, h2, _⟩ := hasDerivAt_discreteHerglotzAction_single hj v hz0 hinit hact' hdiff
        (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4
      simpa [hel j hj] using h2⟩

/-- Terminal Discrete Herglotz Variational Principle: under `h ≠ 0`, strict differentiability of
`Ld` on panels, `1 + h * ∂₃ Ld ≠ 0`, and `1 - h * ∂₄ Ld ≠ 0`, stationarity of the terminal action
`z_N` under all fixed-endpoint variations is equivalent to `IsDiscreteHerglotzEL`. -/
theorem isDiscreteHerglotzStationary_iff_isDiscreteHerglotzEL (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : (E × E × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : E × E × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD3 : ∀ j : Fin N,
      1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    (∀ (δq : Fin (N + 1) → E), IsFixedEndpointVariation δq →
      ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
        (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) →
        (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
        HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      IsDiscreteHerglotzEL Ld h q z :=
  ⟨fun hstat j hj ↦ ContinuousLinearMap.ext fun v ↦
      discreteHerglotz_res_eq_zero_of_terminal hh hact hLd hD3 hD4 hj
        (hstat (Pi.single j.succ v) (isFixedEndpointVariation_single
          (by simp [Fin.val_succ]) (by simpa [Fin.val_succ] using hj) v)),
   fun hel δq hfix zFam hz0 hinit hact' hdiff ↦
      hasDerivAt_discreteHerglotzAction_last_of_pairing_zero hz0 hinit hact' hdiff
        (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4 hfix fun j hj ↦ by
        rw [hel j hj, zero_apply]⟩
end HerglotzPrinciple

/-- First-order (`z_j`-only, independent of `z_{j+1}`) specialization of `IsDiscreteHerglotzEL`:
when `Ld q₀ q₁ z₀ z₁ = L0 q₀ q₁ z₀`, the denominator `1 - h * ∂₄ Ld` reduces identically to `1`. -/
theorem isDiscreteHerglotzEL_of_indep_sndAction (L0 : E → E → ℝ → ℝ) (h : ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) (z : Fin (N + 1) → ℝ) :
    IsDiscreteHerglotzEL (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h q z ↔
      ∀ (j : Fin N) (hj : j.val + 1 < N),
        fderiv ℝ (fun x ↦ L0 x (q ⟨j.val + 2, by omega⟩) (z j.succ)) (q j.succ) +
          (1 + h * deriv (fun w ↦ L0 (q j.succ) (q ⟨j.val + 2, by omega⟩) w) (z j.succ)) •
            fderiv ℝ (fun y ↦ L0 (q j.castSucc) y (z j.castSucc)) (q j.succ) = 0 := by
  simp only [isDiscreteHerglotzEL_iff, discreteHerglotzD1_def, discreteHerglotzD2_def,
    discreteHerglotzD3_def, discreteHerglotzD4_def, deriv_const, mul_zero, sub_zero, div_one]
end DiscreteHerglotz

/-! ### 3. Discrete Contact Momenta and Contactomorphism Theorem -/

section DiscreteContactMomenta
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Left discrete contact momentum `-(h / (1 + h * ∂₃ Ld)) • D₁ Ld(q₀, q₁, z₀, z₁)`. -/
noncomputable def discreteContactMomentumMinus (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ)
    (q₀ q₁ : E) (z₀ z₁ : ℝ) : StrongDual ℝ E :=
  (-(h / (1 + h * discreteHerglotzD3 Ld q₀ q₁ z₀ z₁))) • discreteHerglotzD1 Ld q₀ q₁ z₀ z₁

lemma discreteContactMomentumMinus_def (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteContactMomentumMinus Ld h q₀ q₁ z₀ z₁ =
      (-(h / (1 + h * discreteHerglotzD3 Ld q₀ q₁ z₀ z₁))) •
        discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ := rfl

@[simp, grind =] lemma discreteContactMomentumMinus_apply (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ)
    (q₀ q₁ : E) (z₀ z₁ : ℝ) (v : E) :
    discreteContactMomentumMinus Ld h q₀ q₁ z₀ z₁ v =
      -(h / (1 + h * discreteHerglotzD3 Ld q₀ q₁ z₀ z₁)) *
        discreteHerglotzD1 Ld q₀ q₁ z₀ z₁ v := rfl

/-- Right discrete contact momentum `(h / (1 - h * ∂₄ Ld)) • D₂ Ld(q₀, q₁, z₀, z₁)`. -/
noncomputable def discreteContactMomentumPlus (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ)
    (q₀ q₁ : E) (z₀ z₁ : ℝ) : StrongDual ℝ E :=
  (h / (1 - h * discreteHerglotzD4 Ld q₀ q₁ z₀ z₁)) • discreteHerglotzD2 Ld q₀ q₁ z₀ z₁

lemma discreteContactMomentumPlus_def (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteContactMomentumPlus Ld h q₀ q₁ z₀ z₁ =
      (h / (1 - h * discreteHerglotzD4 Ld q₀ q₁ z₀ z₁)) •
        discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ := rfl

@[simp, grind =] lemma discreteContactMomentumPlus_apply (Ld : E → E → ℝ → ℝ → ℝ) (h : ℝ)
    (q₀ q₁ : E) (z₀ z₁ : ℝ) (v : E) :
    discreteContactMomentumPlus Ld h q₀ q₁ z₀ z₁ v =
      (h / (1 - h * discreteHerglotzD4 Ld q₀ q₁ z₀ z₁)) *
        discreteHerglotzD2 Ld q₀ q₁ z₀ z₁ v := rfl

/-- Momentum-matching equivalence for discrete Herglotz mechanics: under `h ≠ 0`,
`1 + h * ∂₃ Ld ≠ 0`, and `1 - h * ∂₄ Ld ≠ 0`, `IsDiscreteHerglotzEL` holds iff right and left
discrete contact momenta match across every interior node. -/
theorem isDiscreteHerglotzEL_iff_contactMomentum_match {Ld : E → E → ℝ → ℝ → ℝ} {h : ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hD3 : ∀ j : Fin N,
      1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    IsDiscreteHerglotzEL Ld h q z ↔
      ∀ (j : Fin N) (hj : j.val + 1 < N),
        discreteContactMomentumPlus Ld h (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) =
          discreteContactMomentumMinus Ld h (q j.succ) (q ⟨j.val + 2, by omega⟩)
            (z j.succ) (z ⟨j.val + 2, by omega⟩) := by
  refine forall₂_congr fun j hj ↦ ?_
  have hα : 1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.val + 2, by omega⟩)
      (z j.succ) (z ⟨j.val + 2, by omega⟩) ≠ 0 := by
    simpa [Fin.castSucc, Fin.succ] using hD3 ⟨j.val + 1, hj⟩
  have hβ := hD4 j
  refine ⟨fun hel ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun hm ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have hv := congrArg (fun L : StrongDual ℝ E ↦ L v) hel
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hv
    simp only [discreteContactMomentumPlus_apply, discreteContactMomentumMinus_apply]
    field_simp [hh, hα, hβ] at hv ⊢; linarith
  · have hv := congrArg (fun L : StrongDual ℝ E ↦ L v) hm
    simp only [discreteContactMomentumPlus_apply, discreteContactMomentumMinus_apply] at hv
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
    field_simp [hh, hα, hβ] at hv ⊢; linarith
end DiscreteContactMomenta

section ContactomorphismBridge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Conformal pullback of `TauCeti.innerProductContactForm V` by a smooth discrete Herglotz
contact step `Φ : V × V × ℝ → V × V × ℝ`: at any point `x` where `Φ` locally solves the discrete
Herglotz action equation and matches the left/right discrete contact momenta,
`(Φ^* α)_x = ((1 + h * ∂₃ Ld) / (1 - h * ∂₄ Ld)) • α_x`. -/
theorem mpullback_innerProductContactForm_of_discreteHerglotzStep
    {Φ : V × V × ℝ → V × V × ℝ} (hΦ : ContDiff ℝ ∞ Φ) {Ld : V → V → ℝ → ℝ → ℝ} {h : ℝ}
    {x : V × V × ℝ}
    (hLd : DifferentiableAt ℝ (fun t : V × V × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
      (x.1, (Φ x).1, x.2.2, (Φ x).2.2))
    (hact : ∀ᶠ y in 𝓝 x, (Φ y).2.2 - y.2.2 = h * Ld y.1 (Φ y).1 y.2.2 (Φ y).2.2)
    (hpMinus : ∀ v : V,
      ⟪x.2.1, v⟫_ℝ = discreteContactMomentumMinus Ld h x.1 (Φ x).1 x.2.2 (Φ x).2.2 v)
    (hpPlus : ∀ v : V,
      ⟪(Φ x).2.1, v⟫_ℝ = discreteContactMomentumPlus Ld h x.1 (Φ x).1 x.2.2 (Φ x).2.2 v)
    (hD3 : 1 + h * discreteHerglotzD3 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 ≠ 0)
    (hD4 : 1 - h * discreteHerglotzD4 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 ≠ 0) :
    (TauCeti.SmoothForm.mpullback Φ hΦ.contMDiff (TauCeti.innerProductContactForm V)).val x =
      ((1 + h * discreteHerglotzD3 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2) /
        (1 - h * discreteHerglotzD4 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2)) •
        (TauCeti.innerProductContactForm V).val x := by
  ext v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  let u : V × V × ℝ := v 0
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x) x := (hΦ.differentiable (by simp) x).hasFDerivAt
  let w : V × V × ℝ := fderiv ℝ Φ x u; let wt : TangentSpace 𝓘(ℝ, V × V × ℝ) (Φ x) := w
  have hmp : (TauCeti.SmoothForm.mpullback Φ hΦ.contMDiff
      (TauCeti.innerProductContactForm V)).val x v = w.2.2 - ⟪(Φ x).2.1, w.1⟫_ℝ := by
    rw [hv, TauCeti.SmoothForm.mpullback_apply]
    have harg : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, V × V × ℝ) 𝓘(ℝ, V × V × ℝ) Φ x (![v 0] i)) =
        ![wt] := by ext i; fin_cases i; rw [mfderiv_eq_fderiv]; rfl
    rw [harg, TauCeti.innerProductContactForm_apply]
  have hα : (TauCeti.innerProductContactForm V).val x v = u.2.2 - ⟪x.2.1, u.1⟫_ℝ := by
    rw [hv, TauCeti.innerProductContactForm_apply]
  rw [smul_apply, smul_eq_mul, hmp, hα]
  have hfeq : (fun y : V × V × ℝ ↦ (Φ y).2.2 - y.2.2) =ᶠ[𝓝 x]
      fun y ↦ h * Ld y.1 (Φ y).1 y.2.2 (Φ y).2.2 := hact
  have hmap : HasFDerivAt (fun y : V × V × ℝ ↦ (y.1, (Φ y).1, y.2.2, (Φ y).2.2)) _ x :=
    hasFDerivAt_fst.prodMk (hΦd.fst.prodMk (hasFDerivAt_snd.snd.prodMk hΦd.snd.snd))
  have hcomp := hLd.hasFDerivAt.comp x hmap
  have hrhs : HasFDerivAt (fun y : V × V × ℝ ↦ h * Ld y.1 (Φ y).1 y.2.2 (Φ y).2.2) _ x :=
    hcomp.const_mul h
  have hfe := (hfeq.hasFDerivAt_iff.mp (hΦd.snd.snd.sub hasFDerivAt_snd.snd)).unique hrhs
  have hev := congrArg (fun L : StrongDual ℝ (V × V × ℝ) ↦ L u) hfe
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, ContinuousLinearMap.prod_apply, smul_eq_mul] at hev
  change w.2.2 - u.2.2 = h * fderiv ℝ (fun t : V × V × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
    (x.1, (Φ x).1, x.2.2, (Φ x).2.2) (u.1, w.1, u.2.2, w.2.2) at hev
  rw [fderiv_discreteHerglotz_apply hLd.hasFDerivAt u.1 w.1 u.2.2 w.2.2] at hev
  have hm := hpMinus u.1; have hp := hpPlus w.1
  simp only [discreteContactMomentumMinus_apply, discreteContactMomentumPlus_apply] at hm hp
  have hm' : h * discreteHerglotzD1 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 u.1 =
      -(1 + h * discreteHerglotzD3 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2) * ⟪x.2.1, u.1⟫_ℝ := by
    have := congrArg (fun t ↦ (1 + h * discreteHerglotzD3 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2) * t) hm
    field_simp [hD3] at this; linarith
  have hp' : h * discreteHerglotzD2 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 w.1 =
      (1 - h * discreteHerglotzD4 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2) * ⟪(Φ x).2.1, w.1⟫_ℝ := by
    have := congrArg (fun t ↦ (1 - h * discreteHerglotzD4 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2) * t) hp
    field_simp [hD4] at this; linarith
  rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hD4]; linarith

/-- Any global diffeomorphism `e` of `V × V × ℝ` realizing a nondegenerate discrete Herglotz step
is a contactomorphism of `TauCeti.innerProductContactForm V`. -/
theorem isContactomorphism_of_discreteHerglotzStep
    (e : (V × V × ℝ) ≃ₘ⟮𝓘(ℝ, V × V × ℝ), 𝓘(ℝ, V × V × ℝ)⟯ (V × V × ℝ))
    {Ld : V → V → ℝ → ℝ → ℝ} {h : ℝ}
    (hLd : ∀ x : V × V × ℝ,
      DifferentiableAt ℝ (fun t : V × V × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
        (x.1, (e x).1, x.2.2, (e x).2.2))
    (hact : ∀ x : V × V × ℝ, (e x).2.2 - x.2.2 = h * Ld x.1 (e x).1 x.2.2 (e x).2.2)
    (hpMinus : ∀ (x : V × V × ℝ) (v : V),
      ⟪x.2.1, v⟫_ℝ = discreteContactMomentumMinus Ld h x.1 (e x).1 x.2.2 (e x).2.2 v)
    (hpPlus : ∀ (x : V × V × ℝ) (v : V),
      ⟪(e x).2.1, v⟫_ℝ = discreteContactMomentumPlus Ld h x.1 (e x).1 x.2.2 (e x).2.2 v)
    (hD3 : ∀ x : V × V × ℝ, 1 + h * discreteHerglotzD3 Ld x.1 (e x).1 x.2.2 (e x).2.2 ≠ 0)
    (hD4 : ∀ x : V × V × ℝ, 1 - h * discreteHerglotzD4 Ld x.1 (e x).1 x.2.2 (e x).2.2 ≠ 0) :
    e.IsContactomorphism (TauCeti.innerProductContactForm V)
      (TauCeti.innerProductContactForm V) := by
  have he : ContDiff ℝ ∞ (e : V × V × ℝ → V × V × ℝ) := contMDiff_iff_contDiff.mp e.contMDiff
  rw [Diffeomorph.isContactomorphism_def]; funext x
  have hpb := mpullback_innerProductContactForm_of_discreteHerglotzStep he (hLd x)
    (Eventually.of_forall hact) (hpMinus x) (hpPlus x) (hD3 x) (hD4 x)
  have hc := div_ne_zero (hD3 x) (hD4 x)
  ext v; simp only [TauCeti.SmoothForm.mem_kerDistribution, hpb,
    smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

/-- When the discrete Herglotz conformal factor `(1 + h * ∂₃ Ld) / (1 - h * ∂₄ Ld)` is positive
everywhere, the discrete contact step `e` preserves the coorientation of
`TauCeti.innerProductContactForm V`. -/
theorem preservesCoorientation_of_discreteHerglotzStep
    (e : (V × V × ℝ) ≃ₘ⟮𝓘(ℝ, V × V × ℝ), 𝓘(ℝ, V × V × ℝ)⟯ (V × V × ℝ))
    {Ld : V → V → ℝ → ℝ → ℝ} {h : ℝ}
    (hLd : ∀ x : V × V × ℝ,
      DifferentiableAt ℝ (fun t : V × V × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2)
        (x.1, (e x).1, x.2.2, (e x).2.2))
    (hact : ∀ x : V × V × ℝ, (e x).2.2 - x.2.2 = h * Ld x.1 (e x).1 x.2.2 (e x).2.2)
    (hpMinus : ∀ (x : V × V × ℝ) (v : V),
      ⟪x.2.1, v⟫_ℝ = discreteContactMomentumMinus Ld h x.1 (e x).1 x.2.2 (e x).2.2 v)
    (hpPlus : ∀ (x : V × V × ℝ) (v : V),
      ⟪(e x).2.1, v⟫_ℝ = discreteContactMomentumPlus Ld h x.1 (e x).1 x.2.2 (e x).2.2 v)
    (hD3 : ∀ x : V × V × ℝ, 1 + h * discreteHerglotzD3 Ld x.1 (e x).1 x.2.2 (e x).2.2 ≠ 0)
    (hD4 : ∀ x : V × V × ℝ, 1 - h * discreteHerglotzD4 Ld x.1 (e x).1 x.2.2 (e x).2.2 ≠ 0)
    (hpos : ∀ x : V × V × ℝ,
      0 < (1 + h * discreteHerglotzD3 Ld x.1 (e x).1 x.2.2 (e x).2.2) /
        (1 - h * discreteHerglotzD4 Ld x.1 (e x).1 x.2.2 (e x).2.2)) :
    e.PreservesCoorientation (TauCeti.innerProductContactForm V)
      (TauCeti.innerProductContactForm V) := by
  rw [Diffeomorph.preservesCoorientation_def]
  exact fun x ↦ ⟨_, hpos x, mpullback_innerProductContactForm_of_discreteHerglotzStep
    (contMDiff_iff_contDiff.mp e.contMDiff) (hLd x) (Eventually.of_forall hact)
    (hpMinus x) (hpPlus x) (hD3 x) (hD4 x)⟩
end ContactomorphismBridge

/-! ### 4. Positive and Negative Benchmark Witnesses -/

section Witnesses
private noncomputable def dampedFreeParticleLd : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun q₀ q₁ z₀ z₁ ↦ (q₁ - q₀) ^ 2 / 2 - (z₀ + z₁) / 2

private lemma hasStrictFDerivAt_dampedFreeParticleLd (q₀ q₁ z₀ z₁ : ℝ) :
    ∃ L' : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun t : ℝ × ℝ × ℝ × ℝ ↦
      dampedFreeParticleLd t.1 t.2.1 t.2.2.1 t.2.2.2) L' (q₀, q₁, z₀, z₁) := by
  have hcd : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ × ℝ ↦
      dampedFreeParticleLd t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    unfold dampedFreeParticleLd
    exact (((contDiff_fst.comp contDiff_snd).sub contDiff_fst).pow 2 |>.div_const 2).sub
      (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).div_const 2)
  exact ⟨_, hcd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)⟩

private lemma dampedFreeParticleLd_D1 (q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD1 dampedFreeParticleLd q₀ q₁ z₀ z₁ v = -(q₁ - q₀) * v := by
  have hd : HasDerivAt (fun x : ℝ ↦ (q₁ - x) ^ 2 / 2 - (z₀ + z₁) / 2) (-(q₁ - q₀)) q₀ := by
    convert ((((hasDerivAt_id' q₀).const_sub q₁).fun_pow 2).div_const 2).sub_const
      ((z₀ + z₁) / 2) using 1; ring
  change fderiv ℝ (fun x : ℝ ↦ (q₁ - x) ^ 2 / 2 - (z₀ + z₁) / 2) q₀ v = _
  rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]

private lemma dampedFreeParticleLd_D2 (q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD2 dampedFreeParticleLd q₀ q₁ z₀ z₁ v = (q₁ - q₀) * v := by
  have hd : HasDerivAt (fun y : ℝ ↦ (y - q₀) ^ 2 / 2 - (z₀ + z₁) / 2) (q₁ - q₀) q₁ := by
    convert ((((hasDerivAt_id' q₁).sub_const q₀).fun_pow 2).div_const 2).sub_const
      ((z₀ + z₁) / 2) using 1; ring
  change fderiv ℝ (fun y : ℝ ↦ (y - q₀) ^ 2 / 2 - (z₀ + z₁) / 2) q₁ v = _
  rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]

private lemma dampedFreeParticleLd_D3 (q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD3 dampedFreeParticleLd q₀ q₁ z₀ z₁ = -(1 / 2) := by
  have hd : HasDerivAt (fun w : ℝ ↦ (q₁ - q₀) ^ 2 / 2 - (w + z₁) / 2) (-(1 / 2)) z₀ := by
    convert (((hasDerivAt_id' z₀).add_const z₁).div_const 2).const_sub ((q₁ - q₀) ^ 2 / 2) using 1
  exact hd.deriv

private lemma dampedFreeParticleLd_D4 (q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD4 dampedFreeParticleLd q₀ q₁ z₀ z₁ = -(1 / 2) := by
  have hd : HasDerivAt (fun w : ℝ ↦ (q₁ - q₀) ^ 2 / 2 - (z₀ + w) / 2) (-(1 / 2)) z₁ := by
    convert (((hasDerivAt_id' z₁).const_add z₀).div_const 2).const_sub ((q₁ - q₀) ^ 2 / 2) using 1
  exact hd.deriv

/-- Global diffeomorphism `(q, p, z) ↦ (q + p / 2, p / 3, z / 3 + p ^ 2 / 12)` on `ℝ × ℝ × ℝ`
realizing the `h = 1` midpoint contact integrator for the damped free particle
`Ld(q₀, q₁, z₀, z₁) = (q₁ - q₀)² / 2 - (z₀ + z₁) / 2`. -/
noncomputable def dampedFreeParticleContactStep :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun x := (x.1 + x.2.1 / 2, x.2.1 / 3, x.2.2 / 3 + x.2.1 ^ 2 / 12)
  invFun y := (y.1 - 3 * y.2.1 / 2, 3 * y.2.1, 3 * y.2.2 - 9 * y.2.1 ^ 2 / 4)
  left_inv x := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  right_inv y := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  contMDiff_toFun :=
    ((contDiff_fst.add ((contDiff_fst.comp contDiff_snd).div_const 2)).prodMk
      (((contDiff_fst.comp contDiff_snd).div_const 3).prodMk
        (((contDiff_snd.comp contDiff_snd).div_const 3).add
          (((contDiff_fst.comp contDiff_snd).pow 2).div_const 12)))).contMDiff
  contMDiff_invFun :=
    ((contDiff_fst.sub ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).div_const 2)).prodMk
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub
          ((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2)).div_const 4)))).contMDiff

@[simp, grind =] lemma dampedFreeParticleContactStep_apply (x : ℝ × ℝ × ℝ) :
    dampedFreeParticleContactStep x = (x.1 + x.2.1 / 2, x.2.1 / 3, x.2.2 / 3 + x.2.1 ^ 2 / 12) :=
  rfl

/-- Positive coorientation witness: `dampedFreeParticleContactStep` preserves the coorientation of
`TauCeti.innerProductContactForm ℝ` (its pullback multiplier is `1 / 3 > 0`). -/
theorem preservesCoorientation_dampedFreeParticleContactStep :
    dampedFreeParticleContactStep.PreservesCoorientation (TauCeti.innerProductContactForm ℝ)
      (TauCeti.innerProductContactForm ℝ) :=
  preservesCoorientation_of_discreteHerglotzStep dampedFreeParticleContactStep
    (Ld := dampedFreeParticleLd) (h := 1)
    (fun _ ↦ (hasStrictFDerivAt_dampedFreeParticleLd _ _ _ _).choose_spec.hasFDerivAt
      |>.differentiableAt)
    (fun _ ↦ by simp [dampedFreeParticleLd]; ring)
    (fun _ _ ↦ by
      simp only [discreteContactMomentumMinus_apply, dampedFreeParticleLd_D1,
        dampedFreeParticleLd_D3, dampedFreeParticleContactStep_apply, RCLike.inner_apply,
        conj_trivial]; ring)
    (fun _ _ ↦ by
      simp only [discreteContactMomentumPlus_apply, dampedFreeParticleLd_D2,
        dampedFreeParticleLd_D4, dampedFreeParticleContactStep_apply, RCLike.inner_apply,
        conj_trivial]; ring)
    (fun _ ↦ by rw [dampedFreeParticleLd_D3]; norm_num)
    (fun _ ↦ by rw [dampedFreeParticleLd_D4]; norm_num)
    (fun _ ↦ by rw [dampedFreeParticleLd_D3, dampedFreeParticleLd_D4]; norm_num)

/-- Positive contactomorphism witness: `dampedFreeParticleContactStep` is a contactomorphism of
`TauCeti.innerProductContactForm ℝ` with exact conformal factor `1 / 3`. -/
theorem isContactomorphism_dampedFreeParticleContactStep :
    dampedFreeParticleContactStep.IsContactomorphism (TauCeti.innerProductContactForm ℝ)
      (TauCeti.innerProductContactForm ℝ) :=
  preservesCoorientation_dampedFreeParticleContactStep.isContactomorphism

/-- Negative sharpness witness: on `dampedFreeParticleLd` with `h = 1`, the `3`-node spike
`q = (0, 1, 0)` with its exact discrete Herglotz action `z = (0, 1/3, 4/9)` violates
`IsDiscreteHerglotzEL` and therefore fails discrete Herglotz terminal stationarity. -/
theorem not_isDiscreteHerglotzStationary_dampedFreeParticle_spike :
    let Ld : ℝ → ℝ → ℝ → ℝ → ℝ := fun q₀ q₁ z₀ z₁ ↦ (q₁ - q₀) ^ 2 / 2 - (z₀ + z₁) / 2
    let q : Fin 3 → ℝ := fun i ↦ if i.val = 1 then 1 else 0
    let z : Fin 3 → ℝ := fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 3 | _ => 4 / 9
    IsDiscreteHerglotzAction Ld 1 q z ∧ ¬ IsDiscreteHerglotzEL Ld 1 q z ∧
      ¬ (∀ (δq : Fin 3 → ℝ), IsFixedEndpointVariation δq →
          ∀ (zFam : ℝ → Fin 3 → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
            (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld 1 (fun i ↦ q i + ε • δq i) (zFam ε)) →
            (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
            HasDerivAt (fun ε ↦ zFam ε (Fin.last 2)) 0 0) := by
  intro Ld q z
  have hLdEq : Ld = dampedFreeParticleLd := rfl
  have hact : IsDiscreteHerglotzAction Ld 1 q z := fun j ↦ by fin_cases j <;> norm_num [Ld, q, z]
  have hnotEL : ¬ IsDiscreteHerglotzEL Ld 1 q z := fun hel ↦ by
    have h0 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) (hel 0 (by decide))
    simp only [hLdEq, add_apply, smul_apply, smul_eq_mul, zero_apply, dampedFreeParticleLd_D1,
      dampedFreeParticleLd_D2, dampedFreeParticleLd_D3, dampedFreeParticleLd_D4] at h0
    norm_num [q] at h0
  exact ⟨hact, hnotEL, fun hstat ↦ hnotEL <|
    (isDiscreteHerglotzStationary_iff_isDiscreteHerglotzEL (by norm_num) hact
      (fun _ ↦ hasStrictFDerivAt_dampedFreeParticleLd _ _ _ _)
      (fun _ ↦ by rw [hLdEq, dampedFreeParticleLd_D3]; norm_num)
      (fun _ ↦ by rw [hLdEq, dampedFreeParticleLd_D4]; norm_num)).mp hstat⟩
end Witnesses

end VariationalIntegrator
