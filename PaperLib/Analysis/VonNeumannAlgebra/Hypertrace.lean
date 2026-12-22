module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
public import PaperLib.Analysis.VonNeumannAlgebra.TracialCondExp
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.GroupTheory.Amenable.FixedPoint
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Order.Zorn
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Density
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Tracial Hypertraces, Multiplicative Domains, and Amenability of Tracial von Neumann Algebras

General theory of states on $\mathcal{B}(H)$ and their multiplicative domains, weak-$*$ compact
convex sets of hypertraces and extended hypertraces, the equivalence between injectivity, tracial
amenability, and extended hypertraces for concrete von Neumann algebras with a tracial cyclic
vector $(M, \Omega)$, permanence under subalgebras, amenability of abelian subalgebras,
amenability of subgroup von Neumann algebras $L(H) \le L(G)$ of amenable subgroups, and concrete
positive and negative sharpness witnesses on $L(\mathbb{Z})$ and $L(\mathbb{F}_2)$ under standard
Lean axioms.

## Main declarations

* `VonNeumannAlgebra.state_star_mul_self_nonneg`, `VonNeumannAlgebra.state_map_star`,
  `VonNeumannAlgebra.state_cauchy_schwarz`, `VonNeumannAlgebra.state_norm_mul_le_sqrt`,
  `VonNeumannAlgebra.state_re_star_mul_self_le_sq_norm`,
  `VonNeumannAlgebra.state_sqrt_star_mul_self_le_norm`,
  `VonNeumannAlgebra.state_mul_right_of_mem_multDomain`,
  `VonNeumannAlgebra.state_mul_left_of_mem_multDomain`,
  `VonNeumannAlgebra.state_mul_right_of_pointEval`,
  `VonNeumannAlgebra.state_mul_left_of_pointEval`.
* `VonNeumannAlgebra.restrictTrace`, `VonNeumannAlgebra.hypertraceSet`,
  `VonNeumannAlgebra.IsAmenableTracial`, `VonNeumannAlgebra.extHypertraceSet`,
  `VonNeumannAlgebra.isClosed_hypertraceSet`, `VonNeumannAlgebra.isCompact_hypertraceSet`,
  `VonNeumannAlgebra.convex_hypertraceSet`, `VonNeumannAlgebra.isClosed_extHypertraceSet`,
  `VonNeumannAlgebra.isCompact_extHypertraceSet`, `VonNeumannAlgebra.convex_extHypertraceSet`,
  `VonNeumannAlgebra.extHypertraceSet_subset_hypertraceSet`,
  `VonNeumannAlgebra.extHypertraceSet_anti`.
* `VonNeumannAlgebra.isInjective_of_isAmenableTracial`,
  `VonNeumannAlgebra.extHypertraceSet_nonempty_of_isInjective`,
  `VonNeumannAlgebra.isAmenableTracial_tfae`, `VonNeumannAlgebra.isInjective_of_le_tracial`,
  `VonNeumannAlgebra.isAmenableTracial_of_le`,
  `VonNeumannAlgebra.extHypertraceSet_nonempty_of_abelian`,
  `VonNeumannAlgebra.isInjective_of_abelian_le_tracial`,
  `VonNeumannAlgebra.isAmenableTracial_group_tfae`,
  `VonNeumannAlgebra.isAmenableTracial_gns_tfae`.
* `VonNeumannAlgebra.extHypertraceSet_subgroupVonNeumannAlgebra_nonempty_of_amenable`,
  `VonNeumannAlgebra.isAmenableTracial_subgroupVonNeumannAlgebra_of_amenable`,
  `VonNeumannAlgebra.isAmenableTracial_groupVonNeumannAlgebra_int`,
  `VonNeumannAlgebra.not_isAmenableTracial_groupVonNeumannAlgebra_freeGroup_two`.

## References

* Tattwamasi Amrutam, Yair Hartman, Hanna Oppelmayer, *On the amenable subalgebras of group von
  Neumann algebras*, arXiv:2309.10494 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexOrder ENNReal lp
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Cauchy–Schwarz and Multiplicative Domain for States on $\mathcal{B}(H)$ -/

section StateMultiplicativeDomain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {φ : WeakDual ℂ (H →L[ℂ] H)}

/-- For every state `φ` on $\mathcal{B}(H)$ and $x \in \mathcal{B}(H)$, `0 ≤ (φ (x* x)).re`. -/
theorem state_star_mul_self_nonneg (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (x : H →L[ℂ] H) :
    0 ≤ (φ (star x * x)).re :=
  (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg x))).1

/-- Every state on $\mathcal{B}(H)$ is star-preserving: `φ (star x) = star (φ x)`. -/
theorem state_map_star (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (x : H →L[ℂ] H) :
    φ (star x) = star (φ x) := by
  simpa only [TauCeti.StateSpace.toPositiveLinearMap_apply] using
    map_star (TauCeti.StateSpace.toPositiveLinearMap ⟨φ, hφ⟩) x

/-- **Cauchy–Schwarz inequality** for states on $\mathcal{B}(H)$. -/
theorem state_cauchy_schwarz (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (x y : H →L[ℂ] H) :
    ‖φ (star x * y)‖ ^ 2 ≤ (φ (star x * x)).re * (φ (star y * y)).re := by
  have h := PositiveLinearMap.norm_map_star_mul_sq_le
    (TauCeti.StateSpace.toPositiveLinearMap ⟨φ, hφ⟩) x y
  have hre (z : H →L[ℂ] H) : ‖φ (star z * z)‖ = (φ (star z * z)).re := by
    have hnn := TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg z)
    exact Complex.ofReal_injective
      ((Complex.eq_coe_norm_of_nonneg hnn).symm.trans (Complex.conj_eq_iff_re.mp hnn.star_eq).symm)
  simpa only [TauCeti.StateSpace.toPositiveLinearMap_apply, hre] using h

/-- Square-root Cauchy–Schwarz inequality for states on $\mathcal{B}(H)$. -/
theorem state_norm_mul_le_sqrt (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (x y : H →L[ℂ] H) :
    ‖φ (x * y)‖ ≤ Real.sqrt (φ (x * star x)).re * Real.sqrt (φ (star y * y)).re := by
  have hcs := state_cauchy_schwarz hφ (star x) y; rw [star_star] at hcs
  have h1 : 0 ≤ (φ (x * star x)).re := by
    simpa [star_star] using state_star_mul_self_nonneg hφ (star x)
  exact le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt (state_star_mul_self_nonneg hφ y)]; exact hcs)
    (by positivity)

/-- For a state `φ` on $\mathcal{B}(H)$ and $T \in \mathcal{B}(H)$, `(φ (star T * T)).re ≤ ‖T‖ ^ 2`.
-/
theorem state_re_star_mul_self_le_sq_norm (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H))
    (T : H →L[ℂ] H) : (φ (star T * T)).re ≤ ‖T‖ ^ 2 :=
  (Complex.re_le_norm _).trans <|
    (TauCeti.norm_apply_le_of_mem_stateSpace hφ (star T * T)).trans_eq
      (by rw [CStarRing.norm_star_mul_self, sq])

/-- For a state `φ` on $\mathcal{B}(H)$ and $T \in \mathcal{B}(H)$, `√(φ (star T * T)).re ≤ ‖T‖`.
-/
theorem state_sqrt_star_mul_self_le_norm (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H))
    (T : H →L[ℂ] H) : Real.sqrt (φ (star T * T)).re ≤ ‖T‖ :=
  (Real.sqrt_le_sqrt (state_re_star_mul_self_le_sq_norm hφ T)).trans_eq
    (Real.sqrt_sq (norm_nonneg T))

/-- **Right multiplicative domain theorem:** if `φ (star b * b) = star (φ b) * φ b`, then
`φ (T * b) = φ T * φ b` for all $T \in \mathcal{B}(H)$. -/
theorem state_mul_right_of_mem_multDomain (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H))
    {b : H →L[ℂ] H} (hb : φ (star b * b) = star (φ b) * φ b) (T : H →L[ℂ] H) :
    φ (T * b) = φ T * φ b := by
  let y : H →L[ℂ] H := b - φ b • (1 : H →L[ℂ] H)
  have hy0 : φ (star y * y) = 0 := by
    have hexp : star y * y = star b * b - φ b • star b - star (φ b) • b +
        (star (φ b) * φ b) • (1 : H →L[ℂ] H) := by
      simp only [y, star_sub, star_smul, star_one, sub_mul, mul_sub, mul_smul_comm,
        smul_mul_assoc, one_mul, mul_one, smul_sub, smul_smul, mul_comm (φ b)]; abel
    rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
      TauCeti.map_one_of_mem_stateSpace hφ, state_map_star hφ b, hb]
    simp only [smul_eq_mul, mul_one]; ring
  have hcs := state_cauchy_schwarz hφ (star T) y
  rw [star_star, hy0, Complex.zero_re, mul_zero] at hcs
  have hTy0 : φ (T * y) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (φ (T * y))])
  exact sub_eq_zero.mp <| (by
    simp only [y, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, mul_comm] :
      φ (T * y) = φ (T * b) - φ T * φ b).symm.trans hTy0

/-- **Left multiplicative domain theorem:** if `φ (b * star b) = φ b * star (φ b)`, then
`φ (b * T) = φ b * φ T` for all $T \in \mathcal{B}(H)$. -/
theorem state_mul_left_of_mem_multDomain (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H))
    {b : H →L[ℂ] H} (hb : φ (b * star b) = φ b * star (φ b)) (T : H →L[ℂ] H) :
    φ (b * T) = φ b * φ T := by
  have hst : φ (star (star b) * star b) = star (φ (star b)) * φ (star b) := by
    rw [star_star, hb, state_map_star hφ, star_star]
  have h2 : star (φ (b * T)) = star (φ T) * star (φ b) := by
    rw [← state_map_star hφ (b * T), star_mul, state_mul_right_of_mem_multDomain hφ hst (star T),
      state_map_star hφ T, state_map_star hφ b]
  simpa [star_mul] using congrArg star h2

/-- If a state `φ` restricts along $\pi : C(X, \mathbb{C}) \to \mathcal{B}(H)$ to point evaluation
at $x \in X$, then `φ (T * π f) = φ T * f x`. -/
theorem state_mul_right_of_pointEval {X : Type*} [TopologicalSpace X]
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : X)
    (heval : ∀ f : C(X, ℂ), φ (π f) = f x) (f : C(X, ℂ)) (T : H →L[ℂ] H) :
    φ (T * π f) = φ T * f x := by
  rw [← heval f]
  exact state_mul_right_of_mem_multDomain hφ
    (by rw [← map_star, ← map_mul, heval (star f * f), heval f]; rfl) T

/-- If a state `φ` restricts along $\pi : C(X, \mathbb{C}) \to \mathcal{B}(H)$ to point evaluation
at $x \in X$, then `φ (π f * T) = f x * φ T`. -/
theorem state_mul_left_of_pointEval {X : Type*} [TopologicalSpace X]
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : X)
    (heval : ∀ f : C(X, ℂ), φ (π f) = f x) (f : C(X, ℂ)) (T : H →L[ℂ] H) :
    φ (π f * T) = f x * φ T := by
  rw [← heval f]
  exact state_mul_left_of_mem_multDomain hφ
    (by rw [← map_star, ← map_mul, heval (f * star f), heval f]; rfl) T

end StateMultiplicativeDomain

/-! ### Section 2: Hypertrace Sets and Amenability of Tracial von Neumann Algebras -/

section HypertraceSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restriction of a positive linear functional `τ : M →ₚ[ℂ] ℂ` to a subalgebra `N ≤ M`. -/
noncomputable def restrictTrace {M N : VonNeumannAlgebra H} (hNM : N ≤ M) (τ : M →ₚ[ℂ] ℂ) :
    N →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (τ.toLinearMap.comp (inclusion hNM).toLinearMap) fun _ ha ↦
    map_nonneg τ (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr ha))

/-- Evaluation formula for `restrictTrace`. -/
@[simp, grind =] theorem restrictTrace_apply {M N : VonNeumannAlgebra H} (hNM : N ≤ M)
    (τ : M →ₚ[ℂ] ℂ) (a : N) : restrictTrace hNM τ a = τ (inclusion hNM a) := by rfl

/-- Restricting a positive functional along `le_rfl` is the identity. -/
@[simp] theorem restrictTrace_refl (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    restrictTrace (le_rfl : M ≤ M) τ = τ := by ext; rfl

/-- The set of **$N$-hypertraces** on $\mathcal{B}(H)$ extending `τ : N →ₚ[ℂ] ℂ`. -/
def hypertraceSet (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) :
    Set (WeakDual ℂ (H →L[ℂ] H)) :=
  {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) |
    (∀ a : N, φ a.val = τ a) ∧ (∀ a ∈ N, ∀ T : H →L[ℂ] H, φ (a * T) = φ (T * a))}

/-- Definitional unfolding of `hypertraceSet`. -/
theorem hypertraceSet_def (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) :
    hypertraceSet N τ = {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) |
      (∀ a : N, φ a.val = τ a) ∧ (∀ a ∈ N, ∀ T : H →L[ℂ] H, φ (a * T) = φ (T * a))} := by rfl

/-- Membership characterization for `hypertraceSet`. -/
@[simp, grind =] theorem mem_hypertraceSet_iff {N : VonNeumannAlgebra H} {τ : N →ₚ[ℂ] ℂ}
    {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ hypertraceSet N τ ↔ φ ∈ TauCeti.stateSpace (H →L[ℂ] H) ∧ (∀ a : N, φ a.val = τ a) ∧
      (∀ a ∈ N, ∀ T : H →L[ℂ] H, φ (a * T) = φ (T * a)) := by rfl

/-- A tracial von Neumann algebra `(N, τ)` is **tracially amenable** if `hypertraceSet N τ` is
nonempty. -/
def IsAmenableTracial (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) : Prop :=
  (hypertraceSet N τ).Nonempty

/-- Definitional unfolding of `IsAmenableTracial`. -/
theorem isAmenableTracial_def (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) :
    IsAmenableTracial N τ = (hypertraceSet N τ).Nonempty := by rfl

/-- Characterization of `IsAmenableTracial` as nonemptiness of `hypertraceSet N τ`. -/
@[simp, grind =] theorem isAmenableTracial_iff {N : VonNeumannAlgebra H} {τ : N →ₚ[ℂ] ℂ} :
    IsAmenableTracial N τ ↔ (hypertraceSet N τ).Nonempty := by rfl

/-- The set of **$N$-central states extending `(M, τ)`** on $\mathcal{B}(H)$. -/
def extHypertraceSet (M N : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    Set (WeakDual ℂ (H →L[ℂ] H)) :=
  {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) |
    (∀ x : M, φ x.val = τ x) ∧ (∀ a ∈ N, ∀ T : H →L[ℂ] H, φ (a * T) = φ (T * a))}

/-- Definitional unfolding of `extHypertraceSet`. -/
theorem extHypertraceSet_def (M N : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    extHypertraceSet M N τ = {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) |
      (∀ x : M, φ x.val = τ x) ∧ (∀ a ∈ N, ∀ T : H →L[ℂ] H, φ (a * T) = φ (T * a))} := by rfl

/-- Membership characterization for `extHypertraceSet`. -/
@[simp, grind =] theorem mem_extHypertraceSet_iff {M N : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ extHypertraceSet M N τ ↔ φ ∈ TauCeti.stateSpace (H →L[ℂ] H) ∧ (∀ x : M, φ x.val = τ x) ∧
      (∀ a ∈ N, ∀ T : H →L[ℂ] H, φ (a * T) = φ (T * a)) := by rfl

/-- `extHypertraceSet M N τ` is weak-$*$ closed. -/
theorem isClosed_extHypertraceSet (M N : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    IsClosed (extHypertraceSet M N τ) := by
  have heq : extHypertraceSet M N τ = TauCeti.stateSpace (H →L[ℂ] H) ∩
      ((⋂ x : M, {φ : WeakDual ℂ (H →L[ℂ] H) | φ x.val = τ x}) ∩
       (⋂ a : N, ⋂ T : H →L[ℂ] H, {φ : WeakDual ℂ (H →L[ℂ] H) | φ (a.val * T) =
           φ (T * a.val)})) := by
    ext φ; simp only [mem_extHypertraceSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall]
  rw [heq]
  exact TauCeti.isClosed_stateSpace.inter
    ((isClosed_iInter fun x : M ↦ isClosed_eq
        (WeakDual.continuous_eval continuous_id x.val) continuous_const).inter
      (isClosed_iInter fun a : N ↦ isClosed_iInter fun T : H →L[ℂ] H ↦
        isClosed_eq (WeakDual.continuous_eval continuous_id (a.val * T))
          (WeakDual.continuous_eval continuous_id (T * a.val))))

/-- `extHypertraceSet M N τ` is weak-$*$ compact. -/
theorem isCompact_extHypertraceSet (M N : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    IsCompact (extHypertraceSet M N τ) :=
  TauCeti.isCompact_stateSpace.of_isClosed_subset (isClosed_extHypertraceSet M N τ) fun _ h ↦ h.1

/-- `extHypertraceSet M N τ` is convex over `ℝ`. -/
theorem convex_extHypertraceSet (M N : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    Convex ℝ (extHypertraceSet M N τ) := fun _ hφ _ hψ _ _ hs ht hst ↦
  ⟨TauCeti.convex_stateSpace hφ.1 hψ.1 hs ht hst,
    fun x ↦ by simp only [add_apply, smul_apply, hφ.2.1 x, hψ.2.1 x, ← add_smul, hst, one_smul],
    fun a ha T ↦ by simp only [add_apply, smul_apply, hφ.2.2 a ha T, hψ.2.2 a ha T]⟩

/-- `hypertraceSet N τ` is weak-$*$ closed. -/
theorem isClosed_hypertraceSet (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) :
    IsClosed (hypertraceSet N τ) := isClosed_extHypertraceSet N N τ

/-- `hypertraceSet N τ` is weak-$*$ compact. -/
theorem isCompact_hypertraceSet (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) :
    IsCompact (hypertraceSet N τ) := isCompact_extHypertraceSet N N τ

/-- `hypertraceSet N τ` is convex over `ℝ`. -/
theorem convex_hypertraceSet (N : VonNeumannAlgebra H) (τ : N →ₚ[ℂ] ℂ) :
    Convex ℝ (hypertraceSet N τ) := convex_extHypertraceSet N N τ

/-- Every state in `extHypertraceSet M N τ` restricts to a hypertrace of `(N, τ|_N)`. -/
theorem extHypertraceSet_subset_hypertraceSet {M N : VonNeumannAlgebra H}
    (hNM : N ≤ M) (τ : M →ₚ[ℂ] ℂ) :
    extHypertraceSet M N τ ⊆ hypertraceSet N (restrictTrace hNM τ) :=
  fun _ hφ ↦ ⟨hφ.1, fun a ↦ hφ.2.1 (inclusion hNM a), hφ.2.2⟩

/-- Antitonicity of `extHypertraceSet` in the centralizing subalgebra `N`. -/
theorem extHypertraceSet_anti {M N₁ N₂ : VonNeumannAlgebra H} (hN : N₁ ≤ N₂) (τ : M →ₚ[ℂ] ℂ) :
    extHypertraceSet M N₂ τ ⊆ extHypertraceSet M N₁ τ :=
  fun _ hφ ↦ ⟨hφ.1, hφ.2.1, fun a ha T ↦ hφ.2.2 a (hN ha) T⟩

private noncomputable def stateOfPosLinear {Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hpos : ∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ Φ T) : WeakDual ℂ (H →L[ℂ] H) :=
  StrongDual.toWeakDual
    (PositiveContinuousLinearMap.ofClass (PositiveLinearMap.mk₀ Φ fun _ hT ↦ hpos _ hT) :
      (H →L[ℂ] H) →L[ℂ] ℂ)

private lemma stateOfPosLinear_apply {Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hpos : ∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ Φ T) (T : H →L[ℂ] H) :
    stateOfPosLinear hpos T = Φ T := rfl

end HypertraceSets

/-! ### Section 3: Tracial Hypertrace Equivalence (Injectivity $\iff$ Amenability) -/

section TracialHypertraceEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M N : VonNeumannAlgebra H} {Ω : H}

private lemma norm_sq_coe_eq_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (v : K) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
  rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl

private lemma inner_star_mul_apply (A B : H →L[ℂ] H) (ξ η : H) :
    ⟪ξ, (star A * B) η⟫_ℂ = ⟪A ξ, B η⟫_ℂ := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

private lemma star_mul_mul_nonneg_op {T a : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ star a * T * a := by
  rw [show star a * T * a = a.adjoint ∘L T ∘L a by rw [ContinuousLinearMap.star_eq_adjoint]; rfl,
    ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj a

private lemma exists_sqrt_of_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {A : K →L[ℂ] K} (hA : 0 ≤ A) :
    ∃ B : K →L[ℂ] K, star B = B ∧ B * B = A ∧ ∀ S, A * S = S * A → B * S = S * B := by
  refine ⟨cfc (Real.sqrt : ℝ → ℝ) A,
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).isSelfAdjoint, ?_,
    fun S hAS ↦ Commute.cfc_real hAS Real.sqrt⟩
  rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := A),
    cfc_congr (fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hx)), cfc_id' ℝ A]

private lemma starProjection_comm_of_inv {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {A : H →L[ℂ] H} (h1 : ∀ ξ ∈ K, A ξ ∈ K) (h2 : ∀ ξ ∈ K, (star A) ξ ∈ K) :
    K.starProjection * A = A * K.starProjection :=
  (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨by rw [Module.End.mem_invtSubmodule]; exact h1,
       by rw [Module.End.mem_invtSubmodule]; intro ξ hξ
          rw [← ContinuousLinearMap.star_eq_adjoint]; exact h2 ξ hξ⟩)).eq

private lemma hypertrace_sesquilinear_bound (hNM : N ≤ M) {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ hypertraceSet N (restrictTrace hNM (vectorTrace M Ω)))
    (T : H →L[ℂ] H) (a b : N) : ‖φ (star a.val * T * b.val)‖ ≤ 4 * ‖T‖ * ‖a.val Ω‖ * ‖b.val Ω‖ := by
  rw [mem_hypertraceSet_iff] at hφ
  have hpos_bound {S : H →L[ℂ] H} (hS : 0 ≤ S) :
      ‖φ (star a.val * S * b.val)‖ ≤ ‖S‖ * ‖a.val Ω‖ * ‖b.val Ω‖ := by
    obtain ⟨R, hR_sa, hR_sq, -⟩ := exists_sqrt_of_nonneg hS
    have hfac (u v : N) : star u.val * S * v.val = star (R * u.val) * (R * v.val) := by
      rw [← hR_sq, star_mul, hR_sa]; simp only [mul_assoc]
    have hR_le (u : N) : (φ (star (R * u.val) * (R * u.val))).re ≤ ‖S‖ * ‖u.val Ω‖ ^ 2 := by
      rw [← hfac u u]
      have hS_le : S ≤ (‖S‖ : ℂ) • (1 : H →L[ℂ] H) := by
        have h := hS.isSelfAdjoint.le_algebraMap_norm_self
        rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h
      have h0 : 0 ≤ (φ (star u.val * ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S) * u.val)).re :=
        (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ.1
          (star_mul_mul_nonneg_op (sub_nonneg.mpr hS_le)))).1
      have htr : (φ (star u.val * u.val)).re = ‖u.val Ω‖ ^ 2 := by
        have hv := hφ.2.1 (star u * u)
        rw [restrictTrace_apply, vectorTrace_apply] at hv
        change φ (star u.val * u.val) = ⟪Ω, (star u.val * u.val) Ω⟫_ℂ at hv
        rw [hv, inner_star_mul_apply, ← norm_sq_coe_eq_inner, Complex.ofReal_re]
      have hexp : φ (star u.val * ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S) * u.val) =
          (‖S‖ : ℂ) * φ (star u.val * u.val) - φ (star u.val * S * u.val) := by
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, map_sub, map_smul,
          smul_eq_mul]
      rw [hexp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, htr] at h0
      linarith
    have hcs := state_cauchy_schwarz hφ.1 (R * a.val) (R * b.val); rw [← hfac a b] at hcs
    exact le_of_sq_le_sq (hcs.trans <| (mul_le_mul (hR_le a) (hR_le b)
      (state_star_mul_self_nonneg hφ.1 _) (by positivity)).trans_eq (by ring)) (by positivity)
  obtain ⟨x, hx_nn, hx_norm, hTeq⟩ := CStarAlgebra.exists_sum_four_nonneg T
  have hexp : φ (star a.val * T * b.val) =
      ∑ i : Fin 4, Complex.I ^ (i : ℕ) * φ (star a.val * x i * b.val) := by
    conv_lhs => rw [hTeq]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
  rw [hexp]
  calc ‖∑ i : Fin 4, Complex.I ^ (i : ℕ) * φ (star a.val * x i * b.val)‖
      ≤ ∑ i : Fin 4, ‖Complex.I ^ (i : ℕ) * φ (star a.val * x i * b.val)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖T‖ * ‖a.val Ω‖ * ‖b.val Ω‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        exact (hpos_bound (hx_nn i)).trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hx_norm i) (norm_nonneg _)) (norm_nonneg _)
    _ = 4 * ‖T‖ * ‖a.val Ω‖ * ‖b.val Ω‖ := by simp [mul_assoc]

/-- **Hypertrace implies injectivity:** if $(M, \Omega)$ has a tracial cyclic vector and
$N \le M$ admits a hypertrace on $\mathcal{B}(H)$ extending $\tau_\Omega|_N$, then $N$ is
injective. -/
theorem isInjective_of_isAmenableTracial (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (ham : IsAmenableTracial N (restrictTrace hNM (vectorTrace M Ω))) : N.IsInjective := by
  obtain ⟨φ, hφ⟩ := isAmenableTracial_iff.mp ham
  have hφ_mem := mem_hypertraceSet_iff.mp hφ
  let eN : N →ₗ[ℂ] N.cyclicSubspace Ω :=
    { toFun := fun a ↦ cyclicLeftMul Ω a (tracialCyclicVec N Ω)
      map_add' := fun a b ↦ Subtype.ext <| by
        simp only [cyclicLeftMul_apply_coe, tracialCyclicVec_coe, Submodule.coe_add]
        exact add_apply a.val b.val Ω
      map_smul' := fun c a ↦ Subtype.ext <| by
        simp only [cyclicLeftMul_apply_coe, tracialCyclicVec_coe, RingHom.id_apply,
          SetLike.val_smul]
        rfl }
  have heN_coe (a : N) : (eN a : H) = a.val Ω := by
    simp only [eN, LinearMap.coe_mk, AddHom.coe_mk, cyclicLeftMul_apply_coe, tracialCyclicVec_coe]
  have hdenseN : DenseRange eN := denseRange_cyclicLeftMul_orbit N Ω
  have hex_y (T : H →L[ℂ] H) : ∃ y : N,
      (∀ a b : N, ⟪a.val Ω, y.val (b.val Ω)⟫_ℂ = φ (star a.val * T * b.val)) ∧ (0 ≤ T →
          0 ≤ y.val) := by
    let flin (b : N) : N →ₗ[ℂ] ℂ :=
      { toFun := fun a ↦ φ (star b.val * star T * a.val)
        map_add' := fun a₁ a₂ ↦ by
          change φ (star b.val * star T * (a₁.val + a₂.val)) = _; rw [mul_add, map_add]
        map_smul' := fun c a ↦ by
          change φ (star b.val * star T * (c • a.val)) = c * _
          rw [mul_smul_comm, map_smul, smul_eq_mul] }
    have hfb (b x : N) : ‖flin b x‖ ≤ (4 * ‖T‖ * ‖eN b‖) * ‖eN x‖ := by
      have h := hypertrace_sesquilinear_bound hNM hφ (star T) b x; rw [norm_star] at h
      have hnb : ‖eN b‖ = ‖b.val Ω‖ := (congrArg norm (heN_coe b)).symm ▸ rfl
      have hnx : ‖eN x‖ = ‖x.val Ω‖ := (congrArg norm (heN_coe x)).symm ▸ rfl
      rw [hnb, hnx]
      exact h
    let vec (b : N) : N.cyclicSubspace Ω :=
      (InnerProductSpace.toDual ℂ (N.cyclicSubspace Ω)).symm ((flin b).extendOfNorm eN)
    have hvec_symm (a b : N) : ⟪eN a, vec b⟫_ℂ = φ (star a.val * T * b.val) := by
      rw [← inner_conj_symm]
      have h1 : ⟪vec b, eN a⟫_ℂ = φ (star b.val * star T * a.val) := by
        rw [InnerProductSpace.toDual_symm_apply]
        exact LinearMap.extendOfNorm_eq hdenseN ⟨_, hfb b⟩ a
      rw [h1, ← Complex.star_def, ← state_map_star hφ_mem.1]; simp [star_mul, mul_assoc]
    let v_lin : N →ₗ[ℂ] N.cyclicSubspace Ω :=
      { toFun := vec
        map_add' := fun b₁ b₂ ↦ eq_of_inner_cyclicSubspace_orbit fun a ↦ by
          change ⟪eN a, vec (b₁ + b₂)⟫_ℂ = ⟪eN a, vec b₁ + vec b₂⟫_ℂ
          rw [inner_add_right, hvec_symm, hvec_symm, hvec_symm]
          change φ (star a.val * T * (b₁.val + b₂.val)) = _; rw [mul_add, map_add]
        map_smul' := fun c b ↦ eq_of_inner_cyclicSubspace_orbit fun a ↦ by
          change ⟪eN a, vec (c • b)⟫_ℂ = ⟪eN a, c • vec b⟫_ℂ
          rw [inner_smul_right, hvec_symm, hvec_symm]
          change φ (star a.val * T * (c • b.val)) = c * _
          rw [mul_smul_comm, map_smul, smul_eq_mul] }
    have hv_norm (b : N) : ‖v_lin b‖ ≤ (4 * ‖T‖) * ‖eN b‖ := by
      change ‖(InnerProductSpace.toDual ℂ (N.cyclicSubspace Ω)).symm ((flin b).extendOfNorm eN)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.opNorm_extendOfNorm_le hdenseN (by positivity) (hfb b)
    let S : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω := v_lin.extendOfNorm eN
    have hS (a b : N) : ⟪eN a, S (eN b)⟫_ℂ = φ (star a.val * T * b.val) := by
      rw [LinearMap.extendOfNorm_eq hdenseN ⟨4 * ‖T‖, hv_norm⟩ b]; exact hvec_symm a b
    have hS_comm (c : N) : S * cyclicRightMul hΩ hNM c = cyclicRightMul hΩ hNM c * S :=
      clm_eq_of_cyclicSubspace_orbit fun b ↦ eq_of_inner_cyclicSubspace_orbit fun a ↦ by
        change ⟪eN a, S (cyclicRightMul hΩ hNM c (eN b))⟫_ℂ =
          ⟪eN a, cyclicRightMul hΩ hNM c (S (eN b))⟫_ℂ
        have hrb : cyclicRightMul hΩ hNM c (eN b) = eN (b * c) :=
          cyclicRightMul_apply_orbit hΩ hNM c b
        have hra : cyclicRightMul hΩ hNM (star c) (eN a) = eN (a * star c) :=
          cyclicRightMul_apply_orbit hΩ hNM (star c) a
        rw [hrb, hS a (b * c), ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, cyclicRightMul_star, hra, hS (a * star c) b]
        change φ (star a.val * T * (b.val * c.val)) = φ (star (a.val * star c.val) * T * b.val)
        rw [star_mul, star_star, ← mul_assoc, ← hφ_mem.2.2 c.val c.property
            (star a.val * T * b.val)]
        simp only [mul_assoc]
    obtain ⟨y, -, hy_sub, hy_pos⟩ := exists_lift_of_comm_cyclicRightMul hΩ hNM S hS_comm
    refine ⟨y, fun a b ↦ by
      have h0 := hS a b
      have heq_y : (S (eN b) : H) = y.val (b.val Ω) := by
        rw [← hy_sub (eN b), heN_coe]
      change ⟪(eN a : H), (S (eN b) : H)⟫_ℂ = _ at h0
      rwa [heN_coe, heq_y] at h0,
      fun hT ↦ hy_pos ?_⟩
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · have h1 (a : N) : ⟪S (eN a), v⟫_ℂ = ⟪eN a, S v⟫_ℂ := closure_minimal (by
        rintro _ ⟨b, rfl⟩; change ⟪S (eN a), eN b⟫_ℂ = ⟪eN a, S (eN b)⟫_ℂ
        rw [← inner_conj_symm, hS b a, hS a b, ← Complex.star_def, ← state_map_star hφ_mem.1,
          star_mul, star_mul, star_star,
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint, mul_assoc])
        (isClosed_eq (continuous_const.inner continuous_id)
          (continuous_const.inner S.continuous)) (hdenseN v)
      exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact h1 a)
        (isClosed_eq (S.continuous.inner continuous_const)
          (continuous_id.inner continuous_const)) (hdenseN u)
    · have hcl : IsClosed {w : N.cyclicSubspace Ω | 0 ≤ ⟪S w, w⟫_ℂ} :=
        isClosed_le continuous_const (S.continuous.inner continuous_id)
      refine closure_minimal (t := {w : N.cyclicSubspace Ω | 0 ≤ ⟪S w, w⟫_ℂ}) ?_ hcl (hdenseN u)
      rintro _ ⟨a, rfl⟩; change 0 ≤ ⟪S (eN a), eN a⟫_ℂ; rw [← inner_conj_symm, hS a a]
      have h0 := TauCeti.map_nonneg_of_mem_stateSpace hφ_mem.1
        (star_mul_mul_nonneg_op (a := a.val) hT)
      rw [Complex.conj_eq_iff_im.mpr (Complex.le_def.mp h0).2.symm]; exact h0
  let Efun (T : H →L[ℂ] H) : N := (hex_y T).choose
  have hEi (T : H →L[ℂ] H) := (hex_y T).choose_spec.1
  have hEu {y₁ y₂ : N} (h : ∀ a b : N, ⟪a.val Ω, y₁.val (b.val Ω)⟫_ℂ =
      ⟪a.val Ω, y₂.val (b.val Ω)⟫_ℂ) :
      y₁ = y₂ := Subtype.ext <| sub_eq_zero.mp <| hΩ.isSeparatingVector (hNM
          (sub_mem y₁.property y₂.property)) <|
    (inner_self_eq_zero (𝕜 := ℂ)).mp <| by
      have h1 := h (y₁ - y₂) 1
      change ⟪(y₁.val - y₂.val) Ω, y₁.val Ω⟫_ℂ = ⟪(y₁.val - y₂.val) Ω, y₂.val Ω⟫_ℂ at h1
      rw [sub_apply] at h1
      rw [sub_apply, inner_sub_right, h1, sub_self]
  let E : (H →L[ℂ] H) →ₗ[ℂ] N :=
    { toFun := Efun
      map_add' := fun T₁ T₂ ↦ hEu fun a b ↦ by
        rw [hEi]
        change φ (star a.val * (T₁ + T₂) * b.val) =
            ⟪a.val Ω, ((Efun T₁).val + (Efun T₂).val) (b.val Ω)⟫_ℂ
        rw [mul_add, add_mul, map_add, add_apply, inner_add_right]
        exact congrArg₂ (· + ·) (hEi T₁ a b).symm (hEi T₂ a b).symm
      map_smul' := fun c T ↦ hEu fun a b ↦ by
        rw [hEi]; change φ (star a.val * (c • T) * b.val) =
            ⟪a.val Ω, (c • (Efun T).val) (b.val Ω)⟫_ℂ
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_apply, inner_smul_right,
          hEi T a b] }
  refine isInjective_iff_nonempty_subtype.mpr ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀ E fun _ hT ↦ (hex_y _).choose_spec.2 hT
    map_one' := hEu fun a b ↦ by
      change ⟪a.val Ω, (Efun 1).val (b.val Ω)⟫_ℂ = ⟪a.val Ω, (1 : N).val (b.val Ω)⟫_ℂ
      rw [hEi 1 a b, mul_one]
      have hval := hφ_mem.2.1 (star a * b)
      rw [restrictTrace_apply, vectorTrace_apply] at hval
      change φ (star a.val * b.val) = ⟪Ω, (star a.val * b.val) Ω⟫_ℂ at hval
      rw [hval, inner_star_mul_apply]; rfl
    map_mul_left' := fun d T ↦ hEu fun a b ↦ by
      change ⟪a.val Ω, (Efun (d.val * T)).val (b.val Ω)⟫_ℂ =
          ⟪a.val Ω, (d.val * (Efun T).val) (b.val Ω)⟫_ℂ
      rw [hEi, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint d.val, ← mul_apply_eq_comp]
      have h2 := hEi T (star d * a) b
      change ⟪(star d.val * a.val) Ω, (Efun T).val (b.val Ω)⟫_ℂ =
          φ (star (star d.val * a.val) * T * b.val) at h2
      rw [h2, star_mul, star_star]; simp only [mul_assoc]
    map_mul_right' := fun T d ↦ hEu fun a b ↦ by
      change ⟪a.val Ω, (Efun (T * d.val)).val (b.val Ω)⟫_ℂ =
          ⟪a.val Ω, ((Efun T).val * d.val) (b.val Ω)⟫_ℂ
      rw [hEi, mul_apply_eq_comp, ← mul_apply_eq_comp d.val b.val]
      have h2 := hEi T a (d * b)
      change ⟪a.val Ω, (Efun T).val ((d.val * b.val) Ω)⟫_ℂ =
          φ (star a.val * T * (d.val * b.val)) at h2
      rw [h2]; simp only [mul_assoc] }⟩

/-! #### Converse: Injectivity Implies Existence of an Extended Hypertrace -/

private lemma exists_nonzero_equiv_partialIso (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {K : Submodule ℂ H} (hK_closed : IsClosed (K : Set H))
    (hK_inv : ∀ a ∈ N, ∀ ξ ∈ K, a ξ ∈ K) (hK_ne : K ≠ ⊥) :
    ∃ u : H →L[ℂ] N.cyclicSubspace Ω,
      u ≠ 0 ∧ u.IsPartialIsometry ∧
      (∀ a : N, ∀ ξ, u (a.val ξ) = cyclicLeftMul Ω a (u ξ)) ∧
      (∀ η : N.cyclicSubspace Ω, u.adjoint η ∈ K) := by
  let _ : CompleteSpace K := hK_closed.completeSpace_coe
  have hPK_comm (a : H →L[ℂ] H) (ha : a ∈ N) : K.starProjection * a = a * K.starProjection :=
    starProjection_comm_of_inv (hK_inv a ha) (hK_inv (star a) (star_mem ha))
  have hex : ∃ x : M, K.starProjection (x.val Ω) ≠ 0 := by
    by_contra hall; push Not at hall
    have hK0 (ξ : H) : K.starProjection ξ = 0 :=
      closure_minimal (by rintro _ ⟨x, rfl⟩; exact hall x)
        (isClosed_eq K.starProjection.continuous continuous_const)
        (hΩ.isCyclic.denseRange_orbit ξ)
    exact hK_ne (eq_bot_iff.mpr fun ξ hξ ↦ by
      rw [Submodule.mem_bot, ← Submodule.starProjection_eq_self_iff.mpr hξ, hK0 ξ])
  obtain ⟨x, hx_ne⟩ := hex
  let T : N.cyclicSubspace Ω →L[ℂ] H :=
    (K.starProjection.comp (tracialRightMul hΩ x)).comp (N.cyclicSubspace Ω).subtypeL
  have hT_ne : T ≠ 0 := fun h0 ↦ hx_ne <| by
    have h1 := DFunLike.congr_fun h0 (tracialCyclicVec N Ω)
    have h2 : tracialRightMul hΩ x Ω = x.val Ω := by
      simpa using tracialRightMul_apply_orbit hΩ x (1 : M)
    change K.starProjection (tracialRightMul hΩ x (tracialCyclicVec N Ω : H)) = 0 at h1
    rwa [tracialCyclicVec_coe, h2] at h1
  have hT_equiv (a : N) (ζ : N.cyclicSubspace Ω) : T (cyclicLeftMul Ω a ζ) = a.val (T ζ) := by
    change K.starProjection (tracialRightMul hΩ x (cyclicLeftMul Ω a ζ : H)) =
      a.val (K.starProjection (tracialRightMul hΩ x ζ.val))
    rw [cyclicLeftMul_apply_coe]
    have hR := DFunLike.congr_fun
      (mem_commutant_iff.mp (tracialRightMul_mem_commutant hΩ x) a.val (hNM a.property)) ζ.val
    have hP := DFunLike.congr_fun (hPK_comm a.val a.property) (tracialRightMul hΩ x ζ.val)
    simp only [mul_apply_eq_comp] at hR hP; rw [← hR, hP]
  have hW_ne : T.polarFactor ≠ 0 := fun h0 ↦ hT_ne <| by
    rw [← T.polarFactor_comp_modulus, h0, ContinuousLinearMap.zero_comp]
  have hT_mod_comm (a : N) : Commute T.modulus (cyclicLeftMul Ω a) := by
    have hA_comm : Commute (T.adjoint.comp T) (cyclicLeftMul Ω a) := by
      rw [commute_iff_eq]; ext1 u; apply ext_inner_left ℂ; intro v
      calc ⟪v, ((T.adjoint.comp T) * cyclicLeftMul Ω a) u⟫_ℂ
          = ⟪T v, a.val (T u)⟫_ℂ := by
              rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.adjoint_inner_right, hT_equiv]
        _ = ⟪(star a).val (T v), T u⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left a.val,
                ← ContinuousLinearMap.star_eq_adjoint]; rfl
        _ = ⟪T (cyclicLeftMul Ω (star a) v), T u⟫_ℂ := by rw [← hT_equiv (star a) v]
        _ = ⟪(cyclicLeftMul Ω a).adjoint v, (T.adjoint.comp T) u⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, cyclicLeftMul_star]
              change ⟪T (cyclicLeftMul Ω (star a) v), T u⟫_ℂ =
                ⟪cyclicLeftMul Ω (star a) v, T.adjoint (T u)⟫_ℂ
              exact (ContinuousLinearMap.adjoint_inner_right T _ _).symm
        _ = ⟪v, (cyclicLeftMul Ω a * (T.adjoint.comp T)) u⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_left (cyclicLeftMul Ω a) _ v
    exact (T.commute_modulus_of_commute hA_comm.symm).symm
  have hW_equiv (a : N) (ζ : N.cyclicSubspace Ω) :
      T.polarFactor (cyclicLeftMul Ω a ζ) = a.val (T.polarFactor ζ) := by
    have hdecomp : ζ = T.kerᗮ.starProjection ζ + T.ker.starProjection ζ := by
      rw [add_comm]
      exact (Submodule.starProjection_add_starProjection_orthogonal (K := T.ker) ζ).symm
    rw [hdecomp, map_add, map_add, map_add, map_add]; congr 1
    · have hmem : T.kerᗮ.starProjection ζ ∈
          closure (T.modulus.range : Set (N.cyclicSubspace Ω)) := by
        rw [← Submodule.topologicalClosure_coe, T.topologicalClosure_range_modulus]
        exact Submodule.starProjection_apply_mem _ ζ
      refine closure_minimal ?_
        (isClosed_eq (T.polarFactor.continuous.comp (cyclicLeftMul Ω a).continuous)
          (a.val.continuous.comp T.polarFactor.continuous)) hmem
      rintro _ ⟨η, rfl⟩
      have hc := DFunLike.congr_fun (hT_mod_comm a).eq η
      change T.modulus (cyclicLeftMul Ω a η) = cyclicLeftMul Ω a (T.modulus η) at hc
      change T.polarFactor (cyclicLeftMul Ω a (T.modulus η)) = a.val (T.polarFactor (T.modulus η))
      rw [← hc, T.polarFactor_modulus_apply, T.polarFactor_modulus_apply, hT_equiv a η]
    · have hmk : T.ker.starProjection ζ ∈ T.ker := Submodule.starProjection_apply_mem _ ζ
      have hker_inv : cyclicLeftMul Ω a (T.ker.starProjection ζ) ∈ T.ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmk ⊢
        rw [hT_equiv a _, hmk, map_zero]
      rw [T.polarFactor_apply_of_mem_ker hmk, map_zero, T.polarFactor_apply_of_mem_ker hker_inv]
  refine ⟨T.polarFactor.adjoint,
    fun h0 ↦ hW_ne (by rw [← ContinuousLinearMap.adjoint_adjoint T.polarFactor, h0, map_zero]),
    ContinuousLinearMap.isPartialIsometry_adjoint_iff.mpr T.isPartialIsometry_polarFactor,
    fun a ξ ↦ ext_inner_left ℂ fun η ↦ ?_, fun η ↦ ?_⟩
  · calc ⟪η, T.polarFactor.adjoint (a.val ξ)⟫_ℂ
        = ⟪T.polarFactor η, a.val ξ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪(star a).val (T.polarFactor η), ξ⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left a.val,
              ← ContinuousLinearMap.star_eq_adjoint]; rfl
      _ = ⟪T.polarFactor (cyclicLeftMul Ω (star a) η), ξ⟫_ℂ := by rw [← hW_equiv (star a) η]
      _ = ⟪(cyclicLeftMul Ω a).adjoint η, T.polarFactor.adjoint ξ⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, cyclicLeftMul_star,
              ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪η, cyclicLeftMul Ω a (T.polarFactor.adjoint ξ)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (cyclicLeftMul Ω a) _ η
  · rw [ContinuousLinearMap.adjoint_adjoint]
    have hmem : T.polarFactor η ∈ closure (T.range : Set H) := by
      rw [← Submodule.topologicalClosure_coe, ← T.range_polarFactor]; exact ⟨η, rfl⟩
    exact closure_minimal (by rintro _ ⟨v, rfl⟩; exact Submodule.starProjection_apply_mem K _)
      hK_closed hmem

private lemma exists_equiv_isometry_to_lp_cyc (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    ∃ (F : Set (H →L[ℂ] N.cyclicSubspace Ω))
      (V : H →L[ℂ] lp (fun _ : F ↦ N.cyclicSubspace Ω) 2),
      V.adjoint.comp V = 1 ∧
      ∀ (a : N) (ξ : H), V (a.val ξ) = lp.ampliation F 2 (cyclicLeftMul Ω a) (V ξ) := by
  let S_fam : Set (Set (H →L[ℂ] N.cyclicSubspace Ω)) :=
    {F | (∀ u ∈ F, u ≠ 0 ∧ u.IsPartialIsometry ∧
            ∀ a : N, ∀ ξ, u (a.val ξ) = cyclicLeftMul Ω a (u ξ)) ∧
         ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u.comp v.adjoint = 0}
  obtain ⟨F, hF_mem, hF_max⟩ := zorn_subset S_fam fun c hcS hch ↦
    ⟨⋃₀ c, ⟨fun u ⟨s, hs, hus⟩ ↦ (hcS hs).1 u hus,
      fun u ⟨s₁, hs₁, hu₁⟩ v ⟨s₂, hs₂, hv₂⟩ huv ↦
        (hch.total hs₁ hs₂).elim (fun h12 ↦ (hcS hs₂).2 u (h12 hu₁) v hv₂ huv)
          (fun h21 ↦ (hcS hs₁).2 u hu₁ v (h21 hv₂) huv)⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  let K : Submodule ℂ H := ⨅ u : F, u.val.ker
  have hK_closed : IsClosed (K : Set H) := by
    rw [show (K : Set H) = ⋂ u : F, (u.val ⁻¹' {0}) by ext ξ; simp [K]]
    exact isClosed_iInter fun u ↦ isClosed_singleton.preimage u.val.continuous
  have hK_bot : K = ⊥ := by
    by_contra hKne
    obtain ⟨w, hw_ne, hw_pi, hw_equiv, hw_range⟩ :=
      exists_nonzero_equiv_partialIso hΩ hNM hK_closed (fun a ha ξ hξ ↦
        (Submodule.mem_iInf _).mpr fun u ↦ by
          change u.val (a ξ) = 0
          rw [(hF_mem.1 u.val u.property).2.2 ⟨a, ha⟩ ξ,
            show u.val ξ = 0 from (Submodule.mem_iInf _).mp hξ u, map_zero]) hKne
    have hw_not : w ∉ F := fun hmem ↦ hw_ne <| ContinuousLinearMap.ext fun ξ ↦
      (hw_pi.apply_adjoint_apply ξ).symm.trans
        ((Submodule.mem_iInf _).mp (hw_range (w ξ)) ⟨w, hmem⟩)
    have hF'_mem : insert w F ∈ S_fam := ⟨fun u hu ↦ hu.elim (fun h ↦ h ▸ ⟨hw_ne, hw_pi, hw_equiv⟩)
      (hF_mem.1 u), fun u hu v hv huv ↦ by
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · have h0 : v.comp u.adjoint = 0 :=
          ContinuousLinearMap.ext fun η ↦ (Submodule.mem_iInf _).mp (hw_range η) ⟨v, hv⟩
        simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
          congrArg ContinuousLinearMap.adjoint h0
      · exact ContinuousLinearMap.ext fun η ↦ (Submodule.mem_iInf _).mp (hw_range η) ⟨u, hu⟩
      · exact hF_mem.2 u hu v hv huv⟩
    exact hw_not (hF_max hF'_mem (Set.subset_insert w F) (Set.mem_insert w F))
  let Hu : F → Submodule ℂ H := fun u ↦ u.val.kerᗮ
  have hu_proj (u : F) (x : Hu u) : u.val.adjoint (u.val x.val) = x.val := by
    have h1 := DFunLike.congr_fun
        (hF_mem.1 u.val u.property).2.1.adjoint_comp_self_eq_starProjection x.val
    simpa [Submodule.starProjection_eq_self_iff.mpr x.property] using h1
  have hOrtho : OrthogonalFamily ℂ (fun u : F ↦ Hu u) (fun u : F ↦ (Hu u).subtypeₗᵢ) :=
    fun u v huv x y ↦ by
      change ⟪x.val, y.val⟫_ℂ = 0
      have h0 : u.val (v.val.adjoint (v.val y.val)) = 0 :=
        DFunLike.congr_fun (hF_mem.2 u.val u.property v.val v.property (fun h ↦ huv
            (Subtype.ext h))) (v.val y.val)
      rw [← hu_proj u x, ← hu_proj v y, ContinuousLinearMap.adjoint_inner_left, h0,
        inner_zero_right]
  have hRange_top : LinearMap.range hOrtho.linearIsometry.toLinearMap = ⊤ := by
    rw [hOrtho.range_linearIsometry, ← Submodule.orthogonal_orthogonal_eq_closure]
    have hsup : (⨆ u : F, LinearMap.range (Hu u).subtypeₗᵢ.toLinearMap) = ⨆ u : F, Hu u :=
      iSup_congr fun u ↦ by ext ξ; simp [Hu]
    have hK_eq : (⨆ u : F, Hu u)ᗮ = K := by
      ext ξ; simp only [Submodule.mem_orthogonal, Submodule.mem_iInf, K]
      refine ⟨fun h u ↦ ?_, fun h v hv ↦ ?_⟩
      · have hmem : ξ ∈ (Hu u)ᗮ := fun w hw ↦ h w (Submodule.mem_iSup_of_mem u hw)
        let _ : CompleteSpace u.val.ker := u.val.isClosed_ker.completeSpace_coe
        rwa [Submodule.orthogonal_orthogonal] at hmem
      · have hle : (⨆ u : F, Hu u) ≤ Kᗮ :=
          iSup_le fun u w hw k hk ↦ hw k ((Submodule.mem_iInf _).mp hk u)
        exact inner_eq_zero_symm.mp (hle hv ξ ((Submodule.mem_iInf _).mpr h))
    rw [hsup, hK_eq, hK_bot, Submodule.bot_orthogonal_eq_top]
  let U : lp (fun u : F ↦ Hu u) 2 ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective hOrtho.linearIsometry (LinearMap.range_eq_top.mp hRange_top)
  let ui (u : F) : Hu u →L[ℂ] N.cyclicSubspace Ω := u.val.comp (Hu u).subtypeL
  have hui_iso (u : F) (x y : Hu u) : ⟪ui u x, ui u y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪u.val x.val, u.val y.val⟫_ℂ = ⟪x.val, y.val⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hu_proj u y]
  have hui_norm (u : F) : ‖ui u‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg x)
      exact (Complex.ofReal_injective
        (by rw [norm_sq_coe_eq_inner, norm_sq_coe_eq_inner, hui_iso])).le
  let V : H →L[ℂ] lp (fun _ : F ↦ N.cyclicSubspace Ω) 2 :=
    (lp.mapCLM 2 ui zero_le_one hui_norm).comp U.symm.toLinearIsometry.toContinuousLinearMap
  have hV_coord (ξ : H) (u : F) : V ξ u = u.val ξ := by
    have hsum : HasSum (fun v : F ↦ u.val (U.symm ξ v).val) (u.val ξ) := by
      have h := (hOrtho.hasSum_linearIsometry (U.symm ξ)).map u.val.toLinearMap u.val.continuous
      have hUeq : hOrtho.linearIsometry (U.symm ξ) = ξ := U.apply_symm_apply ξ
      simpa [Function.comp_def, hUeq] using h
    have hsingle : HasSum (fun v : F ↦ u.val (U.symm ξ v).val) (u.val (U.symm ξ u).val) :=
      hasSum_single u fun v hv ↦ by
        rw [← hu_proj v (U.symm ξ v)]
        exact DFunLike.congr_fun
          (hF_mem.2 u.val u.property v.val v.property (fun h ↦ hv (Subtype.ext h.symm))) (v.val
              (U.symm ξ v).val)
    exact hsingle.unique hsum
  refine ⟨F, V, ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_,
    fun a ξ ↦ lp.ext (funext fun u ↦ ?_)⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self,
      lp.inner_eq_tsum, ← U.symm.inner_map_map η ξ, lp.inner_eq_tsum]
    congr 1; funext u
    change ⟪ui u (U.symm η u), ui u (U.symm ξ u)⟫_ℂ = ⟪U.symm η u, U.symm ξ u⟫_ℂ
    exact hui_iso u _ _
  · rw [hV_coord, lp.ampliation_apply_apply, hV_coord]; exact (hF_mem.1 u.val u.property).2.2 a ξ

private noncomputable def liftAmpliation {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (F : Set (H →L[ℂ] K)) (V : H →L[ℂ] lp (fun _ : F ↦ K) 2) :
    (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun S := V.adjoint.comp ((lp.ampliation F 2 S).comp V)
  map_add' S₁ S₂ := ContinuousLinearMap.ext fun ξ ↦ by
    change V.adjoint ((lp.ampliation F 2 (S₁ + S₂)) (V ξ)) =
      V.adjoint ((lp.ampliation F 2 S₁) (V ξ)) + V.adjoint ((lp.ampliation F 2 S₂) (V ξ))
    rw [(lp.ampliation F 2).map_add S₁ S₂, add_apply, V.adjoint.map_add]
  map_smul' c S := ContinuousLinearMap.ext fun ξ ↦ by
    change V.adjoint ((lp.ampliation F 2 (c • S)) (V ξ)) =
      c • V.adjoint ((lp.ampliation F 2 S) (V ξ))
    rw [(lp.ampliation F 2).map_smul c S, smul_apply, V.adjoint.map_smul]

private lemma liftAmpliation_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (F : Set (H →L[ℂ] K)) (V : H →L[ℂ] lp (fun _ : F ↦ K) 2) (S : K →L[ℂ] K) :
    liftAmpliation F V S = V.adjoint.comp ((lp.ampliation F 2 S).comp V) := rfl

private lemma liftAmpliation_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (F : Set (H →L[ℂ] K)) (V : H →L[ℂ] lp (fun _ : F ↦ K) 2)
    {S : K →L[ℂ] K} (hS : 0 ≤ S) : 0 ≤ liftAmpliation F V S := by
  have hSp := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
  have hamp : (lp.ampliation F 2 S).IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨by rw [IsSelfAdjoint, lp.star_ampliation, hSp.isSelfAdjoint], fun f ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
      RCLike.re_eq_complex_re, lp.inner_ampliation_apply, ← Complex.reCLM_apply]
    have hsum : Summable (fun u : F ↦ ⟪f u, S (f u)⟫_ℂ) := by
      have hs := lp.summable_inner (𝕜 := ℂ) f (lp.ampliation F 2 S f)
      simpa only [lp.ampliation_apply_apply] using hs
    rw [Complex.reCLM.map_tsum hsum]
    exact tsum_nonneg fun u ↦ hSp.re_inner_nonneg_right (f u)
  rw [liftAmpliation_apply, ContinuousLinearMap.nonneg_iff_isPositive]; exact hamp.adjoint_conj V

private lemma liftAmpliation_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (F : Set (H →L[ℂ] K)) {V : H →L[ℂ] lp (fun _ : F ↦ K) 2}
    (hV_adj_V : V.adjoint.comp V = 1) :
    liftAmpliation F V 1 = 1 := by
  rw [liftAmpliation_apply, lp.ampliation_one]
  change V.adjoint.comp ((ContinuousLinearMap.id ℂ _).comp V) = 1
  rw [ContinuousLinearMap.id_comp]; exact hV_adj_V

private lemma liftAmpliation_mul_left {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (F : Set (H →L[ℂ] K)) (V : H →L[ℂ] lp (fun _ : F ↦ K) 2)
    (L : K →L[ℂ] K) (A : H →L[ℂ] H)
    (hV_star : ∀ η : H, V ((star A) η) = lp.ampliation F 2 (star L) (V η))
    (S : K →L[ℂ] K) :
    liftAmpliation F V (L * S) = A * liftAmpliation F V S :=
  ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ by
    change ⟪η, V.adjoint ((lp.ampliation F 2 (L * S)) (V ξ))⟫_ℂ =
      ⟪η, A (V.adjoint ((lp.ampliation F 2 S) (V ξ)))⟫_ℂ
    rw [lp.ampliation_mul, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left (lp.ampliation F 2 L),
      ← ContinuousLinearMap.star_eq_adjoint, lp.star_ampliation, ← hV_star η,
      ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma liftAmpliation_mul_right {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (F : Set (H →L[ℂ] K)) (V : H →L[ℂ] lp (fun _ : F ↦ K) 2)
    (L : K →L[ℂ] K) (A : H →L[ℂ] H)
    (hV : ∀ ξ : H, V (A ξ) = lp.ampliation F 2 L (V ξ))
    (S : K →L[ℂ] K) :
    liftAmpliation F V (S * L) = liftAmpliation F V S * A :=
  ContinuousLinearMap.ext fun ξ ↦ by
    change V.adjoint ((lp.ampliation F 2 (S * L)) (V ξ)) =
      V.adjoint ((lp.ampliation F 2 S) (V (A ξ)))
    rw [lp.ampliation_mul, mul_apply_eq_comp, ← hV ξ]

/-- **Injectivity implies existence of an extended hypertrace:** if $(M, \Omega)$ has a tracial
cyclic vector and $N \le M$ is injective, then `extHypertraceSet M N (vectorTrace M Ω)` is
nonempty. -/
theorem extHypertraceSet_nonempty_of_isInjective (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hNinj : N.IsInjective) : (extHypertraceSet M N (vectorTrace M Ω)).Nonempty := by
  obtain ⟨F, V, hV_adj_V, hV_equiv⟩ := exists_equiv_isometry_to_lp_cyc hΩ hNM
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hNinj
  let liftD := liftAmpliation F V
  have hlift_pos (S : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω) (hS : 0 ≤ S) : 0 ≤ liftD S :=
    liftAmpliation_nonneg F V hS
  have hlift_one : liftD 1 = 1 := liftAmpliation_one F hV_adj_V
  have hlift_l (a : N) (S : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω) :
      liftD (cyclicLeftMul Ω a * S) = a.val * liftD S :=
    liftAmpliation_mul_left F V (cyclicLeftMul Ω a) a.val
      (fun η ↦ by rw [cyclicLeftMul_star]; exact hV_equiv (star a) η) S
  have hlift_r (S : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω) (a : N) :
      liftD (S * cyclicLeftMul Ω a) = liftD S * a.val :=
    liftAmpliation_mul_right F V (cyclicLeftMul Ω a) a.val (hV_equiv a) S
  let compLM : (H →L[ℂ] H) →ₗ[ℂ] (N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω) :=
    { toFun := cyclicCompression N Ω
      map_add' := cyclicCompression_add N Ω
      map_smul' := cyclicCompression_smul N Ω }
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    (vectorTrace M Ω).toLinearMap.comp
      ((inclusion hNM).toLinearMap.comp ((E.toLinearMap.comp liftD).comp compLM))
  have hΦ_pos (T : H →L[ℂ] H) (hT : 0 ≤ T) : 0 ≤ Φ T := by
    change 0 ≤ vectorTrace M Ω (inclusion hNM (E (liftD (cyclicCompression N Ω T))))
    rw [vectorTrace_apply]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (map_nonneg E (hlift_pos _ (cyclicCompression_nonneg hT)))).inner_nonneg_right Ω
  have hΦ_one : Φ 1 = 1 := by
    change vectorTrace M Ω (inclusion hNM (E (liftD (cyclicCompression N Ω 1)))) = 1
    rw [cyclicCompression_one, hlift_one, map_one, map_one]
    exact hΩ.isTracialState_vectorTrace.map_one
  refine ⟨stateOfPosLinear hΦ_pos, mem_extHypertraceSet_iff.mpr
    ⟨TauCeti.mem_stateSpace_iff_map_one.mpr ⟨hΦ_pos, hΦ_one⟩, fun x ↦ ?_, fun a ha T ↦ ?_⟩⟩
  · rw [stateOfPosLinear_apply]
    change vectorTrace M Ω (inclusion hNM (E (liftD (cyclicCompression N Ω x.val)))) =
      vectorTrace M Ω x
    have hcomp : cyclicCompression N Ω x.val = cyclicLeftMul Ω (tracialCondExp hΩ hNM x) :=
      ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
        rw [cyclicCompression_apply_coe, cyclicLeftMul_apply_coe]
        exact (tracialCondExp_apply_cyclicSubspace hΩ hNM x ξ.property).symm
    rw [hcomp, show cyclicLeftMul Ω (tracialCondExp hΩ hNM x) =
      cyclicLeftMul Ω (tracialCondExp hΩ hNM x) * 1 by rw [mul_one],
      hlift_l, hlift_one, mul_one]
    change vectorTrace M Ω (inclusion hNM (E (N.subtype (tracialCondExp hΩ hNM x)))) =
      vectorTrace M Ω x
    rw [E.map_inclusion]
    exact vectorTrace_tracialCondExp hΩ hNM x
  · rw [stateOfPosLinear_apply, stateOfPosLinear_apply]
    change vectorTrace M Ω (inclusion hNM (E (liftD (cyclicCompression N Ω (a * T))))) =
      vectorTrace M Ω (inclusion hNM (E (liftD (cyclicCompression N Ω (T * a)))))
    rw [cyclicCompression_mul_left N Ω ⟨a, ha⟩ T, cyclicCompression_mul_right N Ω T ⟨a, ha⟩,
      hlift_l, hlift_r]
    change vectorTrace M Ω
        (inclusion hNM (E (N.subtype ⟨a, ha⟩ * liftD (cyclicCompression N Ω T)))) =
      vectorTrace M Ω
        (inclusion hNM (E (liftD (cyclicCompression N Ω T) * N.subtype ⟨a, ha⟩)))
    rw [E.map_mul_left ⟨a, ha⟩, E.map_mul_right _ ⟨a, ha⟩]
    exact hΩ.isTracialState_vectorTrace.map_mul_comm ⟨a, hNM ha⟩
      (inclusion hNM (E (liftD (cyclicCompression N Ω T))))

/-- **Tracial hypertrace equivalence:** for any concrete von Neumann algebra `M` with a tracial
cyclic unit vector `Ω` and any subalgebra `N ≤ M`, injectivity of `N`, tracial amenability of
`(N, τ_Ω|_N)`, and nonemptiness of `extHypertraceSet M N (vectorTrace M Ω)` are equivalent. -/
theorem isAmenableTracial_tfae (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    List.TFAE [N.IsInjective, IsAmenableTracial N (restrictTrace hNM (vectorTrace M Ω)),
      (extHypertraceSet M N (vectorTrace M Ω)).Nonempty] := by
  tfae_have 1 → 3 := fun h ↦ extHypertraceSet_nonempty_of_isInjective hΩ hNM h
  tfae_have 3 → 2 := fun h ↦ isAmenableTracial_iff.mpr
    (h.mono (extHypertraceSet_subset_hypertraceSet hNM (vectorTrace M Ω)))
  tfae_have 2 → 1 := fun h ↦ isInjective_of_isAmenableTracial hΩ hNM h
  tfae_finish

/-- Permanence of injectivity under subalgebras: `N₁ ≤ N₂ ≤ M` and `N₂.IsInjective` imply
`N₁.IsInjective`. -/
theorem isInjective_of_le_tracial {N₁ N₂ : VonNeumannAlgebra H}
    (hΩ : IsTracialCyclicVector M Ω) (h12 : N₁ ≤ N₂) (h2M : N₂ ≤ M) (h2inj : N₂.IsInjective) :
    N₁.IsInjective :=
  ((isAmenableTracial_tfae hΩ (h12.trans h2M)).out 3 1).mp
    ((extHypertraceSet_nonempty_of_isInjective hΩ h2M h2inj).mono
      (extHypertraceSet_anti h12 (vectorTrace M Ω)))

/-- Permanence of tracial amenability under subalgebras: `N₁ ≤ N₂ ≤ M` and amenability of `N₂`
imply amenability of `N₁`. -/
theorem isAmenableTracial_of_le {N₁ N₂ : VonNeumannAlgebra H}
    (hΩ : IsTracialCyclicVector M Ω) (h12 : N₁ ≤ N₂) (h2M : N₂ ≤ M)
    (h2am : IsAmenableTracial N₂ (restrictTrace h2M (vectorTrace M Ω))) :
    IsAmenableTracial N₁ (restrictTrace (h12.trans h2M) (vectorTrace M Ω)) :=
  ((isAmenableTracial_tfae hΩ (h12.trans h2M)).out 1 2).mp
    (isInjective_of_le_tracial hΩ h12 h2M (isInjective_of_isAmenableTracial hΩ h2M h2am))

/-! #### Amenability of Abelian Subalgebras via Markov–Kakutani -/

private lemma traceExtSet_nonempty_compact_convex (hΩ : IsTracialCyclicVector M Ω) :
    let K := {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) | ∀ x : M, φ x.val = vectorTrace M Ω x}
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K := by
  let K := {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) | ∀ x : M, φ x.val = vectorTrace M Ω x}
  have hKclosed : IsClosed K := by
    rw [show K = TauCeti.stateSpace (H →L[ℂ] H) ∩
        ⋂ x : M, {φ : WeakDual ℂ (H →L[ℂ] H) | φ x.val = vectorTrace M Ω x} by ext φ; simp [K]]
    exact TauCeti.isClosed_stateSpace.inter
      (isClosed_iInter fun x : M ↦
        isClosed_eq (WeakDual.continuous_eval continuous_id x.val) continuous_const)
  let ω₀ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ ⟪Ω, T Ω⟫_ℂ
      map_add' := fun _ _ ↦ by rw [add_apply, inner_add_right]
      map_smul' := fun _ _ ↦ by rw [smul_apply, inner_smul_right]; rfl }
  have hω₀_pos (T : H →L[ℂ] H) (hT : 0 ≤ T) : 0 ≤ ω₀ T :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right Ω
  have hω₀_one : ω₀ 1 = 1 := by
    change ⟪Ω, Ω⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, hΩ.norm_eq_one]; norm_num
  exact ⟨⟨stateOfPosLinear hω₀_pos, TauCeti.mem_stateSpace_iff_map_one.mpr ⟨hω₀_pos, hω₀_one⟩,
      fun x ↦ by rw [stateOfPosLinear_apply, vectorTrace_apply]; rfl⟩,
    TauCeti.isCompact_stateSpace.of_isClosed_subset hKclosed fun _ h ↦ h.1,
    fun _ hφ _ hψ _ _ hs ht hst ↦ ⟨TauCeti.convex_stateSpace hφ.1 hψ.1 hs ht hst, fun x ↦ by
      simp only [add_apply, smul_apply, hφ.2 x, hψ.2 x, ← add_smul, hst, one_smul]⟩⟩

private noncomputable def unitaryConjWeakDual (u : unitary (H →L[ℂ] H)) :
    WeakDual ℂ (H →L[ℂ] H) →L[ℝ] WeakDual ℂ (H →L[ℂ] H) where
  toFun φ := StrongDual.toWeakDual
    ((WeakDual.toStrongDual φ).comp
      (ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H) (star (u : H →L[ℂ] H)) (u : H →L[ℂ] H)))
  map_add' _ _ := DFunLike.ext _ _ fun T ↦ by
    simp [StrongDual.toWeakDual_apply, ContinuousLinearMap.mulLeftRight_apply]
  map_smul' _ _ := DFunLike.ext _ _ fun T ↦ by
    simp [StrongDual.toWeakDual_apply, ContinuousLinearMap.mulLeftRight_apply]
  cont := WeakDual.continuous_of_continuous_eval fun T ↦
    WeakDual.continuous_eval continuous_id (star (u : H →L[ℂ] H) * T * (u : H →L[ℂ] H))

private lemma unitaryConjWeakDual_mapsTo_vectorTrace (hΩ : IsTracialCyclicVector M Ω)
    {u : unitary (H →L[ℂ] H)} (huM : (u : H →L[ℂ] H) ∈ M) :
    Set.MapsTo (unitaryConjWeakDual u)
      {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) | ∀ x : M, φ x.val = vectorTrace M Ω x}
      {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) | ∀ x : M, φ x.val = vectorTrace M Ω x} := by
  rintro φ ⟨hφS, hφM⟩
  refine ⟨TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun T hT ↦
      TauCeti.map_nonneg_of_mem_stateSpace hφS (star_mul_mul_nonneg_op hT), by
    change φ (star (u : H →L[ℂ] H) * 1 * (u : H →L[ℂ] H)) = 1
    rw [mul_one, Unitary.coe_star_mul_self, TauCeti.map_one_of_mem_stateSpace hφS]⟩, fun x ↦ ?_⟩
  change φ (star (u : H →L[ℂ] H) * x.val * (u : H →L[ℂ] H)) = vectorTrace M Ω x
  rw [hφM ⟨star (u : H →L[ℂ] H) * x.val * (u : H →L[ℂ] H), mul_mem (mul_mem
      (star_mem huM) x.property) huM⟩]
  have htr := hΩ.isTracialState_vectorTrace.map_mul_comm
    (⟨star (u : H →L[ℂ] H), star_mem huM⟩ * x) ⟨(u : H →L[ℂ] H), huM⟩
  change vectorTrace M Ω ((⟨star (u : H →L[ℂ] H), star_mem huM⟩ * x) * ⟨(u : H →L[ℂ] H), huM⟩) = _
  rw [htr]; congr 1; apply Subtype.ext
  change (u : H →L[ℂ] H) * (star (u : H →L[ℂ] H) * x.val) = x.val
  rw [← mul_assoc, (Unitary.mem_iff.mp u.property).2, one_mul]

/-- **Abelian subalgebras are amenable:** if `N ≤ M` is abelian and `(M, Ω)` has a tracial cyclic
vector, then `extHypertraceSet M N (vectorTrace M Ω)` is nonempty. -/
theorem extHypertraceSet_nonempty_of_abelian (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    (extHypertraceSet M N (vectorTrace M Ω)).Nonempty := by
  obtain ⟨hKne, hKcomp, hKconv⟩ := traceExtSet_nonempty_compact_convex hΩ
  let toU (u : unitary N.toStarSubalgebra) : unitary (H →L[ℂ] H) :=
    ⟨u.val.val, Unitary.mem_iff.mpr ⟨congrArg Subtype.val (Unitary.coe_star_mul_self u),
      congrArg Subtype.val (Unitary.coe_mul_star_self u)⟩⟩
  let A (u : unitary N.toStarSubalgebra) := (unitaryConjWeakDual (toU u)).toContinuousAffineMap
  have hAcomm (u v : unitary N.toStarSubalgebra) : (A u).comp (A v) = (A v).comp (A u) :=
    ContinuousAffineMap.ext fun φ ↦ DFunLike.ext _ _ fun T ↦ by
      change φ (star v.val.val * (star u.val.val * T * u.val.val) * v.val.val) =
        φ (star u.val.val * (star v.val.val * T * v.val.val) * u.val.val)
      congr 1
      calc star v.val.val * (star u.val.val * T * u.val.val) * v.val.val
          = (star v.val.val * star u.val.val) * T * (u.val.val * v.val.val) := by
              simp only [mul_assoc]
        _ = (star u.val.val * star v.val.val) * T * (v.val.val * u.val.val) := by
              rw [hcomm _ (star_mem v.val.property) _
                  (star_mem u.val.property), hcomm _ u.val.property _ v.val.property]
        _ = star u.val.val * (star v.val.val * T * v.val.val) * u.val.val := by
            simp only [mul_assoc]
  obtain ⟨φ, ⟨hφS, hφM⟩, hfix⟩ := exists_common_fixedPoint_commuting_continuousAffineMap
    hKne hKcomp hKconv A (fun u ↦ unitaryConjWeakDual_mapsTo_vectorTrace hΩ
        (hNM u.val.property)) hAcomm
  refine ⟨φ, mem_extHypertraceSet_iff.mpr ⟨hφS, hφM, fun a ha T ↦ ?_⟩⟩
  obtain ⟨u, c, ha_eq, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨a, ha⟩ : N.toStarSubalgebra)
  have ha_val : a = ∑ i : Fin 4, c i • ((u i : N.toStarSubalgebra) : H →L[ℂ] H) := by
    simpa using congrArg Subtype.val ha_eq
  rw [ha_val, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]; congr 1
  let U : H →L[ℂ] H := (u i : N.toStarSubalgebra)
  have hfix_i := DFunLike.congr_fun (hfix (u i)) (U * T)
  change φ (star U * (U * T) * U) = φ (U * T) at hfix_i
  have hstU : star U * U = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self (u i))
  rw [← mul_assoc, hstU, one_mul] at hfix_i; exact hfix_i.symm

/-- Every abelian von Neumann subalgebra `N ≤ M` of a tracial von Neumann algebra with a cyclic
vector is injective. -/
theorem isInjective_of_abelian_le_tracial (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : N.IsInjective :=
  ((isAmenableTracial_tfae hΩ hNM).out 3 1).mp (extHypertraceSet_nonempty_of_abelian hΩ hNM hcomm)

/-! #### Specialization to Group von Neumann Algebras and GNS Representations -/

/-- **Tracial hypertrace equivalence for subalgebras of $L(G)$:** for any `N ≤ L(G)`,
injectivity, tracial amenability, and existence of an extended hypertrace on
$\mathcal{B}(\ell^2(G))$ are equivalent. -/
theorem isAmenableTracial_group_tfae {G : Type*} [Group G]
    {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)} (hNG : N ≤ groupVonNeumannAlgebra G) :
    List.TFAE [N.IsInjective, IsAmenableTracial N (restrictTrace hNG (groupTrace G)),
      (extHypertraceSet (groupVonNeumannAlgebra G) N (groupTrace G)).Nonempty] := by
  simpa [vectorTrace_groupDelta_one G] using
    isAmenableTracial_tfae (isTracialCyclicVector_groupDelta_one G) hNG

/-- **General GNS tracial hypertrace equivalence:** for any concrete von Neumann algebra `M` with
a faithful vector-approximable tracial state `τ` and any subalgebra
`N ≤ gnsVonNeumannAlgebra hfaith happrox`, injectivity, tracial amenability, and nonemptiness of
`extHypertraceSet` on $\mathcal{B}(L^2(M, \tau))$ are equivalent. -/
theorem isAmenableTracial_gns_tfae {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {N : VonNeumannAlgebra τ.GNS} (hNM : N ≤ gnsVonNeumannAlgebra hfaith happrox) :
    List.TFAE
      [N.IsInjective,
       IsAmenableTracial N
         (restrictTrace hNM (vectorTrace (gnsVonNeumannAlgebra hfaith happrox) τ.gnsVector)),
       (extHypertraceSet (gnsVonNeumannAlgebra hfaith happrox) N
         (vectorTrace (gnsVonNeumannAlgebra hfaith happrox) τ.gnsVector)).Nonempty] :=
  isAmenableTracial_tfae (isTracialCyclicVector_gnsVector hτ hfaith happrox) hNM

end TracialHypertraceEquivalence

/-! ### Section 4: Amenability of Subgroup von Neumann Algebras and Concrete Sharpness -/

section SubgroupAmenabilityAndSharpness

section SubgroupAmenable

variable {G : Type*} [Group G]

/-- **Amenable subgroups generate amenable subgroup von Neumann algebras:** if $H \le G$ is an
amenable discrete subgroup, then `extHypertraceSet (groupVonNeumannAlgebra G)
(subgroupVonNeumannAlgebra G H) (groupTrace G)` is nonempty. -/
theorem extHypertraceSet_subgroupVonNeumannAlgebra_nonempty_of_amenable
    (H : Subgroup G) [TopologicalSpace H] [DiscreteTopology H] [TauCeti.Amenable H] :
    (extHypertraceSet (groupVonNeumannAlgebra G) (subgroupVonNeumannAlgebra G H)
      (groupTrace G)).Nonempty := by
  have hΩ := isTracialCyclicVector_groupDelta_one G
  obtain ⟨hKne, hKcomp, hKconv⟩ := traceExtSet_nonempty_compact_convex hΩ
  let K := {φ ∈ TauCeti.stateSpace (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) |
    ∀ x : groupVonNeumannAlgebra G, φ x.val = vectorTrace (groupVonNeumannAlgebra G)
      (groupDelta (1 : G)) x}
  let toU (h : H) : unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    ⟨leftRegularCLM G h.val, leftRegularCLM_mem_unitary h.val⟩
  let A (h : H) := (unitaryConjWeakDual (toU h)).toContinuousAffineMap
  have hA_act : ContinuousAffineMap.IsContinuousAffineAction A :=
    ContinuousAffineMap.isContinuousAffineAction_iff.mpr
      ⟨ContinuousAffineMap.ext fun φ ↦ DFunLike.ext _ _ fun T ↦ by
          change φ (star (leftRegularCLM G 1) * T * leftRegularCLM G 1) = φ T; simp,
       fun h₁ h₂ ↦ ContinuousAffineMap.ext fun φ ↦ DFunLike.ext _ _ fun T ↦ by
          change φ (star (leftRegularCLM G (h₁.val * h₂.val)) * T * leftRegularCLM G
              (h₁.val * h₂.val)) =
            φ (star (leftRegularCLM G h₂.val) *
              (star (leftRegularCLM G h₁.val) * T * leftRegularCLM G h₁.val) * leftRegularCLM G
                  h₂.val)
          rw [star_leftRegularCLM, mul_inv_rev, leftRegularCLM_mul, leftRegularCLM_mul,
            star_leftRegularCLM, star_leftRegularCLM]; simp only [mul_assoc]⟩
  have hAK (h : H) : Set.MapsTo (A h) K K :=
    unitaryConjWeakDual_mapsTo_vectorTrace hΩ (leftRegularCLM_mem_groupVonNeumannAlgebra h.val)
  have hAcont : Continuous (fun p : H × K ↦ (⟨A p.1 p.2.val, hAK p.1 p.2.property⟩ : K)) :=
    continuous_induced_rng.mpr <| continuous_prod_of_discrete_left.mpr fun h ↦
      (A h).continuous.comp continuous_subtypeVal
  obtain ⟨φ, ⟨hφS, hφG⟩, hfix⟩ :=
    TauCeti.Amenable.exists_fixedPoint_continuousAffineMap hKne hKcomp hKconv A hA_act hAK hAcont
  have hfix_elem (h : H) (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
      φ (leftRegularCLM G h.val * T) = φ (T * leftRegularCLM G h.val) := by
    have hf := DFunLike.congr_fun (hfix h) (leftRegularCLM G h.val * T)
    change φ (star (leftRegularCLM G h.val) *
        (leftRegularCLM G h.val * T) * leftRegularCLM G h.val) =
      φ (leftRegularCLM G h.val * T) at hf
    rw [← mul_assoc, (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary h.val)).1, one_mul] at hf
    exact hf.symm
  have hfix_alg : ∀ t ∈ StarAlgebra.adjoin ℂ (leftRegularCLM G '' (H : Set G)),
      ∀ T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2, φ (t * T) = φ (T * t) := by
    let Cent : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
      { carrier := {a | ∀ T, φ (a * T) = φ (T * a)}
        mul_mem' := fun {a b} ha hb T ↦ by
          rw [mul_assoc, ha (b * T), mul_assoc, hb (T * a), ← mul_assoc]
        one_mem' := fun _ ↦ by simp
        add_mem' := fun ha hb T ↦ by rw [add_mul, mul_add, map_add, map_add, ha, hb]
        zero_mem' := fun _ ↦ by simp
        algebraMap_mem' := fun _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one]
        star_mem' := fun ha T ↦ by
          have h1 := congrArg star (ha (star T))
          rw [← state_map_star hφS, ← state_map_star hφS, star_mul, star_mul, star_star] at h1
          exact h1.symm }
    have hle : StarAlgebra.adjoin ℂ (leftRegularCLM G '' (H : Set G)) ≤ Cent :=
      StarAlgebra.adjoin_le (by rintro _ ⟨g, hg, rfl⟩ T; exact hfix_elem ⟨g, hg⟩ T)
    exact fun t ht ↦ hle ht
  refine ⟨φ, mem_extHypertraceSet_iff.mpr
    ⟨hφS, fun x ↦ by rw [← vectorTrace_groupDelta_one G]; exact hφG x,
      fun a ha T ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩⟩
  rw [subgroupVonNeumannAlgebra_def] at ha
  let δ : ℝ := ε / (2 * (‖T‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, ht, hlt⟩ := exists_forall_norm_sub_apply_lt_of_mem_adjoin ha
    (fun _ : Unit ↦ groupDelta (1 : G)) hδ
  have htG : t ∈ groupVonNeumannAlgebra G :=
    subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H
      (subgroupVonNeumannAlgebra_def G H ▸
        StarAlgebra.adjoin_le (S := (adjoin (leftRegularCLM G '' (H : Set G))).toStarSubalgebra)
          (fun _ hx ↦ subset_adjoin _ hx) ht)
  let d : groupVonNeumannAlgebra G :=
    ⟨a - t, sub_mem (subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H
      (subgroupVonNeumannAlgebra_def G H ▸ ha)) htG⟩
  have hd_lt : ‖d.val (groupDelta (1 : G))‖ < δ := by simpa [d, sub_apply] using hlt ()
  have hd_re : (φ (star d.val * d.val)).re = ‖d.val (groupDelta (1 : G))‖ ^ 2 ∧
      (φ (d.val * star d.val)).re = ‖d.val (groupDelta (1 : G))‖ ^ 2 := by
    have h1 : (φ (star d.val * d.val)).re = ‖d.val (groupDelta (1 : G))‖ ^ 2 := by
      have hv := hφG (star d * d)
      rw [vectorTrace_apply] at hv
      change φ (star d.val * d.val) =
          ⟪groupDelta (1 : G), (star d.val * d.val) (groupDelta (1 : G))⟫_ℂ
        at hv
      rw [hv, inner_star_mul_apply, ← norm_sq_coe_eq_inner, Complex.ofReal_re]
    have h2 : φ (d.val * star d.val) = φ (star d.val * d.val) := by
      have hv1 := hφG (d * star d); have hv2 := hφG (star d * d)
      rw [vectorTrace_groupDelta_one, (isTracialState_groupTrace G).map_mul_comm] at hv1
      rw [vectorTrace_groupDelta_one] at hv2
      exact hv1.trans hv2.symm
    exact ⟨h1, h2 ▸ h1⟩
  have hb1 : ‖φ (d.val * T)‖ ≤ δ * ‖T‖ := (state_norm_mul_le_sqrt hφS d.val T).trans <| by
    rw [hd_re.2, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul hd_lt.le (state_sqrt_star_mul_self_le_norm hφS T) (Real.sqrt_nonneg _) hδ.le
  have hb2 : ‖φ (T * d.val)‖ ≤ ‖T‖ * δ := (state_norm_mul_le_sqrt hφS T d.val).trans <| by
    have hT : Real.sqrt (φ (T * star T)).re ≤ ‖T‖ := by
      simpa [star_star, norm_star] using state_sqrt_star_mul_self_le_norm hφS (star T)
    rw [hd_re.1, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul hT hd_lt.le (norm_nonneg _) (norm_nonneg T)
  rw [dist_eq_norm, show φ (a * T) - φ (T * a) = φ (d.val * T) - φ (T * d.val) by
    simp only [d, sub_mul, mul_sub, map_sub, hfix_alg t ht T]; ring]
  calc ‖φ (d.val * T) - φ (T * d.val)‖
      ≤ ‖φ (d.val * T)‖ + ‖φ (T * d.val)‖ := norm_sub_le _ _
    _ ≤ δ * ‖T‖ + ‖T‖ * δ := add_le_add hb1 hb2
    _ ≤ 2 * (‖T‖ + 1) * δ := by nlinarith [hδ]
    _ = ε := by dsimp [δ]; field_simp [(by positivity : (‖T‖ + 1 : ℝ) ≠ 0)]

/-- If $H \le G$ is an amenable discrete subgroup, then $L(H)$ is both tracially amenable and
injective. -/
theorem isAmenableTracial_subgroupVonNeumannAlgebra_of_amenable
    (H : Subgroup G) [TopologicalSpace H] [DiscreteTopology H] [TauCeti.Amenable H] :
    IsAmenableTracial (subgroupVonNeumannAlgebra G H)
      (restrictTrace (subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H) (groupTrace G)) ∧
      (subgroupVonNeumannAlgebra G H).IsInjective := by
  have hne := extHypertraceSet_subgroupVonNeumannAlgebra_nonempty_of_amenable H
  have htfae := isAmenableTracial_group_tfae (subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra H)
  exact ⟨(htfae.out 3 2).mp hne, (htfae.out 3 1).mp hne⟩

end SubgroupAmenable

section ConcreteSharpness

private lemma mul_comm_of_mem_groupVonNeumannAlgebra_commGroup {G : Type*} [CommGroup G]
    {a : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (ha : a ∈ groupVonNeumannAlgebra G)
    {b : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (hb : b ∈ groupVonNeumannAlgebra G) :
    a * b = b * a := by
  have hgen_comm : Set.range (leftRegularCLM G) ⊆ (groupVonNeumannAlgebra G).commutant := by
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    rintro T (⟨h, rfl⟩ | hT)
    · rw [← leftRegularCLM_mul, mul_comm h g, leftRegularCLM_mul]
    · obtain ⟨h, hh⟩ := Set.mem_star.mp hT
      rw [show T = leftRegularCLM G h⁻¹ by rw [← star_leftRegularCLM, hh, star_star],
        ← leftRegularCLM_mul, mul_comm h⁻¹ g, leftRegularCLM_mul]
  have hle : groupVonNeumannAlgebra G ≤ (groupVonNeumannAlgebra G).commutant := by
    rw [groupVonNeumannAlgebra_def]
    exact adjoin_le_iff.mpr hgen_comm
  exact mem_commutant_iff.mp (hle hb) a ha

/-- **Positive non-vacuity witness:** the group von Neumann algebra $L(\mathbb{Z})$ of the
infinite cyclic group `Multiplicative ℤ` is tracially amenable with respect to its canonical
tracial state `groupTrace (Multiplicative ℤ)`. -/
theorem isAmenableTracial_groupVonNeumannAlgebra_int :
    IsAmenableTracial (groupVonNeumannAlgebra (Multiplicative ℤ))
      (groupTrace (Multiplicative ℤ)) := by
  have hne := extHypertraceSet_nonempty_of_abelian
    (isTracialCyclicVector_groupDelta_one (Multiplicative ℤ))
    (le_rfl : groupVonNeumannAlgebra (Multiplicative ℤ) ≤ _)
    (fun _ ha _ hb ↦ mul_comm_of_mem_groupVonNeumannAlgebra_commGroup ha hb)
  rw [vectorTrace_groupDelta_one] at hne
  exact isAmenableTracial_iff.mpr <|
    (restrictTrace_refl (groupVonNeumannAlgebra (Multiplicative ℤ))
      (groupTrace (Multiplicative ℤ))) ▸
      hne.mono (extHypertraceSet_subset_hypertraceSet le_rfl _)

/-- **Negative sharpness counterexample:** the free group factor $L(\mathbb{F}_2)$ is not
tracially amenable with respect to its canonical tracial state `groupTrace (FreeGroup (Fin 2))`.
-/
theorem not_isAmenableTracial_groupVonNeumannAlgebra_freeGroup_two :
    ¬ IsAmenableTracial (groupVonNeumannAlgebra (FreeGroup (Fin 2)))
      (groupTrace (FreeGroup (Fin 2))) := by
  intro ham
  have htfae := isAmenableTracial_group_tfae
    (le_rfl : groupVonNeumannAlgebra (FreeGroup (Fin 2)) ≤ _)
  rw [restrictTrace_refl] at htfae
  exact not_isInjective_groupVonNeumannAlgebra_freeGroup ((htfae.out 2 1).mp ham)

end ConcreteSharpness

end SubgroupAmenabilityAndSharpness

end VonNeumannAlgebra
