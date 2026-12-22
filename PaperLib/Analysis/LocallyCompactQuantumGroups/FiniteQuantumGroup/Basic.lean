module

public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.SupportProjection
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.KacTraciality
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Cancellation
import TauCeti.Algebra.HopfAlgebra.Frobenius
import TauCeti.Algebra.HopfAlgebra.Integral.Positive
import TauCeti.Algebra.HopfAlgebra.Star
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Finite-Dimensional $C^*$-Hopf Algebras, Markov Slices, Van Daele Haar States, and Kac Traciality

Following Van Daele and Woronowicz, this module introduces complex unital $C^*$-Hopf
algebras (`CStarHopfAlgebra`) and establishes the unconditional structure theory of finite quantum
groups (finite-dimensional unital complex $C^*$-Hopf algebras):

1. **Diamond-free $C^*$-Hopf algebra carrier and counit state**: `CStarHopfAlgebra` combines
   `CStarAlgebra A`, `HopfAlgebra ℂ A`, and `TauCeti.StarCoalgebra ℂ A` without algebraic diamonds,
   is automatically nontrivial (`CStarHopfAlgebra.instNontrivial`), and upgrades the counit to a
   unital $*$-algebra homomorphism (`CStarHopfAlgebra.counitStarAlgHom`) and state
   (`CStarHopfAlgebra.counitState`).
2. **Markov slice operators, convolution, and antipode pullbacks**: for any state $\nu \in S(A)$,
   $T_\nu = (\nu \otimes \mathrm{id}_A) \circ \Delta$ (`CStarHopfAlgebra.markovSlice`) is unital,
   completely positive (`CStarHopfAlgebra.markovSliceCP`), Haar-state preserving, and of norm $1$
   (`CStarHopfAlgebra.norm_toContinuousLinearMap_markovSlice`). On finite-dimensional $A$,
   `WeakDual.conv` makes $S(A)$ a topological convolution monoid with unit `counitState A` and
   $T_{\mu \star \nu} = T_\nu \circ T_\mu$, while `WeakDual.antipodePullback` maps $\nu$ to
   $\nu \circ S$.
3. **Van Daele Haar state, Haar projection, and Kac traciality**: every finite-dimensional complex
   $C^*$-Hopf algebra admits a unique, faithful, antipode-invariant Haar state
   `CStarHopfAlgebra.haarState` (via $\ker(T_\omega - \mathrm{id}_A) = \mathbb{C} 1_A$ and Cesàro
   compactness), a unique central two-sided integral $*$-projection
   `CStarHopfAlgebra.haarProjection` with $\varepsilon(\eta) = 1$, and automatic Kac type
   (`CStarHopfAlgebra.isKacAntipode`: $S^2 = \mathrm{id}_A$, $S(a^*) = S(a)^*$) with tracial Haar
   state (`CStarHopfAlgebra.haarState_mul_comm`).

## Main declarations

* `CStarHopfAlgebra`, `CStarHopfAlgebra.instNontrivial`, `CStarHopfAlgebra.instComplex`,
  `CStarHopfAlgebra.counitStarAlgHom`, `CStarHopfAlgebra.counitState`.
* `CStarHopfAlgebra.markovSlice`, `CStarHopfAlgebra.markovSliceCP`,
  `CStarHopfAlgebra.norm_toContinuousLinearMap_markovSlice`, `WeakDual.conv`, `WeakDual.convPow`,
  `WeakDual.antipodePullback`, `CStarHopfAlgebra.markovSlice_conv`.
* `CStarHopfAlgebra.ker_markovSlice_sub_id_of_isFaithful`, `CStarHopfAlgebra.haarState`,
  `CStarHopfAlgebra.haarPositiveFunctional`, `CStarHopfAlgebra.existsUnique_haarState`,
  `CStarHopfAlgebra.isFaithful_haarState`, `CStarHopfAlgebra.haarProjection`,
  `CStarHopfAlgebra.existsUnique_haarProjection`, `CStarHopfAlgebra.isKacAntipode`,
  `CStarHopfAlgebra.antipode_antipode`, `CStarHopfAlgebra.antipode_star`,
  `CStarHopfAlgebra.haarState_mul_comm`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Coalgebra Filter HopfAlgebra Topology WithConv
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

/-! ### 1. Complex Unital $C^*$-Hopf Algebras and the Counit State -/

/-- A complex unital $C^*$-Hopf algebra: a unital complex $C^*$-algebra equipped with a
compatible $\mathbb{C}$-Hopf algebra structure whose comultiplication is a $*$-homomorphism. -/
class CStarHopfAlgebra (A : Type*) extends CStarAlgebra A, _root_.HopfAlgebra ℂ A,
    TauCeti.StarCoalgebra ℂ A

namespace CStarHopfAlgebra

/-- The complex numbers $\mathbb{C}$ form a $1$-dimensional complex $C^*$-Hopf algebra. -/
instance instComplex : CStarHopfAlgebra ℂ where comul_star z := by simp

/-- Every complex unital $C^*$-Hopf algebra is nontrivial ($1_A \neq 0$). -/
instance instNontrivial (A : Type*) [CStarHopfAlgebra A] : Nontrivial A :=
  ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := ℂ) (by simpa using congrArg (Coalgebra.counit (R := ℂ)) h10)⟩⟩

section WeakDualHelpers
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
private lemma weakDual_ext {μ ν : WeakDual ℂ E} (h : ∀ a, μ a = ν a) : μ = ν := DFunLike.ext μ ν h
private lemma weakDual_zero_apply (a : E) : (0 : WeakDual ℂ E) a = 0 := rfl
private lemma weakDual_add_apply (μ ν : WeakDual ℂ E) (a : E) : (μ + ν) a = μ a + ν a := rfl
private lemma weakDual_smul_apply (c : ℂ) (ν : WeakDual ℂ E) (a : E) : (c • ν) a = c * ν a := rfl
private lemma weakDual_sum_apply {ι : Type*} (s : Finset ι) (f : ι → WeakDual ℂ E) (a : E) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, weakDual_add_apply, ih]
end WeakDualHelpers

section Counit

variable {A : Type*} [CStarHopfAlgebra A]

private lemma sum_counit_right_smul {a : A} {ι : Type*} (r : Coalgebra.Repr ℂ a ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.right i) • r.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid ℂ A) (Coalgebra.sum_tmul_counit_eq r)

private lemma eq_zero_of_tmul_eq_zero_of_right_ne_zero {b p : A}
    (hbp : b ⊗ₜ[ℂ] p = 0) (hp : p ≠ 0) : b = 0 := by
  obtain ⟨ι, ⟨B⟩⟩ : ∃ ι : Type _, Nonempty (Module.Basis ι ℂ A) :=
    ⟨Module.Free.ChooseBasisIndex ℂ A, ⟨Module.Free.chooseBasis ℂ A⟩⟩
  have hex : ∃ i : ι, B.repr p i ≠ 0 := by
    by_contra! hall; exact hp (B.ext_elem fun i ↦ by simp [hall i])
  obtain ⟨i, hi⟩ := hex
  have h := congrArg ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ (B.coord i).lTensor A) hbp
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
    Module.Basis.coord_apply, TensorProduct.rid_tmul, map_zero] at h
  exact (smul_eq_zero.mp h).resolve_left hi

variable (A) in
/-- The counit $\varepsilon \colon A \to \mathbb{C}$ of a complex $C^*$-Hopf algebra as a unital
$*$-algebra homomorphism. -/
@[expose] def counitStarAlgHom : A →⋆ₐ[ℂ] ℂ :=
  { Bialgebra.counitAlgHom ℂ A with map_star' := TauCeti.StarCoalgebra.counit_star }

variable (A) in
/-- Definitional unfolding of `CStarHopfAlgebra.counitStarAlgHom`. -/
theorem counitStarAlgHom_def :
    counitStarAlgHom A =
      { Bialgebra.counitAlgHom ℂ A with map_star' := TauCeti.StarCoalgebra.counit_star } := rfl

@[simp, grind =]
theorem counitStarAlgHom_apply (a : A) :
    counitStarAlgHom A a = Coalgebra.counit (R := ℂ) a := rfl

variable [PartialOrder A] [StarOrderedRing A]

variable (A) in
/-- The counit state $\varepsilon \in \mathrm{WeakDual}\ \mathbb{C}\ A$ on a complex $C^*$-Hopf
algebra. -/
@[expose] def counitState : WeakDual ℂ A :=
  StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass (counitStarAlgHom A) : A →L[ℂ] ℂ)

variable (A) in
/-- Definitional unfolding of `CStarHopfAlgebra.counitState`. -/
theorem counitState_def :
    counitState A = StrongDual.toWeakDual
      (PositiveContinuousLinearMap.ofClass (counitStarAlgHom A) : A →L[ℂ] ℂ) := rfl

@[simp, grind =]
theorem counitState_apply (a : A) : counitState A a = Coalgebra.counit (R := ℂ) a := rfl

theorem toLinearMap_counitState :
    (WeakDual.toStrongDual (counitState A) : A →ₗ[ℂ] ℂ) = Coalgebra.counit (R := ℂ) :=
  LinearMap.ext counitState_apply

/-- The counit functional `counitState A` belongs to the state space $S(A)$. -/
theorem counitState_mem_stateSpace : counitState A ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ ?_, by simp⟩
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [counitState_apply, ← counitStarAlgHom_apply, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- The counit functional `counitState A` is positive. -/
theorem isPositive_counitState : (counitState A).IsPositive :=
  WeakDual.isPositive_of_mem_stateSpace counitState_mem_stateSpace

end Counit

/-! ### 2. Markov Slice Operators and Complete Positivity -/

section MarkovSlice
variable {A : Type*} [CStarHopfAlgebra A]

/-- The **Markov slice** $T_\nu = (\nu \otimes \mathrm{id}_A) \circ \Delta \colon A \to A$. -/
@[expose] def markovSlice (ν : WeakDual ℂ A) : A →ₗ[ℂ] A :=
  TensorProduct.lid ℂ A ∘ₗ
    (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A ∘ₗ Coalgebra.comul (R := ℂ)
/-- Definitional unfolding of `CStarHopfAlgebra.markovSlice`. -/
theorem markovSlice_def (ν : WeakDual ℂ A) :
    markovSlice ν = TensorProduct.lid ℂ A ∘ₗ
      (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A ∘ₗ Coalgebra.comul (R := ℂ) := rfl
theorem markovSlice_apply_eq_lid (ν : WeakDual ℂ A) (a : A) :
    markovSlice ν a = TensorProduct.lid ℂ A ((WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A
      (Coalgebra.comul (R := ℂ) a)) := rfl

/-- Evaluation of `CStarHopfAlgebra.markovSlice` in any finite coproduct representation. -/
theorem markovSlice_apply_repr (ν : WeakDual ℂ A) {a : A} {ι : Type*}
    (r : Coalgebra.Repr ℂ a ι) : markovSlice ν a = ∑ i ∈ r.index, ν (r.left i) • r.right i := by
  simp [markovSlice_apply_eq_lid, ← r.eq, map_sum]

@[simp, grind =]
theorem markovSlice_one (ν : WeakDual ℂ A) : markovSlice ν 1 = ν 1 • (1 : A) := by
  rw [markovSlice_apply_eq_lid, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]; rfl

@[simp, grind =]
theorem counit_markovSlice (ν : WeakDual ℂ A) (a : A) :
    Coalgebra.counit (R := ℂ) (markovSlice ν a) = ν a := by
  let r := ℛ ℂ a
  rw [markovSlice_apply_repr ν r, map_sum]
  conv_rhs => rw [← sum_counit_right_smul r, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]

@[simp, grind =]
theorem markovSlice_zero : markovSlice (0 : WeakDual ℂ A) = 0 := by
  ext a; simp [markovSlice_apply_repr _ (ℛ ℂ a), weakDual_zero_apply]
theorem markovSlice_add (μ ν : WeakDual ℂ A) :
    markovSlice (μ + ν) = markovSlice μ + markovSlice ν := by
  ext a
  simp [markovSlice_apply_repr _ (ℛ ℂ a), weakDual_add_apply, add_smul, Finset.sum_add_distrib]
theorem markovSlice_smul (c : ℂ) (ν : WeakDual ℂ A) :
    markovSlice (c • ν) = c • markovSlice ν := by
  ext a; simp [markovSlice_apply_repr _ (ℛ ℂ a), Finset.smul_sum, smul_smul]

/-- Every left-invariant integral $\varphi$ satisfies $\varphi(T_\nu(a)) = \nu(1) \varphi(a)$. -/
theorem apply_markovSlice_of_isLeftInvariantIntegral (ν : WeakDual ℂ A)
    {φ : A →ₗ[ℂ] ℂ} (hφ : φ.IsLeftInvariantIntegral) (a : A) :
    φ (markovSlice ν a) = ν 1 * φ a := by
  let r := ℛ ℂ a
  have h1 := congrArg ν (hφ.sum_smul r)
  simp only [map_sum, map_smul, smul_eq_mul] at h1
  rw [markovSlice_apply_repr ν r, map_sum, mul_comm, ← h1]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma rTensor_lid_one_tmul_mul_comul_mul_one_tmul (ν : WeakDual ℂ A) (x b c : A) :
    TensorProduct.lid ℂ A ((WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A
      ((1 ⊗ₜ[ℂ] b) * Coalgebra.comul (R := ℂ) x * (1 ⊗ₜ[ℂ] c))) = b * markovSlice ν x * c := by
  let rx := ℛ ℂ x
  rw [markovSlice_apply_repr ν rx, ← rx.eq]
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, mul_smul_comm,
    smul_mul_assoc, mul_assoc]; rfl

section StarOrdered

variable [PartialOrder A] [StarOrderedRing A]

@[simp, grind =]
theorem markovSlice_counitState : markovSlice (counitState A) = LinearMap.id := by
  ext a; simpa [markovSlice_apply_repr _ (ℛ ℂ a)] using Coalgebra.sum_counit_smul (ℛ ℂ a)

/-- Unitality $T_\nu(1_A) = 1_A$ of `markovSlice ν` for any state $\nu \in S(A)$. -/
theorem markovSlice_one_of_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    markovSlice ν 1 = 1 := by
  rw [markovSlice_one, TauCeti.map_one_of_mem_stateSpace hν, one_smul]

/-- For any state $\nu \in S(A)$, `markovSlice ν` preserves every Woronowicz Haar state on $A$. -/
theorem apply_markovSlice_of_isHaarState {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    {φ : TauCeti.StarPositiveFunctional A} (hφ : φ.IsHaarState) (a : A) :
    φ (markovSlice ν a) = φ a := by
  simpa [TauCeti.map_one_of_mem_stateSpace hν] using
    apply_markovSlice_of_isLeftInvariantIntegral ν hφ.isLeftInvariantIntegral a

/-- Slicing $u^* u \in A \otimes_{\mathbb{C}} A$ against a positive functional on the left leg
yields a nonnegative element of $A$. -/
private lemma rTensor_lid_star_mul_self_nonneg {ν : WeakDual ℂ A} (hν : ν.IsPositive)
    (u : A ⊗[ℂ] A) :
    0 ≤ TensorProduct.lid ℂ A ((WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A (star u * u)) := by
  classical
  let φ : TauCeti.StarPositiveFunctional A :=
    ⟨(WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ), fun a ↦ hν _ (star_mul_self_nonneg a)⟩
  obtain ⟨ι, ⟨B⟩⟩ : ∃ ι : Type _, Nonempty (Module.Basis ι ℂ A) :=
    ⟨Module.Free.ChooseBasisIndex ℂ A, ⟨Module.Free.chooseBasis ℂ A⟩⟩
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right B u
  have hu : ∑ i ∈ c.support, c i ⊗ₜ[ℂ] B i = u := hc
  let V : Submodule ℂ φ.GNS := Submodule.span ℂ (c.support.image fun i ↦ φ.classMap (c i))
  have _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  obtain ⟨m, ⟨bV⟩⟩ : ∃ m : ℕ, Nonempty (OrthonormalBasis (Fin m) ℂ V) :=
    ⟨Module.finrank ℂ V, ⟨stdOrthonormalBasis ℂ V⟩⟩
  let v : ι → V := fun i ↦
    if hi : i ∈ c.support then
      ⟨φ.classMap (c i), Submodule.subset_span (Finset.mem_image_of_mem _ hi)⟩
    else 0
  have hinner : ∀ i ∈ c.support, ∀ j ∈ c.support,
      (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ) (star (c i) * c j) =
        ∑ l : Fin m, star (bV.repr (v i) l) * bV.repr (v j) l := by
    intro i hi j hj
    have hvi : (v i : φ.GNS) = φ.classMap (c i) := by dsimp only [v]; split_ifs; rfl
    have hvj : (v j : φ.GNS) = φ.classMap (c j) := by dsimp only [v]; split_ifs; rfl
    calc
      (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ) (star (c i) * c j)
        = φ (star (c i) * c j) := rfl
      _ = ⟪v i, v j⟫_ℂ := by rw [← φ.inner_classMap, ← hvi, ← hvj]; rfl
      _ = ⟪∑ l : Fin m, bV.repr (v i) l • bV l, ∑ r : Fin m, bV.repr (v j) r • bV r⟫_ℂ := by
            conv_lhs => rw [← bV.sum_repr (v i), ← bV.sum_repr (v j)]
      _ = ∑ l : Fin m, star (bV.repr (v i) l) * bV.repr (v j) l := by
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, bV.inner_eq_ite,
              mul_ite, mul_one, mul_zero, Complex.star_def, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let z : Fin m → A := fun l ↦ ∑ i ∈ c.support, bV.repr (v i) l • B i
  have hsum_eq :
      TensorProduct.lid ℂ A ((WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A (star u * u)) =
        ∑ l : Fin m, star (z l) * z l := by
    rw [← hu, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    calc
      ∑ i ∈ c.support, ∑ j ∈ c.support,
          (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ) (star (c i) * c j) • (star (B i) * B j)
        = ∑ i ∈ c.support, ∑ l : Fin m, ∑ j ∈ c.support,
            (star (bV.repr (v i) l) * bV.repr (v j) l) • (star (B i) * B j) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.sum_congr rfl fun j hj ↦ by
            rw [hinner i hi j hj, Finset.sum_smul]).trans Finset.sum_comm
      _ = ∑ l : Fin m, ∑ i ∈ c.support, ∑ j ∈ c.support,
            (star (bV.repr (v i) l) * bV.repr (v j) l) • (star (B i) * B j) := Finset.sum_comm
      _ = ∑ l : Fin m, star (z l) * z l := Finset.sum_congr rfl fun l _ ↦ by
          dsimp only [z]; rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [star_smul, smul_mul_smul_comm]
  rw [hsum_eq]
  exact Finset.sum_nonneg fun l _ ↦ star_mul_self_nonneg (z l)

/-- Complete positivity of `markovSlice ν` on matrix $C^*$-algebras for any positive functional
$\nu$. -/
theorem markovSlice_cstarMatrix_nonneg {ν : WeakDual ℂ A} (hν : ν.IsPositive)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    0 ≤ M.map (markovSlice ν) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro d
  have hentry (i j : Fin k) :
      ((star R * R).map (markovSlice ν)) i j =
        ∑ p : Fin k, markovSlice ν (star (R p i) * R p j) := by
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum]
  have hswap :
      (∑ i : Fin k, ∑ j : Fin k, star (d i) * ((star R * R).map (markovSlice ν)) i j * d j) =
        ∑ p : Fin k, ∑ i : Fin k, ∑ j : Fin k,
          star (d i) * markovSlice ν (star (R p i) * R p j) * d j := by
    simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  let u : A ⊗[ℂ] A := ∑ j : Fin k, Coalgebra.comul (R := ℂ) (R p j) * (1 ⊗ₜ[ℂ] d j)
  have hquad :
      (∑ i : Fin k, ∑ j : Fin k, star (d i) * markovSlice ν (star (R p i) * R p j) * d j) =
        TensorProduct.lid ℂ A ((WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).rTensor A (star u * u)) := by
    have hterm (i j : Fin k) :
        star (Coalgebra.comul (R := ℂ) (R p i) * (1 ⊗ₜ[ℂ] d i)) *
            (Coalgebra.comul (R := ℂ) (R p j) * (1 ⊗ₜ[ℂ] d j)) =
          (1 ⊗ₜ[ℂ] star (d i)) *
            Coalgebra.comul (R := ℂ) (star (R p i) * R p j) * (1 ⊗ₜ[ℂ] d j) := by
      rw [star_mul, TensorProduct.star_tmul, star_one, ← TauCeti.StarCoalgebra.comul_star,
        mul_assoc, ← mul_assoc (Coalgebra.comul (R := ℂ) (star (R p i))),
        ← Bialgebra.comul_mul, mul_assoc]
    dsimp only [u]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, hterm, map_sum, rTensor_lid_one_tmul_mul_comul_mul_one_tmul]
  rw [hquad]
  exact rTensor_lid_star_mul_self_nonneg hν u

/-- Positivity preservation of `markovSlice ν` for any positive functional $\nu$. -/
theorem markovSlice_map_nonneg {ν : WeakDual ℂ A} (hν : ν.IsPositive) {a : A} (ha : 0 ≤ a) :
    0 ≤ markovSlice ν a :=
  (markovSlice ν).map_nonneg_of_cstarMatrix_fin_two (markovSlice_cstarMatrix_nonneg hν 2) ha

/-- Adjoint preservation $T_\nu(a^*) = T_\nu(a)^*$ for any positive functional $\nu$. -/
theorem markovSlice_star {ν : WeakDual ℂ A} (hν : ν.IsPositive) (a : A) :
    markovSlice ν (star a) = star (markovSlice ν a) :=
  (markovSlice ν).map_star_of_cstarMatrix_fin_two (markovSlice_cstarMatrix_nonneg hν 2) a

/-- Bundled `CompletelyPositiveMap` ($A \to_{\mathrm{CP}} A$) associated with $\nu \in S(A)$. -/
@[expose] def markovSliceCP (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) : A →CP A :=
  CompletelyPositiveMap.mk (markovSlice ν)
    (markovSlice_cstarMatrix_nonneg (WeakDual.isPositive_of_mem_stateSpace hν))

/-- Definitional unfolding of `CStarHopfAlgebra.markovSliceCP`. -/
theorem markovSliceCP_def (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) :
    markovSliceCP ν hν = CompletelyPositiveMap.mk (markovSlice ν)
      (markovSlice_cstarMatrix_nonneg (WeakDual.isPositive_of_mem_stateSpace hν)) := rfl
@[simp, grind =]
theorem markovSliceCP_toLinearMap (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) :
    (markovSliceCP ν hν).toLinearMap = markovSlice ν := rfl
@[simp, grind =]
theorem markovSliceCP_apply (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) (a : A) :
    markovSliceCP ν hν a = markovSlice ν a := rfl
theorem markovSliceCP_one (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) :
    markovSliceCP ν hν 1 = 1 := markovSlice_one_of_mem_stateSpace hν

/-- **Kadison--Schwarz inequality** for `markovSlice ν` ($\nu \in S(A)$):
$T_\nu(a)^* T_\nu(a) \le T_\nu(a^* a)$. -/
theorem star_markovSlice_mul_markovSlice_le {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (a : A) :
    star (markovSlice ν a) * markovSlice ν a ≤ markovSlice ν (star a * a) :=
  (markovSliceCP ν hν).star_map_mul_map_le (markovSliceCP_one ν hν) a

/-- Contractivity $\|T_\nu(a)\| \le \|a\|$ of `markovSlice ν` for any state $\nu \in S(A)$. -/
theorem norm_markovSlice_le {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (a : A) :
    ‖markovSlice ν a‖ ≤ ‖a‖ := by
  let φp : A →ₚ[ℂ] A := (markovSlice ν).toPositiveLinearMapOfFinTwo
    (markovSlice_cstarMatrix_nonneg (WeakDual.isPositive_of_mem_stateSpace hν) 2)
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (star_markovSlice_mul_markovSlice_le hν a) (star_mul_self_nonneg _)
  have h1 : ‖φp 1‖ = 1 := by
    rw [LinearMap.toPositiveLinearMapOfFinTwo_apply, markovSlice_one_of_mem_stateSpace hν, norm_one]
  have hpos_le : ‖markovSlice ν (star a * a)‖ ≤ ‖a‖ ^ 2 := by
    have h0 := φp.norm_apply_le_of_nonneg (star a * a) (star_mul_self_nonneg a)
    rwa [LinearMap.toPositiveLinearMapOfFinTwo_apply, h1, one_mul, CStarRing.norm_star_mul_self,
      ← sq] at h0
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [sq, ← CStarRing.norm_star_mul_self]; exact hle.trans hpos_le)

/-- On finite-dimensional $A$, `markovSlice ν` has norm $1$ for any state $\nu \in S(A)$. -/
theorem norm_toContinuousLinearMap_markovSlice [FiniteDimensional ℂ A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ‖(markovSlice ν).toContinuousLinearMap‖ = 1 :=
  le_antisymm ((markovSlice ν).toContinuousLinearMap.opNorm_le_bound zero_le_one
    fun a ↦ by simpa using norm_markovSlice_le hν a)
    (by simpa [markovSlice_one_of_mem_stateSpace hν] using
      (markovSlice ν).toContinuousLinearMap.le_opNorm (1 : A))
end StarOrdered
end MarkovSlice
end CStarHopfAlgebra

/-! ### 3. Functional Convolution and Antipode Pullback in Finite Dimension -/

namespace WeakDual
section ConvAndAntipode
variable {A : Type*} [CStarHopfAlgebra A] [FiniteDimensional ℂ A]

/-- The **convolution product** $\mu \star \nu = (\mu \otimes \nu) \circ \Delta$ on
$\mathrm{WeakDual}\ \mathbb{C}\ A$. -/
@[expose] def conv (μ ν : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    (((toConv (toStrongDual μ : A →ₗ[ℂ] ℂ) * toConv (toStrongDual ν : A →ₗ[ℂ] ℂ)).ofConv)
      |>.toContinuousLinearMap)
/-- Definitional unfolding of `WeakDual.conv`. -/
theorem conv_def (μ ν : WeakDual ℂ A) :
    μ.conv ν = StrongDual.toWeakDual
      (((toConv (toStrongDual μ : A →ₗ[ℂ] ℂ) * toConv (toStrongDual ν : A →ₗ[ℂ] ℂ)).ofConv)
        |>.toContinuousLinearMap) := rfl

theorem toLinearMap_conv (μ ν : WeakDual ℂ A) :
    (toStrongDual (μ.conv ν) : A →ₗ[ℂ] ℂ) =
      (toConv (toStrongDual μ : A →ₗ[ℂ] ℂ) * toConv (toStrongDual ν : A →ₗ[ℂ] ℂ)).ofConv :=
  LinearMap.ext fun _ ↦ rfl

/-- Evaluation of `WeakDual.conv` in any finite coproduct representation:
$(\mu \star \nu)(a) = \sum_i \mu(a_{(1),i}) \nu(a_{(2),i})$. -/
theorem conv_apply_repr (μ ν : WeakDual ℂ A) {a : A} {ι : Type*} (r : Coalgebra.Repr ℂ a ι) :
    μ.conv ν a = ∑ i ∈ r.index, μ (r.left i) * ν (r.right i) :=
  r.convMul_apply (toConv (toStrongDual μ : A →ₗ[ℂ] ℂ)) (toConv (toStrongDual ν : A →ₗ[ℂ] ℂ))

/-- Slice evaluation identity $(\mu \star \nu)(a) = \nu(T_\mu(a))$. -/
theorem conv_apply_eq_markovSlice (μ ν : WeakDual ℂ A) (a : A) :
    μ.conv ν a = ν (CStarHopfAlgebra.markovSlice μ a) := by
  let r := ℛ ℂ a
  rw [conv_apply_repr μ ν r, CStarHopfAlgebra.markovSlice_apply_repr μ r, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

@[simp, grind =]
theorem conv_one (μ ν : WeakDual ℂ A) : μ.conv ν 1 = μ 1 * ν 1 := by
  rw [conv_apply_eq_markovSlice, CStarHopfAlgebra.markovSlice_one, map_smul, smul_eq_mul]

/-- Associativity $(\mu \star \nu) \star \rho = \mu \star (\nu \star \rho)$ of functional
convolution. -/
theorem conv_assoc (μ ν ρ : WeakDual ℂ A) : (μ.conv ν).conv ρ = μ.conv (ν.conv ρ) :=
  DFunLike.ext _ _ fun a ↦ by
    change (toStrongDual ((μ.conv ν).conv ρ) : A →ₗ[ℂ] ℂ) a =
      (toStrongDual (μ.conv (ν.conv ρ)) : A →ₗ[ℂ] ℂ) a
    rw [toLinearMap_conv, toLinearMap_conv, toLinearMap_conv, toLinearMap_conv,
      toConv_ofConv, toConv_ofConv, mul_assoc]

@[simp, grind =]
theorem zero_conv (ν : WeakDual ℂ A) : (0 : WeakDual ℂ A).conv ν = 0 :=
  DFunLike.ext _ _ fun a ↦ by
    rw [conv_apply_repr _ _ (ℛ ℂ a)]; exact Finset.sum_eq_zero fun _ _ ↦ zero_mul _
@[simp, grind =]
theorem conv_zero (μ : WeakDual ℂ A) : μ.conv 0 = 0 :=
  DFunLike.ext _ _ fun a ↦ by
    rw [conv_apply_repr _ _ (ℛ ℂ a)]; exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
theorem add_conv (μ₁ μ₂ ν : WeakDual ℂ A) : (μ₁ + μ₂).conv ν = μ₁.conv ν + μ₂.conv ν :=
  DFunLike.ext _ _ fun a ↦ by
    change (μ₁ + μ₂).conv ν a = μ₁.conv ν a + μ₂.conv ν a
    simp only [conv_apply_repr _ _ (ℛ ℂ a), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
theorem conv_add (μ ν₁ ν₂ : WeakDual ℂ A) : μ.conv (ν₁ + ν₂) = μ.conv ν₁ + μ.conv ν₂ :=
  DFunLike.ext _ _ fun a ↦ by
    change μ.conv (ν₁ + ν₂) a = μ.conv ν₁ a + μ.conv ν₂ a
    simp only [conv_apply_repr _ _ (ℛ ℂ a), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
theorem smul_conv (c : ℂ) (μ ν : WeakDual ℂ A) : (c • μ).conv ν = c • (μ.conv ν) :=
  DFunLike.ext _ _ fun a ↦ by
    change (c • μ).conv ν a = c * (μ.conv ν a)
    simp only [conv_apply_repr _ _ (ℛ ℂ a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
theorem conv_smul (c : ℂ) (μ ν : WeakDual ℂ A) : μ.conv (c • ν) = c • (μ.conv ν) :=
  DFunLike.ext _ _ fun a ↦ by
    change μ.conv (c • ν) a = c * (μ.conv ν a)
    simp only [conv_apply_repr _ _ (ℛ ℂ a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x :=
        funext fun x ↦ Finset.sum_insert hi
      rw [hfn]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint weak-$*$ continuity of functional convolution on $\mathrm{WeakDual}\ \mathbb{C}\ A$. -/
theorem continuous_conv : Continuous (fun p : WeakDual ℂ A × WeakDual ℂ A ↦ p.1.conv p.2) := by
  refine WeakDual.continuous_of_continuous_eval fun a ↦ ?_
  let r := ℛ ℂ a
  rw [show (fun p : WeakDual ℂ A × WeakDual ℂ A ↦ p.1.conv p.2 a) =
    fun p ↦ ∑ i ∈ r.index, p.1 (r.left i) * p.2 (r.right i) from
      funext fun p ↦ conv_apply_repr p.1 p.2 r]
  exact continuous_sum_aux r.index _ fun i _ ↦
    (WeakDual.continuous_eval continuous_fst (r.left i)).mul
      (WeakDual.continuous_eval continuous_snd (r.right i))

/-- Contravariant slice representation $T_{\mu \star \nu} = T_\nu \circ T_\mu$. -/
theorem _root_.CStarHopfAlgebra.markovSlice_conv (μ ν : WeakDual ℂ A) :
    CStarHopfAlgebra.markovSlice (μ.conv ν) =
      (CStarHopfAlgebra.markovSlice ν).comp (CStarHopfAlgebra.markovSlice μ) := by
  ext a
  let ra := ℛ ℂ a
  let rl := fun i ↦ ℛ ℂ (ra.left i)
  let rr := fun i ↦ ℛ ℂ (ra.right i)
  let fμ : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual μ : A →ₗ[ℂ] ℂ)
  let fν : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ)
  let P : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] A :=
    TensorProduct.lid ℂ A ∘ₗ fμ.rTensor A ∘ₗ (TensorProduct.lid ℂ A ∘ₗ fν.rTensor A).lTensor A
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq ra rl rr)
  have hP (x y z : A) : P (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = (μ x * ν y) • z := by
    change TensorProduct.lid ℂ A (fμ.rTensor A (x ⊗ₜ[ℂ] (ν y • z))) = (μ x * ν y) • z
    rw [TensorProduct.tmul_smul, map_smul, map_smul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul]
    change ν y • (μ x • z) = (μ x * ν y) • z
    rw [smul_smul, mul_comm]
  simp only [map_sum, hP] at hc
  have hlhs :
      (∑ x ∈ ra.index, ∑ y ∈ (rl x).index, (μ ((rl x).left y) * ν ((rl x).right y)) • ra.right x) =
        CStarHopfAlgebra.markovSlice (μ.conv ν) a := by
    rw [CStarHopfAlgebra.markovSlice_apply_repr (μ.conv ν) ra]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [conv_apply_repr μ ν (rl i), Finset.sum_smul]
  have hrhs :
      (∑ x ∈ ra.index, ∑ y ∈ (rr x).index, (μ (ra.left x) * ν ((rr x).left y)) • (rr x).right y) =
        CStarHopfAlgebra.markovSlice ν (CStarHopfAlgebra.markovSlice μ a) := by
    rw [CStarHopfAlgebra.markovSlice_apply_repr μ ra, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, CStarHopfAlgebra.markovSlice_apply_repr ν (rr i), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
  exact hlhs.symm.trans (hc.trans hrhs)

/-- The **antipode pullback** $\nu \circ S \in \mathrm{WeakDual}\ \mathbb{C}\ A$. -/
@[expose] def antipodePullback (ν : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    (((toStrongDual ν : A →ₗ[ℂ] ℂ).comp (HopfAlgebra.antipode ℂ)).toContinuousLinearMap)
/-- Definitional unfolding of `WeakDual.antipodePullback`. -/
theorem antipodePullback_def (ν : WeakDual ℂ A) :
    ν.antipodePullback = StrongDual.toWeakDual
      (((toStrongDual ν : A →ₗ[ℂ] ℂ).comp (HopfAlgebra.antipode ℂ)).toContinuousLinearMap) := rfl
@[simp, grind =]
theorem antipodePullback_apply (ν : WeakDual ℂ A) (a : A) :
    ν.antipodePullback a = ν (HopfAlgebra.antipode ℂ a) := rfl
theorem toLinearMap_antipodePullback (ν : WeakDual ℂ A) :
    (toStrongDual ν.antipodePullback : A →ₗ[ℂ] ℂ) =
      (toStrongDual ν : A →ₗ[ℂ] ℂ).comp (HopfAlgebra.antipode ℂ) := rfl
theorem antipodePullback_one (ν : WeakDual ℂ A) : ν.antipodePullback 1 = ν 1 := by
  simp [antipodePullback_apply]
@[simp, grind =]
theorem antipodePullback_zero : (0 : WeakDual ℂ A).antipodePullback = 0 :=
  DFunLike.ext _ _ fun _ ↦ rfl
theorem antipodePullback_add (μ ν : WeakDual ℂ A) :
    (μ + ν).antipodePullback = μ.antipodePullback + ν.antipodePullback :=
  DFunLike.ext _ _ fun _ ↦ rfl
theorem antipodePullback_smul (c : ℂ) (ν : WeakDual ℂ A) :
    (c • ν).antipodePullback = c • ν.antipodePullback :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Antipode pullback reverses convolution order:
$(\mu \star \nu) \circ S = (\nu \circ S) \star (\mu \circ S)$. -/
theorem conv_antipodePullback (μ ν : WeakDual ℂ A) :
    (μ.conv ν).antipodePullback = ν.antipodePullback.conv μ.antipodePullback :=
  DFunLike.ext _ _ fun a ↦ by
    let r := ℛ ℂ a
    have hS : Coalgebra.comul (R := ℂ) (HopfAlgebra.antipode ℂ a) =
        ∑ i ∈ r.index, HopfAlgebra.antipode ℂ (r.right i) ⊗ₜ[ℂ]
          HopfAlgebra.antipode ℂ (r.left i) := by
      rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← r.eq, map_sum]; simp
    let rS : Coalgebra.Repr ℂ (HopfAlgebra.antipode ℂ a) _ :=
      ⟨r.index, fun i ↦ HopfAlgebra.antipode ℂ (r.right i),
        fun i ↦ HopfAlgebra.antipode ℂ (r.left i), hS.symm⟩
    rw [antipodePullback_apply, conv_apply_repr μ ν rS, conv_apply_repr _ _ r]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section StarOrdered
variable [PartialOrder A] [StarOrderedRing A]

/-- Left identity law $\varepsilon \star \nu = \nu$ for functional convolution. -/
@[simp, grind =]
theorem counitState_conv (ν : WeakDual ℂ A) : (CStarHopfAlgebra.counitState A).conv ν = ν :=
  DFunLike.ext _ _ fun a ↦ by
    rw [conv_apply_eq_markovSlice, CStarHopfAlgebra.markovSlice_counitState, LinearMap.id_apply]

/-- Right identity law $\mu \star \varepsilon = \mu$ for functional convolution. -/
@[simp, grind =]
theorem conv_counitState (μ : WeakDual ℂ A) : μ.conv (CStarHopfAlgebra.counitState A) = μ :=
  DFunLike.ext _ _ fun a ↦ by
    rw [conv_apply_eq_markovSlice, CStarHopfAlgebra.counitState_apply,
      CStarHopfAlgebra.counit_markovSlice]

@[simp, grind =]
theorem counitState_antipodePullback :
    (CStarHopfAlgebra.counitState A).antipodePullback = CStarHopfAlgebra.counitState A :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Convolution of two positive functionals is positive. -/
theorem IsPositive.conv {μ ν : WeakDual ℂ A} (hμ : μ.IsPositive) (hν : ν.IsPositive) :
    (μ.conv ν).IsPositive :=
  fun _ ha ↦ conv_apply_eq_markovSlice μ ν _ ▸ hν _ (CStarHopfAlgebra.markovSlice_map_nonneg hμ ha)

/-- The state space $S(A)$ is closed under convolution. -/
theorem conv_mem_stateSpace {μ ν : WeakDual ℂ A}
    (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A) :
    μ.conv ν ∈ TauCeti.stateSpace A :=
  TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨(isPositive_of_mem_stateSpace hμ).conv (isPositive_of_mem_stateSpace hν),
      by rw [conv_one, TauCeti.map_one_of_mem_stateSpace hμ, TauCeti.map_one_of_mem_stateSpace hν,
        mul_one]⟩

/-- Iterated convolution powers $\omega^{\star k}$ of a weak-$*$ functional on $A$. -/
@[expose] def convPow (ω : WeakDual ℂ A) : ℕ → WeakDual ℂ A
  | 0 => CStarHopfAlgebra.counitState A
  | k + 1 => ω.conv (convPow ω k)

@[simp, grind =]
theorem convPow_zero (ω : WeakDual ℂ A) : ω.convPow 0 = CStarHopfAlgebra.counitState A := rfl
@[simp, grind =]
theorem convPow_succ (ω : WeakDual ℂ A) (k : ℕ) : ω.convPow (k + 1) = ω.conv (ω.convPow k) := rfl
theorem convPow_one (ω : WeakDual ℂ A) : ω.convPow 1 = ω := by
  rw [convPow_succ, convPow_zero, conv_counitState]
theorem conv_convPow_comm (ω : WeakDual ℂ A) (k : ℕ) :
    (ω.convPow k).conv ω = ω.conv (ω.convPow k) := by
  induction k with
  | zero => rw [convPow_zero, counitState_conv, conv_counitState]
  | succ _ ih => rw [convPow_succ, conv_assoc, ih]

/-- Every convolution power $\omega^{\star k}$ of a state $\omega \in S(A)$ belongs to $S(A)$. -/
theorem convPow_mem_stateSpace {ω : WeakDual ℂ A} (hω : ω ∈ TauCeti.stateSpace A) (k : ℕ) :
    ω.convPow k ∈ TauCeti.stateSpace A := by
  induction k with
  | zero => exact CStarHopfAlgebra.counitState_mem_stateSpace
  | succ _ ih => exact conv_mem_stateSpace hω ih

/-- Iterated slice identity $T_{\omega^{\star k}} = (T_\omega)^k$. -/
theorem _root_.CStarHopfAlgebra.markovSlice_convPow (ω : WeakDual ℂ A) (k : ℕ) :
    CStarHopfAlgebra.markovSlice (ω.convPow k) = (CStarHopfAlgebra.markovSlice ω) ^ k := by
  induction k with
  | zero => exact CStarHopfAlgebra.markovSlice_counitState
  | succ _ ih =>
      rw [convPow_succ, CStarHopfAlgebra.markovSlice_conv, ih, pow_succ, Module.End.mul_eq_comp]
end StarOrdered
end ConvAndAntipode
end WeakDual

/-! ### 4. Van Daele Haar State Existence, Faithfulness, Haar Projection, and Kac Traciality -/

namespace CStarHopfAlgebra
section FiniteSpectrum
variable {A : Type*} [CStarHopfAlgebra A] [FiniteDimensional ℂ A]
private lemma finite_spectrum_real (x : A) : (spectrum ℝ x).Finite := by
  have hspec : spectrum ℂ x = spectrum ℂ (Algebra.lmul ℂ A x) := by
    ext z; rw [spectrum.mem_iff, spectrum.mem_iff, ← (Algebra.lmul ℂ A).commutes z, ← map_sub,
      Algebra.lmul_isUnit_iff]
  have hfinC : (spectrum ℂ x).Finite := hspec ▸ Module.End.finite_spectrum (Algebra.lmul ℂ A x)
  exact (hfinC.preimage (algebraMap ℝ ℂ).injective.injOn).subset fun r hr ↦
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := x)).mpr hr
end FiniteSpectrum

section VanDaele
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma exists_orthonormal_basis_of_isFaithful {ω : WeakDual ℂ A}
    (hω : ω.IsPositive) (hfaith : ω.IsFaithful) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ A),
      ∀ i j : Fin n, ω (star (b i) * b j) = if i = j then 1 else 0 := by
  let φ : TauCeti.StarPositiveFunctional A :=
    ⟨(WeakDual.toStrongDual ω : A →ₗ[ℂ] ℂ), fun a ↦ hω _ (star_mul_self_nonneg a)⟩
  have hnull : φ.nullSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]; exact fun a ha ↦ WeakDual.isFaithful_iff.mp hfaith a
      ((φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero a).mp ha)
  let e : A ≃ₗ[ℂ] φ.GNS :=
    LinearEquiv.ofBijective φ.classMap ⟨φ.classMap_injective_iff.mpr hnull, φ.classMap_surjective⟩
  have _ : FiniteDimensional ℂ φ.GNS := Module.Finite.equiv e
  obtain ⟨n, ⟨bG⟩⟩ : ∃ n : ℕ, Nonempty (OrthonormalBasis (Fin n) ℂ φ.GNS) :=
    ⟨Module.finrank ℂ φ.GNS, ⟨stdOrthonormalBasis ℂ φ.GNS⟩⟩
  refine ⟨n, bG.toBasis.map e.symm, fun i j ↦ ?_⟩
  change φ (star (e.symm (bG i)) * e.symm (bG j)) = if i = j then 1 else 0
  have hi : φ.classMap (e.symm (bG i)) = bG i := e.apply_symm_apply (bG i)
  have hj : φ.classMap (e.symm (bG j)) = bG j := e.apply_symm_apply (bG j)
  rw [← φ.inner_classMap, hi, hj, bG.inner_eq_ite]

private lemma eq_zero_of_faithful_tensor_square {ω : WeakDual ℂ A}
    (hω : ω.IsPositive) (hfaith : ω.IsFaithful) {u : A ⊗[ℂ] A}
    (hu0 : ω (TensorProduct.lid ℂ A
      ((WeakDual.toStrongDual ω : A →ₗ[ℂ] ℂ).rTensor A (star u * u))) = 0) :
    u = 0 := by
  obtain ⟨n, b, hb_orth⟩ := exists_orthonormal_basis_of_isFaithful hω hfaith
  let B := b.tensorProduct b
  have hu_repr : u = ∑ p : Fin n × Fin n, B.repr u p • (b p.1 ⊗ₜ[ℂ] b p.2) :=
    (B.sum_repr u).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ by rw [Module.Basis.tensorProduct_apply])
  have hinner_prod (p q : Fin n × Fin n) :
      ω (star (b p.1) * b q.1) * ω (star (b p.2) * b q.2) = if p = q then 1 else 0 := by
    rw [hb_orth p.1 q.1, hb_orth p.2 q.2]
    rcases p with ⟨i₁, i₂⟩; rcases q with ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  let fω : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual ω : A →ₗ[ℂ] ℂ)
  have hval :
      fω (TensorProduct.lid ℂ A (fω.rTensor A (star u * u))) =
        ∑ p : Fin n × Fin n, ((‖B.repr u p‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hu_repr]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_smul, TensorProduct.star_tmul, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, map_sum, map_smul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, map_smul, smul_eq_mul]
    calc
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          (star (B.repr u p) * B.repr u q) * (fω (star (b p.1) * b q.1) * fω (star (b p.2) * b q.2))
        = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
            (star (B.repr u p) * B.repr u q) * (if p = q then 1 else 0) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            change _ * (ω (star (b p.1) * b q.1) * ω (star (b p.2) * b q.2)) = _
            rw [hinner_prod p q]
      _ = ∑ p : Fin n × Fin n, ((‖B.repr u p‖ ^ 2 : ℝ) : ℂ) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Complex.star_def, Complex.conj_mul']
          exact Finset.sum_congr rfl fun p _ ↦ (Complex.ofReal_pow ‖B.repr u p‖ 2).symm
  have hu0' : fω (TensorProduct.lid ℂ A (fω.rTensor A (star u * u))) = 0 := hu0
  rw [hval] at hu0'
  have hre0 : ∑ p : Fin n × Fin n, ‖B.repr u p‖ ^ 2 = 0 := by
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hu0'
  have hcoeff0 : ∀ p : Fin n × Fin n, B.repr u p = 0 := fun p ↦ by
    have hle : ‖B.repr u p‖ ^ 2 ≤ 0 := hre0 ▸ Finset.single_le_sum
      (fun q _ ↦ sq_nonneg ‖B.repr u q‖) (Finset.mem_univ p)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  rw [hu_repr]; simp [hcoeff0]

private lemma mem_span_one_of_isSelfAdjoint_markovSlice_eq {ω : WeakDual ℂ A}
    (hω : ω ∈ TauCeti.stateSpace A) (hfaith : ω.IsFaithful) {x : A} (hx : IsSelfAdjoint x)
    (hfix : markovSlice ω x = x) : x ∈ Submodule.span ℂ ({1} : Set A) := by
  have hω_pos : ω.IsPositive := WeakDual.isPositive_of_mem_stateSpace hω
  have hfin : (spectrum ℝ x).Finite := finite_spectrum_real x
  have hne : (spectrum ℝ x).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty x hx
  let μ : ℝ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
  have hμ_mem : μ ∈ spectrum ℝ x := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hμ_le : ∀ t ∈ spectrum ℝ x, t ≤ μ := fun t ht ↦
    Finset.le_max' _ t (hfin.mem_toFinset.mpr ht)
  let f : ℝ → ℝ := fun t ↦ if t = μ then 1 else 0
  let p : A := cfc f x
  have hp : IsStarProjection p := TauCeti.isStarProjection_cfc fun t _ ↦ by
    dsimp only [f]; split_ifs <;> simp
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h1_mem : (1 : ℝ) ∈ spectrum ℝ p := by
      dsimp only [p]
      rw [cfc_map_spectrum (f := f) (a := x) hx (hfin.continuousOn f)]
      exact ⟨μ, hμ_mem, by simp [f]⟩
    rw [hp0, spectrum.mem_iff, sub_zero, map_one] at h1_mem
    exact h1_mem isUnit_one
  let g : ℝ → ℝ := fun t ↦ μ - t
  have hg_cfc : cfc g x = algebraMap ℝ A μ - x := by
    rw [cfc_sub (fun _ : ℝ ↦ μ) (fun t : ℝ ↦ t) x continuousOn_const continuousOn_id,
      cfc_const μ x hx, cfc_id' ℝ x hx]
  have hnonneg : 0 ≤ algebraMap ℝ A μ - x :=
    hg_cfc ▸ cfc_nonneg fun t ht ↦ sub_nonneg.mpr (hμ_le t ht)
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnonneg
  have hp_orth : p * (algebraMap ℝ A μ - x) = 0 := by
    rw [← hg_cfc]
    refine (cfc_mul f g x (hfin.continuousOn f) (continuousOn_const.sub continuousOn_id)).symm.trans
      ((cfc_congr fun t _ ↦ ?_).trans (cfc_const_zero ℝ x))
    dsimp only [f, g]; split_ifs with ht <;> simp [ht]
  have halg : algebraMap ℝ A μ = (μ : ℂ) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  have hslice_bb : markovSlice ω (star b * b) = algebraMap ℝ A μ - x := by
    rw [← hb, map_sub, halg, map_smul, markovSlice_one_of_mem_stateSpace hω, hfix]
  let u : A ⊗[ℂ] A := Coalgebra.comul (R := ℂ) b * (1 ⊗ₜ[ℂ] p)
  have hslice_u :
      TensorProduct.lid ℂ A ((WeakDual.toStrongDual ω : A →ₗ[ℂ] ℂ).rTensor A (star u * u)) = 0 := by
    have hmul_u : star u * u =
        (1 ⊗ₜ[ℂ] star p) * Coalgebra.comul (R := ℂ) (star b * b) * (1 ⊗ₜ[ℂ] p) := by
      dsimp only [u]
      rw [star_mul, TensorProduct.star_tmul, star_one, ← TauCeti.StarCoalgebra.comul_star,
        mul_assoc, ← mul_assoc (Coalgebra.comul (R := ℂ) (star b)),
        ← Bialgebra.comul_mul, mul_assoc]
    rw [hmul_u, rTensor_lid_one_tmul_mul_comul_mul_one_tmul, hp.isSelfAdjoint.star_eq,
      hslice_bb, hp_orth, zero_mul]
  have hu0 : u = 0 := eq_zero_of_faithful_tensor_square hω_pos hfaith (by rw [hslice_u, map_zero])
  have hbp0 : b ⊗ₜ[ℂ] p = 0 := (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).injective <| by
    rw [map_zero, TauCeti.HopfAlgebra.comulMulRightEquiv_tmul]; exact hu0
  have hb0 : b = 0 := eq_zero_of_tmul_eq_zero_of_right_ne_zero hbp0 hp_ne
  rw [hb0, star_zero, zero_mul, sub_eq_zero] at hb
  rw [← hb, halg]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))

/-- **Ergodic kernel theorem for faithful states**: on a finite-dimensional complex $C^*$-Hopf
algebra $A$, if $\omega \in S(A)$ is faithful, then
$\ker(T_\omega - \mathrm{id}_A) = \mathbb{C} 1_A$. -/
theorem ker_markovSlice_sub_id_of_isFaithful {ω : WeakDual ℂ A}
    (hω : ω ∈ TauCeti.stateSpace A) (hfaith : ω.IsFaithful) :
    LinearMap.ker (markovSlice ω - LinearMap.id) = Submodule.span ℂ ({1} : Set A) := by
  have hω_pos : ω.IsPositive := WeakDual.isPositive_of_mem_stateSpace hω
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · have hfix : markovSlice ω z = z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
    have hfix_star : markovSlice ω (star z) = star z := by rw [markovSlice_star hω_pos z, hfix]
    let x₁ : A := (2⁻¹ : ℂ) • (z + star z)
    let x₂ : A := (-(2⁻¹ * Complex.I)) • (z - star z)
    have hx₁_sa : IsSelfAdjoint x₁ := by
      rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; norm_num [x₁]
    have hx₂_sa : IsSelfAdjoint x₂ := by
      dsimp only [IsSelfAdjoint, x₂]
      rw [star_smul, star_sub, star_star]
      simp only [Complex.star_def, map_neg, map_mul, map_inv₀, Complex.conj_ofNat,
        Complex.conj_I, mul_neg, neg_neg]
      rw [← neg_sub z (star z), smul_neg, neg_smul]
    have hx₁_mem := mem_span_one_of_isSelfAdjoint_markovSlice_eq hω hfaith hx₁_sa
      (by simp [x₁, map_smul, map_add, hfix, hfix_star])
    have hx₂_mem := mem_span_one_of_isSelfAdjoint_markovSlice_eq hω hfaith hx₂_sa
      (by simp [x₂, map_smul, map_sub, hfix, hfix_star])
    have hz_decomp : z = x₁ + Complex.I • x₂ := by
      simp only [x₁, x₂, smul_smul]
      have hI : Complex.I * -(2⁻¹ * Complex.I) = (2⁻¹ : ℂ) := by
        calc Complex.I * -(2⁻¹ * Complex.I) = -(2⁻¹ * (Complex.I * Complex.I)) := by ring
          _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
      rw [hI, smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num
    rw [hz_decomp]
    exact Submodule.add_mem _ hx₁_mem (Submodule.smul_mem _ _ hx₂_mem)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.sub_apply,
      markovSlice_one_of_mem_stateSpace hω, LinearMap.id_apply, sub_self]

private def cesaroConv (ω : WeakDual ℂ A) (n : ℕ) : WeakDual ℂ A :=
  ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range (n + 1), ω.convPow (k + 1)
private lemma cesaroConv_mem_stateSpace {ω : WeakDual ℂ A} (hω : ω ∈ TauCeti.stateSpace A)
    (n : ℕ) : cesaroConv ω n ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [cesaroConv, weakDual_smul_apply, weakDual_sum_apply]
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hn_pos.le))
      (Finset.sum_nonneg fun k _ ↦
        TauCeti.map_nonneg_of_mem_stateSpace (ω.convPow_mem_stateSpace hω (k + 1)) ha)
  · rw [cesaroConv, weakDual_smul_apply, weakDual_sum_apply]
    have hsum1 : (∑ k ∈ Finset.range (n + 1), ω.convPow (k + 1) 1) = ((n : ℂ) + 1) := by
      calc ∑ k ∈ Finset.range (n + 1), ω.convPow (k + 1) 1
          = ∑ _k ∈ Finset.range (n + 1), (1 : ℂ) := Finset.sum_congr rfl fun k _ ↦
              TauCeti.map_one_of_mem_stateSpace (ω.convPow_mem_stateSpace hω (k + 1))
        _ = ((n : ℂ) + 1) := by simp
    rw [hsum1, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    exact inv_mul_cancel₀ (by exact_mod_cast hn_pos.ne')
private lemma cesaroConv_conv_sub_apply (ω : WeakDual ℂ A) (n : ℕ) (a : A) :
    (cesaroConv ω n).conv ω a - cesaroConv ω n a =
      ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (ω.convPow (n + 2) a - ω.convPow 1 a) := by
  have hlin : ∀ s : Finset ℕ,
      (∑ k ∈ s, ω.convPow (k + 1)).conv ω = ∑ k ∈ s, (ω.convPow (k + 1)).conv ω := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert _ _ hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, WeakDual.add_conv, ih]
  have hsum_conv : (∑ k ∈ Finset.range (n + 1), ω.convPow (k + 1)).conv ω a =
      ∑ k ∈ Finset.range (n + 1), ω.convPow (k + 2) a := by
    rw [hlin, weakDual_sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ω.conv_convPow_comm (k + 1), ← ω.convPow_succ (k + 1)]
  rw [cesaroConv, WeakDual.smul_conv, weakDual_smul_apply, weakDual_smul_apply, hsum_conv,
    weakDual_sum_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k ↦ ω.convPow (k + 1) a) (n + 1)]
private lemma exists_haarState_aux :
    ∃ π ∈ TauCeti.stateSpace A,
      (WeakDual.toStrongDual π : A →ₗ[ℂ] ℂ).IsTwoSidedInvariantIntegral := by
  obtain ⟨ω, hω, hfaith⟩ := CStarAlgebra.exists_isFaithful_mem_stateSpace (A := A)
  have hmap_le : Filter.map (cesaroConv ω) atTop ≤ 𝓟 (TauCeti.stateSpace A) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall (cesaroConv_mem_stateSpace hω))
  obtain ⟨π, hπ_state, hπ_cluster⟩ := TauCeti.isCompact_stateSpace.exists_clusterPt hmap_le
  have hπ_conv_ω : π.conv ω = π := by
    refine weakDual_ext fun a ↦ sub_eq_zero.mp ?_
    obtain ⟨g, hg_def⟩ : ∃ g : WeakDual ℂ A → ℂ, ∀ ρ, g ρ = ρ.conv ω a - ρ a :=
      ⟨fun ρ ↦ ρ.conv ω a - ρ a, fun _ ↦ rfl⟩
    have hg_cont : Continuous g := by
      rw [show g = fun ρ ↦ ρ.conv ω a - ρ a from funext hg_def]
      exact (WeakDual.continuous_eval
        (WeakDual.continuous_conv.comp (continuous_id.prodMk continuous_const)) a).sub
        (WeakDual.continuous_eval continuous_id a)
    have hcl_g : MapClusterPt (g π) atTop (g ∘ cesaroConv ω) :=
      (mapClusterPt_def.mpr hπ_cluster).continuousAt_comp hg_cont.continuousAt
    have htend : Tendsto (g ∘ cesaroConv ω) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ n : ℕ, ‖(g ∘ cesaroConv ω) n‖ ≤ ((n : ℝ) + 1)⁻¹ * (2 * ‖a‖) := fun n ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Function.comp_apply, hg_def, cesaroConv_conv_sub_apply, norm_mul,
          Complex.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        gcongr
        calc ‖ω.convPow (n + 2) a - ω.convPow 1 a‖
            ≤ ‖ω.convPow (n + 2) a‖ + ‖ω.convPow 1 a‖ := norm_sub_le _ _
          _ ≤ ‖a‖ + ‖a‖ := add_le_add
              (TauCeti.norm_apply_le_of_mem_stateSpace (ω.convPow_mem_stateSpace hω (n + 2)) a)
              (TauCeti.norm_apply_le_of_mem_stateSpace (ω.convPow_mem_stateSpace hω 1) a)
          _ = 2 * ‖a‖ := (two_mul ‖a‖).symm
      have hlim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (2 * ‖a‖)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop
        simpa only [zero_mul] using hinv.mul_const (2 * ‖a‖)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0
    rw [← hg_def π]
    exact eq_of_nhds_neBot (hcl_g.clusterPt.mono htend)
  have hR : (WeakDual.toStrongDual π : A →ₗ[ℂ] ℂ).IsRightInvariantIntegral := by
    rw [LinearMap.isRightInvariantIntegral_iff]
    intro a
    have hmem_ker : markovSlice π a ∈ LinearMap.ker (markovSlice ω - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact (congrFun (congrArg DFunLike.coe (markovSlice_conv π ω).symm) a).trans
        (by rw [hπ_conv_ω])
    rw [ker_markovSlice_sub_id_of_isFaithful hω hfaith, Submodule.mem_span_singleton] at hmem_ker
    obtain ⟨c, hc⟩ := hmem_ker
    have hc_eq : c = π a := by
      simpa [counit_markovSlice] using (congrArg (Coalgebra.counit (R := ℂ)) hc.symm).symm
    exact (hc_eq ▸ hc).symm
  let φπ : TauCeti.StarPositiveFunctional A :=
    ⟨(WeakDual.toStrongDual π : A →ₗ[ℂ] ℂ),
      fun a ↦ TauCeti.map_nonneg_of_mem_stateSpace hπ_state (star_mul_self_nonneg a)⟩
  have h2 : φπ.toLinearMap.IsTwoSidedInvariantIntegral :=
    (TauCeti.StarPositiveFunctional.isHaarState_of_isRightInvariantIntegral
      (TauCeti.map_one_of_mem_stateSpace hπ_state) hR).isTwoSidedInvariantIntegral
  exact ⟨π, hπ_state, h2⟩

variable (A) in
/-- **Van Daele Haar state**: the unique two-sided invariant state $\pi \in S(A)$ on a
finite-dimensional complex $C^*$-Hopf algebra $A$. -/
def haarState : WeakDual ℂ A := Classical.choose (exists_haarState_aux (A := A))

/-- `CStarHopfAlgebra.haarState A` belongs to the state space $S(A)$. -/
theorem haarState_mem_stateSpace : haarState A ∈ TauCeti.stateSpace A :=
  (Classical.choose_spec (exists_haarState_aux (A := A))).1

/-- `CStarHopfAlgebra.haarState A` is a positive weak-$*$ functional. -/
theorem isPositive_haarState : (haarState A).IsPositive :=
  WeakDual.isPositive_of_mem_stateSpace haarState_mem_stateSpace

@[simp, grind =]
theorem haarState_one : haarState A 1 = 1 :=
  TauCeti.map_one_of_mem_stateSpace haarState_mem_stateSpace

/-- Two-sided integral invariance of `CStarHopfAlgebra.haarState A`. -/
theorem isTwoSidedInvariantIntegral_haarState :
    (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).IsTwoSidedInvariantIntegral :=
  (Classical.choose_spec (exists_haarState_aux (A := A))).2

/-- Left integral invariance of `CStarHopfAlgebra.haarState A`. -/
theorem isLeftInvariantIntegral_haarState :
    (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).IsLeftInvariantIntegral :=
  isTwoSidedInvariantIntegral_haarState.isLeftInvariantIntegral

/-- Right integral invariance of `CStarHopfAlgebra.haarState A`. -/
theorem isRightInvariantIntegral_haarState :
    (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).IsRightInvariantIntegral :=
  isTwoSidedInvariantIntegral_haarState.isRightInvariantIntegral

variable (A) in
/-- Algebraic `TauCeti.StarPositiveFunctional` view of `CStarHopfAlgebra.haarState A`. -/
@[expose] def haarPositiveFunctional : TauCeti.StarPositiveFunctional A :=
  TauCeti.StarPositiveFunctional.mk (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ)
    fun a ↦ isPositive_haarState _ (star_mul_self_nonneg a)

variable (A) in
/-- Definitional unfolding of `CStarHopfAlgebra.haarPositiveFunctional`. -/
theorem haarPositiveFunctional_def :
    haarPositiveFunctional A =
      TauCeti.StarPositiveFunctional.mk (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ)
        fun a ↦ isPositive_haarState _ (star_mul_self_nonneg a) := rfl

@[simp, grind =]
theorem haarPositiveFunctional_apply (a : A) : haarPositiveFunctional A a = haarState A a := rfl
@[simp, grind =]
theorem toLinearMap_haarPositiveFunctional :
    (haarPositiveFunctional A).toLinearMap =
      (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ) := rfl

/-- `CStarHopfAlgebra.haarPositiveFunctional A` is a Woronowicz Haar state. -/
theorem isHaarState_haarPositiveFunctional : (haarPositiveFunctional A).IsHaarState :=
  TauCeti.StarPositiveFunctional.isHaarState_iff.mpr
    ⟨haarState_one, isTwoSidedInvariantIntegral_haarState⟩

/-- Every finite-dimensional complex $C^*$-Hopf algebra satisfies `HopfAlgebra.HasHaarState A`. -/
theorem hasHaarState : HopfAlgebra.HasHaarState A :=
  HopfAlgebra.hasHaarState_iff.mpr ⟨haarPositiveFunctional A, isHaarState_haarPositiveFunctional⟩

/-- Uniqueness of normalized left-invariant weak-$*$ functionals on $A$. -/
theorem eq_haarState_of_isLeftInvariantIntegral {φ : WeakDual ℂ A}
    (h1 : φ 1 = 1) (hL : (WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ).IsLeftInvariantIntegral) :
    φ = haarState A :=
  weakDual_ext <| LinearMap.congr_fun <|
    hL.eq_of_map_one isLeftInvariantIntegral_haarState h1 haarState_one

/-- Uniqueness of normalized right-invariant weak-$*$ functionals on $A$. -/
theorem eq_haarState_of_isRightInvariantIntegral {φ : WeakDual ℂ A}
    (h1 : φ 1 = 1) (hR : (WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ).IsRightInvariantIntegral) :
    φ = haarState A :=
  weakDual_ext <| LinearMap.congr_fun <|
    hR.eq_of_map_one isRightInvariantIntegral_haarState h1 haarState_one

/-- **Existence and uniqueness of the Haar state** on a finite-dimensional complex $C^*$-Hopf
algebra. -/
theorem existsUnique_haarState :
    ∃! π : WeakDual ℂ A, π ∈ TauCeti.stateSpace A ∧
      (WeakDual.toStrongDual π : A →ₗ[ℂ] ℂ).IsTwoSidedInvariantIntegral :=
  ⟨haarState A, ⟨haarState_mem_stateSpace, isTwoSidedInvariantIntegral_haarState⟩,
    fun _ hπ ↦ eq_haarState_of_isLeftInvariantIntegral
      (TauCeti.map_one_of_mem_stateSpace hπ.1) hπ.2.isLeftInvariantIntegral⟩

@[simp, grind =]
theorem markovSlice_haarState (a : A) : markovSlice (haarState A) a = haarState A a • (1 : A) :=
  LinearMap.isRightInvariantIntegral_iff.mp isRightInvariantIntegral_haarState a

/-- For every state $\nu \in S(A)$, `markovSlice ν` preserves `haarState A`. -/
theorem haarState_markovSlice {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (a : A) :
    haarState A (markovSlice ν a) = haarState A a :=
  apply_markovSlice_of_isHaarState hν isHaarState_haarPositiveFunctional a

/-- Left absorption $\nu \star \pi = \pi$ for any state $\nu \in S(A)$. -/
theorem conv_haarState_of_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ν.conv (haarState A) = haarState A :=
  weakDual_ext fun a ↦ by rw [WeakDual.conv_apply_eq_markovSlice, haarState_markovSlice hν]

/-- Right absorption $\pi \star \nu = \pi$ for any state $\nu \in S(A)$. -/
theorem haarState_conv_of_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    (haarState A).conv ν = haarState A :=
  weakDual_ext fun a ↦ by
    rw [WeakDual.conv_apply_eq_markovSlice, markovSlice_haarState, map_smul,
      TauCeti.map_one_of_mem_stateSpace hν, smul_eq_mul, mul_one]

@[simp, grind =]
theorem haarState_conv_self : (haarState A).conv (haarState A) = haarState A :=
  conv_haarState_of_mem_stateSpace haarState_mem_stateSpace

/-- **Faithfulness of the Van Daele Haar state**: $\pi(a^* a) = 0 \implies a = 0$. -/
theorem isFaithful_haarState : (haarState A).IsFaithful :=
  WeakDual.isFaithful_iff.mpr fun _ hx ↦
    (isRightInvariantIntegral_haarState.map_star_mul_self_eq_zero_iff
      isHaarState_haarPositiveFunctional.toLinearMap_ne_zero
      (fun a ↦ isPositive_haarState _ (star_mul_self_nonneg a))).mp hx

/-- The support projection of `haarState A` equals $1_A$. -/
@[simp, grind =]
theorem supportProjection_haarState :
    (haarState A).supportProjection isPositive_haarState = 1 :=
  (WeakDual.isFaithful_iff_supportProjection_eq_one (haarState A) isPositive_haarState).mp
    isFaithful_haarState

/-- **Antipode invariance of the Haar state**: $\pi(S(a)) = \pi(a)$ for all $a \in A$. -/
@[simp, grind =]
theorem haarState_antipode (a : A) : haarState A (HopfAlgebra.antipode ℂ a) = haarState A a :=
  isHaarState_haarPositiveFunctional.map_antipode a
@[simp, grind =]
theorem haarState_antipodePullback : (haarState A).antipodePullback = haarState A :=
  weakDual_ext haarState_antipode

/-! ### 5. The Haar Projection and Unimodularity -/

private lemma isFrobeniusFunctional_haarState :
    (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).IsFrobeniusFunctional :=
  isRightInvariantIntegral_haarState.isFrobeniusFunctional
    isHaarState_haarPositiveFunctional.toLinearMap_ne_zero

variable (A) in
private def normalizedLeftIntegral : TauCeti.leftIntegral ℂ A :=
  Classical.choose
    (isFrobeniusFunctional_haarState (A := A)).existsUnique_leftIntegral_apply_eq_one
private lemma haarState_normalizedLeftIntegral :
    haarState A (normalizedLeftIntegral A : A) = 1 :=
  (Classical.choose_spec
    (isFrobeniusFunctional_haarState (A := A)).existsUnique_leftIntegral_apply_eq_one).1
private lemma counit_normalizedLeftIntegral_pos :
    0 < Coalgebra.counit (R := ℂ) (normalizedLeftIntegral A : A) := by
  let t : A := normalizedLeftIntegral A
  have ht0 : t ≠ 0 := fun h0 ↦
    zero_ne_one (α := ℂ) (by simpa [t, h0] using haarState_normalizedLeftIntegral (A := A))
  have hsq_ne : star t * t ≠ 0 := fun h0 ↦ ht0 (star_mul_self_eq_zero.mp h0)
  have hstar_eq : star (Coalgebra.counit (R := ℂ) t) = haarState A (star t * t) := by
    rw [TauCeti.mem_leftIntegral_iff.mp (normalizedLeftIntegral A).property (star t), map_smul,
      haarState_normalizedLeftIntegral, smul_eq_mul, mul_one, TauCeti.StarCoalgebra.counit_star]
  have hstar_pos : 0 < star (Coalgebra.counit (R := ℂ) t) :=
    hstar_eq ▸ (WeakDual.isFaithful_iff_forall_nonneg_pos isPositive_haarState).mp
      isFaithful_haarState (star t * t) (star_mul_self_nonneg t) hsq_ne
  obtain ⟨hre, him⟩ := Complex.lt_def.mp hstar_pos
  exact Complex.lt_def.mpr ⟨by simpa using hre, (neg_eq_zero.mp (by simpa using him.symm)).symm⟩
private lemma star_counit_normalizedLeftIntegral_eq_self :
    star (Coalgebra.counit (R := ℂ) (normalizedLeftIntegral A : A)) =
      Coalgebra.counit (R := ℂ) (normalizedLeftIntegral A : A) := by
  have him := (Complex.lt_def.mp (counit_normalizedLeftIntegral_pos (A := A))).2
  exact Complex.ext rfl (by simp [← him])
private lemma star_normalizedLeftIntegral_mem_rightIntegral :
    star (normalizedLeftIntegral A : A) ∈ TauCeti.rightIntegral ℂ A :=
  TauCeti.mem_rightIntegral_iff.mpr fun a ↦ by
    simpa only [star_mul, star_star, star_smul, TauCeti.StarCoalgebra.counit_star] using
      congrArg star (TauCeti.mem_leftIntegral_iff.mp (normalizedLeftIntegral A).property (star a))
private lemma star_normalizedLeftIntegral_eq_self :
    star (normalizedLeftIntegral A : A) = (normalizedLeftIntegral A : A) := by
  let t : A := normalizedLeftIntegral A
  have h1 : star t * t = Coalgebra.counit (R := ℂ) t • t := by
    rw [TauCeti.mem_leftIntegral_iff.mp (normalizedLeftIntegral A).property (star t),
      TauCeti.StarCoalgebra.counit_star, star_counit_normalizedLeftIntegral_eq_self (A := A)]
  have h2 : star t * t = Coalgebra.counit (R := ℂ) t • star t :=
    TauCeti.mem_rightIntegral_iff.mp (star_normalizedLeftIntegral_mem_rightIntegral (A := A)) t
  exact smul_right_injective A (counit_normalizedLeftIntegral_pos (A := A)).ne' (h2.symm.trans h1)
private lemma normalizedLeftIntegral_mem_rightIntegral :
    (normalizedLeftIntegral A : A) ∈ TauCeti.rightIntegral ℂ A :=
  star_normalizedLeftIntegral_eq_self (A := A) ▸ star_normalizedLeftIntegral_mem_rightIntegral
private lemma antipode_normalizedLeftIntegral :
    HopfAlgebra.antipode ℂ (normalizedLeftIntegral A : A) = (normalizedLeftIntegral A : A) := by
  let t : A := normalizedLeftIntegral A
  have huniq := (Classical.choose_spec
    (isFrobeniusFunctional_haarState (A := A)).existsUnique_rightIntegral_apply_eq_one).2
  let u₁ : TauCeti.rightIntegral ℂ A :=
    ⟨HopfAlgebra.antipode ℂ t, TauCeti.antipode_mem_rightIntegral
        (normalizedLeftIntegral A).property⟩
  let u₂ : TauCeti.rightIntegral ℂ A := ⟨t, normalizedLeftIntegral_mem_rightIntegral (A := A)⟩
  have hu₁ : (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ) (u₁ : A) = 1 := by
    change haarState A (HopfAlgebra.antipode ℂ t) = 1
    rw [haarState_antipode, haarState_normalizedLeftIntegral]
  exact congrArg Subtype.val ((huniq u₁ hu₁).trans (huniq u₂ haarState_normalizedLeftIntegral).symm)

variable (A) in
/-- The **Haar projection** $\eta \in \mathcal{P}(A)$ of a finite-dimensional complex $C^*$-Hopf
algebra: the unique $*$-projection spanning the space of two-sided integrals and satisfying
$\varepsilon(\eta) = 1$. -/
def haarProjection : A :=
  (Coalgebra.counit (R := ℂ) (normalizedLeftIntegral A : A))⁻¹ • (normalizedLeftIntegral A : A)

/-- Left integral absorption $a \eta = \varepsilon(a) \eta$ of `haarProjection A`. -/
theorem mul_haarProjection (a : A) :
    a * haarProjection A = Coalgebra.counit (R := ℂ) a • haarProjection A := by
  rw [haarProjection, mul_smul_comm,
    TauCeti.mem_leftIntegral_iff.mp (normalizedLeftIntegral A).property a, smul_comm]

/-- Right integral absorption $\eta a = \varepsilon(a) \eta$ of `haarProjection A`. -/
theorem haarProjection_mul (a : A) :
    haarProjection A * a = Coalgebra.counit (R := ℂ) a • haarProjection A := by
  rw [haarProjection, smul_mul_assoc,
    TauCeti.mem_rightIntegral_iff.mp (normalizedLeftIntegral_mem_rightIntegral (A := A)) a,
    smul_comm]

theorem haarProjection_mem_leftIntegral : haarProjection A ∈ TauCeti.leftIntegral ℂ A :=
  TauCeti.mem_leftIntegral_iff.mpr mul_haarProjection
theorem haarProjection_mem_rightIntegral : haarProjection A ∈ TauCeti.rightIntegral ℂ A :=
  TauCeti.mem_rightIntegral_iff.mpr haarProjection_mul

/-- `CStarHopfAlgebra.haarProjection A` belongs to the center $Z(A)$. -/
theorem haarProjection_mem_center : haarProjection A ∈ Subalgebra.center ℂ A :=
  Subalgebra.mem_center_iff.mpr fun a ↦ by rw [mul_haarProjection, haarProjection_mul]

/-- Counit normalization $\varepsilon(\eta) = 1$ of `haarProjection A`. -/
@[simp, grind =]
theorem counit_haarProjection : Coalgebra.counit (R := ℂ) (haarProjection A) = 1 := by
  rw [haarProjection, map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (counit_normalizedLeftIntegral_pos (A := A)).ne'

/-- `CStarHopfAlgebra.haarProjection A` is a $*$-projection in $A$. -/
theorem isStarProjection_haarProjection : IsStarProjection (haarProjection A) :=
  ⟨by rw [IsIdempotentElem, mul_haarProjection, counit_haarProjection, one_smul],
    by rw [IsSelfAdjoint, haarProjection, star_smul, star_inv₀,
      star_counit_normalizedLeftIntegral_eq_self (A := A),
      star_normalizedLeftIntegral_eq_self (A := A)]⟩

@[simp, grind =]
theorem star_haarProjection : star (haarProjection A) = haarProjection A :=
  isStarProjection_haarProjection.isSelfAdjoint.star_eq
@[simp, grind =]
theorem haarProjection_mul_self : haarProjection A * haarProjection A = haarProjection A :=
  isStarProjection_haarProjection.isIdempotentElem.eq

/-- Antipode invariance $S(\eta) = \eta$ of `haarProjection A`. -/
@[simp, grind =]
theorem antipode_haarProjection : HopfAlgebra.antipode ℂ (haarProjection A) = haarProjection A := by
  rw [haarProjection, map_smul, antipode_normalizedLeftIntegral]
theorem haarProjection_ne_zero : haarProjection A ≠ 0 := fun h0 ↦
  zero_ne_one (α := ℂ) (by simpa [h0] using counit_haarProjection (A := A))

/-- Strict positivity $\pi(\eta) > 0$ (in the complex order) of the Haar state on $\eta$. -/
theorem haarState_haarProjection_pos : 0 < haarState A (haarProjection A) := by
  obtain ⟨hre, him⟩ := Complex.lt_def.mp (counit_normalizedLeftIntegral_pos (A := A))
  rw [haarProjection, map_smul, haarState_normalizedLeftIntegral, smul_eq_mul, mul_one]
  have hz : Coalgebra.counit (R := ℂ) (normalizedLeftIntegral A : A) =
      ((Coalgebra.counit (R := ℂ) (normalizedLeftIntegral A : A)).re : ℂ) :=
    Complex.ext rfl (by simpa using him.symm)
  rw [hz, ← Complex.ofReal_inv]
  exact Complex.lt_def.mpr ⟨by simpa using inv_pos.mpr hre, by simp⟩
theorem haarState_haarProjection_re_pos : 0 < (haarState A (haarProjection A)).re :=
  (Complex.lt_def.mp haarState_haarProjection_pos).1
theorem haarState_haarProjection_ne_zero : haarState A (haarProjection A) ≠ 0 :=
  haarState_haarProjection_pos.ne'

/-- **Counit Riesz density formula**: $\pi(a \cdot \pi(\eta)^{-1}\eta) = \varepsilon(a)$. -/
theorem haarState_mul_inv_haarState_smul_haarProjection (a : A) :
    haarState A (a * ((haarState A (haarProjection A))⁻¹ • haarProjection A)) =
      Coalgebra.counit (R := ℂ) a := by
  rw [mul_smul_comm, mul_haarProjection, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_comm (haarState A (haarProjection A))⁻¹, mul_assoc,
    inv_mul_cancel₀ haarState_haarProjection_ne_zero, mul_one]

/-- Every left integral $q \in A$ equals $\varepsilon(q) \eta$. -/
theorem eq_counit_smul_haarProjection_of_mem_leftIntegral {q : A}
    (hq : q ∈ TauCeti.leftIntegral ℂ A) :
    q = Coalgebra.counit (R := ℂ) q • haarProjection A := by
  calc q = Coalgebra.counit (R := ℂ) (haarProjection A) • q := by
          rw [counit_haarProjection, one_smul]
    _ = haarProjection A * q := (TauCeti.mem_leftIntegral_iff.mp hq (haarProjection A)).symm
    _ = Coalgebra.counit (R := ℂ) q • haarProjection A := haarProjection_mul q

/-- Every right integral $q \in A$ equals $\varepsilon(q) \eta$. -/
theorem eq_counit_smul_haarProjection_of_mem_rightIntegral {q : A}
    (hq : q ∈ TauCeti.rightIntegral ℂ A) :
    q = Coalgebra.counit (R := ℂ) q • haarProjection A := by
  calc q = Coalgebra.counit (R := ℂ) (haarProjection A) • q := by
          rw [counit_haarProjection, one_smul]
    _ = q * haarProjection A := (TauCeti.mem_rightIntegral_iff.mp hq (haarProjection A)).symm
    _ = Coalgebra.counit (R := ℂ) q • haarProjection A := mul_haarProjection q

/-- Both `leftIntegral ℂ A` and `rightIntegral ℂ A` coincide with $\mathbb{C} \eta$. -/
theorem leftIntegral_eq_span_haarProjection :
    TauCeti.leftIntegral ℂ A = Submodule.span ℂ ({haarProjection A} : Set A) := by
  refine le_antisymm (fun q hq ↦ Submodule.mem_span_singleton.mpr
    ⟨Coalgebra.counit (R := ℂ) q, (eq_counit_smul_haarProjection_of_mem_leftIntegral hq).symm⟩) ?_
  rw [Submodule.span_singleton_le_iff_mem]; exact haarProjection_mem_leftIntegral
theorem rightIntegral_eq_span_haarProjection :
    TauCeti.rightIntegral ℂ A = Submodule.span ℂ ({haarProjection A} : Set A) := by
  refine le_antisymm (fun q hq ↦ Submodule.mem_span_singleton.mpr
    ⟨Coalgebra.counit (R := ℂ) q, (eq_counit_smul_haarProjection_of_mem_rightIntegral hq).symm⟩) ?_
  rw [Submodule.span_singleton_le_iff_mem]; exact haarProjection_mem_rightIntegral

/-- **Existence and uniqueness of the Haar projection** on a finite-dimensional complex $C^*$-Hopf
algebra. -/
theorem existsUnique_haarProjection :
    ∃! η : A, IsStarProjection η ∧
      (∀ a : A, a * η = Coalgebra.counit (R := ℂ) a • η ∧
        η * a = Coalgebra.counit (R := ℂ) a • η) ∧
      Coalgebra.counit (R := ℂ) η = 1 := by
  refine ⟨haarProjection A, ⟨isStarProjection_haarProjection,
    fun a ↦ ⟨mul_haarProjection a, haarProjection_mul a⟩, counit_haarProjection⟩, ?_⟩
  rintro η ⟨_, hη_int, hη_eps⟩
  rw [eq_counit_smul_haarProjection_of_mem_leftIntegral
    (TauCeti.mem_leftIntegral_iff.mpr fun a ↦ (hη_int a).1), hη_eps, one_smul]

/-! ### 6. Automatic Kac Type and Traciality -/

private lemma haarState_antipode_sq_mul (a d : A) :
    haarState A (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) * d) =
      haarState A (d * a) := by
  let t : A := normalizedLeftIntegral A
  have ht_left : ∀ x : A, x * t = Coalgebra.counit (R := ℂ) x • t :=
    TauCeti.mem_leftIntegral_iff.mp (normalizedLeftIntegral A).property
  have hrecon : ∀ (rt : Coalgebra.Repr ℂ t (A × A)) (y : A),
      ∑ i ∈ rt.index, haarState A (y * rt.right i) • rt.left i = HopfAlgebra.antipode ℂ y := by
    intro rt y
    refine (isLeftInvariantIntegral_haarState.strong_invariance rt (ℛ ℂ y)).trans ?_
    conv_rhs => rw [← sum_counit_right_smul (ℛ ℂ y), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change haarState A ((ℛ ℂ y).right j * t) • _ = _
    rw [ht_left ((ℛ ℂ y).right j), map_smul, haarState_normalizedLeftIntegral, smul_eq_mul,
      mul_one, map_smul]
  let r := ℛ ℂ t
  have hS_comul : Coalgebra.comul (R := ℂ) t =
      ∑ i ∈ r.index, HopfAlgebra.antipode ℂ (r.right i) ⊗ₜ[ℂ]
        HopfAlgebra.antipode ℂ (r.left i) := by
    conv_lhs => dsimp only [t]; rw [← antipode_normalizedLeftIntegral (A := A)]
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← r.eq, map_sum]; simp
  let r' : Coalgebra.Repr ℂ t _ :=
    ⟨r.index, fun i ↦ HopfAlgebra.antipode ℂ (r.right i),
      fun i ↦ HopfAlgebra.antipode ℂ (r.left i), hS_comul.symm⟩
  obtain ⟨b, hb⟩ := (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := A)).surjective d
  rw [← hb]
  have hSSa : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) =
      ∑ i ∈ r.index, haarState A (r.left i * a) • HopfAlgebra.antipode ℂ (r.right i) := by
    rw [← hrecon r' (HopfAlgebra.antipode ℂ a)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [r']; rw [← HopfAlgebra.antipode_mul_antidistrib, haarState_antipode]
  calc
    haarState A (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) * HopfAlgebra.antipode ℂ b)
      = ∑ i ∈ r.index, haarState A (b * r.right i) * haarState A (r.left i * a) := by
          rw [hSSa, Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [smul_mul_assoc, map_smul, smul_eq_mul, ← HopfAlgebra.antipode_mul_antidistrib,
              haarState_antipode, mul_comm]
    _ = haarState A ((∑ i ∈ r.index, haarState A (b * r.right i) • r.left i) * a) := by
          rw [Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    _ = haarState A (HopfAlgebra.antipode ℂ b * a) := by rw [hrecon r b]

/-- **Van Daele automatic Kac-type theorem**: every finite-dimensional complex $C^*$-Hopf algebra
has an involutive antipode ($S^2 = \mathrm{id}_A$). -/
theorem isKacAntipode : HopfAlgebra.IsKacAntipode ℂ A := by
  rw [HopfAlgebra.isKacAntipode_iff]
  let φ := haarPositiveFunctional A
  have hnull : φ.nullSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun a ha ↦ WeakDual.isFaithful_iff.mp isFaithful_haarState a
      ((φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero a).mp ha)
  let e : A ≃ₗ[ℂ] φ.GNS :=
    LinearEquiv.ofBijective φ.classMap ⟨φ.classMap_injective_iff.mpr hnull, φ.classMap_surjective⟩
  have _ : FiniteDimensional ℂ φ.GNS := Module.Finite.equiv e
  let J : A →ₗ[ℂ] A :=
    { toFun := fun z ↦ star (HopfAlgebra.antipode ℂ (star z))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hSJ (z : A) : HopfAlgebra.antipode ℂ (J z) = z :=
    TauCeti.HopfAlgebra.antipode_star_antipode_star z
  have hJS (z : A) : J (HopfAlgebra.antipode ℂ z) = z :=
    TauCeti.HopfAlgebra.star_antipode_star_antipode z
  have hJ_mul (z₁ z₂ : A) : J (z₁ * z₂) = J z₂ * J z₁ := by
    simp [J, HopfAlgebra.antipode_mul_antidistrib]
  have hπ_J (w : A) : haarState A (J w) = haarState A w := by
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, isPositive_haarState.map_star,
      haarState_antipode, star_star]
  let Qinv : A →ₗ[ℂ] A := J.comp J
  have hSS_Qinv (w : A) : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (Qinv w)) = w := by
    simp [Qinv, hSJ]
  have hQinv_S (z : A) : Qinv (HopfAlgebra.antipode ℂ z) = HopfAlgebra.antipode ℂ (Qinv z) := by
    simp [Qinv, hJS, hSJ]
  have hmod (z w : A) : haarState A (star z * Qinv w) = haarState A (w * star z) := by
    simpa [hSS_Qinv, eq_comm] using haarState_antipode_sq_mul (Qinv w) (star z)
  let T : φ.GNS →ₗ[ℂ] φ.GNS := e.toLinearMap ∘ₗ Qinv ∘ₗ e.symm.toLinearMap
  have hT_symm : T.IsSymmetric := by
    intro u v
    have hinner_T (p q : φ.GNS) :
        ⟪p, T q⟫_ℂ = haarState A (e.symm q * star (e.symm p)) := by
      have hp : p = φ.classMap (e.symm p) := (e.apply_symm_apply p).symm
      have hTq : T q = φ.classMap (Qinv (e.symm q)) := rfl
      conv_lhs => rw [hp, hTq]
      rw [φ.inner_classMap, haarPositiveFunctional_apply, hmod]
    rw [← inner_conj_symm, hinner_T v u, hinner_T u v, ← Complex.star_def,
      ← isPositive_haarState.map_star]; simp
  let n := Module.finrank ℂ φ.GNS
  have hn : Module.finrank ℂ φ.GNS = n := rfl
  obtain ⟨B, lam, hB_apply⟩ : ∃ (B : OrthonormalBasis (Fin n) ℂ φ.GNS) (lam : Fin n → ℝ),
      ∀ i : Fin n, T (B i) = (lam i : ℂ) • B i :=
    ⟨hT_symm.eigenvectorBasis hn, hT_symm.eigenvalues hn, fun i ↦ by simp⟩
  have hlam_one : ∀ i : Fin n, lam i = 1 := by
    intro i
    let x : A := e.symm (B i)
    have hex : φ.classMap x = B i := e.apply_symm_apply (B i)
    have hxx : haarState A (star x * x) = 1 := by
      rw [← haarPositiveFunctional_apply, ← φ.inner_classMap, hex, B.inner_eq_ite]; simp
    have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hxx
    have hQinv_x : Qinv x = (lam i : ℂ) • x := e.injective <| by
      change T (B i) = e ((lam i : ℂ) • e.symm (B i))
      rw [map_smul, e.apply_symm_apply, hB_apply i]
    have hxx_rev : haarState A (x * star x) = (lam i : ℂ) := by
      rw [← hmod x x, hQinv_x, mul_smul_comm, map_smul, hxx, smul_eq_mul, mul_one]
    have hlam_pos : 0 < lam i := by
      have hxs_ne : x * star x ≠ 0 := fun h0 ↦
        hx_ne (star_eq_zero.mp (star_mul_self_eq_zero.mp (by simpa using h0)))
      have hnn : 0 ≤ x * star x := by simpa only [star_star] using star_mul_self_nonneg (star x)
      have hre_pos := (WeakDual.isFaithful_iff_forall_nonneg_re_pos isPositive_haarState).mp
        isFaithful_haarState (x * star x) hnn hxs_ne
      simpa [hxx_rev] using hre_pos
    have hlamC_ne : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    let y : A := HopfAlgebra.antipode ℂ x
    have hQinv_y : Qinv y = (lam i : ℂ) • y := by dsimp only [y]; rw [hQinv_S, hQinv_x, map_smul]
    have hSy : HopfAlgebra.antipode ℂ y = (lam i : ℂ)⁻¹ • x := by
      have h1 : (lam i : ℂ) • HopfAlgebra.antipode ℂ y = x := by
        calc (lam i : ℂ) • HopfAlgebra.antipode ℂ y
            = HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ ((lam i : ℂ) • x)) := by simp [y]
          _ = x := by rw [← hQinv_x, hSS_Qinv]
      rw [← h1, inv_smul_smul₀ hlamC_ne]
    have hJ_stary : J (star y) = (lam i : ℂ)⁻¹ • star x := by
      change star (HopfAlgebra.antipode ℂ (star (star y))) = _
      rw [star_star, hSy, star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hyy : haarState A (star y * y) = 1 := by
      rw [← hπ_J, hJ_mul, hJS x, hJ_stary, mul_smul_comm, map_smul, hxx_rev, smul_eq_mul,
        inv_mul_cancel₀ hlamC_ne]
    have hyy_rev1 : haarState A (y * star y) = (lam i : ℂ) := by
      rw [← hmod y y, hQinv_y, mul_smul_comm, map_smul, hyy, smul_eq_mul, mul_one]
    have hyy_rev2 : haarState A (y * star y) = (lam i : ℂ)⁻¹ := by
      rw [← hπ_J, hJ_mul, hJS x, hJ_stary, smul_mul_assoc, map_smul, hxx, smul_eq_mul, mul_one]
    have hlam_eq_inv : lam i = (lam i)⁻¹ :=
      Complex.ofReal_injective (by rw [Complex.ofReal_inv]; exact hyy_rev1.symm.trans hyy_rev2)
    have hsq1 : lam i ^ 2 = 1 := by
      rw [sq, ← mul_inv_cancel₀ hlam_pos.ne']; conv_lhs => arg 2; rw [hlam_eq_inv]
    nlinarith
  have hT_id : T = LinearMap.id := B.toBasis.ext fun i ↦ by
    rw [OrthonormalBasis.coe_toBasis, hB_apply i, hlam_one i, Complex.ofReal_one, one_smul,
      LinearMap.id_apply]
  intro a
  have hQa : Qinv a = a := e.injective (by simpa [T] using LinearMap.congr_fun hT_id (e a))
  calc HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a)
      = HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (Qinv a)) := by rw [hQa]
    _ = a := hSS_Qinv a

/-- Pointwise involutivity $S(S(a)) = a$ on any finite-dimensional complex $C^*$-Hopf algebra. -/
theorem antipode_antipode (a : A) : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) = a :=
  isKacAntipode.antipode_antipode a

/-- On any finite-dimensional complex $C^*$-Hopf algebra, the antipode commutes with involution:
$S(a^*) = S(a)^*$. -/
theorem antipode_star (a : A) : HopfAlgebra.antipode ℂ (star a) = star (HopfAlgebra.antipode ℂ a) :=
  HopfAlgebra.isKacAntipode_iff_antipode_star.mp isKacAntipode a

/-- **Traciality of the Van Daele Haar state**: $\pi(ab) = \pi(ba)$ for all $a, b \in A$. -/
theorem haarState_mul_comm (a b : A) : haarState A (a * b) = haarState A (b * a) :=
  isHaarState_haarPositiveFunctional.map_mul_comm_of_isKacAntipode isKacAntipode a b

end VanDaele
end CStarHopfAlgebra

namespace WeakDual
section KacAntipodePullback
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

@[simp, grind =]
theorem antipodePullback_antipodePullback (ν : WeakDual ℂ A) :
    ν.antipodePullback.antipodePullback = ν :=
  DFunLike.ext _ _ fun _ ↦ by simp [CStarHopfAlgebra.antipode_antipode]

/-- Pulling a positive functional back along the antipode preserves positivity. -/
theorem IsPositive.antipodePullback {ν : WeakDual ℂ A} (hν : ν.IsPositive) :
    ν.antipodePullback.IsPositive := fun a ha ↦ by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [antipodePullback_apply, HopfAlgebra.antipode_mul_antidistrib,
    CStarHopfAlgebra.antipode_star]
  exact hν _
    (by simpa only [star_star] using star_mul_self_nonneg (star (HopfAlgebra.antipode ℂ b)))

/-- Pulling a state $\nu \in S(A)$ back along the antipode yields a state in $S(A)$. -/
theorem antipodePullback_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ν.antipodePullback ∈ TauCeti.stateSpace A :=
  TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨(isPositive_of_mem_stateSpace hν).antipodePullback,
      by rw [antipodePullback_one, TauCeti.map_one_of_mem_stateSpace hν]⟩

@[simp, grind =]
theorem antipodePullback_mem_stateSpace_iff {ν : WeakDual ℂ A} :
    ν.antipodePullback ∈ TauCeti.stateSpace A ↔ ν ∈ TauCeti.stateSpace A :=
  ⟨fun h ↦ ν.antipodePullback_antipodePullback ▸ antipodePullback_mem_stateSpace h,
    antipodePullback_mem_stateSpace⟩

/-- `WeakDual.antipodePullback` maps the state space $S(A)$ into itself. -/
theorem mapsTo_antipodePullback_stateSpace :
    Set.MapsTo (antipodePullback (A := A)) (TauCeti.stateSpace A) (TauCeti.stateSpace A) :=
  fun _ ↦ antipodePullback_mem_stateSpace
end KacAntipodePullback
end WeakDual

/-! ### 7. Concrete Witnesses on $\mathbb{C}$ -/

namespace CStarHopfAlgebra
/-- On $\mathbb{C}$, the Haar state coincides with the counit state ($z \mapsto z$). -/
@[simp, grind =]
theorem haarState_complex : haarState ℂ = counitState ℂ := by
  symm
  refine eq_haarState_of_isLeftInvariantIntegral (by simp) ?_
  rw [LinearMap.isLeftInvariantIntegral_iff]; intro z; simp [toLinearMap_counitState]
theorem haarState_complex_apply (z : ℂ) : haarState ℂ z = z := by simp

/-- On $\mathbb{C}$, the Haar projection is $1$. -/
@[simp, grind =]
theorem haarProjection_complex : haarProjection ℂ = 1 :=
  ((existsUnique_haarProjection (A := ℂ)).unique
    ⟨IsStarProjection.one ℂ, fun _ ↦ ⟨by simp, by simp⟩, by simp⟩
    ⟨isStarProjection_haarProjection,
      fun z ↦ ⟨mul_haarProjection z, haarProjection_mul z⟩, counit_haarProjection⟩).symm

/-- Negative separation witness: `(0 : WeakDual ℂ ℂ)` is distinct from `haarState ℂ`. -/
theorem zero_ne_haarState_complex : (0 : WeakDual ℂ ℂ) ≠ haarState ℂ := fun h ↦ by
  have h1 := DFunLike.congr_fun h 1
  rw [weakDual_zero_apply, haarState_complex_apply] at h1; exact zero_ne_one h1
end CStarHopfAlgebra
end
end
