module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import TauCeti.LowDimTopology.Plumbing.Cube.Orientation

import Mathlib.Data.Int.Interval
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Data.Finset.Basic

/-!
# Cubical Cellular Chains and Plumbing Lattice Weights

This module develops the graded $\mathbb{Z}[U]$-module
$\mathcal{T}_0^+ = \mathbb{Z}[U, U^{-1}]/(U \mathbb{Z}[U])$, oriented cubical cellular chains on
domains in $\mathbb{Z}^V$, and compatible cube weight systems, vertex-maximum cube weights,
characteristic covectors, and quadratic Riemann–Roch plumbing weights, together with bridges to
`TauCeti.PlumbingGraph` and `Fin 2` non-vacuity witnesses.

## Main declarations
- `TauCeti.TPlusElem`, `TauCeti.tPlusCoeffLinearEquiv`, `TauCeti.tPlusGen`,
  `TauCeti.instNontrivialTPlusElem`, `TauCeti.tPlusUPow`,
  `TauCeti.instModulePolynomialTPlusElem`, `TauCeti.tPlusIntGen`,
  `TauCeti.tPlusHomogeneousSubmodule`: graded $\mathbb{Z}[U]$-module $\mathcal{T}_0^+$, polynomial
  scalar action, Laurent cosets $[U^{-n}]$, and homogeneous degree submodules.
- `TauCeti.cubeIndicator`, `TauCeti.PlumbingCube.vertexFinset`,
  `TauCeti.PlumbingCube.vertexFinset_eq_vertices`, `TauCeti.PlumbingCube.InDomain`,
  `TauCeti.PlumbingCube.frontFace`, `TauCeti.PlumbingCube.eraseDirection_eq_lowerFace`,
  `TauCeti.faceSign`, `TauCeti.CubeChain`, `TauCeti.cubeChainSingle`, `TauCeti.cubeBoundary`,
  `TauCeti.cubeBoundary_comp_cubeBoundary`, `TauCeti.cubeChainComplex`: indicator vectors, domain
  containment, total faces, orientation signs, and $\mathcal{C}_*(D)$ with
  $\partial_q \circ \partial_{q+1} = 0$.
- `TauCeti.IsCompatibleWeightOn`, `TauCeti.faceDropBack`, `TauCeti.faceDropFront`,
  `TauCeti.maxVertexWeight`, `TauCeti.isCompatibleWeightOn_maxVertexWeight`,
  `TauCeti.IsCharacteristicCovector`, `TauCeti.plumbingVertexWeight`,
  `TauCeti.plumbingCubeWeight`, `TauCeti.isCompatibleWeightOn_plumbingCubeWeight`: compatible
  weights, face drops, vertex-maximum weights, characteristic covectors, and plumbing weights.
- `TauCeti.PlumbingGraph.isCharacteristicCovector_iff`,
  `TauCeti.PlumbingGraph.plumbingVertexWeight_intersectionMatrix`,
  `TauCeti.PlumbingCube.plumbingCubeWeight_intersectionMatrix`,
  `TauCeti.PlumbingCube.plumbingCubeWeight_intersectionMatrix_eq`: bridges to
  `TauCeti.PlumbingGraph`.

## References

* Itai Benjamini, Elad Tzalik, *On the Number of Shortest Paths in Graphs*, arXiv:2311.10014
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti
open CategoryTheory
/-! ### The graded $\mathbb{Z}[U]$-module $\mathcal{T}_0^+$ -/
/-- Elements of $\mathcal{T}_0^+ = \mathbb{Z}[U, U^{-1}]/(U \mathbb{Z}[U])$, represented by their
finitely supported integer coordinate sequence along $\{U^{-k}\}_{k \in \mathbb{N}}$. -/
@[ext]
structure TPlusElem where
  /-- Coordinate sequence $(x_k)_{k \in \mathbb{N}}$ along $\{U^{-k}\}_{k \in \mathbb{N}}$. -/
  coeff : ℕ →₀ ℤ

/-- Function-like coercion evaluating an element of $\mathcal{T}_0^+$ at $k \in \mathbb{N}$. -/
instance instFunLikeTPlusElem : DFunLike TPlusElem ℕ (fun _ ↦ ℤ) where
  coe x := x.coeff
  coe_injective x y h := by ext k; exact congr_fun h k

/-- Evaluating the coercion of `TPlusElem.mk f` returns `f k`. -/
@[simp, grind =] theorem TPlusElem.coe_mk (f : ℕ →₀ ℤ) (k : ℕ) :
    (TPlusElem.mk f : ℕ → ℤ) k = f k := rfl

/-- Evaluating `x.coeff` at `k` agrees with the function coercion `x k`. -/
@[simp, grind =] theorem TPlusElem.coeff_apply (x : TPlusElem) (k : ℕ) : x.coeff k = x k := rfl

/-- The zero element of $\mathcal{T}_0^+$. -/
instance instZeroTPlusElem : Zero TPlusElem := ⟨⟨0⟩⟩

/-- Pointwise addition on $\mathcal{T}_0^+$. -/
noncomputable instance instAddTPlusElem : Add TPlusElem := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

/-- Pointwise negation on $\mathcal{T}_0^+$. -/
noncomputable instance instNegTPlusElem : Neg TPlusElem := ⟨fun x ↦ ⟨-x.coeff⟩⟩

/-- Pointwise subtraction on $\mathcal{T}_0^+$. -/
noncomputable instance instSubTPlusElem : Sub TPlusElem := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

/-- Natural-number scalar multiplication on $\mathcal{T}_0^+$. -/
noncomputable instance instSMulNatTPlusElem : SMul ℕ TPlusElem := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

/-- Integer scalar multiplication on $\mathcal{T}_0^+$. -/
noncomputable instance instSMulIntTPlusElem : SMul ℤ TPlusElem := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

/-- Every coordinate of $0 \in \mathcal{T}_0^+$ is $0$. -/
@[simp, grind =] theorem TPlusElem.zero_apply (k : ℕ) : (0 : TPlusElem) k = 0 := rfl

/-- Coordinates of a sum in $\mathcal{T}_0^+$ add pointwise. -/
@[simp, grind =] theorem TPlusElem.add_apply (x y : TPlusElem) (k : ℕ) :
    (x + y) k = x k + y k := rfl

/-- Coordinates of a negation in $\mathcal{T}_0^+$ negate pointwise. -/
@[simp, grind =] theorem TPlusElem.neg_apply (x : TPlusElem) (k : ℕ) : (-x) k = -x k := rfl

/-- Coordinates of a difference in $\mathcal{T}_0^+$ subtract pointwise. -/
@[simp, grind =] theorem TPlusElem.sub_apply (x y : TPlusElem) (k : ℕ) :
    (x - y) k = x k - y k := rfl

/-- Coordinates of a natural-number scalar multiple in $\mathcal{T}_0^+$ scale pointwise. -/
@[simp, grind =] theorem TPlusElem.nsmul_apply (n : ℕ) (x : TPlusElem) (k : ℕ) :
    (n • x) k = n • x k := rfl

/-- Coordinates of an integer scalar multiple in $\mathcal{T}_0^+$ scale pointwise. -/
@[simp, grind =] theorem TPlusElem.zsmul_apply (n : ℤ) (x : TPlusElem) (k : ℕ) :
    (n • x) k = n • x k := rfl

/-- The additive commutative group structure on $\mathcal{T}_0^+$. -/
noncomputable instance instAddCommGroupTPlusElem : AddCommGroup TPlusElem :=
  Function.Injective.addCommGroup TPlusElem.coeff (fun _ _ ↦ TPlusElem.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Linear equivalence $\mathcal{T}_0^+ \simeq_{\mathbb{Z}} (\mathbb{N} \to_0 \mathbb{Z})$. -/
def tPlusCoeffLinearEquiv : TPlusElem ≃ₗ[ℤ] (ℕ →₀ ℤ) where
  toFun := TPlusElem.coeff; invFun := TPlusElem.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Applying `TauCeti.tPlusCoeffLinearEquiv` extracts `TauCeti.TPlusElem.coeff`. -/
@[simp, grind =] theorem tPlusCoeffLinearEquiv_apply (x : TPlusElem) :
    tPlusCoeffLinearEquiv x = x.coeff := rfl

/-- Applying `tPlusCoeffLinearEquiv.symm` constructs an element from its coordinate sequence. -/
@[simp, grind =] theorem tPlusCoeffLinearEquiv_symm_apply (f : ℕ →₀ ℤ) :
    tPlusCoeffLinearEquiv.symm f = ⟨f⟩ := rfl

/-- Basis generator $U^{-k} \in \mathcal{T}_0^+$ ($k \in \mathbb{N}$) of homogeneous degree $2k$. -/
noncomputable def tPlusGen (k : ℕ) : TPlusElem := ⟨Finsupp.single k 1⟩

/-- Defining formula for `TauCeti.tPlusGen`. -/
theorem tPlusGen_def (k : ℕ) : tPlusGen k = ⟨Finsupp.single k 1⟩ := rfl

/-- Evaluating `TauCeti.tPlusGen` at its own index returns $1$. -/
@[simp, grind =] theorem tPlusGen_self (k : ℕ) : tPlusGen k k = 1 := by simp [tPlusGen_def]

/-- Evaluating `TauCeti.tPlusGen` at a distinct index returns $0$. -/
theorem tPlusGen_apply_of_ne {k m : ℕ} (h : k ≠ m) : tPlusGen k m = 0 :=
  Finsupp.single_eq_of_ne h.symm

/-- Non-vacuity witness: $\mathcal{T}_0^+$ is nontrivial since $U^0 \neq 0$. -/
instance instNontrivialTPlusElem : Nontrivial TPlusElem :=
  ⟨⟨tPlusGen 0, 0, fun h ↦ by have h0 := congrArg (· 0) h; simp at h0⟩⟩

/-- The $\mathbb{Z}$-linear action of $U^a$ ($a \in \mathbb{N}$) on $\mathcal{T}_0^+$, sending
$U^{-k}$ to $U^{-(k-a)}$ when $a \le k$ and to $0$ when $k < a$. -/
noncomputable def tPlusUPow (a : ℕ) : TPlusElem →ₗ[ℤ] TPlusElem :=
  (Finsupp.linearCombination ℤ (fun k : ℕ ↦ if a ≤ k then tPlusGen (k - a) else 0)).comp
    tPlusCoeffLinearEquiv.toLinearMap

/-- Defining formula for `TauCeti.tPlusUPow`. -/
theorem tPlusUPow_def (a : ℕ) :
    tPlusUPow a =
      (Finsupp.linearCombination ℤ (fun k : ℕ ↦ if a ≤ k then tPlusGen (k - a) else 0)).comp
        tPlusCoeffLinearEquiv.toLinearMap := rfl

/-- Action of $U^a$ on the basis generator $U^{-k}$: $U^{-(k-a)}$ if $a \le k$, else $0$. -/
@[simp, grind =] theorem tPlusUPow_tPlusGen (a k : ℕ) :
    tPlusUPow a (tPlusGen k) = if a ≤ k then tPlusGen (k - a) else 0 := by
  simp [tPlusUPow_def, tPlusGen_def]

/-- Coefficient shift formula for the $U^a$-action on $\mathcal{T}_0^+$. -/
theorem tPlusUPow_apply_coeff (a k : ℕ) (x : TPlusElem) :
    tPlusUPow a x k = x (k + a) := by
  obtain ⟨f⟩ := x
  induction f using Finsupp.induction_linear with
  | zero => rfl
  | add f g hf hg =>
    have hmk : TPlusElem.mk (f + g) = TPlusElem.mk f + TPlusElem.mk g := rfl
    rw [hmk, map_add, TPlusElem.add_apply, hf, hg, TPlusElem.add_apply]
  | single m c =>
    have hsingle : TPlusElem.mk (Finsupp.single m c) = c • tPlusGen m := by
      ext i; simp [tPlusGen_def, Finsupp.single_apply]
    rw [hsingle, map_smul, TPlusElem.zsmul_apply, TPlusElem.zsmul_apply, tPlusUPow_tPlusGen]
    split_ifs with h
    · by_cases hkm : m - a = k
      · subst hkm
        have hm : m = m - a + a := (Nat.sub_add_cancel h).symm
        conv_rhs => rw [hm]
        simp
      · rw [tPlusGen_apply_of_ne hkm, tPlusGen_apply_of_ne (by omega : m ≠ k + a)]
    · simp [tPlusGen_apply_of_ne (by omega : m ≠ k + a)]

/-- At exponent $0$, the operator $U^0$ acts as the identity on $\mathcal{T}_0^+$. -/
@[simp, grind =] theorem tPlusUPow_zero : tPlusUPow 0 = LinearMap.id := by
  ext x k; simp [tPlusUPow_apply_coeff]

/-- Additivity of exponents for the $U$-action on $\mathcal{T}_0^+$. -/
theorem tPlusUPow_add (a b : ℕ) :
    tPlusUPow (a + b) = (tPlusUPow a).comp (tPlusUPow b) := by
  ext x k; simp [tPlusUPow_apply_coeff, add_assoc, add_comm a b]

private lemma tPlusUPow_one_pow (a : ℕ) : (tPlusUPow 1) ^ a = tPlusUPow a := by
  induction a with
  | zero => exact tPlusUPow_zero.symm
  | succ n ih => rw [pow_succ', ih, Module.End.mul_eq_comp, ← tPlusUPow_add, add_comm]

/-- Polynomial scalar multiplication on $\mathcal{T}_0^+$, evaluating $p(U)$ at $U^1$. -/
noncomputable instance instSMulPolynomialTPlusElem : SMul (Polynomial ℤ) TPlusElem :=
  ⟨fun p x ↦ Polynomial.aeval (tPlusUPow 1) p x⟩

private lemma polynomial_smul_def (p : Polynomial ℤ) (x : TPlusElem) :
    p • x = Polynomial.aeval (tPlusUPow 1) p x := rfl

/-- The $\mathbb{Z}[U]$-module structure on $\mathcal{T}_0^+$ via evaluation at $U^1$. -/
noncomputable instance instModulePolynomialTPlusElem : Module (Polynomial ℤ) TPlusElem where
  one_smul x := by simp [polynomial_smul_def]
  mul_smul p q x := by simp [polynomial_smul_def]
  smul_zero p := by simp [polynomial_smul_def]
  smul_add p x y := by simp [polynomial_smul_def]
  add_smul p q x := by simp [polynomial_smul_def]
  zero_smul x := by simp [polynomial_smul_def]

/-- Compatibility of integer and polynomial scalar multiplication on $\mathcal{T}_0^+$. -/
instance instIsScalarTowerIntPolynomialTPlusElem : IsScalarTower ℤ (Polynomial ℤ) TPlusElem where
  smul_assoc c p x := by simp [polynomial_smul_def]

/-- Commutativity of integer and polynomial scalar multiplication on $\mathcal{T}_0^+$. -/
instance instSMulCommClassIntPolynomialTPlusElem : SMulCommClass ℤ (Polynomial ℤ) TPlusElem where
  smul_comm c p x := by simp [polynomial_smul_def]

/-- Monomial action $X^a \cdot x$ on $\mathcal{T}_0^+$ agrees with `tPlusUPow a x`. -/
@[simp, grind =] theorem X_pow_smul_tPlusElem (a : ℕ) (x : TPlusElem) :
    (Polynomial.X ^ a : Polynomial ℤ) • x = tPlusUPow a x := by
  rw [polynomial_smul_def, map_pow, Polynomial.aeval_X, tPlusUPow_one_pow]

/-- `TauCeti.tPlusUPow` commutes with polynomial scalar multiplication on $\mathcal{T}_0^+$. -/
theorem tPlusUPow_smul_polynomial (a : ℕ) (p : Polynomial ℤ) (x : TPlusElem) :
    tPlusUPow a (p • x) = p • tPlusUPow a x := by
  rw [← X_pow_smul_tPlusElem, ← mul_smul, mul_comm, mul_smul, X_pow_smul_tPlusElem]

/-- Quotient coset $[U^{-n}] \in \mathcal{T}_0^+$ for $n \in \mathbb{Z}$, equal to $U^{-n}$ when
$0 \le n$ and to $0$ when $n < 0$. -/
noncomputable def tPlusIntGen (n : ℤ) : TPlusElem := if 0 ≤ n then tPlusGen n.toNat else 0

/-- Defining formula for `TauCeti.tPlusIntGen`. -/
theorem tPlusIntGen_def (n : ℤ) : tPlusIntGen n = if 0 ≤ n then tPlusGen n.toNat else 0 := rfl

/-- At a natural number $k$, the integer coset $[U^{-k}]$ coincides with `tPlusGen k`. -/
@[simp, grind =] theorem tPlusIntGen_natCast (k : ℕ) : tPlusIntGen (k : ℤ) = tPlusGen k := by
  simp [tPlusIntGen_def]

/-- For $n < 0$, the integer coset $[U^{-n}]$ vanishes in $\mathcal{T}_0^+$. -/
@[simp, grind =] theorem tPlusIntGen_of_neg {n : ℤ} (hn : n < 0) : tPlusIntGen n = 0 := by
  rw [tPlusIntGen_def, ite_eq_right (not_le.mpr hn)]

/-- The quotient coset $[U^{-n}] \in \mathcal{T}_0^+$ vanishes if and only if $n < 0$. -/
@[simp, grind =] theorem tPlusIntGen_eq_zero_iff (n : ℤ) : tPlusIntGen n = 0 ↔ n < 0 := by
  rw [tPlusIntGen_def]
  split_ifs with hn
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (not_lt.mpr hn)⟩
    have h1 : tPlusGen n.toNat n.toNat = (0 : TPlusElem) n.toNat := congrArg (· n.toNat) h
    rw [tPlusGen_self, TPlusElem.zero_apply] at h1; omega
  · exact ⟨fun _ ↦ not_le.mp hn, fun _ ↦ rfl⟩

/-- Applying $U^a$ to $[U^{-n}] \in \mathcal{T}_0^+$ yields $[U^{-(n - a)}]$. -/
@[simp, grind =] theorem tPlusUPow_tPlusIntGen (a : ℕ) (n : ℤ) :
    tPlusUPow a (tPlusIntGen n) = tPlusIntGen (n - a) := by
  rw [tPlusIntGen_def, tPlusIntGen_def]
  split_ifs with h1 h2 h3
  · rw [tPlusUPow_tPlusGen, ite_eq_left (by omega : a ≤ n.toNat),
      (by omega : n.toNat - a = (n - a).toNat)]
  · rw [tPlusUPow_tPlusGen]; exact ite_eq_right (by omega : ¬ a ≤ n.toNat)
  · omega
  · exact map_zero (tPlusUPow a)

/-- Homogeneous submodule of $\mathcal{T}_0^+$ of degree $m \in \mathbb{Z}$ ($2k = m$). -/
def tPlusHomogeneousSubmodule (m : ℤ) : Submodule ℤ TPlusElem where
  carrier := {x : TPlusElem | ∀ k : ℕ, 2 * (k : ℤ) ≠ m → x k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  smul_mem' c _ hx k hk := by simp [hx k hk]

/-- Membership characterization for `TauCeti.tPlusHomogeneousSubmodule`. -/
@[simp, grind =] theorem mem_tPlusHomogeneousSubmodule_iff {m : ℤ} {x : TPlusElem} :
    x ∈ tPlusHomogeneousSubmodule m ↔ ∀ k : ℕ, 2 * (k : ℤ) ≠ m → x k = 0 := Iff.rfl

/-- Every quotient coset $[U^{-n}] \in \mathcal{T}_0^+$ is homogeneous of degree $2n$. -/
theorem tPlusIntGen_mem_tPlusHomogeneousSubmodule (n : ℤ) :
    tPlusIntGen n ∈ tPlusHomogeneousSubmodule (2 * n) := by
  intro k hk; rw [tPlusIntGen_def]; split_ifs
  · exact tPlusGen_apply_of_ne (by omega)
  · rfl

/-- Applying $U^a$ shifts homogeneous degree in $\mathcal{T}_0^+$ by $-2a$. -/
theorem tPlusUPow_mem_tPlusHomogeneousSubmodule {m : ℤ} {x : TPlusElem}
    (hx : x ∈ tPlusHomogeneousSubmodule m) (a : ℕ) :
    tPlusUPow a x ∈ tPlusHomogeneousSubmodule (m - 2 * (a : ℤ)) := by
  intro k hk; rw [tPlusUPow_apply_coeff]; exact hx (k + a) (by omega)

/-! ### Cube indicator vectors, domain containment, faces, and cellular chains -/

section CubeIndicator
variable {V : Type*} [DecidableEq V]
/-- Integer indicator vector $E_I = \sum_{v \in I} E_v \in \mathbb{Z}^V$ of $I \subseteq V$. -/
def cubeIndicator (I : Finset V) : V → ℤ := ∑ v ∈ I, Pi.single v 1

/-- Defining formula for `TauCeti.cubeIndicator`. -/
theorem cubeIndicator_def (I : Finset V) : cubeIndicator I = ∑ v ∈ I, Pi.single v 1 := rfl

/-- Evaluating `cubeIndicator I` at $v$ returns $1$ if $v \in I$ and $0$ otherwise. -/
@[simp, grind =] theorem cubeIndicator_apply (I : Finset V) (v : V) :
    cubeIndicator I v = if v ∈ I then 1 else 0 := by
  simp [cubeIndicator_def, Finset.sum_apply, Pi.single_apply]

/-- The indicator vector of the empty direction set is $0$. -/
@[simp, grind =] theorem cubeIndicator_empty : cubeIndicator (∅ : Finset V) = 0 := by ext v; simp

/-- Inserting a fresh direction $v \notin I$ adds $E_v$ to `TauCeti.cubeIndicator`. -/
theorem cubeIndicator_insert {I : Finset V} {v : V} (hv : v ∉ I) :
    cubeIndicator (insert v I) = Pi.single v 1 + cubeIndicator I := by
  rw [cubeIndicator_def, cubeIndicator_def, Finset.sum_insert hv]

/-- Every coordinate of `TauCeti.cubeIndicator` is non-negative. -/
theorem cubeIndicator_nonneg (I : Finset V) (v : V) : 0 ≤ cubeIndicator I v := by
  rw [cubeIndicator_apply]; split_ifs <;> omega

/-- Adding `TauCeti.cubeIndicator` to `x` produces `TauCeti.PlumbingGraph.cubeVertex`. -/
@[simp] theorem add_cubeIndicator_eq_cubeVertex (x : V → ℤ) (I : Finset V) :
    x + cubeIndicator I = PlumbingGraph.cubeVertex x I := by
  rw [PlumbingGraph.cubeVertex_def, cubeIndicator_def]

/-- Distinct subsets of $V$ have distinct indicator vectors `TauCeti.cubeIndicator`. -/
theorem cubeIndicator_injective : Function.Injective (cubeIndicator (V := V)) := fun _ _ h ↦ by
  ext v; have hv := congr_fun h v
  simp only [cubeIndicator_apply] at hv; split_ifs at hv <;> simp_all

/-- Translating `TauCeti.cubeIndicator` by a fixed base vector $x \in \mathbb{Z}^V$ is injective. -/
theorem add_cubeIndicator_injective (x : V → ℤ) :
    Function.Injective (fun I : Finset V ↦ x + cubeIndicator I) :=
  fun _ _ h ↦ cubeIndicator_injective (add_left_cancel h)
end CubeIndicator

namespace PlumbingCube
section DecidableAndVertices
variable {V : Type*}
/-- Decidable equality on `TauCeti.PlumbingCube` from decidable equality on `V → ℤ` and `V`. -/
instance instDecidableEq [DecidableEq (V → ℤ)] [DecidableEq V] : DecidableEq (PlumbingCube V) :=
  fun c₁ c₂ ↦
    if h₁ : c₁.base = c₂.base then
      if h₂ : c₁.directions = c₂.directions then isTrue (PlumbingCube.ext h₁ h₂)
      else isFalse (fun h ↦ h₂ (congrArg PlumbingCube.directions h))
    else isFalse (fun h ↦ h₁ (congrArg PlumbingCube.base h))

section DecidableV
variable [DecidableEq V]
/-- Finite set of $2^{\dim(c)}$ vertices $\{l + E_{I'} \mid I' \subseteq I\}$ of $c = (l, I)$,
defined without requiring `DecidableEq (V → ℤ)`. -/
def vertexFinset (c : PlumbingCube V) : Finset (V → ℤ) :=
  c.directions.powerset.map
    ⟨fun I' ↦ c.base + cubeIndicator I', add_cubeIndicator_injective c.base⟩

/-- Defining formula for `TauCeti.PlumbingCube.vertexFinset`. -/
theorem vertexFinset_def (c : PlumbingCube V) :
    c.vertexFinset = c.directions.powerset.map
      ⟨fun I' ↦ c.base + cubeIndicator I', add_cubeIndicator_injective c.base⟩ := rfl

/-- Membership in `TauCeti.PlumbingCube.vertexFinset` via direction subsets. -/
@[simp, grind =] theorem mem_vertexFinset {c : PlumbingCube V} {x : V → ℤ} :
    x ∈ c.vertexFinset ↔ ∃ I' ⊆ c.directions, c.base + cubeIndicator I' = x :=
  Finset.mem_map.trans <| exists_congr fun _ ↦ and_congr_left fun _ ↦ Finset.mem_powerset

/-- Every plumbing cube $c = (l, I)$ has $2^{\dim(c)}$ vertices. -/
@[simp, grind =] theorem card_vertexFinset (c : PlumbingCube V) :
    c.vertexFinset.card = 2 ^ c.dimension := by simp [vertexFinset_def]

/-- When `V → ℤ` has decidable equality, `vertexFinset` agrees with `vertices`. -/
theorem vertexFinset_eq_vertices [DecidableEq (V → ℤ)] (c : PlumbingCube V) :
    c.vertexFinset = c.vertices := by
  ext y; rw [mem_vertexFinset, c.mem_vertices]; simp only [add_cubeIndicator_eq_cubeVertex]

/-- A plumbing cube $c = (l, I)$ lies in $D \subseteq \mathbb{Z}^V$ if $l + E_{I'} \in D$ for all
$I' \subseteq I$. -/
def InDomain (D : Set (V → ℤ)) (c : PlumbingCube V) : Prop :=
  ∀ I' ⊆ c.directions, c.base + cubeIndicator I' ∈ D

/-- Definitional characterization of `TauCeti.PlumbingCube.InDomain`. -/
@[grind =] theorem inDomain_iff (D : Set (V → ℤ)) (c : PlumbingCube V) :
    c.InDomain D ↔ ∀ I' ⊆ c.directions, c.base + cubeIndicator I' ∈ D := Iff.rfl

/-- A cube $c$ lies in $D$ iff `c.vertexFinset` is contained in $D$. -/
theorem inDomain_iff_vertexFinset_subset {D : Set (V → ℤ)} {c : PlumbingCube V} :
    c.InDomain D ↔ (c.vertexFinset : Set (V → ℤ)) ⊆ D :=
  ⟨fun hc _ hx ↦ by rcases mem_vertexFinset.mp hx with ⟨I', hI', rfl⟩; exact hc I' hI',
    fun hc I' hI' ↦ hc (mem_vertexFinset.mpr ⟨I', hI', rfl⟩)⟩

/-- Total front codimension-$1$ face $(l + E_j, I \setminus \{j\})$ of $c = (l, I)$ along $j$. -/
def frontFace (c : PlumbingCube V) (j : V) : PlumbingCube V :=
  ⟨c.base + Pi.single j 1, c.directions.erase j⟩

/-- Defining formula for `TauCeti.PlumbingCube.frontFace`. -/
theorem frontFace_def (c : PlumbingCube V) (j : V) :
    c.frontFace j = ⟨c.base + Pi.single j 1, c.directions.erase j⟩ := rfl

/-- The base vertex of `c.frontFace j` is `c.base + Pi.single j 1`. -/
@[simp, grind =] theorem frontFace_base (c : PlumbingCube V) (j : V) :
    (c.frontFace j).base = c.base + Pi.single j 1 := rfl

/-- The direction set of `c.frontFace j` is `c.directions.erase j`. -/
@[simp, grind =] theorem frontFace_directions (c : PlumbingCube V) (j : V) :
    (c.frontFace j).directions = c.directions.erase j := rfl

/-- Action of `frontFace` on a cube constructor `⟨x, S⟩`. -/
@[simp] theorem frontFace_mk (x : V → ℤ) (S : Finset V) (j : V) :
    frontFace (⟨x, S⟩ : PlumbingCube V) j = ⟨x + Pi.single j 1, S.erase j⟩ := rfl

/-- When $j \in c.\mathrm{directions}$, `frontFace` agrees with `upperFace`. -/
theorem frontFace_eq_upperFace (c : PlumbingCube V) {j : V} (hj : j ∈ c.directions) :
    c.frontFace j = c.upperFace j hj := by ext v <;> simp

/-- When $j \in c.\mathrm{directions}$, `eraseDirection` agrees with `lowerFace`. -/
theorem eraseDirection_eq_lowerFace (c : PlumbingCube V) {j : V} (hj : j ∈ c.directions) :
    c.eraseDirection j = c.lowerFace j hj := by rw [lowerFace_def]

/-- Removing a present direction decreases the dimension of `frontFace` by $1$. -/
@[simp] theorem dimension_frontFace_of_mem {c : PlumbingCube V} {j : V} (hj : j ∈ c.directions) :
    (c.frontFace j).dimension = c.dimension - 1 := by
  rw [c.frontFace_eq_upperFace hj, c.dimension_upperFace_of_mem hj]

/-- Removing a present direction decreases the dimension of `eraseDirection` by $1$. -/
@[simp] theorem dimension_eraseDirection_of_mem {c : PlumbingCube V} {j : V}
    (hj : j ∈ c.directions) : (c.eraseDirection j).dimension = c.dimension - 1 := by
  rw [c.eraseDirection_eq_lowerFace hj, c.dimension_lowerFace_of_mem hj]

/-- Front-face operators along any two directions commute. -/
theorem frontFace_frontFace (c : PlumbingCube V) (j k : V) :
    (c.frontFace k).frontFace j = (c.frontFace j).frontFace k := by
  ext v; · simp only [frontFace_base, Pi.add_apply]; ring
  · simp [Finset.erase_right_comm]

/-- Front-face and back-face (`eraseDirection`) operators commute. -/
theorem frontFace_eraseDirection (c : PlumbingCube V) (j k : V) :
    (c.frontFace j).eraseDirection k = (c.eraseDirection k).frontFace j := by
  ext v <;> simp [Finset.erase_right_comm]

/-- Back-face (`eraseDirection`) operators along any two directions commute. -/
theorem eraseDirection_eraseDirection (c : PlumbingCube V) (j k : V) :
    (c.eraseDirection k).eraseDirection j = (c.eraseDirection j).eraseDirection k := by
  ext v <;> simp [Finset.erase_right_comm]

/-- Every back face (`eraseDirection`) of a cube in $D$ lies in $D$. -/
theorem InDomain.eraseDirection {D : Set (V → ℤ)} {c : PlumbingCube V}
    (hc : c.InDomain D) (j : V) : (c.eraseDirection j).InDomain D := by
  intro I' hI'; rw [eraseDirection_directions] at hI'; rw [eraseDirection_base]
  exact hc I' (hI'.trans (Finset.erase_subset j c.directions))

/-- Every front face (`frontFace`) of a cube in $D$ along $j \in c.\mathrm{directions}$ lies in
$D$. -/
theorem InDomain.frontFace {D : Set (V → ℤ)} {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) : (c.frontFace j).InDomain D := by
  intro I' hI'; rw [frontFace_directions] at hI'; rw [frontFace_base]
  have hjI' : j ∉ I' := fun hmem ↦ Finset.notMem_erase j c.directions (hI' hmem)
  rw [show c.base + Pi.single j 1 + cubeIndicator I' = c.base + cubeIndicator (insert j I') by
    rw [cubeIndicator_insert hjI', add_assoc]]
  exact hc (insert j I') (Finset.insert_subset hj (hI'.trans (Finset.erase_subset j c.directions)))

/-- Every cube $(0, I)$ based at the origin lies in the unit box
$[0, 1]^V \subseteq \mathbb{Z}^V$. -/
theorem inDomain_Icc_zero_one (I : Finset V) :
    (⟨0, I⟩ : PlumbingCube V).InDomain (Set.Icc (0 : V → ℤ) 1) := by
  intro I' _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    (simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply, zero_add, cubeIndicator_apply]
     split_ifs <;> omega)
end DecidableV
end DecidableAndVertices
end PlumbingCube

section CubicalChains
variable {V : Type*}
/-- Orientation sign $\varepsilon(I, j) = (-1)^{|\{i \in I \mid i < j\}|} \in \{-1, +1\}$. -/
def faceSign [LinearOrder V] (I : Finset V) (j : V) : ℤ := (-1) ^ ((I.filter (· < j)).card)

/-- Defining formula for `TauCeti.faceSign`. -/
theorem faceSign_def [LinearOrder V] (I : Finset V) (j : V) :
    faceSign I j = (-1) ^ ((I.filter (· < j)).card) := rfl

/-- For $j \in c.\mathrm{directions}$, `faceSign` equals $-(-1)^{\mathrm{directionIndex}(c, j)}$. -/
theorem faceSign_eq_neg_pow_directionIndex [LinearOrder V] (c : PlumbingCube V) {j : V}
    (hj : j ∈ c.directions) :
    faceSign c.directions j = - (-1 : ℤ) ^ c.directionIndex j := by
  have hfilt : c.directions.filter (· ≤ j) = insert j (c.directions.filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hle⟩ ↦ hle.eq_or_lt.imp id (⟨hx, ·⟩),
      by rintro (rfl | ⟨hx, hlt⟩); exacts [⟨hj, le_rfl⟩, ⟨hx, hlt.le⟩]⟩
  rw [PlumbingCube.directionIndex_def, hfilt, Finset.card_insert_of_notMem (by simp), pow_succ,
    faceSign_def]; ring

/-- Anti-commutation of orientation signs across distinct directions $j \neq k$ in $I$. -/
theorem faceSign_mul_faceSign_erase_add_comm [LinearOrder V] {I : Finset V} {j k : V}
    (hj : j ∈ I) (hk : k ∈ I) (hjk : j ≠ k) :
    faceSign I j * faceSign (I.erase j) k + faceSign I k * faceSign (I.erase k) j = 0 := by
  simp only [faceSign_def]
  rw [Finset.neg_one_pow_card_filter_lt_mul_erase hj hk hjk, neg_add_cancel]

/-- Free $\mathbb{Z}$-module $\mathcal{C}_q(D)$ on $q$-cubes in $D \subseteq \mathbb{Z}^V$. -/
abbrev CubeChain [DecidableEq V] (D : Set (V → ℤ)) (q : ℕ) : Type _ :=
  {c : PlumbingCube V // c.dimension = q ∧ c.InDomain D} →₀ ℤ

/-- Embedding $c$ into $\mathcal{C}_q(D)$ when $\dim(c) = q$ and $c \subseteq D$, else $0$. -/
noncomputable def cubeChainSingle [DecidableEq V] (D : Set (V → ℤ)) (q : ℕ) (c : PlumbingCube V) :
    ℤ →ₗ[ℤ] CubeChain D q := by
  classical
  exact if h : c.dimension = q ∧ c.InDomain D then
    Finsupp.lsingle (⟨c, h⟩ : {c : PlumbingCube V // c.dimension = q ∧ c.InDomain D})
  else 0

/-- Defining formula for `TauCeti.cubeChainSingle`. -/
theorem cubeChainSingle_def [DecidableEq V] (D : Set (V → ℤ)) (q : ℕ) (c : PlumbingCube V) :
    cubeChainSingle D q c = by
      classical
      exact if h : c.dimension = q ∧ c.InDomain D then
        Finsupp.lsingle (⟨c, h⟩ : {c : PlumbingCube V // c.dimension = q ∧ c.InDomain D})
      else 0 := rfl

/-- Evaluating `TauCeti.cubeChainSingle` on a valid $q$-cube in $D$ produces `Finsupp.single`. -/
theorem cubeChainSingle_apply_of_mem [DecidableEq V] (D : Set (V → ℤ)) (q : ℕ)
    (c : PlumbingCube V) (hq : c.dimension = q) (hc : c.InDomain D) (a : ℤ) :
    cubeChainSingle D q c a = Finsupp.single ⟨c, hq, hc⟩ a := by
  classical
  rw [cubeChainSingle_def, dite_eq_left ⟨hq, hc⟩]; rfl

/-- Evaluating `TauCeti.cubeChainSingle` outside valid $q$-cubes in $D$ returns $0$. -/
theorem cubeChainSingle_apply_of_not_mem [DecidableEq V] (D : Set (V → ℤ)) (q : ℕ)
    (c : PlumbingCube V) (h : ¬ (c.dimension = q ∧ c.InDomain D)) (a : ℤ) :
    cubeChainSingle D q c a = 0 := by
  classical
  rw [cubeChainSingle_def, dite_eq_right h]; rfl

/-- Oriented cubical boundary $\partial_q : \mathcal{C}_q(D) \to \mathcal{C}_{q-1}(D)$. -/
noncomputable def cubeBoundary [LinearOrder V] (D : Set (V → ℤ)) (q : ℕ) :
    CubeChain D q →ₗ[ℤ] CubeChain D (q - 1) :=
  Finsupp.linearCombination ℤ fun c ↦
    ∑ j ∈ c.val.directions,
      (cubeChainSingle D (q - 1) (c.val.frontFace j) (faceSign c.val.directions j) -
        cubeChainSingle D (q - 1) (c.val.eraseDirection j) (faceSign c.val.directions j))

/-- Defining formula for `TauCeti.cubeBoundary`. -/
theorem cubeBoundary_def [LinearOrder V] (D : Set (V → ℤ)) (q : ℕ) :
    cubeBoundary D q =
      Finsupp.linearCombination ℤ fun c ↦
        ∑ j ∈ c.val.directions,
          (cubeChainSingle D (q - 1) (c.val.frontFace j) (faceSign c.val.directions j) -
            cubeChainSingle D (q - 1) (c.val.eraseDirection j) (faceSign c.val.directions j)) := rfl

/-- Action of `TauCeti.cubeBoundary` on a single cube generator `TauCeti.cubeChainSingle`. -/
theorem cubeBoundary_cubeChainSingle [LinearOrder V] (D : Set (V → ℤ)) (q : ℕ)
    (c : PlumbingCube V) (hq : c.dimension = q) (hc : c.InDomain D) (a : ℤ) :
    cubeBoundary D q (cubeChainSingle D q c a) =
      ∑ j ∈ c.directions,
        (cubeChainSingle D (q - 1) (c.frontFace j) (a * faceSign c.directions j) -
          cubeChainSingle D (q - 1) (c.eraseDirection j) (a * faceSign c.directions j)) := by
  have hsingle : cubeChainSingle D q c a = a • Finsupp.single ⟨c, ⟨hq, hc⟩⟩ 1 := by
    rw [cubeChainSingle_apply_of_mem D q c hq hc a, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, cubeBoundary_def, Finsupp.linearCombination_single, one_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_sub, ← LinearMap.map_smul, ← LinearMap.map_smul]; rfl

/-- Square-zero law for the oriented cubical boundary: $\partial_q \circ \partial_{q+1} = 0$. -/
theorem cubeBoundary_comp_cubeBoundary [LinearOrder V] (D : Set (V → ℤ)) (q : ℕ) :
    (cubeBoundary D q).comp (cubeBoundary D (q + 1)) = 0 := by
  let n := q + 1
  have h : (cubeBoundary D (n - 1)).comp (cubeBoundary D n) = 0 := by
    ext ⟨c, hq, hc⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    rw [← cubeChainSingle_apply_of_mem D n c hq hc 1,
      cubeBoundary_cubeChainSingle D n c hq hc 1, map_sum]
    have hstep : ∀ j ∈ c.directions,
        cubeBoundary D (n - 1)
            (cubeChainSingle D (n - 1) (c.frontFace j) (1 * faceSign c.directions j) -
              cubeChainSingle D (n - 1) (c.eraseDirection j) (1 * faceSign c.directions j)) =
          ∑ k ∈ c.directions.erase j,
            (faceSign c.directions j * faceSign (c.directions.erase j) k) •
              ((cubeChainSingle D (n - 1 - 1) ((c.frontFace j).frontFace k) 1 -
                cubeChainSingle D (n - 1 - 1) ((c.frontFace j).eraseDirection k) 1) -
              (cubeChainSingle D (n - 1 - 1) ((c.eraseDirection j).frontFace k) 1 -
                cubeChainSingle D (n - 1 - 1) ((c.eraseDirection j).eraseDirection k) 1)) := by
      intro j hj
      have hdim_f : (c.frontFace j).dimension = n - 1 := by rw [c.dimension_frontFace_of_mem hj, hq]
      have hdim_b : (c.eraseDirection j).dimension = n - 1 := by
        rw [c.dimension_eraseDirection_of_mem hj, hq]
      rw [map_sub, one_mul,
        cubeBoundary_cubeChainSingle D (n - 1) (c.frontFace j) hdim_f (hc.frontFace hj),
        cubeBoundary_cubeChainSingle D (n - 1) (c.eraseDirection j) hdim_b (hc.eraseDirection j),
        PlumbingCube.frontFace_directions, PlumbingCube.eraseDirection_directions,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [smul_sub, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hstep]
    refine Finset.sum_sum_erase_eq_zero c.directions fun j hj k hk hjk ↦ ?_
    rw [c.frontFace_frontFace j k, c.frontFace_eraseDirection k j,
      (c.frontFace_eraseDirection j k).symm, c.eraseDirection_eraseDirection j k]
    have hterm :
        (cubeChainSingle D (n - 1 - 1) ((c.frontFace j).frontFace k) 1 -
            cubeChainSingle D (n - 1 - 1) ((c.eraseDirection j).frontFace k) 1) -
          (cubeChainSingle D (n - 1 - 1) ((c.frontFace j).eraseDirection k) 1 -
            cubeChainSingle D (n - 1 - 1) ((c.eraseDirection j).eraseDirection k) 1) =
        (cubeChainSingle D (n - 1 - 1) ((c.frontFace j).frontFace k) 1 -
            cubeChainSingle D (n - 1 - 1) ((c.frontFace j).eraseDirection k) 1) -
          (cubeChainSingle D (n - 1 - 1) ((c.eraseDirection j).frontFace k) 1 -
            cubeChainSingle D (n - 1 - 1) ((c.eraseDirection j).eraseDirection k) 1) := by abel
    rw [hterm, ← add_smul, faceSign_mul_faceSign_erase_add_comm hj hk hjk, zero_smul]
  exact h

/-- Oriented cubical chain complex $\mathcal{C}_*(D)$ as a `ChainComplex` over $\mathbb{Z}$. -/
noncomputable def cubeChainComplex [LinearOrder V] (D : Set (V → ℤ)) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of ℤ (CubeChain D q))
    (fun q ↦ ModuleCat.ofHom (cubeBoundary D (q + 1)))
    (fun q ↦ by
      rw [← ModuleCat.ofHom_comp, cubeBoundary_comp_cubeBoundary D (q + 1), ModuleCat.ofHom_zero])

/-- Degree-$q$ object of `TauCeti.cubeChainComplex` is the $\mathbb{Z}$-module `CubeChain D q`. -/
@[simp, grind =] theorem cubeChainComplex_X [LinearOrder V] (D : Set (V → ℤ)) (q : ℕ) :
    (cubeChainComplex D).X q = ModuleCat.of ℤ (CubeChain D q) := rfl

/-- Differential $\partial_{q+1} : \mathcal{C}_{q+1}(D) \to \mathcal{C}_q(D)$ in degree $q + 1$. -/
@[simp, grind =] theorem cubeChainComplex_d [LinearOrder V] (D : Set (V → ℤ)) (q : ℕ) :
    (cubeChainComplex D).d (q + 1) q = ModuleCat.ofHom (cubeBoundary D (q + 1)) := by
  simp [cubeChainComplex]
end CubicalChains

/-! ### Compatible cube weights, vertex-maximum weights, and plumbing weights -/

section CompatibleWeights
variable {V : Type*}
/-- Compatibility of a cube weight $w$ on $D \subseteq \mathbb{Z}^V$:
finite $0$-cube sublevels and face monotonicity $w(\partial_j^\pm(c)) \le w(c)$ for $j \in I$. -/
def IsCompatibleWeightOn [DecidableEq V] (D : Set (V → ℤ)) (w : PlumbingCube V → ℤ) : Prop :=
  (∀ k : ℤ, {x : V → ℤ | x ∈ D ∧ w ⟨x, ∅⟩ ≤ k}.Finite) ∧
    ∀ c : PlumbingCube V, c.InDomain D →
      ∀ j ∈ c.directions, w (c.eraseDirection j) ≤ w c ∧ w (c.frontFace j) ≤ w c

/-- Definitional characterization of `TauCeti.IsCompatibleWeightOn`. -/
@[grind =] theorem isCompatibleWeightOn_iff [DecidableEq V] (D : Set (V → ℤ))
    (w : PlumbingCube V → ℤ) :
    IsCompatibleWeightOn D w ↔
      (∀ k : ℤ, {x : V → ℤ | x ∈ D ∧ w ⟨x, ∅⟩ ≤ k}.Finite) ∧
        ∀ c : PlumbingCube V, c.InDomain D →
          ∀ j ∈ c.directions, w (c.eraseDirection j) ≤ w c ∧ w (c.frontFace j) ≤ w c := Iff.rfl

/-- Back-face weight monotonicity for a compatible cube weight system on $D$. -/
theorem IsCompatibleWeightOn.eraseDirection_le [DecidableEq V] {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) :
    w (c.eraseDirection j) ≤ w c := (hw.2 c hc j hj).1

/-- Front-face weight monotonicity for a compatible cube weight system on $D$. -/
theorem IsCompatibleWeightOn.frontFace_le [DecidableEq V] {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) {j : V} (hj : j ∈ c.directions) :
    w (c.frontFace j) ≤ w c := (hw.2 c hc j hj).2

/-- Base $0$-cube $(c.\mathrm{base}, \emptyset)$ of $c \subseteq D$ has weight at most $w(c)$. -/
theorem IsCompatibleWeightOn.base_empty_le [DecidableEq V] {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {c : PlumbingCube V}
    (hc : c.InDomain D) : w ⟨c.base, ∅⟩ ≤ w c := by
  rcases c with ⟨l, I⟩
  induction I using Finset.induction_on with
  | empty => exact le_rfl
  | insert j s hj ih =>
    have hc_back : (PlumbingCube.mk l s).InDomain D := by
      simpa [Finset.erase_insert hj] using hc.eraseDirection j
    have hstep : w ⟨l, s⟩ ≤ w ⟨l, insert j s⟩ := by
      simpa [Finset.erase_insert hj] using hw.eraseDirection_le hc (Finset.mem_insert_self j s)
    exact (ih hc_back).trans hstep

/-- On any finite domain $D \subseteq \mathbb{Z}^V$, the cube dimension $c \mapsto \dim(c)$ is a
compatible cube weight system. -/
theorem isCompatibleWeightOn_dimension [DecidableEq V] {D : Set (V → ℤ)} (hD : D.Finite) :
    IsCompatibleWeightOn D (fun c ↦ (c.dimension : ℤ)) := by
  refine ⟨fun _ ↦ hD.subset fun _ hx ↦ hx.1, fun c _ j hj ↦ ?_⟩
  refine ⟨Nat.cast_le.mpr ?_, Nat.cast_le.mpr ?_⟩
  · rw [c.dimension_eraseDirection_of_mem hj]; exact Nat.sub_le _ _
  · rw [c.dimension_frontFace_of_mem hj]; exact Nat.sub_le _ _

/-- Non-negative weight drop $\max(w(c) - w(\partial_j^-(c)), 0)$ to the back face. -/
def faceDropBack [DecidableEq V] (w : PlumbingCube V → ℤ) (c : PlumbingCube V) (j : V) : ℕ :=
  (w c - w (c.eraseDirection j)).toNat

/-- Defining formula for `TauCeti.faceDropBack`. -/
theorem faceDropBack_def [DecidableEq V] (w : PlumbingCube V → ℤ) (c : PlumbingCube V) (j : V) :
    faceDropBack w c j = (w c - w (c.eraseDirection j)).toNat := rfl

/-- Non-negative weight drop $\max(w(c) - w(\partial_j^+(c)), 0)$ to the front face. -/
def faceDropFront [DecidableEq V] (w : PlumbingCube V → ℤ) (c : PlumbingCube V) (j : V) : ℕ :=
  (w c - w (c.frontFace j)).toNat

/-- Defining formula for `TauCeti.faceDropFront`. -/
theorem faceDropFront_def [DecidableEq V] (w : PlumbingCube V → ℤ) (c : PlumbingCube V) (j : V) :
    faceDropFront w c j = (w c - w (c.frontFace j)).toNat := rfl

/-- For $w(\partial_j^-(c)) \le w(c)$, `faceDropBack` casts to $w(c) - w(\partial_j^-(c))$. -/
@[simp] theorem natCast_faceDropBack_of_le [DecidableEq V] {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j : V} (hle : w (c.eraseDirection j) ≤ w c) :
    (faceDropBack w c j : ℤ) = w c - w (c.eraseDirection j) := by rw [faceDropBack_def]; omega

/-- For $w(\partial_j^+(c)) \le w(c)$, `faceDropFront` casts to $w(c) - w(\partial_j^+(c))$. -/
@[simp] theorem natCast_faceDropFront_of_le [DecidableEq V] {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j : V} (hle : w (c.frontFace j) ≤ w c) :
    (faceDropFront w c j : ℤ) = w c - w (c.frontFace j) := by rw [faceDropFront_def]; omega

/-- Commutativity of total weight drops along two back-face steps. -/
theorem faceDropBack_add_eraseDirection [DecidableEq V] {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j k : V} (hj : w (c.eraseDirection j) ≤ w c)
    (hjk : w ((c.eraseDirection j).eraseDirection k) ≤ w (c.eraseDirection j))
    (hk : w (c.eraseDirection k) ≤ w c)
    (hkj : w ((c.eraseDirection k).eraseDirection j) ≤ w (c.eraseDirection k)) :
    faceDropBack w c j + faceDropBack w (c.eraseDirection j) k =
      faceDropBack w c k + faceDropBack w (c.eraseDirection k) j := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [natCast_faceDropBack_of_le hj, natCast_faceDropBack_of_le hjk,
    natCast_faceDropBack_of_le hk, natCast_faceDropBack_of_le hkj,
    c.eraseDirection_eraseDirection j k]; ring

/-- Commutativity of total weight drops along two front-face steps. -/
theorem faceDropFront_add_frontFace [DecidableEq V] {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j k : V} (hj : w (c.frontFace j) ≤ w c)
    (hjk : w ((c.frontFace j).frontFace k) ≤ w (c.frontFace j))
    (hk : w (c.frontFace k) ≤ w c)
    (hkj : w ((c.frontFace k).frontFace j) ≤ w (c.frontFace k)) :
    faceDropFront w c j + faceDropFront w (c.frontFace j) k =
      faceDropFront w c k + faceDropFront w (c.frontFace k) j := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [natCast_faceDropFront_of_le hj, natCast_faceDropFront_of_le hjk,
    natCast_faceDropFront_of_le hk, natCast_faceDropFront_of_le hkj,
    c.frontFace_frontFace j k]; ring

/-- Commutativity of total weight drops across a back-face step followed by a front-face step. -/
theorem faceDropFront_add_eraseDirection [DecidableEq V] {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j k : V} (hj : w (c.eraseDirection j) ≤ w c)
    (hjk : w ((c.eraseDirection j).frontFace k) ≤ w (c.eraseDirection j))
    (hk : w (c.frontFace k) ≤ w c)
    (hkj : w ((c.frontFace k).eraseDirection j) ≤ w (c.frontFace k)) :
    faceDropBack w c j + faceDropFront w (c.eraseDirection j) k =
      faceDropFront w c k + faceDropBack w (c.frontFace k) j := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [natCast_faceDropBack_of_le hj, natCast_faceDropFront_of_le hjk,
    natCast_faceDropFront_of_le hk, natCast_faceDropBack_of_le hkj,
    c.frontFace_eraseDirection k j]; ring

/-- Commutativity of total weight drops across a front-face step followed by a back-face step. -/
theorem faceDropBack_add_frontFace [DecidableEq V] {w : PlumbingCube V → ℤ}
    {c : PlumbingCube V} {j k : V} (hj : w (c.frontFace j) ≤ w c)
    (hjk : w ((c.frontFace j).eraseDirection k) ≤ w (c.frontFace j))
    (hk : w (c.eraseDirection k) ≤ w c)
    (hkj : w ((c.eraseDirection k).frontFace j) ≤ w (c.eraseDirection k)) :
    faceDropFront w c j + faceDropBack w (c.frontFace j) k =
      faceDropBack w c k + faceDropFront w (c.eraseDirection k) j :=
  (faceDropFront_add_eraseDirection hk hkj hj hjk).symm

/-- Vertex-maximum weight system $w_{\max}(l, I) := \max_{I' \subseteq I} w_0(l + E_{I'})$ induced
by $w_0 : \mathbb{Z}^V \to \mathbb{Z}$. -/
def maxVertexWeight [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (c : PlumbingCube V) : ℤ :=
  c.directions.powerset.sup' (Finset.powerset_nonempty c.directions)
    (fun I' ↦ w₀ (c.base + cubeIndicator I'))

/-- Defining formula for `TauCeti.maxVertexWeight`. -/
theorem maxVertexWeight_def [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (c : PlumbingCube V) :
    maxVertexWeight w₀ c =
      c.directions.powerset.sup' (Finset.powerset_nonempty c.directions)
        (fun I' ↦ w₀ (c.base + cubeIndicator I')) := rfl

/-- On a $0$-cube $(x, \emptyset)$, `TauCeti.maxVertexWeight` evaluates to $w_0(x)$. -/
@[simp, grind =] theorem maxVertexWeight_empty [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (x : V → ℤ) :
    maxVertexWeight w₀ ⟨x, ∅⟩ = w₀ x := by simp [maxVertexWeight_def]

/-- Every vertex $c.\mathrm{base} + E_{I'}$ ($I' \subseteq c.\mathrm{directions}$) has weight at
most `TauCeti.maxVertexWeight`. -/
theorem le_maxVertexWeight_of_subset [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (c : PlumbingCube V)
    {I' : Finset V} (hI' : I' ⊆ c.directions) :
    w₀ (c.base + cubeIndicator I') ≤ maxVertexWeight w₀ c :=
  Finset.le_sup' (fun J ↦ w₀ (c.base + cubeIndicator J)) (Finset.mem_powerset.mpr hI')

/-- `TauCeti.maxVertexWeight` is attained on `c.directions.powerset`. -/
theorem exists_mem_powerset_eq_maxVertexWeight [DecidableEq V] (w₀ : (V → ℤ) → ℤ)
    (c : PlumbingCube V) :
    ∃ I' ∈ c.directions.powerset, w₀ (c.base + cubeIndicator I') = maxVertexWeight w₀ c := by
  obtain ⟨I', hI', hsup⟩ := Finset.exists_mem_eq_sup' (Finset.powerset_nonempty c.directions)
    (fun I' ↦ w₀ (c.base + cubeIndicator I'))
  exact ⟨I', hI', hsup.symm⟩

/-- Upper-bound characterization of `TauCeti.maxVertexWeight`. -/
theorem maxVertexWeight_le_iff [DecidableEq V] {w₀ : (V → ℤ) → ℤ} {c : PlumbingCube V} {n : ℤ} :
    maxVertexWeight w₀ c ≤ n ↔ ∀ I' ⊆ c.directions, w₀ (c.base + cubeIndicator I') ≤ n := by
  rw [maxVertexWeight_def, Finset.sup'_le_iff]
  exact forall_congr' fun _ ↦ imp_congr_left Finset.mem_powerset

/-- Subtracting $m \in \mathbb{Z}$ from $w_0$ subtracts $m$ from `maxVertexWeight`. -/
theorem maxVertexWeight_sub_const [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (m : ℤ)
    (c : PlumbingCube V) :
    maxVertexWeight (fun x ↦ w₀ x - m) c = maxVertexWeight w₀ c - m := by
  apply le_antisymm
  · rw [maxVertexWeight_le_iff]
    exact fun I' hI' ↦ sub_le_sub_right (le_maxVertexWeight_of_subset w₀ c hI') m
  · rw [sub_le_iff_le_add, maxVertexWeight_le_iff]
    intro I' hI'; have hle := le_maxVertexWeight_of_subset (fun x ↦ w₀ x - m) c hI'; linarith

/-- Adding $m \in \mathbb{Z}$ to $w_0$ adds $m$ to `maxVertexWeight`. -/
theorem maxVertexWeight_add_const [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (m : ℤ)
    (c : PlumbingCube V) :
    maxVertexWeight (fun x ↦ w₀ x + m) c = maxVertexWeight w₀ c + m := by
  simpa [sub_neg_eq_add] using maxVertexWeight_sub_const w₀ (-m) c

/-- Back-face monotonicity of `TauCeti.maxVertexWeight`. -/
theorem maxVertexWeight_eraseDirection_le [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (c : PlumbingCube V)
    (j : V) : maxVertexWeight w₀ (c.eraseDirection j) ≤ maxVertexWeight w₀ c := by
  rw [maxVertexWeight_le_iff]; intro I' hI'
  rw [PlumbingCube.eraseDirection_directions] at hI'; rw [PlumbingCube.eraseDirection_base]
  exact le_maxVertexWeight_of_subset w₀ c (hI'.trans (Finset.erase_subset j c.directions))

/-- Front-face monotonicity of `TauCeti.maxVertexWeight` along $j \in c.\mathrm{directions}$. -/
theorem maxVertexWeight_frontFace_le [DecidableEq V] (w₀ : (V → ℤ) → ℤ) (c : PlumbingCube V)
    {j : V} (hj : j ∈ c.directions) :
    maxVertexWeight w₀ (c.frontFace j) ≤ maxVertexWeight w₀ c := by
  rw [maxVertexWeight_le_iff]; intro I' hI'
  rw [PlumbingCube.frontFace_directions] at hI'
  have hjI' : j ∉ I' := fun hmem ↦ Finset.notMem_erase j c.directions (hI' hmem)
  rw [show (c.frontFace j).base + cubeIndicator I' = c.base + cubeIndicator (insert j I') by
    rw [PlumbingCube.frontFace_base, cubeIndicator_insert hjI', add_assoc]]
  exact le_maxVertexWeight_of_subset w₀ c
    (Finset.insert_subset hj (hI'.trans (Finset.erase_subset j c.directions)))

/-- Any $0$-cube weight $w_0$ with finite sublevel sets on $D$ induces a compatible weight system
via `TauCeti.maxVertexWeight`. -/
theorem isCompatibleWeightOn_maxVertexWeight [DecidableEq V] {D : Set (V → ℤ)}
    {w₀ : (V → ℤ) → ℤ} (hfin : ∀ k : ℤ, {x : V → ℤ | x ∈ D ∧ w₀ x ≤ k}.Finite) :
    IsCompatibleWeightOn D (maxVertexWeight w₀) :=
  ⟨fun k ↦ by simpa [maxVertexWeight_empty] using hfin k,
    fun c _ j hj ↦ ⟨maxVertexWeight_eraseDirection_le w₀ c j, maxVertexWeight_frontFace_le w₀ c hj⟩⟩

/-- Characteristic covector condition for a symmetric matrix $I \in \mathbb{Z}^{V \times V}$:
$I^T = I$ and $I_{u, u} + k_u$ is even for every $u \in V$. -/
def IsCharacteristicCovector (I : Matrix V V ℤ) (k : V → ℤ) : Prop :=
  I.IsSymm ∧ ∀ u : V, Even (I u u + k u)

/-- Definitional characterization of `TauCeti.IsCharacteristicCovector`. -/
@[grind =] theorem isCharacteristicCovector_iff (I : Matrix V V ℤ) (k : V → ℤ) :
    IsCharacteristicCovector I k ↔ I.IsSymm ∧ ∀ u : V, Even (I u u + k u) := Iff.rfl

/-- For any characteristic covector $k$ of $I$, $\sum_{u, v} x_u I_{u,v} x_v + \sum_u k_u x_u$ is
divisible by $2$. -/
theorem IsCharacteristicCovector.dvd_two_plumbing_num [Fintype V] {I : Matrix V V ℤ} {k : V → ℤ}
    (hIk : IsCharacteristicCovector I k) (x : V → ℤ) :
    2 ∣ ((∑ u : V, ∑ v : V, x u * I u v * x v) + ∑ u : V, k u * x u) := by
  classical
  have hsplit : (∑ u : V, ∑ v : V, x u * I u v * x v) + ∑ u : V, k u * x u =
      (∑ u : V, (x u * I u u * x u + k u * x u)) +
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, x u * I u v * x v := by
    have hdiag : ∀ u : V, ∑ v : V, x u * I u v * x v =
        x u * I u u * x u + ∑ v ∈ Finset.univ.erase u, x u * I u v * x v :=
      fun u ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)).symm
    simp_rw [hdiag, Finset.sum_add_distrib]; ring
  rw [hsplit]
  refine dvd_add (Finset.dvd_sum fun u _ ↦ even_iff_two_dvd.mp ?_)
    (even_iff_two_dvd.mp <|
      Finset.even_sum_sum_erase Finset.univ fun u _ v _ ↦ by rw [hIk.1.apply u v]; ring)
  rw [show x u * I u u * x u + k u * x u =
      I u u * (x u * (x u - 1)) + (I u u + k u) * x u by ring]
  exact ((Int.even_mul_pred_self (x u)).mul_left (I u u)).add ((hIk.2 u).mul_right (x u))

/-- Quadratic Riemann–Roch plumbing vertex weight
$\chi_{I, k}(x) = -\bigl(\sum_{u, v} x_u I_{u,v} x_v + \sum_u k_u x_u\bigr) / 2$. -/
def plumbingVertexWeight [Fintype V] (I : Matrix V V ℤ) (k : V → ℤ) (x : V → ℤ) : ℤ :=
  -(((∑ u : V, ∑ v : V, x u * I u v * x v) + ∑ u : V, k u * x u) / 2)

/-- Defining formula for `TauCeti.plumbingVertexWeight`. -/
theorem plumbingVertexWeight_def [Fintype V] (I : Matrix V V ℤ) (k : V → ℤ) (x : V → ℤ) :
    plumbingVertexWeight I k x =
      -(((∑ u : V, ∑ v : V, x u * I u v * x v) + ∑ u : V, k u * x u) / 2) := rfl

/-- Exact doubling formula
$2 \chi_{I, k}(x) = -\bigl(\sum_{u,v} x_u I_{u,v} x_v + \sum_u k_u x_u\bigr)$ for characteristic
$k$. -/
theorem IsCharacteristicCovector.two_mul_plumbingVertexWeight [Fintype V] {I : Matrix V V ℤ}
    {k : V → ℤ} (hIk : IsCharacteristicCovector I k) (x : V → ℤ) :
    2 * plumbingVertexWeight I k x =
      -((∑ u : V, ∑ v : V, x u * I u v * x v) + ∑ u : V, k u * x u) := by
  rw [plumbingVertexWeight_def, mul_neg, Int.mul_ediv_cancel' (hIk.dvd_two_plumbing_num x)]

/-- At the origin $x = 0$, the plumbing vertex weight vanishes: $\chi_{I, k}(0) = 0$. -/
@[simp, grind =] theorem plumbingVertexWeight_zero [Fintype V] (I : Matrix V V ℤ) (k : V → ℤ) :
    plumbingVertexWeight I k 0 = 0 := by simp [plumbingVertexWeight_def]

/-- Quadratic shift law for `TauCeti.plumbingVertexWeight` on $x + y$. -/
theorem IsCharacteristicCovector.plumbingVertexWeight_add [Fintype V] {I : Matrix V V ℤ}
    {k : V → ℤ} (hIk : IsCharacteristicCovector I k) (x y : V → ℤ) :
    plumbingVertexWeight I k (x + y) =
      plumbingVertexWeight I k x + plumbingVertexWeight I (k + (2 : ℤ) • I.mulVec x) y := by
  have hdot : ∀ {k' : V → ℤ}, IsCharacteristicCovector I k' → ∀ z : V → ℤ,
      2 * plumbingVertexWeight I k' z = - (dotProduct z (I.mulVec z) + dotProduct k' z) :=
    fun hk' z ↦ by
      rw [hk'.two_mul_plumbingVertexWeight z]; congr 1; congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hIk' : IsCharacteristicCovector I (k + (2 : ℤ) • I.mulVec x) :=
    ⟨hIk.1, fun u ↦ by
      rcases hIk.2 u with ⟨r, hr⟩
      exact ⟨r + I.mulVec x u, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega⟩⟩
  have h1 := hdot hIk (x + y); have h2 := hdot hIk x; have h3 := hdot hIk' y
  have hsymm : dotProduct x (I.mulVec y) = dotProduct y (I.mulVec x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hIk.1.eq, dotProduct_comm]
  have hquad : dotProduct (x + y) (I.mulVec (x + y)) =
      dotProduct x (I.mulVec x) + 2 * dotProduct (I.mulVec x) y + dotProduct y (I.mulVec y) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsymm,
      dotProduct_comm y (I.mulVec x)]; ring
  have hlin : dotProduct k (x + y) = dotProduct k x + dotProduct k y := dotProduct_add k x y
  have hlin' : dotProduct (k + (2 : ℤ) • I.mulVec x) y =
      dotProduct k y + 2 * dotProduct (I.mulVec x) y := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  omega

/-- Plumbing cube weight $w_{I, k}(l, J) = \max_{J' \subseteq J} \chi_{I, k}(l + E_{J'})$. -/
def plumbingCubeWeight [Fintype V] [DecidableEq V] (I : Matrix V V ℤ) (k : V → ℤ)
    (c : PlumbingCube V) : ℤ := maxVertexWeight (plumbingVertexWeight I k) c

/-- Defining formula for `TauCeti.plumbingCubeWeight`. -/
theorem plumbingCubeWeight_def [Fintype V] [DecidableEq V] (I : Matrix V V ℤ) (k : V → ℤ)
    (c : PlumbingCube V) :
    plumbingCubeWeight I k c = maxVertexWeight (plumbingVertexWeight I k) c := rfl

/-- On a $0$-cube $(x, \emptyset)$, `plumbingCubeWeight` equals `plumbingVertexWeight`. -/
@[simp, grind =] theorem plumbingCubeWeight_empty [Fintype V] [DecidableEq V] (I : Matrix V V ℤ)
    (k : V → ℤ) (x : V → ℤ) :
    plumbingCubeWeight I k ⟨x, ∅⟩ = plumbingVertexWeight I k x :=
  maxVertexWeight_empty (plumbingVertexWeight I k) x

/-- Every vertex $c.\mathrm{base} + E_{I'}$ ($I' \subseteq c.\mathrm{directions}$) has plumbing
vertex weight at most `TauCeti.plumbingCubeWeight`. -/
theorem le_plumbingCubeWeight_of_subset [Fintype V] [DecidableEq V] (I : Matrix V V ℤ)
    (k : V → ℤ) (c : PlumbingCube V) {I' : Finset V} (hI' : I' ⊆ c.directions) :
    plumbingVertexWeight I k (c.base + cubeIndicator I') ≤ plumbingCubeWeight I k c :=
  le_maxVertexWeight_of_subset (plumbingVertexWeight I k) c hI'

/-- Upper-bound characterization of `TauCeti.plumbingCubeWeight`. -/
theorem plumbingCubeWeight_le_iff [Fintype V] [DecidableEq V] {I : Matrix V V ℤ} {k : V → ℤ}
    {c : PlumbingCube V} {n : ℤ} :
    plumbingCubeWeight I k c ≤ n ↔
      ∀ I' ⊆ c.directions, plumbingVertexWeight I k (c.base + cubeIndicator I') ≤ n :=
  maxVertexWeight_le_iff

/-- `TauCeti.plumbingCubeWeight` is attained on `c.directions.powerset`. -/
theorem exists_mem_powerset_eq_plumbingCubeWeight [Fintype V] [DecidableEq V] (I : Matrix V V ℤ)
    (k : V → ℤ) (c : PlumbingCube V) :
    ∃ I' ∈ c.directions.powerset,
      plumbingVertexWeight I k (c.base + cubeIndicator I') = plumbingCubeWeight I k c :=
  exists_mem_powerset_eq_maxVertexWeight (plumbingVertexWeight I k) c

/-- Back-face monotonicity of `TauCeti.plumbingCubeWeight`. -/
theorem plumbingCubeWeight_eraseDirection_le [Fintype V] [DecidableEq V] (I : Matrix V V ℤ)
    (k : V → ℤ) (c : PlumbingCube V) (j : V) :
    plumbingCubeWeight I k (c.eraseDirection j) ≤ plumbingCubeWeight I k c :=
  maxVertexWeight_eraseDirection_le (plumbingVertexWeight I k) c j

/-- Front-face monotonicity of `TauCeti.plumbingCubeWeight` along $j \in c.\mathrm{directions}$. -/
theorem plumbingCubeWeight_frontFace_le [Fintype V] [DecidableEq V] (I : Matrix V V ℤ)
    (k : V → ℤ) (c : PlumbingCube V) {j : V} (hj : j ∈ c.directions) :
    plumbingCubeWeight I k (c.frontFace j) ≤ plumbingCubeWeight I k c :=
  maxVertexWeight_frontFace_le (plumbingVertexWeight I k) c hj

/-- Casting `faceDropBack` of `plumbingCubeWeight` to $\mathbb{Z}$ recovers the exact weight
difference along any direction $j \in V$. -/
@[simp] theorem natCast_faceDropBack_plumbingCubeWeight [Fintype V] [DecidableEq V]
    (I : Matrix V V ℤ) (k : V → ℤ) (c : PlumbingCube V) (j : V) :
    (faceDropBack (plumbingCubeWeight I k) c j : ℤ) =
      plumbingCubeWeight I k c - plumbingCubeWeight I k (c.eraseDirection j) :=
  natCast_faceDropBack_of_le (plumbingCubeWeight_eraseDirection_le I k c j)

/-- Casting `faceDropFront` of `plumbingCubeWeight` to $\mathbb{Z}$ recovers the exact weight
difference along any present direction $j \in c.\mathrm{directions}$. -/
@[simp] theorem natCast_faceDropFront_plumbingCubeWeight [Fintype V] [DecidableEq V]
    (I : Matrix V V ℤ) (k : V → ℤ) (c : PlumbingCube V) {j : V} (hj : j ∈ c.directions) :
    (faceDropFront (plumbingCubeWeight I k) c j : ℤ) =
      plumbingCubeWeight I k c - plumbingCubeWeight I k (c.frontFace j) :=
  natCast_faceDropFront_of_le (plumbingCubeWeight_frontFace_le I k c hj)

/-- Whenever `plumbingVertexWeight` has finite sublevel sets on $D$, `plumbingCubeWeight` is a
compatible cube weight system on $D$. -/
theorem isCompatibleWeightOn_plumbingCubeWeight [Fintype V] [DecidableEq V] {D : Set (V → ℤ)}
    (I : Matrix V V ℤ) (k : V → ℤ)
    (hfin : ∀ N : ℤ, {x : V → ℤ | x ∈ D ∧ plumbingVertexWeight I k x ≤ N}.Finite) :
    IsCompatibleWeightOn D (plumbingCubeWeight I k) :=
  isCompatibleWeightOn_maxVertexWeight hfin
end CompatibleWeights

/-! ### Bridges to `TauCeti.PlumbingGraph` and `TauCeti.PlumbingCube` -/

namespace PlumbingGraph
/-- On `P.intersectionMatrix`, `IsCharacteristicCovector` coincides with
`PlumbingGraph.IsCharacteristicVector`. -/
theorem isCharacteristicCovector_iff {V : Type*} [DecidableEq V]
    (P : PlumbingGraph V) (k : V → ℤ) :
    IsCharacteristicCovector P.intersectionMatrix k ↔ P.IsCharacteristicVector k := by
  rw [TauCeti.isCharacteristicCovector_iff, P.isCharacteristicVector_iff]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun hk ↦ ⟨P.intersectionMatrix_isSymm, fun u ↦ ?_⟩⟩
  · rcases h v with ⟨m, hm⟩; rw [P.intersectionMatrix_diag] at hm
    exact Int.modEq_iff_dvd.mpr ⟨P.weight v - m, by omega⟩
  · rw [P.intersectionMatrix_diag]; rcases Int.modEq_iff_dvd.mp (hk u) with ⟨m, hm⟩
    exact ⟨P.weight u - m, by omega⟩

/-- On `P.intersectionMatrix`, `plumbingVertexWeight` agrees with
`PlumbingGraph.characteristicWeight`. -/
@[simp] theorem plumbingVertexWeight_intersectionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (x : V → ℤ) :
    plumbingVertexWeight P.intersectionMatrix k.val x = P.characteristicWeight k x := by
  have h₁ := ((P.isCharacteristicCovector_iff k.val).mpr k.property).two_mul_plumbingVertexWeight x
  have h₂ := P.two_mul_characteristicWeight k x
  rw [P.characteristicWeightNumerator_def, P.intersectionForm_apply] at h₂; omega
end PlumbingGraph

namespace PlumbingCube
/-- On `P.intersectionMatrix`, `plumbingCubeWeight` agrees with
`PlumbingCube.characteristicWeight`. -/
@[simp] theorem plumbingCubeWeight_intersectionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (c : PlumbingCube V) :
    plumbingCubeWeight P.intersectionMatrix k.val c =
      PlumbingCube.characteristicWeight P k c := by
  classical
  rw [plumbingCubeWeight_def, PlumbingCube.characteristicWeight_def]
  apply le_antisymm
  · rw [maxVertexWeight_le_iff]; intro I' hI'
    rw [P.plumbingVertexWeight_intersectionMatrix k, add_cubeIndicator_eq_cubeVertex]
    exact P.characteristicWeight_cubeVertex_le_characteristicCubeWeight k hI' c.base
  · rw [P.characteristicCubeWeight_le_iff]; intro y hy
    obtain ⟨I', hI', rfl⟩ := (PlumbingGraph.mem_cubeVertices c.base c.directions y).mp hy
    rw [← add_cubeIndicator_eq_cubeVertex, ← P.plumbingVertexWeight_intersectionMatrix k]
    exact le_maxVertexWeight_of_subset (plumbingVertexWeight P.intersectionMatrix k.val) c hI'

/-- Functional form of `TauCeti.PlumbingCube.plumbingCubeWeight_intersectionMatrix`:
`plumbingCubeWeight P.intersectionMatrix k.val` equals `PlumbingCube.characteristicWeight P k`. -/
theorem plumbingCubeWeight_intersectionMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    plumbingCubeWeight P.intersectionMatrix k.val = PlumbingCube.characteristicWeight P k :=
  funext fun c ↦ plumbingCubeWeight_intersectionMatrix P k c
end PlumbingCube

/-! ### Non-vacuity and non-tautology witnesses on `Fin 2` -/

section Examples
/-- Non-vacuity witness: on $\{0, 1\}$, the full $2$-cube $(0, \{0, 1\})$ lies in $[0, (1, 1)]$. -/
theorem exists_inDomain_fin_two :
    ∃ c : PlumbingCube (Fin 2), c.InDomain (Set.Icc (0 : Fin 2 → ℤ) 1) :=
  ⟨⟨0, Finset.univ⟩, PlumbingCube.inDomain_Icc_zero_one Finset.univ⟩

/-- Non-tautology witness: on $\{0, 1\}$, $((2, 2), \emptyset)$ does not lie in $[0, (1, 1)]$. -/
theorem exists_not_inDomain_fin_two :
    ∃ c : PlumbingCube (Fin 2), ¬ c.InDomain (Set.Icc (0 : Fin 2 → ℤ) 1) := by
  refine ⟨⟨fun _ ↦ 2, ∅⟩, fun hc ↦ ?_⟩
  have hmem := (hc ∅ (Finset.Subset.refl ∅)).2 0; simp at hmem

/-- Non-vacuity witness: $w(c) = \dim(c)$ is compatible on $[0, (1, 1)] \subseteq \mathbb{Z}^2$. -/
theorem exists_isCompatibleWeightOn_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ,
      IsCompatibleWeightOn (Set.Icc (0 : Fin 2 → ℤ) 1) w :=
  ⟨fun c ↦ (c.dimension : ℤ), isCompatibleWeightOn_dimension <|
    (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc (0 : ℤ) 1).subset
      fun _ hx i _ ↦ ⟨hx.1 i, hx.2 i⟩⟩

/-- Non-tautology witness: $w(c) = -\dim(c)$ is not compatible on $[0, (1, 1)]$. -/
theorem exists_not_isCompatibleWeightOn_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ,
      ¬ IsCompatibleWeightOn (Set.Icc (0 : Fin 2 → ℤ) 1) w := by
  refine ⟨fun c ↦ - (c.dimension : ℤ), fun hw ↦ ?_⟩
  have hle := hw.eraseDirection_le (PlumbingCube.inDomain_Icc_zero_one ({0} : Finset (Fin 2)))
    (Finset.mem_singleton_self (0 : Fin 2))
  simp at hle

/-- Non-vacuity witness: the $A_2$ Cartan matrix and $k = 0$ satisfy `IsCharacteristicCovector`. -/
theorem exists_isCharacteristicCovector_fin_two :
    ∃ (I : Matrix (Fin 2) (Fin 2) ℤ) (k : Fin 2 → ℤ), IsCharacteristicCovector I k := by
  refine ⟨a2Plumbing.intersectionMatrix, 0, a2Plumbing.intersectionMatrix_isSymm, fun u ↦ ?_⟩
  rw [a2Plumbing_intersectionMatrix]; fin_cases u <;> exact ⟨-1, rfl⟩

/-- Non-tautology witness: the zero matrix and $k = 1$ fail `IsCharacteristicCovector`. -/
theorem exists_not_isCharacteristicCovector_fin_two :
    ∃ (I : Matrix (Fin 2) (Fin 2) ℤ) (k : Fin 2 → ℤ), ¬ IsCharacteristicCovector I k := by
  refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := h.2 0; simp at h0
end Examples
end TauCeti
