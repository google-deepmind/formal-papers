module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Affine Layer Parameter Spaces, Hadamard Filtering, and Borel Regularity

This module equips the canonical neural-network affine layer type `NeuralNetwork.AffineLayer m n`
with its real vector space structure, coordinatewise Hadamard product, product Euclidean topology,
continuous linear equivalence with `Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)`, joint evaluation
continuity, and second-countable Borel measurable space structure.

## Main declarations

- `NeuralNetwork.AffineLayer.instZero`, `NeuralNetwork.AffineLayer.instAdd`,
  `NeuralNetwork.AffineLayer.instSub`, `NeuralNetwork.AffineLayer.instNeg`,
  `NeuralNetwork.AffineLayer.instSMulReal`, `NeuralNetwork.AffineLayer.instAddCommGroup`,
  `NeuralNetwork.AffineLayer.instModuleReal`: coordinatewise real vector space structure on
  `AffineLayer m n`.
- `NeuralNetwork.AffineLayer.hadamard`, `NeuralNetwork.AffineLayer.hadamard_eq_self_iff`:
  coordinatewise Hadamard multiplication `L₁ ⊙ L₂` and characterization of `{0, 1}`-valued
  idempotent filter layers.
- `NeuralNetwork.AffineLayer.equivProd`, `NeuralNetwork.AffineLayer.linearEquivProd`,
  `NeuralNetwork.AffineLayer.homeomorphProd`,
  `NeuralNetwork.AffineLayer.continuousLinearEquivProd`: canonical bijection, linear equivalence,
  homeomorphism, and continuous linear equivalence between `AffineLayer m n` and
  `Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)`.
- `NeuralNetwork.AffineLayer.instTopologicalSpace`, `NeuralNetwork.AffineLayer.instT2Space`,
  `NeuralNetwork.AffineLayer.instSecondCountableTopology`,
  `NeuralNetwork.AffineLayer.instIsTopologicalAddGroup`,
  `NeuralNetwork.AffineLayer.instContinuousSMul`,
  `NeuralNetwork.AffineLayer.instMeasurableSpace`, `NeuralNetwork.AffineLayer.instBorelSpace`:
  Hausdorff second-countable topological vector space and Borel measurable space instances on
  `AffineLayer m n`, together with `continuous_hadamard` and `continuous_eval_uncurry`.

## References

* Finley Devlin, Jaron Sanders, *Dropout Neural Network Training Viewed from a Percolation
  Perspective*, arXiv:2512.13853 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace NeuralNetwork

namespace AffineLayer

section Algebra

variable {m n : ℕ}

/-- Zero affine layer `(0, 0)` mapping every input to `0`. -/
instance instZero : Zero (AffineLayer m n) where
  zero := ⟨0, 0⟩

/-- Coordinatewise sum `(W₁ + W₂, b₁ + b₂)` of two affine layers. -/
instance instAdd : Add (AffineLayer m n) where
  add L₁ L₂ := ⟨L₁.weight + L₂.weight, L₁.bias + L₂.bias⟩

/-- Coordinatewise difference `(W₁ - W₂, b₁ - b₂)` of two affine layers. -/
instance instSub : Sub (AffineLayer m n) where
  sub L₁ L₂ := ⟨L₁.weight - L₂.weight, L₁.bias - L₂.bias⟩

/-- Coordinatewise negation `(-W, -b)` of an affine layer. -/
instance instNeg : Neg (AffineLayer m n) where
  neg L := ⟨-L.weight, -L.bias⟩

/-- Natural-number scalar multiplication on affine layers. -/
instance instSMulNat : SMul ℕ (AffineLayer m n) where
  smul k L := ⟨k • L.weight, k • L.bias⟩

/-- Integer scalar multiplication on affine layers. -/
instance instSMulInt : SMul ℤ (AffineLayer m n) where
  smul k L := ⟨k • L.weight, k • L.bias⟩

/-- Real scalar multiplication `c • (W, b) = (c • W, c • b)` on affine layers. -/
instance instSMulReal : SMul ℝ (AffineLayer m n) where
  smul c L := ⟨c • L.weight, c • L.bias⟩

@[simp, grind =]
lemma zero_weight : (0 : AffineLayer m n).weight = 0 := rfl

@[simp, grind =]
lemma zero_bias : (0 : AffineLayer m n).bias = 0 := rfl

@[simp, grind =]
lemma add_weight (L₁ L₂ : AffineLayer m n) : (L₁ + L₂).weight = L₁.weight + L₂.weight := rfl

@[simp, grind =]
lemma add_bias (L₁ L₂ : AffineLayer m n) : (L₁ + L₂).bias = L₁.bias + L₂.bias := rfl

@[simp, grind =]
lemma sub_weight (L₁ L₂ : AffineLayer m n) : (L₁ - L₂).weight = L₁.weight - L₂.weight := rfl

@[simp, grind =]
lemma sub_bias (L₁ L₂ : AffineLayer m n) : (L₁ - L₂).bias = L₁.bias - L₂.bias := rfl

@[simp, grind =]
lemma neg_weight (L : AffineLayer m n) : (-L).weight = -L.weight := rfl

@[simp, grind =]
lemma neg_bias (L : AffineLayer m n) : (-L).bias = -L.bias := rfl

@[simp, grind =]
lemma smul_weight (c : ℝ) (L : AffineLayer m n) : (c • L).weight = c • L.weight := rfl

@[simp, grind =]
lemma smul_bias (c : ℝ) (L : AffineLayer m n) : (c • L).bias = c • L.bias := rfl

/-- Additive commutative group structure on `AffineLayer m n`. -/
instance instAddCommGroup : AddCommGroup (AffineLayer m n) where
  add_assoc L₁ L₂ L₃ := by ext <;> simp [add_assoc]
  zero_add L := by ext <;> simp
  add_zero L := by ext <;> simp
  nsmul k L := k • L
  nsmul_zero L := by ext <;> rfl
  nsmul_succ k L := by
    ext j i
    · exact AddMonoid.nsmul_succ k (L.weight j i)
    · exact AddMonoid.nsmul_succ k (L.bias j)
  zsmul k L := k • L
  zsmul_zero' L := by ext <;> rfl
  zsmul_succ' k L := by
    ext j i
    · exact SubNegMonoid.zsmul_succ' k (L.weight j i)
    · exact SubNegMonoid.zsmul_succ' k (L.bias j)
  zsmul_neg' k L := by
    ext j i
    · exact SubNegMonoid.zsmul_neg' k (L.weight j i)
    · exact SubNegMonoid.zsmul_neg' k (L.bias j)
  neg_add_cancel L := by ext <;> simp
  add_comm L₁ L₂ := by ext <;> simp [add_comm]
  sub_eq_add_neg L₁ L₂ := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `AffineLayer m n`. -/
instance instModuleReal : Module ℝ (AffineLayer m n) where
  one_smul L := by ext <;> simp
  mul_smul r s L := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r L₁ L₂ := by ext <;> simp [mul_add]
  add_smul r s L := by ext <;> simp [add_mul]
  zero_smul L := by ext <;> simp

/-- Evaluation of the zero affine layer vanishes on every input. -/
@[simp, grind =]
theorem eval_zero (x : Fin m → ℝ) : (0 : AffineLayer m n).eval x = 0 := by
  ext j
  simp [eval_apply]

/-- Evaluation of a sum of affine layers is the sum of their evaluations. -/
@[simp, grind =]
theorem eval_add (L₁ L₂ : AffineLayer m n) (x : Fin m → ℝ) :
    (L₁ + L₂).eval x = L₁.eval x + L₂.eval x := by
  ext j
  simp [eval_apply, Matrix.add_mulVec, add_add_add_comm]

/-- Evaluation of a negated affine layer negates its output. -/
@[simp, grind =]
theorem eval_neg (L : AffineLayer m n) (x : Fin m → ℝ) :
    (-L).eval x = -L.eval x := by
  ext j
  simp [eval_apply, Matrix.neg_mulVec, neg_add_rev, add_comm]

/-- Evaluation of a difference of affine layers is the difference of their evaluations. -/
@[simp, grind =]
theorem eval_sub (L₁ L₂ : AffineLayer m n) (x : Fin m → ℝ) :
    (L₁ - L₂).eval x = L₁.eval x - L₂.eval x := by
  rw [sub_eq_add_neg, eval_add, eval_neg, ← sub_eq_add_neg]

/-- Evaluation of a scalar multiple of an affine layer scales its output. -/
@[simp, grind =]
theorem eval_smul (c : ℝ) (L : AffineLayer m n) (x : Fin m → ℝ) :
    (c • L).eval x = c • L.eval x := by
  ext j
  simp [eval_apply, Matrix.smul_mulVec, mul_add]

/-- Evaluating any affine layer at the zero input vector returns its bias vector. -/
@[simp, grind =]
theorem eval_zero_input (L : AffineLayer m n) : L.eval 0 = L.bias := by
  ext j
  simp [eval_apply]

/-- Entrywise Hadamard product `L₁ ⊙ L₂` of two affine layers of dimensions `(m, n)`. -/
def hadamard (L₁ L₂ : AffineLayer m n) : AffineLayer m n where
  weight j i := L₁.weight j i * L₂.weight j i
  bias j := L₁.bias j * L₂.bias j

lemma hadamard_def (L₁ L₂ : AffineLayer m n) :
    L₁.hadamard L₂ =
      ⟨fun j i ↦ L₁.weight j i * L₂.weight j i, fun j ↦ L₁.bias j * L₂.bias j⟩ := by
  rfl

@[simp, grind =]
lemma hadamard_weight (L₁ L₂ : AffineLayer m n) (j : Fin n) (i : Fin m) :
    (L₁.hadamard L₂).weight j i = L₁.weight j i * L₂.weight j i := by
  rfl

@[simp, grind =]
lemma hadamard_bias (L₁ L₂ : AffineLayer m n) (j : Fin n) :
    (L₁.hadamard L₂).bias j = L₁.bias j * L₂.bias j := by
  rfl

/-- Hadamard multiplication on affine layers is commutative. -/
theorem hadamard_comm (L₁ L₂ : AffineLayer m n) :
    L₁.hadamard L₂ = L₂.hadamard L₁ := by
  ext j i <;> simp [mul_comm]

/-- Hadamard multiplication on affine layers is associative. -/
theorem hadamard_assoc (L₁ L₂ L₃ : AffineLayer m n) :
    (L₁.hadamard L₂).hadamard L₃ = L₁.hadamard (L₂.hadamard L₃) := by
  ext j i <;> simp [mul_assoc]

/-- Left Hadamard multiplication by `0` yields `0`. -/
@[simp, grind =]
theorem hadamard_zero_left (L : AffineLayer m n) :
    (0 : AffineLayer m n).hadamard L = 0 := by
  ext j i <;> simp

/-- Right Hadamard multiplication by `0` yields `0`. -/
@[simp, grind =]
theorem hadamard_zero_right (L : AffineLayer m n) :
    L.hadamard 0 = 0 := by
  ext j i <;> simp

/-- Hadamard multiplication distributes over addition on the left. -/
theorem hadamard_add_left (L₁ L₂ L₃ : AffineLayer m n) :
    (L₁ + L₂).hadamard L₃ = L₁.hadamard L₃ + L₂.hadamard L₃ := by
  ext j i <;> simp [add_mul]

/-- Hadamard multiplication distributes over addition on the right. -/
theorem hadamard_add_right (L₁ L₂ L₃ : AffineLayer m n) :
    L₁.hadamard (L₂ + L₃) = L₁.hadamard L₂ + L₁.hadamard L₃ := by
  ext j i <;> simp [mul_add]

/-- Hadamard multiplication commutes with real scalar multiplication in the first argument. -/
theorem hadamard_smul_left (c : ℝ) (L₁ L₂ : AffineLayer m n) :
    (c • L₁).hadamard L₂ = c • L₁.hadamard L₂ := by
  ext j i <;> simp [mul_assoc]

/-- Hadamard multiplication commutes with real scalar multiplication in the second argument. -/
theorem hadamard_smul_right (c : ℝ) (L₁ L₂ : AffineLayer m n) :
    L₁.hadamard (c • L₂) = c • L₁.hadamard L₂ := by
  ext j i <;> simp [mul_left_comm]

/-- An affine layer is idempotent under Hadamard multiplication (`F ⊙ F = F`) if and only if every
weight and bias coordinate belongs to `{0, 1}`. -/
theorem hadamard_eq_self_iff (F : AffineLayer m n) :
    F.hadamard F = F ↔
      (∀ j i, F.weight j i = 0 ∨ F.weight j i = 1) ∧
        (∀ j, F.bias j = 0 ∨ F.bias j = 1) := by
  have hScalar : ∀ t : ℝ, t * t = t ↔ t = 0 ∨ t = 1 := fun t ↦ by
    constructor
    · intro h
      have hMul : t * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hMul with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  rw [AffineLayer.ext_iff, ← Matrix.ext_iff, funext_iff]
  simp only [hadamard_weight, hadamard_bias, hScalar]

end Algebra

section TopologyAndBorel

/-- Canonical bijection between `AffineLayer m n` and the product space
`Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)`. -/
def equivProd (m n : ℕ) : AffineLayer m n ≃ Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) where
  toFun L := (L.weight, L.bias)
  invFun p := ⟨p.1, p.2⟩
  left_inv L := by cases L; rfl
  right_inv p := by cases p; rfl

@[simp, grind =]
lemma equivProd_apply (m n : ℕ) (L : AffineLayer m n) :
    equivProd m n L = (L.weight, L.bias) := by
  rfl

@[simp, grind =]
lemma equivProd_symm_apply (m n : ℕ) (p : Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)) :
    (equivProd m n).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- Canonical `ℝ`-linear equivalence between `AffineLayer m n` and
`Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)`. -/
def linearEquivProd (m n : ℕ) :
    AffineLayer m n ≃ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) where
  toEquiv := equivProd m n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma linearEquivProd_apply (m n : ℕ) (L : AffineLayer m n) :
    linearEquivProd m n L = (L.weight, L.bias) := by
  rfl

@[simp, grind =]
lemma linearEquivProd_symm_apply (m n : ℕ) (p : Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)) :
    (linearEquivProd m n).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- Product Euclidean topology on `AffineLayer m n` induced via `equivProd m n`. -/
instance instTopologicalSpace {m n : ℕ} : TopologicalSpace (AffineLayer m n) :=
  TopologicalSpace.induced (equivProd m n) inferInstance

/-- Homeomorphism between `AffineLayer m n` and `Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)`. -/
def homeomorphProd (m n : ℕ) :
    AffineLayer m n ≃ₜ Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) where
  toEquiv := equivProd m n
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
lemma homeomorphProd_apply (m n : ℕ) (L : AffineLayer m n) :
    homeomorphProd m n L = (L.weight, L.bias) := by
  rfl

@[simp, grind =]
lemma homeomorphProd_symm_apply (m n : ℕ) (p : Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)) :
    (homeomorphProd m n).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- Continuous `ℝ`-linear equivalence between `AffineLayer m n` and
`Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)`. -/
def continuousLinearEquivProd (m n : ℕ) :
    AffineLayer m n ≃L[ℝ] Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) where
  toLinearEquiv := linearEquivProd m n
  continuous_toFun := (homeomorphProd m n).continuous
  continuous_invFun := (homeomorphProd m n).continuous_symm

@[simp, grind =]
lemma continuousLinearEquivProd_apply (m n : ℕ) (L : AffineLayer m n) :
    continuousLinearEquivProd m n L = (L.weight, L.bias) := by
  rfl

@[simp, grind =]
lemma continuousLinearEquivProd_symm_apply (m n : ℕ)
    (p : Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ)) :
    (continuousLinearEquivProd m n).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- `AffineLayer m n` is a Hausdorff ($T_2$) topological space. -/
instance instT2Space {m n : ℕ} : T2Space (AffineLayer m n) :=
  (homeomorphProd m n).isEmbedding.t2Space

private def homeomorphPi {m n : ℕ} :
    AffineLayer m n ≃ₜ (Fin n → Fin m → ℝ) × (Fin n → ℝ) :=
  (homeomorphProd m n).trans
    (Homeomorph.prodCongr
      { toEquiv := Matrix.of.symm
        continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
          Continuous.matrix_elem continuous_id i j
        continuous_invFun := continuous_matrixOf.mpr continuous_id }
      (Homeomorph.refl _))

/-- `AffineLayer m n` has a second-countable topology. -/
instance instSecondCountableTopology {m n : ℕ} : SecondCountableTopology (AffineLayer m n) :=
  homeomorphPi.secondCountableTopology

/-- Borel measurable space on `AffineLayer m n`. -/
instance instMeasurableSpace {m n : ℕ} : MeasurableSpace (AffineLayer m n) :=
  borel (AffineLayer m n)

/-- `AffineLayer m n` carries the Borel $\sigma$-algebra of its Euclidean topology. -/
instance instBorelSpace {m n : ℕ} : BorelSpace (AffineLayer m n) :=
  ⟨rfl⟩

/-- Weight matrix projection `L ↦ L.weight` is continuous. -/
theorem continuous_weight {m n : ℕ} :
    Continuous (AffineLayer.weight : AffineLayer m n → Matrix (Fin n) (Fin m) ℝ) :=
  continuous_fst.comp (homeomorphProd m n).continuous

/-- Bias vector projection `L ↦ L.bias` is continuous. -/
theorem continuous_bias {m n : ℕ} :
    Continuous (AffineLayer.bias : AffineLayer m n → Fin n → ℝ) :=
  continuous_snd.comp (homeomorphProd m n).continuous

/-- Constructing an affine layer from continuous weight and bias maps is continuous. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {w : X → Matrix (Fin n) (Fin m) ℝ} {b : X → Fin n → ℝ}
    (hw : Continuous w) (hb : Continuous b) :
    Continuous (fun x ↦ (⟨w x, b x⟩ : AffineLayer m n)) :=
  (homeomorphProd m n).continuous_symm.comp (hw.prodMk hb)

/-- Addition on `AffineLayer m n` is continuous. -/
instance instContinuousAdd {m n : ℕ} : ContinuousAdd (AffineLayer m n) where
  continuous_add := continuous_mk
    ((continuous_weight.comp continuous_fst).add (continuous_weight.comp continuous_snd))
    ((continuous_bias.comp continuous_fst).add (continuous_bias.comp continuous_snd))

/-- Negation on `AffineLayer m n` is continuous. -/
instance instContinuousNeg {m n : ℕ} : ContinuousNeg (AffineLayer m n) where
  continuous_neg := continuous_mk continuous_weight.neg continuous_bias.neg

/-- `AffineLayer m n` is a topological additive group. -/
instance instIsTopologicalAddGroup {m n : ℕ} : IsTopologicalAddGroup (AffineLayer m n) where

/-- Real scalar multiplication on `AffineLayer m n` is continuous. -/
instance instContinuousSMul {m n : ℕ} : ContinuousSMul ℝ (AffineLayer m n) where
  continuous_smul := continuous_mk
    (continuous_fst.smul (continuous_weight.comp continuous_snd))
    (continuous_fst.smul (continuous_bias.comp continuous_snd))

/-- Entrywise Hadamard multiplication `(L₁, L₂) ↦ L₁.hadamard L₂` is continuous. -/
theorem continuous_hadamard {m n : ℕ} :
    Continuous (fun p : AffineLayer m n × AffineLayer m n ↦ p.1.hadamard p.2) := by
  refine continuous_mk ?_ ?_
  · refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
    have h₁ : Continuous fun p : AffineLayer m n × AffineLayer m n ↦ p.1.weight j i :=
      (continuous_apply i).comp ((continuous_apply j).comp (continuous_weight.comp continuous_fst))
    have h₂ : Continuous fun p : AffineLayer m n × AffineLayer m n ↦ p.2.weight j i :=
      (continuous_apply i).comp ((continuous_apply j).comp (continuous_weight.comp continuous_snd))
    exact h₁.mul h₂
  · refine continuous_pi fun j ↦ ?_
    have h₁ : Continuous fun p : AffineLayer m n × AffineLayer m n ↦ p.1.bias j :=
      (continuous_apply j).comp (continuous_bias.comp continuous_fst)
    have h₂ : Continuous fun p : AffineLayer m n × AffineLayer m n ↦ p.2.bias j :=
      (continuous_apply j).comp (continuous_bias.comp continuous_snd)
    exact h₁.mul h₂

/-- Joint evaluation `(L, x) ↦ L.eval x` is continuous on `AffineLayer m n × (Fin m → ℝ)`. -/
theorem continuous_eval_uncurry {m n : ℕ} :
    Continuous (fun p : AffineLayer m n × (Fin m → ℝ) ↦ p.1.eval p.2) := by
  refine continuous_pi fun j ↦ ?_
  have hSum : Continuous fun p : AffineLayer m n × (Fin m → ℝ) ↦
      ∑ i : Fin m, p.1.weight j i * p.2 i := by
    have hTerm : ∀ i : Fin m, Continuous fun p : AffineLayer m n × (Fin m → ℝ) ↦
        p.1.weight j i * p.2 i := fun i ↦
      ((continuous_apply i).comp
        ((continuous_apply j).comp (continuous_weight.comp continuous_fst))).mul
        ((continuous_apply i).comp continuous_snd)
    fun_prop
  have hB : Continuous fun p : AffineLayer m n × (Fin m → ℝ) ↦ p.1.bias j :=
    (continuous_apply j).comp (continuous_bias.comp continuous_fst)
  exact hSum.add hB

end TopologyAndBorel

end AffineLayer

end NeuralNetwork
