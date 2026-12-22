module

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.InformationTheory.Hamming

/-!
# Calderbank--Shor--Steane Quantum Stabilizer Codes

Calderbank--Shor--Steane (CSS) quantum error-correcting stabilizer codes constructed from a pair of
classical linear codes `C₁, C₂ : LinearCode F J` over a finite field `F` of characteristic `p`
satisfying `C₂.euclideanDual ≤ C₁`, acting on `EuclideanSpace ℂ (J → I → ZMod p)` via
`Matrix.quditPauli` operators in a trace-dual `ZMod p`-basis pair `(α, β)` of `F`:

1. **CSS stabilizer generators and stabilizer subgroup**:
   `InformationTheory.Coding.cssStabilizerX`, `InformationTheory.Coding.cssStabilizerZ`, and
   `InformationTheory.Coding.cssStabilizerGroup`, pairwise commutativity
   `InformationTheory.Coding.cssStabilizer_comm` under `C₂.euclideanDual ≤ C₁` and trace duality,
   and commutativity of the full stabilizer subgroup
   `InformationTheory.Coding.cssStabilizerGroup_isCommutative`.
2. **CSS quantum code subspace**: `InformationTheory.Coding.cssCodeSubspace` defined as the
   simultaneous `+1`-eigenspace of the `X`-type and `Z`-type stabilizer operators,
   stabilizer-group and computational-basis amplitude characterizations
   (`InformationTheory.Coding.mem_cssCodeSubspace_iff`,
   `InformationTheory.Coding.mem_cssCodeSubspace_iff_stabilizerGroup`,
   `InformationTheory.Coding.mem_cssCodeSubspace_iff_coord`), and collapse
   `InformationTheory.Coding.cssCodeSubspace_eq_bot_of_not_le` when `¬ C₂.euclideanDual ≤ C₁`.
3. **Orthogonal coset-state basis and exact complex dimension**: explicit orthogonal `ℂ`-basis
   `InformationTheory.Coding.cssCodeBasis` indexed by
   `C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)`, exact complex dimension
   `InformationTheory.Coding.finrank_cssCodeSubspace`, nontriviality
   `InformationTheory.Coding.nontrivial_cssCodeSubspace`, and
   `InformationTheory.Coding.two_le_finrank_cssCodeSubspace_of_lt` when
   `Fintype.card J < Module.finrank F C₁ + Module.finrank F C₂`.
4. **Pauli weight, CSS minimum distance, Knill--Laflamme error detection, and sharpness**:
   `InformationTheory.Coding.pauliWeight`, `InformationTheory.Coding.cssDistance`, classical
   minimum-distance lower bounds `InformationTheory.Coding.min_hammingMinDist_le_cssDistance` and
   `InformationTheory.Coding.hammingMinDist_le_cssDistance_self`, Knill--Laflamme Pauli error
   detection `InformationTheory.Coding.cssCodeSubspace_knill_laflamme` below `cssDistance C₁ C₂`,
   and strict distance sharpness
   `InformationTheory.Coding.cssCodeSubspace_not_knill_laflamme_at_cssDistance` when
   `C₂.euclideanDual < C₁`.
5. **Concrete binary witnesses over `ZMod 2`**: the `[[4, 2, 2]]_2` binary CSS code from
   `singleParityCheckCode (ZMod 2) (Fin 4)` (`finrank ℂ = 4`, `[Nontrivial]`, `cssDistance = 2`)
   and a length-`3` binary repetition-code non-commuting / code-collapse witness.

## References

* Akanksha, Ritumoni Sarma, *Polycyclic Codes over the Product Ring $\mathbb{F}_q^l$ and their
  Annihilator Dual*, arXiv:2412.19126 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

open TauCeti

/-! ### 1. CSS stabilizer operators, stabilizer subgroup, and commutativity -/

section StabilizerDefs

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [Fintype J]

/-- The set of `X`-type CSS stabilizer operators `{E_{a, 0}^{α, β} : a ∈ C₂⊥}`. -/
noncomputable def cssStabilizerX (α β : Module.Basis I (ZMod p) F) (C₂ : LinearCode F J) :
    Set (Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
  { Matrix.quditPauli α β a 0 | a ∈ C₂.euclideanDual }

/-- Definitional expansion of `InformationTheory.Coding.cssStabilizerX`. -/
theorem cssStabilizerX_def (α β : Module.Basis I (ZMod p) F) (C₂ : LinearCode F J) :
    cssStabilizerX α β C₂ = { Matrix.quditPauli α β a 0 | a ∈ C₂.euclideanDual } := by rfl

/-- Membership characterization for `InformationTheory.Coding.cssStabilizerX`. -/
@[simp, grind =]
theorem mem_cssStabilizerX_iff (α β : Module.Basis I (ZMod p) F) (C₂ : LinearCode F J)
    {M : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ} :
    M ∈ cssStabilizerX α β C₂ ↔ ∃ a ∈ C₂.euclideanDual, Matrix.quditPauli α β a 0 = M := by
  rw [cssStabilizerX_def]; rfl

/-- Every `X`-type Pauli operator indexed by `a ∈ C₂.euclideanDual` belongs to
`cssStabilizerX α β C₂`. -/
theorem quditPauli_mem_cssStabilizerX (α β : Module.Basis I (ZMod p) F)
    {C₂ : LinearCode F J} {a : J → F} (ha : a ∈ C₂.euclideanDual) :
    Matrix.quditPauli α β a 0 ∈ cssStabilizerX α β C₂ := ⟨a, ha, rfl⟩

/-- The set of `Z`-type CSS stabilizer operators `{E_{0, b}^{α, β} : b ∈ C₁⊥}`. -/
noncomputable def cssStabilizerZ (α β : Module.Basis I (ZMod p) F) (C₁ : LinearCode F J) :
    Set (Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
  { Matrix.quditPauli α β 0 b | b ∈ C₁.euclideanDual }

/-- Definitional expansion of `InformationTheory.Coding.cssStabilizerZ`. -/
theorem cssStabilizerZ_def (α β : Module.Basis I (ZMod p) F) (C₁ : LinearCode F J) :
    cssStabilizerZ α β C₁ = { Matrix.quditPauli α β 0 b | b ∈ C₁.euclideanDual } := by rfl

/-- Membership characterization for `InformationTheory.Coding.cssStabilizerZ`. -/
@[simp, grind =]
theorem mem_cssStabilizerZ_iff (α β : Module.Basis I (ZMod p) F) (C₁ : LinearCode F J)
    {M : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ} :
    M ∈ cssStabilizerZ α β C₁ ↔ ∃ b ∈ C₁.euclideanDual, Matrix.quditPauli α β 0 b = M := by
  rw [cssStabilizerZ_def]; rfl

/-- Every `Z`-type Pauli operator indexed by `b ∈ C₁.euclideanDual` belongs to
`cssStabilizerZ α β C₁`. -/
theorem quditPauli_mem_cssStabilizerZ (α β : Module.Basis I (ZMod p) F)
    {C₁ : LinearCode F J} {b : J → F} (hb : b ∈ C₁.euclideanDual) :
    Matrix.quditPauli α β 0 b ∈ cssStabilizerZ α β C₁ := ⟨b, hb, rfl⟩

end StabilizerDefs

section StabilizerGroup

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The CSS stabilizer subgroup of `Matrix.unitaryGroup (J → I → ZMod p) ℂ` generated by the
bundled unitaries of `cssStabilizerX α β C₂` and `cssStabilizerZ α β C₁`. -/
noncomputable def cssStabilizerGroup (α β : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J) :
    Subgroup (Matrix.unitaryGroup (J → I → ZMod p) ℂ) :=
  Subgroup.closure
    {U : Matrix.unitaryGroup (J → I → ZMod p) ℂ |
      (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ∈
        cssStabilizerX α β C₂ ∪ cssStabilizerZ α β C₁}

/-- Definitional expansion of `InformationTheory.Coding.cssStabilizerGroup`. -/
theorem cssStabilizerGroup_def (α β : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J) :
    cssStabilizerGroup α β C₁ C₂ =
      Subgroup.closure
        {U : Matrix.unitaryGroup (J → I → ZMod p) ℂ |
          (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ∈
            cssStabilizerX α β C₂ ∪ cssStabilizerZ α β C₁} := by rfl

/-- Every bundled `X`-type stabilizer unitary belongs to `cssStabilizerGroup α β C₁ C₂`. -/
theorem quditPauli_X_mem_cssStabilizerGroup (α β : Module.Basis I (ZMod p) F)
    (C₁ : LinearCode F J) {C₂ : LinearCode F J} {a : J → F} (ha : a ∈ C₂.euclideanDual) :
    ⟨Matrix.quditPauli α β a 0, Matrix.quditPauli_mem_unitaryGroup α β a 0⟩ ∈
      cssStabilizerGroup α β C₁ C₂ :=
  Subgroup.subset_closure (Or.inl (quditPauli_mem_cssStabilizerX α β ha))

/-- Every bundled `Z`-type stabilizer unitary belongs to `cssStabilizerGroup α β C₁ C₂`. -/
theorem quditPauli_Z_mem_cssStabilizerGroup (α β : Module.Basis I (ZMod p) F)
    {C₁ : LinearCode F J} (C₂ : LinearCode F J) {b : J → F} (hb : b ∈ C₁.euclideanDual) :
    ⟨Matrix.quditPauli α β 0 b, Matrix.quditPauli_mem_unitaryGroup α β 0 b⟩ ∈
      cssStabilizerGroup α β C₁ C₂ :=
  Subgroup.subset_closure (Or.inr (quditPauli_mem_cssStabilizerZ α β hb))

/-- The CSS stabilizer group is a subgroup of the full `J`-qudit Pauli group. -/
theorem cssStabilizerGroup_le_quditPauliGroup [Finite F]
    (α β : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J) :
    cssStabilizerGroup α β C₁ C₂ ≤ Matrix.quditPauliGroup α β J := by
  rw [cssStabilizerGroup_def, Subgroup.closure_le]
  rintro U (hX | hZ)
  · obtain ⟨a, _, ha⟩ := (mem_cssStabilizerX_iff α β C₂).mp hX
    exact (Subtype.ext ha.symm : U = ⟨_, Matrix.quditPauli_mem_unitaryGroup α β a 0⟩) ▸
      Matrix.quditPauli_unitary_mem_quditPauliGroup α β a 0
  · obtain ⟨b, _, hb⟩ := (mem_cssStabilizerZ_iff α β C₁).mp hZ
    exact (Subtype.ext hb.symm : U = ⟨_, Matrix.quditPauli_mem_unitaryGroup α β 0 b⟩) ▸
      Matrix.quditPauli_unitary_mem_quditPauliGroup α β 0 b

end StabilizerGroup

section StabilizerCommutativity

private lemma quditSymplecticTrace_eq_trace_dotProduct {p : ℕ} [Fact p.Prime] {F J : Type*}
    [Field F] [Algebra (ZMod p) F] [Fintype J] (a b : J → F) :
    Matrix.quditSymplecticTrace p a b = Algebra.trace (ZMod p) F (a ⬝ᵥ b) := by
  rw [Matrix.quditSymplecticTrace_def, ← map_sum]; rfl

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma quditPauli_X_mul_Z {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : J → F) :
    Matrix.quditPauli α β a 0 * Matrix.quditPauli α β 0 b = Matrix.quditPauli α β a b := by
  rw [Matrix.quditPauli_mul hαβ, Matrix.quditSymplecticTrace_zero_left,
    WeylHeisenberg.rootOfUnity_zero, one_smul, add_zero, zero_add]

private lemma commute_quditPauli_of_symplecticTrace_eq {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {a b a' b' : J → F}
    (h : Matrix.quditSymplecticTrace p a' b = Matrix.quditSymplecticTrace p a b') :
    Commute (Matrix.quditPauli α β a b) (Matrix.quditPauli α β a' b') := by
  rw [Commute, SemiconjBy, Matrix.quditPauli_mul_comm hαβ, h, sub_self,
    WeylHeisenberg.rootOfUnity_zero, one_smul]

private lemma commute_quditPauli_X_Z_of_mem {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {C₁ C₂ : LinearCode F J}
    (hsub : C₂.euclideanDual ≤ C₁) {a b : J → F} (ha : a ∈ C₂.euclideanDual)
    (hb : b ∈ C₁.euclideanDual) :
    Commute (Matrix.quditPauli α β a 0) (Matrix.quditPauli α β 0 b) := by
  refine commute_quditPauli_of_symplecticTrace_eq hαβ ?_
  rw [Matrix.quditSymplecticTrace_zero_left, quditSymplecticTrace_eq_trace_dotProduct,
    Submodule.mem_euclideanDual.mp hb a (hsub ha), map_zero]

/-- When `(α, β)` is a trace-dual `ZMod p`-basis pair of `F` and `C₂.euclideanDual ≤ C₁`, all
`X`-type and `Z`-type CSS stabilizer generators in `cssStabilizerX α β C₂ ∪ cssStabilizerZ α β C₁`
pairwise commute. -/
theorem cssStabilizer_comm {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {C₁ C₂ : LinearCode F J}
    (hsub : C₂.euclideanDual ≤ C₁) {M₁ M₂ : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ}
    (hM₁ : M₁ ∈ cssStabilizerX α β C₂ ∪ cssStabilizerZ α β C₁)
    (hM₂ : M₂ ∈ cssStabilizerX α β C₂ ∪ cssStabilizerZ α β C₁) :
    Commute M₁ M₂ := by
  rcases hM₁ with hX₁ | hZ₁ <;> rcases hM₂ with hX₂ | hZ₂
  · obtain ⟨a₁, _, rfl⟩ := (mem_cssStabilizerX_iff α β C₂).mp hX₁
    obtain ⟨a₂, _, rfl⟩ := (mem_cssStabilizerX_iff α β C₂).mp hX₂
    exact commute_quditPauli_of_symplecticTrace_eq hαβ (by simp)
  · obtain ⟨a, ha, rfl⟩ := (mem_cssStabilizerX_iff α β C₂).mp hX₁
    obtain ⟨b, hb, rfl⟩ := (mem_cssStabilizerZ_iff α β C₁).mp hZ₂
    exact commute_quditPauli_X_Z_of_mem hαβ hsub ha hb
  · obtain ⟨b, hb, rfl⟩ := (mem_cssStabilizerZ_iff α β C₁).mp hZ₁
    obtain ⟨a, ha, rfl⟩ := (mem_cssStabilizerX_iff α β C₂).mp hX₂
    exact (commute_quditPauli_X_Z_of_mem hαβ hsub ha hb).symm
  · obtain ⟨b₁, _, rfl⟩ := (mem_cssStabilizerZ_iff α β C₁).mp hZ₁
    obtain ⟨b₂, _, rfl⟩ := (mem_cssStabilizerZ_iff α β C₁).mp hZ₂
    exact commute_quditPauli_of_symplecticTrace_eq hαβ (by simp)

private def unitaryCentralizer {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix.unitaryGroup n ℂ) : Subgroup (Matrix.unitaryGroup n ℂ) where
  carrier := { V | V * X = X * V }
  one_mem' := by simp
  mul_mem' := fun {V₁ V₂} h₁ h₂ ↦ by
    calc (V₁ * V₂) * X = V₁ * (V₂ * X) := mul_assoc _ _ _
      _ = V₁ * (X * V₂) := by rw [h₂]
      _ = (V₁ * X) * V₂ := (mul_assoc _ _ _).symm
      _ = X * (V₁ * V₂) := by rw [h₁, mul_assoc]
  inv_mem' := fun {V} hV ↦ by
    calc V⁻¹ * X = V⁻¹ * (X * V) * V⁻¹ := by simp [mul_assoc]
      _ = V⁻¹ * (V * X) * V⁻¹ := by rw [← hV]
      _ = X * V⁻¹ := by simp

/-- Under trace duality and `C₂.euclideanDual ≤ C₁`, the CSS stabilizer subgroup
`cssStabilizerGroup α β C₁ C₂` is commutative. -/
theorem cssStabilizerGroup_isCommutative {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {C₁ C₂ : LinearCode F J}
    (hsub : C₂.euclideanDual ≤ C₁) :
    ∀ U ∈ cssStabilizerGroup α β C₁ C₂, ∀ V ∈ cssStabilizerGroup α β C₁ C₂, U * V = V * U := by
  have hgen : ∀ g : Matrix.unitaryGroup (J → I → ZMod p) ℂ,
      (g : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ∈
        cssStabilizerX α β C₂ ∪ cssStabilizerZ α β C₁ →
      cssStabilizerGroup α β C₁ C₂ ≤ unitaryCentralizer g := by
    intro g hg
    rw [cssStabilizerGroup_def, Subgroup.closure_le]
    exact fun V hV ↦ Subtype.ext (cssStabilizer_comm hαβ hsub hV hg)
  intro U hU V hV
  have hV_le : cssStabilizerGroup α β C₁ C₂ ≤ unitaryCentralizer V := by
    rw [cssStabilizerGroup_def, Subgroup.closure_le]
    exact fun g hg ↦ (hgen g hg hV).symm
  exact hV_le hU

end StabilizerCommutativity

/-! ### 2. CSS quantum code subspace and coordinate characterization -/

section CodeSubspace

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The CSS quantum code subspace in `EuclideanSpace ℂ (J → I → ZMod p)` defined as the
simultaneous `+1`-eigenspace of the `X`-type stabilizers `quditPauli α β a 0`
(`a ∈ C₂.euclideanDual`) and the `Z`-type stabilizers `quditPauli α β 0 b`
(`b ∈ C₁.euclideanDual`). -/
noncomputable def cssCodeSubspace (α β : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J) :
    Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p)) :=
  (⨅ a ∈ C₂.euclideanDual,
      LinearMap.ker (Matrix.toEuclideanLin (Matrix.quditPauli α β a 0) - LinearMap.id)) ⊓
    (⨅ b ∈ C₁.euclideanDual,
      LinearMap.ker (Matrix.toEuclideanLin (Matrix.quditPauli α β 0 b) - LinearMap.id))

/-- Definitional expansion of `InformationTheory.Coding.cssCodeSubspace`. -/
theorem cssCodeSubspace_def (α β : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J) :
    cssCodeSubspace α β C₁ C₂ =
      (⨅ a ∈ C₂.euclideanDual,
          LinearMap.ker (Matrix.toEuclideanLin (Matrix.quditPauli α β a 0) - LinearMap.id)) ⊓
        (⨅ b ∈ C₁.euclideanDual,
          LinearMap.ker (Matrix.toEuclideanLin (Matrix.quditPauli α β 0 b) - LinearMap.id)) := by
  rfl

/-- Membership in `cssCodeSubspace α β C₁ C₂` means simultaneous invariance under all `X`-type and
`Z`-type CSS stabilizer operators. -/
@[simp, grind =]
theorem mem_cssCodeSubspace_iff (α β : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J)
    {ψ : EuclideanSpace ℂ (J → I → ZMod p)} :
    ψ ∈ cssCodeSubspace α β C₁ C₂ ↔
      (∀ a ∈ C₂.euclideanDual, Matrix.toEuclideanLin (Matrix.quditPauli α β a 0) ψ = ψ) ∧
        (∀ b ∈ C₁.euclideanDual, Matrix.toEuclideanLin (Matrix.quditPauli α β 0 b) ψ = ψ) := by
  rw [cssCodeSubspace_def]
  simp [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

private lemma toEuclideanLin_unitary_one {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin ((1 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ψ = ψ := by
  rw [Matrix.UnitaryGroup.one_val, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_unitary_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) (ψ : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin ((U * V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ψ =
      Matrix.toEuclideanLin (U : Matrix n n ℂ) (Matrix.toEuclideanLin (V : Matrix n n ℂ) ψ) := by
  rw [Matrix.UnitaryGroup.mul_val, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_unitary_inv {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {ψ : EuclideanSpace ℂ n}
    (hU : Matrix.toEuclideanLin (U : Matrix n n ℂ) ψ = ψ) :
    Matrix.toEuclideanLin ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ψ = ψ := by
  calc Matrix.toEuclideanLin ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ψ
      = Matrix.toEuclideanLin (star U.val) (Matrix.toEuclideanLin U.val ψ) := by
          rw [Matrix.UnitaryGroup.inv_val, hU]
    _ = Matrix.toEuclideanLin (star U.val * U.val) ψ := by
          rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = ψ := by
          rw [Matrix.UnitaryGroup.star_mul_self, Matrix.toLpLin_one, LinearMap.id_apply]

private def unitaryFixSubgroup (n : Type*) [Fintype n] [DecidableEq n]
    (ψ : EuclideanSpace ℂ n) : Subgroup (Matrix.unitaryGroup n ℂ) where
  carrier := { U | Matrix.toEuclideanLin (U : Matrix n n ℂ) ψ = ψ }
  one_mem' := toEuclideanLin_unitary_one ψ
  mul_mem' := fun {U V} hU hV ↦ by
    change Matrix.toEuclideanLin ((U * V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ψ = ψ
    rw [toEuclideanLin_unitary_mul, hV, hU]
  inv_mem' := fun {U} hU ↦ toEuclideanLin_unitary_inv U hU

private lemma coe_mk_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M ∈ Matrix.unitaryGroup n ℂ) :
    ((⟨M, hM⟩ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = M := rfl

/-- A state belongs to `cssCodeSubspace α β C₁ C₂` if and only if it is fixed by every unitary in
`cssStabilizerGroup α β C₁ C₂`. -/
theorem mem_cssCodeSubspace_iff_stabilizerGroup (α β : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F J) {ψ : EuclideanSpace ℂ (J → I → ZMod p)} :
    ψ ∈ cssCodeSubspace α β C₁ C₂ ↔
      ∀ U ∈ cssStabilizerGroup α β C₁ C₂,
        Matrix.toEuclideanLin (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ψ = ψ := by
  refine ⟨fun hψ ↦ ?_, fun hU ↦ (mem_cssCodeSubspace_iff α β C₁ C₂).mpr ?_⟩
  · have hle : cssStabilizerGroup α β C₁ C₂ ≤ unitaryFixSubgroup (J → I → ZMod p) ψ := by
      rw [cssStabilizerGroup_def, Subgroup.closure_le]
      rintro U (hX | hZ)
      · obtain ⟨a, ha, hMa⟩ := (mem_cssStabilizerX_iff α β C₂).mp hX
        change Matrix.toEuclideanLin (U : Matrix _ _ ℂ) ψ = ψ
        rw [← hMa]; exact ((mem_cssCodeSubspace_iff α β C₁ C₂).mp hψ).1 a ha
      · obtain ⟨b, hb, hMb⟩ := (mem_cssStabilizerZ_iff α β C₁).mp hZ
        change Matrix.toEuclideanLin (U : Matrix _ _ ℂ) ψ = ψ
        rw [← hMb]; exact ((mem_cssCodeSubspace_iff α β C₁ C₂).mp hψ).2 b hb
    exact fun U hU ↦ hle hU
  · refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← coe_mk_unitary (Matrix.quditPauli α β a 0)
        (Matrix.quditPauli_mem_unitaryGroup α β a 0)]
      exact hU _ (quditPauli_X_mem_cssStabilizerGroup α β C₁ ha)
    · rw [← coe_mk_unitary (Matrix.quditPauli α β 0 b)
        (Matrix.quditPauli_mem_unitaryGroup α β 0 b)]
      exact hU _ (quditPauli_Z_mem_cssStabilizerGroup α β C₂ hb)

end CodeSubspace

section CoordCharacterization

private noncomputable def wordCoordEquiv {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I] (α : Module.Basis I (ZMod p) F) (J : Type*) :
    (J → F) ≃ (J → I → ZMod p) :=
  Equiv.piCongrRight fun _ ↦ α.equivFun.toEquiv

private lemma wordCoordEquiv_apply {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I] (α : Module.Basis I (ZMod p) F) (J : Type*) (x : J → F) :
    wordCoordEquiv α J x = fun j ↦ (α.repr (x j) : I → ZMod p) := rfl

private lemma exists_dual_trace_ne_zero_of_not_mem {p : ℕ} [Fact p.Prime] {F J : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Fintype J] {C : LinearCode F J} {x : J → F} (hx : x ∉ C) :
    ∃ b ∈ C.euclideanDual, Matrix.quditSymplecticTrace p b x ≠ 0 := by
  have hx' : x ∉ C.euclideanDual.euclideanDual := by rwa [Submodule.euclideanDual_euclideanDual]
  rw [Submodule.mem_euclideanDual] at hx'
  push Not at hx'
  obtain ⟨b₀, hb₀, hdot⟩ := hx'
  have hnd : ¬ ∀ t : F, Algebra.trace (ZMod p) F (t * (b₀ ⬝ᵥ x)) = 0 := fun hall ↦
    hdot ((traceForm_nondegenerate (ZMod p) F).2 (b₀ ⬝ᵥ x) fun t ↦ by
      simpa [Algebra.traceForm_apply] using hall t)
  obtain ⟨t, ht⟩ := not_forall.mp hnd
  refine ⟨t • b₀, C.euclideanDual.smul_mem t hb₀, ?_⟩
  rw [quditSymplecticTrace_eq_trace_dotProduct, smul_dotProduct, smul_eq_mul]
  exact ht

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma toEuclideanLin_quditPauli_eval {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b y : J → F)
    (ψ : EuclideanSpace ℂ (J → I → ZMod p)) :
    (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ) (wordCoordEquiv α J y) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b (y - a)) *
        ψ (wordCoordEquiv α J (y - a)) := by
  classical
  let _ := Fintype.ofFinite F
  change (Matrix.quditPauli α β a b *ᵥ ψ.ofLp) (wordCoordEquiv α J y) = _
  rw [Matrix.mulVec, dotProduct, ← (wordCoordEquiv α J).sum_comp]
  simp_rw [wordCoordEquiv_apply, Matrix.quditPauli_repr_apply hαβ]
  rw [Finset.sum_eq_single (y - a)]
  · have hy : y - a + a = y := sub_add_cancel y a; simp [hy]
  · intro z _ hz
    split_ifs with heq
    · exact (hz (eq_sub_of_add_eq heq.symm)).elim
    · simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Coordinate-amplitude characterization of `cssCodeSubspace α β C₁ C₂`: a state belongs to the CSS
code subspace if and only if its computational-basis amplitudes vanish outside `C₁` and are
invariant under translation by `C₂.euclideanDual`. -/
theorem mem_cssCodeSubspace_iff_coord {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (C₁ C₂ : LinearCode F J)
    (ψ : EuclideanSpace ℂ (J → I → ZMod p)) :
    ψ ∈ cssCodeSubspace α β C₁ C₂ ↔
      (∀ x : J → F, x ∉ C₁ → ψ (fun j ↦ (α.repr (x j) : I → ZMod p)) = 0) ∧
        (∀ x : J → F, ∀ a ∈ C₂.euclideanDual,
          ψ (fun j ↦ (α.repr ((x + a) j) : I → ZMod p)) =
            ψ (fun j ↦ (α.repr (x j) : I → ZMod p))) := by
  simp_rw [← wordCoordEquiv_apply α J]
  rw [mem_cssCodeSubspace_iff]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨fun x hx ↦ ?_, fun x a ha ↦ ?_⟩
    · obtain ⟨b, hb, htr⟩ := exists_dual_trace_ne_zero_of_not_mem (p := p) hx
      have hZb := congrFun (congrArg WithLp.ofLp (hZ b hb)) (wordCoordEquiv α J x)
      have hev := toEuclideanLin_quditPauli_eval hαβ 0 b x ψ
      rw [sub_zero] at hev
      change (Matrix.toEuclideanLin (Matrix.quditPauli α β 0 b) ψ)
        (wordCoordEquiv α J x) = _ at hZb
      rw [hev] at hZb
      have hsub0 : (WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) - 1) *
          ψ (wordCoordEquiv α J x) = 0 := by linear_combination hZb
      exact (mul_eq_zero.mp hsub0).resolve_left
        (sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp htr))
    · have hXa := congrFun (congrArg WithLp.ofLp (hX (-a) (C₂.euclideanDual.neg_mem ha)))
        (wordCoordEquiv α J x)
      have hev := toEuclideanLin_quditPauli_eval hαβ (-a) 0 x ψ
      rw [sub_neg_eq_add, Matrix.quditSymplecticTrace_zero_left,
        WeylHeisenberg.rootOfUnity_zero, one_mul] at hev
      change (Matrix.toEuclideanLin (Matrix.quditPauli α β (-a) 0) ψ)
        (wordCoordEquiv α J x) = _ at hXa
      rwa [hev] at hXa
  · rintro ⟨hsupp, hinv⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · ext σ
      obtain ⟨y, rfl⟩ := (wordCoordEquiv α J).surjective σ
      change (Matrix.toEuclideanLin (Matrix.quditPauli α β a 0) ψ) (wordCoordEquiv α J y) = _
      rw [toEuclideanLin_quditPauli_eval hαβ a 0 y ψ, Matrix.quditSymplecticTrace_zero_left,
        WeylHeisenberg.rootOfUnity_zero, one_mul]
      have hy : y = (y - a) + a := by abel
      conv_rhs => rw [hy]
      exact (hinv (y - a) a ha).symm
    · ext σ
      obtain ⟨y, rfl⟩ := (wordCoordEquiv α J).surjective σ
      change (Matrix.toEuclideanLin (Matrix.quditPauli α β 0 b) ψ) (wordCoordEquiv α J y) = _
      rw [toEuclideanLin_quditPauli_eval hαβ 0 b y ψ, sub_zero]
      by_cases hy : y ∈ C₁
      · have hdot : b ⬝ᵥ y = 0 := Submodule.mem_euclideanDual'.mp hb y hy
        have htr : Matrix.quditSymplecticTrace p b y = 0 := by
          rw [quditSymplecticTrace_eq_trace_dotProduct, hdot, map_zero]
        rw [htr, WeylHeisenberg.rootOfUnity_zero, one_mul]
      · rw [hsupp y hy, mul_zero]

/-- If `¬ C₂.euclideanDual ≤ C₁`, the CSS code subspace collapses to `⊥`. -/
theorem cssCodeSubspace_eq_bot_of_not_le {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {C₁ C₂ : LinearCode F J}
    (hnot : ¬ C₂.euclideanDual ≤ C₁) :
    cssCodeSubspace α β C₁ C₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  obtain ⟨hsupp, hinv⟩ := (mem_cssCodeSubspace_iff_coord hαβ C₁ C₂ ψ).mp hψ
  obtain ⟨a, ha, ha_not⟩ := Set.not_subset.mp hnot
  ext σ
  obtain ⟨x, rfl⟩ := (wordCoordEquiv α J).surjective σ
  by_cases hx : x ∈ C₁
  · have hxa : x + a ∉ C₁ := fun hmem ↦ ha_not (by simpa using C₁.sub_mem hmem hx)
    change ψ (fun j ↦ (α.repr (x j) : I → ZMod p)) = 0
    rw [← hinv x a ha, hsupp (x + a) hxa]
  · exact hsupp x hx

end CoordCharacterization

/-! ### 3. Orthogonal coset-state basis and exact complex dimension -/

section BasisState

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [Fintype J]

/-- Computational-basis ket `|x⟩` in `EuclideanSpace ℂ (J → I → ZMod p)` associated to a classical
word `x : J → F` via `j ↦ α.repr (x j)`. -/
noncomputable def cssBasisState (α : Module.Basis I (ZMod p) F) (x : J → F) :
    EuclideanSpace ℂ (J → I → ZMod p) :=
  EuclideanSpace.single (fun j ↦ (α.repr (x j) : I → ZMod p)) (1 : ℂ)

/-- Definitional expansion of `InformationTheory.Coding.cssBasisState`. -/
theorem cssBasisState_def (α : Module.Basis I (ZMod p) F) (x : J → F) :
    cssBasisState α x = EuclideanSpace.single (fun j ↦ (α.repr (x j) : I → ZMod p)) (1 : ℂ) := by
  rfl

/-- Action of `quditPauli α β a b` on the computational-basis state `cssBasisState α x`. -/
theorem toEuclideanLin_quditPauli_cssBasisState [Finite F] [DecidableEq I] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) (a b x : J → F) :
    Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssBasisState α x) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) •
        cssBasisState α (x + a) := by
  classical
  ext σ
  obtain ⟨y, rfl⟩ := (wordCoordEquiv α J).surjective σ
  rw [cssBasisState_def, cssBasisState_def]
  change (Matrix.toEuclideanLin (Matrix.quditPauli α β a b)
      (EuclideanSpace.single (wordCoordEquiv α J x) 1)) (wordCoordEquiv α J y) =
    WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x) *
      (EuclideanSpace.single (wordCoordEquiv α J (x + a)) (1 : ℂ)) (wordCoordEquiv α J y)
  rw [toEuclideanLin_quditPauli_eval hαβ a b y, PiLp.single_apply, PiLp.single_apply]
  have h1 : (wordCoordEquiv α J (y - a) = wordCoordEquiv α J x) ↔ y = x + a := by
    rw [(wordCoordEquiv α J).injective.eq_iff]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have h2 : (wordCoordEquiv α J y = wordCoordEquiv α J (x + a)) ↔ y = x + a :=
    (wordCoordEquiv α J).injective.eq_iff
  by_cases hy : y = x + a
  · subst hy
    have hsub : x + a - a = x := by abel
    simp [hsub]
  · simp [mt h1.mp hy, mt h2.mp hy]

end BasisState

section Dimension

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def cosetSupportSet (α : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) : Set (J → I → ZMod p) :=
  { σ | ∃ hx : (wordCoordEquiv α J).symm σ ∈ C₁,
    (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨(wordCoordEquiv α J).symm σ, hx⟩ = q }

/-- Unnormalized CSS coset state `∑_{x ∈ q} |x⟩` indexed by a coset
`q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)`. -/
noncomputable def cssCosetVector (α : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    EuclideanSpace ℂ (J → I → ZMod p) :=
  WithLp.toLp 2 (Set.indicator (cosetSupportSet α C₁ C₂ q) 1)

omit [DecidableEq I] [DecidableEq J] in
private lemma cssCosetVector_eval_of_mem (α : Module.Basis I (ZMod p) F) (C₁ C₂ : LinearCode F J)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) {x : J → F} (hx : x ∈ C₁)
    (hmk : (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨x, hx⟩ = q) :
    cssCosetVector α C₁ C₂ q (wordCoordEquiv α J x) = 1 := by
  have hmem : wordCoordEquiv α J x ∈ cosetSupportSet α C₁ C₂ q := by
    refine ⟨?_, ?_⟩
    · simpa [cosetSupportSet] using hx
    · simpa [cosetSupportSet] using hmk
  exact Set.indicator_of_mem hmem 1

omit [DecidableEq I] [DecidableEq J] in
private lemma cssCosetVector_eval_of_not_mem (α : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F J) (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) {x : J → F}
    (hx : x ∉ C₁) :
    cssCosetVector α C₁ C₂ q (wordCoordEquiv α J x) = 0 := by
  have hnot : wordCoordEquiv α J x ∉ cosetSupportSet α C₁ C₂ q := by
    rintro ⟨hx', _⟩; exact hx (by simpa using hx')
  exact Set.indicator_of_notMem hnot 1

omit [DecidableEq I] [DecidableEq J] in
private lemma cssCosetVector_eval_of_mkQ_ne (α : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F J) (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) {x : J → F}
    (hx : x ∈ C₁) (hmk : (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨x, hx⟩ ≠ q) :
    cssCosetVector α C₁ C₂ q (wordCoordEquiv α J x) = 0 := by
  have hnot : wordCoordEquiv α J x ∉ cosetSupportSet α C₁ C₂ q := by
    rintro ⟨_, hmk'⟩; simp only [Equiv.symm_apply_apply] at hmk'; exact hmk hmk'
  exact Set.indicator_of_notMem hnot 1

/-- Every coset vector `cssCosetVector α C₁ C₂ q` belongs to `cssCodeSubspace α β C₁ C₂` when
`(α, β)` is trace-dual and `C₂.euclideanDual ≤ C₁`. -/
theorem cssCosetVector_mem_cssCodeSubspace [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    cssCosetVector α C₁ C₂ q ∈ cssCodeSubspace α β C₁ C₂ := by
  rw [mem_cssCodeSubspace_iff_coord hαβ]
  simp_rw [← wordCoordEquiv_apply α J]
  refine ⟨fun x hx ↦ cssCosetVector_eval_of_not_mem α C₁ C₂ q hx, fun x a ha ↦ ?_⟩
  by_cases hx : x ∈ C₁
  · have hxa : x + a ∈ C₁ := C₁.add_mem hx (hsub ha)
    have hmk : (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨x + a, hxa⟩ =
        (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨x, hx⟩ := by
      have hsum : (⟨x + a, hxa⟩ : C₁) = ⟨x, hx⟩ + ⟨a, hsub ha⟩ := rfl
      have hker : (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨a, hsub ha⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ha
      rw [hsum, map_add, hker, add_zero]
    by_cases hq : (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨x, hx⟩ = q
    · rw [cssCosetVector_eval_of_mem α C₁ C₂ q hxa (hmk.trans hq),
        cssCosetVector_eval_of_mem α C₁ C₂ q hx hq]
    · rw [cssCosetVector_eval_of_mkQ_ne α C₁ C₂ q hxa (hmk ▸ hq),
        cssCosetVector_eval_of_mkQ_ne α C₁ C₂ q hx hq]
  · rw [cssCosetVector_eval_of_not_mem α C₁ C₂ q
        (fun hm ↦ hx (by simpa using C₁.sub_mem hm (hsub ha))),
      cssCosetVector_eval_of_not_mem α C₁ C₂ q hx]

omit [DecidableEq J] in
private lemma card_euclideanDual_eq [Fintype F] (C : LinearCode F J) :
    Nat.card C.euclideanDual = Fintype.card F ^ (Fintype.card J - Module.finrank F C) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C.euclideanDual), Nat.card_eq_fintype_card]
  congr 1; have := Submodule.finrank_add_finrank_euclideanDual C; omega

/-- Each CSS coset vector has squared Euclidean norm `|F| ^ (|J| - finrank C₂)`. -/
theorem inner_cssCosetVector_self [Fintype F] (α : Module.Basis I (ZMod p) F)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    inner ℂ (cssCosetVector α C₁ C₂ q) (cssCosetVector α C₁ C₂ q) =
      (Fintype.card F ^ (Fintype.card J - Module.finrank F C₂) : ℂ) := by
  classical
  let K := C₂.euclideanDual.comap C₁.subtype
  rw [PiLp.inner_apply, ← (wordCoordEquiv α J).sum_comp]
  let x₀ : C₁ := Quotient.out q
  have hx₀ : K.mkQ x₀ = q := Quotient.out_eq q
  let f : C₂.euclideanDual → J → F := fun a ↦ x₀.val + a.val
  have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ Subtype.ext (add_left_cancel h)
  have hf_mem : ∀ a : C₂.euclideanDual, f a ∈ C₁ := fun a ↦ C₁.add_mem x₀.property (hsub a.property)
  have hf_mk : ∀ a : C₂.euclideanDual, K.mkQ ⟨f a, hf_mem a⟩ = q := fun a ↦ by
    have hsum : (⟨f a, hf_mem a⟩ : C₁) = x₀ + ⟨a.val, hsub a.property⟩ := rfl
    have hker : K.mkQ ⟨a.val, hsub a.property⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr a.property
    rw [hsum, map_add, hx₀, hker, add_zero]
  let _ := Fintype.ofFinite C₂.euclideanDual
  let s : Finset (J → F) := Finset.univ.image f
  have hs_mem : ∀ y : J → F, y ∈ s ↔ ∃ hy : y ∈ C₁, K.mkQ ⟨y, hy⟩ = q := fun y ↦ by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ ⟨hf_mem a, hf_mk a⟩, fun ⟨hy, hmk⟩ ↦ ?_⟩
    exact ⟨⟨y - x₀.val, (Submodule.Quotient.eq K).mp (hmk.trans hx₀.symm)⟩, by dsimp [f]; abel⟩
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · have h1 : ∀ y ∈ s,
        inner ℂ (cssCosetVector α C₁ C₂ q (wordCoordEquiv α J y))
          (cssCosetVector α C₁ C₂ q (wordCoordEquiv α J y)) = 1 := fun y hy ↦ by
      obtain ⟨hyC, hmk⟩ := (hs_mem y).mp hy
      rw [cssCosetVector_eval_of_mem α C₁ C₂ q hyC hmk]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_euclideanDual_eq]; simp
  · intro y _ hy_not
    by_cases hyC : y ∈ C₁
    · rw [cssCosetVector_eval_of_mkQ_ne α C₁ C₂ q hyC
        (fun hc ↦ hy_not ((hs_mem y).mpr ⟨hyC, hc⟩))]; simp
    · rw [cssCosetVector_eval_of_not_mem α C₁ C₂ q hyC]; simp

/-- Distinct CSS coset vectors are orthogonal. -/
theorem inner_cssCosetVector_of_ne [Finite F] (α : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F J) {q₁ q₂ : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)} (hq : q₁ ≠ q₂) :
    inner ℂ (cssCosetVector α C₁ C₂ q₁) (cssCosetVector α C₁ C₂ q₂) = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [PiLp.inner_apply, ← (wordCoordEquiv α J).sum_comp]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hyC : y ∈ C₁
  · by_cases h1 : (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨y, hyC⟩ = q₁
    · rw [cssCosetVector_eval_of_mkQ_ne α C₁ C₂ q₂ hyC (fun hc ↦ hq (h1.symm.trans hc))]; simp
    · rw [cssCosetVector_eval_of_mkQ_ne α C₁ C₂ q₁ hyC h1]; simp
  · rw [cssCosetVector_eval_of_not_mem α C₁ C₂ q₁ hyC]; simp

private lemma linearIndependent_cssCosetVector [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    LinearIndependent ℂ
      (fun q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype) ↦
        (⟨cssCosetVector α C₁ C₂ q, cssCosetVector_mem_cssCodeSubspace hαβ hsub q⟩ :
          cssCodeSubspace α β C₁ C₂)) := by
  classical
  let _ := Fintype.ofFinite F
  let K := C₂.euclideanDual.comap C₁.subtype
  have hfinQ : Finite (C₁ ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  let _ := Fintype.ofFinite (C₁ ⧸ K)
  rw [Fintype.linearIndependent_iff]
  intro c hc q₀
  have hval : ∑ q : C₁ ⧸ K, c q • cssCosetVector α C₁ C₂ q = 0 := by
    simpa using congrArg Subtype.val hc
  have hin : inner ℂ (cssCosetVector α C₁ C₂ q₀)
      (∑ q : C₁ ⧸ K, c q • cssCosetVector α C₁ C₂ q) = 0 := by rw [hval, inner_zero_right]
  rw [inner_sum] at hin; simp_rw [inner_smul_right] at hin
  rw [Finset.sum_eq_single q₀] at hin
  · rw [inner_cssCosetVector_self α hsub q₀] at hin
    exact (mul_eq_zero.mp hin).resolve_right
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · intro q _ hne; rw [inner_cssCosetVector_of_ne α C₁ C₂ hne.symm, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma top_le_span_cssCosetVector [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    ⊤ ≤ Submodule.span ℂ
      (Set.range (fun q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype) ↦
        (⟨cssCosetVector α C₁ C₂ q, cssCosetVector_mem_cssCodeSubspace hαβ hsub q⟩ :
          cssCodeSubspace α β C₁ C₂))) := by
  classical
  let _ := Fintype.ofFinite F
  let K := C₂.euclideanDual.comap C₁.subtype
  have hfinQ : Finite (C₁ ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  let _ := Fintype.ofFinite (C₁ ⧸ K)
  let v : (C₁ ⧸ K) → cssCodeSubspace α β C₁ C₂ :=
    fun q ↦ ⟨cssCosetVector α C₁ C₂ q, cssCosetVector_mem_cssCodeSubspace hαβ hsub q⟩
  rintro u -
  have hu_eq : u = ∑ q : C₁ ⧸ K, u.val (wordCoordEquiv α J (Quotient.out q : C₁).val) • v q := by
    apply Subtype.ext; ext σ
    obtain ⟨x, rfl⟩ := (wordCoordEquiv α J).surjective σ
    have hcoe : ((∑ q : C₁ ⧸ K,
          u.val (wordCoordEquiv α J (Quotient.out q : C₁).val) • v q :
          cssCodeSubspace α β C₁ C₂) : EuclideanSpace ℂ (J → I → ZMod p)) =
        ∑ q : C₁ ⧸ K, u.val (wordCoordEquiv α J (Quotient.out q : C₁).val) •
          cssCosetVector α C₁ C₂ q := by simp [v]
    rw [hcoe]
    change u.val.ofLp (wordCoordEquiv α J x) =
      (WithLp.ofLp (∑ q : C₁ ⧸ K,
        u.val (wordCoordEquiv α J (Quotient.out q : C₁).val) • cssCosetVector α C₁ C₂ q))
        (wordCoordEquiv α J x)
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨hsupp, hinv⟩ := (mem_cssCodeSubspace_iff_coord hαβ C₁ C₂ u.val).mp u.property
    simp_rw [← wordCoordEquiv_apply α J] at hsupp hinv
    by_cases hx : x ∈ C₁
    · let q₀ : C₁ ⧸ K := K.mkQ ⟨x, hx⟩
      rw [Finset.sum_eq_single q₀]
      · rw [cssCosetVector_eval_of_mem α C₁ C₂ q₀ hx rfl, mul_one]
        have hdiff : (⟨x, hx⟩ : C₁) - Quotient.out q₀ ∈ K :=
          (Submodule.Quotient.eq K).mp (Quotient.out_eq q₀).symm
        have hx_split : x = (Quotient.out q₀ : C₁).val + (x - (Quotient.out q₀ : C₁).val) := by abel
        conv_lhs => rw [hx_split]
        exact hinv (Quotient.out q₀ : C₁).val (x - (Quotient.out q₀ : C₁).val) hdiff
      · intro q _ hne; rw [cssCosetVector_eval_of_mkQ_ne α C₁ C₂ q hx (Ne.symm hne), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [hsupp x hx]; symm
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [cssCosetVector_eval_of_not_mem α C₁ C₂ q hx, mul_zero]
  rw [hu_eq]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

/-- Explicit orthogonal `ℂ`-basis of `cssCodeSubspace α β C₁ C₂` indexed by the quotient
`C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)`. -/
noncomputable def cssCodeBasis [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    Module.Basis (C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) ℂ (cssCodeSubspace α β C₁ C₂) :=
  Module.Basis.mk (linearIndependent_cssCosetVector hαβ hsub) (top_le_span_cssCosetVector hαβ hsub)

/-- Evaluation of `InformationTheory.Coding.cssCodeBasis` at a coset `q`. -/
@[simp, grind =]
theorem cssCodeBasis_apply [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    (cssCodeBasis hαβ hsub q : EuclideanSpace ℂ (J → I → ZMod p)) = cssCosetVector α C₁ C₂ q := by
  simp [cssCodeBasis]

/-- Squared Euclidean norm of each basis vector in `InformationTheory.Coding.cssCodeBasis`. -/
theorem inner_cssCodeBasis_self [Fintype F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    (q : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    inner ℂ (cssCodeBasis hαβ hsub q : EuclideanSpace ℂ (J → I → ZMod p))
        (cssCodeBasis hαβ hsub q : EuclideanSpace ℂ (J → I → ZMod p)) =
      (Fintype.card F ^ (Fintype.card J - Module.finrank F C₂) : ℂ) := by
  rw [cssCodeBasis_apply, inner_cssCosetVector_self α hsub q]

/-- Pairwise orthogonality of distinct basis vectors in `InformationTheory.Coding.cssCodeBasis`. -/
theorem inner_cssCodeBasis_of_ne [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    {q₁ q₂ : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)} (hq : q₁ ≠ q₂) :
    inner ℂ (cssCodeBasis hαβ hsub q₁ : EuclideanSpace ℂ (J → I → ZMod p))
        (cssCodeBasis hαβ hsub q₂ : EuclideanSpace ℂ (J → I → ZMod p)) = 0 := by
  rw [cssCodeBasis_apply, cssCodeBasis_apply, inner_cssCosetVector_of_ne α C₁ C₂ hq]

omit [DecidableEq J] in
private lemma finrank_quotient_comap_eq {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    Module.finrank F (C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) =
      Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card J := by
  have hq := (C₂.euclideanDual.comap C₁.subtype).finrank_quotient_add_finrank
  have hmap : Module.finrank F (C₂.euclideanDual.comap C₁.subtype) =
      Module.finrank F C₂.euclideanDual := (Submodule.comapSubtypeEquivOfLe hsub).finrank_eq
  have hdual := Submodule.finrank_add_finrank_euclideanDual C₂
  omega

/-- Exact complex dimension of the CSS quantum code subspace:
`finrank ℂ (cssCodeSubspace α β C₁ C₂) = |F| ^ (finrank C₁ + finrank C₂ - |J|)`. -/
theorem finrank_cssCodeSubspace [Fintype F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    Module.finrank ℂ (cssCodeSubspace α β C₁ C₂) =
      Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card J) := by
  classical
  let K := C₂.euclideanDual.comap C₁.subtype
  have hfinQ : Finite (C₁ ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  let _ := Fintype.ofFinite (C₁ ⧸ K)
  rw [Module.finrank_eq_card_basis (cssCodeBasis hαβ hsub), ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := C₁ ⧸ K), Nat.card_eq_fintype_card,
    finrank_quotient_comap_eq hsub]

/-- Whenever `(α, β)` is trace-dual and `C₂.euclideanDual ≤ C₁`, the CSS code subspace is
nontrivial. -/
theorem nontrivial_cssCodeSubspace [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    Nontrivial (cssCodeSubspace α β C₁ C₂) := by
  let _ := Fintype.ofFinite F
  rw [← Module.finrank_pos_iff (R := ℂ), finrank_cssCodeSubspace hαβ hsub]
  exact pow_pos Fintype.card_pos _

/-- Whenever `|J| < finrank C₁ + finrank C₂` and `C₂.euclideanDual ≤ C₁`, the CSS code subspace
has complex dimension at least `2`. -/
theorem two_le_finrank_cssCodeSubspace_of_lt [Finite F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    (hlt : Fintype.card J < Module.finrank F C₁ + Module.finrank F C₂) :
    2 ≤ Module.finrank ℂ (cssCodeSubspace α β C₁ C₂) := by
  let _ := Fintype.ofFinite F
  rw [finrank_cssCodeSubspace hαβ hsub]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hexp : 1 ≤ Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card J := by omega
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ Fintype.card F ^ 1 := Nat.pow_le_pow_left hq 1
    _ ≤ Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card J) :=
      Nat.pow_le_pow_right (by omega) hexp

end Dimension

/-! ### 4. Pauli weight, CSS distance, Knill--Laflamme detection, and sharpness -/

section DistanceAndKnillLaflamme

/-- Symplectic Pauli weight `wt_P(a, b) = #{j : (a j, b j) ≠ (0, 0)}` of a pair of error vectors
`a, b : J → F`. -/
noncomputable def pauliWeight {F J : Type*} [Zero F] [Fintype J] (a b : J → F) : ℕ := by
  classical exact hammingNorm (fun j ↦ (a j, b j))

/-- Definitional expansion of `InformationTheory.Coding.pauliWeight`. -/
theorem pauliWeight_def {F J : Type*} [Zero F] [Fintype J] [DecidableEq F] (a b : J → F) :
    pauliWeight a b = hammingNorm (fun j ↦ (a j, b j)) := by
  classical simp only [pauliWeight, hammingNorm]

/-- The `X`-part Hamming weight is at most the Pauli weight. -/
theorem hammingNorm_le_pauliWeight_left {F J : Type*} [Zero F] [Fintype J] [DecidableEq F]
    (a b : J → F) : hammingNorm a ≤ pauliWeight a b := by
  rw [pauliWeight_def]
  refine hammingNorm_le_hammingNorm_of_support_subset fun j hj ↦ ?_
  simp only [Function.mem_support, ne_eq, Prod.mk_eq_zero, not_and] at hj ⊢
  exact fun ha ↦ (hj ha).elim

/-- The `Z`-part Hamming weight is at most the Pauli weight. -/
theorem hammingNorm_le_pauliWeight_right {F J : Type*} [Zero F] [Fintype J] [DecidableEq F]
    (a b : J → F) : hammingNorm b ≤ pauliWeight a b := by
  rw [pauliWeight_def]
  refine hammingNorm_le_hammingNorm_of_support_subset fun j hj ↦ ?_
  simp only [Function.mem_support, ne_eq, Prod.mk_eq_zero, not_and] at hj ⊢
  exact fun _ hb ↦ hj hb

/-- Pauli weight with zero `X`-part equals the Hamming weight of the `Z`-part. -/
@[simp, grind =]
theorem pauliWeight_zero_left {F J : Type*} [Zero F] [Fintype J] [DecidableEq F] (b : J → F) :
    pauliWeight (0 : J → F) b = hammingNorm b := by
  rw [pauliWeight_def]; exact hammingNorm_eq_hammingNorm_of_support_eq (by ext j; simp)

/-- Pauli weight with zero `Z`-part equals the Hamming weight of the `X`-part. -/
@[simp, grind =]
theorem pauliWeight_zero_right {F J : Type*} [Zero F] [Fintype J] [DecidableEq F] (a : J → F) :
    pauliWeight a (0 : J → F) = hammingNorm a := by
  rw [pauliWeight_def]; exact hammingNorm_eq_hammingNorm_of_support_eq (by ext j; simp)

/-- Minimum distance `d_CSS(C₁, C₂)` of a CSS code pair `(C₁, C₂)`. -/
noncomputable def cssDistance {F J : Type*} [Field F] [Fintype J] [DecidableEq F]
    (C₁ C₂ : LinearCode F J) : ℕ :=
  if C₁ = C₂.euclideanDual then sInf (hammingNorm '' ((C₁ : Set (J → F)) \ {0}))
  else sInf (hammingNorm '' (((C₁ : Set (J → F)) \ (C₂.euclideanDual : Set (J → F))) ∪
    ((C₂ : Set (J → F)) \ (C₁.euclideanDual : Set (J → F)))))

/-- Definitional expansion of `InformationTheory.Coding.cssDistance`. -/
theorem cssDistance_def {F J : Type*} [Field F] [Fintype J] [DecidableEq F]
    (C₁ C₂ : LinearCode F J) :
    cssDistance C₁ C₂ =
      if C₁ = C₂.euclideanDual then sInf (hammingNorm '' ((C₁ : Set (J → F)) \ {0}))
      else sInf (hammingNorm '' (((C₁ : Set (J → F)) \ (C₂.euclideanDual : Set (J → F))) ∪
        ((C₂ : Set (J → F)) \ (C₁.euclideanDual : Set (J → F))))) := by rfl

/-- When `C₂.euclideanDual ≤ C₁`, the minimum of the classical minimum distances of `C₁` and `C₂`
lower-bounds `cssDistance C₁ C₂`. -/
theorem min_hammingMinDist_le_cssDistance {F J : Type*} [Field F] [Fintype J] [DecidableEq F]
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) :
    min (Set.hammingMinDist (C₁ : Set (J → F))) (Set.hammingMinDist (C₂ : Set (J → F))) ≤
      cssDistance C₁ C₂ := by
  rw [cssDistance_def]
  split_ifs with heq
  · have hset : hammingNorm '' ((C₁ : Set (J → F)) \ {0}) =
        {d | ∃ x ∈ C₁.toAddSubgroup, x ≠ 0 ∧ hammingNorm x = d} := by ext d; simp [and_assoc]
    rw [hset, ← Set.hammingMinDist_eq_sInf_hammingNorm]; exact min_le_left _ _
  · obtain ⟨x₀, hx₀, hx₀_not⟩ := Set.not_subset.mp
      (fun hle ↦ heq (le_antisymm hle hsub) : ¬ (C₁ ≤ C₂.euclideanDual))
    let S : Set (J → F) := ((C₁ : Set (J → F)) \ (C₂.euclideanDual : Set (J → F))) ∪
      ((C₂ : Set (J → F)) \ (C₁.euclideanDual : Set (J → F)))
    obtain ⟨y, hyS, hy_eq⟩ := Nat.sInf_mem
      (⟨hammingNorm x₀, x₀, Or.inl ⟨hx₀, hx₀_not⟩, rfl⟩ : (hammingNorm '' S).Nonempty)
    rw [← hy_eq]
    rcases hyS with ⟨hyC₁, hy_not⟩ | ⟨hyC₂, hy_not⟩
    · exact (min_le_left _ _).trans (Set.hammingMinDist_le_hammingNorm C₁.zero_mem hyC₁
        (fun h0 ↦ hy_not (h0 ▸ C₂.euclideanDual.zero_mem)))
    · exact (min_le_right _ _).trans (Set.hammingMinDist_le_hammingNorm C₂.zero_mem hyC₂
        (fun h0 ↦ hy_not (h0 ▸ C₁.euclideanDual.zero_mem)))

/-- Self-dual-containing specialization: if `C.euclideanDual ≤ C`, then the classical minimum
distance of `C` lower-bounds `cssDistance C C`. -/
theorem hammingMinDist_le_cssDistance_self {F J : Type*} [Field F] [Fintype J] [DecidableEq F]
    {C : LinearCode F J} (hsub : C.euclideanDual ≤ C) :
    Set.hammingMinDist (C : Set (J → F)) ≤ cssDistance C C := by
  simpa using min_hammingMinDist_le_cssDistance hsub

private lemma mem_euclideanDual_of_mem_of_hammingNorm_lt_cssDistance {F J : Type*} [Field F]
    [Fintype J] [DecidableEq F] {C₁ C₂ : LinearCode F J} {a : J → F} (ha : a ∈ C₁)
    (hw : hammingNorm a < cssDistance C₁ C₂) : a ∈ C₂.euclideanDual := by
  by_cases heq : C₁ = C₂.euclideanDual
  · exact heq ▸ ha
  · by_contra hnot
    have hle : cssDistance C₁ C₂ ≤ hammingNorm a := by
      rw [cssDistance_def]; split_ifs; exact Nat.sInf_le ⟨a, Or.inl ⟨ha, hnot⟩, rfl⟩
    omega

private lemma mem_euclideanDual_of_mem_right_of_hammingNorm_lt_cssDistance {F J : Type*} [Field F]
    [Fintype J] [DecidableEq F] {C₁ C₂ : LinearCode F J} {b : J → F} (hb : b ∈ C₂)
    (hw : hammingNorm b < cssDistance C₁ C₂) : b ∈ C₁.euclideanDual := by
  by_cases heq : C₁ = C₂.euclideanDual
  · exact (by rw [heq, Submodule.euclideanDual_euclideanDual] : C₂ = C₁.euclideanDual) ▸ hb
  · by_contra hnot
    have hle : cssDistance C₁ C₂ ≤ hammingNorm b := by
      rw [cssDistance_def]; split_ifs; exact Nat.sInf_le ⟨b, Or.inr ⟨hb, hnot⟩, rfl⟩
    omega

section KnillLaflamme

variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma inner_cssCosetVector_toEuclideanLin_eq_zero_of_not_mem_left
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} {a : J → F} (ha : a ∉ C₁) (b : J → F)
    (q₁ q₂ : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    inner ℂ (cssCosetVector α C₁ C₂ q₁)
      (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetVector α C₁ C₂ q₂)) = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [PiLp.inner_apply, ← (wordCoordEquiv α J).sum_comp]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [toEuclideanLin_quditPauli_eval hαβ a b y]
  by_cases hy : y ∈ C₁
  · rw [cssCosetVector_eval_of_not_mem α C₁ C₂ q₂
      (fun hm ↦ ha (by simpa using C₁.sub_mem hy hm))]; simp
  · rw [cssCosetVector_eval_of_not_mem α C₁ C₂ q₁ hy]; simp

private lemma inner_cssCosetVector_toEuclideanLin_eq_zero_of_not_mem_right
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) (a : J → F) {b : J → F}
    (hb : b ∉ C₂) (q₁ q₂ : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype)) :
    inner ℂ (cssCosetVector α C₁ C₂ q₁)
      (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetVector α C₁ C₂ q₂)) = 0 := by
  obtain ⟨d, hd, htr⟩ := exists_dual_trace_ne_zero_of_not_mem (p := p) hb
  have hconj : (Matrix.quditPauli α β d 0)ᴴ * Matrix.quditPauli α β a b *
      Matrix.quditPauli α β d 0 =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p d b) •
        Matrix.quditPauli α β a b := by
    rw [Matrix.mul_assoc, Matrix.quditPauli_mul_comm hαβ a b d 0,
      Matrix.quditSymplecticTrace_zero_right, sub_zero, mul_smul_comm, ← Matrix.mul_assoc,
      Matrix.quditPauli_conjTranspose_mul_self, Matrix.one_mul]
  have hfix : ∀ q, Matrix.toEuclideanLin (Matrix.quditPauli α β d 0) (cssCosetVector α C₁ C₂ q) =
      cssCosetVector α C₁ C₂ q := fun q ↦
    ((mem_cssCodeSubspace_iff α β C₁ C₂).mp (cssCosetVector_mem_cssCodeSubspace hαβ hsub q)).1 d hd
  have hin : inner ℂ (cssCosetVector α C₁ C₂ q₁)
      (Matrix.toEuclideanLin ((Matrix.quditPauli α β d 0)ᴴ * Matrix.quditPauli α β a b *
        Matrix.quditPauli α β d 0) (cssCosetVector α C₁ C₂ q₂)) =
      inner ℂ (cssCosetVector α C₁ C₂ q₁)
        (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetVector α C₁ C₂ q₂)) := by
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, hfix q₂, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, hfix q₁]
  rw [hconj, map_smul, LinearMap.smul_apply, inner_smul_right] at hin
  have hsub0 : (WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p d b) - 1) *
      inner ℂ (cssCosetVector α C₁ C₂ q₁)
        (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetVector α C₁ C₂ q₂)) = 0 := by
    linear_combination hin
  exact (mul_eq_zero.mp hsub0).resolve_left
    (sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp htr))

private lemma inner_cssCosetVector_toEuclideanLin_of_mem_eq
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) {a b : J → F}
    (ha : a ∈ C₁) (hb : b ∈ C₂) (x₂ : C₁) :
    inner ℂ
      (cssCosetVector α C₁ C₂
        ((C₂.euclideanDual.comap C₁.subtype).mkQ x₂ +
          (C₂.euclideanDual.comap C₁.subtype).mkQ ⟨a, ha⟩))
      (Matrix.toEuclideanLin (Matrix.quditPauli α β a b)
        (cssCosetVector α C₁ C₂ ((C₂.euclideanDual.comap C₁.subtype).mkQ x₂))) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x₂.val) *
        (Nat.card F ^ (Fintype.card J - Module.finrank F C₂) : ℂ) := by
  classical
  let _ := Fintype.ofFinite F
  let K := C₂.euclideanDual.comap C₁.subtype
  let q₂ : C₁ ⧸ K := K.mkQ x₂
  let qa : C₁ ⧸ K := K.mkQ ⟨a, ha⟩
  rw [PiLp.inner_apply, ← (wordCoordEquiv α J).sum_comp]
  have hterm : ∀ y : J → F,
      inner ℂ (cssCosetVector α C₁ C₂ (q₂ + qa) (wordCoordEquiv α J y))
        ((Matrix.toEuclideanLin (Matrix.quditPauli α β a b) (cssCosetVector α C₁ C₂ q₂))
          (wordCoordEquiv α J y)) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b x₂.val) *
        inner ℂ (cssCosetVector α C₁ C₂ (q₂ + qa) (wordCoordEquiv α J y))
          (cssCosetVector α C₁ C₂ (q₂ + qa) (wordCoordEquiv α J y)) := fun y ↦ by
    rw [toEuclideanLin_quditPauli_eval hαβ a b y]
    by_cases hy : y ∈ C₁
    · have hya : y - a ∈ C₁ := C₁.sub_mem hy ha
      by_cases hmk : K.mkQ ⟨y, hy⟩ = q₂ + qa
      · have hmk' : K.mkQ ⟨y - a, hya⟩ = q₂ := by
          have hdiff : (⟨y - a, hya⟩ : C₁) = ⟨y, hy⟩ - ⟨a, ha⟩ := rfl
          rw [hdiff, map_sub, hmk, add_sub_cancel_right]
        have hdot : b ⬝ᵥ (y - a - x₂.val) = 0 :=
          Submodule.mem_euclideanDual.mp ((Submodule.Quotient.eq K).mp hmk') b hb
        have htr : Matrix.quditSymplecticTrace p b (y - a) =
            Matrix.quditSymplecticTrace p b x₂.val := by
          have hsub_tr : Matrix.quditSymplecticTrace p b (y - a - x₂.val) = 0 := by
            rw [quditSymplecticTrace_eq_trace_dotProduct, hdot, map_zero]
          rw [Matrix.quditSymplecticTrace_sub_right] at hsub_tr
          exact sub_eq_zero.mp hsub_tr
        rw [cssCosetVector_eval_of_mem α C₁ C₂ (q₂ + qa) hy hmk,
          cssCosetVector_eval_of_mem α C₁ C₂ q₂ hya hmk', htr, ← smul_eq_mul, inner_smul_right]
      · rw [cssCosetVector_eval_of_mkQ_ne α C₁ C₂ (q₂ + qa) hy hmk]; simp
    · rw [cssCosetVector_eval_of_not_mem α C₁ C₂ (q₂ + qa) hy]; simp
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.mul_sum]
  have hinner : ∑ y : J → F,
      inner ℂ (cssCosetVector α C₁ C₂ (q₂ + qa) (wordCoordEquiv α J y))
        (cssCosetVector α C₁ C₂ (q₂ + qa) (wordCoordEquiv α J y)) =
      inner ℂ (cssCosetVector α C₁ C₂ (q₂ + qa)) (cssCosetVector α C₁ C₂ (q₂ + qa)) := by
    rw [PiLp.inner_apply, ← (wordCoordEquiv α J).sum_comp]
  rw [hinner, inner_cssCosetVector_self α hsub, Nat.card_eq_fintype_card]

private lemma inner_eq_double_sum_cssCodeBasis
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁)
    [Fintype (C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype))]
    (T : EuclideanSpace ℂ (J → I → ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (J → I → ZMod p))
    {ψ₁ ψ₂ : EuclideanSpace ℂ (J → I → ZMod p)}
    (hψ₁ : ψ₁ ∈ cssCodeSubspace α β C₁ C₂) (hψ₂ : ψ₂ ∈ cssCodeSubspace α β C₁ C₂) :
    inner ℂ ψ₁ (T ψ₂) =
      ∑ q₁ : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype),
        ∑ q₂ : C₁ ⧸ (C₂.euclideanDual.comap C₁.subtype),
          star ((cssCodeBasis hαβ hsub).repr ⟨ψ₁, hψ₁⟩ q₁) *
            ((cssCodeBasis hαβ hsub).repr ⟨ψ₂, hψ₂⟩ q₂) *
            inner ℂ (cssCosetVector α C₁ C₂ q₁) (T (cssCosetVector α C₁ C₂ q₂)) := by
  let b := cssCodeBasis hαβ hsub
  let K := C₂.euclideanDual.comap C₁.subtype
  have hexp : ∀ {ψ : EuclideanSpace ℂ (J → I → ZMod p)} (hψ : ψ ∈ cssCodeSubspace α β C₁ C₂),
      ψ = ∑ q : C₁ ⧸ K, b.repr ⟨ψ, hψ⟩ q • cssCosetVector α C₁ C₂ q := fun {ψ} hψ ↦ by
    have hm := map_sum (cssCodeSubspace α β C₁ C₂).subtype
      (fun q : C₁ ⧸ K ↦ b.repr ⟨ψ, hψ⟩ q • b q) Finset.univ
    refine (congrArg Subtype.val (b.sum_repr ⟨ψ, hψ⟩)).symm.trans (hm.trans ?_)
    exact Finset.sum_congr rfl fun q _ ↦
      congrArg (fun v : EuclideanSpace ℂ (J → I → ZMod p) ↦ b.repr ⟨ψ, hψ⟩ q • v)
        (cssCodeBasis_apply hαβ hsub q)
  conv_lhs => rw [hexp hψ₁]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  conv_lhs => rw [hexp hψ₂]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right]; dsimp only [b]; rw [← mul_assoc]; rfl

/-- **Knill--Laflamme Pauli error-detection condition for CSS codes**: for any trace-dual basis
pair `(α, β)` and codes `C₂.euclideanDual ≤ C₁`, every multi-qudit Pauli error `quditPauli α β a b`
of symplectic weight strictly below `cssDistance C₁ C₂` acts on `cssCodeSubspace α β C₁ C₂` as a
scalar multiple of the orthogonal projector. -/
theorem cssCodeSubspace_knill_laflamme [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hsub : C₂.euclideanDual ≤ C₁) {a b : J → F}
    (hw : pauliWeight a b < cssDistance C₁ C₂) :
    ∃ c : ℂ, ∀ ψ₁ ∈ cssCodeSubspace α β C₁ C₂, ∀ ψ₂ ∈ cssCodeSubspace α β C₁ C₂,
      inner ℂ ψ₁ (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) =
        c * inner ℂ ψ₁ ψ₂ := by
  classical
  let K := C₂.euclideanDual.comap C₁.subtype
  have hfinQ : Finite (C₁ ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  let _ := Fintype.ofFinite (C₁ ⧸ K)
  by_cases ha : a ∈ C₁
  · by_cases hb : b ∈ C₂
    · refine ⟨1, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
      have ha_dual := mem_euclideanDual_of_mem_of_hammingNorm_lt_cssDistance ha
        ((hammingNorm_le_pauliWeight_left a b).trans_lt hw)
      have hb_dual := mem_euclideanDual_of_mem_right_of_hammingNorm_lt_cssDistance hb
        ((hammingNorm_le_pauliWeight_right a b).trans_lt hw)
      have hfix : Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂ = ψ₂ := by
        rw [← quditPauli_X_mul_Z hαβ a b, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          ((mem_cssCodeSubspace_iff α β C₁ C₂).mp hψ₂).2 b hb_dual,
          ((mem_cssCodeSubspace_iff α β C₁ C₂).mp hψ₂).1 a ha_dual]
      rw [hfix, one_mul]
    · refine ⟨0, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
      rw [inner_eq_double_sum_cssCodeBasis hαβ hsub _ hψ₁ hψ₂, zero_mul]
      exact Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
        rw [inner_cssCosetVector_toEuclideanLin_eq_zero_of_not_mem_right hαβ hsub a hb, mul_zero]
  · refine ⟨0, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
    rw [inner_eq_double_sum_cssCodeBasis hαβ hsub _ hψ₁ hψ₂, zero_mul]
    exact Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
      rw [inner_cssCosetVector_toEuclideanLin_eq_zero_of_not_mem_left hαβ ha b, mul_zero]

/-- **Sharpness of the CSS minimum distance**: whenever `C₂.euclideanDual < C₁`, there exists a
multi-qudit Pauli operator `quditPauli α β a b` of weight equal to `cssDistance C₁ C₂` that violates
the Knill--Laflamme condition on `cssCodeSubspace α β C₁ C₂`. -/
theorem cssCodeSubspace_not_knill_laflamme_at_cssDistance [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F J} (hstrict : C₂.euclideanDual < C₁) :
    ∃ a b : J → F, pauliWeight a b = cssDistance C₁ C₂ ∧
      ¬ (∃ c : ℂ, ∀ ψ₁ ∈ cssCodeSubspace α β C₁ C₂, ∀ ψ₂ ∈ cssCodeSubspace α β C₁ C₂,
        inner ℂ ψ₁ (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) =
          c * inner ℂ ψ₁ ψ₂) := by
  let _ := Fintype.ofFinite F
  have hsub : C₂.euclideanDual ≤ C₁ := le_of_lt hstrict
  have hne : C₁ ≠ C₂.euclideanDual := (ne_of_lt hstrict).symm
  obtain ⟨x₀, hx₀, hx₀_not⟩ := Set.not_subset.mp (not_le_of_gt hstrict)
  let S : Set (J → F) := ((C₁ : Set (J → F)) \ (C₂.euclideanDual : Set (J → F))) ∪
    ((C₂ : Set (J → F)) \ (C₁.euclideanDual : Set (J → F)))
  obtain ⟨w, hwS, hw_eq⟩ := Nat.sInf_mem
    (⟨hammingNorm x₀, x₀, Or.inl ⟨hx₀, hx₀_not⟩, rfl⟩ : (hammingNorm '' S).Nonempty)
  have hdist_w : hammingNorm w = cssDistance C₁ C₂ := by
    rw [cssDistance_def]
    split_ifs with h
    · exact (hne h).elim
    · exact hw_eq
  let K := C₂.euclideanDual.comap C₁.subtype
  have hN_ne : (Fintype.card F ^ (Fintype.card J - Module.finrank F C₂) : ℂ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rcases hwS with ⟨hw₁, hw_not⟩ | ⟨hw₂, hw_not⟩
  · refine ⟨w, 0, by rw [pauliWeight_zero_right, hdist_w], ?_⟩
    rintro ⟨c, hc⟩
    let qw : C₁ ⧸ K := K.mkQ ⟨w, hw₁⟩
    have hqw_ne : qw ≠ K.mkQ 0 := fun h0 ↦ hw_not ((Submodule.Quotient.mk_eq_zero K).mp
      (h0.trans (map_zero K.mkQ)))
    have hact := hc (cssCosetVector α C₁ C₂ qw) (cssCosetVector_mem_cssCodeSubspace hαβ hsub qw)
      (cssCosetVector α C₁ C₂ (K.mkQ 0)) (cssCosetVector_mem_cssCodeSubspace hαβ hsub _)
    have hqw_eq : qw = K.mkQ 0 + K.mkQ ⟨w, hw₁⟩ := by rw [map_zero, zero_add]
    rw [hqw_eq, inner_cssCosetVector_toEuclideanLin_of_mem_eq hαβ hsub hw₁ C₂.zero_mem 0,
      Nat.card_eq_fintype_card, ← hqw_eq, inner_cssCosetVector_of_ne α C₁ C₂ hqw_ne] at hact
    simp only [ZeroMemClass.coe_zero, Matrix.quditSymplecticTrace_zero_left,
      WeylHeisenberg.rootOfUnity_zero, one_mul, mul_zero] at hact
    exact hN_ne hact
  · refine ⟨0, w, by rw [pauliWeight_zero_left, hdist_w], ?_⟩
    rintro ⟨c, hc⟩
    have hw_not' : w ∉ C₁.euclideanDual := hw_not
    rw [Submodule.mem_euclideanDual] at hw_not'; push Not at hw_not'
    obtain ⟨x₁, hx₁, hdot⟩ := hw_not'
    have hnd : ¬ ∀ t : F, Algebra.trace (ZMod p) F (t * (x₁ ⬝ᵥ w)) = 0 := fun hall ↦
      hdot ((traceForm_nondegenerate (ZMod p) F).2 (x₁ ⬝ᵥ w) fun t ↦ by
        simpa [Algebra.traceForm_apply] using hall t)
    obtain ⟨t, ht⟩ := not_forall.mp hnd
    let x : C₁ := ⟨t • x₁, C₁.smul_mem t hx₁⟩
    have htr_ne : Matrix.quditSymplecticTrace p w x.val ≠ 0 := by
      rw [quditSymplecticTrace_eq_trace_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      exact ht
    have h0_add : K.mkQ 0 = K.mkQ 0 + K.mkQ ⟨0, C₁.zero_mem⟩ := by
      have hz : (⟨0, C₁.zero_mem⟩ : C₁) = 0 := rfl; rw [hz, map_zero, add_zero]
    have hact0 := hc (cssCosetVector α C₁ C₂ (K.mkQ 0 + K.mkQ ⟨0, C₁.zero_mem⟩))
      (cssCosetVector_mem_cssCodeSubspace hαβ hsub _)
      (cssCosetVector α C₁ C₂ (K.mkQ 0)) (cssCosetVector_mem_cssCodeSubspace hαβ hsub _)
    rw [inner_cssCosetVector_toEuclideanLin_of_mem_eq hαβ hsub C₁.zero_mem hw₂ 0,
      Nat.card_eq_fintype_card, ← h0_add, inner_cssCosetVector_self α hsub] at hact0
    simp only [ZeroMemClass.coe_zero, Matrix.quditSymplecticTrace_zero_right,
      WeylHeisenberg.rootOfUnity_zero, one_mul] at hact0
    have hc1 : c = 1 := by
      have hsubc : (1 - c) * (Fintype.card F ^ (Fintype.card J - Module.finrank F C₂) : ℂ) = 0 := by
        linear_combination hact0
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hsubc).resolve_right hN_ne)).symm
    let qx : C₁ ⧸ K := K.mkQ x
    have hqx_add : qx = K.mkQ x + K.mkQ ⟨0, C₁.zero_mem⟩ := by
      have hz : (⟨0, C₁.zero_mem⟩ : C₁) = 0 := rfl; rw [hz, map_zero, add_zero]
    have hactx := hc (cssCosetVector α C₁ C₂ (K.mkQ x + K.mkQ ⟨0, C₁.zero_mem⟩))
      (cssCosetVector_mem_cssCodeSubspace hαβ hsub _)
      (cssCosetVector α C₁ C₂ (K.mkQ x)) (cssCosetVector_mem_cssCodeSubspace hαβ hsub _)
    rw [inner_cssCosetVector_toEuclideanLin_of_mem_eq hαβ hsub C₁.zero_mem hw₂ x,
      Nat.card_eq_fintype_card, ← hqx_add, inner_cssCosetVector_self α hsub, hc1, one_mul] at hactx
    exact htr_ne ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp
      (mul_right_cancel₀ hN_ne (by simpa using hactx)))

end KnillLaflamme

end DistanceAndKnillLaflamme

/-! ### 5. Concrete binary CSS witnesses over `ZMod 2` -/

section BinaryWitnesses

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Canonical self-trace-dual `ZMod 2`-basis `Module.Basis.singleton Unit (ZMod 2)`. -/
noncomputable def binaryUnitBasis : Module.Basis Unit (ZMod 2) (ZMod 2) :=
  Module.Basis.singleton Unit (ZMod 2)

/-- `binaryUnitBasis` is self-trace-dual over `ZMod 2`. -/
theorem isTraceDualBasis_binaryUnitBasis :
    FiniteField.IsTraceDualBasis 2 binaryUnitBasis binaryUnitBasis := by
  rw [FiniteField.isTraceDualBasis_def]
  intro i j; rw [Subsingleton.elim i j]; simp [binaryUnitBasis]

private lemma not_mem_repetitionCode_of_ne {n : ℕ} {x : Fin (n + 2) → ZMod 2}
    (i j : Fin (n + 2)) (hij : x i ≠ x j) : x ∉ repetitionCode (ZMod 2) (Fin (n + 2)) := by
  rw [mem_repetitionCode]; rintro ⟨a, rfl⟩; exact hij rfl

/-- Strict dual inclusion `(singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual <
singleParityCheckCode (ZMod 2) (Fin 4)` for the `[[4, 2, 2]]_2` binary CSS code. -/
theorem euclideanDual_singleParityCheckCode_four_lt :
    (singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual <
      singleParityCheckCode (ZMod 2) (Fin 4) := by
  rw [euclideanDual_singleParityCheckCode, lt_iff_le_and_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hx
    rw [mem_singleParityCheckCode]; fin_cases a <;> decide
  · have hmem : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ singleParityCheckCode (ZMod 2) (Fin 4) := by
      rw [mem_singleParityCheckCode]; decide
    rw [← heq] at hmem
    exact not_mem_repetitionCode_of_ne (n := 2) 0 2 (by decide) hmem

private lemma finrank_singleParityCheckCode_four :
    Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 4)) = 3 := by
  have hcard := natCard_singleParityCheckCode (ZMod 2) (Fin 4)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Fintype.card_fin] at hcard
  exact Nat.pow_right_injective (by omega) hcard

/-- The `[[4, 2, 2]]_2` binary CSS code has complex Hilbert-space dimension `2^(3 + 3 - 4) = 4`. -/
theorem finrank_cssCodeSubspace_binary_four :
    Module.finrank ℂ (cssCodeSubspace binaryUnitBasis binaryUnitBasis
      (singleParityCheckCode (ZMod 2) (Fin 4)) (singleParityCheckCode (ZMod 2) (Fin 4))) = 4 := by
  rw [finrank_cssCodeSubspace isTraceDualBasis_binaryUnitBasis
    (le_of_lt euclideanDual_singleParityCheckCode_four_lt)]
  simp

/-- The `[[4, 2, 2]]_2` binary CSS code subspace is nontrivial. -/
theorem nontrivial_cssCodeSubspace_binary_four :
    Nontrivial (cssCodeSubspace binaryUnitBasis binaryUnitBasis
      (singleParityCheckCode (ZMod 2) (Fin 4)) (singleParityCheckCode (ZMod 2) (Fin 4))) :=
  nontrivial_cssCodeSubspace isTraceDualBasis_binaryUnitBasis
    (le_of_lt euclideanDual_singleParityCheckCode_four_lt)

/-- The `[[4, 2, 2]]_2` binary CSS code has exact CSS minimum distance `2`. -/
theorem cssDistance_binary_four :
    cssDistance (singleParityCheckCode (ZMod 2) (Fin 4))
      (singleParityCheckCode (ZMod 2) (Fin 4)) = 2 := by
  have hstrict := euclideanDual_singleParityCheckCode_four_lt
  have hne : singleParityCheckCode (ZMod 2) (Fin 4) ≠
      (singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual := (ne_of_lt hstrict).symm
  refine le_antisymm ?_ ?_
  · have hwC : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ singleParityCheckCode (ZMod 2) (Fin 4) := by
      rw [mem_singleParityCheckCode]; decide
    have hw_not : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∉
        (singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual := by
      rw [euclideanDual_singleParityCheckCode]
      exact not_mem_repetitionCode_of_ne (n := 2) 0 2 (by decide)
    rw [cssDistance_def]
    split_ifs with h
    · exact (hne h).elim
    · calc sInf (hammingNorm ''
            (((singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) \
              ((singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual : Set (Fin 4 → ZMod 2))) ∪
              ((singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) \
              ((singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual : Set (Fin 4 → ZMod 2)))))
          ≤ hammingNorm (![1, 1, 0, 0] : Fin 4 → ZMod 2) :=
            Nat.sInf_le ⟨![1, 1, 0, 0], Or.inl ⟨hwC, hw_not⟩, rfl⟩
        _ = 2 := by decide
  · refine le_trans ?_ (hammingMinDist_le_cssDistance_self (le_of_lt hstrict))
    have hC_ne : (singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)).Nontrivial :=
      ⟨0, (singleParityCheckCode (ZMod 2) (Fin 4)).zero_mem, ![1, 1, 0, 0],
        by rw [SetLike.mem_coe, mem_singleParityCheckCode]; decide,
        fun h0 ↦ one_ne_zero (congrFun h0.symm 0)⟩
    rw [Set.le_hammingMinDist_iff hC_ne]
    intro x hx y hy hxy
    have hdiff := (singleParityCheckCode (ZMod 2) (Fin 4)).sub_mem hx hy
    rw [mem_singleParityCheckCode] at hdiff
    rw [hammingDist_eq_hammingNorm_sub]
    by_contra hlt
    have hpos := hammingNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : hammingNorm (x - y) = 1)
    have hsum : ∑ j : Fin 4, (x - y) j = (x - y) i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by
        by_contra hnz
        have hmem : j ∈ Finset.univ.filter (fun i ↦ (x - y) i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hj hmem) (fun h ↦ (h (Finset.mem_univ _)).elim)
    rw [hsum] at hdiff
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i ↦ (x - y) i ≠ 0) := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hi₀_mem).2 hdiff

/-- Negative non-commuting witness: for the length-`3` binary repetition code,
`C₂.euclideanDual ≰ C₁` and the stabilizer generators `X(1, 1, 0)` and `Z(0, 1, 1)` fail to
commute. -/
theorem not_commute_cssStabilizer_repetitionCode_three :
    ¬ Commute
      (Matrix.quditPauli binaryUnitBasis binaryUnitBasis (![1, 1, 0] : Fin 3 → ZMod 2) 0)
      (Matrix.quditPauli binaryUnitBasis binaryUnitBasis 0 (![0, 1, 1] : Fin 3 → ZMod 2)) := by
  intro hcomm
  have hmul := Matrix.quditPauli_mul_comm isTraceDualBasis_binaryUnitBasis
    (![1, 1, 0] : Fin 3 → ZMod 2) 0 0 (![0, 1, 1] : Fin 3 → ZMod 2)
  rw [hcomm.eq] at hmul
  let X := Matrix.quditPauli binaryUnitBasis binaryUnitBasis (![1, 1, 0] : Fin 3 → ZMod 2) 0
  let Z := Matrix.quditPauli binaryUnitBasis binaryUnitBasis 0 (![0, 1, 1] : Fin 3 → ZMod 2)
  have hprod_ne : Z * X ≠ 0 := fun h0 ↦ by
    have h1 : (Z * X) * (Xᴴ * Zᴴ) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Z, Matrix.quditPauli_mul_conjTranspose_self,
        Matrix.mul_one, Matrix.quditPauli_mul_conjTranspose_self]
    rw [h0, Matrix.zero_mul] at h1
    let zIdx : Fin 3 → Unit → ZMod 2 := 0
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun₂ h1.symm zIdx zIdx)
  have hmul' : WeylHeisenberg.rootOfUnity
      (Matrix.quditSymplecticTrace 2 (0 : Fin 3 → ZMod 2) 0 -
        Matrix.quditSymplecticTrace 2 (![1, 1, 0] : Fin 3 → ZMod 2)
          (![0, 1, 1] : Fin 3 → ZMod 2)) • (Z * X) = (1 : ℂ) • (Z * X) := by
    rw [one_smul]; exact hmul.symm
  have hzero := (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp
    (smul_left_injective ℂ hprod_ne hmul')
  have hdot_val : (![(1 : ZMod 2), 1, 0] : Fin 3 → ZMod 2) ⬝ᵥ
      (![(0 : ZMod 2), 1, 1] : Fin 3 → ZMod 2) = 1 := rfl
  rw [Matrix.quditSymplecticTrace_zero_left, zero_sub, neg_eq_zero,
    quditSymplecticTrace_eq_trace_dotProduct, hdot_val, Algebra.trace_self] at hzero
  exact one_ne_zero hzero

/-- Negative code-subspace collapse witness: for `C₁ = C₂ = repetitionCode (ZMod 2) (Fin 3)`,
`C₂.euclideanDual ≰ C₁` and `cssCodeSubspace = ⊥`. -/
theorem cssCodeSubspace_repetitionCode_three_eq_bot :
    cssCodeSubspace binaryUnitBasis binaryUnitBasis
      (repetitionCode (ZMod 2) (Fin 3)) (repetitionCode (ZMod 2) (Fin 3)) = ⊥ := by
  refine cssCodeSubspace_eq_bot_of_not_le isTraceDualBasis_binaryUnitBasis fun hle ↦ ?_
  have hmem : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ (repetitionCode (ZMod 2) (Fin 3)).euclideanDual := by
    rw [euclideanDual_repetitionCode, mem_singleParityCheckCode]; decide
  exact not_mem_repetitionCode_of_ne (n := 1) 0 2 (by decide) (hle hmem)

end BinaryWitnesses

end InformationTheory.Coding
