/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric Bosonic Fock Space, Sectors, and Coherent Vectors

Construction of completed $n$-fold Hilbert tensor powers `PaperLib.SymmetricFock.TensorPow`,
symmetric $n$-particle Hilbert sectors `PaperLib.SymmetricFock.SymSector`, bounded sector creation
and annihilation operators with exact canonical commutation relations (CCR), and the symmetric
(bosonic) Fock space `PaperLib.SymmetricFock.SymFock` over an arbitrary complex Hilbert space $H$,
together with the vacuum, dense finite-particle subspace, exponential (coherent) vectors,
normalized coherent states, and totality. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SymmetricFock.TensorPow`, `PaperLib.SymmetricFock.TensorPow.zeroEquiv`,
  `PaperLib.SymmetricFock.TensorPow.succIncl`, `PaperLib.SymmetricFock.TensorPow.purePow`,
  `PaperLib.SymmetricFock.TensorPow.liftSucc`, `PaperLib.SymmetricFock.TensorPow.contractFirst`,
  `PaperLib.SymmetricFock.TensorPow.dirDerivPurePow`
* `PaperLib.SymmetricFock.symSubmodule`, `PaperLib.SymmetricFock.SymSector`,
  `PaperLib.SymmetricFock.symPow`, `PaperLib.SymmetricFock.symSectorZeroEquiv`,
  `PaperLib.SymmetricFock.dense_span_range_symPow`, `PaperLib.SymmetricFock.ext_symSector_clm`,
  `PaperLib.SymmetricFock.eq_of_inner_symPow_right`, `PaperLib.SymmetricFock.dirDerivSymPow`
* `PaperLib.SymmetricFock.annihilSector`, `PaperLib.SymmetricFock.createSector`,
  `PaperLib.SymmetricFock.annihilSector_comp_createSector_zero`,
  `PaperLib.SymmetricFock.annihilSector_createSector_succ_comp`,
  `PaperLib.SymmetricFock.annihilSector_comm`, `PaperLib.SymmetricFock.createSector_comm`
* `PaperLib.SymmetricFock.SymFock`, `PaperLib.SymmetricFock.sectorIncl`,
  `PaperLib.SymmetricFock.vacuum`, `PaperLib.SymmetricFock.FiniteParticleSubmodule`,
  `PaperLib.SymmetricFock.dense_finiteParticleSubmodule`, `PaperLib.SymmetricFock.expVec`,
  `PaperLib.SymmetricFock.coherentState`, `PaperLib.SymmetricFock.inner_expVec`,
  `PaperLib.SymmetricFock.continuous_expVec`, `PaperLib.SymmetricFock.dense_span_range_expVec`

## References

* J. M. Cook, *The mathematics of second quantization*, Trans. Amer. Math. Soc. **74** (1953),
  222–245, DOI: `10.1090/s0002-9947-1953-0053784-4`.
* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform
  part I*, Comm. Pure Appl. Math. **14** (1961), 187–214, DOI: `10.1002/cpa.3160140303`.
* H. Araki and E. J. Woods, *Representations of the canonical commutation relations describing a
  nonrelativistic infinite free Bose gas*, J. Math. Phys. **4** (1963), 637–662,
  DOI: `10.1063/1.1704002`.
* R. L. Hudson and K. R. Parthasarathy, *Quantum Ito's formula and stochastic evolutions*,
  Comm. Math. Phys. **93** (1984), 301–323, DOI: `10.1007/bf01258530`.
* K. R. Parthasarathy, *An Introduction to Quantum Stochastic Calculus*, Birkhäuser, 1992,
  DOI: `10.1007/978-3-0348-0566-7`.
* O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
  Springer, 1997, DOI: `10.1007/978-3-662-03444-6`.
* Nour-Eddine Abouelkhir, Hanane EL Hadfi, Abdallah Slaoui, Rachid Ahl Laamara, *A simple
  analytical expression of quantum Fisher and Skew information and their dynamics under
  decoherence channels*, arXiv:2209.15593 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set Submodule UniformSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace PaperLib.SymmetricFock

universe u

/-! ### 1. Completed Hilbert Tensor Powers -/

/-- Bundled completed Hilbert tensor power packaging the carrier and its Hilbert instances. -/
@[expose] def tensorPowBundle (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ℕ → Σ (E : Type u), Σ' (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E), CompleteSpace E
  | 0 => ⟨EuclideanSpace ℂ PUnit.{u + 1}, inferInstance, inferInstance, inferInstance⟩
  | n + 1 =>
    let ⟨E, hN, hI, _⟩ := tensorPowBundle H n
    let _ := hN; let _ := hI
    ⟨Completion (H ⊗[ℂ] E), inferInstance, inferInstance, inferInstance⟩

/-- Iterated completed Hilbert tensor power $H^{\hat\otimes n}$, with
$H^{\hat\otimes 0} \cong \mathbb{C}$ and
$H^{\hat\otimes (n+1)} = \overline{H \otimes H^{\hat\otimes n}}$. -/
@[expose] def TensorPow (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :
    Type u :=
  (tensorPowBundle H n).1

namespace TensorPow

section PreHilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normed additive commutative group structure on `TensorPow H n`. -/
instance instNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (TensorPow H n) :=
  (tensorPowBundle H n).2.1

/-- Complex inner product space structure on `TensorPow H n`. -/
instance instInnerProductSpace (n : ℕ) : InnerProductSpace ℂ (TensorPow H n) :=
  (tensorPowBundle H n).2.2.1

/-- Completeness of `TensorPow H n`. -/
@[expose] instance instCompleteSpace (n : ℕ) : CompleteSpace (TensorPow H n) :=
  (tensorPowBundle H n).2.2.2

/-- Canonical unitary identification of the $0$-particle tensor power `TensorPow H 0` with `ℂ`. -/
@[expose] def zeroEquiv : TensorPow H 0 ≃ₗᵢ[ℂ] ℂ where
  toFun v := (v : EuclideanSpace ℂ PUnit.{u + 1}).ofLp PUnit.unit
  invFun c := (WithLp.toLp 2 (fun _ : PUnit.{u + 1} ↦ c) : EuclideanSpace ℂ PUnit.{u + 1})
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    let w : EuclideanSpace ℂ PUnit.{u + 1} := v
    change (WithLp.toLp 2 (fun _ : PUnit.{u + 1} ↦ w.ofLp PUnit.unit) :
      EuclideanSpace ℂ PUnit.{u + 1}) = w
    ext ⟨⟩; rfl
  right_inv _ := rfl
  norm_map' v := by
    let w : EuclideanSpace ℂ PUnit.{u + 1} := v
    change ‖w.ofLp PUnit.unit‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp

/-- Canonical dense linear isometry $H \otimes H^{\hat\otimes n} \to H^{\hat\otimes (n+1)}$. -/
@[expose] def succIncl (n : ℕ) : H ⊗[ℂ] TensorPow H n →ₗᵢ[ℂ] TensorPow H (n + 1) :=
  Completion.toComplₗᵢ

/-- `succIncl n` has dense range in `TensorPow H (n + 1)`. -/
theorem denseRange_succIncl (n : ℕ) : DenseRange (succIncl (H := H) n) := Completion.denseRange_coe

/-- Pure $n$-fold tensor power $f^{\otimes n} \in H^{\hat\otimes n}$. -/
@[expose] def purePow : ∀ n : ℕ, H → TensorPow H n
  | 0, _ => zeroEquiv.symm 1
  | m + 1, f => succIncl m (f ⊗ₜ[ℂ] purePow m f)

/-- `purePow 0 f` equals `zeroEquiv.symm 1`. -/
theorem purePow_zero (f : H) : purePow 0 f = zeroEquiv.symm 1 := rfl

/-- `purePow (n + 1) f` equals `succIncl n (f ⊗ₜ[ℂ] purePow n f)`. -/
theorem purePow_succ (n : ℕ) (f : H) : purePow (n + 1) f = succIncl n (f ⊗ₜ[ℂ] purePow n f) := rfl

@[simp] theorem inner_purePow (n : ℕ) (f g : H) : ⟪purePow n f, purePow n g⟫_ℂ = ⟪f, g⟫_ℂ ^ n := by
  induction n with
  | zero => simp [purePow]
  | succ m ih =>
    simp only [purePow, LinearIsometry.inner_map_map, TensorProduct.inner_tmul, ih, pow_succ']

@[simp] theorem norm_purePow (n : ℕ) (f : H) : ‖purePow n f‖ = ‖f‖ ^ n := by
  induction n with
  | zero => simp [purePow]
  | succ m ih => rw [purePow_succ, LinearIsometry.norm_map, TensorProduct.norm_tmul, ih, pow_succ']

@[simp]
theorem purePow_smul (n : ℕ) (c : ℂ) (f : H) : purePow n (c • f) = (c ^ n) • purePow n f := by
  induction n with
  | zero => simp [purePow]
  | succ m ih =>
    rw [purePow_succ, purePow_succ, ih, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, smul_smul, ← pow_succ', map_smul]

/-- Lift a continuous linear map out of $H \otimes H^{\hat\otimes n}$ to $H^{\hat\otimes (n+1)}$. -/
@[expose] def liftSucc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (n : ℕ) (L : (H ⊗[ℂ] TensorPow H n) →L[ℂ] F) : TensorPow H (n + 1) →L[ℂ] F :=
  show Completion (H ⊗[ℂ] TensorPow H n) →L[ℂ] F from L.fromCompletion

@[simp] theorem liftSucc_succIncl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (n : ℕ) (L : (H ⊗[ℂ] TensorPow H n) →L[ℂ] F) (x : H ⊗[ℂ] TensorPow H n) :
    liftSucc n L (succIncl n x) = L x := L.fromCompletion_apply_coe x

/-- Operator-norm bound `‖liftSucc n L‖ ≤ ‖L‖`. -/
theorem norm_liftSucc_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (n : ℕ) (L : (H ⊗[ℂ] TensorPow H n) →L[ℂ] F) : ‖liftSucc n L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun z ↦
    (denseRange_succIncl (H := H) n).induction_on z (isClosed_le (by fun_prop) (by fun_prop))
      fun x ↦ by rw [liftSucc_succIncl, LinearIsometry.norm_map]; exact L.le_opNorm x

/-- Contraction of the first tensor factor against $f \in H$, sending $v \otimes \psi \mapsto
\langle f, v\rangle \psi$. -/
def contractFirst (n : ℕ) (f : H) : TensorPow H (n + 1) →L[ℂ] TensorPow H n :=
  liftSucc n (((TensorProduct.lidIsometry ℂ (TensorPow H n)).toContinuousLinearEquiv
    : (ℂ ⊗[ℂ] TensorPow H n) →L[ℂ] TensorPow H n) ∘L (innerSL ℂ f).rTensor (TensorPow H n))

@[simp] theorem contractFirst_tmul (n : ℕ) (f v : H) (ψ : TensorPow H n) :
    contractFirst n f (succIncl n (v ⊗ₜ[ℂ] ψ)) = ⟪f, v⟫_ℂ • ψ := by simp [contractFirst]

@[simp] theorem contractFirst_purePow (n : ℕ) (f g : H) :
    contractFirst n f (purePow (n + 1) g) = ⟪f, g⟫_ℂ • purePow n g :=
  contractFirst_tmul n f g (purePow n g)

/-- Operator-norm bound `‖contractFirst n f‖ ≤ ‖f‖`. -/
theorem norm_contractFirst_le (n : ℕ) (f : H) : ‖contractFirst n f‖ ≤ ‖f‖ :=
  (norm_liftSucc_le n _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
      (ContinuousLinearMap.norm_rTensor_le _ _) (norm_nonneg _) zero_le_one).trans_eq <| by
        rw [one_mul, innerSL_apply_norm]

/-- Directional derivative of $t \mapsto (h + t f)^{\otimes n}$ inside `TensorPow H n`. -/
@[expose] def dirDerivPurePow : ∀ n : ℕ, H → H → TensorPow H n
  | 0, _, _ => 0
  | m + 1, h, f => succIncl m (f ⊗ₜ[ℂ] purePow m h) + succIncl m (h ⊗ₜ[ℂ] dirDerivPurePow m h f)

@[simp] theorem dirDerivPurePow_zero (h f : H) : dirDerivPurePow 0 h f = 0 := rfl

@[simp] theorem dirDerivPurePow_succ (m : ℕ) (h f : H) :
    dirDerivPurePow (m + 1) h f =
      succIncl m (f ⊗ₜ[ℂ] purePow m h) + succIncl m (h ⊗ₜ[ℂ] dirDerivPurePow m h f) := rfl

/-- Complex differentiability of `z ↦ purePow n (h + z • f)`. -/
theorem hasDerivAt_purePow_line_complex (n : ℕ) (h f : H) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ purePow n (h + z • f)) (dirDerivPurePow n (h + z₀ • f) f) z₀ := by
  induction n with
  | zero => simpa [purePow, dirDerivPurePow] using hasDerivAt_const z₀ (zeroEquiv.symm (1 : ℂ))
  | succ m ih =>
    have h1 : HasDerivAt (fun z : ℂ ↦ h + z • f) f z₀ := by
      simpa using (hasDerivAt_id z₀).smul_const f |>.const_add h
    let B : H →L[ℂ] TensorPow H m →L[ℂ] H ⊗[ℂ] TensorPow H m :=
      TensorProduct.mkL ℂ H (TensorPow H m)
    have hprod := ((B.hasFDerivAt (x := h + z₀ • f)).comp_hasDerivAt z₀ h1).clm_apply ih
    have hcomp := ((succIncl m).toContinuousLinearMap.hasFDerivAt
      (x := B (h + z₀ • f) (purePow m (h + z₀ • f)))).comp_hasDerivAt z₀ hprod
    rw [map_add] at hcomp; exact hcomp

/-- Real differentiability of `t ↦ purePow n (h + (t : ℂ) • f)`. -/
theorem hasDerivAt_purePow_line (n : ℕ) (h f : H) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ purePow n (h + (t : ℂ) • f))
      (dirDerivPurePow n (h + (t₀ : ℂ) • f) f) t₀ := by
  have hc := (hasDerivAt_purePow_line_complex n h f (t₀ : ℂ)).hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def] using hc.comp_hasDerivAt t₀ Complex.ofRealCLM.hasFDerivAt.hasDerivAt

end PreHilbert

end TensorPow

/-! ### 2. Symmetric $n$-Particle Hilbert Sectors (`SymSector H n`) -/

/-- Closed linear subspace of `TensorPow H n` spanned by $\{f^{\otimes n} \mid f \in H\}$. -/
@[expose] def symSubmodule (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :
    Submodule ℂ (TensorPow H n) :=
  (Submodule.span ℂ (Set.range (TensorPow.purePow (H := H) n))).topologicalClosure

/-- Canonical symmetric $n$-particle Hilbert space $H^{\vee n}$, realized as `symSubmodule H n`. -/
abbrev SymSector (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) : Type u :=
  symSubmodule H n

section SymSector

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unfolding lemma for `symSubmodule H n`. -/
theorem symSubmodule_def (n : ℕ) :
    symSubmodule H n =
      (Submodule.span ℂ (Set.range (TensorPow.purePow (H := H) n))).topologicalClosure := rfl

/-- Closedness of `symSubmodule H n` inside `TensorPow H n`. -/
instance instIsClosedSymSubmodule (n : ℕ) : IsClosed (symSubmodule H n : Set (TensorPow H n)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every pure tensor power `TensorPow.purePow n f` belongs to `symSubmodule H n`. -/
theorem purePow_mem_symSubmodule (n : ℕ) (f : H) : TensorPow.purePow n f ∈ symSubmodule H n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)

/-- Symmetric $n$-particle tensor power $f^{\otimes n} \in \mathrm{SymSector}\,H\,n$. -/
@[expose] def symPow (n : ℕ) (f : H) : SymSector H n :=
  ⟨TensorPow.purePow n f, purePow_mem_symSubmodule n f⟩

/-- Unfolding lemma for `symPow n f`. -/
theorem symPow_def (n : ℕ) (f : H) :
    symPow n f = ⟨TensorPow.purePow n f, purePow_mem_symSubmodule n f⟩ := rfl

@[simp, grind =] theorem coe_symPow (n : ℕ) (f : H) :
    ((symPow n f : SymSector H n) : TensorPow H n) = TensorPow.purePow n f := rfl

@[grind =]
theorem inner_symPow (n : ℕ) (f g : H) : ⟪symPow n f, symPow n g⟫_ℂ = ⟪f, g⟫_ℂ ^ n :=
  TensorPow.inner_purePow n f g

@[grind =]
theorem norm_symPow (n : ℕ) (f : H) : ‖symPow n f‖ = ‖f‖ ^ n := TensorPow.norm_purePow n f

@[simp, grind =]
theorem symPow_smul (n : ℕ) (c : ℂ) (f : H) : symPow n (c • f) = (c ^ n) • symPow n f := by
  ext; exact TensorPow.purePow_smul n c f

/-- In degree `0`, `symPow 0 f` is independent of `f`. -/
theorem symPow_zero_eq_const (f g : H) : symPow 0 f = symPow 0 g := by ext; rfl

/-- Canonical unitary equivalence identifying `SymSector H 0` with `ℂ`, sending `symPow 0 0` to `1`.
-/
@[expose] def symSectorZeroEquiv : SymSector H 0 ≃ₗᵢ[ℂ] ℂ where
  toFun ψ := TensorPow.zeroEquiv (ψ : TensorPow H 0)
  invFun c := c • symPow 0 (0 : H)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv ψ := by ext; apply TensorPow.zeroEquiv.injective; simp [symPow, TensorPow.purePow_zero]
  right_inv _ := by simp [symPow, TensorPow.purePow_zero]
  norm_map' ψ := TensorPow.zeroEquiv.norm_map (ψ : TensorPow H 0)

@[simp, grind =] theorem symSectorZeroEquiv_symm_apply (c : ℂ) :
    symSectorZeroEquiv.symm c = c • symPow 0 (0 : H) := rfl

@[simp, grind =]
theorem symSectorZeroEquiv_symPow (f : H) : symSectorZeroEquiv (symPow 0 f) = 1 := by
  simp [symSectorZeroEquiv, symPow, TensorPow.purePow_zero]

/-- The complex linear span of `{symPow n f | f ∈ H}` is dense in `SymSector H n`. -/
theorem dense_span_range_symPow (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range (symPow (H := H) n)) : Set (SymSector H n)) := by
  intro ⟨x, hx⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx' : x ∈ closure
      (Submodule.span ℂ (Set.range (TensorPow.purePow (H := H) n)) : Set (TensorPow H n)) := by
    change x ∈ (symSubmodule H n : Set (TensorPow H n)) at hx
    rwa [symSubmodule_def, Submodule.topologicalClosure_coe] at hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx' ε hε
  have hy_img : y ∈ (symSubmodule H n).subtype ''
      (Submodule.span ℂ (Set.range (symPow (H := H) n)) : Set (SymSector H n)) := by
    change y ∈ Submodule.map (symSubmodule H n).subtype
      (Submodule.span ℂ (Set.range (symPow (H := H) n)))
    rwa [Submodule.map_span, ← Set.range_comp]
  obtain ⟨z, hz, rfl⟩ := hy_img
  exact ⟨z, hz, hxy⟩

/-- The closed linear span of `{symPow n f | f ∈ H}` equals the entire sector `SymSector H n`. -/
@[simp] theorem topologicalClosure_span_range_symPow (n : ℕ) :
    (Submodule.span ℂ (Set.range (symPow (H := H) n))).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_range_symPow n)

/-- Continuous linear maps out of `SymSector H n` are determined on `symPow n f`. -/
theorem ext_symSector_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : ℕ} {S T : SymSector H n →L[ℂ] F}
    (h : ∀ f : H, S (symPow n f) = T (symPow n f)) : S = T := by
  refine ContinuousLinearMap.ext fun ψ ↦ closure_minimal (fun φ hφ ↦ ?_)
    (isClosed_eq S.continuous T.continuous) (dense_span_range_symPow n ψ)
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hφ
  · rintro _ ⟨f, rfl⟩; exact h f
  · intro x y _ _ (hx : S x = T x) (hy : S y = T y)
    change S (x + y) = T (x + y); rw [map_add, map_add, hx, hy]
  · intro c x _ (hx : S x = T x)
    change S (c • x) = T (c • x); rw [map_smul, map_smul, hx]

/-- Vectors in `SymSector H n` are determined by inner products with `symPow n f`. -/
theorem eq_of_inner_symPow_right {n : ℕ} {ψ φ : SymSector H n}
    (h : ∀ f : H, ⟪ψ, symPow n f⟫_ℂ = ⟪φ, symPow n f⟫_ℂ) : ψ = φ := by
  refine (dense_span_range_symPow (H := H) n).eq_of_inner_left ℂ fun u hu ↦ ?_
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
  · rintro _ ⟨f, rfl⟩; exact h f
  · intro x y _ _ hx hy; rw [inner_add_right, inner_add_right, hx, hy]
  · intro c x _ hx; rw [inner_smul_right, inner_smul_right, hx]

/-- If `L : TensorPow H m →L[ℂ] TensorPow H k` maps `purePow m f` into `symSubmodule H k`, then
`L` maps `symSubmodule H m` into `symSubmodule H k`. -/
theorem mapsTo_symSubmodule_of_purePow {m k : ℕ} (L : TensorPow H m →L[ℂ] TensorPow H k)
    (h : ∀ f : H, L (TensorPow.purePow m f) ∈ symSubmodule H k) :
    ∀ x ∈ symSubmodule H m, L x ∈ symSubmodule H k := by
  have hspan : (Submodule.span ℂ (Set.range (TensorPow.purePow (H := H) m)) :
      Set (TensorPow H m)) ⊆ L ⁻¹' (symSubmodule H k : Set (TensorPow H k)) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, rfl⟩; exact h f
    · change L 0 ∈ symSubmodule H k; rw [map_zero]; exact (symSubmodule H k).zero_mem
    · intro u v _ _ (hu : L u ∈ symSubmodule H k) (hv : L v ∈ symSubmodule H k)
      change L (u + v) ∈ symSubmodule H k; rw [map_add]; exact (symSubmodule H k).add_mem hu hv
    · intro c u _ (hu : L u ∈ symSubmodule H k)
      change L (c • u) ∈ symSubmodule H k; rw [map_smul]; exact (symSubmodule H k).smul_mem c hu
  intro x hx
  change x ∈ (symSubmodule H m : Set (TensorPow H m)) at hx
  rw [symSubmodule_def, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal hspan ((instIsClosedSymSubmodule k).preimage L.continuous) hx

/-- Restricting a bounded map between tensor powers to `SymSector` does not increase operator norm.
-/
theorem norm_restrict_symSector_le {m k : ℕ} (L : TensorPow H m →L[ℂ] TensorPow H k)
    (hL : ∀ x ∈ symSubmodule H m, L x ∈ symSubmodule H k) : ‖L.restrict hL‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun ψ ↦ L.le_opNorm (ψ : TensorPow H m)

/-- Directional derivative of `t ↦ symPow n (h + (t : ℂ) • f)` lies in `symSubmodule H n`. -/
theorem dirDerivPurePow_mem_symSubmodule (n : ℕ) (h f : H) :
    TensorPow.dirDerivPurePow n h f ∈ symSubmodule H n := by
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (TensorPow.hasDerivAt_purePow_line n h f 0)
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hd
  refine (instIsClosedSymSubmodule (H := H) n).mem_of_tendsto hd (Eventually.of_forall fun t ↦ ?_)
  exact ((symSubmodule H n).restrictScalars ℝ).smul_mem t⁻¹
    ((symSubmodule H n).sub_mem (purePow_mem_symSubmodule n _) (purePow_mem_symSubmodule n _))

/-- Directional derivative of `t ↦ symPow n (h + (t : ℂ) • f)` at `t = 0` inside `SymSector H n`. -/
@[expose] def dirDerivSymPow (n : ℕ) (h f : H) : SymSector H n :=
  ⟨TensorPow.dirDerivPurePow n h f, dirDerivPurePow_mem_symSubmodule n h f⟩

@[simp, grind =] theorem coe_dirDerivSymPow (n : ℕ) (h f : H) :
    ((dirDerivSymPow n h f : SymSector H n) : TensorPow H n) = TensorPow.dirDerivPurePow n h f :=
  rfl

/-- Differentiability of the curve `t ↦ symPow n (h + (t : ℂ) • f)` inside `SymSector H n`. -/
theorem hasDerivAt_symPow_line (n : ℕ) (h f : H) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ symPow n (h + (t : ℂ) • f))
      (dirDerivSymPow n (h + (t₀ : ℂ) • f) f) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (TensorPow.hasDerivAt_purePow_line n h f t₀)
  exact Asymptotics.IsLittleO.of_norm_left
    (hd.norm_left.congr' (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl)

/-! ### 3. Sector Creation, Annihilation, and Exact CCR -/

/-- Bounded annihilation operator $a_n(f) : H^{\vee (n+1)} \to_L H^{\vee n}$, conjugate-linear in
$f$, with $a_n(f) g^{\otimes (n+1)} = \sqrt{n + 1}\,\langle f, g\rangle g^{\otimes n}$. -/
@[expose] def annihilSector (n : ℕ) (f : H) : SymSector H (n + 1) →L[ℂ] SymSector H n :=
  ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • (TensorPow.contractFirst n f).restrict
    (mapsTo_symSubmodule_of_purePow (TensorPow.contractFirst n f) fun g ↦ by
      rw [TensorPow.contractFirst_purePow]
      exact (symSubmodule H n).smul_mem _ (purePow_mem_symSubmodule n g))

/-- Unfolding lemma for `annihilSector n f` on coercion to `TensorPow H n`. -/
theorem annihilSector_def (n : ℕ) (f : H) (ψ : SymSector H (n + 1)) :
    ((annihilSector n f ψ : SymSector H n) : TensorPow H n) =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) •
        TensorPow.contractFirst n f (ψ : TensorPow H (n + 1)) := rfl

@[simp, grind =] theorem annihilSector_symPow (n : ℕ) (f g : H) :
    annihilSector n f (symPow (n + 1) g) =
      (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ⟪f, g⟫_ℂ) • symPow n g := by
  ext; simp [annihilSector_def, smul_smul]

@[simp] theorem annihilSector_zero_vec (n : ℕ) : annihilSector n (0 : H) = 0 :=
  ext_symSector_clm fun _ ↦ by simp

/-- Additivity of `annihilSector n` in the test vector. -/
theorem annihilSector_add_vec (n : ℕ) (f₁ f₂ : H) :
    annihilSector n (f₁ + f₂) = annihilSector n f₁ + annihilSector n f₂ :=
  ext_symSector_clm fun _ ↦ by simp [inner_add_left, mul_add, add_smul]

/-- Conjugate-linearity of `annihilSector n` in the test vector. -/
theorem annihilSector_smul_vec (n : ℕ) (c : ℂ) (f : H) :
    annihilSector n (c • f) = conj c • annihilSector n f := by
  refine ext_symSector_clm fun _ ↦ ?_; ext; simp [inner_smul_left, smul_smul]; ring_nf

/-- Sharp operator-norm bound `‖annihilSector n f‖ ≤ √(n + 1) * ‖f‖`. -/
theorem norm_annihilSector_le (n : ℕ) (f : H) :
    ‖annihilSector n f‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ := by
  rw [annihilSector, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    ((norm_restrict_symSector_le _ _).trans (TensorPow.norm_contractFirst_le n f))
    (Real.sqrt_nonneg _)

/-- Bounded creation operator $a_n^*(f) : H^{\vee n} \to_L H^{\vee (n+1)}$, defined as the
Hilbert-space adjoint of `annihilSector n f`. -/
@[expose] def createSector (n : ℕ) (f : H) : SymSector H n →L[ℂ] SymSector H (n + 1) :=
  (annihilSector n f).adjoint

/-- Unfolding lemma for `createSector n f`. -/
theorem createSector_def (n : ℕ) (f : H) : createSector n f = (annihilSector n f).adjoint := rfl

@[simp, grind =]
theorem createSector_adjoint (n : ℕ) (f : H) : (createSector n f).adjoint = annihilSector n f :=
  ContinuousLinearMap.adjoint_adjoint (annihilSector n f)

@[simp, grind =]
theorem annihilSector_adjoint (n : ℕ) (f : H) : (annihilSector n f).adjoint = createSector n f :=
  rfl

/-- Adjointness `⟪createSector n f ψ, φ⟫_ℂ = ⟪ψ, annihilSector n f φ⟫_ℂ`. -/
theorem inner_createSector_left (n : ℕ) (f : H) (ψ : SymSector H n) (φ : SymSector H (n + 1)) :
    ⟪createSector n f ψ, φ⟫_ℂ = ⟪ψ, annihilSector n f φ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (annihilSector n f) φ ψ

/-- Adjointness `⟪φ, createSector n f ψ⟫_ℂ = ⟪annihilSector n f φ, ψ⟫_ℂ`. -/
theorem inner_createSector_right (n : ℕ) (f : H) (φ : SymSector H (n + 1)) (ψ : SymSector H n) :
    ⟪φ, createSector n f ψ⟫_ℂ = ⟪annihilSector n f φ, ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (annihilSector n f) φ ψ

/-- Sharp operator-norm bound `‖createSector n f‖ ≤ √(n + 1) * ‖f‖`. -/
theorem norm_createSector_le (n : ℕ) (f : H) :
    ‖createSector n f‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ := by
  rw [createSector_def, ContinuousLinearMap.adjoint.norm_map]; exact norm_annihilSector_le n f

@[simp] theorem createSector_zero_vec (n : ℕ) : createSector n (0 : H) = 0 := by
  rw [createSector_def, annihilSector_zero_vec, map_zero]

/-- Additivity of `createSector n` in the test vector. -/
theorem createSector_add_vec (n : ℕ) (f₁ f₂ : H) :
    createSector n (f₁ + f₂) = createSector n f₁ + createSector n f₂ := by
  rw [createSector_def, annihilSector_add_vec, map_add]; rfl

/-- Complex linearity of `createSector n` in the test vector. -/
theorem createSector_smul_vec (n : ℕ) (c : ℂ) (f : H) :
    createSector n (c • f) = c • createSector n f := by
  rw [createSector_def, annihilSector_smul_vec, ContinuousLinearMap.adjoint.map_smulₛₗ]; simp

/-- Explicit directional-derivative formula for `createSector n f` on `symPow n h`:
`createSector n f (symPow n h) = (√(n + 1))⁻¹ • dirDerivSymPow (n + 1) h f`. -/
theorem createSector_symPow (n : ℕ) (f h : H) :
    createSector n f (symPow n h) =
      (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) • dirDerivSymPow (n + 1) h f := by
  refine eq_of_inner_symPow_right fun u ↦ ?_
  have hd_vec := hasDerivAt_symPow_line (n + 1) h f 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hd_vec
  have hd_inn1 : HasDerivAt
      (fun t : ℝ ↦ ⟪symPow (n + 1) (h + (t : ℂ) • f), symPow (n + 1) u⟫_ℂ)
      ⟪dirDerivSymPow (n + 1) h f, symPow (n + 1) u⟫_ℂ 0 := by
    simpa using hd_vec.inner ℂ (hasDerivAt_const (0 : ℝ) (symPow (n + 1) u))
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (⟪h, u⟫_ℂ + (t : ℂ) * ⟪f, u⟫_ℂ) ^ (n + 1))
      ((n + 1 : ℂ) * ⟪f, u⟫_ℂ * ⟪h, u⟫_ℂ ^ n) 0 := by
    have hc : HasDerivAt (fun z : ℂ ↦ (⟪h, u⟫_ℂ + z * ⟪f, u⟫_ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (⟪h, u⟫_ℂ + (0 : ℂ) * ⟪f, u⟫_ℂ) ^ n * ⟪f, u⟫_ℂ) (0 : ℝ) := by
      rw [Complex.ofReal_zero]
      have hz : HasDerivAt (fun z : ℂ ↦ ⟪h, u⟫_ℂ + z * ⟪f, u⟫_ℂ) ⟪f, u⟫_ℂ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ⟪f, u⟫_ℂ).const_add ⟪h, u⟫_ℂ
      exact HasDerivAt.pow hz (n + 1)
    convert hc.comp_ofReal using 1; push_cast; ring
  have hfun_eq : (fun t : ℝ ↦ ⟪symPow (n + 1) (h + (t : ℂ) • f), symPow (n + 1) u⟫_ℂ) =
      fun t : ℝ ↦ (⟪h, u⟫_ℂ + (t : ℂ) * ⟪f, u⟫_ℂ) ^ (n + 1) := by
    ext t; rw [inner_symPow, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  rw [hfun_eq] at hd_inn1
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n : ℂ) + 1 := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  rw [inner_createSector_left, annihilSector_symPow, inner_smul_right, inner_symPow,
    inner_smul_left, Complex.conj_ofReal, hd_inn1.unique hd_poly]
  push_cast
  calc
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * ⟪f, u⟫_ℂ * ⟪h, u⟫_ℂ ^ n
      = (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ *
          (((Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
            ⟪f, u⟫_ℂ * ⟪h, u⟫_ℂ ^ n) := by field_simp [hne]
    _ = (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ * (((n : ℂ) + 1) * ⟪f, u⟫_ℂ * ⟪h, u⟫_ℂ ^ n) := by rw [hsq]

/-- Equivalent derivative formula `createSector n f (symPow n h) = (√(n + 1))⁻¹ • deriv ... 0`. -/
theorem createSector_symPow_eq_deriv (n : ℕ) (f h : H) :
    createSector n f (symPow n h) =
      (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) •
        deriv (fun t : ℝ ↦ symPow (n + 1) (h + (t : ℂ) • f)) 0 := by
  have hd := (hasDerivAt_symPow_line (n + 1) h f 0).deriv
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hd
  rw [hd, createSector_symPow]

/-- Action of `createSector n f` on `symPow n f`:
`createSector n f (symPow n f) = √(n + 1) • symPow (n + 1) f`. -/
@[simp, grind =] theorem createSector_symPow_self (n : ℕ) (f : H) :
    createSector n f (symPow n f) = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • symPow (n + 1) f := by
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ symPow (n + 1) (f + (t : ℂ) • f))
      (dirDerivSymPow (n + 1) f f) 0 := by simpa using hasDerivAt_symPow_line (n + 1) f f 0
  have hfun : (fun t : ℝ ↦ symPow (n + 1) (f + (t : ℂ) • f)) =
      fun t : ℝ ↦ ((1 + (t : ℂ)) ^ (n + 1)) • symPow (n + 1) f := by
    ext t; rw [show f + (t : ℂ) • f = (1 + (t : ℂ)) • f by rw [add_smul, one_smul], symPow_smul]
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ ((1 + (t : ℂ)) ^ (n + 1)) • symPow (n + 1) f)
      ((n + 1 : ℂ) • symPow (n + 1) f) 0 := by
    have hc : HasDerivAt (fun z : ℂ ↦ (1 + z) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (1 + (0 : ℂ)) ^ n * 1) (0 : ℝ) := by
      rw [Complex.ofReal_zero]
      exact HasDerivAt.pow ((hasDerivAt_id (0 : ℂ)).const_add 1) (n + 1)
    have hsc : HasDerivAt (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (n + 1)) ((n + 1 : ℂ)) 0 := by
      convert hc.comp_ofReal using 1; simp
    exact hsc.smul_const (symPow (n + 1) f)
  rw [hfun] at hd_lhs
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsqrt_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n : ℂ) + 1 := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  rw [createSector_symPow, hd_lhs.unique hd_rhs, smul_smul]
  congr 1; push_cast; rw [← hsq, inv_mul_cancel_left₀ hsqrt_ne]

/-- Iterated action on vacuum: applying `createSector` $n$ times to `symPow 0 0` produces
$\sqrt{n!}\, f^{\otimes n}$. -/
theorem createSector_iter_symPow_zero (n : ℕ) (f : H) :
    ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • symPow n f =
      Nat.rec (symPow 0 (0 : H)) (fun m ψ ↦ createSector m f ψ) n := by
  induction n with
  | zero => simp [symPow_zero_eq_const f 0]
  | succ m ih =>
    change ((Real.sqrt ((m + 1).factorial : ℝ) : ℝ) : ℂ) • symPow (m + 1) f =
      createSector m f (Nat.rec (symPow 0 (0 : H)) (fun k ψ ↦ createSector k f ψ) m)
    rw [← ih, map_smul, createSector_symPow_self, smul_smul, Nat.factorial_succ]
    congr 1; push_cast; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2; ring

/-- **Exact CCR on the $0$-particle sector**:
`annihilSector 0 f ∘L createSector 0 g = ⟪f, g⟫_ℂ • id`. -/
@[simp] theorem annihilSector_comp_createSector_zero (f g : H) :
    annihilSector 0 f ∘L createSector 0 g =
      ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ (SymSector H 0) := by
  refine ext_symSector_clm fun h ↦ ?_
  have hd := hasDerivAt_symPow_line 1 h g 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hd
  have h1 : HasDerivAt (fun t : ℝ ↦ annihilSector 0 f (symPow 1 (h + (t : ℂ) • g)))
      (annihilSector 0 f (dirDerivSymPow 1 h g)) 0 :=
    ((annihilSector 0 f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hfun : (fun t : ℝ ↦ annihilSector 0 f (symPow 1 (h + (t : ℂ) • g))) =
      fun t : ℝ ↦ (⟪f, h⟫_ℂ + (t : ℂ) * ⟪f, g⟫_ℂ) • symPow 0 h := by
    ext t; rw [annihilSector_symPow, symPow_zero_eq_const (h + (t : ℂ) • g) h, inner_add_right,
      inner_smul_right]; simp
  have hz : HasDerivAt (fun z : ℂ ↦ ⟪f, h⟫_ℂ + z * ⟪f, g⟫_ℂ) ⟪f, g⟫_ℂ (0 : ℝ) := by
    rw [Complex.ofReal_zero]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ⟪f, g⟫_ℂ).const_add ⟪f, h⟫_ℂ
  rw [hfun] at h1
  simp [ContinuousLinearMap.comp_apply, createSector_symPow,
    h1.unique (hz.comp_ofReal.smul_const (symPow 0 h))]

/-- Pointwise CCR on the $0$-particle sector:
`annihilSector 0 f (createSector 0 g ψ) = ⟪f, g⟫_ℂ • ψ`. -/
theorem annihilSector_createSector_zero (f g : H) (ψ : SymSector H 0) :
    annihilSector 0 f (createSector 0 g ψ) = ⟪f, g⟫_ℂ • ψ := by
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (annihilSector_comp_createSector_zero f g) ψ

/-- **Exact CCR on the $(n + 1)$-particle sector**:
`annihilSector (n + 1) f ∘L createSector (n + 1) g - createSector n g ∘L annihilSector n f =
⟪f, g⟫_ℂ • id`. -/
theorem annihilSector_createSector_succ_comp (n : ℕ) (f g : H) :
    annihilSector (n + 1) f ∘L createSector (n + 1) g -
        createSector n g ∘L annihilSector n f =
      ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ (SymSector H (n + 1)) := by
  refine ext_symSector_clm fun h ↦ ?_
  have hd_sym := hasDerivAt_symPow_line (n + 2) h g 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hd_sym
  have h1 : HasDerivAt (fun t : ℝ ↦ annihilSector (n + 1) f (symPow (n + 2) (h + (t : ℂ) • g)))
      (annihilSector (n + 1) f (dirDerivSymPow (n + 2) h g)) 0 :=
    ((annihilSector (n + 1) f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_sym
  let c : ℝ := Real.sqrt ((n + 1 : ℕ) + 1 : ℝ)
  have hfun : (fun t : ℝ ↦ annihilSector (n + 1) f (symPow (n + 2) (h + (t : ℂ) • g))) =
      fun t : ℝ ↦ ((c : ℂ) * (⟪f, h⟫_ℂ + (t : ℂ) * ⟪f, g⟫_ℂ)) •
        symPow (n + 1) (h + (t : ℂ) • g) := by
    ext t; rw [annihilSector_symPow, inner_add_right, inner_smul_right]
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ((c : ℂ) * (⟪f, h⟫_ℂ + (t : ℂ) * ⟪f, g⟫_ℂ)) •
        symPow (n + 1) (h + (t : ℂ) • g))
      (((c : ℂ) * ⟪f, h⟫_ℂ) • dirDerivSymPow (n + 1) h g +
        ((c : ℂ) * ⟪f, g⟫_ℂ) • symPow (n + 1) h) 0 := by
    have hc : HasDerivAt (fun z : ℂ ↦ (c : ℂ) * (⟪f, h⟫_ℂ + z * ⟪f, g⟫_ℂ))
        ((c : ℂ) * ⟪f, g⟫_ℂ) (0 : ℝ) := by
      rw [Complex.ofReal_zero]
      have hz : HasDerivAt (fun z : ℂ ↦ ⟪f, h⟫_ℂ + z * ⟪f, g⟫_ℂ) ⟪f, g⟫_ℂ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ⟪f, g⟫_ℂ).const_add ⟪f, h⟫_ℂ
      exact hz.const_mul (c : ℂ)
    have hpow := hasDerivAt_symPow_line (n + 1) h g 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hpow
    convert hc.comp_ofReal.smul hpow using 1; simp
  rw [hfun] at h1
  have hc_ne : (c : ℂ) ≠ 0 := by
    have hc_pos : 0 < c := by dsimp [c]; positivity
    exact_mod_cast hc_pos.ne'
  have hs_ne : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hs_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    exact_mod_cast (Real.sqrt_pos.mpr hs_pos).ne'
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [createSector_symPow (n + 1) g h, map_smul]
  change (((c⁻¹ : ℝ) : ℂ) • annihilSector (n + 1) f (dirDerivSymPow (n + 2) h g)) -
      createSector n g (annihilSector n f (symPow (n + 1) h)) = ⟪f, g⟫_ℂ • symPow (n + 1) h
  rw [h1.unique h2, smul_add, smul_smul, smul_smul, annihilSector_symPow n f h, map_smul,
    createSector_symPow n g h, smul_smul]
  push_cast
  have hmul3 : ((Real.sqrt ((n : ℝ) + 1) : ℂ) * ⟪f, h⟫_ℂ) *
      ((Real.sqrt ((n : ℝ) + 1) : ℂ))⁻¹ = ⟪f, h⟫_ℂ := by
    have h0 := (show (((Real.sqrt (n + 1 : ℝ) : ℂ) * ⟪f, h⟫_ℂ) *
      ((Real.sqrt (n + 1 : ℝ) : ℂ))⁻¹) = ⟪f, h⟫_ℂ by field_simp [hs_ne])
    exact_mod_cast h0
  rw [inv_mul_cancel_left₀ hc_ne, inv_mul_cancel_left₀ hc_ne,
    show (((Real.sqrt ((n : ℝ) + 1) : ℂ) * ⟪f, h⟫_ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℂ))⁻¹) •
      dirDerivSymPow (n + 1) h g = ⟪f, h⟫_ℂ • dirDerivSymPow (n + 1) h g by rw [hmul3],
    add_sub_cancel_left]

/-- Pointwise CCR on the $(n + 1)$-particle sector:
`annihilSector (n + 1) f (createSector (n + 1) g ψ) - createSector n g (annihilSector n f ψ) =
⟪f, g⟫_ℂ • ψ`. -/
theorem annihilSector_createSector_succ (n : ℕ) (f g : H) (ψ : SymSector H (n + 1)) :
    annihilSector (n + 1) f (createSector (n + 1) g ψ) -
        createSector n g (annihilSector n f ψ) = ⟪f, g⟫_ℂ • ψ := by
  simpa only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (annihilSector_createSector_succ_comp n f g) ψ

/-- Annihilation operators commute across sectors:
`annihilSector n f ∘L annihilSector (n + 1) g = annihilSector n g ∘L annihilSector (n + 1) f`. -/
theorem annihilSector_comm (n : ℕ) (f g : H) :
    annihilSector n f ∘L annihilSector (n + 1) g =
      annihilSector n g ∘L annihilSector (n + 1) f := by
  refine ext_symSector_clm fun _ ↦ ?_; ext; simp [annihilSector_symPow, smul_smul]; ring_nf

/-- Creation operators commute across sectors:
`createSector (n + 1) f ∘L createSector n g = createSector (n + 1) g ∘L createSector n f`. -/
theorem createSector_comm (n : ℕ) (f g : H) :
    createSector (n + 1) f ∘L createSector n g =
      createSector (n + 1) g ∘L createSector n f := by
  simpa [ContinuousLinearMap.adjoint_comp] using
    congrArg ContinuousLinearMap.adjoint (annihilSector_comm n g f)

end SymSector

/-! ### 4. Symmetric Fock Space (`SymFock H`), Vacuum, and Exponential Vectors -/

/-- The bosonic (symmetric) Fock space $\mathcal{F}_s(H) = \bigoplus_{n=0}^\infty H^{\vee n}$,
realized canonically as `lp (fun n : ℕ ↦ SymSector H n) 2`. -/
abbrev SymFock (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type u :=
  lp (fun n : ℕ ↦ SymSector H n) 2

/-- Dense finite-particle subspace $\mathcal{F}_{\mathrm{fin}}(H)$ of `SymFock H`. -/
@[expose] def FiniteParticleSubmodule (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Submodule ℂ (SymFock H) where
  carrier := {Ψ : SymFock H | {n : ℕ | Ψ n ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {Ψ Φ} hΨ hΦ := (hΨ.union hΦ).subset fun n hn ↦ by
    by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by rw [FunLike.coe_add, Pi.add_apply, h.1, h.2, add_zero])
  smul_mem' c {Ψ} hΨ := hΨ.subset fun n hn h0 ↦
    hn (by rw [FunLike.coe_smul, Pi.smul_apply, h0, smul_zero])

section SymFock

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Construct a vector in `SymFock H` from a square-summable sequence of symmetric sectors. -/
@[expose] def mkFockVec (s : ∀ n : ℕ, SymSector H n) (hs : Summable fun n ↦ ‖s n‖ ^ 2) :
    SymFock H :=
  ⟨s, (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hs)⟩

@[simp, grind =] theorem mkFockVec_apply (s : ∀ n : ℕ, SymSector H n)
    (hs : Summable fun n ↦ ‖s n‖ ^ 2) (n : ℕ) : mkFockVec s hs n = s n := rfl

/-- Isometric inclusion of `SymSector H n` into `SymFock H`. -/
@[expose] def sectorIncl (n : ℕ) : SymSector H n →ₗᵢ[ℂ] SymFock H where
  toFun ψ := lp.single 2 n ψ
  map_add' ψ φ := lp.single_add 2 n ψ φ
  map_smul' c ψ := lp.single_smul 2 n c ψ
  norm_map' ψ := lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) n ψ

@[simp, grind =] theorem sectorIncl_apply_same (n : ℕ) (ψ : SymSector H n) : sectorIncl n ψ n = ψ :=
  lp.single_apply_self 2 n ψ

/-- `sectorIncl n ψ` vanishes in every sector `m ≠ n`. -/
theorem sectorIncl_apply_of_ne {n m : ℕ} (h : m ≠ n) (ψ : SymSector H n) :
    sectorIncl n ψ m = 0 := lp.single_apply_ne 2 n ψ h

/-- Norm of `sectorIncl n ψ` equals `‖ψ‖`. -/
theorem norm_sectorIncl (n : ℕ) (ψ : SymSector H n) : ‖sectorIncl n ψ‖ = ‖ψ‖ :=
  (sectorIncl n).norm_map ψ

/-- Inner product with `sectorIncl n ψ` on the left extracts the $n$-th sector. -/
theorem inner_sectorIncl_left (n : ℕ) (ψ : SymSector H n) (Ψ : SymFock H) :
    ⟪sectorIncl n ψ, Ψ⟫_ℂ = ⟪ψ, Ψ n⟫_ℂ := lp.inner_single_left n ψ Ψ

/-- Inner product with `sectorIncl n ψ` on the right extracts the $n$-th sector. -/
theorem inner_sectorIncl_right (n : ℕ) (ψ : SymSector H n) (Ψ : SymFock H) :
    ⟪Ψ, sectorIncl n ψ⟫_ℂ = ⟪Ψ n, ψ⟫_ℂ := lp.inner_single_right n ψ Ψ

/-- The normalized Fock vacuum $\Omega = (1, 0, 0, \dots) \in \mathcal{F}_s(H)$. -/
@[expose] def vacuum : SymFock H := sectorIncl 0 (symPow 0 (0 : H))

/-- Unfolding lemma for `vacuum`. -/
theorem vacuum_def : (vacuum : SymFock H) = sectorIncl 0 (symPow 0 (0 : H)) := rfl

@[simp, grind =]
theorem vacuum_zero : (vacuum : SymFock H) 0 = symPow 0 (0 : H) := sectorIncl_apply_same 0 _

@[simp, grind =] theorem vacuum_succ (n : ℕ) : (vacuum : SymFock H) (n + 1) = 0 :=
  sectorIncl_apply_of_ne (Nat.succ_ne_zero n) _

@[simp, grind =] theorem norm_vacuum : ‖(vacuum : SymFock H)‖ = 1 := by
  rw [vacuum_def, LinearIsometry.norm_map, norm_symPow, pow_zero]

@[grind =] theorem inner_vacuum_self : ⟪(vacuum : SymFock H), vacuum⟫_ℂ = 1 := by
  rw [vacuum_def, inner_sectorIncl_left, sectorIncl_apply_same, inner_symPow, pow_zero]

@[simp] theorem vacuum_ne_zero : (vacuum : SymFock H) ≠ 0 := by
  intro h; have hn := norm_vacuum (H := H); rw [h, norm_zero] at hn; norm_num at hn

/-- Every symmetric bosonic Fock space `SymFock H` is nontrivial (`vacuum ≠ 0`). -/
instance instNontrivialSymFock : Nontrivial (SymFock H) := ⟨⟨vacuum, 0, vacuum_ne_zero⟩⟩

@[simp, grind =] theorem mem_finiteParticleSubmodule_iff {Ψ : SymFock H} :
    Ψ ∈ FiniteParticleSubmodule H ↔ {n : ℕ | Ψ n ≠ 0}.Finite := Iff.rfl

/-- Every single-sector vector `sectorIncl n ψ` belongs to `FiniteParticleSubmodule H`. -/
theorem sectorIncl_mem_finiteParticleSubmodule (n : ℕ) (ψ : SymSector H n) :
    sectorIncl n ψ ∈ FiniteParticleSubmodule H :=
  (Set.finite_singleton n).subset fun _ hm ↦ by
    by_contra hne; exact hm (sectorIncl_apply_of_ne hne ψ)

/-- `FiniteParticleSubmodule H` is norm-dense in `SymFock H`. -/
theorem dense_finiteParticleSubmodule :
    Dense (FiniteParticleSubmodule H : Set (SymFock H)) := fun Ψ ↦
  mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) Ψ)
    (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun n _ ↦ sectorIncl_mem_finiteParticleSubmodule n (Ψ n))

/-- Square-summability of the coherent-vector sequence `((n!)⁻¹/² • symPow n f)_n`. -/
theorem memℓp_expVec (f : H) :
    Memℓp (fun n : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow n f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hterm : (fun n : ℕ ↦
      ‖(((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow n f‖ ^ 2) =
      fun n : ℕ ↦ (‖f‖ ^ 2) ^ n / (n.factorial : ℝ) := by
    ext n
    have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_symPow, mul_pow, inv_pow, Real.sq_sqrt hpos.le, ← pow_mul, mul_comm n 2, pow_mul,
      div_eq_inv_mul]
  rw [hterm]
  exact (NormedSpace.expSeries_div_hasSum_exp (‖f‖ ^ 2)).summable

/-- Exponential (coherent) vector
$\varepsilon(f) = \bigoplus_{n=0}^\infty \frac{f^{\otimes n}}{\sqrt{n!}}$ in `SymFock H`. -/
@[expose] def expVec (f : H) : SymFock H :=
  ⟨fun n : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow n f, memℓp_expVec f⟩

/-- Unfolding lemma for `expVec f n`. -/
theorem expVec_def (f : H) (n : ℕ) :
    expVec f n = (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow n f := rfl

@[simp, grind =] theorem expVec_apply (f : H) (n : ℕ) :
    expVec f n = (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow n f := rfl

@[simp, grind =] theorem expVec_zero_vec : expVec (0 : H) = vacuum := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero => simp [expVec_apply, vacuum_zero]
  | succ m =>
    rw [expVec_apply, vacuum_succ]
    have h0 : symPow (m + 1) (0 : H) = 0 := by
      rw [← norm_eq_zero, norm_symPow, norm_zero, zero_pow (Nat.succ_ne_zero m)]
    rw [h0, smul_zero]

/-- Reproducing-kernel inner product `⟪expVec f, expVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ`. -/
@[simp, grind =]
theorem inner_expVec (f g : H) : ⟪expVec f, expVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  refine HasSum.tsum_eq ?_
  have hterm : (fun n : ℕ ↦ ⟪expVec f n, expVec g n⟫_ℂ) =
      fun n : ℕ ↦ ⟪f, g⟫_ℂ ^ n / (n.factorial : ℂ) := by
    ext n
    have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    rw [expVec_apply, expVec_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_symPow, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    push_cast; rw [div_eq_inv_mul]
  rw [hterm, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp ⟪f, g⟫_ℂ

@[grind =] theorem norm_sq_expVec (f : H) : ‖expVec f‖ ^ 2 = Real.exp (‖f‖ ^ 2) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_expVec,
    inner_self_eq_ofReal_norm_sq, Complex.exp_ofReal_re]

@[simp, grind =] theorem norm_expVec (f : H) : ‖expVec f‖ = Real.exp (‖f‖ ^ 2 / 2) := by
  have h : ‖expVec f‖ ^ 2 = (Real.exp (‖f‖ ^ 2 / 2)) ^ 2 := by
    rw [norm_sq_expVec, ← Real.exp_natCast_mul]; congr 1; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp h

@[simp] theorem expVec_ne_zero (f : H) : expVec f ≠ 0 := by
  intro h; have hn := norm_expVec f; rw [h, norm_zero] at hn; exact (Real.exp_pos _).ne hn

/-- Normalized coherent state `C(f) = exp(-‖f‖² / 2) • expVec f` in `SymFock H`. -/
@[expose] def coherentState (f : H) : SymFock H :=
  Complex.exp (-((‖f‖ ^ 2 : ℝ) : ℂ) / 2) • expVec f

/-- Unfolding lemma for `coherentState f`. -/
theorem coherentState_def (f : H) :
    coherentState f = Complex.exp (-((‖f‖ ^ 2 : ℝ) : ℂ) / 2) • expVec f := rfl

@[simp] theorem coherentState_zero : coherentState (0 : H) = vacuum := by
  rw [coherentState_def]; simp

/-- Reproducing-kernel inner product of normalized coherent states. -/
theorem inner_coherentState (f g : H) :
    ⟪coherentState f, coherentState g⟫_ℂ =
      Complex.exp (-((‖f‖ ^ 2 + ‖g‖ ^ 2 : ℝ) : ℂ) / 2 + ⟪f, g⟫_ℂ) := by
  rw [coherentState_def, coherentState_def, inner_smul_left, inner_smul_right, inner_expVec,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]; ring

@[simp] theorem norm_coherentState (f : H) : ‖coherentState f‖ = 1 := by
  rw [coherentState_def, norm_smul, norm_expVec, Complex.norm_exp,
    show (-((‖f‖ ^ 2 : ℝ) : ℂ) / 2).re = -(‖f‖ ^ 2 / 2) by
      rw [show -((‖f‖ ^ 2 : ℝ) : ℂ) / 2 = ((-(‖f‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re], ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Continuity of the coherent-vector map `expVec : H → SymFock H`. -/
theorem continuous_expVec : Continuous (expVec (H := H)) := by
  rw [continuous_iff_continuousAt]; intro f; rw [Metric.continuousAt_iff]; intro ε hε
  have hcont : Continuous fun g : H ↦
      Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪f, g⟫_ℂ).re + Real.exp (‖g‖ ^ 2) := by fun_prop
  have h0 : Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪f, f⟫_ℂ).re + Real.exp (‖f‖ ^ 2) = 0 := by
    rw [inner_self_eq_ofReal_norm_sq, Complex.exp_ofReal_re]; ring
  have hev := hcont.continuousAt.tendsto (x := f); rw [h0] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hev (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {g} hgf ↦ ?_⟩
  have hsq : ‖expVec g - expVec f‖ ^ 2 =
      Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪f, g⟫_ℂ).re + Real.exp (‖g‖ ^ 2) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_expVec, inner_expVec, inner_expVec, inner_expVec,
      ← inner_conj_symm g f, Complex.exp_conj, inner_self_eq_ofReal_norm_sq,
      inner_self_eq_ofReal_norm_sq]
    simp only [Complex.sub_re, Complex.conj_re, Complex.exp_ofReal_re]; ring
  have hlt := hball hgf
  rw [Real.dist_eq, sub_zero, ← hsq, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

private theorem eq_zero_of_summable_norm_of_hasSum_real_pow {a : ℕ → ℂ}
    (ha_sum : Summable (fun k : ℕ ↦ ‖a k‖))
    (hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, a (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsplit := (hasSum_nat_add_iff' m).mpr (hsum t)
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsplit
      have hpow_ne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := hsplit.mul_right (((t : ℂ) ^ m)⁻¹)
      rw [zero_mul] at hmul
      refine (hmul.congr_fun fun j ↦ ?_).tsum_eq
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
    have htail_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr ha_sum).congr fun j ↦
        congrArg (fun k ↦ ‖a k‖) (by omega)
    let C : ℝ := ∑' j : ℕ, ‖a (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖a m‖ ≤ t * C := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'
      have hsum_j : Summable (fun j : ℕ ↦ a (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr ha_sum) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      rw [hsum_j.tsum_eq_zero_add] at h0
      simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have ham : a m = -∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1) :=
        eq_neg_of_add_eq_zero_left h0
      have hbound : ∀ j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖a (j + 1 + m)‖ := fun j ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le
      have hshift_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (htail_sum.mul_left t)
      calc
        ‖a m‖ = ‖∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by rw [ham, norm_neg]
        _ ≤ ∑' j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hshift_sum
        _ ≤ ∑' j : ℕ, t * ‖a (j + 1 + m)‖ :=
          Summable.tsum_le_tsum hbound hshift_sum (htail_sum.mul_left t)
        _ = t * C := tsum_mul_left
    have htend : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) * C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const C
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend
      fun (k : ℕ) ↦ hle (((k : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

/-- Totality of exponential vectors: if $\Psi \in \mathcal{F}_s(H)$ is orthogonal to `expVec f`
for every $f \in H$, then $\Psi = 0$. -/
theorem eq_zero_of_forall_inner_expVec_eq_zero {Ψ : SymFock H}
    (hΨ : ∀ f : H, ⟪Ψ, expVec f⟫_ℂ = 0) : Ψ = 0 := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [FunLike.coe_zero, Pi.zero_apply]
  refine eq_of_inner_symPow_right fun f ↦ ?_
  rw [inner_zero_left]
  let a : ℕ → ℂ := fun k ↦ (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪Ψ k, symPow k f⟫_ℂ
  have hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0 := fun t ↦ by
    have hs := (lp.summable_inner (𝕜 := ℂ) Ψ (expVec ((t : ℂ) • f))).hasSum
    rw [← lp.inner_eq_tsum, hΨ ((t : ℂ) • f)] at hs
    refine hs.congr_fun fun k ↦ ?_
    change (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪Ψ k, symPow k f⟫_ℂ * (t : ℂ) ^ k =
      ⟪Ψ k, expVec ((t : ℂ) • f) k⟫_ℂ
    rw [expVec_apply, symPow_smul, inner_smul_right, inner_smul_right]; ring
  have ha_sum : Summable (fun k : ℕ ↦ ‖a k‖) := by
    refine ((lp.summable_inner (𝕜 := ℂ) Ψ (expVec f)).norm).congr fun k ↦ ?_
    change ‖⟪Ψ k, (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow k f⟫_ℂ‖ =
      ‖(((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪Ψ k, symPow k f⟫_ℂ‖
    rw [inner_smul_right]
  have han := eq_zero_of_summable_norm_of_hasSum_real_pow ha_sum hsum n
  change (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪Ψ n, symPow n f⟫_ℂ = 0 at han
  have hne : (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  exact (mul_eq_zero.mp han).resolve_left hne

/-- Two vectors in `SymFock H` are equal if they have equal inner products with every `expVec f`. -/
theorem eq_of_forall_inner_expVec_right {Ψ Φ : SymFock H}
    (h : ∀ f : H, ⟪Ψ, expVec f⟫_ℂ = ⟪Φ, expVec f⟫_ℂ) : Ψ = Φ := by
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_inner_expVec_eq_zero fun f ↦ by rw [inner_sub_left, h f, sub_self]

/-- The complex linear span of `{expVec f | f ∈ H}` is dense in `SymFock H`. -/
theorem topologicalClosure_span_range_expVec :
    (Submodule.span ℂ (Set.range (expVec (H := H)))).topologicalClosure = ⊤ := by
  let K := (Submodule.span ℂ (Set.range (expVec (H := H)))).topologicalClosure
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro Ψ hΨ
  refine eq_zero_of_forall_inner_expVec_eq_zero fun f ↦ ?_
  have hf : expVec f ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)
  simpa [inner_conj_symm] using (Submodule.mem_orthogonal' K Ψ).mp hΨ (expVec f) hf

/-- Density of `span ℂ (Set.range expVec)` in `SymFock H` as a `Dense` predicate. -/
theorem dense_span_range_expVec :
    Dense (Submodule.span ℂ (Set.range (expVec (H := H))) : Set (SymFock H)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr topologicalClosure_span_range_expVec

/-- Continuous semilinear maps out of `SymFock H` agree iff they agree on `expVec`. -/
theorem hom_ext_expVec {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : ℂ →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {F G : SymFock H →SL[σ] M} (h : ∀ f : H, F (expVec f) = G (expVec f)) : F = G :=
  ContinuousLinearMap.ext fun x ↦ Set.EqOn.closure
    (fun _ hx ↦ Submodule.span_induction (by rintro _ ⟨f, rfl⟩; exact h f) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx)
    F.continuous G.continuous (dense_span_range_expVec x)

end SymFock

end PaperLib.SymmetricFock

end
