module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.MargulisLemma
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.Topology.Algebra.Group.Matrix

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Pell

/-!
# Concrete Borel--Margulis Arithmetic Subgroups of `O⁺(V)`

This module develops concrete Borel--Margulis arithmeticity for subgroups of the orthochronous
Lorentz group `TauCeti.OrthochronousLorentz V` across all dimensions $n = \dim_{\mathbb{R}} V \ge 1$
(encompassing quadratic-form lattices, quaternionic and unitary hyperbolic $3$-manifold lattices,
and $D_4$ triality lattices in dimension $7$), together with the algebraic-integer operator-trace
law and explicit (under standard Lean axioms) Pell-unit arithmetic and non-arithmetic hyperbolic
$1$-manifold witnesses:

1. **$\mathbb{Q}$-algebraic matrix groups and their $\mathbb{Z}$-points**:
   `TauCeti.integralGLSubgroup` ($\mathrm{GL}(N, \mathbb{Z}) \le \mathrm{GL}(N, \mathbb{R})$),
   `TauCeti.IsRatAlgebraicGLSubgroup` ($\mathbb{Q}$-polynomial zero loci in
   $\mathrm{GL}(N, \mathbb{R})$), and basis-free polynomial homomorphisms
   `TauCeti.IsPolyLorentzHom` into `TauCeti.OrthochronousLorentz V` (whose matrix entries in any
   basis of $\mathbb{R} \times V$ are $\mathbb{R}$-polynomials in the matrix entries of $g$,
   automatically continuous and ruling out non-algebraic rescalings of $\mathrm{SO}^+(1, 1)$).
2. **Borel--Margulis arithmetic subgroups of `O⁺(V)`**:
   `TauCeti.IsArithmeticLorentzSubgroup`, requiring a $\mathbb{Q}$-algebraic subgroup
   $G \le \mathrm{GL}(N, \mathbb{R})$ and a polynomial homomorphism $\pi : G \to O^+(V)$ with
   compact kernel and $\mathrm{SO}^+(V) \le \mathrm{range}(\pi)$ such that $\Gamma$ is
   commensurable with $\pi(G \cap \mathrm{GL}(N, \mathbb{Z}))$, together with commensurability,
   finite-index, and $O^+(V)$-conjugation invariance (`of_commensurable`, `of_finiteIndex_le`,
   `conjSubgroup`).
3. **Algebraic-integer trace law and dimension-$1$ Pell-unit & non-arithmetic witnesses**:
   Every element in an arithmetic subgroup of $O^+(V)$ has a positive power whose operator trace on
   $\mathbb{R} \times V$ is an algebraic integer (`exists_pow_isIntegral_trace`), refuting
   arithmeticity for `TauCeti.logTwoSubgroup` (`not_isArithmeticLorentzSubgroup_logTwoSubgroup`).
   Meanwhile, the Pell boost `TauCeti.pellBoost` of translation length $\mathrm{arcosh}(3)$
   generates concrete commensurable arithmetic subgroups `TauCeti.pellSubgroup` and
   `TauCeti.pellDoubleSubgroup` of relative index $2$.

## Main declarations

* `TauCeti.integralGLSubgroup`, `TauCeti.IsRatAlgebraicGLSubgroup`, `TauCeti.IsPolyLorentzHom`
* `TauCeti.IsArithmeticLorentzSubgroup`,
  `TauCeti.IsArithmeticLorentzSubgroup.of_commensurable`,
  `TauCeti.IsArithmeticLorentzSubgroup.of_finiteIndex_le`,
  `TauCeti.IsArithmeticLorentzSubgroup.conjSubgroup`,
  `TauCeti.IsArithmeticLorentzSubgroup.exists_pow_isIntegral_trace`
* `TauCeti.pellBoost`, `TauCeti.pellSubgroup`, `TauCeti.pellDoubleSubgroup`,
  `TauCeti.isArithmeticLorentzSubgroup_pellSubgroup`,
  `TauCeti.isArithmeticLorentzSubgroup_pellDoubleSubgroup`,
  `TauCeti.relIndex_pellDoubleSubgroup`,
  `TauCeti.translationLength_pellBoost`,
  `TauCeti.translationLength_pellBoost_sq`,
  `TauCeti.translationLength_pellBoost_sq_ne`
* `TauCeti.logTwoBoost`, `TauCeti.logTwoSubgroup`,
  `TauCeti.not_isArithmeticLorentzSubgroup_logTwoSubgroup`
-/

@[expose] public section

noncomputable section

open Matrix Set Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Rational Algebraic Subgroups of `GL(N, ℝ)` and Integral Points -/

/-- The subgroup $\mathrm{GL}(N, \mathbb{Z}) \le \mathrm{GL}(N, \mathbb{R})$ consisting of
invertible real $N \times N$ matrices whose entries and inverse entries all lie in $\mathbb{Z}$. -/
def integralGLSubgroup (N : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin N) ℝ |
    (∀ i j, ∃ z : ℤ, (g : Matrix (Fin N) (Fin N) ℝ) i j = z) ∧
    (∀ i j, ∃ z : ℤ, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℝ) :
      Matrix (Fin N) (Fin N) ℝ) i j = z)}
  one_mem' := by
    have h1 : ∀ i j : Fin N, ∃ z : ℤ, (1 : Matrix (Fin N) (Fin N) ℝ) i j = z := fun i j ↦ by
      by_cases h : i = j
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
    exact ⟨h1, by simpa using h1⟩
  mul_mem' {a b} ha hb := by
    have hmul : ∀ (A B : Matrix (Fin N) (Fin N) ℝ),
        (∀ i j, ∃ z : ℤ, A i j = z) → (∀ i j, ∃ z : ℤ, B i j = z) →
          ∀ i j, ∃ z : ℤ, (A * B) i j = z := fun A B hA hB i j ↦ by
      choose zA hzA using hA
      choose zB hzB using hB
      refine ⟨∑ k : Fin N, zA i k * zB k j, ?_⟩
      rw [Matrix.mul_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hzA i k, hzB k j, Int.cast_mul]
    refine ⟨hmul _ _ ha.1 hb.1, ?_⟩
    rw [_root_.mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul]
    exact hmul _ _ hb.2 ha.2
  inv_mem' {a} ha := ⟨ha.2, by simpa only [inv_inv] using ha.1⟩

theorem integralGLSubgroup_def (N : ℕ) :
    (integralGLSubgroup N : Set (Matrix.GeneralLinearGroup (Fin N) ℝ)) =
      {g : Matrix.GeneralLinearGroup (Fin N) ℝ |
        (∀ i j, ∃ z : ℤ, (g : Matrix (Fin N) (Fin N) ℝ) i j = z) ∧
          (∀ i j, ∃ z : ℤ, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℝ) :
            Matrix (Fin N) (Fin N) ℝ) i j = z)} := rfl

@[simp, grind =]
theorem mem_integralGLSubgroup {N : ℕ} {g : Matrix.GeneralLinearGroup (Fin N) ℝ} :
    g ∈ integralGLSubgroup N ↔
      (∀ i j, ∃ z : ℤ, (g : Matrix (Fin N) (Fin N) ℝ) i j = z) ∧
        (∀ i j, ∃ z : ℤ, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) i j = z) := Iff.rfl

/-- A subgroup $G \le \mathrm{GL}(N, \mathbb{R})$ is $\mathbb{Q}$-algebraic if it is cut out inside
$\mathrm{GL}(N, \mathbb{R})$ as the common zero locus of a family of rational polynomials in the
$N^2$ matrix entries. -/
def IsRatAlgebraicGLSubgroup (N : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin N × Fin N) ℚ),
    ∀ g : Matrix.GeneralLinearGroup (Fin N) ℝ,
      g ∈ G ↔ ∀ p ∈ P, MvPolynomial.aeval (Function.uncurry (g : Matrix (Fin N) (Fin N) ℝ)) p = 0

theorem isRatAlgebraicGLSubgroup_def (N : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)) :
    IsRatAlgebraicGLSubgroup N G =
      (∃ P : Set (MvPolynomial (Fin N × Fin N) ℚ),
        ∀ g : Matrix.GeneralLinearGroup (Fin N) ℝ, g ∈ G ↔
          ∀ p ∈ P, MvPolynomial.aeval (Function.uncurry (g : Matrix (Fin N) (Fin N) ℝ)) p = 0) :=
  rfl

@[simp, grind =]
theorem isRatAlgebraicGLSubgroup_iff {N : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)} :
    IsRatAlgebraicGLSubgroup N G ↔
      ∃ P : Set (MvPolynomial (Fin N × Fin N) ℚ),
        ∀ g : Matrix.GeneralLinearGroup (Fin N) ℝ, g ∈ G ↔
          ∀ p ∈ P, MvPolynomial.aeval (Function.uncurry (g : Matrix (Fin N) (Fin N) ℝ)) p = 0 :=
  Iff.rfl

section LorentzArithmeticDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A group homomorphism $\pi : G \to O^+(V)$ on $G \le \mathrm{GL}(N, \mathbb{R})$ is an
$\mathbb{R}$-polynomial homomorphism if for every continuous linear functional $\varphi$ on
`((ℝ × V) →L[ℝ] (ℝ × V))`, $\varphi((\pi g).\mathrm{toCLM})$ is given on $G$ by evaluating a real
polynomial in the matrix entries of $g$. -/
def IsPolyLorentzHom {N : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ))
    (π : G →* OrthochronousLorentz V) : Prop :=
  ∀ φ : ((ℝ × V) →L[ℝ] (ℝ × V)) →L[ℝ] ℝ,
    ∃ p : MvPolynomial (Fin N × Fin N) ℝ, ∀ g : G,
      φ (π g).toCLM = MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p

theorem isPolyLorentzHom_def {N : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ))
    (π : G →* OrthochronousLorentz V) :
    IsPolyLorentzHom G π =
      (∀ φ : ((ℝ × V) →L[ℝ] (ℝ × V)) →L[ℝ] ℝ,
        ∃ p : MvPolynomial (Fin N × Fin N) ℝ, ∀ g : G,
          φ (π g).toCLM =
            MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p) := rfl

@[simp, grind =]
theorem isPolyLorentzHom_iff {N : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)}
    {π : G →* OrthochronousLorentz V} :
    IsPolyLorentzHom G π ↔
      ∀ φ : ((ℝ × V) →L[ℝ] (ℝ × V)) →L[ℝ] ℝ,
        ∃ p : MvPolynomial (Fin N × Fin N) ℝ, ∀ g : G,
          φ (π g).toCLM =
            MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p := Iff.rfl

/-! ### 2. Concrete Borel--Margulis Arithmetic Subgroups of `O⁺(V)` -/

/-- A subgroup $\Gamma \le O^+(V)$ is **arithmetic** in the sense of Borel--Margulis if there exist
$N \in \mathbb{N}$, a $\mathbb{Q}$-algebraic subgroup $G \le \mathrm{GL}(N, \mathbb{R})$, and an
$\mathbb{R}$-polynomial (hence continuous) group homomorphism $\pi : G \to O^+(V)$ with compact
kernel and $\mathrm{SO}^+(V) \le \mathrm{range}(\pi)$ such that $\Gamma$ is commensurable in
$O^+(V)$ with $\pi(G \cap \mathrm{GL}(N, \mathbb{Z}))$. -/
def IsArithmeticLorentzSubgroup (Γ : Subgroup (OrthochronousLorentz V)) : Prop :=
  ∃ (N : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)),
    IsRatAlgebraicGLSubgroup N G ∧
    ∃ (π : G →* OrthochronousLorentz V),
      IsPolyLorentzHom G π ∧ Continuous π ∧ IsCompact (π.ker : Set G) ∧
      specialOrthochronousLorentzSubgroup V ≤ π.range ∧
      Subgroup.Commensurable Γ (((integralGLSubgroup N).subgroupOf G).map π)

theorem isArithmeticLorentzSubgroup_def (Γ : Subgroup (OrthochronousLorentz V)) :
    IsArithmeticLorentzSubgroup Γ =
      (∃ (N : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)),
        IsRatAlgebraicGLSubgroup N G ∧
        ∃ (π : G →* OrthochronousLorentz V),
          IsPolyLorentzHom G π ∧ Continuous π ∧ IsCompact (π.ker : Set G) ∧
          specialOrthochronousLorentzSubgroup V ≤ π.range ∧
          Subgroup.Commensurable Γ (((integralGLSubgroup N).subgroupOf G).map π)) := rfl

@[simp, grind =]
theorem isArithmeticLorentzSubgroup_iff {Γ : Subgroup (OrthochronousLorentz V)} :
    IsArithmeticLorentzSubgroup Γ ↔
      ∃ (N : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)),
        IsRatAlgebraicGLSubgroup N G ∧
        ∃ (π : G →* OrthochronousLorentz V),
          IsPolyLorentzHom G π ∧ Continuous π ∧ IsCompact (π.ker : Set G) ∧
          specialOrthochronousLorentzSubgroup V ≤ π.range ∧
          Subgroup.Commensurable Γ (((integralGLSubgroup N).subgroupOf G).map π) := Iff.rfl

/-- Arithmeticity in $O^+(V)$ is invariant under commensurability of subgroups. -/
theorem IsArithmeticLorentzSubgroup.of_commensurable
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz V)}
    (hcomm : Subgroup.Commensurable Γ₁ Γ₂) (h₁ : IsArithmeticLorentzSubgroup Γ₁) :
    IsArithmeticLorentzSubgroup Γ₂ := by
  obtain ⟨N, G, hG, π, hpoly, hcont, hcomp, hrange, hc⟩ := h₁
  exact ⟨N, G, hG, π, hpoly, hcont, hcomp, hrange, hcomm.symm.trans hc⟩

/-- If $\Gamma_1 \le \Gamma_2$ has finite relative index in $\Gamma_2$, then $\Gamma_1$ is
arithmetic if and only if $\Gamma_2$ is arithmetic. -/
theorem IsArithmeticLorentzSubgroup.of_finiteIndex_le
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz V)}
    (hle : Γ₁ ≤ Γ₂) (hidx : Γ₁.relIndex Γ₂ ≠ 0) :
    IsArithmeticLorentzSubgroup Γ₁ ↔ IsArithmeticLorentzSubgroup Γ₂ := by
  have hcomm : Subgroup.Commensurable Γ₁ Γ₂ :=
    ⟨⟨hidx⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr hle]; exact one_ne_zero⟩⟩
  exact ⟨.of_commensurable hcomm, .of_commensurable hcomm.symm⟩

/-- The orientation-preserving subgroup $\mathrm{SO}^+(V)$ is normal in $O^+(V)$, so conjugating
by any $h \in O^+(V)$ fixes `specialOrthochronousLorentzSubgroup V`. -/
theorem conjSubgroup_specialOrthochronousLorentzSubgroup (h : OrthochronousLorentz V) :
    TauCeti.conjSubgroup h (specialOrthochronousLorentzSubgroup V) =
      specialOrthochronousLorentzSubgroup V := by
  ext g
  rw [mem_conjSubgroup_iff, mem_specialOrthochronousLorentzSubgroup,
    mem_specialOrthochronousLorentzSubgroup, map_mul, map_mul, map_inv,
    show (OrthochronousLorentz.detHom h)⁻¹ * OrthochronousLorentz.detHom g *
      OrthochronousLorentz.detHom h = OrthochronousLorentz.detHom g by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]]

end LorentzArithmeticDefs

section LorentzArithmeticFiniteDim

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuous_aeval_matrix {N : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)}
    (q : MvPolynomial (Fin N × Fin N) ℝ) :
    Continuous (fun g : G ↦
      MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) q) := by
  have hmat : Continuous (fun g : Matrix.GeneralLinearGroup (Fin N) ℝ ↦
      (g : Matrix (Fin N) (Fin N) ℝ)) := Units.continuous_val
  have hval : Continuous (fun g : G ↦ Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) := by
    refine continuous_pi fun ij ↦ ?_
    change Continuous (fun g : G ↦ (g.val : Matrix (Fin N) (Fin N) ℝ) ij.1 ij.2)
    exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp
      (hmat.comp continuous_subtypeVal))
  induction q using MvPolynomial.induction_on with
  | C c =>
    have hc : (fun g : G ↦ MvPolynomial.aeval
        (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) (MvPolynomial.C c)) = fun _ ↦ c :=
      funext fun _ ↦ MvPolynomial.aeval_C _ c
    rw [hc]; exact continuous_const
  | add p₁ p₂ ih₁ ih₂ =>
    have ha : (fun g : G ↦ MvPolynomial.aeval
        (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) (p₁ + p₂)) =
        fun g ↦ MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p₁ +
          MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p₂ :=
      funext fun _ ↦ map_add _ p₁ p₂
    rw [ha]; exact ih₁.add ih₂
  | mul_X p₁ ij ih₁ =>
    have hm : (fun g : G ↦ MvPolynomial.aeval
        (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) (p₁ * MvPolynomial.X ij)) =
        fun g ↦ MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p₁ *
          Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ) ij :=
      funext fun _ ↦ by rw [map_mul, MvPolynomial.aeval_X]
    rw [hm]; exact ih₁.mul ((continuous_apply ij).comp hval)

/-- Every $\mathbb{R}$-polynomial homomorphism $\pi : G \to O^+(V)$ is continuous. -/
theorem IsPolyLorentzHom.continuous {N : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)}
    {π : G →* OrthochronousLorentz V} (hπ : IsPolyLorentzHom G π) : Continuous π := by
  rw [(OrthochronousLorentz.isInducing_toCLM (V := V)).continuous_iff]
  let b := Module.finBasis ℝ ((ℝ × V) →L[ℝ] (ℝ × V))
  let hcle := b.equivFun.toContinuousLinearEquiv
  rw [hcle.toHomeomorph.isInducing.continuous_iff]
  refine continuous_pi fun k ↦ ?_
  let φk : ((ℝ × V) →L[ℝ] (ℝ × V)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp hcle.toContinuousLinearMap
  obtain ⟨p, hp⟩ := hπ φk
  have heq : (fun a : G ↦ (hcle.toHomeomorph ∘ OrthochronousLorentz.toCLM ∘ π) a k) =
      fun g : G ↦ MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin N) (Fin N) ℝ)) p :=
    funext fun g ↦ hp g
  rw [heq]
  exact continuous_aeval_matrix p

/-- Composing a polynomial Lorentz homomorphism with conjugation by $h \in O^+(V)$ remains a
polynomial Lorentz homomorphism. -/
theorem IsPolyLorentzHom.conj {N : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)}
    {π : G →* OrthochronousLorentz V} (hπ : IsPolyLorentzHom G π) (h : OrthochronousLorentz V) :
    IsPolyLorentzHom G ((MulAut.conj h).toMonoidHom.comp π) := by
  intro φ
  let cCLM : ((ℝ × V) →L[ℝ] (ℝ × V)) →L[ℝ] ((ℝ × V) →L[ℝ] (ℝ × V)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ (h.toCLM.comp L).comp h⁻¹.toCLM
        map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp
        map_smul' := fun r L ↦ ContinuousLinearMap.ext fun v ↦ by simp }
  obtain ⟨p, hp⟩ := hπ (φ.comp cCLM)
  refine ⟨p, fun g ↦ ?_⟩
  simpa [cCLM, MonoidHom.comp_apply, MulAut.conj_apply] using hp g

/-- Arithmeticity in $O^+(V)$ is invariant under conjugation by any element of $O^+(V)$. -/
theorem IsArithmeticLorentzSubgroup.conjSubgroup (h : OrthochronousLorentz V)
    (Γ : Subgroup (OrthochronousLorentz V)) :
    IsArithmeticLorentzSubgroup (TauCeti.conjSubgroup h Γ) ↔
      IsArithmeticLorentzSubgroup Γ := by
  have hfwd : ∀ (k : OrthochronousLorentz V) (Δ : Subgroup (OrthochronousLorentz V)),
      IsArithmeticLorentzSubgroup Δ →
        IsArithmeticLorentzSubgroup (TauCeti.conjSubgroup k Δ) := by
    intro k Δ ⟨N, G, hG, π, hpoly, _, hcomp, hrange, hc⟩
    let π' : G →* OrthochronousLorentz V := (MulAut.conj k).toMonoidHom.comp π
    have hpoly' : IsPolyLorentzHom G π' := hpoly.conj k
    have hker : π'.ker = π.ker := by ext g; simp [π', MonoidHom.mem_ker]
    have hrange' : specialOrthochronousLorentzSubgroup V ≤ π'.range := by
      rw [← conjSubgroup_specialOrthochronousLorentzSubgroup k]
      intro x hx; rw [mem_conjSubgroup_iff] at hx
      obtain ⟨g, hg⟩ := hrange hx
      exact ⟨g, by change k * π g * k⁻¹ = x; rw [hg]; group⟩
    have hmap : (((integralGLSubgroup N).subgroupOf G).map π') =
        TauCeti.conjSubgroup k (((integralGLSubgroup N).subgroupOf G).map π) := by
      ext x; rw [Subgroup.mem_map, mem_conjSubgroup_iff, Subgroup.mem_map]
      exact ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨g, hg, by
          rw [← hgx]; change π g = k⁻¹ * (k * π g * k⁻¹) * k; group⟩,
        fun ⟨g, hg, hgx⟩ ↦ ⟨g, hg, by change k * π g * k⁻¹ = x; rw [hgx]; group⟩⟩
    refine ⟨N, G, hG, π', hpoly', hpoly'.continuous, hker ▸ hcomp, hrange', ?_⟩
    rw [hmap]; exact hc.map (MulAut.conj k).toMonoidHom
  refine ⟨fun h1 ↦ ?_, hfwd h Γ⟩
  have h2 := hfwd h⁻¹ _ h1
  have hinv : TauCeti.conjSubgroup h⁻¹ (TauCeti.conjSubgroup h Γ) = Γ := by
    ext x; rw [mem_conjSubgroup_iff, mem_conjSubgroup_iff, inv_inv,
      show h⁻¹ * (h * x * h⁻¹) * h = x by group]
  rwa [hinv] at h2

/-! ### 3. Algebraic-Integer Operator Trace Law for Arithmetic Subgroups -/

/-- For every element $g \in G \cap \mathrm{GL}(N, \mathbb{Z})$ and every polynomial Lorentz
homomorphism $\pi : G \to O^+(V)$, the ambient operator trace of $(\pi g).\mathrm{toCLM}$ on
$\mathbb{R} \times V$ is an algebraic integer (`IsIntegral ℤ`). -/
theorem IsPolyLorentzHom.isIntegral_trace_of_mem_integralGLSubgroup {N : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)}
    {π : G →* OrthochronousLorentz V} (hπ : IsPolyLorentzHom G π)
    (g : G) (hg : g.val ∈ integralGLSubgroup N) :
    IsIntegral ℤ (LinearMap.trace ℝ (ℝ × V) (π g).toCLM.toLinearMap) := by
  choose zMat hzMat using hg.1
  let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of zMat
  have hA_pow : ∀ n : ℕ, (A ^ n).map (Int.castRingHom ℝ) =
      (((g ^ n).val : Matrix.GeneralLinearGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := fun n ↦ by
    induction n with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ m ih =>
      rw [pow_succ, Matrix.map_mul, ih, pow_succ, Subgroup.coe_mul,
        Matrix.GeneralLinearGroup.coe_mul]
      congr 1; ext i j; simp [A, hzMat]
  let I := Fin (Module.finrank ℝ (ℝ × V))
  let b : Module.Basis I ℝ (ℝ × V) := Module.finBasis ℝ (ℝ × V)
  let eMat := LinearMap.toMatrixAlgEquiv b
  let B : Matrix I I ℝ := eMat (π g).toCLM.toLinearMap
  have hB_pow : ∀ n : ℕ, B ^ n = eMat (π (g ^ n)).toCLM.toLinearMap := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, map_one, OrthochronousLorentz.toCLM_one]; exact (map_one eMat).symm
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, map_mul, OrthochronousLorentz.toCLM_mul]
      exact (map_mul eMat (π (g ^ m)).toCLM.toLinearMap (π g).toCLM.toLinearMap).symm
  let φij : I → I → ((ℝ × V) →L[ℝ] (ℝ × V)) →L[ℝ] ℝ := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ eMat L.toLinearMap i j, map_add' := by simp, map_smul' := by simp }
  choose pij hpij using fun ij : I × I ↦ hπ (φij ij.1 ij.2)
  let S : Finset ℝ := Finset.univ.biUnion fun ij ↦ (pij ij).support.image (pij ij).coeff
  let genSet : Finset (Matrix I I ℝ) :=
    insert 1 (Finset.biUnion (Finset.insertNone S) fun opt ↦
      Finset.univ.image fun ij : I × I ↦ Matrix.single ij.1 ij.2 (opt.elim 1 id))
  let W : Submodule ℤ (Matrix I I ℝ) := Submodule.span ℤ (genSet : Set (Matrix I I ℝ))
  have hW_fg : W.FG := ⟨genSet, rfl⟩
  have hBn_mem : ∀ n : ℕ, B ^ n ∈ W := fun n ↦ by
    have hdecomp : B ^ n = ∑ ij : I × I, Matrix.single ij.1 ij.2 ((B ^ n) ij.1 ij.2) := by
      ext i₀ j₀; rw [Matrix.sum_apply]
      have h1 : (∑ ij : _ × _, Matrix.single ij.1 ij.2 ((B ^ n) ij.1 ij.2) i₀ j₀) =
          ∑ ij : _ × _, if ij = (i₀, j₀) then (B ^ n) i₀ j₀ else 0 :=
        Finset.sum_congr rfl fun ij _ ↦ by
          by_cases h : ij = (i₀, j₀)
          · subst h; simp
          · rw [ite_eq_right h, Matrix.single_apply,
              ite_eq_right fun hc : ij.1 = i₀ ∧ ij.2 = j₀ ↦ h (Prod.ext hc.1 hc.2)]
      rw [h1, Finset.sum_ite_eq' Finset.univ (i₀, j₀)]; simp
    rw [hdecomp]
    refine Submodule.sum_mem W fun ij _ ↦ ?_
    have hentry : (B ^ n) ij.1 ij.2 =
        MvPolynomial.aeval (Function.uncurry ((A ^ n).map (Int.castRingHom ℝ))) (pij ij) := by
      rw [hB_pow n, hA_pow n]; exact hpij ij (g ^ n)
    rw [hentry, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    have hmat_sum : Matrix.single ij.1 ij.2
        (∑ d ∈ (pij ij).support, algebraMap ℝ ℝ ((pij ij).coeff d) *
          ∏ k ∈ d.support, Function.uncurry ((A ^ n).map (Int.castRingHom ℝ)) k ^ d k) =
        ∑ d ∈ (pij ij).support,
          (∏ k ∈ d.support, (A ^ n) k.1 k.2 ^ d k) •
            Matrix.single ij.1 ij.2 ((pij ij).coeff d) := by
      ext i₀ j₀; rw [Matrix.sum_apply]
      by_cases h : ij.1 = i₀ ∧ ij.2 = j₀
      · rw [Matrix.single_apply, ite_eq_left h]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_left h, zsmul_eq_mul,
          Algebra.algebraMap_self, RingHom.id_apply, Int.cast_prod, mul_comm]; congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [show Function.uncurry ((A ^ n).map (Int.castRingHom ℝ)) k = ((A ^ n) k.1 k.2 : ℝ) by
          simp [Function.uncurry], Int.cast_pow]
      · rw [Matrix.single_apply, ite_eq_right h]; symm
        exact Finset.sum_eq_zero fun d _ ↦ by
          rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_right h, smul_zero]
    rw [hmat_sum]
    refine Submodule.sum_mem W fun d hd ↦ W.smul_mem _ (Submodule.subset_span ?_)
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨some ((pij ij).coeff d), ?_,
      Finset.mem_image.mpr ⟨ij, Finset.mem_univ ij, rfl⟩⟩)
    rw [Finset.mem_insertNone]; rintro _ ⟨⟩
    exact Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ ij, Finset.mem_image_of_mem _ hd⟩
  let ZB : Subalgebra ℤ (Matrix I I ℝ) := Algebra.adjoin ℤ ({B} : Set (Matrix I I ℝ))
  have hZB_le : ZB.toSubmodule ≤ W := fun x hx ↦ by
    change x ∈ (Algebra.adjoin ℤ ({B} : Set (Matrix I I ℝ)) : Set (Matrix I I ℝ)) at hx
    obtain ⟨q, hq⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ B ▸ hx
    change Polynomial.aeval B q = x at hq; rw [← hq, Polynomial.aeval_eq_sum_range]
    exact Submodule.sum_mem W fun k _ ↦ by
      simpa only [Algebra.smul_def] using W.smul_mem (q.coeff k) (hBn_mem k)
  have hB_int : IsIntegral ℤ B :=
    IsIntegral.of_mem_of_fg ZB (Submodule.FG.of_le hW_fg hZB_le) B
      (Algebra.self_mem_adjoin_singleton ℤ B)
  rw [LinearMap.trace_eq_matrix_trace ℝ b (π g).toCLM.toLinearMap]
  obtain ⟨q, hqm, hqB⟩ := hB_int
  let mapC : Matrix I I ℝ →ₐ[ℤ] Matrix I I ℂ := AlgHom.mapMatrix (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  let BC : Matrix I I ℂ := mapC B
  have hqBC : Polynomial.aeval BC q = 0 := by
    have hqB' : Polynomial.aeval B q = 0 := hqB
    rw [show BC = mapC B from rfl, Polynomial.aeval_algHom_apply mapC B q, hqB', map_zero]
  have hroot_int : ∀ r ∈ BC.charpoly.roots, IsIntegral ℤ r := fun r hr ↦ by
    have hdet : (Matrix.diagonal (fun _ ↦ r) - BC).det = 0 := by
      have hev : BC.charpoly.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      rwa [Matrix.eval_charpoly, Matrix.scalar_apply] at hev
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hBv : BC *ᵥ v = r • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv0; rw [← hv0]; ext i; simp [Matrix.mulVec_diagonal]
    have hBpow : ∀ k : ℕ, (BC ^ k) *ᵥ v = (r ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul,
          mul_comm, pow_succ']
    have hqv : (Polynomial.aeval BC q) *ᵥ v = (Polynomial.aeval r q) • v := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]; ext i
      simp only [Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : ((BC ^ k) *ᵥ v) i = r ^ k * v i := by simpa using congrFun (hBpow k) i
      have hsc : ((algebraMap ℤ (Matrix I I ℂ) (q.coeff k) * BC ^ k) *ᵥ v) i =
          (q.coeff k : ℂ) * ((BC ^ k) *ᵥ v) i := by
        rw [← Matrix.mulVec_mulVec, show algebraMap ℤ (Matrix I I ℂ) (q.coeff k) =
          Matrix.diagonal (fun _ ↦ (q.coeff k : ℂ)) by
            ext i' j'; simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal]]
        simp [Matrix.mulVec_diagonal]
      rw [hsc, hk, eq_intCast, mul_assoc]
    rw [hqBC, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at hqv
    exact ⟨q, hqm, hqv.resolve_right hv_ne⟩
  have hsum_int : IsIntegral ℤ BC.charpoly.roots.sum :=
    (integralClosure ℤ ℂ).toSubmodule.multiset_sum_mem _ hroot_int
  have hBC_tr : BC.trace = algebraMap ℝ ℂ B.trace := by simp [BC, mapC, Matrix.trace]
  rwa [← Matrix.trace_eq_sum_roots_charpoly BC, hBC_tr, isIntegral_algebraMap_iff] at hsum_int

/-- Every element $\gamma$ of an arithmetic subgroup $\Gamma \le O^+(V)$ has a positive power
$\gamma^k$ ($k \ge 1$) whose operator trace on $\mathbb{R} \times V$ is an algebraic integer. -/
theorem IsArithmeticLorentzSubgroup.exists_pow_isIntegral_trace
    {Γ : Subgroup (OrthochronousLorentz V)} (hΓ : IsArithmeticLorentzSubgroup Γ)
    {γ : OrthochronousLorentz V} (hγ : γ ∈ Γ) :
    ∃ k : ℕ, 0 < k ∧
      IsIntegral ℤ (LinearMap.trace ℝ (ℝ × V) ((γ ^ k).toCLM).toLinearMap) := by
  obtain ⟨N, G, _, π, hpoly, _, _, _, hcomm⟩ := hΓ
  obtain ⟨k, hk_pos, _, hk_mem⟩ :=
    Subgroup.exists_pow_mem_of_relIndex_ne_zero hcomm.2.relIndex_ne_zero hγ
  obtain ⟨g, hg, hg_eq⟩ := Subgroup.mem_map.mp hk_mem.1
  exact ⟨k, hk_pos, hg_eq ▸ hpoly.isIntegral_trace_of_mem_integralGLSubgroup g hg⟩

end LorentzArithmeticFiniteDim

/-! ### 4. Dimension-1 Pell-Unit Arithmetic and Non-Arithmetic Witnesses -/

private abbrev DimOneV : Type := WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ)

private theorem dimOneV_ext {u v : ℝ × DimOneV}
    (h0 : u.1 = v.1) (h1 : (WithLp.ofLp u.2).2 = (WithLp.ofLp v.2).2) : u = v :=
  Prod.ext h0 ((WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) h1))

private def dimOneBasisEquiv : (ℝ × DimOneV) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.1, (WithLp.ofLp v.2).2]
  invFun f := (f 0, WithLp.toLp 2 (0, f 1))
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := dimOneV_ext rfl rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

private theorem lorentzBoost_dimOne_apply (t : ℝ) (v : ℝ × DimOneV) :
    lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t v =
      (Real.cosh t * v.1 + Real.sinh t * (WithLp.ofLp v.2).2,
        WithLp.toLp 2 (0, Real.sinh t * v.1 + Real.cosh t * (WithLp.ofLp v.2).2)) := by
  rw [lorentzBoost_eq_similarity, lorentzSimilarity_apply_eq]
  simp only [LinearIsometryEquiv.coe_refl, id_eq, inner_zero_right, mul_zero, add_zero, norm_zero,
    zero_pow two_ne_zero, smul_zero, ← Real.exp_neg]
  have hsnd : v.2.snd = (WithLp.ofLp v.2).2 := rfl
  apply dimOneV_ext
  · rw [hsnd, Real.cosh_eq, Real.sinh_eq]; ring
  · rw [WithLp.ofLp_toLp, hsnd, Real.cosh_eq, Real.sinh_eq]; ring

private theorem trace_lorentzBoost_dimOne (t : ℝ) :
    LinearMap.trace ℝ (ℝ × DimOneV)
      (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t).toCLM.toLinearMap =
      2 * Real.cosh t := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × DimOneV) :=
    (Pi.basisFun ℝ (Fin 2)).map dimOneBasisEquiv.symm
  have hb0 : b 0 = (1, 0) :=
    dimOneBasisEquiv.injective (by ext i; fin_cases i <;> simp [b, dimOneBasisEquiv])
  have hb1 : b 1 = (0, WithLp.toLp 2 (0, 1)) :=
    dimOneBasisEquiv.injective (by ext i; fin_cases i <;> simp [b, dimOneBasisEquiv])
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
  have h00 : LinearMap.toMatrix b b
      (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t).toCLM.toLinearMap 0 0 = Real.cosh t := by
    rw [LinearMap.toMatrix_apply, hb0]
    change (lorentzBoost t (1, 0)).1 = Real.cosh t
    rw [lorentzBoost_dimOne_apply, WithLp.ofLp_zero, Prod.snd_zero]; ring
  have h11 : LinearMap.toMatrix b b
      (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t).toCLM.toLinearMap 1 1 = Real.cosh t := by
    rw [LinearMap.toMatrix_apply, hb1]
    change (WithLp.ofLp (lorentzBoost t (0, WithLp.toLp 2 (0, 1))).2).2 = Real.cosh t
    rw [lorentzBoost_dimOne_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ring
  simp only [Matrix.diag_apply, h00, h11]; ring

private theorem translationLength_lorentzBoost_dimOne (t : ℝ) :
    translationLength (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t) = |t| := by
  rw [lorentzBoost_eq_similarity, translationLength_lorentzSimilarity, Real.log_exp]

private theorem lorentzBoost_injective_dimOne :
    Function.Injective (lorentzBoost (E := EuclideanSpace ℝ (Fin 0))) := fun _ _ hst ↦
  Real.sinh_injective <| congrArg (fun w : ℝ × DimOneV ↦ (WithLp.ofLp w.2).2) <| by
    simpa only [lorentzBoost_apply_base] using congrArg (fun g ↦ g (1, 0)) hst

/-- The geodesic Lorentz boost in dimension $1$ of translation length $\mathrm{arcosh}(3)$,
corresponding to the fundamental Pell unit $3 + 2\sqrt{2} \in \mathbb{Z}[\sqrt{2}]^\times$. -/
def pellBoost : OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ)) :=
  lorentzBoost (Real.arcosh 3)

theorem pellBoost_def :
    pellBoost = lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (Real.arcosh 3) := rfl

/-- The cyclic subgroup $\langle \mathrm{pellBoost} \rangle \le O^+(1, 1)$. -/
def pellSubgroup : Subgroup (OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ))) :=
  Subgroup.zpowers pellBoost

theorem pellSubgroup_def : pellSubgroup = Subgroup.zpowers pellBoost := rfl

/-- The index-$2$ cyclic subgroup $\langle \mathrm{pellBoost}^2 \rangle \le O^+(1, 1)$. -/
def pellDoubleSubgroup :
    Subgroup (OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ))) :=
  Subgroup.zpowers (pellBoost ^ 2)

theorem pellDoubleSubgroup_def : pellDoubleSubgroup = Subgroup.zpowers (pellBoost ^ 2) := rfl

@[simp]
theorem translationLength_pellBoost : translationLength pellBoost = Real.arcosh 3 := by
  rw [pellBoost_def, translationLength_lorentzBoost_dimOne,
    abs_of_pos (Real.arcosh_pos (by norm_num))]

@[simp]
theorem translationLength_pellBoost_sq :
    translationLength (pellBoost ^ 2) = 2 * Real.arcosh 3 := by
  rw [pellBoost_def, lorentzBoost_pow, Nat.cast_ofNat, translationLength_lorentzBoost_dimOne,
    abs_of_pos (mul_pos two_pos (Real.arcosh_pos (by norm_num)))]

theorem translationLength_pellBoost_sq_ne :
    translationLength (pellBoost ^ 2) ≠ translationLength pellBoost := by
  rw [translationLength_pellBoost_sq, translationLength_pellBoost]
  linarith [Real.arcosh_pos (show (1 : ℝ) < 3 by norm_num)]

@[simp]
theorem relIndex_pellDoubleSubgroup : pellDoubleSubgroup.relIndex pellSubgroup = 2 := by
  have hord : orderOf pellBoost = 0 := orderOf_eq_zero_iff'.mpr fun n hn hpow ↦ by
    rw [pellBoost_def, lorentzBoost_pow, ← lorentzBoost_zero] at hpow
    linarith [lorentzBoost_injective_dimOne hpow,
      mul_pos (Nat.cast_pos.mpr hn) (Real.arcosh_pos (show (1 : ℝ) < 3 by norm_num))]
  have hzpow : pellBoost ^ (2 : ℤ) = pellBoost ^ (2 : ℕ) := rfl
  rw [pellDoubleSubgroup_def, pellSubgroup_def, ← hzpow, Subgroup.relIndex_zpowers_zpow, hord]
  rfl

private def pellMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else 2 * b) else (if j = 0 then b else a)

private theorem pellMat_mul (a₁ b₁ a₂ b₂ : ℝ) :
    pellMat a₁ b₁ * pellMat a₂ b₂ = pellMat (a₁ * a₂ + 2 * b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pellMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private def pellGLUnit (a b : ℝ) (h : a ^ 2 - 2 * b ^ 2 = 1) :
    Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := pellMat a b
  inv := pellMat a (-b)
  val_inv := by rw [pellMat_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [pellMat] <;>
    linarith
  inv_val := by rw [pellMat_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [pellMat] <;>
    linarith

private def pellTorusGL : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 2 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 - 2 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 = 1}
  one_mem' := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    obtain ⟨h11, h12, h1n⟩ := hg₁
    obtain ⟨h21, h22, h2n⟩ := hg₂
    simp only [Set.mem_ofPred, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, ← h11, ← h21, h12, h22]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination (g₂ 0 0 ^ 2 - 2 * g₂ 1 0 ^ 2) * h1n + h2n
  inv_mem' {g} hg := by
    obtain ⟨h1, h2, hn⟩ := hg
    have hg_eq : g = pellGLUnit (g 0 0) (g 1 0) hn := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pellGLUnit, pellMat, h1, h2]
    have hinv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        pellMat (g 0 0) (-(g 1 0)) := by rw [hg_eq]; rfl
    rw [Set.mem_ofPred, hinv]
    refine ⟨by simp [pellMat], by simp [pellMat], ?_⟩
    simp only [pellMat, Matrix.of_apply]; simpa using hn

private theorem isRatAlgebraicGLSubgroup_pellTorusGL :
    IsRatAlgebraicGLSubgroup 2 pellTorusGL := by
  let p1 : MvPolynomial (Fin 2 × Fin 2) ℚ := MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1)
  let p2 : MvPolynomial (Fin 2 × Fin 2) ℚ :=
    MvPolynomial.X (0, 1) - MvPolynomial.C 2 * MvPolynomial.X (1, 0)
  let p3 : MvPolynomial (Fin 2 × Fin 2) ℚ :=
    MvPolynomial.X (0, 0) ^ 2 - MvPolynomial.C 2 * MvPolynomial.X (1, 0) ^ 2 - 1
  refine ⟨{p1, p2, p3}, fun g ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, p1, p2, p3,
    map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  change (g 0 0 = g 1 1 ∧ g 0 1 = 2 * g 1 0 ∧ g 0 0 ^ 2 - 2 * g 1 0 ^ 2 = 1) ↔
    (g 0 0 - g 1 1 = 0 ∧ g 0 1 - (algebraMap ℚ ℝ) 2 * g 1 0 = 0 ∧
      g 0 0 ^ 2 - (algebraMap ℚ ℝ) 2 * g 1 0 ^ 2 - 1 = 0)
  rw [show (algebraMap ℚ ℝ) 2 = (2 : ℝ) by norm_num]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩⟩

private theorem pell_cosh_arsinh {a b : ℝ} (hn : a ^ 2 - 2 * b ^ 2 = 1) :
    Real.cosh (Real.arsinh (2 * Real.sqrt 2 * a * b)) = a ^ 2 + 2 * b ^ 2 := by
  rw [Real.cosh_arsinh]
  have hid : 1 + (2 * Real.sqrt 2 * a * b) ^ 2 = (a ^ 2 + 2 * b ^ 2) ^ 2 := by
    calc 1 + (2 * Real.sqrt 2 * a * b) ^ 2
        = (a ^ 2 - 2 * b ^ 2) ^ 2 + 4 * Real.sqrt 2 ^ 2 * a ^ 2 * b ^ 2 := by rw [hn]; ring
      _ = (a ^ 2 + 2 * b ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hid, Real.sqrt_sq (by positivity)]

private def pellTorusHom : pellTorusGL →* OrthochronousLorentz DimOneV where
  toFun g := lorentzBoost (Real.arsinh
    (2 * Real.sqrt 2 * (g.val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
      (g.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    obtain ⟨h11, h12, h1n⟩ := g₁.property
    obtain ⟨_, _, h2n⟩ := g₂.property
    have hmul00 : ((g₁ * g₂).val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        g₁.val 0 0 * g₂.val 0 0 + 2 * g₁.val 1 0 * g₂.val 1 0 := by
      simp only [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, h12]
    have hmul10 : ((g₁ * g₂).val : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        g₁.val 1 0 * g₂.val 0 0 + g₁.val 0 0 * g₂.val 1 0 := by
      simp only [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, ← h11]
    rw [hmul00, hmul10, ← lorentzBoost_add]
    congr 1
    apply Real.sinh_injective
    rw [Real.sinh_arsinh, Real.sinh_add, Real.sinh_arsinh, Real.sinh_arsinh,
      pell_cosh_arsinh h1n, pell_cosh_arsinh h2n]
    ring

private theorem isPolyLorentzHom_pellTorusHom :
    IsPolyLorentzHom pellTorusGL pellTorusHom := by
  let E00 : (ℝ × DimOneV) →L[ℝ] (ℝ × DimOneV) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (v.1, WithLp.toLp 2 (0, (WithLp.ofLp v.2).2))
        map_add' := fun _ _ ↦ dimOneV_ext rfl rfl
        map_smul' := fun _ _ ↦ dimOneV_ext rfl rfl }
  let E01 : (ℝ × DimOneV) →L[ℝ] (ℝ × DimOneV) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ((WithLp.ofLp v.2).2, WithLp.toLp 2 (0, v.1))
        map_add' := fun _ _ ↦ dimOneV_ext rfl rfl
        map_smul' := fun _ _ ↦ dimOneV_ext rfl rfl }
  have hclm : ∀ g : pellTorusGL, (pellTorusHom g).toCLM =
      ((g.val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        2 * (g.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) • E00 +
      (2 * Real.sqrt 2 * (g.val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        (g.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0) • E01 := by
    intro g
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change pellTorusHom g v = _
    rw [pellTorusHom, MonoidHom.coe_mk, OneHom.coe_mk, lorentzBoost_dimOne_apply,
      pell_cosh_arsinh g.property.2.2, Real.sinh_arsinh]
    apply dimOneV_ext
    · simp only [add_apply, smul_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, E00, E01,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    · simp only [add_apply, smul_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, E00, E01,
        Prod.snd_add, Prod.smul_snd, WithLp.ofLp_add, WithLp.ofLp_smul,
        smul_eq_mul]; ring
  intro φ
  refine ⟨MvPolynomial.C (φ E00) *
      (MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.C 2 * MvPolynomial.X (1, 0) ^ 2) +
    MvPolynomial.C (φ E01 * (2 * Real.sqrt 2)) *
      (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0)), fun g ↦ ?_⟩
  rw [hclm g, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  change _ = φ E00 * (g.val 0 0 ^ 2 + 2 * g.val 1 0 ^ 2) +
    φ E01 * (2 * Real.sqrt 2) * (g.val 0 0 * g.val 1 0)
  ring

private theorem isCompact_ker_pellTorusHom :
    IsCompact (pellTorusHom.ker : Set pellTorusGL) := by
  have hm1 : pellGLUnit (-1) 0 (by norm_num) ∈ pellTorusGL := by
    simp [pellTorusGL, pellGLUnit, pellMat]
  let g_pos : pellTorusGL := 1
  let g_neg : pellTorusGL := ⟨pellGLUnit (-1) 0 (by norm_num), hm1⟩
  refine Set.Finite.isCompact (Set.Finite.subset (Set.toFinite ({g_pos, g_neg} : Set pellTorusGL))
    fun g hg ↦ ?_)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, pellTorusHom, MonoidHom.coe_mk, OneHom.coe_mk,
    ← lorentzBoost_zero] at hg
  have h0 := Real.arsinh_eq_zero_iff.mp (lorentzBoost_injective_dimOne hg)
  obtain ⟨h11, h12, hn⟩ := g.property
  have ha_ne : (g.val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun ha0 ↦ by
    rw [ha0] at hn; nlinarith [sq_nonneg ((g.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
  have hb0 : (g.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
    (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)) ha_ne)
  rw [hb0] at hn h12
  rcases sq_eq_one_iff.mp (show g.val 0 0 ^ 2 = 1 by linarith) with ha1 | ha_neg1
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [g_pos, ha1, hb0, ← h11, h12]
  · right; ext i j; fin_cases i <;> fin_cases j <;>
      simp [g_neg, pellGLUnit, pellMat, ha_neg1, hb0, ← h11, h12]

private theorem range_pellTorusHom :
    specialOrthochronousLorentzSubgroup DimOneV ≤ pellTorusHom.range := by
  intro h hh
  set c := (h (1, 0)).1
  set s := (WithLp.ofLp (h (1, 0)).2).2
  set s' := (h (0, WithLp.toLp 2 (0, 1))).1
  set c' := (WithLp.ofLp (h (0, WithLp.toLp 2 (0, 1))).2).2
  have hform : ∀ u v : ℝ × DimOneV,
      lorentzForm u v = -u.1 * v.1 + (WithLp.ofLp u.2).2 * (WithLp.ofLp v.2).2 := fun u v ↦ by
    rw [lorentzForm_apply, WithLp.prod_inner_apply]
    have h0 : ⟪(WithLp.ofLp u.2).1, (WithLp.ofLp v.2).1⟫_ℝ = 0 := by
      rw [Subsingleton.elim (WithLp.ofLp u.2).1 0, inner_zero_left]
    rw [h0, zero_add, RCLike.inner_apply, conj_trivial]; ring
  have h00 : c ^ 2 - s ^ 2 = 1 := by
    have q := h.lorentzForm_map (1, 0) (1, 0)
    rw [hform, hform] at q
    change -c * c + s * s = -1 * 1 + 0 * 0 at q; nlinarith
  have h01 : c * s' = s * c' := by
    have q := h.lorentzForm_map (1, 0) (0, WithLp.toLp 2 (0, 1))
    rw [hform, hform] at q
    change -c * s' + s * c' = -1 * 0 + 0 * 1 at q; linarith
  have hdet : c * c' - s' * s = 1 := by
    have hd : (OrthochronousLorentz.detHom h : ℝ) = 1 :=
      mem_specialOrthochronousLorentzSubgroup.mp hh
    rw [OrthochronousLorentz.detHom_apply_val] at hd
    let b : Module.Basis (Fin 2) ℝ (ℝ × DimOneV) :=
      (Pi.basisFun ℝ (Fin 2)).map dimOneBasisEquiv.symm
    have hb0 : b 0 = (1, 0) :=
      dimOneBasisEquiv.injective (by ext i; fin_cases i <;> simp [b, dimOneBasisEquiv])
    have hb1 : b 1 = (0, WithLp.toLp 2 (0, 1)) :=
      dimOneBasisEquiv.injective (by ext i; fin_cases i <;> simp [b, dimOneBasisEquiv])
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hd
    have hm00 : LinearMap.toMatrix b b h.toCLM.toLinearMap 0 0 = c := by
      rw [LinearMap.toMatrix_apply, hb0]; rfl
    have hm10 : LinearMap.toMatrix b b h.toCLM.toLinearMap 1 0 = s := by
      rw [LinearMap.toMatrix_apply, hb0]; rfl
    have hm01 : LinearMap.toMatrix b b h.toCLM.toLinearMap 0 1 = s' := by
      rw [LinearMap.toMatrix_apply, hb1]; rfl
    have hm11 : LinearMap.toMatrix b b h.toCLM.toLinearMap 1 1 = c' := by
      rw [LinearMap.toMatrix_apply, hb1]; rfl
    rwa [hm00, hm10, hm01, hm11] at hd
  have hc' : c' = c := by linear_combination -c' * h00 + c * hdet + s * h01
  have hs' : s' = s := by linear_combination -s' * h00 + c * h01 + s * hdet
  let t := Real.arsinh s
  have hs_eq : Real.sinh t = s := Real.sinh_arsinh s
  have hc_eq : Real.cosh t = c := by
    rw [Real.cosh_arsinh, show 1 + s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq h.future_pos.le]
  have hh_boost : h = lorentzBoost t := by
    refine OrthochronousLorentz.ext fun v ↦ ?_
    have hv : v = v.1 • (1, 0) + (WithLp.ofLp v.2).2 • (0, WithLp.toLp 2 (0, 1)) :=
      dimOneV_ext (by simp) (by simp)
    have hlin : ∀ g : OrthochronousLorentz DimOneV,
        g v = v.1 • g (1, 0) + (WithLp.ofLp v.2).2 • g (0, WithLp.toLp 2 (0, 1)) := fun g ↦ by
      conv_lhs => rw [hv]
      change g.toCLM _ = _; rw [map_add, map_smul, map_smul]; rfl
    rw [hlin h, hlin (lorentzBoost t)]
    apply dimOneV_ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, lorentzBoost_dimOne_apply,
        WithLp.ofLp_zero, Prod.snd_zero, mul_zero, add_zero, mul_one, zero_add, hc_eq, hs_eq]
      exact congrArg (fun x ↦ v.1 * c + (WithLp.ofLp v.2).2 * x) hs'
    · simp only [Prod.snd_add, Prod.smul_snd, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul,
        lorentzBoost_dimOne_apply, WithLp.ofLp_zero, Prod.snd_zero, mul_zero, add_zero,
        mul_one, zero_add, hc_eq, hs_eq]
      exact congrArg (fun x ↦ v.1 * s + (WithLp.ofLp v.2).2 * x) hc'
  let a := Real.cosh (t / 2)
  let b := Real.sinh (t / 2) / Real.sqrt 2
  have hab : a ^ 2 - 2 * b ^ 2 = 1 := by
    simp only [a, b, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
  refine ⟨⟨pellGLUnit a b hab, by simp [pellTorusGL, pellGLUnit, pellMat, hab]⟩, ?_⟩
  rw [hh_boost, pellTorusHom, MonoidHom.coe_mk, OneHom.coe_mk]; congr 1
  have hprod : 2 * Real.sqrt 2 * (pellGLUnit a b hab : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
      (pellGLUnit a b hab : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.sinh t := by
    simp only [pellGLUnit, pellMat, Matrix.of_apply, ↓reduceIte]
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    calc 2 * Real.sqrt 2 * a * (Real.sinh (t / 2) / Real.sqrt 2)
        = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by simp only [a]; field_simp [hsqrt_ne]
      _ = Real.sinh t := by
            nth_rw 3 [show t = 2 * (t / 2) by ring]; exact (Real.sinh_two_mul (t / 2)).symm
  rw [hprod, Real.arsinh_sinh]

private def pellSolHom : Pell.Solution₁ 2 →* pellTorusGL where
  toFun s := ⟨pellGLUnit s.x s.y (by exact_mod_cast s.prop),
    ⟨by simp [pellGLUnit, pellMat], by simp [pellGLUnit, pellMat], by
      have hp : (s.x : ℝ) ^ 2 - 2 * (s.y : ℝ) ^ 2 = 1 := by exact_mod_cast s.prop
      simpa [pellGLUnit, pellMat] using hp⟩⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [pellGLUnit, pellMat]
  map_mul' s₁ s₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pellGLUnit, pellMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem pellFund_isFundamental :
    Pell.IsFundamental (Pell.Solution₁.mk 3 2 (by norm_num) : Pell.Solution₁ 2) := by
  refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
  simp only [Pell.Solution₁.x_mk]; by_contra! hlt
  have hp := b.prop; rw [show b.x = 2 by omega] at hp
  have hrem := congrArg (· % 2) hp; omega

/-- The subgroup `pellDoubleSubgroup` generated by `pellBoost ^ 2` is Borel--Margulis arithmetic
in $O^+(1, 1)$. -/
theorem isArithmeticLorentzSubgroup_pellDoubleSubgroup :
    IsArithmeticLorentzSubgroup pellDoubleSubgroup := by
  refine ⟨2, pellTorusGL, isRatAlgebraicGLSubgroup_pellTorusGL, pellTorusHom,
    isPolyLorentzHom_pellTorusHom, isPolyLorentzHom_pellTorusHom.continuous,
    isCompact_ker_pellTorusHom, range_pellTorusHom, ?_⟩
  suffices heq : ((integralGLSubgroup 2).subgroupOf pellTorusGL).map pellTorusHom =
      pellDoubleSubgroup by rw [heq]
  let s₁ : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)
  have hs₁_img : pellTorusHom (pellSolHom s₁) = pellBoost ^ 2 := by
    rw [pellBoost_def, lorentzBoost_pow, Nat.cast_ofNat, pellTorusHom, MonoidHom.coe_mk,
      OneHom.coe_mk]
    congr 1; apply Real.sinh_injective
    rw [Real.sinh_arsinh, Real.sinh_two_mul, Real.cosh_arcosh (by norm_num),
      Real.sinh_arcosh (by norm_num),
      show Real.sqrt (3 ^ 2 - 1) = 2 * Real.sqrt 2 by
        rw [show (3 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]]
    simp only [pellSolHom, MonoidHom.coe_mk, OneHom.coe_mk, pellGLUnit, pellMat, Matrix.of_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, s₁, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
    norm_num; ring
  have hs₁_int : (pellSolHom s₁).val ∈ integralGLSubgroup 2 := by
    rw [mem_integralGLSubgroup]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> fin_cases i <;> fin_cases j
    exacts [⟨3, by simp [pellSolHom, pellGLUnit, pellMat, s₁]⟩,
      ⟨4, by simp [pellSolHom, pellGLUnit, pellMat, s₁]; norm_num⟩,
      ⟨2, by simp [pellSolHom, pellGLUnit, pellMat, s₁]⟩,
      ⟨3, by simp [pellSolHom, pellGLUnit, pellMat, s₁]⟩,
      ⟨3, by simp [pellSolHom, pellGLUnit, pellMat, s₁]⟩,
      ⟨-4, by simp [pellSolHom, pellGLUnit, pellMat, s₁]; norm_num⟩,
      ⟨-2, by simp [pellSolHom, pellGLUnit, pellMat, s₁]⟩,
      ⟨3, by simp [pellSolHom, pellGLUnit, pellMat, s₁]⟩]
  apply le_antisymm
  · rintro _ ⟨g, hg_int, rfl⟩
    choose zMat hzMat using (mem_integralGLSubgroup.mp hg_int).1
    obtain ⟨h11, h12, hn⟩ := g.property
    have hxy : zMat 0 0 ^ 2 - 2 * zMat 1 0 ^ 2 = 1 :=
      by exact_mod_cast (show (zMat 0 0 : ℝ) ^ 2 - 2 * (zMat 1 0 : ℝ) ^ 2 = 1 by
        rw [← hzMat 0 0, ← hzMat 1 0]; exact hn)
    let s : Pell.Solution₁ 2 := Pell.Solution₁.mk (zMat 0 0) (zMat 1 0) hxy
    obtain ⟨k, hk | hk⟩ := pellFund_isFundamental.eq_zpow_or_neg_zpow s
    · have hg_eq : g = pellSolHom s₁ ^ k := by
        rw [← map_zpow, ← hk]; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pellSolHom, pellGLUnit, pellMat, s, ← hzMat, ← h11, h12]
      rw [hg_eq, map_zpow, hs₁_img, pellDoubleSubgroup_def]
      exact Subgroup.zpow_mem_zpowers (pellBoost ^ 2) k
    · have hg_neg : pellTorusHom g = pellTorusHom (pellSolHom (-s)) := by
        rw [pellTorusHom, MonoidHom.coe_mk, OneHom.coe_mk]; congr 2
        have h00 : ((pellSolHom (-s)).val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
            -(g.val : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
          simp [pellSolHom, pellGLUnit, pellMat, s, ← hzMat 0 0]
        have h10 : ((pellSolHom (-s)).val : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
            -(g.val : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
          simp [pellSolHom, pellGLUnit, pellMat, s, ← hzMat 1 0]
        rw [h00, h10]; ring
      rw [hg_neg, show -s = s₁ ^ k by rw [hk, neg_neg], map_zpow, map_zpow, hs₁_img,
        pellDoubleSubgroup_def]
      exact Subgroup.zpow_mem_zpowers (pellBoost ^ 2) k
  · rw [pellDoubleSubgroup_def, Subgroup.zpowers_le]; exact ⟨pellSolHom s₁, hs₁_int, hs₁_img⟩

/-- The full Pell-unit boost subgroup `pellSubgroup = ⟨pellBoost⟩` is Borel--Margulis arithmetic
in $O^+(1, 1)$. -/
theorem isArithmeticLorentzSubgroup_pellSubgroup :
    IsArithmeticLorentzSubgroup pellSubgroup := by
  have hle : pellDoubleSubgroup ≤ pellSubgroup := by
    rw [pellDoubleSubgroup_def, pellSubgroup_def, Subgroup.zpowers_le]
    exact pow_mem (Subgroup.mem_zpowers pellBoost) 2
  have hidx : pellDoubleSubgroup.relIndex pellSubgroup ≠ 0 := by
    rw [relIndex_pellDoubleSubgroup]; exact two_ne_zero
  exact (IsArithmeticLorentzSubgroup.of_finiteIndex_le hle hidx).mp
    isArithmeticLorentzSubgroup_pellDoubleSubgroup

/-- The geodesic Lorentz boost in dimension $1$ of translation length $\log 2$, whose multiplier
$2 \in \mathbb{Q}^\times$ is not an algebraic unit. -/
def logTwoBoost : OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ)) :=
  lorentzBoost (Real.log 2)

theorem logTwoBoost_def :
    logTwoBoost = lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (Real.log 2) := rfl

/-- The discrete cocompact cyclic subgroup $\langle \mathrm{logTwoBoost} \rangle \le O^+(1, 1)$. -/
def logTwoSubgroup : Subgroup (OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ))) :=
  Subgroup.zpowers logTwoBoost

theorem logTwoSubgroup_def : logTwoSubgroup = Subgroup.zpowers logTwoBoost := rfl

/-- Non-vacuity witness: `logTwoSubgroup` is a discrete cocompact subgroup of $O^+(1, 1)$ that is
**not** Borel--Margulis arithmetic, because every positive power of `logTwoBoost` has non-integral
rational operator trace $2^k + 2^{-k} \notin \mathbb{Z}$. -/
theorem not_isArithmeticLorentzSubgroup_logTwoSubgroup :
    ¬ IsArithmeticLorentzSubgroup logTwoSubgroup := by
  intro harith
  obtain ⟨k, hk_pos, hint⟩ :=
    harith.exists_pow_isIntegral_trace (Subgroup.mem_zpowers logTwoBoost)
  have htr : LinearMap.trace ℝ (ℝ × DimOneV) ((logTwoBoost ^ k).toCLM).toLinearMap =
      (((2 ^ k : ℕ) : ℚ) + ((2 ^ k : ℕ) : ℚ)⁻¹ : ℚ) := by
    rw [logTwoBoost_def, lorentzBoost_pow, trace_lorentzBoost_dimOne, Real.cosh_eq,
      show (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) by rw [Real.log_pow],
      Real.exp_neg, Real.exp_log (by positivity)]
    push_cast; ring
  rw [htr, isIntegral_ratCast_iff] at hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [eq_intCast] at hz
  have h2k_ne : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
  have hclear : (z : ℚ) * (2 ^ k : ℕ) = (2 ^ k : ℕ) ^ 2 + 1 := by
    calc (z : ℚ) * (2 ^ k : ℕ)
        = (((2 ^ k : ℕ) : ℚ) + ((2 ^ k : ℕ) : ℚ)⁻¹) * (2 ^ k : ℕ) := by rw [← hz]
      _ = (2 ^ k : ℕ) ^ 2 + 1 := by field_simp [h2k_ne]
  have hz_int : z * (2 : ℤ) ^ k = (2 : ℤ) ^ (2 * k) + 1 := by
    have hq : ((z * (2 : ℤ) ^ k : ℤ) : ℚ) = (((2 : ℤ) ^ (2 * k) + 1 : ℤ) : ℚ) := by
      push_cast; rw [pow_mul']; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hclear
    exact_mod_cast hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have heven := congrArg (· % 2) hz_int
  rw [pow_succ, ← mul_assoc, Int.mul_emod_left,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, Int.add_emod,
    Int.mul_emod_left] at heven
  norm_num at heven

end TauCeti
end
