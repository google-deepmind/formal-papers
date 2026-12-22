module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import PaperLib.Algebra.MvPolynomial.CommutingEval
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Garsia–Haiman Modules, Bivariate Determinants, and Harmonic Duality

This module develops the foundational algebra and representation theory of Garsia–Haiman modules
and bivariate harmonic derivative spaces over `ℚ` under standard Lean axioms:

1. **Bivariate diagonal actions, differential operators, and bidegrees (`MvPolynomial`)**:
   diagonal $\mathfrak{S}_n$-action `MvPolynomial.bivarDiagRename`, constant-coefficient
   differential operator homomorphism `MvPolynomial.diffOpAlgHom` with degree/bidegree bounds and
   renaming equivariance, and bivariate weights/degrees `MvPolynomial.bivarWeight`,
   `MvPolynomial.bidegX`, `MvPolynomial.bidegY`.
2. **General biexponent and Young-diagram Garsia–Haiman modules (`MvPolynomial`, `YoungDiagram`)**:
   `MvPolynomial.biexponentDelta`, `MvPolynomial.biexponentIdeal`, `MvPolynomial.biexponentHarmonic`
   (nonvanishing, sign alternation, cell-ordering invariance, bidegree homogeneity, finite
   dimensionality) and Young-diagram specializations `YoungDiagram.garsiaHaimanCellEquiv`,
   `YoungDiagram.garsiaHaimanBidegX`, `YoungDiagram.garsiaHaimanBidegY`,
   `YoungDiagram.garsiaHaimanDelta`, `YoungDiagram.garsiaHaimanIdeal`,
   `YoungDiagram.GarsiaHaimanModule`, `YoungDiagram.garsiaHaimanHarmonic`,
   `YoungDiagram.garsiaHaimanModuleHarmonicEquiv`, `YoungDiagram.garsiaHaimanRep`,
   `YoungDiagram.garsiaHaimanBidegree`, and `YoungDiagram.garsiaHaimanBidegreeRep`.
3. **Base cases and sharpness of the Young-diagram hypothesis (`YoungDiagram`)**:
   `YoungDiagram.finrank_garsiaHaimanModule_bot`,
   `YoungDiagram.finrank_garsiaHaimanModule_of_card_eq_one`, and the $4$-dimensional non-lower-set
   counterexample `YoungDiagram.finrank_biexponentHarmonic_nonLowerSet_ne_factorial`.

## Main declarations

- `MvPolynomial.bivarDiagRename`, `MvPolynomial.diffOpAlgHom`, `MvPolynomial.bivarWeight`,
  `MvPolynomial.bidegX`, `MvPolynomial.bidegY`, `MvPolynomial.biexponentDelta`,
  `MvPolynomial.biexponentIdeal`, `MvPolynomial.biexponentHarmonic`
- `YoungDiagram.garsiaHaimanCellEquiv`, `YoungDiagram.garsiaHaimanBidegX`,
  `YoungDiagram.garsiaHaimanBidegY`, `YoungDiagram.garsiaHaimanDelta`,
  `YoungDiagram.garsiaHaimanIdeal`, `YoungDiagram.GarsiaHaimanModule`,
  `YoungDiagram.garsiaHaimanHarmonic`, `YoungDiagram.garsiaHaimanModuleHarmonicEquiv`,
  `YoungDiagram.garsiaHaimanRep`, `YoungDiagram.garsiaHaimanBidegree`,
  `YoungDiagram.garsiaHaimanBidegreeRep`
- `YoungDiagram.finrank_garsiaHaimanModule_bot`,
  `YoungDiagram.finrank_garsiaHaimanModule_of_card_eq_one`,
  `YoungDiagram.finrank_biexponentHarmonic_nonLowerSet_ne_factorial`

## References

* Sam Armon, *A proof of the $\frac{n!}{2}$ conjecture for hook shapes*, arXiv:2203.15146 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Bivariate diagonal permutation action -/

section BivarDiagRename

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Diagonal $\mathfrak{S}_n$-action on `MvPolynomial (Fin n ⊕ Fin n) R`, permuting both left ($X$)
and right ($Y$) coordinates simultaneously by `σ`. -/
noncomputable def bivarDiagRename (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n ⊕ Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
  MvPolynomial.rename (Equiv.sumCongr σ σ)

/-- Definitional expansion of `MvPolynomial.bivarDiagRename`. -/
theorem bivarDiagRename_def (σ : Equiv.Perm (Fin n)) :
    bivarDiagRename (R := R) σ = MvPolynomial.rename (Equiv.sumCongr σ σ) := by rfl

/-- Pointwise expansion of `MvPolynomial.bivarDiagRename` via `MvPolynomial.rename`. -/
theorem bivarDiagRename_apply (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    bivarDiagRename σ f = MvPolynomial.rename (Equiv.sumCongr σ σ) f := by rfl

/-- The identity permutation acts trivially as an `R`-algebra homomorphism. -/
@[simp, grind =] theorem bivarDiagRename_one :
    bivarDiagRename (1 : Equiv.Perm (Fin n)) = AlgHom.id R (MvPolynomial (Fin n ⊕ Fin n) R) := by
  ext x; cases x <;> simp [bivarDiagRename_def]

/-- Evaluating `bivarDiagRename 1` on a bivariate polynomial is the identity. -/
@[grind =] theorem bivarDiagRename_one_apply (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    bivarDiagRename (1 : Equiv.Perm (Fin n)) f = f := by simp

/-- Diagonal renaming respects group multiplication in `Equiv.Perm (Fin n)`. -/
theorem bivarDiagRename_mul (σ τ : Equiv.Perm (Fin n)) :
    bivarDiagRename (R := R) (σ * τ) = (bivarDiagRename σ).comp (bivarDiagRename τ) := by
  ext x; cases x <;> simp [bivarDiagRename_def]

/-- Pointwise composition law for `MvPolynomial.bivarDiagRename`. -/
@[simp, grind =] theorem bivarDiagRename_mul_apply (σ τ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    bivarDiagRename (σ * τ) f = bivarDiagRename σ (bivarDiagRename τ f) := by
  rw [bivarDiagRename_mul, AlgHom.comp_apply]

/-- Action of `bivarDiagRename σ` on a left coordinate generator `X (.inl i)`. -/
@[simp, grind =] theorem bivarDiagRename_X_inl (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    bivarDiagRename σ (X (.inl i) : MvPolynomial (Fin n ⊕ Fin n) R) = X (.inl (σ i)) := by
  simp [bivarDiagRename_def]

/-- Action of `bivarDiagRename σ` on a right coordinate generator `X (.inr i)`. -/
@[simp, grind =] theorem bivarDiagRename_X_inr (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    bivarDiagRename σ (X (.inr i) : MvPolynomial (Fin n ⊕ Fin n) R) = X (.inr (σ i)) := by
  simp [bivarDiagRename_def]

/-- Action of `bivarDiagRename σ` on scalar constants `C c`. -/
@[grind =] theorem bivarDiagRename_C (σ : Equiv.Perm (Fin n)) (c : R) :
    bivarDiagRename σ (C c : MvPolynomial (Fin n ⊕ Fin n) R) = C c := by
  simp [bivarDiagRename_def]

/-- Left inverse cancellation for `bivarDiagRename σ⁻¹` and `bivarDiagRename σ`. -/
@[simp, grind =] theorem bivarDiagRename_inv_apply (σ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n ⊕ Fin n) R) : bivarDiagRename σ⁻¹ (bivarDiagRename σ f) = f := by
  rw [← bivarDiagRename_mul_apply, inv_mul_cancel, bivarDiagRename_one_apply]

/-- Right inverse cancellation for `bivarDiagRename σ` and `bivarDiagRename σ⁻¹`. -/
@[simp, grind =] theorem bivarDiagRename_apply_inv (σ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n ⊕ Fin n) R) : bivarDiagRename σ (bivarDiagRename σ⁻¹ f) = f := by
  rw [← bivarDiagRename_mul_apply, mul_inv_cancel, bivarDiagRename_one_apply]

end BivarDiagRename

/-! ### 2. Constant-coefficient differential operators -/

section DiffOpAlgHom

variable {σ R : Type*} [CommSemiring R]

/-- Constant-coefficient differential operator `R`-algebra homomorphism `P ↦ P(∂)` on
`MvPolynomial σ R`, sending `X v` to `(MvPolynomial.pderiv v).toLinearMap`. -/
noncomputable def diffOpAlgHom : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  aevalOfCommute (f := fun v : σ ↦ (MvPolynomial.pderiv v).toLinearMap)
    (fun i j ↦ LinearMap.ext (MvPolynomial.pderiv_comm i j))

/-- `diffOpAlgHom` sends `X v` to `(MvPolynomial.pderiv v).toLinearMap`. -/
@[simp, grind =] theorem diffOpAlgHom_X (v : σ) :
    diffOpAlgHom (X v : MvPolynomial σ R) = (MvPolynomial.pderiv v).toLinearMap :=
  aevalOfCommute_X _ v

/-- Pointwise evaluation of `diffOpAlgHom (X v)` as formal partial differentiation `pderiv v`. -/
@[grind =] theorem diffOpAlgHom_X_apply (v : σ) (g : MvPolynomial σ R) :
    diffOpAlgHom (X v : MvPolynomial σ R) g = MvPolynomial.pderiv v g := by rw [diffOpAlgHom_X]; rfl

/-- `diffOpAlgHom` sends scalar constants `C c` to `algebraMap R _ c`. -/
@[grind =] theorem diffOpAlgHom_C (c : R) :
    diffOpAlgHom (C c : MvPolynomial σ R) = algebraMap R (Module.End R (MvPolynomial σ R)) c :=
  aevalOfCommute_C _ c

/-- Pointwise evaluation of `diffOpAlgHom (C c)` as scalar multiplication `c • g`. -/
@[grind =] theorem diffOpAlgHom_C_apply (c : R) (g : MvPolynomial σ R) :
    diffOpAlgHom (C c : MvPolynomial σ R) g = c • g := by
  rw [diffOpAlgHom_C, Module.algebraMap_end_apply]

/-- Pointwise evaluation of `diffOpAlgHom 1` is the identity. -/
@[grind =] theorem diffOpAlgHom_one_apply (g : MvPolynomial σ R) :
    diffOpAlgHom (1 : MvPolynomial σ R) g = g := by rw [map_one, one_apply_eq_self]

/-- Pointwise evaluation of `diffOpAlgHom (f₁ * f₂)` as iterated operator application. -/
theorem diffOpAlgHom_mul_apply (f₁ f₂ g : MvPolynomial σ R) :
    diffOpAlgHom (f₁ * f₂) g = diffOpAlgHom f₁ (diffOpAlgHom f₂ g) := by
  rw [map_mul, mul_apply_eq_comp]

/-- Constant-coefficient differential operators commute on `MvPolynomial σ R`. -/
theorem diffOpAlgHom_comm (f₁ f₂ g : MvPolynomial σ R) :
    diffOpAlgHom f₁ (diffOpAlgHom f₂ g) = diffOpAlgHom f₂ (diffOpAlgHom f₁ g) := by
  rw [← diffOpAlgHom_mul_apply, mul_comm, diffOpAlgHom_mul_apply]

/-- A pure coordinate power `X v ^ k` acts via the `k`-fold iterate of `pderiv v`. -/
@[grind =] theorem diffOpAlgHom_X_pow_apply (v : σ) (k : ℕ) (g : MvPolynomial σ R) :
    diffOpAlgHom (X v ^ k : MvPolynomial σ R) g = (MvPolynomial.pderiv v)^[k] g := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', diffOpAlgHom_mul_apply, ih, diffOpAlgHom_X_apply, Function.iterate_succ_apply']

/-- Equivariance of `diffOpAlgHom` under any injective variable renaming `e : σ → τ`. -/
theorem rename_diffOpAlgHom {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (f g : MvPolynomial σ R) :
    rename e (diffOpAlgHom f g) = diffOpAlgHom (rename e f) (rename e g) := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul (rename e), rename_X, diffOpAlgHom_mul_apply, diffOpAlgHom_X_apply,
      diffOpAlgHom_mul_apply, diffOpAlgHom_X_apply, pderiv_rename he, hp]

/-- Equivariance of `diffOpAlgHom` under any variable permutation `e : Equiv.Perm σ`. -/
theorem rename_perm_diffOpAlgHom (e : Equiv.Perm σ) (f g : MvPolynomial σ R) :
    rename e (diffOpAlgHom f g) = diffOpAlgHom (rename e f) (rename e g) :=
  rename_diffOpAlgHom e.injective f g

/-- Equivariance of `diffOpAlgHom` under the diagonal $\mathfrak{S}_n$-action `bivarDiagRename`. -/
theorem bivarDiagRename_diffOpAlgHom {n : ℕ} (π : Equiv.Perm (Fin n))
    (f g : MvPolynomial (Fin n ⊕ Fin n) R) :
    bivarDiagRename π (diffOpAlgHom f g) =
      diffOpAlgHom (bivarDiagRename π f) (bivarDiagRename π g) :=
  rename_diffOpAlgHom (Equiv.sumCongr π π).injective f g

/-- Applying any constant-coefficient differential operator never increases `totalDegree`. -/
theorem totalDegree_diffOpAlgHom_le (f g : MvPolynomial σ R) :
    (diffOpAlgHom f g).totalDegree ≤ g.totalDegree := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C a => rw [diffOpAlgHom_C_apply]; exact totalDegree_smul_le a g
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    exact (totalDegree_add _ _).trans (max_le (hp g) (hq g))
  | mul_X p v hp =>
    rw [diffOpAlgHom_mul_apply, diffOpAlgHom_X_apply]
    exact (hp (pderiv v g)).trans ((totalDegree_pderiv_le v g).trans (Nat.sub_le _ _))

private lemma eq_zero_of_finsupp_degree_eq_zero {α : Type*} {m : α →₀ ℕ} (hm : m.degree = 0) :
    m = 0 := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hm
  ext x; by_cases hx : x ∈ m.support
  · simpa using hm x hx
  · exact Finsupp.notMem_support_iff.mp hx

private lemma totalDegree_diffOpAlgHom_monomial_and_eq_zero :
    ∀ (d : ℕ) (m : σ →₀ ℕ), m.degree = d → ∀ (c : R) (g : MvPolynomial σ R),
      (diffOpAlgHom (monomial m c) g).totalDegree ≤ g.totalDegree - d ∧
        (g.totalDegree < d → diffOpAlgHom (monomial m c) g = 0) := by
  intro d; induction d with
  | zero =>
    intro m hm c g
    have hm0 := eq_zero_of_finsupp_degree_eq_zero hm; subst hm0
    rw [monomial_zero', diffOpAlgHom_C_apply, Nat.sub_zero]
    exact ⟨totalDegree_smul_le c g, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro m hm c g; classical
    have hmne : m ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hm; exact Nat.succ_ne_zero d hm.symm
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hmne
    have hmv : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    let m' : σ →₀ ℕ := m - Finsupp.single v 1
    have hm_eq : m = m' + Finsupp.single v 1 := by
      ext u; by_cases huv : u = v
      · subst huv; simp [m']; omega
      · simp [m', huv]
    have hm'_deg : m'.degree = d := by
      have hdeg := congrArg Finsupp.degree hm_eq
      rw [map_add, Finsupp.degree_single] at hdeg; omega
    have hmon : monomial m c = monomial m' c * X v := by
      rw [X, monomial_mul_monomial, mul_one, hm_eq]
    rw [hmon, diffOpAlgHom_mul_apply, diffOpAlgHom_X_apply]
    obtain ⟨hle, hzero⟩ := ih m' hm'_deg c (pderiv v g)
    have hpd := totalDegree_pderiv_le v g
    refine ⟨by omega, fun hlt ↦ ?_⟩
    rcases Nat.eq_zero_or_pos g.totalDegree with hg0 | hgpos
    · have hp0 : pderiv v g = 0 := by
        refine pderiv_eq_zero_of_notMem_vars fun hv' ↦ ?_
        have h1 := Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hv')
        have h2 := degreeOf_le_totalDegree g v; omega
      rw [hp0, map_zero]
    · exact hzero (by omega)

/-- A monomial operator `monomial m c` lowers `totalDegree` by at least `m.degree`. -/
theorem totalDegree_diffOpAlgHom_monomial_le (m : σ →₀ ℕ) (c : R) (g : MvPolynomial σ R) :
    (diffOpAlgHom (monomial m c) g).totalDegree ≤ g.totalDegree - m.degree :=
  (totalDegree_diffOpAlgHom_monomial_and_eq_zero m.degree m rfl c g).1

/-- A monomial operator `monomial m c` annihilates `g` whenever `g.totalDegree < m.degree`. -/
theorem diffOpAlgHom_monomial_eq_zero_of_totalDegree_lt {m : σ →₀ ℕ} (c : R)
    {g : MvPolynomial σ R} (hg : g.totalDegree < m.degree) :
    diffOpAlgHom (monomial m c) g = 0 :=
  (totalDegree_diffOpAlgHom_monomial_and_eq_zero m.degree m rfl c g).2 hg

/-- If every monomial in `f.support` has degree strictly larger than `g.totalDegree`, then
`diffOpAlgHom f g = 0`. -/
theorem diffOpAlgHom_eq_zero_of_totalDegree_lt {f g : MvPolynomial σ R}
    (h : ∀ m ∈ f.support, g.totalDegree < m.degree) :
    diffOpAlgHom f g = 0 := by
  classical
  rw [f.as_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun m hm ↦
    diffOpAlgHom_monomial_eq_zero_of_totalDegree_lt (f.coeff m) (h m hm)

/-- A homogeneous operator `f` of degree `d` lowers `totalDegree` by at least `d`. -/
theorem IsHomogeneous.totalDegree_diffOpAlgHom_le {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) (g : MvPolynomial σ R) :
    (diffOpAlgHom f g).totalDegree ≤ g.totalDegree - d := by
  classical
  rw [f.as_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  have hsum : ∀ (s : Finset (σ →₀ ℕ)), (∀ m ∈ s, m.degree = d) →
      (∑ m ∈ s, diffOpAlgHom (monomial m (f.coeff m)) g).totalDegree ≤ g.totalDegree - d := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      intro hs; rw [Finset.sum_insert has]
      refine (totalDegree_add _ _).trans
        (max_le ?_ (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)))
      exact hs a (Finset.mem_insert_self a s) ▸ totalDegree_diffOpAlgHom_monomial_le a (f.coeff a) g
  exact hsum f.support fun m hm ↦ by
    rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)

/-- A homogeneous operator `f` of degree `d` annihilates `g` when `g.totalDegree < d`. -/
theorem IsHomogeneous.diffOpAlgHom_eq_zero_of_totalDegree_lt {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) {g : MvPolynomial σ R} (hg : g.totalDegree < d) :
    diffOpAlgHom f g = 0 := by
  refine MvPolynomial.diffOpAlgHom_eq_zero_of_totalDegree_lt fun m hm ↦ ?_
  have hmd : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
  exact hmd ▸ hg

end DiffOpAlgHom

/-! ### 3. Bivariate weights, X/Y partial degrees, and bidegree homogeneity -/

section Bidegree

/-- Canonical $(\mathbb{N} \times \mathbb{N})$-bidegree weight on `Fin n ⊕ Fin n`, assigning
`(1, 0)` to left ($X$) variables and `(0, 1)` to right ($Y$) variables. -/
def bivarWeight (n : ℕ) : Fin n ⊕ Fin n → ℕ × ℕ :=
  Sum.elim (fun _ ↦ (1, 0)) (fun _ ↦ (0, 1))

/-- Left ($X$) degree weight on `Fin n ⊕ Fin n`, assigning `1` to `.inl i` and `0` to `.inr i`. -/
def bivarWeightX (n : ℕ) : Fin n ⊕ Fin n → ℕ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

/-- Right ($Y$) degree weight on `Fin n ⊕ Fin n`, assigning `0` to `.inl i` and `1` to `.inr i`. -/
def bivarWeightY (n : ℕ) : Fin n ⊕ Fin n → ℕ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

@[simp, grind =] theorem bivarWeight_inl {n : ℕ} (i : Fin n) :
    bivarWeight n (.inl i) = (1, 0) := by rfl

@[simp, grind =] theorem bivarWeight_inr {n : ℕ} (i : Fin n) :
    bivarWeight n (.inr i) = (0, 1) := by rfl

@[simp, grind =] theorem bivarWeight_comp_sumCongr {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    bivarWeight n ∘ Equiv.sumCongr σ τ = bivarWeight n := by funext x; cases x <;> rfl

/-- Total $X$-degree of `f : MvPolynomial (Fin n ⊕ Fin n) R` (`0` on `0`). -/
noncomputable def bidegX {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n ⊕ Fin n) R) : ℕ := weightedTotalDegree (bivarWeightX n) f

/-- Total $Y$-degree of `f : MvPolynomial (Fin n ⊕ Fin n) R` (`0` on `0`). -/
noncomputable def bidegY {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n ⊕ Fin n) R) : ℕ := weightedTotalDegree (bivarWeightY n) f

/-- Definitional expansion of `MvPolynomial.bidegX`. -/
theorem bidegX_def {n : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    bidegX f = weightedTotalDegree (bivarWeightX n) f := by rfl

/-- Definitional expansion of `MvPolynomial.bidegY`. -/
theorem bidegY_def {n : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    bidegY f = weightedTotalDegree (bivarWeightY n) f := by rfl

@[simp, grind =] theorem bidegX_zero {n : ℕ} {R : Type*} [CommSemiring R] :
    bidegX (0 : MvPolynomial (Fin n ⊕ Fin n) R) = 0 := weightedTotalDegree_zero (bivarWeightX n)

@[simp, grind =] theorem bidegY_zero {n : ℕ} {R : Type*} [CommSemiring R] :
    bidegY (0 : MvPolynomial (Fin n ⊕ Fin n) R) = 0 := weightedTotalDegree_zero (bivarWeightY n)

/-- Decomposition of `Finsupp.weight (bivarWeight n)` into its left and right partial weights. -/
theorem weight_bivarWeight_eq {n : ℕ} (e : Fin n ⊕ Fin n →₀ ℕ) :
    Finsupp.weight (bivarWeight n) e =
      (Finsupp.weight (bivarWeightX n) e, Finsupp.weight (bivarWeightY n) e) := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  ext <;> simp [bivarWeight, bivarWeightX, bivarWeightY, Prod.fst_sum, Prod.snd_sum]

/-- Sum of the $X$- and $Y$-weights of an exponent vector equals `e.degree`. -/
theorem weight_bivarWeight_fst_add_snd {n : ℕ} (e : Fin n ⊕ Fin n →₀ ℕ) :
    (Finsupp.weight (bivarWeight n) e).1 + (Finsupp.weight (bivarWeight n) e).2 = e.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type,
    Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp [bivarWeight, Prod.fst_sum, Prod.snd_sum]

private lemma bideg_pderiv_le {n : ℕ} {R : Type*} [CommSemiring R] (w : Fin n ⊕ Fin n → ℕ)
    (v : Fin n ⊕ Fin n) (g : MvPolynomial (Fin n ⊕ Fin n) R) :
    weightedTotalDegree w (pderiv v g) ≤ weightedTotalDegree w g := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hle := le_weightedTotalDegree w (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [map_add] at hle; exact (Nat.le_add_right _ _).trans hle

private lemma weightedTotalDegree_diffOpAlgHom_le {n : ℕ} {R : Type*} [CommSemiring R]
    (w : Fin n ⊕ Fin n → ℕ) (f g : MvPolynomial (Fin n ⊕ Fin n) R) :
    weightedTotalDegree w (diffOpAlgHom f g) ≤ weightedTotalDegree w g := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C a =>
    classical
    refine Finset.sup_le fun m hm ↦ ?_
    rw [diffOpAlgHom_C_apply, mem_support_iff, AddMonoidAlgebra.coeff_smul_apply] at hm
    exact le_weightedTotalDegree w (mem_support_iff.mpr (right_ne_zero_of_mul hm))
  | add p q hp hq =>
    classical
    refine Finset.sup_le fun m hm ↦ ?_
    rw [map_add, LinearMap.add_apply] at hm
    rcases Finset.mem_union.mp (support_add hm) with hmp | hmq
    · exact (le_weightedTotalDegree w hmp).trans (hp g)
    · exact (le_weightedTotalDegree w hmq).trans (hq g)
  | mul_X p v hp =>
    rw [diffOpAlgHom_mul_apply, diffOpAlgHom_X_apply]
    exact (hp (pderiv v g)).trans (bideg_pderiv_le w v g)

/-- Applying any constant-coefficient differential operator never increases `bidegX`. -/
theorem bidegX_diffOpAlgHom_le {n : ℕ} {R : Type*} [CommSemiring R]
    (f g : MvPolynomial (Fin n ⊕ Fin n) R) : bidegX (diffOpAlgHom f g) ≤ bidegX g :=
  weightedTotalDegree_diffOpAlgHom_le (bivarWeightX n) f g

/-- Applying any constant-coefficient differential operator never increases `bidegY`. -/
theorem bidegY_diffOpAlgHom_le {n : ℕ} {R : Type*} [CommSemiring R]
    (f g : MvPolynomial (Fin n ⊕ Fin n) R) : bidegY (diffOpAlgHom f g) ≤ bidegY g :=
  weightedTotalDegree_diffOpAlgHom_le (bivarWeightY n) f g

private lemma pderiv_inl_bivarWeight {n : ℕ} {R : Type*} [CommSemiring R]
    {g : MvPolynomial (Fin n ⊕ Fin n) R} {bx by_ : ℕ}
    (hg : IsWeightedHomogeneous (bivarWeight n) g (bx, by_)) (k : Fin n) :
    IsWeightedHomogeneous (bivarWeight n) (pderiv (.inl k) g) (bx - 1, by_) ∧
      (bx = 0 → pderiv (.inl k) g = 0) := by
  refine ⟨fun m hm ↦ ?_, fun hbx ↦ ?_⟩
  · have hgm := hg (left_ne_zero_of_mul (by rwa [coeff_pderiv] at hm))
    rw [map_add, Finsupp.weight_single, one_smul, bivarWeight_inl] at hgm
    have h1 := congrArg Prod.fst hgm; have h2 := congrArg Prod.snd hgm
    dsimp at h1 h2; ext <;> omega
  · subst hbx; ext m; simp only [AddMonoidAlgebra.coeff_zero, coeff_pderiv]
    by_contra hne
    have hgm := hg (left_ne_zero_of_mul hne)
    rw [map_add, Finsupp.weight_single, one_smul, bivarWeight_inl] at hgm
    have h1 := congrArg Prod.fst hgm; dsimp at h1; omega

private lemma pderiv_inr_bivarWeight {n : ℕ} {R : Type*} [CommSemiring R]
    {g : MvPolynomial (Fin n ⊕ Fin n) R} {bx by_ : ℕ}
    (hg : IsWeightedHomogeneous (bivarWeight n) g (bx, by_)) (k : Fin n) :
    IsWeightedHomogeneous (bivarWeight n) (pderiv (.inr k) g) (bx, by_ - 1) ∧
      (by_ = 0 → pderiv (.inr k) g = 0) := by
  refine ⟨fun m hm ↦ ?_, fun hby ↦ ?_⟩
  · have hgm := hg (left_ne_zero_of_mul (by rwa [coeff_pderiv] at hm))
    rw [map_add, Finsupp.weight_single, one_smul, bivarWeight_inr] at hgm
    have h1 := congrArg Prod.fst hgm; have h2 := congrArg Prod.snd hgm
    dsimp at h1 h2; ext <;> omega
  · subst hby; ext m; simp only [AddMonoidAlgebra.coeff_zero, coeff_pderiv]
    by_contra hne
    have hgm := hg (left_ne_zero_of_mul hne)
    rw [map_add, Finsupp.weight_single, one_smul, bivarWeight_inr] at hgm
    have h2 := congrArg Prod.snd hgm; dsimp at h2; omega

private lemma diffOpAlgHom_monomial_bivarWeight {n : ℕ} {R : Type*} [CommSemiring R] :
    ∀ (d : ℕ) (m : Fin n ⊕ Fin n →₀ ℕ), m.degree = d →
      ∀ (c : R) {g : MvPolynomial (Fin n ⊕ Fin n) R} {bx by_ : ℕ},
        IsWeightedHomogeneous (bivarWeight n) g (bx, by_) →
        let ij := Finsupp.weight (bivarWeight n) m
        IsWeightedHomogeneous (bivarWeight n) (diffOpAlgHom (monomial m c) g)
            (bx - ij.1, by_ - ij.2) ∧
          ((bx < ij.1 ∨ by_ < ij.2) → diffOpAlgHom (monomial m c) g = 0) := by
  intro d; induction d with
  | zero =>
    intro m hm c g bx by_ hg
    have hm0 := eq_zero_of_finsupp_degree_eq_zero hm; subst hm0
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Nat.sub_zero, monomial_zero',
      diffOpAlgHom_C_apply, ← C_mul']
    exact ⟨hg.C_mul c, fun h ↦ by rcases h with h | h <;> exact absurd h (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro m hm c g bx by_ hg; classical
    have hmne : m ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hm; exact Nat.succ_ne_zero d hm.symm
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hmne
    have hmv : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    let m' : Fin n ⊕ Fin n →₀ ℕ := m - Finsupp.single v 1
    have hm_eq : m = m' + Finsupp.single v 1 := by
      ext u; by_cases huv : u = v
      · subst huv; simp [m']; omega
      · simp [m', huv]
    have hm'_deg : m'.degree = d := by
      have hdeg := congrArg Finsupp.degree hm_eq
      rw [map_add, Finsupp.degree_single] at hdeg; omega
    have hmon : monomial m c = monomial m' c * X v := by
      rw [X, monomial_mul_monomial, mul_one, hm_eq]
    have hw_eq : Finsupp.weight (bivarWeight n) m =
        Finsupp.weight (bivarWeight n) m' + bivarWeight n v := by
      rw [hm_eq, map_add, Finsupp.weight_single, one_smul]
    rw [hmon, diffOpAlgHom_mul_apply, diffOpAlgHom_X_apply]
    cases v with
    | inl k =>
      obtain ⟨hwh, hzero0⟩ := pderiv_inl_bivarWeight hg k
      obtain ⟨ih_wh, ih_zero⟩ := ih m' hm'_deg c hwh
      have hfst : (Finsupp.weight (bivarWeight n) m).1 =
          (Finsupp.weight (bivarWeight n) m').1 + 1 := by rw [hw_eq]; rfl
      have hsnd : (Finsupp.weight (bivarWeight n) m).2 =
          (Finsupp.weight (bivarWeight n) m').2 := by rw [hw_eq]; simp
      refine ⟨?_, fun hlt ↦ ?_⟩
      · have hpair : (bx - 1 - (Finsupp.weight (bivarWeight n) m').1,
            by_ - (Finsupp.weight (bivarWeight n) m').2) =
            (bx - (Finsupp.weight (bivarWeight n) m).1,
            by_ - (Finsupp.weight (bivarWeight n) m).2) := Prod.ext (by omega) (by omega)
        rwa [← hpair]
      · rcases Nat.eq_zero_or_pos bx with rfl | hbx
        · rw [hzero0 rfl, map_zero]
        · exact ih_zero (by omega)
    | inr k =>
      obtain ⟨hwh, hzero0⟩ := pderiv_inr_bivarWeight hg k
      obtain ⟨ih_wh, ih_zero⟩ := ih m' hm'_deg c hwh
      have hfst : (Finsupp.weight (bivarWeight n) m).1 =
          (Finsupp.weight (bivarWeight n) m').1 := by rw [hw_eq]; simp
      have hsnd : (Finsupp.weight (bivarWeight n) m).2 =
          (Finsupp.weight (bivarWeight n) m').2 + 1 := by rw [hw_eq]; rfl
      refine ⟨?_, fun hlt ↦ ?_⟩
      · have hpair : (bx - (Finsupp.weight (bivarWeight n) m').1,
            by_ - 1 - (Finsupp.weight (bivarWeight n) m').2) =
            (bx - (Finsupp.weight (bivarWeight n) m).1,
            by_ - (Finsupp.weight (bivarWeight n) m).2) := Prod.ext (by omega) (by omega)
        rwa [← hpair]
      · rcases Nat.eq_zero_or_pos by_ with rfl | hby
        · rw [hzero0 rfl, map_zero]
        · exact ih_zero (by omega)

/-- If `f` is bihomogeneous of bidegree `(i, j)` and `g` of `(bx, by_)`, then `diffOpAlgHom f g`
is bihomogeneous of complementary bidegree `(bx - i, by_ - j)`. -/
theorem IsWeightedHomogeneous.diffOpAlgHom_bivarWeight {n : ℕ} {R : Type*} [CommSemiring R]
    {f g : MvPolynomial (Fin n ⊕ Fin n) R} {i j bx by_ : ℕ}
    (hf : IsWeightedHomogeneous (bivarWeight n) f (i, j))
    (hg : IsWeightedHomogeneous (bivarWeight n) g (bx, by_)) :
    IsWeightedHomogeneous (bivarWeight n) (diffOpAlgHom f g) (bx - i, by_ - j) := by
  classical
  rw [f.as_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have h := (diffOpAlgHom_monomial_bivarWeight m.degree m rfl (f.coeff m) hg).1
  rwa [hf (mem_support_iff.mp hm)] at h

/-- If `f` is bihomogeneous of bidegree `(i, j)` and `g` of `(bx, by_)` with `bx < i ∨ by_ < j`,
then `diffOpAlgHom f g = 0`. -/
theorem IsWeightedHomogeneous.diffOpAlgHom_eq_zero_of_bivarWeight_lt {n : ℕ} {R : Type*}
    [CommSemiring R] {f g : MvPolynomial (Fin n ⊕ Fin n) R} {i j bx by_ : ℕ}
    (hf : IsWeightedHomogeneous (bivarWeight n) f (i, j))
    (hg : IsWeightedHomogeneous (bivarWeight n) g (bx, by_)) (hlt : bx < i ∨ by_ < j) :
    diffOpAlgHom f g = 0 := by
  classical
  rw [f.as_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  apply (diffOpAlgHom_monomial_bivarWeight m.degree m rfl (f.coeff m) hg).2
  rwa [hf (mem_support_iff.mp hm)]

/-- Diagonal variable renaming preserves bidegree homogeneity `(i, j)`. -/
theorem IsWeightedHomogeneous.bivarDiagRename {n : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin n ⊕ Fin n) R} {p : ℕ × ℕ}
    (hf : IsWeightedHomogeneous (bivarWeight n) f p) (σ : Equiv.Perm (Fin n)) :
    IsWeightedHomogeneous (bivarWeight n) (MvPolynomial.bivarDiagRename σ f) p := by
  classical
  rw [f.as_sum, map_sum]; refine IsWeightedHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [bivarDiagRename_apply, rename_monomial]
  refine isWeightedHomogeneous_monomial (bivarWeight n) _ _ ?_
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (Equiv.sumCongr σ σ).injective]
  change Finsupp.weight (bivarWeight n ∘ Equiv.sumCongr σ σ) m = p
  rw [bivarWeight_comp_sumCongr]; exact hf (mem_support_iff.mp hm)

end Bidegree

/-! ### 4. General biexponent determinants, annihilator ideals, and harmonic spaces -/

section Biexponent

/-- Bivariate determinant polynomial $\Delta_c = \det(x_i^{r_j} y_i^{c_j})_{i, j}$ over `ℚ`
associated to an $n$-tuple of biexponent pairs `cells : Fin n → ℕ × ℕ`. -/
noncomputable def biexponentDelta {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (Matrix.of fun i j : Fin n ↦
    X (.inl i) ^ (cells j).1 * X (.inr i) ^ (cells j).2).det

/-- Definitional expansion of `MvPolynomial.biexponentDelta`. -/
theorem biexponentDelta_def {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    biexponentDelta cells =
      (Matrix.of fun i j : Fin n ↦
        X (.inl i) ^ (cells j).1 * X (.inr i) ^ (cells j).2).det := by rfl

private noncomputable def biexponentMonomialExp {n : ℕ} (cells : Fin n → ℕ × ℕ)
    (σ : Equiv.Perm (Fin n)) : Fin n ⊕ Fin n →₀ ℕ :=
  ∑ i : Fin n, (Finsupp.single (.inl (σ i)) (cells i).1 + Finsupp.single (.inr (σ i)) (cells i).2)

private lemma biexponentMonomialExp_inl {n : ℕ} (cells : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin n) : biexponentMonomialExp cells σ (.inl (σ k)) = (cells k).1 := by
  simp [biexponentMonomialExp, Finsupp.single_apply, σ.injective.eq_iff]

private lemma biexponentMonomialExp_inr {n : ℕ} (cells : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin n) : biexponentMonomialExp cells σ (.inr (σ k)) = (cells k).2 := by
  simp [biexponentMonomialExp, Finsupp.single_apply, σ.injective.eq_iff]

private lemma prod_biexponent_eq_monomial {n : ℕ} (cells : Fin n → ℕ × ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (X (.inl (σ i)) ^ (cells i).1 * X (.inr (σ i)) ^ (cells i).2 :
      MvPolynomial (Fin n ⊕ Fin n) ℚ)) = monomial (biexponentMonomialExp cells σ) 1 := by
  have hterm : ∀ i : Fin n,
      (X (.inl (σ i)) ^ (cells i).1 * X (.inr (σ i)) ^ (cells i).2 :
        MvPolynomial (Fin n ⊕ Fin n) ℚ) =
      monomial (Finsupp.single (.inl (σ i)) (cells i).1 +
        Finsupp.single (.inr (σ i)) (cells i).2) 1 := fun i ↦ by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp_rw [hterm, biexponentMonomialExp]
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n ⊕ Fin n →₀ ℕ),
      (∏ i ∈ s, (monomial (f i) 1 : MvPolynomial (Fin n ⊕ Fin n) ℚ)) =
        monomial (∑ i ∈ s, f i) 1 := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, monomial_mul_monomial, one_mul]
  exact hprod Finset.univ _

/-- When the $n$ biexponent pairs `cells` are pairwise distinct, `biexponentDelta cells ≠ 0`. -/
theorem biexponentDelta_ne_zero {n : ℕ} {cells : Fin n → ℕ × ℕ} (h : Function.Injective cells) :
    biexponentDelta cells ≠ 0 := by
  classical
  intro hzero
  have hcoeff : (biexponentDelta cells).coeff (biexponentMonomialExp cells 1) = 1 := by
    rw [biexponentDelta_def, Matrix.det_apply]
    simp_rw [Matrix.of_apply, prod_biexponent_eq_monomial]
    rw [coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp
    · intro σ _ hσ1; rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
      have hne_exp : biexponentMonomialExp cells σ ≠ biexponentMonomialExp cells 1 := fun hmeq ↦
        hσ1 <| Equiv.ext fun k ↦ (h <| Prod.ext
          ((biexponentMonomialExp_inl cells σ k).symm.trans <|
            (DFunLike.congr_fun hmeq (.inl (σ k))).trans (biexponentMonomialExp_inl cells 1 (σ k)))
          ((biexponentMonomialExp_inr cells σ k).symm.trans <|
            (DFunLike.congr_fun hmeq (.inr (σ k))).trans
              (biexponentMonomialExp_inr cells 1 (σ k)))).symm
      rw [ite_eq_right hne_exp.symm, smul_zero]
    · simp
  simp [hzero] at hcoeff

/-- Diagonal $\mathfrak{S}_n$-alternation of `biexponentDelta`: permuting variables by `σ`
multiplies `biexponentDelta cells` by `Equiv.Perm.sign σ`. -/
theorem bivarDiagRename_biexponentDelta {n : ℕ} (cells : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n)) :
    bivarDiagRename σ (biexponentDelta cells) = Equiv.Perm.sign σ • biexponentDelta cells := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
    Matrix.of fun i j ↦ X (.inl i) ^ (cells j).1 * X (.inr i) ^ (cells j).2
  change (bivarDiagRename σ).toRingHom M.det = Equiv.Perm.sign σ • M.det
  rw [RingHom.map_det]
  have hmap : (RingHom.mapMatrix (bivarDiagRename σ).toRingHom) M = M.submatrix σ id := by
    ext i j; simp [M]
  rw [hmap, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- Permuting the biexponent tuple by `τ : Equiv.Perm (Fin n)` multiplies `biexponentDelta cells`
by `Equiv.Perm.sign τ`. -/
theorem biexponentDelta_comp_perm {n : ℕ} (cells : Fin n → ℕ × ℕ) (τ : Equiv.Perm (Fin n)) :
    biexponentDelta (cells ∘ τ) = Equiv.Perm.sign τ • biexponentDelta cells := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
    Matrix.of fun i j ↦ X (.inl i) ^ (cells j).1 * X (.inr i) ^ (cells j).2
  have hsub : biexponentDelta (cells ∘ τ) = (M.submatrix id τ).det := rfl
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Units.smul_def, zsmul_eq_mul]; rfl

/-- `biexponentDelta cells` is bihomogeneous of bidegree `(∑ j, (cells j).1, ∑ j, (cells j).2)`. -/
theorem isWeightedHomogeneous_biexponentDelta {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    IsWeightedHomogeneous (bivarWeight n) (biexponentDelta cells)
      (∑ j : Fin n, (cells j).1, ∑ j : Fin n, (cells j).2) := by
  classical
  rw [biexponentDelta_def, Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  simp_rw [Matrix.of_apply, prod_biexponent_eq_monomial]
  rw [Units.smul_def, zsmul_eq_mul,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) =
      C ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp]
  refine IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_monomial (bivarWeight n) _ _ ?_) _
  rw [biexponentMonomialExp, map_sum]
  have hterm : ∀ i : Fin n,
      Finsupp.weight (bivarWeight n)
        (Finsupp.single (.inl (σ i)) (cells i).1 + Finsupp.single (.inr (σ i)) (cells i).2) =
      cells i := fun i ↦ by
    rw [map_add, Finsupp.weight_single, Finsupp.weight_single, bivarWeight_inl, bivarWeight_inr]
    ext <;> simp
  simp_rw [hterm]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- Linear map `f ↦ diffOpAlgHom f (biexponentDelta cells)` evaluating differential operators on
`biexponentDelta cells`. -/
noncomputable def biexponentDerivMap {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) ℚ →ₗ[ℚ] MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  LinearMap.applyₗ (biexponentDelta cells) ∘ₗ diffOpAlgHom.toLinearMap

@[simp, grind =] theorem biexponentDerivMap_apply {n : ℕ} (cells : Fin n → ℕ × ℕ)
    (f : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    biexponentDerivMap cells f = diffOpAlgHom f (biexponentDelta cells) := by rfl

/-- Annihilator ideal
$\mathfrak{I}_c = \{f \in \mathbb{Q}[X, Y] : f(\partial_X, \partial_Y)\Delta_c = 0\}$
associated to `cells : Fin n → ℕ × ℕ`. -/
noncomputable def biexponentIdeal {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Fin n) ℚ) where
  carrier := {f | diffOpAlgHom f (biexponentDelta cells) = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change diffOpAlgHom (f + g) (biexponentDelta cells) = 0
    rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
  smul_mem' g {f} hf := by
    change diffOpAlgHom (g * f) (biexponentDelta cells) = 0
    rw [diffOpAlgHom_mul_apply, hf, map_zero]

/-- Membership in `MvPolynomial.biexponentIdeal`. -/
@[simp, grind =] theorem mem_biexponentIdeal_iff {n : ℕ} {cells : Fin n → ℕ × ℕ}
    {f : MvPolynomial (Fin n ⊕ Fin n) ℚ} :
    f ∈ biexponentIdeal cells ↔ diffOpAlgHom f (biexponentDelta cells) = 0 := Iff.rfl

/-- Harmonic derivative space
$D_c = \{f(\partial_X, \partial_Y)\Delta_c : f \in \mathbb{Q}[X, Y]\}$
associated to `cells : Fin n → ℕ × ℕ`. -/
noncomputable def biexponentHarmonic {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    Submodule ℚ (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  LinearMap.range (biexponentDerivMap cells)

/-- Membership in `MvPolynomial.biexponentHarmonic`. -/
@[simp, grind =] theorem mem_biexponentHarmonic_iff {n : ℕ} {cells : Fin n → ℕ × ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) ℚ} :
    g ∈ biexponentHarmonic cells ↔ ∃ f, diffOpAlgHom f (biexponentDelta cells) = g := Iff.rfl

private lemma units_int_smul_eq_rat_smul {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : ℤˣ) (x : M) : u • x = ((u : ℤ) : ℚ) • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

private lemma units_int_cast_rat_ne_zero (u : ℤˣ) : ((u : ℤ) : ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero u)

/-- `biexponentIdeal` is invariant under permuting the biexponent tuple `cells`. -/
@[simp, grind =] theorem biexponentIdeal_comp_perm {n : ℕ} (cells : Fin n → ℕ × ℕ)
    (τ : Equiv.Perm (Fin n)) :
    biexponentIdeal (cells ∘ τ) = biexponentIdeal cells := by
  ext f
  rw [mem_biexponentIdeal_iff, mem_biexponentIdeal_iff, biexponentDelta_comp_perm,
    units_int_smul_eq_rat_smul, map_smul, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (units_int_cast_rat_ne_zero _), fun h ↦ Or.inr h⟩

/-- `biexponentHarmonic` is invariant under permuting the biexponent tuple `cells`. -/
@[simp, grind =] theorem biexponentHarmonic_comp_perm {n : ℕ} (cells : Fin n → ℕ × ℕ)
    (τ : Equiv.Perm (Fin n)) :
    biexponentHarmonic (cells ∘ τ) = biexponentHarmonic cells := by
  ext g
  simp only [mem_biexponentHarmonic_iff, biexponentDelta_comp_perm, units_int_smul_eq_rat_smul]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨((Equiv.Perm.sign τ : ℤ) : ℚ) • f, ?_⟩
    rw [map_smul diffOpAlgHom, LinearMap.smul_apply, map_smul (diffOpAlgHom f)]
  · rintro ⟨f, rfl⟩
    refine ⟨((Equiv.Perm.sign τ : ℤ) : ℚ) • f, ?_⟩
    rw [map_smul (diffOpAlgHom _), map_smul diffOpAlgHom, LinearMap.smul_apply,
      ← units_int_smul_eq_rat_smul, ← units_int_smul_eq_rat_smul, smul_smul, Int.units_mul_self,
      one_smul]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- For any biexponent tuple `cells`, `biexponentIdeal cells` is bihomogeneous with respect to
`weightedHomogeneousSubmodule ℚ (bivarWeight n)`. -/
theorem isHomogeneous_biexponentIdeal {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    (biexponentIdeal cells).IsHomogeneous (weightedHomogeneousSubmodule ℚ (bivarWeight n)) := by
  intro p₀ f hf
  suffices weightedHomogeneousComponent (bivarWeight n) p₀ f ∈ biexponentIdeal cells by
    simpa only [← DirectSum.Decomposition.decompose'_eq,
      weightedDecomposition.decompose'_apply] using this
  rw [mem_biexponentIdeal_iff] at hf ⊢
  set bx := ∑ j : Fin n, (cells j).1; set by_ := ∑ j : Fin n, (cells j).2
  have hΔ : IsWeightedHomogeneous (bivarWeight n) (biexponentDelta cells) (bx, by_) :=
    isWeightedHomogeneous_biexponentDelta cells
  have hcomp_wh : ∀ p : ℕ × ℕ, IsWeightedHomogeneous (bivarWeight n)
      (weightedHomogeneousComponent (bivarWeight n) p f) (p.1, p.2) :=
    fun p ↦ weightedHomogeneousComponent_isWeightedHomogeneous p f
  by_cases hlt₀ : bx < p₀.1 ∨ by_ < p₀.2
  · exact (hcomp_wh p₀).diffOpAlgHom_eq_zero_of_bivarWeight_lt hΔ hlt₀
  · push Not at hlt₀; classical
    have hsum : f = ∑ p ∈ Finset.image (Finsupp.weight (bivarWeight n)) f.support,
        weightedHomogeneousComponent (bivarWeight n) p f := by
      conv_lhs => rw [← sum_weightedHomogeneousComponent (bivarWeight n) f]
      rw [finsum_eq_sum_of_support_subset]; intro p hp; rw [Function.mem_support] at hp
      by_contra hnot; exact hp (weightedHomogeneousComponent_eq_zero_of_notMem _ f p hnot)
    by_cases hp₀ : p₀ ∈ Finset.image (Finsupp.weight (bivarWeight n)) f.support
    · have h0 :=
        congrArg (weightedHomogeneousComponent (bivarWeight n) (bx - p₀.1, by_ - p₀.2)) hf
      rw [map_zero] at h0
      conv_lhs at h0 => rw [hsum, map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
      rw [Finset.sum_eq_single p₀] at h0
      · rwa [((hcomp_wh p₀).diffOpAlgHom_bivarWeight hΔ).weightedHomogeneousComponent_same] at h0
      · intro p _ hne; by_cases hlt : bx < p.1 ∨ by_ < p.2
        · rw [(hcomp_wh p).diffOpAlgHom_eq_zero_of_bivarWeight_lt hΔ hlt, map_zero]
        · push Not at hlt
          refine ((hcomp_wh p).diffOpAlgHom_bivarWeight hΔ).weightedHomogeneousComponent_ne _ ?_
          intro heq; apply hne
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; ext <;> omega
      · intro hnot; exact absurd hp₀ hnot
    · rw [weightedHomogeneousComponent_eq_zero_of_notMem _ f p₀ hp₀, map_zero, LinearMap.zero_apply]

/-- Every harmonic derivative space `biexponentHarmonic cells` is finite-dimensional over `ℚ`. -/
instance instModuleFiniteBiexponentHarmonic {n : ℕ} (cells : Fin n → ℕ × ℕ) :
    Module.Finite ℚ (biexponentHarmonic cells) := by
  let D := (biexponentDelta cells).totalDegree
  have hle : biexponentHarmonic cells ≤ restrictTotalDegree (Fin n ⊕ Fin n) ℚ D := fun g hg ↦ by
    obtain ⟨f, rfl⟩ := mem_biexponentHarmonic_iff.mp hg
    rw [mem_restrictTotalDegree]; exact totalDegree_diffOpAlgHom_le f (biexponentDelta cells)
  have hfin : Module.Finite ℚ (restrictTotalDegree (Fin n ⊕ Fin n) ℚ D) := by
    classical
    have hset : {s : Fin n ⊕ Fin n →₀ ℕ | (s.sum fun _ e ↦ e) ≤ D} =
        ↑((Finset.range (D + 1)).biUnion
          ((Finset.univ : Finset (Fin n ⊕ Fin n)).finsuppAntidiag ·)) := by
      ext s; simp [Finset.mem_finsuppAntidiag, Finsupp.sum_fintype]
    have : Finite {s : Fin n ⊕ Fin n →₀ ℕ | (s.sum fun _ e ↦ e) ≤ D} := by rw [hset]; infer_instance
    exact Module.Finite.of_basis (basisRestrictSupport ℚ _)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end Biexponent

end MvPolynomial

namespace YoungDiagram

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-! ### 5. Young-diagram Garsia–Haiman modules, harmonic duality, and bigrading -/

/-- Canonical order-preserving equivalence `Fin μ.card ≃ ↥μ.cells` enumerating the cells of `μ`. -/
noncomputable def garsiaHaimanCellEquiv (μ : YoungDiagram) : Fin μ.card ≃ ↥μ.cells :=
  μ.cells.equivFin.symm

/-- Definitional expansion of `YoungDiagram.garsiaHaimanCellEquiv`. -/
theorem garsiaHaimanCellEquiv_def (μ : YoungDiagram) :
    μ.garsiaHaimanCellEquiv = μ.cells.equivFin.symm := by rfl

/-- Row-exponent bidegree bound $b(\mu) = \sum_{(r, c) \in \mu} r$ of a Young diagram `μ`. -/
def garsiaHaimanBidegX (μ : YoungDiagram) : ℕ := ∑ c ∈ μ.cells, c.1

/-- Column-exponent bidegree bound $b(\mu') = \sum_{(r, c) \in \mu} c$ of a Young diagram `μ`. -/
def garsiaHaimanBidegY (μ : YoungDiagram) : ℕ := ∑ c ∈ μ.cells, c.2

/-- Definitional expansion of `YoungDiagram.garsiaHaimanBidegX`. -/
theorem garsiaHaimanBidegX_def (μ : YoungDiagram) :
    μ.garsiaHaimanBidegX = ∑ c ∈ μ.cells, c.1 := by rfl

/-- Definitional expansion of `YoungDiagram.garsiaHaimanBidegY`. -/
theorem garsiaHaimanBidegY_def (μ : YoungDiagram) : μ.garsiaHaimanBidegY = ∑ c ∈ μ.cells, c.2 := by
  rfl

@[simp, grind =] theorem garsiaHaimanBidegX_bot : (⊥ : YoungDiagram).garsiaHaimanBidegX = 0 := by
  simp [garsiaHaimanBidegX_def]

@[simp, grind =] theorem garsiaHaimanBidegY_bot : (⊥ : YoungDiagram).garsiaHaimanBidegY = 0 := by
  simp [garsiaHaimanBidegY_def]

/-- Column-exponent sum $b(\mu')$ equals the row-exponent sum $b(\mu^t)$ of `μ.transpose`. -/
theorem garsiaHaimanBidegY_eq_transpose (μ : YoungDiagram) :
    μ.garsiaHaimanBidegY = μ.transpose.garsiaHaimanBidegX := by
  rw [garsiaHaimanBidegY_def, garsiaHaimanBidegX_def]
  refine Finset.sum_bij (fun c _ ↦ c.swap) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun c hc ↦ ⟨c.swap, ?_, c.swap_swap⟩) (fun _ _ ↦ rfl)
  · rw [mem_cells, mem_transpose, Prod.swap_swap]; exact (mem_cells c).mp hc
  · simpa using congrArg Prod.swap h
  · rw [mem_cells]; exact mem_transpose.mp ((mem_cells c).mp hc)

@[simp, grind =] theorem garsiaHaimanBidegX_transpose (μ : YoungDiagram) :
    μ.transpose.garsiaHaimanBidegX = μ.garsiaHaimanBidegY := μ.garsiaHaimanBidegY_eq_transpose.symm

@[simp, grind =] theorem garsiaHaimanBidegY_transpose (μ : YoungDiagram) :
    μ.transpose.garsiaHaimanBidegY = μ.garsiaHaimanBidegX := by
  rw [garsiaHaimanBidegY_eq_transpose, transpose_transpose]

/-- Row-length formula $b(\mu) = \sum_{r = 0}^{\mu'_0 - 1} r \mu_r$ for `garsiaHaimanBidegX`. -/
theorem garsiaHaimanBidegX_eq_sum_rowLen (μ : YoungDiagram) :
    μ.garsiaHaimanBidegX = ∑ r ∈ Finset.range (μ.colLen 0), r * μ.rowLen r := by
  rw [garsiaHaimanBidegX_def]
  have hmaps : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) :=
    fun c hc ↦ Finset.mem_range.mpr (lt_colLen_zero_of_mem ((mem_cells c).mp hc))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ c ∈ μ.cells.filter (fun c ↦ c.1 = r), c.1 = ∑ _ ∈ μ.row r, r :=
    Finset.sum_congr rfl fun c hc ↦ (μ.mem_row_iff.mp hc).2
  rw [hconst, Finset.sum_const, smul_eq_mul, ← μ.rowLen_eq_card, mul_comm]

/-- Column-length formula $b(\mu') = \sum_{c = 0}^{\mu_0 - 1} c \mu'_c$ for `garsiaHaimanBidegY`. -/
theorem garsiaHaimanBidegY_eq_sum_colLen (μ : YoungDiagram) :
    μ.garsiaHaimanBidegY = ∑ c ∈ Finset.range (μ.rowLen 0), c * μ.colLen c := by
  rw [garsiaHaimanBidegY_eq_transpose, garsiaHaimanBidegX_eq_sum_rowLen, colLen_transpose]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [rowLen_transpose]

/-- Bivariate Garsia–Haiman determinant polynomial $\Delta_\mu \in \mathbb{Q}[X, Y]$ of `μ`. -/
noncomputable def garsiaHaimanDelta (μ : YoungDiagram) :
    MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ :=
  MvPolynomial.biexponentDelta (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ))

/-- Definitional expansion of `YoungDiagram.garsiaHaimanDelta`. -/
theorem garsiaHaimanDelta_def (μ : YoungDiagram) :
    μ.garsiaHaimanDelta =
      MvPolynomial.biexponentDelta (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ)) := by rfl

/-- For every Young diagram `μ`, the Garsia–Haiman determinant `μ.garsiaHaimanDelta` is nonzero. -/
theorem garsiaHaimanDelta_ne_zero (μ : YoungDiagram) : μ.garsiaHaimanDelta ≠ 0 :=
  MvPolynomial.biexponentDelta_ne_zero
    (Subtype.val_injective.comp μ.garsiaHaimanCellEquiv.injective)

/-- Diagonal $\mathfrak{S}_{|\mu|}$-alternation of `μ.garsiaHaimanDelta`. -/
@[simp, grind =] theorem bivarDiagRename_garsiaHaimanDelta (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    MvPolynomial.bivarDiagRename σ μ.garsiaHaimanDelta =
      Equiv.Perm.sign σ • μ.garsiaHaimanDelta :=
  MvPolynomial.bivarDiagRename_biexponentDelta _ σ

/-- Replacing `μ.garsiaHaimanCellEquiv` by `e : Fin μ.card ≃ ↥μ.cells` multiplies
`μ.garsiaHaimanDelta` by `Equiv.Perm.sign (e.trans μ.garsiaHaimanCellEquiv.symm)`. -/
theorem biexponentDelta_equiv_cells (μ : YoungDiagram) (e : Fin μ.card ≃ ↥μ.cells) :
    MvPolynomial.biexponentDelta (fun j ↦ (e j : ℕ × ℕ)) =
      Equiv.Perm.sign (e.trans μ.garsiaHaimanCellEquiv.symm) • μ.garsiaHaimanDelta := by
  let τ : Equiv.Perm (Fin μ.card) := e.trans μ.garsiaHaimanCellEquiv.symm
  have hcomp : (fun j ↦ (e j : ℕ × ℕ)) =
      (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ)) ∘ τ := by funext j; simp [τ]
  rw [hcomp, MvPolynomial.biexponentDelta_comp_perm, garsiaHaimanDelta_def]

/-- `μ.garsiaHaimanDelta` is bihomogeneous of bidegree
`(μ.garsiaHaimanBidegX, μ.garsiaHaimanBidegY)`. -/
theorem isWeightedHomogeneous_garsiaHaimanDelta (μ : YoungDiagram) :
    MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) μ.garsiaHaimanDelta
      (μ.garsiaHaimanBidegX, μ.garsiaHaimanBidegY) := by
  have h := MvPolynomial.isWeightedHomogeneous_biexponentDelta
    (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ))
  have hx : (∑ j : Fin μ.card, (μ.garsiaHaimanCellEquiv j : ℕ × ℕ).1) = μ.garsiaHaimanBidegX := by
    rw [garsiaHaimanBidegX_def, ← Finset.sum_coe_sort μ.cells (fun c ↦ (c : ℕ × ℕ).1)]
    exact Equiv.sum_comp μ.garsiaHaimanCellEquiv (fun c : ↥μ.cells ↦ (c : ℕ × ℕ).1)
  have hy : (∑ j : Fin μ.card, (μ.garsiaHaimanCellEquiv j : ℕ × ℕ).2) = μ.garsiaHaimanBidegY := by
    rw [garsiaHaimanBidegY_def, ← Finset.sum_coe_sort μ.cells (fun c ↦ (c : ℕ × ℕ).2)]
    exact Equiv.sum_comp μ.garsiaHaimanCellEquiv (fun c : ↥μ.cells ↦ (c : ℕ × ℕ).2)
  rwa [hx, hy] at h

/-- The $X$-degree of `μ.garsiaHaimanDelta` equals `μ.garsiaHaimanBidegX`. -/
@[simp, grind =] theorem bidegX_garsiaHaimanDelta (μ : YoungDiagram) :
    MvPolynomial.bidegX μ.garsiaHaimanDelta = μ.garsiaHaimanBidegX := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero μ.garsiaHaimanDelta_ne_zero
  have hwh := μ.isWeightedHomogeneous_garsiaHaimanDelta
  refine le_antisymm (Finset.sup_le fun e he ↦ ?_) ?_
  · have heq := hwh (MvPolynomial.mem_support_iff.mp he)
    rw [MvPolynomial.weight_bivarWeight_eq] at heq; exact (congrArg Prod.fst heq).le
  · have heq := hwh hm; rw [MvPolynomial.weight_bivarWeight_eq] at heq
    exact (congrArg Prod.fst heq).symm.le.trans
      (MvPolynomial.le_weightedTotalDegree _ (MvPolynomial.mem_support_iff.mpr hm))

/-- The $Y$-degree of `μ.garsiaHaimanDelta` equals `μ.garsiaHaimanBidegY`. -/
@[simp, grind =] theorem bidegY_garsiaHaimanDelta (μ : YoungDiagram) :
    MvPolynomial.bidegY μ.garsiaHaimanDelta = μ.garsiaHaimanBidegY := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero μ.garsiaHaimanDelta_ne_zero
  have hwh := μ.isWeightedHomogeneous_garsiaHaimanDelta
  refine le_antisymm (Finset.sup_le fun e he ↦ ?_) ?_
  · have heq := hwh (MvPolynomial.mem_support_iff.mp he)
    rw [MvPolynomial.weight_bivarWeight_eq] at heq; exact (congrArg Prod.snd heq).le
  · have heq := hwh hm; rw [MvPolynomial.weight_bivarWeight_eq] at heq
    exact (congrArg Prod.snd heq).symm.le.trans
      (MvPolynomial.le_weightedTotalDegree _ (MvPolynomial.mem_support_iff.mpr hm))

/-- The total degree of `μ.garsiaHaimanDelta` equals
`μ.garsiaHaimanBidegX + μ.garsiaHaimanBidegY`. -/
@[simp, grind =] theorem totalDegree_garsiaHaimanDelta (μ : YoungDiagram) :
    μ.garsiaHaimanDelta.totalDegree = μ.garsiaHaimanBidegX + μ.garsiaHaimanBidegY := by
  classical
  have hhom : μ.garsiaHaimanDelta.IsHomogeneous
      (μ.garsiaHaimanBidegX + μ.garsiaHaimanBidegY) := fun e he ↦ by
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, ← MvPolynomial.weight_bivarWeight_fst_add_snd,
      μ.isWeightedHomogeneous_garsiaHaimanDelta he]
  exact hhom.totalDegree μ.garsiaHaimanDelta_ne_zero

/-- Annihilator ideal
$\mathfrak{I}_\mu = \{f \in \mathbb{Q}[X, Y] : f(\partial_X, \partial_Y)\Delta_\mu = 0\}$
cutting out the Garsia–Haiman module of `μ`. -/
noncomputable def garsiaHaimanIdeal (μ : YoungDiagram) :
    Ideal (MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :=
  MvPolynomial.biexponentIdeal (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ))

/-- Definitional expansion of `YoungDiagram.garsiaHaimanIdeal`. -/
theorem garsiaHaimanIdeal_def (μ : YoungDiagram) :
    μ.garsiaHaimanIdeal =
      MvPolynomial.biexponentIdeal (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ)) := by rfl

/-- Membership criterion for `YoungDiagram.garsiaHaimanIdeal`. -/
@[simp, grind =] theorem mem_garsiaHaimanIdeal_iff {μ : YoungDiagram}
    {f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ} :
    f ∈ μ.garsiaHaimanIdeal ↔ MvPolynomial.diffOpAlgHom f μ.garsiaHaimanDelta = 0 := Iff.rfl

/-- `μ.garsiaHaimanIdeal` is independent of the chosen enumeration `e : Fin μ.card ≃ ↥μ.cells`. -/
theorem biexponentIdeal_equiv_cells (μ : YoungDiagram) (e : Fin μ.card ≃ ↥μ.cells) :
    MvPolynomial.biexponentIdeal (fun j ↦ (e j : ℕ × ℕ)) = μ.garsiaHaimanIdeal := by
  let τ : Equiv.Perm (Fin μ.card) := e.trans μ.garsiaHaimanCellEquiv.symm
  have hcomp : (fun j ↦ (e j : ℕ × ℕ)) =
      (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ)) ∘ τ := by funext j; simp [τ]
  rw [hcomp, MvPolynomial.biexponentIdeal_comp_perm, garsiaHaimanIdeal_def]

/-- Twisted $\mathfrak{S}_{|\mu|}$-equivariance of constant-coefficient differentiation on
`μ.garsiaHaimanDelta`. -/
theorem diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) (f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :
    MvPolynomial.diffOpAlgHom (MvPolynomial.bivarDiagRename σ f) μ.garsiaHaimanDelta =
      Equiv.Perm.sign σ •
        MvPolynomial.bivarDiagRename σ (MvPolynomial.diffOpAlgHom f μ.garsiaHaimanDelta) := by
  have h := MvPolynomial.bivarDiagRename_diffOpAlgHom σ f μ.garsiaHaimanDelta
  rw [bivarDiagRename_garsiaHaimanDelta, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
    Int.cast_smul_eq_zsmul, ← Units.smul_def] at h
  rw [h, smul_smul, Int.units_mul_self, one_smul]

/-- `μ.garsiaHaimanIdeal` is invariant under the diagonal $\mathfrak{S}_{|\mu|}$-action. -/
@[grind =] theorem bivarDiagRename_mem_garsiaHaimanIdeal_iff (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) (f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :
    MvPolynomial.bivarDiagRename σ f ∈ μ.garsiaHaimanIdeal ↔ f ∈ μ.garsiaHaimanIdeal := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : MvPolynomial.bivarDiagRename σ⁻¹ (MvPolynomial.bivarDiagRename σ f) ∈
        μ.garsiaHaimanIdeal := by
      rw [mem_garsiaHaimanIdeal_iff] at h ⊢
      rw [diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta, h, map_zero, smul_zero]
    simpa using h'
  · rw [mem_garsiaHaimanIdeal_iff] at h ⊢
    rw [diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta, h, map_zero, smul_zero]

/-- Pullback of `μ.garsiaHaimanIdeal` along `bivarDiagRename σ` equals `μ.garsiaHaimanIdeal`. -/
@[simp] theorem comap_bivarDiagRename_garsiaHaimanIdeal (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    μ.garsiaHaimanIdeal.comap ↑(MvPolynomial.bivarDiagRename (R := ℚ) σ) = μ.garsiaHaimanIdeal := by
  ext f; exact μ.bivarDiagRename_mem_garsiaHaimanIdeal_iff σ f

/-- `μ.garsiaHaimanIdeal` is bihomogeneous with respect to
`MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card)`. -/
theorem isHomogeneous_garsiaHaimanIdeal (μ : YoungDiagram) :
    μ.garsiaHaimanIdeal.IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card)) :=
  MvPolynomial.isHomogeneous_biexponentIdeal _

/-- The Garsia–Haiman quotient module $\mathcal{H}_\mu = \mathbb{Q}[X, Y] / \mathfrak{I}_\mu$
attached to a Young diagram `μ`. -/
abbrev GarsiaHaimanModule (μ : YoungDiagram) : Type :=
  MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ ⧸ μ.garsiaHaimanIdeal

/-- Harmonic derivative subspace
$D_\mu = \{f(\partial_X, \partial_Y)\Delta_\mu : f \in \mathbb{Q}[X, Y]\}$ of `μ`. -/
noncomputable def garsiaHaimanHarmonic (μ : YoungDiagram) :
    Submodule ℚ (MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :=
  MvPolynomial.biexponentHarmonic (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ))

/-- Definitional expansion of `YoungDiagram.garsiaHaimanHarmonic`. -/
theorem garsiaHaimanHarmonic_def (μ : YoungDiagram) :
    μ.garsiaHaimanHarmonic =
      MvPolynomial.biexponentHarmonic (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ)) := by rfl

/-- Membership criterion for `YoungDiagram.garsiaHaimanHarmonic`. -/
@[simp, grind =] theorem mem_garsiaHaimanHarmonic_iff {μ : YoungDiagram}
    {g : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ} :
    g ∈ μ.garsiaHaimanHarmonic ↔ ∃ f, MvPolynomial.diffOpAlgHom f μ.garsiaHaimanDelta = g :=
  Iff.rfl

/-- `μ.garsiaHaimanHarmonic` does not depend on the enumeration `e : Fin μ.card ≃ ↥μ.cells`. -/
theorem biexponentHarmonic_equiv_cells (μ : YoungDiagram) (e : Fin μ.card ≃ ↥μ.cells) :
    MvPolynomial.biexponentHarmonic (fun j ↦ (e j : ℕ × ℕ)) = μ.garsiaHaimanHarmonic := by
  let τ : Equiv.Perm (Fin μ.card) := e.trans μ.garsiaHaimanCellEquiv.symm
  have hcomp : (fun j ↦ (e j : ℕ × ℕ)) =
      (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ)) ∘ τ := by funext j; simp [τ]
  rw [hcomp, MvPolynomial.biexponentHarmonic_comp_perm, garsiaHaimanHarmonic_def]

/-- `μ.garsiaHaimanHarmonic` is invariant under the diagonal $\mathfrak{S}_{|\mu|}$-action. -/
theorem bivarDiagRename_mem_garsiaHaimanHarmonic (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) {g : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ}
    (hg : g ∈ μ.garsiaHaimanHarmonic) :
    MvPolynomial.bivarDiagRename σ g ∈ μ.garsiaHaimanHarmonic := by
  obtain ⟨f, rfl⟩ := mem_garsiaHaimanHarmonic_iff.mp hg
  refine mem_garsiaHaimanHarmonic_iff.mpr
    ⟨((Equiv.Perm.sign σ : ℤ) : ℚ) • MvPolynomial.bivarDiagRename σ f, ?_⟩
  rw [map_smul, LinearMap.smul_apply, diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta,
    Int.cast_smul_eq_zsmul, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]

/-- Canonical `ℚ`-linear isomorphism $\mathcal{H}_\mu \xrightarrow{\sim} D_\mu$ sending a coset
$f + \mathfrak{I}_\mu$ to $f(\partial_X, \partial_Y)\Delta_\mu$. -/
noncomputable def garsiaHaimanModuleHarmonicEquiv (μ : YoungDiagram) :
    μ.GarsiaHaimanModule ≃ₗ[ℚ] μ.garsiaHaimanHarmonic :=
  let L := MvPolynomial.biexponentDerivMap (fun j ↦ (μ.garsiaHaimanCellEquiv j : ℕ × ℕ))
  have hker : μ.garsiaHaimanIdeal.restrictScalars ℚ = LinearMap.ker L := rfl
  (Submodule.quotEquivOfEq (μ.garsiaHaimanIdeal.restrictScalars ℚ) (LinearMap.ker L) hker).trans
    (LinearMap.quotKerEquivRange L)

/-- Action of `garsiaHaimanModuleHarmonicEquiv` on a quotient class `Ideal.Quotient.mk _ f`. -/
@[simp, grind =] theorem coe_garsiaHaimanModuleHarmonicEquiv_mk (μ : YoungDiagram)
    (f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :
    (μ.garsiaHaimanModuleHarmonicEquiv (Ideal.Quotient.mk μ.garsiaHaimanIdeal f) :
        MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) =
      MvPolynomial.diffOpAlgHom f μ.garsiaHaimanDelta := by rfl

/-- `μ.GarsiaHaimanModule` and `μ.garsiaHaimanHarmonic` have equal `ℚ`-dimension. -/
theorem finrank_garsiaHaimanModule_eq_finrank_harmonic (μ : YoungDiagram) :
    Module.finrank ℚ μ.GarsiaHaimanModule = Module.finrank ℚ μ.garsiaHaimanHarmonic :=
  μ.garsiaHaimanModuleHarmonicEquiv.finrank_eq

/-- Unconditional finite-dimensionality of `μ.garsiaHaimanHarmonic` over `ℚ`. -/
instance instModuleFiniteGarsiaHaimanHarmonic (μ : YoungDiagram) :
    Module.Finite ℚ μ.garsiaHaimanHarmonic := MvPolynomial.instModuleFiniteBiexponentHarmonic _

/-- Unconditional finite-dimensionality of `μ.GarsiaHaimanModule` over `ℚ`. -/
instance instModuleFiniteGarsiaHaimanModule (μ : YoungDiagram) :
    Module.Finite ℚ μ.GarsiaHaimanModule :=
  Module.Finite.equiv μ.garsiaHaimanModuleHarmonicEquiv.symm

/-- Descended diagonal `ℚ`-algebra endomorphism on `μ.GarsiaHaimanModule` induced by `σ`. -/
noncomputable def garsiaHaimanDiagAlgHom (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card)) :
    μ.GarsiaHaimanModule →ₐ[ℚ] μ.GarsiaHaimanModule :=
  Ideal.Quotient.liftₐ μ.garsiaHaimanIdeal
    ((Ideal.Quotient.mkₐ ℚ μ.garsiaHaimanIdeal).comp (MvPolynomial.bivarDiagRename σ))
    fun f hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact (μ.bivarDiagRename_mem_garsiaHaimanIdeal_iff σ f).mpr hf

@[simp, grind =] theorem garsiaHaimanDiagAlgHom_mk (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card))
    (f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :
    μ.garsiaHaimanDiagAlgHom σ (Ideal.Quotient.mk μ.garsiaHaimanIdeal f) =
      Ideal.Quotient.mk μ.garsiaHaimanIdeal (MvPolynomial.bivarDiagRename σ f) := by rfl

/-- Diagonal `ℚ`-linear representation of $\mathfrak{S}_{|\mu|}$ (`Equiv.Perm (Fin μ.card)`) on
`μ.GarsiaHaimanModule`. -/
noncomputable def garsiaHaimanRep (μ : YoungDiagram) :
    Representation ℚ (Equiv.Perm (Fin μ.card)) μ.GarsiaHaimanModule where
  toFun σ := (μ.garsiaHaimanDiagAlgHom σ).toLinearMap
  map_one' := LinearMap.ext fun x ↦ by obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; simp
  map_mul' σ τ := LinearMap.ext fun x ↦ by obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; simp

/-- Action of `μ.garsiaHaimanRep σ` on a quotient class `Ideal.Quotient.mk _ f`. -/
@[simp, grind =] theorem garsiaHaimanRep_apply_mk (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card))
    (f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :
    μ.garsiaHaimanRep σ (Ideal.Quotient.mk μ.garsiaHaimanIdeal f) =
      Ideal.Quotient.mk μ.garsiaHaimanIdeal (MvPolynomial.bivarDiagRename σ f) := by rfl

/-- `garsiaHaimanModuleHarmonicEquiv` intertwines `garsiaHaimanRep` with the sign-twisted diagonal
action on `MvPolynomial`. -/
theorem coe_garsiaHaimanModuleHarmonicEquiv_rep (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) (x : μ.GarsiaHaimanModule) :
    (μ.garsiaHaimanModuleHarmonicEquiv (μ.garsiaHaimanRep σ x) :
        MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) =
      Equiv.Perm.sign σ •
        MvPolynomial.bivarDiagRename σ (μ.garsiaHaimanModuleHarmonicEquiv x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [garsiaHaimanRep_apply_mk, coe_garsiaHaimanModuleHarmonicEquiv_mk,
    coe_garsiaHaimanModuleHarmonicEquiv_mk, diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta]

/-- Bigraded homogeneous component $(\mathcal{H}_\mu)_{i, j}$ of `μ.GarsiaHaimanModule`, defined as
the image under `Ideal.Quotient.mk` of polynomials of $X$-degree `i` and $Y$-degree `j`. -/
noncomputable def garsiaHaimanBidegree (μ : YoungDiagram) (i j : ℕ) :
    Submodule ℚ μ.GarsiaHaimanModule :=
  TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card))
    μ.garsiaHaimanIdeal (i, j)

/-- Definitional expansion of `YoungDiagram.garsiaHaimanBidegree`. -/
theorem garsiaHaimanBidegree_def (μ : YoungDiagram) (i j : ℕ) :
    μ.garsiaHaimanBidegree i j =
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card) (i, j)).map
        (Ideal.Quotient.mkₐ ℚ μ.garsiaHaimanIdeal).toLinearMap := by
  rw [garsiaHaimanBidegree, TauCeti.GradedAlgebra.quotientPiece_def]

/-- Membership criterion for `YoungDiagram.garsiaHaimanBidegree`. -/
theorem mem_garsiaHaimanBidegree_iff {μ : YoungDiagram} {i j : ℕ} {x : μ.GarsiaHaimanModule} :
    x ∈ μ.garsiaHaimanBidegree i j ↔
      ∃ f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ,
        MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) f (i, j) ∧
          Ideal.Quotient.mk μ.garsiaHaimanIdeal f = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _

/-- Quotient projection sends bihomogeneous polynomials of bidegree `(i, j)` into
`μ.garsiaHaimanBidegree i j`. -/
theorem mk_mem_garsiaHaimanBidegree {μ : YoungDiagram} {i j : ℕ}
    {f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ}
    (hf : MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) f (i, j)) :
    Ideal.Quotient.mk μ.garsiaHaimanIdeal f ∈ μ.garsiaHaimanBidegree i j :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hf

/-- Each bidegree piece `μ.garsiaHaimanBidegree i j` is finite-dimensional over `ℚ`. -/
instance instModuleFiniteGarsiaHaimanBidegree (μ : YoungDiagram) (i j : ℕ) :
    Module.Finite ℚ (μ.garsiaHaimanBidegree i j) := inferInstance

/-- Each bidegree piece `μ.garsiaHaimanBidegree i j` is invariant under `μ.garsiaHaimanRep`. -/
theorem garsiaHaimanRep_mem_bidegree (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card))
    (i j : ℕ) {x : μ.GarsiaHaimanModule} (hx : x ∈ μ.garsiaHaimanBidegree i j) :
    μ.garsiaHaimanRep σ x ∈ μ.garsiaHaimanBidegree i j := by
  obtain ⟨f, hf, rfl⟩ := mem_garsiaHaimanBidegree_iff.mp hx
  rw [garsiaHaimanRep_apply_mk]; exact mk_mem_garsiaHaimanBidegree (hf.bivarDiagRename σ)

/-- Diagonal $\mathfrak{S}_{|\mu|}$-representation restricted to `μ.garsiaHaimanBidegree i j`. -/
noncomputable def garsiaHaimanBidegreeRep (μ : YoungDiagram) (i j : ℕ) :
    Representation ℚ (Equiv.Perm (Fin μ.card)) (μ.garsiaHaimanBidegree i j) where
  toFun σ := (μ.garsiaHaimanRep σ).restrict (fun _ hx ↦ μ.garsiaHaimanRep_mem_bidegree σ i j hx)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by
    change μ.garsiaHaimanRep 1 (x : μ.GarsiaHaimanModule) = x; simp
  map_mul' σ τ := LinearMap.ext fun x ↦ Subtype.ext <| by
    change μ.garsiaHaimanRep (σ * τ) (x : μ.GarsiaHaimanModule) =
      μ.garsiaHaimanRep σ (μ.garsiaHaimanRep τ x)
    rw [map_mul, mul_apply_eq_comp]

/-- Coercion compatibility for `YoungDiagram.garsiaHaimanBidegreeRep`. -/
@[simp, grind =] theorem coe_garsiaHaimanBidegreeRep_apply (μ : YoungDiagram) (i j : ℕ)
    (σ : Equiv.Perm (Fin μ.card)) (x : μ.garsiaHaimanBidegree i j) :
    ((μ.garsiaHaimanBidegreeRep i j σ x : μ.garsiaHaimanBidegree i j) : μ.GarsiaHaimanModule) =
      μ.garsiaHaimanRep σ x := by rfl

/-- `μ.garsiaHaimanBidegree i j` vanishes whenever `μ.garsiaHaimanBidegX < i` or
`μ.garsiaHaimanBidegY < j`. -/
theorem garsiaHaimanBidegree_eq_bot_of_lt (μ : YoungDiagram) {i j : ℕ}
    (h : μ.garsiaHaimanBidegX < i ∨ μ.garsiaHaimanBidegY < j) :
    μ.garsiaHaimanBidegree i j = ⊥ := by
  rw [garsiaHaimanBidegree, TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
  intro f hf; rw [mem_garsiaHaimanIdeal_iff]
  exact hf.diffOpAlgHom_eq_zero_of_bivarWeight_lt μ.isWeightedHomogeneous_garsiaHaimanDelta h

/-- `μ.garsiaHaimanBidegree i j = ⊥` when `μ.garsiaHaimanBidegX < i`. -/
theorem garsiaHaimanBidegree_eq_bot_of_bidegX_lt (μ : YoungDiagram) {i j : ℕ}
    (hi : μ.garsiaHaimanBidegX < i) : μ.garsiaHaimanBidegree i j = ⊥ :=
  μ.garsiaHaimanBidegree_eq_bot_of_lt (Or.inl hi)

/-- `μ.garsiaHaimanBidegree i j = ⊥` when `μ.garsiaHaimanBidegY < j`. -/
theorem garsiaHaimanBidegree_eq_bot_of_bidegY_lt (μ : YoungDiagram) {i j : ℕ}
    (hj : μ.garsiaHaimanBidegY < j) : μ.garsiaHaimanBidegree i j = ⊥ :=
  μ.garsiaHaimanBidegree_eq_bot_of_lt (Or.inr hj)

/-- `μ.GarsiaHaimanModule` is the internal direct sum of `μ.garsiaHaimanBidegree p.1 p.2` over
`p : ℕ × ℕ`. -/
theorem isInternal_garsiaHaimanBidegree (μ : YoungDiagram) :
    DirectSum.IsInternal (fun p : ℕ × ℕ ↦ μ.garsiaHaimanBidegree p.1 p.2) :=
  TauCeti.GradedAlgebra.isInternal_quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card))
    μ.garsiaHaimanIdeal μ.isHomogeneous_garsiaHaimanIdeal

/-- Lattice independence of all bidegree pieces `μ.garsiaHaimanBidegree p.1 p.2` (`p : ℕ × ℕ`). -/
theorem iSupIndep_garsiaHaimanBidegree (μ : YoungDiagram) :
    iSupIndep (fun p : ℕ × ℕ ↦ μ.garsiaHaimanBidegree p.1 p.2) :=
  μ.isInternal_garsiaHaimanBidegree.submodule_iSupIndep

/-- The bidegree pieces `μ.garsiaHaimanBidegree i j` for `i ≤ μ.garsiaHaimanBidegX` and
`j ≤ μ.garsiaHaimanBidegY` span `μ.GarsiaHaimanModule`. -/
theorem iSup_garsiaHaimanBidegree_le_eq_top (μ : YoungDiagram) :
    (⨆ i ≤ μ.garsiaHaimanBidegX, ⨆ j ≤ μ.garsiaHaimanBidegY, μ.garsiaHaimanBidegree i j) = ⊤ := by
  apply top_unique; rw [← μ.isInternal_garsiaHaimanBidegree.submodule_iSup_eq_top]
  refine iSup_le fun ⟨i, j⟩ ↦ ?_
  by_cases hij : i ≤ μ.garsiaHaimanBidegX ∧ j ≤ μ.garsiaHaimanBidegY
  · exact le_iSup₂_of_le i hij.1 (le_iSup₂_of_le j hij.2 le_rfl)
  · rw [μ.garsiaHaimanBidegree_eq_bot_of_lt (by omega)]; exact bot_le

/-- Finite-box internal direct-sum decomposition of `μ.GarsiaHaimanModule` over
`Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1)`. -/
theorem isInternal_garsiaHaimanBidegree_fin (μ : YoungDiagram) :
    DirectSum.IsInternal
      (fun p : Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1) ↦
        μ.garsiaHaimanBidegree p.1.val p.2.val) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨μ.iSupIndep_garsiaHaimanBidegree.comp
    (f := fun p : Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1) ↦
      (p.1.val, p.2.val))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))), ?_⟩
  apply top_unique; rw [← μ.iSup_garsiaHaimanBidegree_le_eq_top]
  exact iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦
    le_iSup_of_le ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩ le_rfl

/-- Dimension of `μ.GarsiaHaimanModule` equals the finite sum of the dimensions of its bidegree
pieces $(\mathcal{H}_\mu)_{i, j}$ over $0 \le i \le b(\mu)$ and $0 \le j \le b(\mu')$. -/
theorem finrank_garsiaHaimanModule_eq_sum_bidegree (μ : YoungDiagram) :
    Module.finrank ℚ μ.GarsiaHaimanModule =
      ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
          Module.finrank ℚ (μ.garsiaHaimanBidegree i j) := by
  let e := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap
      (fun p : Fin (μ.garsiaHaimanBidegX + 1) × Fin (μ.garsiaHaimanBidegY + 1) ↦
        μ.garsiaHaimanBidegree p.1.val p.2.val))
    μ.isInternal_garsiaHaimanBidegree_fin
  rw [← e.finrank_eq, Module.finrank_directSum, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ y : Fin (μ.garsiaHaimanBidegY + 1),
    Module.finrank ℚ (μ.garsiaHaimanBidegree i y.val))]
  exact Finset.sum_congr rfl fun i _ ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ Module.finrank ℚ (μ.garsiaHaimanBidegree i j)) _

/-! ### 6. Base cases ($n \le 1$) and non-lower-set sharpness counterexample -/

private lemma diffOpAlgHom_C_right {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) (c : R) :
    MvPolynomial.diffOpAlgHom f (MvPolynomial.C c) =
      MvPolynomial.C (MvPolynomial.constantCoeff f * c) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.diffOpAlgHom_C_apply, MvPolynomial.constantCoeff_C, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, ← map_mul]
  | add p q hp hq => simp [map_add, hp, hq, add_mul]
  | mul_X p v _ =>
    rw [MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply,
      MvPolynomial.pderiv_C, map_zero, map_mul MvPolynomial.constantCoeff,
      MvPolynomial.constantCoeff_X, mul_zero, zero_mul, map_zero]

private lemma finrank_garsiaHaimanModule_of_bideg_eq_zero {μ : YoungDiagram}
    (hx : μ.garsiaHaimanBidegX = 0) (hy : μ.garsiaHaimanBidegY = 0) :
    Module.finrank ℚ μ.GarsiaHaimanModule = 1 := by
  have hdeg : μ.garsiaHaimanDelta.totalDegree = 0 := by rw [totalDegree_garsiaHaimanDelta, hx, hy]
  have hΔ : μ.garsiaHaimanDelta = MvPolynomial.C (MvPolynomial.constantCoeff μ.garsiaHaimanDelta) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  set c := MvPolynomial.constantCoeff μ.garsiaHaimanDelta
  have hc : c ≠ 0 := fun hc0 ↦ μ.garsiaHaimanDelta_ne_zero (by rw [hΔ, hc0, map_zero])
  have hspan : μ.garsiaHaimanHarmonic =
      Submodule.span ℚ {(1 : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ)} := by
    apply le_antisymm
    · intro g hg; obtain ⟨f, rfl⟩ := mem_garsiaHaimanHarmonic_iff.mp hg
      rw [hΔ, diffOpAlgHom_C_right]
      have h1 : MvPolynomial.C (MvPolynomial.constantCoeff f * c) =
          (MvPolynomial.constantCoeff f * c) • (1 : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) := by
        rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, mem_garsiaHaimanHarmonic_iff]
      exact ⟨MvPolynomial.C c⁻¹,
        by rw [hΔ, diffOpAlgHom_C_right, MvPolynomial.constantCoeff_C, inv_mul_cancel₀ hc, map_one]⟩
  rw [μ.finrank_garsiaHaimanModule_eq_finrank_harmonic, hspan,
    finrank_span_singleton (one_ne_zero : (1 : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) ≠ 0)]

/-- Base case $n = 0$: the Garsia–Haiman module of the empty Young diagram `⊥` has dimension
$1 = 0!$. -/
theorem finrank_garsiaHaimanModule_bot :
    Module.finrank ℚ (⊥ : YoungDiagram).GarsiaHaimanModule = 1 :=
  finrank_garsiaHaimanModule_of_bideg_eq_zero garsiaHaimanBidegX_bot garsiaHaimanBidegY_bot

/-- Base case $n = 1$: for any Young diagram `μ` with `μ.card = 1`, `μ.GarsiaHaimanModule` has
dimension $1 = 1!$. -/
theorem finrank_garsiaHaimanModule_of_card_eq_one {μ : YoungDiagram} (h : μ.card = 1) :
    Module.finrank ℚ μ.GarsiaHaimanModule = 1 := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
  have hu_mem : u ∈ μ := (mem_cells u).mp (hu ▸ Finset.mem_singleton_self u)
  have h00_mem : (0, 0) ∈ μ.cells :=
    (mem_cells (0, 0)).mpr (μ.up_left_mem (Nat.zero_le u.1) (Nat.zero_le u.2) hu_mem)
  rw [hu, Finset.mem_singleton] at h00_mem
  have hcells : μ.cells = {(0, 0)} := hu.trans (h00_mem ▸ rfl)
  exact finrank_garsiaHaimanModule_of_bideg_eq_zero
    (by simp [garsiaHaimanBidegX_def, hcells]) (by simp [garsiaHaimanBidegY_def, hcells])

/-- Sharpness of the Young-diagram lower-set hypothesis in Haiman's $n!$ theorem: the $2$-element
biexponent configuration `cells = ![(0, 0), (2, 0)]` is injective and not a lower set in `ℕ × ℕ`,
and its harmonic derivative space has `ℚ`-dimension `4 ≠ 2!`. -/
theorem finrank_biexponentHarmonic_nonLowerSet_ne_factorial :
    let cells : Fin 2 → ℕ × ℕ := ![(0, 0), (2, 0)]
    Function.Injective cells ∧
      ¬ IsLowerSet (Set.range cells) ∧
      Module.finrank ℚ (MvPolynomial.biexponentHarmonic cells) = 4 ∧
      Module.finrank ℚ (MvPolynomial.biexponentHarmonic cells) ≠ Nat.factorial 2 := by
  dsimp only; set cells : Fin 2 → ℕ × ℕ := ![(0, 0), (2, 0)]
  have hinj : Function.Injective cells := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [cells] at hij ⊢
  have hnot_lower : ¬ IsLowerSet (Set.range cells) := fun hlow ↦ by
    obtain ⟨i, hi⟩ := hlow (Prod.mk_le_mk.mpr ⟨by omega, le_rfl⟩ : ((1, 0) : ℕ × ℕ) ≤ (2, 0))
      ⟨1, rfl⟩
    fin_cases i <;> simp [cells] at hi
  let x₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ := MvPolynomial.X (.inl 0)
  let x₁ : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ := MvPolynomial.X (.inl 1)
  have hΔ : MvPolynomial.biexponentDelta cells = x₁ ^ 2 - x₀ ^ 2 := by
    rw [MvPolynomial.biexponentDelta_def, Matrix.det_fin_two]; simp [cells, x₀, x₁]
  let v : Fin 4 → MvPolynomial (Fin 2 ⊕ Fin 2) ℚ := ![1, x₀, x₁, x₁ ^ 2 - x₀ ^ 2]
  have hpderiv_x₀ : ∀ w : Fin 2 ⊕ Fin 2,
      MvPolynomial.pderiv w x₀ = if w = .inl 0 then 1 else 0 := fun w ↦ by
    by_cases hw : w = .inl 0
    · subst hw; simp [x₀]
    · rw [ite_eq_right hw]; exact MvPolynomial.pderiv_X_of_ne (Ne.symm hw)
  have hpderiv_x₁ : ∀ w : Fin 2 ⊕ Fin 2,
      MvPolynomial.pderiv w x₁ = if w = .inl 1 then 1 else 0 := fun w ↦ by
    by_cases hw : w = .inl 1
    · subst hw; simp [x₁]
    · rw [ite_eq_right hw]; exact MvPolynomial.pderiv_X_of_ne (Ne.symm hw)
  have hpderiv_Δ : ∀ w : Fin 2 ⊕ Fin 2,
      MvPolynomial.pderiv w (x₁ ^ 2 - x₀ ^ 2) =
        if w = .inl 1 then (2 : ℚ) • x₁ else if w = .inl 0 then (-2 : ℚ) • x₀ else 0 := fun w ↦ by
    rw [map_sub, sq, sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hpderiv_x₁, hpderiv_x₀]
    rcases w with k | k
    · fin_cases k
      · have hne : (.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ .inl 1 := by decide
        simp [hne, Algebra.smul_def, map_ofNat]; ring
      · have hne : (.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ .inl 0 := by decide
        simp [hne, Algebra.smul_def, map_ofNat]; ring
    · simp
  let S : Submodule ℚ (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) := Submodule.span ℚ (Set.range v)
  have hv_mem : ∀ k : Fin 4, v k ∈ S := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  have hS_le : S ≤ MvPolynomial.biexponentHarmonic cells := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_biexponentHarmonic_iff, hΔ]
    fin_cases k
    · refine ⟨MvPolynomial.C (1 / 2 : ℚ) * (x₁ * x₁), ?_⟩
      rw [MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_mul_apply,
        MvPolynomial.diffOpAlgHom_X_apply, MvPolynomial.diffOpAlgHom_X_apply, hpderiv_Δ,
        ite_eq_left rfl, Derivation.map_smul, hpderiv_x₁, ite_eq_left rfl,
        MvPolynomial.diffOpAlgHom_C_apply, smul_smul]
      dsimp [v]; norm_num
    · refine ⟨MvPolynomial.C (-1 / 2 : ℚ) * x₀, ?_⟩
      have hne : (.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ .inl 1 := by decide
      rw [MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply, hpderiv_Δ,
        ite_eq_right hne, ite_eq_left rfl, MvPolynomial.diffOpAlgHom_C_apply, smul_smul]
      dsimp [v]; norm_num
    · refine ⟨MvPolynomial.C (1 / 2 : ℚ) * x₁, ?_⟩
      rw [MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply, hpderiv_Δ,
        ite_eq_left rfl, MvPolynomial.diffOpAlgHom_C_apply, smul_smul]
      dsimp [v]; norm_num
    · exact ⟨1, MvPolynomial.diffOpAlgHom_one_apply _⟩
  have hpderiv_S : ∀ (w : Fin 2 ⊕ Fin 2) {g}, g ∈ S → MvPolynomial.pderiv w g ∈ S := by
    intro w g hg
    have hmap : S ≤ S.comap (MvPolynomial.pderiv w).toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]; change MvPolynomial.pderiv w (v k) ∈ S
      fin_cases k
      · simp [v]
      · dsimp [v]; rw [hpderiv_x₀]; split_ifs <;> [exact hv_mem 0; exact S.zero_mem]
      · dsimp [v]; rw [hpderiv_x₁]; split_ifs <;> [exact hv_mem 0; exact S.zero_mem]
      · dsimp [v]; rw [hpderiv_Δ]
        split_ifs <;> [exact S.smul_mem _ (hv_mem 2); exact S.smul_mem _ (hv_mem 1);
          exact S.zero_mem]
    exact hmap hg
  have hdiff_S : ∀ (f : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) {g},
      g ∈ S → MvPolynomial.diffOpAlgHom f g ∈ S := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => intro g hg; rw [MvPolynomial.diffOpAlgHom_C_apply]; exact S.smul_mem a hg
    | add p q hp hq =>
      intro g hg; rw [map_add, LinearMap.add_apply]; exact S.add_mem (hp hg) (hq hg)
    | mul_X p w hp =>
      intro g hg; rw [MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply]
      exact hp (hpderiv_S w hg)
  have hHarm_eq : MvPolynomial.biexponentHarmonic cells = S := by
    refine le_antisymm (fun g hg ↦ ?_) hS_le
    obtain ⟨f, rfl⟩ := MvPolynomial.mem_biexponentHarmonic_iff.mp hg
    rw [hΔ]; exact hdiff_S f (hv_mem 3)
  have hlin : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    rw [Fin.sum_univ_four] at hc; dsimp [v] at hc
    have hc0 : c 0 = 0 := by simpa [x₀, x₁] using congrArg MvPolynomial.constantCoeff hc
    have hXcoeff : ∀ (i : Fin 2) (e : Fin 2 ⊕ Fin 2 →₀ ℕ),
        (MvPolynomial.X (.inl i) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ).coeff e =
          if Finsupp.single (.inl i) 1 = e then 1 else 0 :=
      fun i e ↦ by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; exact if_congr eq_comm rfl rfl
    have hsq0 : ∀ (i : Fin 2) (e : Fin 2 ⊕ Fin 2 →₀ ℕ), e (.inl i) ≠ 2 →
        (MvPolynomial.X (.inl i) ^ 2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ).coeff e = 0 :=
      fun i e hne ↦ by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro h; exact False.elim (hne (by simpa using DFunLike.congr_fun h (.inl i)))
    have h1_0 : ∀ (e : Fin 2 ⊕ Fin 2 →₀ ℕ), e ≠ 0 →
        (1 : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ).coeff e = 0 := fun e he ↦ by
      change (MvPolynomial.C (1 : ℚ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ).coeff e = 0
      rw [MvPolynomial.C_apply, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro h; exact False.elim (he h)
    let e₀ : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.single (.inl 0) 1
    let e₁ : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.single (.inl 1) 1
    let e₂ : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.single (.inl 1) 2
    have he10 : e₁ ≠ e₀ := fun h ↦ by
      have := DFunLike.congr_fun h (.inl 0); simp [e₀, e₁] at this
    have hc1 : c 1 = 0 := by
      have h1 := congrArg (fun p ↦ p.coeff e₀) hc
      have hx1 : x₁.coeff e₀ = 0 := by dsimp [x₁]; rw [hXcoeff, ite_eq_right he10]
      have hx0 : x₀.coeff e₀ = 1 := by dsimp [x₀]; rw [hXcoeff, ite_eq_left rfl]
      have h00 := hsq0 0 e₀ (by simp [e₀])
      have h10 := hsq0 1 e₀ (by simp [e₀])
      simpa [hc0, hx0, hx1, x₀, x₁, h00, h10] using h1
    have hc2 : c 2 = 0 := by
      have h2 := congrArg (fun p ↦ p.coeff e₁) hc
      have hx0 : x₀.coeff e₁ = 0 := by dsimp [x₀]; rw [hXcoeff, ite_eq_right he10.symm]
      have hx1 : x₁.coeff e₁ = 1 := by dsimp [x₁]; rw [hXcoeff, ite_eq_left rfl]
      have h01 := hsq0 0 e₁ (by simp [e₁])
      have h11 := hsq0 1 e₁ (by simp [e₁])
      simpa [hc0, hc1, hx0, hx1, x₀, x₁, h01, h11] using h2
    have hc3 : c 3 = 0 := by
      have h3 := congrArg (fun p ↦ p.coeff e₂) hc
      have hx12 : (x₁ ^ 2).coeff e₂ = 1 := by
        dsimp [x₁, e₂]; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left rfl]
      have hx02 : (x₀ ^ 2).coeff e₂ = 0 := hsq0 0 e₂ (by simp [e₂])
      have he2_ne : e₂ ≠ 0 := fun h ↦ by
        have := DFunLike.congr_fun h (.inl 1); simp [e₂] at this
      have hx0_2 : x₀.coeff e₂ = 0 := by
        dsimp [x₀]; rw [hXcoeff, ite_eq_right]; intro h
        have := DFunLike.congr_fun h (.inl 1); simp [e₂] at this
      have hx1_2 : x₁.coeff e₂ = 0 := by
        dsimp [x₁]; rw [hXcoeff, ite_eq_right]; intro h
        have := DFunLike.congr_fun h (.inl 1); simp [e₂] at this
      simpa [hc0, hc1, hc2, h1_0 e₂ he2_ne, hx0_2, hx1_2, hx12, hx02] using h3
    fin_cases k <;> assumption
  have hfinrank : Module.finrank ℚ (MvPolynomial.biexponentHarmonic cells) = 4 := by
    rw [hHarm_eq, finrank_span_eq_card hlin, Fintype.card_fin]
  exact ⟨hinj, hnot_lower, hfinrank, by rw [hfinrank]; decide⟩

end YoungDiagram
