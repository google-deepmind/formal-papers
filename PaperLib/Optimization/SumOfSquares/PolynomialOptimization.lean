module

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.SumOfSquares.LasserreHierarchy

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Constrained Polynomial Optimization: Semialgebraic Loci, Moment–SOS Duality, and Flat Truncation

This module develops constrained multivariate polynomial optimization over basic closed
semialgebraic sets defined by polynomial equalities and inequalities
$$\min_{x \in \mathbb{R}^\sigma} f(x) \quad \text{subject to} \quad
  h(x) = 0 \; (h \in \mathcal{E}), \quad g(x) \ge 0 \; (g \in \mathcal{I})$$
within Lasserre's Moment–SOS hierarchy:

1. **Semialgebraic basic sets and ideal–quadratic-module certificates**: `polyBasicSet`,
   closedness `isClosed_polyBasicSet`, `idealAddQuadraticModule` ($\mathrm{Ideal}(\mathcal{E}) +
   \mathrm{QM}(\mathcal{I})$), evaluation soundness, and the compact-superlevel archimedean
   criterion `IsArchimedeanIdealQM` implying compactness of `polyBasicSet`.
2. **Degree-`2k` SOS and Moment relaxations**: `IsDegreeBoundedIdealQMMem`
   ($\mathrm{Ideal}(\mathcal{E})_{2k} + \mathrm{QM}(\mathcal{I})_{2k}$), localizing vector
   `localizingVector` ($\mathcal{V}_h^{(2k)}[L]$), `IsMomentRelaxationFeasible`, canonical bridge
   `isMomentSDPRelaxFeasible_of_isMomentRelaxationFeasible`, order monotonicity
   `IsMomentRelaxationFeasible.mono`, point-evaluation feasibility
   `isMomentRelaxationFeasible_aeval`, and Moment–SOS weak duality
   `sosLowerBound_le_momentLowerBound`.
3. **Curto–Fialkow / Nie flat-truncation minimizer extraction**:
   `exists_optimal_atoms_of_isFlatMomentMatrix` (factored onto
   `SemialgebraicPOP.exists_feasible_atoms_of_isFlatMomentMatrix`, plus its intermediate-order form
   at any `t ≤ k`) extracting `r = (momentMatrix t L).rank` distinct global minimizers in
   `polyBasicSet` from a flat moment functional.
4. **Non-vacuity and sharpness**: concrete univariate interval Moment–SOS optimality certificate
   and sharpness showing non-compactness without the archimedean hypothesis.

## Main declarations

- `Optimization.SumOfSquares.polyBasicSet`, `Optimization.SumOfSquares.isClosed_polyBasicSet`,
  `Optimization.SumOfSquares.idealAddQuadraticModule`,
  `Optimization.SumOfSquares.eval_nonneg_of_mem_idealAddQuadraticModule`,
  `Optimization.SumOfSquares.IsArchimedeanIdealQM`,
  `Optimization.SumOfSquares.IsArchimedeanIdealQM.isCompact_polyBasicSet`.
- `Optimization.SumOfSquares.IsDegreeBoundedIdealQMMem`,
  `Optimization.SumOfSquares.localizingVector`,
  `Optimization.SumOfSquares.localizingVector_eq_zero_iff`,
  `Optimization.SumOfSquares.IsMomentRelaxationFeasible`,
  `Optimization.SumOfSquares.isMomentSDPRelaxFeasible_of_isMomentRelaxationFeasible`,
  `Optimization.SumOfSquares.IsMomentRelaxationFeasible.mono`,
  `Optimization.SumOfSquares.sosLowerBound_le_momentLowerBound`.
- `Optimization.SumOfSquares.exists_optimal_atoms_of_isFlatMomentMatrix`,
  `Optimization.SumOfSquares.exists_optimal_atoms_of_isFlatMomentMatrix_le`.
- `Optimization.SumOfSquares.sos_moment_exact_bound_unit_interval`,
  `Optimization.SumOfSquares.not_isCompact_polyBasicSet_without_archimedean`.

## References

* Xiaomeng Hu, Jiawang Nie, *Polynomial Optimization Relaxations for Generalized Semi-Infinite
  Programs*, arXiv:2303.14308 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### 1. Basic Closed Semialgebraic Loci and Ideal + Quadratic Module Certificates -/

/-- The basic closed semialgebraic locus `{x : σ → ℝ | (∀ p ∈ eqs, eval x p = 0) ∧
(∀ q ∈ ineqs, 0 ≤ eval x q)}` cut out by polynomial equalities `eqs` and inequalities `ineqs`. -/
def polyBasicSet {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) : Set (σ → ℝ) :=
  {x | (∀ p ∈ eqs, eval x p = 0) ∧ (∀ q ∈ ineqs, 0 ≤ eval x q)}

/-- Definitional unfolding of `Optimization.SumOfSquares.polyBasicSet`. -/
theorem polyBasicSet_def {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) :
    polyBasicSet eqs ineqs =
      {x | (∀ p ∈ eqs, eval x p = 0) ∧ (∀ q ∈ ineqs, 0 ≤ eval x q)} := by
  rfl

@[simp, grind =]
theorem mem_polyBasicSet_iff {σ : Type*} {eqs ineqs : Set (MvPolynomial σ ℝ)} {x : σ → ℝ} :
    x ∈ polyBasicSet eqs ineqs ↔
      (∀ p ∈ eqs, eval x p = 0) ∧ (∀ q ∈ ineqs, 0 ≤ eval x q) := by
  rfl

/-- Equivalence between `polyBasicSet eqs ineqs` and `MvPolynomial.basicClosedSet` after adjoining
`eqs` and `-eqs` as inequality generators. -/
theorem polyBasicSet_eq_basicClosedSet {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) :
    polyBasicSet eqs ineqs = MvPolynomial.basicClosedSet (ineqs ∪ eqs ∪ Neg.neg '' eqs) := by
  ext x
  simp only [mem_polyBasicSet_iff, MvPolynomial.mem_basicClosedSet_iff, mem_union, mem_image]
  constructor
  · rintro ⟨heq, hineq⟩ f ((hf | hf) | ⟨p, hp, rfl⟩)
    · exact hineq f hf
    · rw [heq f hf]
    · rw [map_neg, heq p hp, neg_zero]
  · intro h
    refine ⟨fun p hp ↦ le_antisymm ?_ (h p (Or.inl (Or.inr hp))),
      fun q hq ↦ h q (Or.inl (Or.inl hq))⟩
    have hneg := h (-p) (Or.inr ⟨p, hp, rfl⟩)
    rwa [map_neg, neg_nonneg] at hneg

/-- Every semialgebraic locus `polyBasicSet eqs ineqs` is closed in `σ → ℝ`. -/
theorem isClosed_polyBasicSet {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) :
    IsClosed (polyBasicSet eqs ineqs) := by
  rw [polyBasicSet_eq_basicClosedSet]
  exact MvPolynomial.isClosed_basicClosedSet _

/-- The additive submonoid `Ideal(eqs) + QM[ineqs]` generated by an ideal of equality polynomials
and the quadratic module closure of inequality polynomials. -/
def idealAddQuadraticModule {R : Type*} [CommRing R] (eqs ineqs : Set R) : AddSubmonoid R :=
  (Ideal.span eqs).toAddSubmonoid ⊔ AddSubmonoid.quadraticModuleClosure ineqs

/-- Definitional unfolding of `Optimization.SumOfSquares.idealAddQuadraticModule`. -/
theorem idealAddQuadraticModule_def {R : Type*} [CommRing R] (eqs ineqs : Set R) :
    idealAddQuadraticModule eqs ineqs =
      (Ideal.span eqs).toAddSubmonoid ⊔ AddSubmonoid.quadraticModuleClosure ineqs := by
  rfl

@[simp, grind =]
theorem mem_idealAddQuadraticModule_iff {R : Type*} [CommRing R] {eqs ineqs : Set R} {f : R} :
    f ∈ idealAddQuadraticModule eqs ineqs ↔
      ∃ a ∈ Ideal.span eqs, ∃ b ∈ AddSubmonoid.quadraticModuleClosure ineqs, a + b = f := by
  rw [idealAddQuadraticModule_def]
  exact AddSubmonoid.mem_sup

/-- Soundness of `Ideal.span eqs`: every polynomial in `Ideal.span eqs` vanishes on
`polyBasicSet eqs ineqs`. -/
theorem eval_eq_zero_of_mem_ideal_span {σ : Type*} {eqs ineqs : Set (MvPolynomial σ ℝ)}
    {a : MvPolynomial σ ℝ} (ha : a ∈ Ideal.span eqs) {x : σ → ℝ}
    (hx : x ∈ polyBasicSet eqs ineqs) :
    eval x a = 0 := by
  have hle : Ideal.span eqs ≤ RingHom.ker (eval x) :=
    Ideal.span_le.2 fun p hp ↦ by simpa [RingHom.mem_ker] using (mem_polyBasicSet_iff.1 hx).1 p hp
  exact RingHom.mem_ker.1 (hle ha)

/-- Soundness of `Ideal(eqs) + QM[ineqs]`: every polynomial in `idealAddQuadraticModule eqs ineqs`
is nonnegative on `polyBasicSet eqs ineqs`. -/
theorem eval_nonneg_of_mem_idealAddQuadraticModule {σ : Type*} {eqs ineqs : Set (MvPolynomial σ ℝ)}
    {f : MvPolynomial σ ℝ} (hf : f ∈ idealAddQuadraticModule eqs ineqs) {x : σ → ℝ}
    (hx : x ∈ polyBasicSet eqs ineqs) :
    0 ≤ eval x f := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_idealAddQuadraticModule_iff.1 hf
  rw [map_add, eval_eq_zero_of_mem_ideal_span ha hx, zero_add]
  have hx_qm : x ∈ MvPolynomial.basicClosedSet
      (AddSubmonoid.quadraticModuleClosure ineqs : Set (MvPolynomial σ ℝ)) := by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
    exact (mem_polyBasicSet_iff.1 hx).2
  exact hx_qm b hb

/-- Compact-superlevel archimedean property of `Ideal(eqs) + QM[ineqs]`: there exists a certificate
`b ∈ idealAddQuadraticModule eqs ineqs` whose superlevel set `{x | 0 ≤ eval x b}` is compact. -/
def IsArchimedeanIdealQM {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) : Prop :=
  ∃ b ∈ idealAddQuadraticModule eqs ineqs, IsCompact {x : σ → ℝ | 0 ≤ eval x b}

/-- Definitional unfolding of `Optimization.SumOfSquares.IsArchimedeanIdealQM`. -/
theorem isArchimedeanIdealQM_def {σ : Type*} (eqs ineqs : Set (MvPolynomial σ ℝ)) :
    IsArchimedeanIdealQM eqs ineqs =
      (∃ b ∈ idealAddQuadraticModule eqs ineqs, IsCompact {x : σ → ℝ | 0 ≤ eval x b}) := by
  rfl

@[simp, grind =]
theorem isArchimedeanIdealQM_iff {σ : Type*} {eqs ineqs : Set (MvPolynomial σ ℝ)} :
    IsArchimedeanIdealQM eqs ineqs ↔
      ∃ b ∈ idealAddQuadraticModule eqs ineqs, IsCompact {x : σ → ℝ | 0 ≤ eval x b} := by
  rfl

/-- Whenever `Ideal(eqs) + QM[ineqs]` satisfies `IsArchimedeanIdealQM`, the semialgebraic locus
`polyBasicSet eqs ineqs` is compact. -/
theorem IsArchimedeanIdealQM.isCompact_polyBasicSet {σ : Type*}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} (harch : IsArchimedeanIdealQM eqs ineqs) :
    IsCompact (polyBasicSet eqs ineqs) := by
  obtain ⟨b, hb_mem, hb_comp⟩ := isArchimedeanIdealQM_iff.1 harch
  exact hb_comp.of_isClosed_subset (isClosed_polyBasicSet eqs ineqs) fun x hx ↦
    eval_nonneg_of_mem_idealAddQuadraticModule hb_mem hx

/-! ### 2. Degree-`2k` SOS Certificates, Localizing Vectors, and Moment–SOS Weak Duality -/

/-- Degree-`2k` truncation `Ideal(eqs)_{2k} + QM[ineqs]_{2k}` of `Ideal(eqs) + QM[ineqs]`, with
equality multipliers of total degree `≤ 2k - deg(h)` and SOS multipliers of half-degree
`≤ k - polyHalfDegree g`. -/
def IsDegreeBoundedIdealQMMem {σ : Type*} (k : ℕ) (eqs ineqs : Set (MvPolynomial σ ℝ))
    (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (l₁ : ℕ) (h₁ : Fin l₁ → eqs) (r₁ : Fin l₁ → MvPolynomial σ ℝ)
    (l₂ : ℕ) (h₂ : Fin l₂ → ineqs) (σ₂ : Fin l₂ → MvPolynomial σ ℝ)
    (σ₀ : MvPolynomial σ ℝ),
    IsBoundedDegreeSOS k σ₀ ∧
      (∀ a, (h₁ a).val.totalDegree ≤ 2 * k ∧
        (r₁ a).totalDegree ≤ 2 * k - (h₁ a).val.totalDegree) ∧
      (∀ b, (h₂ b).val.totalDegree ≤ 2 * k ∧
        IsBoundedDegreeSOS (k - polyHalfDegree (h₂ b).val) (σ₂ b)) ∧
      p = (∑ a, r₁ a * (h₁ a).val) + σ₀ + ∑ b, σ₂ b * (h₂ b).val

/-- Definitional unfolding of `Optimization.SumOfSquares.IsDegreeBoundedIdealQMMem`. -/
theorem isDegreeBoundedIdealQMMem_def {σ : Type*} (k : ℕ) (eqs ineqs : Set (MvPolynomial σ ℝ))
    (p : MvPolynomial σ ℝ) :
    IsDegreeBoundedIdealQMMem k eqs ineqs p =
      (∃ (l₁ : ℕ) (h₁ : Fin l₁ → eqs) (r₁ : Fin l₁ → MvPolynomial σ ℝ)
        (l₂ : ℕ) (h₂ : Fin l₂ → ineqs) (σ₂ : Fin l₂ → MvPolynomial σ ℝ)
        (σ₀ : MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k σ₀ ∧
          (∀ a, (h₁ a).val.totalDegree ≤ 2 * k ∧
            (r₁ a).totalDegree ≤ 2 * k - (h₁ a).val.totalDegree) ∧
          (∀ b, (h₂ b).val.totalDegree ≤ 2 * k ∧
            IsBoundedDegreeSOS (k - polyHalfDegree (h₂ b).val) (σ₂ b)) ∧
          p = (∑ a, r₁ a * (h₁ a).val) + σ₀ + ∑ b, σ₂ b * (h₂ b).val) := by
  rfl

/-- Every degree-`2k` certificate belongs to `idealAddQuadraticModule eqs ineqs`. -/
theorem IsDegreeBoundedIdealQMMem.mem_idealAddQuadraticModule {σ : Type*} {k : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    (hp : IsDegreeBoundedIdealQMMem k eqs ineqs p) :
    p ∈ idealAddQuadraticModule eqs ineqs := by
  rw [isDegreeBoundedIdealQMMem_def] at hp
  obtain ⟨l₁, h₁, r₁, l₂, h₂, σ₂, σ₀, hσ₀, _, hσ₂, rfl⟩ := hp
  refine mem_idealAddQuadraticModule_iff.2 ⟨∑ a, r₁ a * (h₁ a).val, ?_, σ₀ + ∑ b, σ₂ b * (h₂ b).val,
    ?_, by ring⟩
  · exact Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (h₁ a).property)
  · have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ineqs
    refine (AddSubmonoid.quadraticModuleClosure ineqs).add_mem
      (hqm.mem_of_isSumSq hσ₀.isSumSq) (AddSubmonoid.sum_mem _ fun b _ ↦ ?_)
    exact hqm.isSumSq_mul_mem (hσ₂ b).2.isSumSq
      (AddSubmonoid.subset_quadraticModuleClosure ineqs (h₂ b).property)

/-- Pointwise nonnegativity on `polyBasicSet eqs ineqs` from `IsDegreeBoundedIdealQMMem`. -/
theorem eval_nonneg_of_isDegreeBoundedIdealQMMem {σ : Type*} {k : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    (hp : IsDegreeBoundedIdealQMMem k eqs ineqs p) {x : σ → ℝ}
    (hx : x ∈ polyBasicSet eqs ineqs) :
    0 ≤ eval x p :=
  eval_nonneg_of_mem_idealAddQuadraticModule hp.mem_idealAddQuadraticModule hx

/-- The degree-`2k` localizing vector `𝒱_h^{(2k)}[L]` of an equality polynomial `h` under a linear
functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`, indexed by monomials of degree `≤ 2k - deg(h)`. -/
noncomputable def localizingVector {σ : Type*} (k : ℕ) (h : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : BoundedDegreeIndex σ (2 * k - h.totalDegree) → ℝ :=
  fun α ↦ L (h * monomial α.val 1)

/-- Definitional unfolding of `Optimization.SumOfSquares.localizingVector`. -/
theorem localizingVector_def {σ : Type*} (k : ℕ) (h : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingVector k h L = fun α ↦ L (h * monomial α.val 1) := by
  rfl

@[simp, grind =]
theorem localizingVector_apply {σ : Type*} (k : ℕ) (h : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (α : BoundedDegreeIndex σ (2 * k - h.totalDegree)) :
    localizingVector k h L α = L (h * monomial α.val 1) := by
  rfl

/-- `localizingVector k h L = 0` iff `L (h * q) = 0` for every polynomial `q` of total degree at
most `2 * k - h.totalDegree`. -/
theorem localizingVector_eq_zero_iff {σ : Type*} {k : ℕ} {h : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    localizingVector k h L = 0 ↔
      ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ 2 * k - h.totalDegree → L (h * q) = 0 := by
  rw [funext_iff, forall_mul_eq_zero_iff_monomial]
  exact forall_congr' fun α ↦ by simp

/-- A linear functional `L` is moment-feasible of order `k` for `(eqs, ineqs)` if `L 1 = 1`,
`momentMatrix k L` is positive semidefinite, `localizingVector k h L = 0` for all `h ∈ eqs` with
`deg(h) ≤ 2k`, and `localizingMatrix (k - polyHalfDegree g) g L` is PSD for all `g ∈ ineqs` with
`deg(g) ≤ 2k`. -/
def IsMomentRelaxationFeasible {σ : Type*} (k : ℕ)
    (eqs ineqs : Set (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧
    (momentMatrix k L).PosSemidef ∧
    (∀ h ∈ eqs, h.totalDegree ≤ 2 * k → localizingVector k h L = 0) ∧
    (∀ g ∈ ineqs, g.totalDegree ≤ 2 * k →
      (localizingMatrix (k - polyHalfDegree g) g L).PosSemidef)

/-- Definitional unfolding of `Optimization.SumOfSquares.IsMomentRelaxationFeasible`. -/
theorem isMomentRelaxationFeasible_def {σ : Type*} (k : ℕ)
    (eqs ineqs : Set (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsMomentRelaxationFeasible k eqs ineqs L =
      (L 1 = 1 ∧
        (momentMatrix k L).PosSemidef ∧
        (∀ h ∈ eqs, h.totalDegree ≤ 2 * k → localizingVector k h L = 0) ∧
        (∀ g ∈ ineqs, g.totalDegree ≤ 2 * k →
          (localizingMatrix (k - polyHalfDegree g) g L).PosSemidef)) := by
  rfl

@[simp, grind =]
theorem isMomentRelaxationFeasible_iff {σ : Type*} {k : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsMomentRelaxationFeasible k eqs ineqs L ↔
      L 1 = 1 ∧
        (momentMatrix k L).PosSemidef ∧
        (∀ h ∈ eqs, h.totalDegree ≤ 2 * k → localizingVector k h L = 0) ∧
        (∀ g ∈ ineqs, g.totalDegree ≤ 2 * k →
          (localizingMatrix (k - polyHalfDegree g) g L).PosSemidef) := by
  rfl

/-- Bridge embedding `IsMomentRelaxationFeasible k eqs ineqs L` into the canonical carrier
`SemialgebraicPOP.IsMomentSDPRelaxFeasible` when every equality and inequality generator has
`polyHalfDegree ≤ k`. -/
theorem isMomentSDPRelaxFeasible_of_isMomentRelaxationFeasible {σ : Type*} {k : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : IsMomentRelaxationFeasible k eqs ineqs L)
    (heqs_deg : ∀ h ∈ eqs, polyHalfDegree h ≤ k)
    (hineqs_deg : ∀ g ∈ ineqs, polyHalfDegree g ≤ k) :
    (SemialgebraicPOP.mk f (Subtype.val : eqs → MvPolynomial σ ℝ)
      (Subtype.val : ineqs → MvPolynomial σ ℝ)).IsMomentSDPRelaxFeasible k L := by
  obtain ⟨hL1, hM, hEqVan, hLocPSD⟩ := isMomentRelaxationFeasible_iff.1 hL
  rw [SemialgebraicPOP.isMomentSDPRelaxFeasible_iff]
  refine ⟨hL1, hM, fun j ↦ ?_, fun i q hq ↦ ?_⟩
  · have hg_deg : j.val.totalDegree ≤ 2 * k :=
      (totalDegree_le_two_mul_polyHalfDegree j.val).trans
        (Nat.mul_le_mul_left 2 (hineqs_deg j.val j.property))
    exact hLocPSD j.val j.property hg_deg
  · have hh_half : i.val.totalDegree ≤ 2 * polyHalfDegree i.val :=
      totalDegree_le_two_mul_polyHalfDegree i.val
    have hh_deg : i.val.totalDegree ≤ 2 * k :=
      hh_half.trans (Nat.mul_le_mul_left 2 (heqs_deg i.val i.property))
    refine (localizingVector_eq_zero_iff.1 (hEqVan i.val i.property hh_deg)) q (hq.trans ?_)
    dsimp only at hq ⊢
    omega

/-- Order monotonicity of moment relaxations: if `t ≤ k` and `L` is moment-feasible at order `k`,
then `L` is moment-feasible at order `t`. -/
theorem IsMomentRelaxationFeasible.mono {σ : Type*} [Finite σ] {t k : ℕ} (htk : t ≤ k)
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : IsMomentRelaxationFeasible k eqs ineqs L) :
    IsMomentRelaxationFeasible t eqs ineqs L := by
  obtain ⟨hL1, hM, hEq, hLoc⟩ := isMomentRelaxationFeasible_iff.1 hL
  refine isMomentRelaxationFeasible_iff.2 ⟨hL1, ?_, ?_, ?_⟩
  · rw [posSemidef_momentMatrix_iff] at hM ⊢
    exact fun p hp ↦ hM p (hp.mono htk)
  · intro h hh hdeg
    rw [localizingVector_eq_zero_iff]
    intro q hq
    exact (localizingVector_eq_zero_iff.1
      (hEq h hh (hdeg.trans (Nat.mul_le_mul_left 2 htk)))) q
      (hq.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 htk) _))
  · intro g hg hdeg
    have hpsd := hLoc g hg (hdeg.trans (Nat.mul_le_mul_left 2 htk))
    rw [posSemidef_localizingMatrix_iff] at hpsd ⊢
    exact fun p hp ↦ hpsd p (hp.mono (Nat.sub_le_sub_right htk _))

/-- Every point-evaluation Riesz functional `aeval x` on `polyBasicSet eqs ineqs` is
moment-feasible at every order `k : ℕ`. -/
theorem isMomentRelaxationFeasible_aeval {σ : Type*} [Finite σ] (k : ℕ)
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {x : σ → ℝ} (hx : x ∈ polyBasicSet eqs ineqs) :
    IsMomentRelaxationFeasible k eqs ineqs (aeval x).toLinearMap := by
  obtain ⟨hxEq, hxIneq⟩ := mem_polyBasicSet_iff.1 hx
  refine isMomentRelaxationFeasible_iff.2 ⟨by simp, posSemidef_momentMatrix_eval k x, ?_, ?_⟩
  · intro h hh _
    ext α
    simp [localizingVector_apply, hxEq h hh]
  · intro g hg _
    exact posSemidef_localizingMatrix_eval_of_nonneg _ (hxIneq g hg)

/-- **Moment–SOS Weak Duality**: if `L` is moment-feasible of order `k` for `(eqs, ineqs)` and
`f - C γ ∈ Ideal(eqs)_{2k} + QM[ineqs]_{2k}`, then `γ ≤ L f`. -/
theorem sosLowerBound_le_momentLowerBound {σ : Type*} [Finite σ] {k : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ} {γ : ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : IsMomentRelaxationFeasible k eqs ineqs L)
    (hsos : IsDegreeBoundedIdealQMMem k eqs ineqs (f - C γ)) :
    γ ≤ L f := by
  obtain ⟨hL1, hM, hEqVan, hLocPSD⟩ := isMomentRelaxationFeasible_iff.1 hL
  rw [isDegreeBoundedIdealQMMem_def] at hsos
  obtain ⟨l₁, h₁, r₁, l₂, h₂, σ₂, σ₀, hσ₀, hr₁, hσ₂, hdecomp⟩ := hsos
  have hL_nonneg : 0 ≤ L (f - C γ) := by
    rw [hdecomp, map_add, map_add, map_sum, map_sum]
    have hsum1 : ∑ a, L (r₁ a * (h₁ a).val) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [mul_comm]
      exact (localizingVector_eq_zero_iff.1
        (hEqVan (h₁ a).val (h₁ a).property (hr₁ a).1)) (r₁ a) (hr₁ a).2
    have hsum0 : 0 ≤ L σ₀ := (posSemidef_momentMatrix_iff.mp hM) σ₀ hσ₀
    have hsum2 : 0 ≤ ∑ b, L (σ₂ b * (h₂ b).val) := by
      refine Finset.sum_nonneg fun b _ ↦ ?_
      rw [mul_comm]
      exact (posSemidef_localizingMatrix_iff.mp
        (hLocPSD (h₂ b).val (h₂ b).property (hσ₂ b).1)) (σ₂ b) (hσ₂ b).2
    linarith
  have hLC : L (C γ) = γ := by
    rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
  rw [map_sub, hLC] at hL_nonneg
  linarith

/-! ### 3. Flat-Truncation Minimizer Extraction -/

/-- **Flat Truncation Minimizer Extraction (Curto–Fialkow / Nie)**: if `L` is moment-feasible of
order `k` for `(eqs, ineqs)` and satisfies `IsFlatMomentMatrix k d₀ L` where `deg(f) ≤ 2k` and
every generator in `eqs` and `ineqs` has `polyHalfDegree ≤ d₀`, then `L` decomposes as a strict
convex combination of `r = (momentMatrix k L).rank` distinct atoms in `polyBasicSet eqs ineqs`, and
whenever `L f ≤ eval x f` on `polyBasicSet eqs ineqs`, every atom globally minimizes `f`. -/
theorem exists_optimal_atoms_of_isFlatMomentMatrix {σ : Type*} [Finite σ] {k d₀ : ℕ}
    {eqs ineqs : Set (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : IsMomentRelaxationFeasible k eqs ineqs L)
    (hflat : IsFlatMomentMatrix k d₀ L)
    (hf_deg : f.totalDegree ≤ 2 * k)
    (heqs_deg : ∀ h ∈ eqs, polyHalfDegree h ≤ d₀)
    (hineqs_deg : ∀ g ∈ ineqs, polyHalfDegree g ≤ d₀)
    (hopt : ∀ x ∈ polyBasicSet eqs ineqs, L f ≤ eval x f) :
    ∃ (pts : Fin (momentMatrix k L).rank → σ → ℝ)
      (w : Fin (momentMatrix k L).rank → ℝ),
      Function.Injective pts ∧
      (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧
      (∀ i, pts i ∈ polyBasicSet eqs ineqs) ∧
      (∀ i, IsMinOn (fun x ↦ eval x f) (polyBasicSet eqs ineqs) (pts i)) := by
  let P : SemialgebraicPOP σ eqs ineqs := ⟨f, Subtype.val, Subtype.val⟩
  have hfeas : P.IsMomentSDPRelaxFeasible k L :=
    isMomentSDPRelaxFeasible_of_isMomentRelaxationFeasible hL
      (fun h hh ↦ (heqs_deg h hh).trans hflat.2.1)
      (fun g hg ↦ (hineqs_deg g hg).trans hflat.2.1)
  obtain ⟨pts, w, hpts_inj, hw_pos, hw_sum1, hrep, hpts_pop⟩ :=
    P.exists_feasible_atoms_of_isFlatMomentMatrix hflat.2.1 le_rfl
      (fun i ↦ heqs_deg i.val i.property) (fun j ↦ hineqs_deg j.val j.property) hfeas hflat
  have hpts_mem : ∀ i, pts i ∈ polyBasicSet eqs ineqs := fun i ↦
    let h := (SemialgebraicPOP.mem_popFeasibleSet_iff.mp (hpts_pop i))
    mem_polyBasicSet_iff.mpr ⟨fun _ hh ↦ h.1 ⟨_, hh⟩, fun _ hg ↦ h.2 ⟨_, hg⟩⟩
  have hpts_min : ∀ i, IsMinOn (fun x ↦ eval x f) (polyBasicSet eqs ineqs) (pts i) := by
    have hLf_eq : L f = ∑ i, w i * eval (pts i) f := hrep f hf_deg
    have hle_all : ∀ i, eval (pts i) f ≤ L f := fun i ↦ by
      by_contra hlt
      push Not at hlt
      have hlt_j : ∀ j, w j * L f ≤ w j * eval (pts j) f := fun j ↦
        mul_le_mul_of_nonneg_left (hopt (pts j) (hpts_mem j)) (hw_pos j).le
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hlt_j j)
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hw_pos i)⟩
      rw [← Finset.sum_mul, hw_sum1, one_mul] at hsum_lt
      linarith
    exact fun i x hx ↦ (hle_all i).trans (hopt x hx)
  exact ⟨pts, w, hpts_inj, hw_pos, hw_sum1, hpts_mem, hpts_min⟩

/-- **Intermediate-Order Flat Truncation Extraction**: if `L` is moment-feasible at order `k` and
flat at an intermediate order `t ≤ k` (`IsFlatMomentMatrix t d₀ L`) with `deg(f) ≤ 2t`, then `L`
gives `r = (momentMatrix t L).rank` distinct global minimizers of `f` on
`polyBasicSet eqs ineqs`. -/
theorem exists_optimal_atoms_of_isFlatMomentMatrix_le {σ : Type*} [Finite σ] {t k d₀ : ℕ}
    (htk : t ≤ k) {eqs ineqs : Set (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : IsMomentRelaxationFeasible k eqs ineqs L)
    (hflat : IsFlatMomentMatrix t d₀ L)
    (hf_deg : f.totalDegree ≤ 2 * t)
    (heqs_deg : ∀ h ∈ eqs, polyHalfDegree h ≤ d₀)
    (hineqs_deg : ∀ g ∈ ineqs, polyHalfDegree g ≤ d₀)
    (hopt : ∀ x ∈ polyBasicSet eqs ineqs, L f ≤ eval x f) :
    ∃ (pts : Fin (momentMatrix t L).rank → σ → ℝ)
      (w : Fin (momentMatrix t L).rank → ℝ),
      Function.Injective pts ∧
      (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧
      (∀ i, pts i ∈ polyBasicSet eqs ineqs) ∧
      (∀ i, IsMinOn (fun x ↦ eval x f) (polyBasicSet eqs ineqs) (pts i)) :=
  exists_optimal_atoms_of_isFlatMomentMatrix (hL.mono htk) hflat hf_deg heqs_deg hineqs_deg hopt

/-! ### 4. Concrete Base Cases and Hypothesis Sharpness -/

/-- Exact order-1 Moment–SOS optimality on `[-1, 1]`: for `f = X 0 ^ 2 - 1` and
`ineqs = {1 - X 0 ^ 2}`, `f - C (-1) = X 0 ^ 2` lies in `IsDegreeBoundedIdealQMMem 1 ∅ ineqs` and
the point evaluation `aeval 0` achieves the matching moment bound `-1`. -/
theorem sos_moment_exact_bound_unit_interval :
    let ineqs : Set (MvPolynomial (Fin 1) ℝ) := {1 - X 0 ^ 2}
    let f : MvPolynomial (Fin 1) ℝ := X 0 ^ 2 - 1
    IsDegreeBoundedIdealQMMem 1 ∅ ineqs (f - C (-1)) ∧
      IsMomentRelaxationFeasible 1 ∅ ineqs (aeval (0 : Fin 1 → ℝ)).toLinearMap ∧
      (aeval (0 : Fin 1 → ℝ)).toLinearMap f = -1 := by
  intro ineqs f
  have hmem0 : (0 : Fin 1 → ℝ) ∈ polyBasicSet ∅ ineqs := by
    rw [mem_polyBasicSet_iff]
    refine ⟨fun _ h ↦ False.elim h, fun q hq ↦ ?_⟩
    rcases mem_singleton_iff.1 hq with rfl
    simp
  refine ⟨?_, isMomentRelaxationFeasible_aeval 1 hmem0, by simp [f]⟩
  rw [isDegreeBoundedIdealQMMem_def]
  refine ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, X 0 ^ 2, ?_,
    fun a ↦ Fin.elim0 a, fun b ↦ Fin.elim0 b, ?_⟩
  · have hdegX : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by simp
    exact isBoundedDegreeSOS_sq hdegX
  · simp [f]

/-- Sharpness of `IsArchimedeanIdealQM`: for `eqs = ∅` and `ineqs = {X 0}` on `Fin 1 → ℝ`,
`polyBasicSet ∅ {X 0} = {x | 0 ≤ x 0}` is closed and nonempty but not compact, hence
`¬ IsArchimedeanIdealQM ∅ {X 0}`. -/
theorem not_isCompact_polyBasicSet_without_archimedean :
    ¬ IsCompact (polyBasicSet (∅ : Set (MvPolynomial (Fin 1) ℝ)) {X 0}) ∧
      ¬ IsArchimedeanIdealQM (∅ : Set (MvPolynomial (Fin 1) ℝ)) {X 0} := by
  have hnot_comp : ¬ IsCompact (polyBasicSet (∅ : Set (MvPolynomial (Fin 1) ℝ)) {X 0}) := by
    intro hcomp
    have himg : IsCompact ((fun x : Fin 1 → ℝ ↦ x 0) '' polyBasicSet ∅ {X 0}) :=
      hcomp.image (continuous_apply 0)
    have heq : (fun x : Fin 1 → ℝ ↦ x 0) '' polyBasicSet ∅ {X 0} = Set.Ici (0 : ℝ) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [Set.mem_Ici] using (mem_polyBasicSet_iff.1 hx).2 (X 0) rfl
      · intro hr
        refine ⟨fun _ ↦ r, mem_polyBasicSet_iff.2 ⟨fun _ h ↦ False.elim h, ?_⟩, rfl⟩
        intro q hq
        rcases mem_singleton_iff.1 hq with rfl
        simpa using hr
    rw [heq] at himg
    obtain ⟨B, hB⟩ := himg.isBounded.subset_closedBall (0 : ℝ)
    have hmem : max 0 (B + 1) ∈ Metric.closedBall (0 : ℝ) B := hB (le_max_left 0 (B + 1))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_nonneg (le_max_left 0 (B + 1))] at hmem
    linarith [le_max_right 0 (B + 1)]
  exact ⟨hnot_comp, fun harch ↦ hnot_comp harch.isCompact_polyBasicSet⟩

end Optimization.SumOfSquares
