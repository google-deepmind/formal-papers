module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint

import PaperLib.Analysis.Spectral.JacobiOperator.Cyclicity
import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition

/-!
# Universal Spectral Measure and Cyclic-Pair Criterion for Jacobi Operators

This module combines the Borel projection-valued Lebesgue spectral decomposition of bounded
self-adjoint operators (`PaperLib.Analysis.Spectral.LebesgueDecomposition`) with two-vector
$\{\delta_0, \delta_1\}$ polynomial cyclicity of whole-line Jacobi operators
(`PaperLib.Analysis.Spectral.JacobiOperator`) to establish the universal scalar spectral measure
and cyclic-pair local purity criteria for Jacobi and discrete Schrödinger operators on
$\ell^2(\mathbb{Z}; \mathbb{C})$.

## Main declarations

- `PaperLib.JacobiOperator.jacobiSpectralPVM`, `PaperLib.JacobiOperator.jacobiScalarMeasure`,
  `PaperLib.JacobiOperator.jacobiSpectralPVM_def`,
  `PaperLib.JacobiOperator.jacobiScalarMeasure_def`,
  `PaperLib.JacobiOperator.jacobiSpectralPVM_diag`,
  `PaperLib.JacobiOperator.jacobiScalarMeasure_zero`,
  `PaperLib.JacobiOperator.instIsFiniteMeasureJacobiScalarMeasure`: real projection-valued spectral
  measure $E_{J_{a,b}}$ and diagonal scalar spectral measures $\mu_\psi$ of a whole-line Jacobi
  operator $J_{a,b}$.
- `PaperLib.JacobiOperator.topologicalClosure_span_jacobiSpectralPVM_proj_eq_top`,
  `PaperLib.JacobiOperator.jacobiSpectralPVM_proj_eq_zero_iff`: PVM-cyclicity of the canonical
  pair $\{\delta_0, \delta_1\}$ and spectral projection vanishing criterion when $a_n \ne 0$ for
  all $n \in \mathbb{Z}$.
- `PaperLib.JacobiOperator.jacobiScalarMeasure_absolutelyContinuous`,
  `PaperLib.JacobiOperator.eigenspace_ne_bot_set_eq_union_positiveSingletons`,
  `PaperLib.JacobiOperator.countable_eigenspace_ne_bot_set`: universal dominance
  $\mu_\psi \ll \mu_{\delta_0} + \mu_{\delta_1}$ and countable atom-set identification of the real
  point spectrum.
- `PaperLib.JacobiOperator.isPurelyAbsolutelyContinuousOn_jacobiSpectralPVM_iff`,
  `PaperLib.JacobiOperator.isPurelyAtomicOn_jacobiSpectralPVM_iff`: $\{\delta_0, \delta_1\}$
  cyclic-pair characterizations of local absolute continuity and local pure atomicity on Borel
  energy sets, together with `discreteSchrodinger` specializations
  `PaperLib.JacobiOperator.schrodingerSpectralPVM`,
  `PaperLib.JacobiOperator.schrodingerSpectralPVM_def`,
  `PaperLib.JacobiOperator.schrodingerScalarMeasure`,
  `PaperLib.JacobiOperator.schrodingerScalarMeasure_def`,
  `PaperLib.JacobiOperator.schrodingerSpectralPVM_diag`,
  `PaperLib.JacobiOperator.schrodingerScalarMeasure_absolutelyContinuous`,
  `PaperLib.JacobiOperator.isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_iff`, and
  `PaperLib.JacobiOperator.isPurelyAtomicOn_schrodingerSpectralPVM_iff`.
- `PaperLib.JacobiOperator.exists_not_eigenspace_set_eq_union_positiveSingletons`: sharpness
  witness showing that when $a = \mathbf{0}$ and $b = \delta_2$, the eigenvalue $1$ of
  $J_{\mathbf{0}, \delta_2}$ is missed by
  $\mathrm{At}(\mu_{\delta_0}) \cup \mathrm{At}(\mu_{\delta_1}) = \{0\}$.

Corresponds 1-to-1
:
-:
  `PaperLib.JacobiOperator.jacobiSpectralPVM`, `PaperLib.JacobiOperator.jacobiScalarMeasure`,
  `PaperLib.JacobiOperator.jacobiSpectralPVM_def`,
  `PaperLib.JacobiOperator.jacobiScalarMeasure_def`,
  `PaperLib.JacobiOperator.jacobiSpectralPVM_diag`,
  `PaperLib.JacobiOperator.jacobiScalarMeasure_zero`,
  `PaperLib.JacobiOperator.instIsFiniteMeasureJacobiScalarMeasure`.
-
  `PaperLib.JacobiOperator.topologicalClosure_span_jacobiSpectralPVM_proj_eq_top`,
  `PaperLib.JacobiOperator.jacobiSpectralPVM_proj_eq_zero_iff`.
-
  `PaperLib.JacobiOperator.jacobiScalarMeasure_absolutelyContinuous`,
  `PaperLib.JacobiOperator.eigenspace_ne_bot_set_eq_union_positiveSingletons`,
  `PaperLib.JacobiOperator.countable_eigenspace_ne_bot_set`.
-
  `PaperLib.JacobiOperator.isPurelyAbsolutelyContinuousOn_jacobiSpectralPVM_iff`,
  `PaperLib.JacobiOperator.isPurelyAtomicOn_jacobiSpectralPVM_iff`.
-:
  `PaperLib.JacobiOperator.schrodingerSpectralPVM`,
  `PaperLib.JacobiOperator.schrodingerScalarMeasure`,
  `PaperLib.JacobiOperator.schrodingerSpectralPVM_def`,
  `PaperLib.JacobiOperator.schrodingerScalarMeasure_def`,
  `PaperLib.JacobiOperator.schrodingerSpectralPVM_diag`,
  `PaperLib.JacobiOperator.schrodingerScalarMeasure_absolutelyContinuous`,
  `PaperLib.JacobiOperator.isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_iff`,
  `PaperLib.JacobiOperator.isPurelyAtomicOn_schrodingerSpectralPVM_iff`.
-
  `PaperLib.JacobiOperator.exists_not_eigenspace_set_eq_union_positiveSingletons`.

## References

- G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*,
  Math. Surveys Monogr. 72, Amer. Math. Soc., 1999, `doi:10.1090/surv/072`.
- R. Carmona and J. Lacroix, *Spectral Theory of Random Schrödinger Operators*,
  Birkhäuser, Boston, 1990, `doi:10.1007/978-1-4612-4488-2`.
- K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Grad. Texts in Math. 265, Springer, Dordrecht, 2012, `doi:10.1007/978-94-007-4753-1`.
- B. Simon and T. Wolff, *Singular continuous spectrum under rank one perturbations and
  localization for random hamiltonians*, Comm. Pure Appl. Math. 39 (1986),
  `doi:10.1002/cpa.3160390105`.
- L. A. Pastur, *Spectral properties of disordered systems in the one-body approximation*,
  Comm. Math. Phys. 75 (1980), `doi:10.1007/bf01222516`.
- W. Craig, *Pure point spectrum for discrete almost periodic Schrödinger operators*,
  Comm. Math. Phys. 90 (1983), `doi:10.1007/bf01206883`.
-/

public section

noncomputable section

open JacobiOperator MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace PaperLib.JacobiOperator

/-! ### Real Spectral Measure and Diagonal Scalar Measures of Jacobi Operators -/

/-- The Borel projection-valued spectral measure $E_{J_{a,b}}$ on $\mathbb{R}$ of the bounded
self-adjoint whole-line Jacobi operator `jacobiOperator a b` on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
def jacobiSpectralPVM (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    TauCeti.ProjValMeasure ℝ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  (jacobiOperator a b).realSpectralPVM (isSelfAdjoint_jacobiOperator a b)

/-- Definitional equality for `jacobiSpectralPVM`. -/
lemma jacobiSpectralPVM_def (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    jacobiSpectralPVM a b =
      (jacobiOperator a b).realSpectralPVM (isSelfAdjoint_jacobiOperator a b) := by
  rfl

/-- The diagonal scalar spectral measure $\mu_\psi$ on $\mathbb{R}$ of `jacobiOperator a b` at
$\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$. -/
def jacobiScalarMeasure (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) : Measure ℝ :=
  (jacobiSpectralPVM a b).diag ψ

/-- Definitional equality for `jacobiScalarMeasure`. -/
lemma jacobiScalarMeasure_def (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    jacobiScalarMeasure a b ψ = (jacobiSpectralPVM a b).diag ψ := by
  rfl

/-- The diagonal measure of `jacobiSpectralPVM a b` at `ψ` is `jacobiScalarMeasure a b ψ`. -/
@[simp, grind =]
lemma jacobiSpectralPVM_diag (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    (jacobiSpectralPVM a b).diag ψ = jacobiScalarMeasure a b ψ := by
  rfl

/-- The diagonal scalar spectral measure of `jacobiOperator a b` at the zero vector vanishes. -/
@[simp]
lemma jacobiScalarMeasure_zero (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    jacobiScalarMeasure a b 0 = 0 := by
  rw [jacobiScalarMeasure_def, TauCeti.ProjValMeasure.diag_zero]

/-- Instance recording that every diagonal scalar spectral measure `jacobiScalarMeasure a b ψ` is a
finite Borel measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureJacobiScalarMeasure (a b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) : IsFiniteMeasure (jacobiScalarMeasure a b ψ) := by
  rw [jacobiScalarMeasure_def]
  infer_instance

/-! ### $\{\delta_0, \delta_1\}$ PVM-Cyclicity and Universal Spectral Measure -/

/-- When $a_n \ne 0$ for all $n \in \mathbb{Z}$, the canonical pair
$\{\delta_0, \delta_1\} \subseteq \ell^2(\mathbb{Z}; \mathbb{C})$ is cyclic for the real spectral
projection-valued measure `jacobiSpectralPVM a b`. -/
theorem topologicalClosure_span_jacobiSpectralPVM_proj_eq_top {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) :
    (Submodule.span ℂ
      {w : lp (fun _ : ℤ ↦ ℂ) 2 |
        ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : lp (fun _ : ℤ ↦ ℂ) 2),
          v ∈ ({lp.single 2 (0 : ℤ) (1 : ℂ), lp.single 2 (1 : ℤ) (1 : ℂ)} : Set _) ∧
            w = (jacobiSpectralPVM a b).proj B hB v}).topologicalClosure = ⊤ := by
  rw [jacobiSpectralPVM_def]
  refine (jacobiOperator a b).topologicalClosure_span_realSpectralPVM_proj_eq_top_of_pow
    (isSelfAdjoint_jacobiOperator a b) ?_
  have hset :
      {w : lp (fun _ : ℤ ↦ ℂ) 2 |
        ∃ (k : ℕ) (v : lp (fun _ : ℤ ↦ ℂ) 2),
          v ∈ ({lp.single 2 (0 : ℤ) (1 : ℂ), lp.single 2 (1 : ℤ) (1 : ℂ)} : Set _) ∧
            w = (jacobiOperator a b ^ k) v} =
      ({v | ∃ k : ℕ, v = (jacobiOperator a b ^ k) (lp.single 2 (0 : ℤ) 1)} ∪
        {v | ∃ k : ℕ, v = (jacobiOperator a b ^ k) (lp.single 2 (1 : ℤ) 1)}) := by
    ext w
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨k, v, rfl | rfl, rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨k, lp.single 2 0 1, Or.inl rfl, rfl⟩
      · exact ⟨k, lp.single 2 1 1, Or.inr rfl, rfl⟩
  rw [hset]
  exact topologicalClosure_span_pow_jacobiOperator_single b ha

/-- When $a_n \ne 0$ for all $n \in \mathbb{Z}$, a Borel set $B \subseteq \mathbb{R}$ has
vanishing spectral projection `(jacobiSpectralPVM a b).proj B hB = 0` if and only if both
$\mu_{\delta_0}(B) = 0$ and $\mu_{\delta_1}(B) = 0$. -/
theorem jacobiSpectralPVM_proj_eq_zero_iff {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) {B : Set ℝ} (hB : MeasurableSet B) :
    (jacobiSpectralPVM a b).proj B hB = 0 ↔
      jacobiScalarMeasure a b (lp.single 2 (0 : ℤ) 1) B = 0 ∧
        jacobiScalarMeasure a b (lp.single 2 (1 : ℤ) 1) B = 0 := by
  rw [(jacobiSpectralPVM a b).proj_eq_zero_iff_forall_mem_diag_eq_zero
      (topologicalClosure_span_jacobiSpectralPVM_proj_eq_top b ha) hB,
    forall_mem_insert, forall_mem_singleton, jacobiSpectralPVM_diag, jacobiSpectralPVM_diag]

/-- Universal spectral measure dominance: when $a_n \ne 0$ for all $n \in \mathbb{Z}$, every
diagonal scalar spectral measure $\mu_\psi$ ($\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$) is
absolutely continuous with respect to $\mu_{\delta_0} + \mu_{\delta_1}$. -/
theorem jacobiScalarMeasure_absolutelyContinuous {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    jacobiScalarMeasure a b ψ ≪
      jacobiScalarMeasure a b (lp.single 2 (0 : ℤ) 1) +
        jacobiScalarMeasure a b (lp.single 2 (1 : ℤ) 1) := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [add_apply, add_eq_zero] at hB0
  have hproj0 : (jacobiSpectralPVM a b).proj B hB = 0 :=
    (jacobiSpectralPVM_proj_eq_zero_iff b ha hB).2 hB0
  rw [jacobiScalarMeasure_def, (jacobiSpectralPVM a b).diag_apply_eq_zero_iff hB, hproj0,
    zero_apply]

/-- When $a_n \ne 0$ for all $n \in \mathbb{Z}$, the set of real eigenvalues of `jacobiOperator a b`
coincides with the union of the atom sets of $\mu_{\delta_0}$ and $\mu_{\delta_1}$. -/
theorem eigenspace_ne_bot_set_eq_union_positiveSingletons {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) :
    {E : ℝ |
      LinearMap.ker
        (jacobiOperator a b -
          (E : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap ≠ ⊥} =
      Measure.positiveSingletons (jacobiScalarMeasure a b (lp.single 2 (0 : ℤ) 1)) ∪
        Measure.positiveSingletons (jacobiScalarMeasure a b (lp.single 2 (1 : ℤ) 1)) := by
  ext E
  simp only [mem_ofPred_eq, mem_union, Measure.mem_positiveSingletons_iff]
  have hker :
      LinearMap.ker
        (jacobiOperator a b -
          (E : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap =
        LinearMap.range
          ((jacobiSpectralPVM a b).proj {E} (measurableSet_singleton E)).toLinearMap := by
    rw [jacobiSpectralPVM_def]
    exact (jacobiOperator a b).ker_sub_smul_eq_range_realSpectralPVM_singleton
      (isSelfAdjoint_jacobiOperator a b) E
  rw [hker, Submodule.ne_bot_iff]
  have hrange_ne :
      (∃ x : lp (fun _ : ℤ ↦ ℂ) 2,
        x ∈ LinearMap.range
          ((jacobiSpectralPVM a b).proj {E} (measurableSet_singleton E)).toLinearMap ∧ x ≠ 0) ↔
        (jacobiSpectralPVM a b).proj {E} (measurableSet_singleton E) ≠ 0 := by
    constructor
    · rintro ⟨_, ⟨ψ, rfl⟩, hne⟩ h0
      exact hne (by simp [h0])
    · intro hne
      have hex : ∃ ψ, (jacobiSpectralPVM a b).proj {E} (measurableSet_singleton E) ψ ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (ContinuousLinearMap.ext h)
      obtain ⟨ψ, hψ⟩ := hex
      exact ⟨_, ⟨ψ, rfl⟩, hψ⟩
  rw [hrange_ne, Ne,
    jacobiSpectralPVM_proj_eq_zero_iff b ha (measurableSet_singleton E), not_and_or]

/-- When $a_n \ne 0$ for all $n \in \mathbb{Z}$, the set of real eigenvalues of `jacobiOperator a b`
is countable. -/
theorem countable_eigenspace_ne_bot_set {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) :
    {E : ℝ |
      LinearMap.ker
        (jacobiOperator a b -
          (E : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap ≠
            ⊥}.Countable := by
  rw [eigenspace_ne_bot_set_eq_union_positiveSingletons b ha]
  exact (Measure.countable_positiveSingletons _).union (Measure.countable_positiveSingletons _)

/-! ### Cyclic-Pair Local Spectral Purity Criteria -/

/-- Cyclic-pair criterion for local absolute continuity: when $a_n \ne 0$ for all
$n \in \mathbb{Z}$ and $U \subseteq \mathbb{R}$ is Borel measurable, `jacobiSpectralPVM a b` is
purely absolutely continuous on $U$ if and only if both $\mu_{\delta_0}|_U \ll m_{\mathrm{Leb}}$
and $\mu_{\delta_1}|_U \ll m_{\mathrm{Leb}}$. -/
theorem isPurelyAbsolutelyContinuousOn_jacobiSpectralPVM_iff {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) {U : Set ℝ} (hU : MeasurableSet U) :
    (jacobiSpectralPVM a b).IsPurelyAbsolutelyContinuousOn U ↔
      (jacobiScalarMeasure a b (lp.single 2 (0 : ℤ) 1)).restrict U ≪ volume ∧
        (jacobiScalarMeasure a b (lp.single 2 (1 : ℤ) 1)).restrict U ≪ volume := by
  rw [(jacobiSpectralPVM a b).isPurelyAbsolutelyContinuousOn_iff_forall_mem
      (topologicalClosure_span_jacobiSpectralPVM_proj_eq_top b ha) hU,
    forall_mem_insert, forall_mem_singleton, jacobiSpectralPVM_diag, jacobiSpectralPVM_diag]

/-- Cyclic-pair criterion for local pure atomicity: when $a_n \ne 0$ for all $n \in \mathbb{Z}$ and
$U \subseteq \mathbb{R}$ is Borel measurable, `jacobiSpectralPVM a b` is purely atomic on $U$ if
and only if both $\mu_{\delta_0}|_U$ and $\mu_{\delta_1}|_U$ are purely atomic. -/
theorem isPurelyAtomicOn_jacobiSpectralPVM_iff {a : lp (fun _ : ℤ ↦ ℝ) ⊤}
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ha : ∀ n : ℤ, a n ≠ 0) {U : Set ℝ} (hU : MeasurableSet U) :
    (jacobiSpectralPVM a b).IsPurelyAtomicOn U ↔
      ((jacobiScalarMeasure a b (lp.single 2 (0 : ℤ) 1)).restrict U)
          (Measure.positiveSingletons
            ((jacobiScalarMeasure a b (lp.single 2 (0 : ℤ) 1)).restrict U))ᶜ = 0 ∧
        ((jacobiScalarMeasure a b (lp.single 2 (1 : ℤ) 1)).restrict U)
          (Measure.positiveSingletons
            ((jacobiScalarMeasure a b (lp.single 2 (1 : ℤ) 1)).restrict U))ᶜ = 0 := by
  have hSc : ({lp.single 2 (0 : ℤ) (1 : ℂ), lp.single 2 (1 : ℤ) (1 : ℂ)} :
      Set (lp (fun _ : ℤ ↦ ℂ) 2)).Countable :=
    (countable_singleton _).insert _
  rw [(jacobiSpectralPVM a b).isPurelyAtomicOn_iff_forall_mem hSc
      (topologicalClosure_span_jacobiSpectralPVM_proj_eq_top b ha) hU,
    forall_mem_insert, forall_mem_singleton, jacobiSpectralPVM_diag, jacobiSpectralPVM_diag]

/-! ### Discrete Schrödinger Operator Specializations -/

/-- The Borel projection-valued spectral measure $E_{H_V}$ on $\mathbb{R}$ of the discrete
Schrödinger operator `discreteSchrodinger V` ($V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$). -/
def schrodingerSpectralPVM (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    TauCeti.ProjValMeasure ℝ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  jacobiSpectralPVM 1 V

/-- Definitional equality for `schrodingerSpectralPVM`. -/
lemma schrodingerSpectralPVM_def (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    schrodingerSpectralPVM V = jacobiSpectralPVM 1 V := by
  rfl

/-- The diagonal scalar spectral measure of `discreteSchrodinger V` at
$\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$. -/
def schrodingerScalarMeasure (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) : Measure ℝ :=
  jacobiScalarMeasure 1 V ψ

/-- Definitional equality for `schrodingerScalarMeasure`. -/
lemma schrodingerScalarMeasure_def (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    schrodingerScalarMeasure V ψ = jacobiScalarMeasure 1 V ψ := by
  rfl

/-- The diagonal measure of `schrodingerSpectralPVM V` at `ψ` is `schrodingerScalarMeasure V ψ`.
-/
@[simp, grind =]
lemma schrodingerSpectralPVM_diag (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    (schrodingerSpectralPVM V).diag ψ = schrodingerScalarMeasure V ψ := by
  rfl

/-- Universal spectral measure dominance $\mu_\psi \ll \mu_{\delta_0} + \mu_{\delta_1}$ for any
discrete Schrödinger operator `discreteSchrodinger V`. -/
theorem schrodingerScalarMeasure_absolutelyContinuous (V : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    schrodingerScalarMeasure V ψ ≪
      schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1) +
        schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) 1) :=
  jacobiScalarMeasure_absolutelyContinuous V (fun _ ↦ one_ne_zero) ψ

/-- Cyclic-pair characterization of local absolute continuity for `discreteSchrodinger V` on any
Borel set $U \subseteq \mathbb{R}$. -/
theorem isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_iff (V : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {U : Set ℝ} (hU : MeasurableSet U) :
    (schrodingerSpectralPVM V).IsPurelyAbsolutelyContinuousOn U ↔
      (schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)).restrict U ≪ volume ∧
        (schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) 1)).restrict U ≪ volume :=
  isPurelyAbsolutelyContinuousOn_jacobiSpectralPVM_iff V (fun _ ↦ one_ne_zero) hU

/-- Cyclic-pair characterization of local pure atomicity for `discreteSchrodinger V` on any Borel
set $U \subseteq \mathbb{R}$. -/
theorem isPurelyAtomicOn_schrodingerSpectralPVM_iff (V : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {U : Set ℝ} (hU : MeasurableSet U) :
    (schrodingerSpectralPVM V).IsPurelyAtomicOn U ↔
      ((schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)).restrict U)
          (Measure.positiveSingletons
            ((schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)).restrict U))ᶜ = 0 ∧
        ((schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) 1)).restrict U)
          (Measure.positiveSingletons
            ((schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) 1)).restrict U))ᶜ = 0 :=
  isPurelyAtomicOn_jacobiSpectralPVM_iff V (fun _ ↦ one_ne_zero) hU

/-! ### Sharpness Witness for Nonvanishing Off-Diagonal Hopping -/

private lemma diag_singleton_eq_zero_of_ker_sub {a b : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} {μ E : ℝ} (hne : E ≠ μ)
    (hker : ψ ∈ LinearMap.ker
      (jacobiOperator a b -
        (μ : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap) :
    jacobiScalarMeasure a b ψ {E} = 0 := by
  have hmem : ψ ∈
      LinearMap.range
        ((jacobiSpectralPVM a b).proj {μ} (measurableSet_singleton μ)).toLinearMap := by
    rw [jacobiSpectralPVM_def,
      ← (jacobiOperator a b).ker_sub_smul_eq_range_realSpectralPVM_singleton
        (isSelfAdjoint_jacobiOperator a b) μ]
    exact hker
  have hcompl : jacobiScalarMeasure a b ψ ({μ} : Set ℝ)ᶜ = 0 := by
    rw [jacobiScalarMeasure_def,
      ← (jacobiSpectralPVM a b).proj_apply_eq_self_iff_diag_compl_eq_zero
        (measurableSet_singleton μ),
      ← (jacobiSpectralPVM a b).mem_range_proj_iff (measurableSet_singleton μ)]
    exact hmem
  exact measure_mono_null (singleton_subset_iff.mpr hne) hcompl

/-- Sharpness witness for the hypothesis $\forall n,\, a_n \ne 0$: when $a = \mathbf{0}$ and
$b = \delta_2 \in \ell^\infty(\mathbb{Z}; \mathbb{R})$, $E = 1$ is a genuine eigenvalue of
`jacobiOperator 0 b` (with eigenvector $\delta_2$), whereas $\delta_0$ and $\delta_1$ lie in
$\ker(J_{\mathbf{0}, \delta_2})$ so $\mathrm{At}(\mu_{\delta_0}) \cup \mathrm{At}(\mu_{\delta_1})$
does not contain $1$. -/
theorem exists_not_eigenspace_set_eq_union_positiveSingletons :
    ∃ b : lp (fun _ : ℤ ↦ ℝ) ⊤,
      {E : ℝ |
        LinearMap.ker
          (jacobiOperator 0 b -
            (E : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap ≠ ⊥} ≠
        Measure.positiveSingletons (jacobiScalarMeasure 0 b (lp.single 2 (0 : ℤ) 1)) ∪
          Measure.positiveSingletons (jacobiScalarMeasure 0 b (lp.single 2 (1 : ℤ) 1)) := by
  let b : lp (fun _ : ℤ ↦ ℝ) ⊤ := lp.single ⊤ (2 : ℤ) (1 : ℝ)
  refine ⟨b, fun heq ↦ ?_⟩
  have hδ2_eig :
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 (2 : ℤ) (1 : ℂ) ∈
        LinearMap.ker
          (jacobiOperator 0 b -
            ((1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap := by
    rw [LinearMap.mem_ker]
    ext n
    change jacobiOperator 0 b (lp.single 2 (2 : ℤ) (1 : ℂ)) n -
      1 * lp.single (E := fun _ : ℤ ↦ ℂ) 2 (2 : ℤ) (1 : ℂ) n = 0
    rw [jacobiOperator_apply]
    by_cases hn2 : n = 2
    · subst hn2; simp [b]
    · simp [b, Pi.single_eq_of_ne hn2]
  have hδ2_ne : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (2 : ℤ) (1 : ℂ) ≠ 0 := fun h0 ↦ by
    have : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (2 : ℤ) (1 : ℂ) 2 = 0 := congr($h0 2)
    simp at this
  have h1_mem_lhs : (1 : ℝ) ∈
      {E : ℝ |
        LinearMap.ker
          (jacobiOperator 0 b -
            (E : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap ≠ ⊥} := by
    rw [mem_ofPred_eq, Submodule.ne_bot_iff]
    exact ⟨_, hδ2_eig, hδ2_ne⟩
  have hker_zero : ∀ k : ℤ, k ≠ 2 →
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ) ∈
        LinearMap.ker
          (jacobiOperator 0 b -
            ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).toLinearMap := by
    intro k hk
    rw [LinearMap.mem_ker]
    ext n
    change jacobiOperator 0 b (lp.single 2 k (1 : ℂ)) n -
      0 * lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ) n = 0
    rw [jacobiOperator_apply]
    by_cases hnk : n = k
    · subst hnk
      have hb0 : b n = 0 :=
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) ⊤ (2 : ℤ) (1 : ℝ) hk
      simp [hb0]
    · simp [Pi.single_eq_of_ne hnk]
  have h0_zero : jacobiScalarMeasure 0 b (lp.single 2 (0 : ℤ) 1) {(1 : ℝ)} = 0 :=
    diag_singleton_eq_zero_of_ker_sub one_ne_zero (hker_zero 0 (by decide))
  have h1_zero : jacobiScalarMeasure 0 b (lp.single 2 (1 : ℤ) 1) {(1 : ℝ)} = 0 :=
    diag_singleton_eq_zero_of_ker_sub one_ne_zero (hker_zero 1 (by decide))
  have h1_mem_rhs : (1 : ℝ) ∈
      Measure.positiveSingletons (jacobiScalarMeasure 0 b (lp.single 2 (0 : ℤ) 1)) ∪
        Measure.positiveSingletons (jacobiScalarMeasure 0 b (lp.single 2 (1 : ℤ) 1)) :=
    heq ▸ h1_mem_lhs
  simp [Measure.mem_positiveSingletons_iff, h0_zero, h1_zero] at h1_mem_rhs

end PaperLib.JacobiOperator
