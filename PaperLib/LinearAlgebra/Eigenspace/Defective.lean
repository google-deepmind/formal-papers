module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Semisimple

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.LinearAlgebra.Eigenspace.Dual
import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Defective, Semisimple, and Simple Eigenvalues

This module develops the theory of defective, semisimple, and simple eigenvalues for linear
endomorphisms (`Module.End`) over commutative rings and finite-dimensional vector spaces, together
with the corresponding matrix API (`Matrix`):

1. **General commutative-ring / module API**: defines `Module.End.IsDefectiveEigenvalue`
   ($E_\mu^1(f) \subsetneq E_\mu^\infty(f)$) and `Module.End.IsSemisimpleEigenvalue`
   ($\mu$ is an eigenvalue of $f$ and $E_\mu^1(f) = E_\mu^\infty(f)$) over an arbitrary commutative
   ring $R$ and $R$-module $M$. Proves unconditionally—without field or finiteness hypotheses—the
   equivalence with $E_\mu^1(f) \subsetneq E_\mu^2(f)$, existence of a length-$2$ Jordan chain
   $((f - \mu \cdot \mathrm{id}_M) h \ne 0,\, (f - \mu \cdot \mathrm{id}_M)^2 h = 0)$, failure of
   disjointness between $E_\mu^1(f)$ and $\mathrm{im}(f - \mu \cdot \mathrm{id}_M)$, the eigenvalue
   dichotomy (every eigenvalue is either defective or semisimple, and never both), absence of
   defective eigenvalues for finitely-semisimple endomorphisms, and conjugation invariance under
   `LinearEquiv.conj`.
2. **Finite-dimensional vector-space API**: defines `Module.End.IsSimpleEigenvalue`
   ($\mathrm{mult}_\mu(\chi_f) = 1$), establishes geometric-versus-algebraic multiplicity bounds and
   characterizations ($\dim_K E_\mu^1(f) \le \mathrm{mult}_\mu(\chi_f)$, with strict inequality
   iff defective and equality iff semisimple for eigenvalues), packages the 7-way equivalence
   `Module.End.isDefectiveEigenvalue_tfae` linking generalized eigenspaces, length-$2$ Jordan
   chains, eigenspace-range intersection, geometric vs. algebraic multiplicity, minimal polynomial
   root multiplicity $\ge 2$, and stabilization index $\ge 2$, characterizes defectiveness via
   non-complementarity of $E_\mu^1(f)$ and $\mathrm{im}(f - \mu \cdot \mathrm{id}_M)$, proves
   duality invariance under `LinearMap.dualMap`, and shows over an algebraically closed field that
   an endomorphism is semisimple iff it has no defective eigenvalues.
3. **Matrix API and concrete examples**: lifts the three predicates to square matrices via
   `Matrix.toLin'`, proves the length-$2$ matrix Jordan-chain characterization, the geometric vs.
   algebraic multiplicity characterization with `Matrix.charpoly`, similarity invariance under unit
   conjugation, transpose invariance over arbitrary fields, absence of defective eigenvalues for
   Hermitian matrices over `[RCLike 𝕜]`, and concrete examples for the $2 \times 2$ Jordan block
   (defective over any nontrivial commutative ring) and the $2 \times 2$ diagonal matrix
   $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ (simple, semisimple, and non-defective at $0$ and $1$).

## Main declarations

- `Module.End.IsDefectiveEigenvalue`, `Module.End.IsSemisimpleEigenvalue`,
  `Module.End.isDefectiveEigenvalue_iff_eigenspace_lt_genEigenspace_two`,
  `Module.End.isDefectiveEigenvalue_iff_exists_jordanChain_two`,
  `Module.End.isDefectiveEigenvalue_iff_not_disjoint_eigenspace_range`,
  `Module.End.IsDefectiveEigenvalue.hasEigenvalue`,
  `Module.End.HasEigenvalue.isDefectiveEigenvalue_iff_not_isSemisimpleEigenvalue`,
  `Module.End.IsFinitelySemisimple.not_isDefectiveEigenvalue`,
  `Module.End.isDefectiveEigenvalue_conj`, `Module.End.isSemisimpleEigenvalue_conj`:
  general commutative-ring theory of defective and semisimple eigenvalues.
- `Module.End.IsSimpleEigenvalue`, `Module.End.finrank_eigenspace_le_rootMultiplicity_charpoly`,
  `Module.End.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly`,
  `Module.End.isSemisimpleEigenvalue_iff_finrank_eigenspace_eq_rootMultiplicity_charpoly`,
  `Module.End.isDefectiveEigenvalue_tfae`,
  `Module.End.isDefectiveEigenvalue_iff_not_isCompl_eigenspace_range`,
  `Module.End.isDefectiveEigenvalue_dualMap_iff`,
  `Module.End.isSemisimple_iff_forall_not_isDefectiveEigenvalue`:
  finite-dimensional multiplicity, 7-way TFAE, complementarity, duality, and algebraically closed
  semisimplicity characterizations.
- `Matrix.IsDefectiveEigenvalue`, `Matrix.IsSemisimpleEigenvalue`, `Matrix.HasSimpleEigenvalue`,
  `Matrix.isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero`,
  `Matrix.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly`,
  `Matrix.isDefectiveEigenvalue_conj_units`, `Matrix.isDefectiveEigenvalue_transpose_iff`,
  `Matrix.IsHermitian.not_isDefectiveEigenvalue`, `Matrix.upperJordanBlockTwo`,
  `Matrix.isDefectiveEigenvalue_upperJordanBlockTwo`,
  `Matrix.hasSimpleEigenvalue_diagonal_zero_one_zero`,
  `Matrix.hasSimpleEigenvalue_diagonal_zero_one_one`:
  matrix spectral defectiveness API, invariance laws, Hermitian non-defectiveness, and concrete
  examples.

## References

* Gang Wu, Hong-kui Pang, *On the correction equation of the Jacobi-Davidson method*,
  arXiv:1510.01073 (2015) (source licensed under CC0 1.0).
-/

public section

namespace Module.End

/-! ### General commutative-ring API for defective and semisimple eigenvalues -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A scalar $\mu \in R$ is a *defective eigenvalue* of an $R$-linear endomorphism
$f \in \mathrm{End}_R(M)$ if its ordinary eigenspace $E_\mu^1(f)$ is strictly contained in its
maximal generalized eigenspace $E_\mu^\infty(f)$. -/
@[expose]
def IsDefectiveEigenvalue (f : End R M) (μ : R) : Prop :=
  f.eigenspace μ < f.maxGenEigenspace μ

/-- Definitional unfolding of `Module.End.IsDefectiveEigenvalue`. -/
theorem isDefectiveEigenvalue_def (f : End R M) (μ : R) :
    f.IsDefectiveEigenvalue μ ↔ f.eigenspace μ < f.maxGenEigenspace μ :=
  Iff.rfl

/-- Characterization of `Module.End.IsDefectiveEigenvalue` as strict inclusion of the eigenspace in
the maximal generalized eigenspace. -/
@[grind =]
theorem isDefectiveEigenvalue_iff (f : End R M) (μ : R) :
    f.IsDefectiveEigenvalue μ ↔ f.eigenspace μ < f.maxGenEigenspace μ :=
  Iff.rfl

/-- A scalar $\mu \in R$ is a *semisimple eigenvalue* of an $R$-linear endomorphism
$f \in \mathrm{End}_R(M)$ if $\mu$ is an eigenvalue of $f$ and its ordinary eigenspace coincides
with its maximal generalized eigenspace ($E_\mu^1(f) = E_\mu^\infty(f)$). -/
@[expose]
def IsSemisimpleEigenvalue (f : End R M) (μ : R) : Prop :=
  f.HasEigenvalue μ ∧ f.eigenspace μ = f.maxGenEigenspace μ

/-- Definitional unfolding of `Module.End.IsSemisimpleEigenvalue`. -/
theorem isSemisimpleEigenvalue_def (f : End R M) (μ : R) :
    f.IsSemisimpleEigenvalue μ ↔ f.HasEigenvalue μ ∧ f.eigenspace μ = f.maxGenEigenspace μ :=
  Iff.rfl

/-- Characterization of `Module.End.IsSemisimpleEigenvalue`. -/
@[grind =]
theorem isSemisimpleEigenvalue_iff (f : End R M) (μ : R) :
    f.IsSemisimpleEigenvalue μ ↔ f.HasEigenvalue μ ∧ f.eigenspace μ = f.maxGenEigenspace μ :=
  Iff.rfl

/-- Over an arbitrary commutative ring $R$ and $R$-module $M$, $\mu \in R$ is a defective
eigenvalue of $f \in \mathrm{End}_R(M)$ if and only if there exists a length-$2$ Jordan chain
vector $h \in M$ satisfying $(f - \mu \cdot \mathrm{id}_M) h \ne 0$ and
$(f - \mu \cdot \mathrm{id}_M)^2 h = 0$. -/
theorem isDefectiveEigenvalue_iff_exists_jordanChain_two (f : End R M) (μ : R) :
    f.IsDefectiveEigenvalue μ ↔
      ∃ h : M, (f - μ • (1 : End R M)) h ≠ 0 ∧ ((f - μ • (1 : End R M)) ^ 2) h = 0 := by
  classical
  constructor
  · intro hdef
    have hnotle : ¬ f.maxGenEigenspace μ ≤ f.eigenspace μ := hdef.not_ge
    rw [not_le_iff_exists_mem_notMem] at hnotle
    obtain ⟨x, hx_max, hx_not_eig⟩ := hnotle
    have hex : ∃ k : ℕ, ((f - μ • (1 : End R M)) ^ k) x = 0 :=
      (f.mem_maxGenEigenspace μ x).mp hx_max
    let k := Nat.find hex
    have hk : ((f - μ • (1 : End R M)) ^ k) x = 0 := Nat.find_spec hex
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      have hx0 : x = 0 := by simpa [hk0] using hk
      exact hx_not_eig (hx0 ▸ Submodule.zero_mem _)
    have hk_ne_one : k ≠ 1 := by
      intro hk1
      have h1 : (f - μ • (1 : End R M)) x = 0 := by simpa [hk1] using hk
      exact hx_not_eig (by rw [eigenspace_def, LinearMap.mem_ker]; exact h1)
    have hk_ge_two : 2 ≤ k := by omega
    refine ⟨((f - μ • (1 : End R M)) ^ (k - 2)) x, ?_, ?_⟩
    · intro hzero
      have hkm1 : ((f - μ • (1 : End R M)) ^ (k - 1)) x = 0 := by
        have hexp : k - 1 = 1 + (k - 2) := by omega
        rw [hexp, pow_add, pow_one, mul_apply_eq_comp, hzero]
      exact Nat.find_min hex (by omega : k - 1 < k) hkm1
    · rw [← mul_apply_eq_comp, ← pow_add, show 2 + (k - 2) = k by omega]
      exact hk
  · rintro ⟨h, hne, hsq⟩
    rw [isDefectiveEigenvalue_iff]
    refine lt_of_le_of_ne eigenspace_le_maxGenEigenspace fun heq ↦ hne ?_
    have hmem : h ∈ f.maxGenEigenspace μ := (f.mem_maxGenEigenspace μ h).mpr ⟨2, hsq⟩
    rw [← heq, eigenspace_def, LinearMap.mem_ker] at hmem
    exact hmem

/-- Over an arbitrary commutative ring $R$ and $R$-module $M$, $\mu \in R$ is a defective
eigenvalue of $f \in \mathrm{End}_R(M)$ if and only if $E_\mu^1(f) \subsetneq E_\mu^2(f)$. -/
theorem isDefectiveEigenvalue_iff_eigenspace_lt_genEigenspace_two (f : End R M) (μ : R) :
    f.IsDefectiveEigenvalue μ ↔ f.eigenspace μ < f.genEigenspace μ 2 := by
  constructor
  · intro hdef
    obtain ⟨h, hne, hsq⟩ := (f.isDefectiveEigenvalue_iff_exists_jordanChain_two μ).mp hdef
    refine lt_of_le_of_ne (f.eigenspace_le_genEigenspace (k := 2) (by decide)) fun heq ↦ hne ?_
    have hmem : h ∈ f.genEigenspace μ 2 := by
      rw [← Nat.cast_ofNat, mem_genEigenspace_nat, LinearMap.mem_ker]
      exact hsq
    rw [← heq, eigenspace_def, LinearMap.mem_ker] at hmem
    exact hmem
  · intro hlt
    exact lt_of_lt_of_le hlt (f.genEigenspace_le_maximal μ 2)

/-- Over an arbitrary commutative ring $R$ and $R$-module $M$, $\mu \in R$ is a defective
eigenvalue of $f \in \mathrm{End}_R(M)$ if and only if $E_\mu^1(f)$ and
$\mathrm{im}(f - \mu \cdot \mathrm{id}_M)$ are not disjoint. -/
theorem isDefectiveEigenvalue_iff_not_disjoint_eigenspace_range (f : End R M) (μ : R) :
    f.IsDefectiveEigenvalue μ ↔
      ¬ Disjoint (f.eigenspace μ) (LinearMap.range (f - μ • (1 : End R M))) := by
  rw [isDefectiveEigenvalue_iff_exists_jordanChain_two, Submodule.disjoint_def]
  push Not
  constructor
  · rintro ⟨h, hne, hsq⟩
    refine ⟨(f - μ • (1 : End R M)) h, ?_, ⟨h, rfl⟩, hne⟩
    rw [eigenspace_def, LinearMap.mem_ker, ← mul_apply_eq_comp, ← sq]
    exact hsq
  · rintro ⟨y, hy_eig, ⟨h, rfl⟩, hne⟩
    refine ⟨h, hne, ?_⟩
    rw [sq, mul_apply_eq_comp]
    rwa [eigenspace_def, LinearMap.mem_ker] at hy_eig

/-- Every defective eigenvalue of $f \in \mathrm{End}_R(M)$ is in particular an eigenvalue
of $f$. -/
theorem IsDefectiveEigenvalue.hasEigenvalue {f : End R M} {μ : R}
    (h : f.IsDefectiveEigenvalue μ) : f.HasEigenvalue μ := by
  obtain ⟨hvec, hne, hsq⟩ := (f.isDefectiveEigenvalue_iff_exists_jordanChain_two μ).mp h
  refine hasEigenvalue_of_hasEigenvector ⟨?_, hne⟩
  change (f - μ • (1 : End R M)) hvec ∈ f.eigenspace μ
  rw [eigenspace_def, LinearMap.mem_ker, ← mul_apply_eq_comp, ← sq]
  exact hsq

/-- A defective eigenvalue is never semisimple. -/
theorem IsDefectiveEigenvalue.not_isSemisimpleEigenvalue {f : End R M} {μ : R}
    (h : f.IsDefectiveEigenvalue μ) : ¬ f.IsSemisimpleEigenvalue μ :=
  fun hss ↦ h.ne hss.2

/-- A semisimple eigenvalue is never defective. -/
theorem IsSemisimpleEigenvalue.not_isDefectiveEigenvalue {f : End R M} {μ : R}
    (h : f.IsSemisimpleEigenvalue μ) : ¬ f.IsDefectiveEigenvalue μ :=
  fun hdef ↦ hdef.ne h.2

/-- For an eigenvalue $\mu$ of $f \in \mathrm{End}_R(M)$, being defective is equivalent to not
being semisimple. -/
theorem HasEigenvalue.isDefectiveEigenvalue_iff_not_isSemisimpleEigenvalue {f : End R M} {μ : R}
    (h : f.HasEigenvalue μ) :
    f.IsDefectiveEigenvalue μ ↔ ¬ f.IsSemisimpleEigenvalue μ := by
  refine ⟨IsDefectiveEigenvalue.not_isSemisimpleEigenvalue, fun hnot ↦ ?_⟩
  rw [isDefectiveEigenvalue_iff]
  exact lt_of_le_of_ne eigenspace_le_maxGenEigenspace fun heq ↦ hnot ⟨h, heq⟩

/-- Every eigenvalue $\mu$ of $f \in \mathrm{End}_R(M)$ is either defective or semisimple. -/
theorem HasEigenvalue.isDefectiveEigenvalue_or_isSemisimpleEigenvalue {f : End R M} {μ : R}
    (h : f.HasEigenvalue μ) :
    f.IsDefectiveEigenvalue μ ∨ f.IsSemisimpleEigenvalue μ := by
  rw [h.isDefectiveEigenvalue_iff_not_isSemisimpleEigenvalue]
  exact em' (f.IsSemisimpleEigenvalue μ)

/-- A finitely-semisimple endomorphism $f \in \mathrm{End}_R(M)$ has no defective eigenvalues. -/
theorem IsFinitelySemisimple.not_isDefectiveEigenvalue {f : End R M}
    (hf : f.IsFinitelySemisimple) (μ : R) : ¬ f.IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff, hf.maxGenEigenspace_eq_eigenspace μ]
  exact lt_irrefl _

end CommRing

section Conjugation

variable {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W]

/-- Conjugation by an $R$-linear equivalence preserves defective eigenvalues. -/
@[simp]
theorem isDefectiveEigenvalue_conj (e : U ≃ₗ[R] W) (f : End R U) (μ : R) :
    (e.conj f).IsDefectiveEigenvalue μ ↔ f.IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff, isDefectiveEigenvalue_iff, lt_iff_le_and_ne, lt_iff_le_and_ne,
    and_iff_right eigenspace_le_maxGenEigenspace, and_iff_right eigenspace_le_maxGenEigenspace,
    ne_eq, ne_eq, genEigenspace_conj_eq_iff e f μ 1 ⊤]

/-- Conjugation by an $R$-linear equivalence preserves semisimple eigenvalues. -/
@[simp]
theorem isSemisimpleEigenvalue_conj (e : U ≃ₗ[R] W) (f : End R U) (μ : R) :
    (e.conj f).IsSemisimpleEigenvalue μ ↔ f.IsSemisimpleEigenvalue μ := by
  rw [isSemisimpleEigenvalue_iff, isSemisimpleEigenvalue_iff, hasEigenvalue_conj_iff,
    genEigenspace_conj_eq_iff e f μ 1 ⊤]

end Conjugation

/-! ### Finite-dimensional vector-space API: multiplicities, TFAE, duality, and semisimplicity -/

section FiniteDimensional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A scalar $\mu \in K$ is a *simple eigenvalue* of an endomorphism $f \in \mathrm{End}_K(V)$ of a
finite-dimensional $K$-vector space if $\mu$ is a root of multiplicity $1$ of the characteristic
polynomial $\chi_f$. -/
@[expose]
def IsSimpleEigenvalue (f : End K V) (μ : K) : Prop :=
  f.charpoly.rootMultiplicity μ = 1

/-- Definitional unfolding of `Module.End.IsSimpleEigenvalue`. -/
theorem isSimpleEigenvalue_def (f : End K V) (μ : K) :
    f.IsSimpleEigenvalue μ ↔ f.charpoly.rootMultiplicity μ = 1 :=
  Iff.rfl

/-- Characterization of `Module.End.IsSimpleEigenvalue`. -/
@[grind =]
theorem isSimpleEigenvalue_iff (f : End K V) (μ : K) :
    f.IsSimpleEigenvalue μ ↔ f.charpoly.rootMultiplicity μ = 1 :=
  Iff.rfl

/-- A scalar $\mu \in K$ is a simple eigenvalue of $f \in \mathrm{End}_K(V)$ if and only if its
maximal generalized eigenspace has dimension $1$. -/
theorem isSimpleEigenvalue_iff_finrank_maxGenEigenspace_eq_one (f : End K V) (μ : K) :
    f.IsSimpleEigenvalue μ ↔ Module.finrank K (f.maxGenEigenspace μ) = 1 := by
  rw [isSimpleEigenvalue_iff, LinearMap.finrank_maxGenEigenspace_eq]

/-- Over a finite-dimensional vector space $V$, the geometric multiplicity $\dim_K E_\mu^1(f)$ is
at most the algebraic multiplicity $\mathrm{mult}_\mu(\chi_f)$. -/
theorem finrank_eigenspace_le_rootMultiplicity_charpoly (f : End K V) (μ : K) :
    Module.finrank K (f.eigenspace μ) ≤ f.charpoly.rootMultiplicity μ :=
  LinearMap.finrank_eigenspace_le f μ

/-- Over a finite-dimensional vector space $V$, $\mu \in K$ is a defective eigenvalue of
$f \in \mathrm{End}_K(V)$ if and only if its geometric multiplicity is strictly less than its
algebraic multiplicity: $\dim_K E_\mu^1(f) < \mathrm{mult}_\mu(\chi_f)$. -/
theorem isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly
    (f : End K V) (μ : K) :
    f.IsDefectiveEigenvalue μ ↔
      Module.finrank K (f.eigenspace μ) < f.charpoly.rootMultiplicity μ := by
  rw [isDefectiveEigenvalue_iff, ← LinearMap.finrank_maxGenEigenspace_eq]
  constructor
  · exact Submodule.finrank_lt_finrank_of_lt
  · intro hlt
    exact lt_of_le_of_ne eigenspace_le_maxGenEigenspace fun heq ↦ by
      rw [heq] at hlt
      exact lt_irrefl _ hlt

/-- Over a finite-dimensional vector space $V$, $\mu \in K$ is a semisimple eigenvalue of
$f \in \mathrm{End}_K(V)$ if and only if $\mu$ is an eigenvalue of $f$ whose geometric multiplicity
equals its algebraic multiplicity. -/
theorem isSemisimpleEigenvalue_iff_finrank_eigenspace_eq_rootMultiplicity_charpoly
    (f : End K V) (μ : K) :
    f.IsSemisimpleEigenvalue μ ↔
      f.HasEigenvalue μ ∧ Module.finrank K (f.eigenspace μ) = f.charpoly.rootMultiplicity μ := by
  rw [isSemisimpleEigenvalue_iff, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by rw [h], fun hfin ↦ ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq eigenspace_le_maxGenEigenspace hfin

/-- Every simple eigenvalue of $f \in \mathrm{End}_K(V)$ is an eigenvalue of $f$. -/
theorem IsSimpleEigenvalue.hasEigenvalue {f : End K V} {μ : K}
    (h : f.IsSimpleEigenvalue μ) : f.HasEigenvalue μ := by
  have hmax : f.maxGenEigenspace μ ≠ ⊥ := by
    rw [ne_eq, ← Submodule.finrank_eq_zero,
      (f.isSimpleEigenvalue_iff_finrank_maxGenEigenspace_eq_one μ).mp h]
    exact one_ne_zero
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at hmax
  exact hasEigenvalue_of_hasGenEigenvalue hmax

/-- Every simple eigenvalue of $f \in \mathrm{End}_K(V)$ is a semisimple eigenvalue. -/
theorem IsSimpleEigenvalue.isSemisimpleEigenvalue {f : End K V} {μ : K}
    (h : f.IsSimpleEigenvalue μ) : f.IsSemisimpleEigenvalue μ := by
  have heig : f.HasEigenvalue μ := h.hasEigenvalue
  rw [isSemisimpleEigenvalue_iff_finrank_eigenspace_eq_rootMultiplicity_charpoly]
  refine ⟨heig, le_antisymm (f.finrank_eigenspace_le_rootMultiplicity_charpoly μ) ?_⟩
  have hpos : 0 < Module.finrank K (f.eigenspace μ) :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp heig)
  rw [(isSimpleEigenvalue_iff f μ).mp h]
  exact hpos

/-- Every simple eigenvalue of $f \in \mathrm{End}_K(V)$ is non-defective. -/
theorem IsSimpleEigenvalue.not_isDefectiveEigenvalue {f : End K V} {μ : K}
    (h : f.IsSimpleEigenvalue μ) : ¬ f.IsDefectiveEigenvalue μ :=
  h.isSemisimpleEigenvalue.not_isDefectiveEigenvalue

/-- The eigenspace of a simple eigenvalue of $f \in \mathrm{End}_K(V)$ is $1$-dimensional. -/
theorem IsSimpleEigenvalue.finrank_eigenspace_eq_one {f : End K V} {μ : K}
    (h : f.IsSimpleEigenvalue μ) : Module.finrank K (f.eigenspace μ) = 1 := by
  have hss := (f.isSemisimpleEigenvalue_iff_finrank_eigenspace_eq_rootMultiplicity_charpoly μ).mp
    h.isSemisimpleEigenvalue
  rw [hss.2, (isSimpleEigenvalue_iff f μ).mp h]

/-- **Seven-way equivalence for defective eigenvalues**: for an endomorphism
$f \in \mathrm{End}_K(V)$ of a finite-dimensional $K$-vector space and a scalar $\mu \in K$, the
following are equivalent:
1. $\mu$ is a defective eigenvalue of $f$ ($E_\mu^1(f) \subsetneq E_\mu^\infty(f)$);
2. $E_\mu^1(f) \subsetneq E_\mu^2(f)$;
3. there exists $h \in V$ with $(f - \mu \cdot \mathrm{id}_V) h \ne 0$ and
   $(f - \mu \cdot \mathrm{id}_V)^2 h = 0$;
4. $E_\mu^1(f)$ and $\mathrm{im}(f - \mu \cdot \mathrm{id}_V)$ are not disjoint;
5. $\dim_K E_\mu^1(f) < \mathrm{mult}_\mu(\chi_f)$;
6. $2 \le \mathrm{mult}_\mu(\mu_{K, f})$;
7. $2 \le \mathrm{ind}_\mu(f)$ (the generalized-eigenspace stabilization index at $\mu$). -/
theorem isDefectiveEigenvalue_tfae (f : End K V) (μ : K) :
    List.TFAE [
      f.IsDefectiveEigenvalue μ,
      f.eigenspace μ < f.genEigenspace μ 2,
      ∃ h : V, (f - μ • (1 : End K V)) h ≠ 0 ∧ ((f - μ • (1 : End K V)) ^ 2) h = 0,
      ¬ Disjoint (f.eigenspace μ) (LinearMap.range (f - μ • (1 : End K V))),
      Module.finrank K (f.eigenspace μ) < f.charpoly.rootMultiplicity μ,
      2 ≤ (minpoly K f).rootMultiplicity μ,
      2 ≤ f.maxGenEigenspaceIndex μ
    ] := by
  tfae_have 1 ↔ 2 := f.isDefectiveEigenvalue_iff_eigenspace_lt_genEigenspace_two μ
  tfae_have 1 ↔ 3 := f.isDefectiveEigenvalue_iff_exists_jordanChain_two μ
  tfae_have 1 ↔ 4 := f.isDefectiveEigenvalue_iff_not_disjoint_eigenspace_range μ
  tfae_have 1 ↔ 5 := f.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly μ
  tfae_have 1 ↔ 6 := by
    rw [isDefectiveEigenvalue_iff, lt_iff_le_and_ne,
      and_iff_right eigenspace_le_maxGenEigenspace, ne_eq,
      f.eigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le_one μ]
    omega
  tfae_have 6 ↔ 7 := by
    rw [f.maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly μ]
  tfae_finish

/-- Over a finite-dimensional vector space $V$, $\mu \in K$ is a defective eigenvalue of
$f \in \mathrm{End}_K(V)$ if and only if $E_\mu^1(f)$ and $\mathrm{im}(f - \mu \cdot \mathrm{id}_V)$
fail to be complementary subspaces of $V$. -/
theorem isDefectiveEigenvalue_iff_not_isCompl_eigenspace_range (f : End K V) (μ : K) :
    f.IsDefectiveEigenvalue μ ↔
      ¬ IsCompl (f.eigenspace μ) (LinearMap.range (f - μ • (1 : End K V))) := by
  rw [isDefectiveEigenvalue_iff_not_disjoint_eigenspace_range]
  refine not_congr ⟨fun hdisj ↦ ⟨hdisj, codisjoint_iff.mpr ?_⟩, IsCompl.disjoint⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (f.eigenspace μ) (LinearMap.range (f - μ • (1 : End K V)))
  have hrk := LinearMap.finrank_range_add_finrank_ker (f - μ • (1 : End K V))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  rw [← eigenspace_def] at hrk
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Over a finite-dimensional vector space $V$, $\mu \in K$ is a defective eigenvalue of the dual
endomorphism $f^*$ if and only if $\mu$ is a defective eigenvalue of $f$. -/
@[simp]
theorem isDefectiveEigenvalue_dualMap_iff (f : End K V) (μ : K) :
    IsDefectiveEigenvalue f.dualMap μ ↔ f.IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff, isDefectiveEigenvalue_iff, lt_iff_le_and_ne, lt_iff_le_and_ne,
    and_iff_right eigenspace_le_maxGenEigenspace, and_iff_right eigenspace_le_maxGenEigenspace,
    ne_eq, ne_eq, genEigenspace_dualMap_eq_iff f μ 1 ⊤]

/-- Over a finite-dimensional vector space $V$, $\mu \in K$ is a semisimple eigenvalue of the dual
endomorphism $f^*$ if and only if $\mu$ is a semisimple eigenvalue of $f$. -/
@[simp]
theorem isSemisimpleEigenvalue_dualMap_iff (f : End K V) (μ : K) :
    IsSemisimpleEigenvalue f.dualMap μ ↔ f.IsSemisimpleEigenvalue μ := by
  rw [isSemisimpleEigenvalue_iff, isSemisimpleEigenvalue_iff, hasEigenvalue_dualMap_iff,
    genEigenspace_dualMap_eq_iff f μ 1 ⊤]

/-- Over a finite-dimensional vector space $V$, $\mu \in K$ is a simple eigenvalue of the dual
endomorphism $f^*$ if and only if $\mu$ is a simple eigenvalue of $f$. -/
@[simp]
theorem isSimpleEigenvalue_dualMap_iff (f : End K V) (μ : K) :
    IsSimpleEigenvalue f.dualMap μ ↔ f.IsSimpleEigenvalue μ := by
  rw [isSimpleEigenvalue_iff_finrank_maxGenEigenspace_eq_one,
    isSimpleEigenvalue_iff_finrank_maxGenEigenspace_eq_one,
    finrank_maxGenEigenspace_dualMap]

/-- Over an algebraically closed field $K$, an endomorphism $f \in \mathrm{End}_K(V)$ of a
finite-dimensional vector space is semisimple if and only if it has no defective eigenvalues. -/
theorem isSemisimple_iff_forall_not_isDefectiveEigenvalue [IsAlgClosed K] (f : End K V) :
    f.IsSemisimple ↔ ∀ μ : K, ¬ f.IsDefectiveEigenvalue μ := by
  refine ⟨fun hf μ ↦ hf.isFinitelySemisimple.not_isDefectiveEigenvalue μ, fun hnd ↦ ?_⟩
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top ?_
  have heq : ∀ μ : K, f.eigenspace μ = f.maxGenEigenspace μ := fun μ ↦
    le_antisymm eigenspace_le_maxGenEigenspace (by
      by_contra hnotle
      exact hnd μ (lt_of_le_of_ne eigenspace_le_maxGenEigenspace fun h ↦ hnotle h.ge))
  simpa only [heq] using iSup_maxGenEigenspace_eq_top f

end FiniteDimensional

end Module.End

/-! ### Matrix API for defective, semisimple, and simple eigenvalues -/

namespace Matrix

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A scalar $\mu \in R$ is a *defective eigenvalue* of a square matrix $A \in M_n(R)$ if it is a
defective eigenvalue of the associated linear endomorphism `A.toLin'` on `n → R`. -/
@[expose]
def IsDefectiveEigenvalue (A : Matrix n n R) (μ : R) : Prop :=
  Module.End.IsDefectiveEigenvalue A.toLin' μ

/-- Definitional unfolding of `Matrix.IsDefectiveEigenvalue`. -/
theorem isDefectiveEigenvalue_def (A : Matrix n n R) (μ : R) :
    A.IsDefectiveEigenvalue μ ↔ Module.End.IsDefectiveEigenvalue A.toLin' μ :=
  Iff.rfl

/-- Characterization of `Matrix.IsDefectiveEigenvalue` via `Matrix.toLin'`. -/
theorem isDefectiveEigenvalue_iff (A : Matrix n n R) (μ : R) :
    A.IsDefectiveEigenvalue μ ↔ Module.End.IsDefectiveEigenvalue A.toLin' μ :=
  Iff.rfl

/-- A scalar $\mu \in R$ is a *semisimple eigenvalue* of a square matrix $A \in M_n(R)$ if it is a
semisimple eigenvalue of `A.toLin'`. -/
@[expose]
def IsSemisimpleEigenvalue (A : Matrix n n R) (μ : R) : Prop :=
  Module.End.IsSemisimpleEigenvalue A.toLin' μ

/-- Definitional unfolding of `Matrix.IsSemisimpleEigenvalue`. -/
theorem isSemisimpleEigenvalue_def (A : Matrix n n R) (μ : R) :
    A.IsSemisimpleEigenvalue μ ↔ Module.End.IsSemisimpleEigenvalue A.toLin' μ :=
  Iff.rfl

/-- Characterization of `Matrix.IsSemisimpleEigenvalue` via `Matrix.toLin'`. -/
theorem isSemisimpleEigenvalue_iff (A : Matrix n n R) (μ : R) :
    A.IsSemisimpleEigenvalue μ ↔ Module.End.IsSemisimpleEigenvalue A.toLin' μ :=
  Iff.rfl

private lemma mulVecLin_sub_smul_one (A : Matrix n n R) (μ : R) :
    (A - μ • (1 : Matrix n n R)).mulVecLin =
      A.mulVecLin - μ • (1 : Module.End R (n → R)) := by
  ext v i
  simp

/-- Over an arbitrary commutative ring $R$, $\mu \in R$ is a defective eigenvalue of $A \in M_n(R)$
if and only if there exists a vector $h : n \to R$ with $(A - \mu I) h \ne 0$ and
$(A - \mu I)^2 h = 0$. -/
theorem isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero (A : Matrix n n R) (μ : R) :
    A.IsDefectiveEigenvalue μ ↔
      ∃ h : n → R, (A - μ • 1) *ᵥ h ≠ 0 ∧ ((A - μ • 1) ^ 2) *ᵥ h = 0 := by
  rw [isDefectiveEigenvalue_iff, Module.End.isDefectiveEigenvalue_iff_exists_jordanChain_two]
  simp only [toLin'_apply', ← mulVecLin_sub_smul_one, ← mulVecLin_pow, mulVecLin_apply]

private def unitsToLinearEquiv (P : (Matrix n n R)ˣ) : (n → R) ≃ₗ[R] (n → R) :=
  LinearEquiv.ofLinearMap (P : Matrix n n R).toLin' ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R).toLin'
    (by simp only [toLin'_apply', ← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
    (by simp only [toLin'_apply', ← mulVecLin_mul, Units.inv_mul, mulVecLin_one])

private lemma toLin'_conj_units (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    ((P : Matrix n n R) * A * (P : Matrix n n R)⁻¹).toLin' =
      (unitsToLinearEquiv P).conj A.toLin' := by
  rw [← coe_units_inv]
  ext v i
  simp [unitsToLinearEquiv, Matrix.mulVec_mulVec]

/-- Similarity by an invertible matrix $P \in \mathrm{GL}_n(R)$ preserves defective eigenvalues. -/
@[simp]
theorem isDefectiveEigenvalue_conj_units (P : (Matrix n n R)ˣ) (A : Matrix n n R) (μ : R) :
    ((P : Matrix n n R) * A * (P : Matrix n n R)⁻¹).IsDefectiveEigenvalue μ ↔
      A.IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff, isDefectiveEigenvalue_iff, toLin'_conj_units,
    Module.End.isDefectiveEigenvalue_conj]

/-- Similarity by an invertible matrix $P \in \mathrm{GL}_n(R)$ preserves semisimple
eigenvalues. -/
@[simp]
theorem isSemisimpleEigenvalue_conj_units (P : (Matrix n n R)ˣ) (A : Matrix n n R) (μ : R) :
    ((P : Matrix n n R) * A * (P : Matrix n n R)⁻¹).IsSemisimpleEigenvalue μ ↔
      A.IsSemisimpleEigenvalue μ := by
  rw [isSemisimpleEigenvalue_iff, isSemisimpleEigenvalue_iff, toLin'_conj_units,
    Module.End.isSemisimpleEigenvalue_conj]

end CommRing

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- A scalar $\mu \in K$ is a *simple eigenvalue* of a square matrix $A \in M_n(K)$ if it is a
simple eigenvalue of `A.toLin'` (equivalently, a root of multiplicity $1$ of `A.charpoly`). -/
@[expose]
def HasSimpleEigenvalue (A : Matrix n n K) (μ : K) : Prop :=
  Module.End.IsSimpleEigenvalue A.toLin' μ

/-- Definitional unfolding of `Matrix.HasSimpleEigenvalue`. -/
theorem hasSimpleEigenvalue_def (A : Matrix n n K) (μ : K) :
    A.HasSimpleEigenvalue μ ↔ Module.End.IsSimpleEigenvalue A.toLin' μ :=
  Iff.rfl

/-- Characterization of `Matrix.HasSimpleEigenvalue` via `Matrix.charpoly`. -/
theorem hasSimpleEigenvalue_iff (A : Matrix n n K) (μ : K) :
    A.HasSimpleEigenvalue μ ↔ A.charpoly.rootMultiplicity μ = 1 := by
  rw [hasSimpleEigenvalue_def, Module.End.isSimpleEigenvalue_iff, toLin'_apply',
    charpoly_mulVecLin]

/-- Over a field $K$, $\mu \in K$ is a defective eigenvalue of $A \in M_n(K)$ if and only if the
geometric multiplicity $\dim_K \ker(A - \mu I)$ is strictly less than the algebraic multiplicity
$\mathrm{mult}_\mu(\chi_A)$. -/
theorem isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly
    (A : Matrix n n K) (μ : K) :
    A.IsDefectiveEigenvalue μ ↔
      Module.finrank K (Module.End.eigenspace A.toLin' μ) < A.charpoly.rootMultiplicity μ := by
  rw [isDefectiveEigenvalue_iff,
    Module.End.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly,
    toLin'_apply', charpoly_mulVecLin]

private lemma dotProductEquiv_conj_toLin'_transpose (A : Matrix n n K) :
    (dotProductEquiv K n).conj Aᵀ.toLin' = A.toLin'.dualMap := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ ?_
  have hdot : dotProduct (Aᵀ *ᵥ (dotProductEquiv K n).symm φ) v =
      dotProduct ((dotProductEquiv K n).symm φ) (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  change dotProduct (Aᵀ *ᵥ (dotProductEquiv K n).symm φ) v = φ (A *ᵥ v)
  rw [hdot]
  have hrec := LinearEquiv.apply_symm_apply (dotProductEquiv K n) φ
  exact LinearMap.congr_fun hrec (A *ᵥ v)

/-- Over an arbitrary field $K$, transposition preserves defective eigenvalues of square
matrices. -/
@[simp]
theorem isDefectiveEigenvalue_transpose_iff (A : Matrix n n K) (μ : K) :
    Aᵀ.IsDefectiveEigenvalue μ ↔ A.IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff, isDefectiveEigenvalue_iff,
    ← Module.End.isDefectiveEigenvalue_conj (dotProductEquiv K n),
    dotProductEquiv_conj_toLin'_transpose, Module.End.isDefectiveEigenvalue_dualMap_iff]

/-- Over an arbitrary field $K$, transposition preserves semisimple eigenvalues of square
matrices. -/
@[simp]
theorem isSemisimpleEigenvalue_transpose_iff (A : Matrix n n K) (μ : K) :
    Aᵀ.IsSemisimpleEigenvalue μ ↔ A.IsSemisimpleEigenvalue μ := by
  rw [isSemisimpleEigenvalue_iff, isSemisimpleEigenvalue_iff,
    ← Module.End.isSemisimpleEigenvalue_conj (dotProductEquiv K n),
    dotProductEquiv_conj_toLin'_transpose, Module.End.isSemisimpleEigenvalue_dualMap_iff]

/-- Over an arbitrary field $K$, transposition preserves simple eigenvalues of square matrices. -/
@[simp]
theorem hasSimpleEigenvalue_transpose_iff (A : Matrix n n K) (μ : K) :
    Aᵀ.HasSimpleEigenvalue μ ↔ A.HasSimpleEigenvalue μ := by
  rw [hasSimpleEigenvalue_iff, hasSimpleEigenvalue_iff, charpoly_transpose]

end Field

section Hermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Every Hermitian matrix over $\mathbb{R}$ or $\mathbb{C}$ (an `[RCLike 𝕜]` field) has no
defective eigenvalues. -/
theorem IsHermitian.not_isDefectiveEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) (μ : 𝕜) :
    ¬ A.IsDefectiveEigenvalue μ := by
  let U : (Matrix n n 𝕜)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  have hspec : A = (U : Matrix n n 𝕜) *
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (U : Matrix n n 𝕜)⁻¹ := by
    rw [← coe_units_inv]
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  rw [hspec, isDefectiveEigenvalue_conj_units, isDefectiveEigenvalue_iff,
    Module.End.isDefectiveEigenvalue_iff, toLin'_apply',
    maxGenEigenspace_mulVecLin_diagonal_eq_eigenspace]
  exact lt_irrefl _

end Hermitian

/-! ### Concrete examples -/

section Examples

/-- The $2 \times 2$ upper-triangular Jordan block with eigenvalue $\mu$ over a commutative ring
$R$. -/
@[expose]
def upperJordanBlockTwo {R : Type*} [CommRing R] (μ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then μ else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.upperJordanBlockTwo`. -/
theorem upperJordanBlockTwo_def {R : Type*} [CommRing R] (μ : R) :
    upperJordanBlockTwo μ =
      Matrix.of fun i j ↦ if i = j then μ else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.upperJordanBlockTwo`. -/
@[simp, grind =]
theorem upperJordanBlockTwo_apply {R : Type*} [CommRing R] (μ : R) (i j : Fin 2) :
    upperJordanBlockTwo μ i j = if i = j then μ else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Over any nontrivial commutative ring $R$, $\mu \in R$ is a defective eigenvalue of the
$2 \times 2$ Jordan block `upperJordanBlockTwo μ`. -/
theorem isDefectiveEigenvalue_upperJordanBlockTwo {R : Type*} [CommRing R] [Nontrivial R]
    (μ : R) :
    (upperJordanBlockTwo μ).IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero]
  refine ⟨![0, 1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperJordanBlockTwo_apply] at h0
  · ext i
    fin_cases i <;>
      simp [sq, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
        upperJordanBlockTwo_apply]

/-- At eigenvalue $0$, the $2 \times 2$ diagonal matrix $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ has
a simple eigenvalue. -/
theorem hasSimpleEigenvalue_diagonal_zero_one_zero :
    (diagonal (![(0 : ℚ), 1])).HasSimpleEigenvalue 0 := by
  rw [hasSimpleEigenvalue_iff, charpoly_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
    sub_zero]
  have hmul : Polynomial.X * (Polynomial.X - Polynomial.C (1 : ℚ)) =
      (Polynomial.X - Polynomial.C (0 : ℚ)) * (Polynomial.X - Polynomial.C (1 : ℚ)) := by
    simp
  have hzero : Polynomial.rootMultiplicity (0 : ℚ) (Polynomial.X - Polynomial.C (1 : ℚ)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot ↦ by
      simp [Polynomial.IsRoot] at hroot
  rw [hmul, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self, hzero]

/-- At eigenvalue $1$, the $2 \times 2$ diagonal matrix $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ has
a simple eigenvalue. -/
theorem hasSimpleEigenvalue_diagonal_zero_one_one :
    (diagonal (![(0 : ℚ), 1])).HasSimpleEigenvalue 1 := by
  rw [hasSimpleEigenvalue_iff, charpoly_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
    sub_zero]
  have hmul : Polynomial.X * (Polynomial.X - Polynomial.C (1 : ℚ)) =
      (Polynomial.X - Polynomial.C (0 : ℚ)) * (Polynomial.X - Polynomial.C (1 : ℚ)) := by
    simp
  have hzero : Polynomial.rootMultiplicity (1 : ℚ) (Polynomial.X - Polynomial.C (0 : ℚ)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot ↦ by
      simp [Polynomial.IsRoot] at hroot
  rw [hmul, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self, hzero]

/-- At eigenvalue $0$, $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ has a semisimple eigenvalue. -/
theorem isSemisimpleEigenvalue_diagonal_zero_one_zero :
    (diagonal (![(0 : ℚ), 1])).IsSemisimpleEigenvalue 0 :=
  Module.End.IsSimpleEigenvalue.isSemisimpleEigenvalue
    ((hasSimpleEigenvalue_def _ _).mp hasSimpleEigenvalue_diagonal_zero_one_zero)

/-- At eigenvalue $0$, $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ is non-defective. -/
theorem not_isDefectiveEigenvalue_diagonal_zero_one_zero :
    ¬ (diagonal (![(0 : ℚ), 1])).IsDefectiveEigenvalue 0 :=
  Module.End.IsSimpleEigenvalue.not_isDefectiveEigenvalue
    ((hasSimpleEigenvalue_def _ _).mp hasSimpleEigenvalue_diagonal_zero_one_zero)

/-- At eigenvalue $1$, $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ has a semisimple eigenvalue. -/
theorem isSemisimpleEigenvalue_diagonal_zero_one_one :
    (diagonal (![(0 : ℚ), 1])).IsSemisimpleEigenvalue 1 :=
  Module.End.IsSimpleEigenvalue.isSemisimpleEigenvalue
    ((hasSimpleEigenvalue_def _ _).mp hasSimpleEigenvalue_diagonal_zero_one_one)

/-- At eigenvalue $1$, $\mathrm{diag}(0, 1)$ over $\mathbb{Q}$ is non-defective. -/
theorem not_isDefectiveEigenvalue_diagonal_zero_one_one :
    ¬ (diagonal (![(0 : ℚ), 1])).IsDefectiveEigenvalue 1 :=
  Module.End.IsSimpleEigenvalue.not_isDefectiveEigenvalue
    ((hasSimpleEigenvalue_def _ _).mp hasSimpleEigenvalue_diagonal_zero_one_one)

end Examples

end Matrix
