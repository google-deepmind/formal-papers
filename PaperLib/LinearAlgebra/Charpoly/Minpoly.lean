module

public import PaperLib.LinearAlgebra.Charpoly.Algebraic
public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Semisimple

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.IsAdjoinRoot
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Radical Divisibility, Prime Divisors, Stabilization Multiplicities, and Squarefree Rigidity

Over an arbitrary field $K$ (with no perfection or characteristic assumptions unless stated) and a
finite-dimensional $K$-vector space $V$, the minimal polynomial $\mu_{K, f} \in K[X]$ of an
endomorphism $f \in \mathrm{End}_K(V)$ divides the characteristic polynomial $\chi_f \in K[X]$ by
Cayley–Hamilton (`LinearMap.minpoly_dvd_charpoly`). This module establishes the converse radical
divisibility and its structural consequences for prime divisors, extension roots, generalized
eigenspace stabilization, cyclicity, and semisimplicity:

1. **Cauchy–Frobenius radical divisibility and sharp Frobenius exponent**:
   strong induction on $\dim_K V$ along cyclic Krylov subspaces proves unconditionally that
   $\chi_f \mid \mu_{K, f}^{\dim_K V}$ (`Matrix.charpoly_dvd_minpoly_pow`). Choosing a vector
   whose Krylov annihilator ideal equals
   $(\mu_{K, f})$ yields the sharp Frobenius exponent bound
   $\chi_f \mid \mu_{K, f}^{\dim_K V + 1 - \deg(\mu_{K, f})}$ unconditionally (and
   $\deg(\mu_{K, f}) \ge 1$ whenever $V$ is nontrivial)
   (`LinearMap.charpoly_dvd_minpoly_pow_sub_natDegree`,
   `Matrix.charpoly_dvd_minpoly_pow_sub_natDegree`,
   `LinearMap.natDegree_minpoly_pos`).
2. **Coincidence of prime divisors and extension roots, irreducible-power rigidity, and
   generalized-eigenspace stabilization**:
   coprimality equivalence $(\chi_f, g) = 1 \iff (\mu_{K, f}, g) = 1$, coincidence of irreducible
   divisors and of roots in any integral-domain $K$-algebra $L$, power-of-irreducible rigidity
   $\chi_f = p^{\dim_K V / \deg p}$ whenever $\mu_{K, f} \mid p^k$ (giving evenness of
   $\dim_K V$ and $\chi_f = (X^2 + 1)^{\dim_K V / 2}$ for linear complex structures $f^2 + 1 = 0$
   over ordered fields such as $\mathbb{R}$), and exact stabilization of the generalized
   $\mu$-eigenspace filtration at `rootMultiplicity μ (minpoly K f)`.
3. **Squarefree and separable characteristic polynomial rigidity**:
   characterization of semisimplicity via `Squarefree (minpoly K f)` over arbitrary fields,
   3-way equivalence `Squarefree f.charpoly ↔ (Squarefree (minpoly K f) ∧ minpoly K f = f.charpoly)
   ↔ (f.IsSemisimple ∧ f.IsCyclicEnd)`, separable-polynomial counterparts, and the bidirectional
   equivalence `f.charpoly.Separable ↔ f.IsSemisimple ∧ f.IsCyclicEnd` over perfect fields.
4. **Two-dimensional separation witnesses on $\mathbb{Q} \times \mathbb{Q}$**:
   concrete operators separating semisimplicity, cyclicity, and squarefreeness/separability:
   homothety $2 \cdot \mathrm{id}$ (semisimple with separable minimal polynomial, yet neither
   cyclic nor squarefree), nilpotent Jordan shear `Module.End.jordanShear ℚ` (cyclic, yet neither
   semisimple nor squarefree, with `eigenspace 0 ≠ maxGenEigenspace 0`), and `Module.End.quarterTurn
   ℚ` (irreducible non-split separable characteristic polynomial $X^2 + 1$, simultaneously
   semisimple, cyclic, and squarefree).

## Main declarations

- `Module.End.exists_krylovAnnihilator_eq_span_minpoly`,
  `LinearMap.charpoly_dvd_minpoly_pow_sub_natDegree`,
  `Matrix.charpoly_dvd_minpoly_pow`, `Matrix.charpoly_dvd_minpoly_pow_sub_natDegree`:
  maximal-annihilator vector existence, Cauchy–Frobenius radical divisibility, and sharp Frobenius
  exponent bounds for endomorphisms and matrices.
- `LinearMap.isCoprime_charpoly_iff_isCoprime_minpoly`,
  `Matrix.isCoprime_charpoly_iff_isCoprime_minpoly`,
  `Matrix.dvd_charpoly_iff_dvd_minpoly_of_irreducible`,
  `LinearMap.aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero`,
  `Matrix.aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero`,
  `LinearMap.mem_aroots_charpoly_iff_mem_aroots_minpoly`,
  `Matrix.mem_aroots_charpoly_iff_mem_aroots_minpoly`,
  `LinearMap.isRoot_charpoly_iff_isRoot_minpoly`, `Matrix.isRoot_charpoly_iff_isRoot_minpoly`:
  coincidence of coprimality, irreducible factors, and roots in arbitrary domain $K$-algebras.
- `LinearMap.dvd_finrank_of_minpoly_dvd_pow`, `LinearMap.charpoly_eq_pow_of_minpoly_dvd_pow`,
  `LinearMap.charpoly_eq_pow_of_minpoly_eq_of_irreducible`,
  `LinearMap.even_finrank_of_sq_add_one_eq_zero`,
  `LinearMap.charpoly_eq_X_sq_add_one_pow_of_sq_add_one_eq_zero`:
  power-of-irreducible characteristic polynomial rigidity and ordered-field complex structures.
- `LinearMap.rootMultiplicity_minpoly_le_charpoly`,
  `LinearMap.rootMultiplicity_charpoly_eq_zero_iff`,
  `Module.End.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly`,
  `Module.End.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le`,
  `Module.End.maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly`,
  `Module.End.eigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le_one`:
  exact stabilization multiplicity of generalized eigenspaces.
- `Module.End.isSemisimple_iff_squarefree_minpoly`, `LinearMap.squarefree_charpoly_iff`,
  `Matrix.squarefree_charpoly_iff`, `Module.End.squarefree_charpoly_tfae`,
  `Module.End.squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd`,
  `Module.End.isCyclicEnd_of_squarefree_charpoly`, `Module.End.isSemisimple_of_squarefree_charpoly`,
  `LinearMap.separable_charpoly_iff`, `Matrix.separable_charpoly_iff`,
  `Module.End.isSemisimple_and_isCyclicEnd_of_separable_charpoly`,
  `Module.End.separable_charpoly_iff_isSemisimple_and_isCyclicEnd`:
  squarefree and separable characteristic polynomial characterizations.
- `Module.End.jordanShear`, `Module.End.two_smul_one_ratProd_witness`,
  `Module.End.jordanShear_rat_witness`, `Module.End.quarterTurn_rat_witness`:
  separation witnesses on $\mathbb{Q} \times \mathbb{Q}$.
-/

public section

open Module Polynomial

/-! ### Cauchy–Frobenius radical divisibility and sharp Frobenius exponent -/

section RadicalDivisibility

private lemma isCyclicVector_restrict_krylovSubmodule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) (v : M) :
    Module.End.IsCyclicVector (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))
      ⟨v, f.mem_krylovSubmodule_self v⟩ := by
  let g : Module.End R (f.krylovSubmodule v) :=
    f.restrict (f.krylovSubmodule_mem_invtSubmodule v)
  let v₀ : f.krylovSubmodule v := ⟨v, f.mem_krylovSubmodule_self v⟩
  rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]
  have hpow_coe : ∀ n : ℕ, ((g ^ n) v₀ : M) = (f ^ n) v := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact congr_arg f ih
  have hmem_all : ∀ p : R[X],
      (⟨aeval f p v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩⟩ :
        f.krylovSubmodule v) ∈
        Submodule.span R (Set.range fun n : ℕ ↦ (g ^ n) v₀) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (⟨aeval f (p + q) v,
          Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p + q, rfl⟩⟩ :
            f.krylovSubmodule v) =
          ⟨aeval f p v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩⟩ +
          ⟨aeval f q v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨q, rfl⟩⟩ := by
        ext
        simp
      rw [hadd]
      exact add_mem hp hq
    | monomial n a =>
      have hmon : (⟨aeval f (monomial n a) v,
          Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨monomial n a, rfl⟩⟩ :
            f.krylovSubmodule v) =
          a • (g ^ n) v₀ := by
        ext
        simp [Algebra.algebraMap_eq_smul_one, hpow_coe]
      rw [hmon]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)
  rintro ⟨x, hx⟩ -
  obtain ⟨p, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hx
  exact hmem_all p

private lemma minpoly_restrict_dvd_minpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {W : Submodule K V} (hW : ∀ x ∈ W, f x ∈ W) :
    minpoly K (f.restrict hW) ∣ minpoly K f := by
  refine minpoly.dvd K _ ?_
  ext ⟨x, hx⟩
  have hcomm : f ∘ₗ W.subtype = W.subtype ∘ₗ f.restrict hW := by
    ext y
    rfl
  have hev := LinearMap.congr_fun
    (Module.End.aeval_map_comp_of_comp_eq (σ := RingHom.id K) hcomm (minpoly K f))
    (⟨x, hx⟩ : W)
  simp [minpoly.aeval]

private lemma minpoly_mapQ_dvd_minpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {W : Submodule K V} (hW : W ≤ W.comap f) :
    minpoly K (W.mapQ W f hW) ∣ minpoly K f := by
  refine minpoly.dvd K _ ?_
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := W.mkQ_surjective q
  have hcomm : W.mapQ W f hW ∘ₗ W.mkQ = W.mkQ ∘ₗ f := by
    ext y
    rfl
  have hev := LinearMap.congr_fun
    (Module.End.aeval_map_comp_of_comp_eq (σ := RingHom.id K) hcomm (minpoly K f)) x
  simpa [minpoly.aeval] using hev

namespace Module.End

/-- Over any field $K$, every finite-dimensional $K$-vector space $V$ admits a vector $v \in V$
whose Krylov annihilator ideal equals $(\mu_{K, f})$, so that $\dim_K K_f(v) = \deg(\mu_{K, f})$
and $\chi_{f|_{K_f(v)}} = \mu_{K, f}$. -/
theorem exists_krylovAnnihilator_eq_span_minpoly {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : End K V) :
    ∃ v : V, f.krylovAnnihilator v = Ideal.span {minpoly K f} ∧
      finrank K (f.krylovSubmodule v) = (minpoly K f).natDegree ∧
      (f.restrict (f.krylovSubmodule_mem_invtSubmodule v)).charpoly = minpoly K f := by
  obtain ⟨m, hm⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator K[X] (Module.AEval' f)
  let v : V := (Module.AEval'.of f).symm m
  have hann : f.krylovAnnihilator v = Ideal.span {minpoly K f} := by
    rw [← f.ker_toSpanSingleton_aeval_of v, LinearEquiv.apply_symm_apply, hm,
      Module.AEval.annihilator_eq_ker_aeval]
    exact minpoly.ker_aeval_eq_span_minpoly K f
  have hmon : (minpoly K f).Monic := minpoly.monic (LinearMap.isIntegral f)
  have hfin : finrank K (f.krylovSubmodule v) = (minpoly K f).natDegree := by
    rw [← (f.krylovQuotientEquiv v).finrank_eq,
      ((Submodule.quotEquivOfEq _ _ hann).restrictScalars K).finrank_eq,
      finrank_quotient_span_eq_natDegree' hmon]
  have hcyc : IsCyclicVector (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))
      ⟨v, f.mem_krylovSubmodule_self v⟩ :=
    isCyclicVector_restrict_krylovSubmodule f v
  have hdeg_eq : (minpoly K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))).natDegree =
      (minpoly K f).natDegree :=
    hcyc.natDegree_minpoly_eq_finrank.trans hfin
  have hmin_eq : minpoly K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v)) = minpoly K f :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (LinearMap.isIntegral _)) hmon
      (minpoly_restrict_dvd_minpoly f (f.krylovSubmodule_mem_invtSubmodule v))
      hdeg_eq.ge).symm
  exact ⟨v, hann, hfin, hcyc.minpoly_eq_charpoly.symm.trans hmin_eq⟩

end Module.End

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a nontrivial finite-dimensional vector space $V$ over a field $K$, the minimal polynomial of
every endomorphism $f \in \mathrm{End}_K(V)$ has positive degree, so
$\dim_K V + 1 - \deg(\mu_{K, f}) \le \dim_K V$. -/
theorem natDegree_minpoly_pos [Nontrivial V] (f : Module.End K V) :
    0 < (minpoly K f).natDegree :=
  minpoly.natDegree_pos (LinearMap.isIntegral f)

/-- **Sharp Frobenius Radical Divisibility**: over an arbitrary field $K$, the characteristic
polynomial of $f \in \mathrm{End}_K(V)$ divides
$\mu_{K, f}^{\dim_K V + 1 - \deg(\mu_{K, f})}$. -/
theorem charpoly_dvd_minpoly_pow_sub_natDegree (f : Module.End K V) :
    f.charpoly ∣ (minpoly K f) ^ (finrank K V + 1 - (minpoly K f).natDegree) := by
  obtain ⟨v, -, hfin, hcharW⟩ := f.exists_krylovAnnihilator_eq_span_minpoly
  let W : Submodule K V := f.krylovSubmodule v
  have hW : W ∈ f.invtSubmodule := f.krylovSubmodule_mem_invtSubmodule v
  have hdeg_le : (minpoly K f).natDegree ≤ finrank K V := by
    simpa [f.charpoly_natDegree] using
      Polynomial.natDegree_le_of_dvd f.minpoly_dvd_charpoly f.charpoly_monic.ne_zero
  have hadd : finrank K (V ⧸ W) + (minpoly K f).natDegree = finrank K V := by
    rw [← hfin]
    exact Submodule.finrank_quotient_add_finrank W
  have hQ_dim : finrank K (V ⧸ W) = finrank K V - (minpoly K f).natDegree := by omega
  have hcharQ : (W.mapQ W f hW).charpoly ∣
      (minpoly K f) ^ (finrank K V - (minpoly K f).natDegree) := by
    rw [← hQ_dim]
    exact (charpoly_dvd_minpoly_pow (W.mapQ W f hW)).trans
      (pow_dvd_pow_of_dvd (minpoly_mapQ_dvd_minpoly f hW) _)
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hW, hcharW]
  have hexp : 1 + (finrank K V - (minpoly K f).natDegree) =
      finrank K V + 1 - (minpoly K f).natDegree := by omega
  rw [← hexp, pow_add, pow_one]
  exact mul_dvd_mul_left (minpoly K f) hcharQ

end LinearMap

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **Cauchy–Frobenius Radical Divisibility for Matrices**: over any field $K$, $\chi_A \mid
\mu_{K, A}^{|n|}$. -/
theorem charpoly_dvd_minpoly_pow (A : Matrix n n K) :
    A.charpoly ∣ (minpoly K A) ^ Fintype.card n := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin, Module.finrank_pi] using
    LinearMap.charpoly_dvd_minpoly_pow A.mulVecLin

/-- Over any field $K$ and nonempty finite index type $n$, the minimal polynomial of $A \in
\mathrm{M}_n(K)$ has positive degree. -/
theorem natDegree_minpoly_pos [Nonempty n] (A : Matrix n n K) :
    0 < (minpoly K A).natDegree := by
  rw [← Matrix.minpoly_mulVecLin]
  exact LinearMap.natDegree_minpoly_pos A.mulVecLin

/-- **Sharp Frobenius Radical Divisibility for Matrices**: over any field $K$,
$\chi_A \mid \mu_{K, A}^{|n| + 1 - \deg(\mu_{K, A})}$. -/
theorem charpoly_dvd_minpoly_pow_sub_natDegree (A : Matrix n n K) :
    A.charpoly ∣ (minpoly K A) ^ (Fintype.card n + 1 - (minpoly K A).natDegree) := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin, Module.finrank_pi] using
    LinearMap.charpoly_dvd_minpoly_pow_sub_natDegree A.mulVecLin

end Matrix

end RadicalDivisibility

/-! ### Prime divisors, coprimality, extension roots, and irreducible-power rigidity -/

section PrimeDivisorsAndRoots

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For any commutative integral domain $L$ over $K$, $\chi_f$ and $\mu_{K, f}$ have the exact same
roots in $L$. -/
theorem aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero {L : Type*} [CommRing L] [IsDomain L]
    [Algebra K L] (f : Module.End K V) (x : L) :
    aeval x f.charpoly = 0 ↔ aeval x (minpoly K f) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ aeval_eq_zero_of_dvd_aeval_eq_zero f.minpoly_dvd_charpoly h0⟩
  obtain ⟨w, hw⟩ := f.charpoly_dvd_minpoly_pow
  have hpow : (aeval x (minpoly K f)) ^ finrank K V = 0 := by
    rw [← map_pow, hw, map_mul, h0, zero_mul]
  exact IsNilpotent.eq_zero ⟨finrank K V, hpow⟩

/-- Membership in `Polynomial.aroots` over any commutative domain $K$-algebra $L$ coincides for
$\chi_f$ and $\mu_{K, f}$. -/
theorem mem_aroots_charpoly_iff_mem_aroots_minpoly {L : Type*} [CommRing L] [IsDomain L]
    [Algebra K L] (f : Module.End K V) (x : L) :
    x ∈ f.charpoly.aroots L ↔ x ∈ (minpoly K f).aroots L := by
  rw [Polynomial.mem_aroots, Polynomial.mem_aroots,
    and_iff_right f.charpoly_monic.ne_zero,
    and_iff_right (minpoly.ne_zero (LinearMap.isIntegral f)),
    aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero]

/-- A scalar $\mu \in K$ is a root of $\chi_f$ if and only if $\mu$ is a root of $\mu_{K, f}$. -/
theorem isRoot_charpoly_iff_isRoot_minpoly (f : Module.End K V) (μ : K) :
    f.charpoly.IsRoot μ ↔ (minpoly K f).IsRoot μ := by
  simpa only [Polynomial.IsRoot.def, Polynomial.coe_aeval_eq_eval] using
    aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero (L := K) f μ

private lemma eq_pow_of_monic_of_dvd_pow_of_irreducible {p q : K[X]} (hq : q.Monic)
    (hp_mon : p.Monic) (hp_irr : Irreducible p) {N : ℕ} (hdvd : q ∣ p ^ N) :
    ∃ m ≤ N, q = p ^ m := by
  obtain ⟨m, hm_le, hassoc⟩ := (dvd_prime_pow hp_irr.prime N).mp hdvd
  exact ⟨m, hm_le, Polynomial.eq_of_monic_of_associated hq (hp_mon.pow m) hassoc⟩

/-- If $p \in K[X]$ is monic irreducible and $\mu_{K, f} \mid p^k$, then $\deg p \mid \dim_K V$. -/
theorem dvd_finrank_of_minpoly_dvd_pow {f : Module.End K V} {p : K[X]} (hp_mon : p.Monic)
    (hp_irr : Irreducible p) {k : ℕ} (hdvd : minpoly K f ∣ p ^ k) :
    p.natDegree ∣ finrank K V := by
  have hchar_dvd : f.charpoly ∣ p ^ (k * finrank K V) := by
    refine f.charpoly_dvd_minpoly_pow.trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hdvd (finrank K V)
  obtain ⟨m, -, hm⟩ := eq_pow_of_monic_of_dvd_pow_of_irreducible f.charpoly_monic hp_mon hp_irr
    hchar_dvd
  refine ⟨m, ?_⟩
  have hdeg : finrank K V = m * p.natDegree := by
    rw [← f.charpoly_natDegree, hm, hp_mon.natDegree_pow]
  rw [hdeg, mul_comm]

/-- **Power-of-Irreducible Characteristic Polynomial Rigidity**: if $p \in K[X]$ is monic
irreducible and $\mu_{K, f} \mid p^k$, then $\chi_f = p^{\dim_K V / \deg p}$. -/
theorem charpoly_eq_pow_of_minpoly_dvd_pow {f : Module.End K V} {p : K[X]} (hp_mon : p.Monic)
    (hp_irr : Irreducible p) {k : ℕ} (hdvd : minpoly K f ∣ p ^ k) :
    f.charpoly = p ^ (finrank K V / p.natDegree) := by
  have hchar_dvd : f.charpoly ∣ p ^ (k * finrank K V) := by
    refine f.charpoly_dvd_minpoly_pow.trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hdvd (finrank K V)
  obtain ⟨m, -, hm⟩ := eq_pow_of_monic_of_dvd_pow_of_irreducible f.charpoly_monic hp_mon hp_irr
    hchar_dvd
  have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
  have hdeg : finrank K V = m * p.natDegree := by
    rw [← f.charpoly_natDegree, hm, hp_mon.natDegree_pow]
  rw [hm, hdeg, Nat.mul_div_cancel _ hp_pos]

/-- If $\mu_{K, f} = p$ for an irreducible polynomial $p \in K[X]$, then
$\chi_f = p^{\dim_K V / \deg p}$. -/
theorem charpoly_eq_pow_of_minpoly_eq_of_irreducible {f : Module.End K V} {p : K[X]}
    (hp_irr : Irreducible p) (hmin : minpoly K f = p) :
    f.charpoly = p ^ (finrank K V / p.natDegree) := by
  have hp_mon : p.Monic := hmin ▸ minpoly.monic (LinearMap.isIntegral f)
  exact charpoly_eq_pow_of_minpoly_dvd_pow hp_mon hp_irr (k := 1) (by rw [pow_one, hmin])

end LinearMap

namespace LinearMap

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Linear Complex Structure Dimension Parity**: over any ordered field $K$ (such as $\mathbb{R}$
or $\mathbb{Q}$), if $f \in \mathrm{End}_K(V)$ satisfies $f^2 + 1 = 0$, then $\dim_K V$ is even. -/
theorem even_finrank_of_sq_add_one_eq_zero {f : Module.End K V} (hf : f ^ 2 + 1 = 0) :
    Even (finrank K V) := by
  have hp_mon : (X ^ 2 + 1 : K[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : K) (n := 2) two_ne_zero
  have hp_irr : Irreducible (X ^ 2 + 1 : K[X]) := Polynomial.irreducible_X_sq_add_one K
  have hdvd : minpoly K f ∣ (X ^ 2 + 1) ^ 1 := by
    rw [pow_one]
    refine minpoly.dvd K f ?_
    simpa using hf
  have hdiv := dvd_finrank_of_minpoly_dvd_pow hp_mon hp_irr hdvd
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by simp
  rw [hdeg] at hdiv
  exact even_iff_two_dvd.mpr hdiv

/-- **Characteristic Polynomial of a Linear Complex Structure**: over any ordered field $K$ (such
as $\mathbb{R}$ or $\mathbb{Q}$), if $f \in \mathrm{End}_K(V)$ satisfies $f^2 + 1 = 0$, then
$\chi_f = (X^2 + 1)^{\dim_K V / 2}$. -/
theorem charpoly_eq_X_sq_add_one_pow_of_sq_add_one_eq_zero {f : Module.End K V}
    (hf : f ^ 2 + 1 = 0) :
    f.charpoly = (X ^ 2 + 1) ^ (finrank K V / 2) := by
  have hp_mon : (X ^ 2 + 1 : K[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : K) (n := 2) two_ne_zero
  have hp_irr : Irreducible (X ^ 2 + 1 : K[X]) := Polynomial.irreducible_X_sq_add_one K
  have hdvd : minpoly K f ∣ (X ^ 2 + 1) ^ 1 := by
    rw [pow_one]
    refine minpoly.dvd K f ?_
    simpa using hf
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by simp
  simpa [hdeg] using charpoly_eq_pow_of_minpoly_dvd_pow hp_mon hp_irr hdvd

end LinearMap

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Over any field $K$, $\chi_A$ is coprime to $g \in K[X]$ if and only if $\mu_{K, A}$ is coprime
to $g$. -/
theorem isCoprime_charpoly_iff_isCoprime_minpoly (A : Matrix n n K) (g : K[X]) :
    IsCoprime A.charpoly g ↔ IsCoprime (minpoly K A) g := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.isCoprime_charpoly_left_iff A.mulVecLin (q := g)

/-- Over any field $K$, an irreducible polynomial $q \in K[X]$ divides $\chi_A$ if and only if $q$
divides $\mu_{K, A}$. -/
theorem dvd_charpoly_iff_dvd_minpoly_of_irreducible (A : Matrix n n K) {q : K[X]}
    (hq : Irreducible q) :
    q ∣ A.charpoly ↔ q ∣ minpoly K A := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.dvd_charpoly_iff_dvd_minpoly A.mulVecLin hq

/-- Over any commutative domain $K$-algebra $L$, $\chi_A$ and $\mu_{K, A}$ have the exact same
roots in $L$. -/
theorem aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero {L : Type*} [CommRing L] [IsDomain L]
    [Algebra K L] (A : Matrix n n K) (x : L) :
    aeval x A.charpoly = 0 ↔ aeval x (minpoly K A) = 0 := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero A.mulVecLin x

/-- Membership in `Polynomial.aroots` over any commutative domain $K$-algebra $L$ coincides for
$\chi_A$ and $\mu_{K, A}$. -/
theorem mem_aroots_charpoly_iff_mem_aroots_minpoly {L : Type*} [CommRing L] [IsDomain L]
    [Algebra K L] (A : Matrix n n K) (x : L) :
    x ∈ A.charpoly.aroots L ↔ x ∈ (minpoly K A).aroots L := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.mem_aroots_charpoly_iff_mem_aroots_minpoly A.mulVecLin x

/-- A scalar $\mu \in K$ is a root of $\chi_A$ if and only if $\mu$ is a root of $\mu_{K, A}$. -/
theorem isRoot_charpoly_iff_isRoot_minpoly (A : Matrix n n K) (μ : K) :
    A.charpoly.IsRoot μ ↔ (minpoly K A).IsRoot μ := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.isRoot_charpoly_iff_isRoot_minpoly A.mulVecLin μ

end Matrix

end PrimeDivisorsAndRoots

/-! ### Exact stabilization multiplicity of generalized eigenspaces -/

section Stabilization

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For every scalar $\mu \in K$, the root multiplicity of $\mu$ in $\mu_{K, f}$ is at most its
root multiplicity in $\chi_f$ (which equals $\dim_K E_\mu^\infty(f)$). -/
theorem rootMultiplicity_minpoly_le_charpoly (f : Module.End K V) (μ : K) :
    rootMultiplicity μ (minpoly K f) ≤ rootMultiplicity μ f.charpoly :=
  Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd f.charpoly_monic.ne_zero
    f.minpoly_dvd_charpoly μ

/-- The root multiplicity of $\mu \in K$ in $\chi_f$ vanishes if and only if its root multiplicity
in $\mu_{K, f}$ vanishes. -/
theorem rootMultiplicity_charpoly_eq_zero_iff (f : Module.End K V) (μ : K) :
    rootMultiplicity μ f.charpoly = 0 ↔ rootMultiplicity μ (minpoly K f) = 0 := by
  rw [Polynomial.rootMultiplicity_eq_zero_iff, Polynomial.rootMultiplicity_eq_zero_iff]
  have hc : f.charpoly ≠ 0 := f.charpoly_monic.ne_zero
  have hm : minpoly K f ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral f)
  have hr := f.isRoot_charpoly_iff_isRoot_minpoly μ
  tauto

end LinearMap

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Generalized-Eigenspace Stabilization at `rootMultiplicity μ (minpoly K f)`**: over any field
$K$, the maximal generalized $\mu$-eigenspace $E_\mu^\infty(f)$ equals
$E_\mu^{\mathrm{mult}_\mu(\mu_{K, f})}(f)$. -/
theorem maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly (f : End K V) (μ : K) :
    f.maxGenEigenspace μ = f.genEigenspace μ (rootMultiplicity μ (minpoly K f)) := by
  refine le_antisymm ?_ (f.genEigenspace_le_maximal μ _)
  have hne : minpoly K f ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral f)
  obtain ⟨q, hq_eq, hq_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K f) hne μ
  have hcop_base : IsCoprime (X - C μ) q :=
    (Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hq_ndvd
  intro x hx
  obtain ⟨s, hs⟩ := (f.mem_maxGenEigenspace μ x).mp hx
  obtain ⟨u, v, huv⟩ := (hcop_base.pow_left : IsCoprime ((X - C μ) ^ s) q)
  have hX : aeval f (X - C μ) = f - μ • (1 : End K V) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hx_eq : x = (aeval f v * aeval f q) x := by
    have h1 := LinearMap.congr_fun (congr_arg (aeval f) huv) x
    simp only [map_add, map_mul, map_pow, map_one, hX, LinearMap.add_apply,
      mul_apply_eq_comp, hs, map_zero, zero_add, one_apply_eq_self] at h1
    exact h1.symm
  rw [mem_genEigenspace_nat, LinearMap.mem_ker, hx_eq]
  have hcomm : (f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f) *
      (aeval f v * aeval f q) = aeval f v * aeval f (minpoly K f) := by
    conv_rhs => rw [hq_eq]
    rw [map_mul, map_pow, hX, ← mul_assoc, ← mul_assoc]
    congr 1
    have hc : Commute (aeval f v) ((aeval f (X - C μ)) ^ rootMultiplicity μ (minpoly K f)) := by
      rw [← map_pow, Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
    rw [← hX]
    exact hc.eq.symm
  calc ((f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f))
        ((aeval f v * aeval f q) x)
      = (((f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f)) *
          (aeval f v * aeval f q)) x := rfl
    _ = (aeval f v * aeval f (minpoly K f)) x := by rw [hcomm]
    _ = 0 := by simp [minpoly.aeval]

/-- **Exact Stabilization Threshold**: for every $k \in \mathbb{N}$, the $k$-th generalized
$\mu$-eigenspace $E_\mu^k(f)$ equals $E_\mu^\infty(f)$ if and only if
$\mathrm{mult}_\mu(\mu_{K, f}) \le k$. -/
theorem genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le (f : End K V) (μ : K)
    (k : ℕ) :
    f.genEigenspace μ k = f.maxGenEigenspace μ ↔ rootMultiplicity μ (minpoly K f) ≤ k := by
  set r := rootMultiplicity μ (minpoly K f)
  refine ⟨fun heq ↦ ?_, fun hle ↦ le_antisymm (f.genEigenspace_le_maximal μ k) ?_⟩
  · by_contra! hlt
    have hr_pos : 1 ≤ r := by omega
    have hmon : (minpoly K f).Monic := minpoly.monic (LinearMap.isIntegral f)
    obtain ⟨q, hq_eq, -⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K f) hmon.ne_zero μ
    have hsplit : (X - C μ) ^ r = (X - C μ) * (X - C μ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
    let p : K[X] := (X - C μ) ^ (r - 1) * q
    have hmul : minpoly K f = (X - C μ) * p := by
      dsimp only [p]
      rw [hq_eq, hsplit, mul_assoc]
    have hp_mon : p.Monic := by
      refine (monic_X_sub_C μ).of_mul_monic_left ?_
      rwa [← hmul]
    have hX : aeval f (X - C μ) = f - μ • (1 : End K V) := by
      simp [Algebra.algebraMap_eq_smul_one]
    have hp_aeval : aeval f p = 0 := by
      ext z
      have hz_ker : aeval f q z ∈ f.genEigenspace μ r := by
        rw [mem_genEigenspace_nat, LinearMap.mem_ker]
        have hmin_z := LinearMap.congr_fun (minpoly.aeval K f) z
        rw [hq_eq, map_mul, map_pow, hX, mul_apply_eq_comp, LinearMap.zero_apply] at hmin_z
        exact hmin_z
      have hz_k : aeval f q z ∈ f.genEigenspace μ k := by
        rwa [← f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ, ← heq] at hz_ker
      have hz_rm1 : aeval f q z ∈ f.genEigenspace μ ((r - 1 : ℕ) : ℕ∞) :=
        (f.genEigenspace μ).monotone (by exact_mod_cast (by omega : k ≤ r - 1)) hz_k
      rw [mem_genEigenspace_nat, LinearMap.mem_ker] at hz_rm1
      dsimp only [p]
      rw [map_mul, map_pow, hX, mul_apply_eq_comp, hz_rm1, LinearMap.zero_apply]
    have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd K f hp_aeval) hp_mon.ne_zero
    have hdeg_mul : (minpoly K f).natDegree = 1 + p.natDegree := by
      rw [hmul, (monic_X_sub_C μ).natDegree_mul hp_mon, natDegree_X_sub_C]
    omega
  · rw [f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ]
    exact (f.genEigenspace μ).monotone (by exact_mod_cast hle)

/-- The canonical stabilization index `f.maxGenEigenspaceIndex μ` coincides with
`rootMultiplicity μ (minpoly K f)`. -/
theorem maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly (f : End K V) (μ : K) :
    f.maxGenEigenspaceIndex μ = rootMultiplicity μ (minpoly K f) := by
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le fun m hm ↦ le_antisymm ?_ ?_
    · exact (f.genEigenspace μ).monotone (WithTop.coeOrderHom.monotone hm)
    · change f.genEigenspace μ m ≤ f.genEigenspace μ (rootMultiplicity μ (minpoly K f))
      rw [← f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ]
      exact f.genEigenspace_le_maximal μ m
  · exact (f.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le μ
      (f.maxGenEigenspaceIndex μ)).mp (f.maxGenEigenspace_eq μ).symm

/-- The ordinary $\mu$-eigenspace equals the maximal generalized $\mu$-eigenspace if and only if
$\mathrm{mult}_\mu(\mu_{K, f}) \le 1$. -/
theorem eigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le_one (f : End K V) (μ : K) :
    f.eigenspace μ = f.maxGenEigenspace μ ↔ rootMultiplicity μ (minpoly K f) ≤ 1 := by
  simpa using f.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le μ 1

end Module.End

end Stabilization

/-! ### Squarefree and separable characteristic polynomial rigidity -/

section SquarefreeAndSeparable

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over an arbitrary field $K$, an endomorphism $f \in \mathrm{End}_K(V)$ of a finite-dimensional
vector space is semisimple if and only if its minimal polynomial $\mu_{K, f}$ is squarefree. -/
theorem isSemisimple_iff_squarefree_minpoly {f : End K V} :
    f.IsSemisimple ↔ Squarefree (minpoly K f) :=
  ⟨IsSemisimple.minpoly_squarefree, fun hsq ↦
    isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval K f)⟩

end Module.End

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over any field $K$, $\chi_f$ is squarefree if and only if $\mu_{K, f}$ is squarefree and
$\mu_{K, f} = \chi_f$. -/
theorem squarefree_charpoly_iff {f : Module.End K V} :
    Squarefree f.charpoly ↔ Squarefree (minpoly K f) ∧ minpoly K f = f.charpoly := by
  refine ⟨fun hsq ↦ ⟨hsq.squarefree_of_dvd f.minpoly_dvd_charpoly, ?_⟩,
    fun ⟨hsq, heq⟩ ↦ heq ▸ hsq⟩
  obtain ⟨h, hh⟩ := f.minpoly_dvd_charpoly
  have hmon_min : (minpoly K f).Monic := minpoly.monic (LinearMap.isIntegral f)
  have hmon_h : h.Monic := hmon_min.of_mul_monic_left (hh ▸ f.charpoly_monic)
  by_cases hh_deg : h.natDegree = 0
  · rw [hh, Polynomial.eq_one_of_monic_natDegree_zero hmon_h hh_deg, mul_one]
  · obtain ⟨q, hq_irr, hq_dvd_h⟩ :=
      Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hh_deg)
    have hq_dvd_char : q ∣ f.charpoly := hq_dvd_h.trans ⟨minpoly K f, by rw [hh, mul_comm]⟩
    have hq_dvd_min : q ∣ minpoly K f :=
      (f.dvd_charpoly_iff_dvd_minpoly hq_irr).mp hq_dvd_char
    have hq_sq : q * q ∣ f.charpoly := hh ▸ mul_dvd_mul hq_dvd_min hq_dvd_h
    exact absurd (hsq q hq_sq) hq_irr.not_isUnit

/-- Over any field $K$, $\chi_f$ is separable if and only if $\mu_{K, f}$ is separable and
$\mu_{K, f} = \chi_f$. -/
theorem separable_charpoly_iff {f : Module.End K V} :
    f.charpoly.Separable ↔ (minpoly K f).Separable ∧ minpoly K f = f.charpoly :=
  ⟨fun hsep ↦
    let ⟨_, heq⟩ := squarefree_charpoly_iff.mp hsep.squarefree
    ⟨heq.symm ▸ hsep, heq⟩,
   fun ⟨hsep, heq⟩ ↦ heq ▸ hsep⟩

end LinearMap

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Over any field $K$, $\chi_A$ is squarefree if and only if $\mu_{K, A}$ is squarefree and
$\mu_{K, A} = \chi_A$. -/
theorem squarefree_charpoly_iff {A : Matrix n n K} :
    Squarefree A.charpoly ↔ Squarefree (minpoly K A) ∧ minpoly K A = A.charpoly := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.squarefree_charpoly_iff (f := A.mulVecLin)

/-- Over any field $K$, $\chi_A$ is separable if and only if $\mu_{K, A}$ is separable and
$\mu_{K, A} = \chi_A$. -/
theorem separable_charpoly_iff {A : Matrix n n K} :
    A.charpoly.Separable ↔ (minpoly K A).Separable ∧ minpoly K A = A.charpoly := by
  simpa [Matrix.charpoly_mulVecLin, Matrix.minpoly_mulVecLin] using
    LinearMap.separable_charpoly_iff (f := A.mulVecLin)

end Matrix

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over any field $K$, $\chi_f$ is squarefree if and only if $f$ is both semisimple and cyclic. -/
theorem squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd {f : End K V} :
    Squarefree f.charpoly ↔ f.IsSemisimple ∧ f.IsCyclicEnd := by
  rw [LinearMap.squarefree_charpoly_iff, isSemisimple_iff_squarefree_minpoly,
    isCyclicEnd_iff_minpoly_eq_charpoly]

/-- Three-way characterization of squarefree characteristic polynomials over an arbitrary field:
1. $\chi_f$ is squarefree;
2. $\mu_{K, f}$ is squarefree and $\mu_{K, f} = \chi_f$;
3. $f$ is semisimple and cyclic. -/
theorem squarefree_charpoly_tfae (f : End K V) : List.TFAE
    [Squarefree f.charpoly,
     Squarefree (minpoly K f) ∧ minpoly K f = f.charpoly,
     f.IsSemisimple ∧ f.IsCyclicEnd] := by
  tfae_have 1 ↔ 2 := LinearMap.squarefree_charpoly_iff
  tfae_have 1 ↔ 3 := squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd
  tfae_finish

/-- Every endomorphism with squarefree characteristic polynomial is cyclic. -/
theorem isCyclicEnd_of_squarefree_charpoly {f : End K V} (hf : Squarefree f.charpoly) :
    f.IsCyclicEnd :=
  (squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd.mp hf).2

/-- Every endomorphism with squarefree characteristic polynomial is semisimple. -/
theorem isSemisimple_of_squarefree_charpoly {f : End K V} (hf : Squarefree f.charpoly) :
    f.IsSemisimple :=
  (squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd.mp hf).1

/-- Over any field $K$, if $\chi_f$ is separable then $f$ is both semisimple and cyclic. -/
theorem isSemisimple_and_isCyclicEnd_of_separable_charpoly {f : End K V}
    (hf : f.charpoly.Separable) :
    f.IsSemisimple ∧ f.IsCyclicEnd :=
  squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd.mp hf.squarefree

/-- Over a perfect field $K$, $\chi_f$ is separable if and only if $f$ is both semisimple and
cyclic. -/
theorem separable_charpoly_iff_isSemisimple_and_isCyclicEnd [PerfectField K] {f : End K V} :
    f.charpoly.Separable ↔ f.IsSemisimple ∧ f.IsCyclicEnd := by
  rw [PerfectField.separable_iff_squarefree, squarefree_charpoly_iff_isSemisimple_and_isCyclicEnd]

end Module.End

end SquarefreeAndSeparable

/-! ### Concrete two-dimensional separation witnesses on $\mathbb{Q} \times \mathbb{Q}$ -/

section Witnesses

namespace Module.End

/-- The nilpotent Jordan shear $(x, y) \mapsto (y, 0)$ on $R \times R$ over any semiring $R$. -/
def jordanShear (R : Type*) [Semiring R] : End R (R × R) :=
  LinearMap.prod (LinearMap.snd R R R) 0

/-- Definitional expansion of `Module.End.jordanShear`. -/
theorem jordanShear_def (R : Type*) [Semiring R] :
    jordanShear R = LinearMap.prod (LinearMap.snd R R R) 0 := by rfl

/-- Evaluating `jordanShear R` on `(x, y)` gives `(y, 0)`. -/
@[simp, grind =]
theorem jordanShear_apply {R : Type*} [Semiring R] (p : R × R) :
    jordanShear R p = (p.2, 0) := by rfl

/-- The square of `jordanShear R` is $0$. -/
@[simp]
theorem jordanShear_sq (R : Type*) [Semiring R] : jordanShear R ^ 2 = 0 := by
  ext <;> simp [sq]

/-- Over any semiring $R$, $(0, 1)$ is a cyclic vector for `jordanShear R` on $R \times R$. -/
theorem isCyclicVector_jordanShear (R : Type*) [Semiring R] :
    (jordanShear R).IsCyclicVector (0, 1) := by
  rw [isCyclicVector_iff_span_eq_top, eq_top_iff]
  rintro ⟨a, b⟩ -
  have heq : (a, b) = b • ((jordanShear R ^ 0) (0, 1)) + a • ((jordanShear R ^ 1) (0, 1)) := by
    ext <;> simp
  rw [heq]
  exact add_mem (Submodule.smul_mem _ b (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ a (Submodule.subset_span ⟨1, rfl⟩))

/-- Over any semiring $R$, `jordanShear R` is a cyclic endomorphism of $R \times R$. -/
theorem isCyclicEnd_jordanShear (R : Type*) [Semiring R] : (jordanShear R).IsCyclicEnd :=
  (isCyclicVector_jordanShear R).isCyclicEnd

/-- Over any field $K$, the characteristic polynomial of `jordanShear K` is $X^2$. -/
theorem charpoly_jordanShear (K : Type*) [Field K] : (jordanShear K).charpoly = X ^ 2 := by
  have hnil : IsNilpotent (jordanShear K) := ⟨2, jordanShear_sq K⟩
  rw [hnil.charpoly_eq_X_pow_finrank, Module.finrank_prod, Module.finrank_self]

/-- Over any field $K$, the minimal polynomial of `jordanShear K` is $X^2$. -/
theorem minpoly_jordanShear (K : Type*) [Field K] : minpoly K (jordanShear K) = X ^ 2 := by
  rw [(isCyclicVector_jordanShear K).minpoly_eq_charpoly, charpoly_jordanShear]

/-- Separation witness (a) on $\mathbb{Q} \times \mathbb{Q}$: $2 \cdot \mathrm{id}$ is semisimple
with separable minimal polynomial $X - 2$ and stabilized eigenspace $E_2^1 = E_2^\infty$, yet its
characteristic polynomial $(X - 2)^2$ is not squarefree and $2 \cdot \mathrm{id}$ is not cyclic. -/
theorem two_smul_one_ratProd_witness :
    let f : End ℚ (ℚ × ℚ) := (2 : ℚ) • (1 : End ℚ (ℚ × ℚ))
    minpoly ℚ f = X - C 2 ∧
      f.charpoly = (X - C 2) ^ 2 ∧
      f.IsSemisimple ∧
      (minpoly ℚ f).Separable ∧
      f.eigenspace 2 = f.maxGenEigenspace 2 ∧
      ¬ Squarefree f.charpoly ∧
      ¬ f.IsCyclicEnd := by
  dsimp only
  set f : End ℚ (ℚ × ℚ) := (2 : ℚ) • (1 : End ℚ (ℚ × ℚ))
  have hmin : minpoly ℚ f = X - C 2 := by
    symm
    refine minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (2 : ℚ)) ?_
      (monic_X_sub_C (2 : ℚ))
    simp [f, Algebra.algebraMap_eq_smul_one]
  have hsep_min : (minpoly ℚ f).Separable := by
    rw [hmin]
    exact separable_X_sub_C
  have hss : f.IsSemisimple :=
    isSemisimple_iff_squarefree_minpoly.mpr hsep_min.squarefree
  have hchar : f.charpoly = (X - C 2) ^ 2 := by
    have hdiv := LinearMap.charpoly_eq_pow_of_minpoly_eq_of_irreducible
      (f := f) (irreducible_X_sub_C (2 : ℚ)) hmin
    rw [Module.finrank_prod, Module.finrank_self, natDegree_X_sub_C] at hdiv
    exact hdiv
  have hmult : rootMultiplicity (2 : ℚ) (minpoly ℚ f) ≤ 1 := by
    rw [hmin, rootMultiplicity_X_sub_C]
    simp
  have heig : f.eigenspace 2 = f.maxGenEigenspace 2 :=
    (f.eigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le_one 2).mpr hmult
  have hncyc : ¬ f.IsCyclicEnd := by
    rw [isCyclicEnd_iff_natDegree_minpoly_eq_finrank, hmin, natDegree_X_sub_C,
      Module.finrank_prod, Module.finrank_self]
    omega
  have hnsq : ¬ Squarefree f.charpoly :=
    fun hsq ↦ hncyc (isCyclicEnd_of_squarefree_charpoly hsq)
  exact ⟨hmin, hchar, hss, hsep_min, heig, hnsq, hncyc⟩

/-- Separation witness (b) on $\mathbb{Q} \times \mathbb{Q}$: the nilpotent Jordan shear
`jordanShear ℚ` is cyclic ($\mu = \chi = X^2$), yet $\chi$ is not squarefree, `jordanShear ℚ` is
not semisimple, $\mathrm{mult}_0(\mu) = 2$, and $E_0^1 \neq E_0^\infty$. -/
theorem jordanShear_rat_witness :
    let f : End ℚ (ℚ × ℚ) := jordanShear ℚ
    minpoly ℚ f = X ^ 2 ∧
      f.charpoly = X ^ 2 ∧
      f.IsCyclicEnd ∧
      ¬ Squarefree f.charpoly ∧
      ¬ f.IsSemisimple ∧
      rootMultiplicity 0 (minpoly ℚ f) = 2 ∧
      f.eigenspace 0 ≠ f.maxGenEigenspace 0 := by
  dsimp only
  have hmin : minpoly ℚ (jordanShear ℚ) = X ^ 2 := minpoly_jordanShear ℚ
  have hchar : (jordanShear ℚ).charpoly = X ^ 2 := charpoly_jordanShear ℚ
  have hcyc : (jordanShear ℚ).IsCyclicEnd := isCyclicEnd_jordanShear ℚ
  have hnsq_X2 : ¬ Squarefree (X ^ 2 : ℚ[X]) := fun hsq ↦
    not_isUnit_X (hsq X (by rw [sq]))
  have hnsq : ¬ Squarefree (jordanShear ℚ).charpoly := hchar ▸ hnsq_X2
  have hnss : ¬ (jordanShear ℚ).IsSemisimple := by
    rw [isSemisimple_iff_squarefree_minpoly, hmin]
    exact hnsq_X2
  have hmult : rootMultiplicity 0 (minpoly ℚ (jordanShear ℚ)) = 2 := by
    rw [hmin, rootMultiplicity_eq_natTrailingDegree']
    simp
  have hne_eig : (jordanShear ℚ).eigenspace 0 ≠ (jordanShear ℚ).maxGenEigenspace 0 := by
    rw [ne_eq,
      (jordanShear ℚ).eigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le_one 0, hmult]
    omega
  exact ⟨hmin, hchar, hcyc, hnsq, hnss, hmult, hne_eig⟩

/-- Separation witness (c) on $\mathbb{Q} \times \mathbb{Q}$: the quarter-turn rotation
`quarterTurn ℚ` has irreducible (hence non-split) separable characteristic and minimal polynomial
$X^2 + 1$, and is simultaneously semisimple, cyclic, and squarefree. -/
theorem quarterTurn_rat_witness :
    let f : End ℚ (ℚ × ℚ) := quarterTurn ℚ
    minpoly ℚ f = X ^ 2 + 1 ∧
      f.charpoly = X ^ 2 + 1 ∧
      Irreducible f.charpoly ∧
      ¬ f.charpoly.Splits ∧
      f.charpoly.Separable ∧
      Squarefree f.charpoly ∧
      f.IsSemisimple ∧
      f.IsCyclicEnd := by
  dsimp only
  have hmin : minpoly ℚ (quarterTurn ℚ) = X ^ 2 + 1 := minpoly_quarterTurn ℚ
  have hchar : (quarterTurn ℚ).charpoly = X ^ 2 + 1 := charpoly_quarterTurn ℚ
  have hirr_X2 : Irreducible (X ^ 2 + 1 : ℚ[X]) := Polynomial.irreducible_X_sq_add_one ℚ
  have hirr : Irreducible (quarterTurn ℚ).charpoly := hchar ▸ hirr_X2
  have hnsplit : ¬ (quarterTurn ℚ).charpoly.Splits := by
    rw [hchar]
    intro hsp
    have hdeg_ne : (X ^ 2 + 1 : ℚ[X]).natDegree ≠ 1 := by simp
    have hcard := hsp.natDegree_eq_card_roots
    rw [Polynomial.roots_eq_zero_of_irreducible_of_natDegree_ne_one hirr_X2 hdeg_ne] at hcard
    simp at hcard
  have hsep : (quarterTurn ℚ).charpoly.Separable := hirr.separable
  have hsq : Squarefree (quarterTurn ℚ).charpoly := hsep.squarefree
  have ⟨hss, hcyc⟩ := isSemisimple_and_isCyclicEnd_of_separable_charpoly hsep
  exact ⟨hmin, hchar, hirr, hnsplit, hsep, hsq, hss, hcyc⟩

end Module.End

end Witnesses
