module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform

import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.NumberTheory.ModularForms.Newforms.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.Newforms.MultiplicityOne
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Atkin–Lehner Splitting, Strong Multiplicity One, Analytic Conductors, and Rational Hilbert
Newforms

This module builds a self-contained interoperability bridge between classical `GL₂` newform theory
for $\Gamma_1(N)$ (Atkin–Lehner old/new decomposition, strong multiplicity one, coefficient fields,
and Iwaniec–Kowalski analytic conductors) and weight-two rational Hilbert newforms and elliptic
curve level-lowering conductors over $\mathbb{Q}$. Every theorem is proved under standard Lean
axioms without introducing any megatheorems.

1. **Atkin–Lehner old/new splitting and Petersson orthogonality**: monotonicity of
   `TauCeti.cuspFormsOldOf`, containment into `TauCeti.cuspFormsOld`, Petersson orthogonality with
   `TauCeti.cuspFormsNew`, unique direct-sum decomposition of $S_k(\Gamma_1(N))$, level-one
   vanishing/fullness, non-membership of newforms in the old subspace, pairwise Petersson
   orthogonality of distinct newforms, dimension equality with the cardinality of newforms,
   divisibility antitonicity of `TauCeti.cuspFormsOldMultiples`, and non-vanishing of Fourier
   coefficients off proper level multiples.
2. **Eigenforms, strong multiplicity one, and coefficient fields**: strong multiplicity one away
   from the level for normalized new `HeckeRing.GL2.Eigenform`s and `HeckeRing.GL2.Newform`s,
   cross-level strong multiplicity one forcing level equality, existence of an underlying newform
   for any `HeckeRing.GL2.Eigenform`, multiplicity-one proportionality in the new subspace,
   number-field finiteness and integrality of classical newform Fourier coefficients for $k \ge 2$,
   and rationality-to-integrality descent when `TauCeti.CoefficientField f = ⊥`.
3. **Iwaniec–Kowalski analytic conductor and rank**: the explicit archimedean factor
   `archimedeanConductorFactor`, sharp positivity and lower bounds, prime-power local-factor
   multiplicativity of `HeckeRing.GL2.Newform.analyticConductorAt` and
   `HeckeRing.GL2.Newform.analyticConductor`, level-scaling and ratio identities, level
   monotonicity, exact weight-two formula $q(f) = 20 N$, and invariance of both the analytic
   conductor and analytic rank under away-from-level Hecke agreement.
4. **Classical to rational Hilbert newform bridge and level-lowering divisor transport over
   $\mathbb{Q}$**: rational ideal-norm transport between $\mathcal{O}_{\mathbb{Q}}$ and
   $\mathbb{N}$, compatibility between weight-two classical newforms and rational Hilbert newforms
   (coefficient field inclusion and rational descent, Archimedean Ramanujan–Petersson transport,
   analytic conductor formula, and strong multiplicity one uniqueness), residual modularity
   norm-divisibility and rational-integer congruence transport, exact coprime squarefree
   factorization of `WeierstrassCurve.levelLoweringIdeal` and
   `WeierstrassCurve.levelLoweringFactor` over $\mathbb{Q}$, level-lowering analytic conductor
   scaling, and concrete witnesses at level $1$ and for `WeierstrassCurve.ofJ0 ℚ`.

## Main declarations

- **Section 1 (Atkin–Lehner splitting)**: `cuspFormsOldOf_mono`,
  `cuspFormsOldOf_le_cuspFormsOld`, `cuspFormsNew_le_peterssonOrthogonal_cuspFormsOldOf`,
  `cuspForms_old_new_orthogonal_disjoint`, `cuspFormsOld_eq_bot_at_level_one`,
  `cuspFormsNew_eq_top_at_level_one`, `newform_not_mem_cuspFormsOld`,
  `newform_petersson_orthogonal_of_ne`, `cuspFormsNew_finrank_eq_card_newforms`,
  `cuspFormsOldMultiples_antitone_dvd`, `newform_exists_coeff_ne_zero_not_dvd`.
- **Section 2 (Eigenforms and coefficient fields)**:
  `eigenform_strongMultiplicityOne_awayFromLevel`,
  `eigenform_eigenvalues_eq_of_agree_awayFromLevel`,
  `newform_strongMultiplicityOne_awayFromLevel`, `newform_level_eq_of_agree_awayFromLevel`,
  `newform_eigenvalue_eq_qExpansion_coeff`, `eigenform_exists_underlying_newform`,
  `newform_multiplicityOne_eq_smul`, `classicalNewform_coeffField_integrality`,
  `classicalNewform_exists_int_coeff_of_coeffField_eq_bot`,
  `classicalNewform_exists_int_eigenvalue_of_coeffField_eq_bot`.
- **Section 3 (Analytic conductor and rank)**: `archimedeanConductorFactor`,
  `archimedeanConductorFactor_def`, `archimedeanConductorFactor_ge_nine`,
  `archimedeanConductorFactor_pos`, `archimedeanConductorFactor_of_nonneg_real`,
  `archimedeanConductorFactor_one`, `archimedeanConductorFactor_zero`,
  `analyticConductorAt_eq_primeFactors_mul`, `analyticConductor_mul_primeFactors_pos`,
  `analyticConductorAt_mul_level`, `analyticConductor_ratio_eq_level_ratio`,
  `analyticConductor_mono_level`, `analyticConductor_weight_two`,
  `analyticConductor_eq_of_agree_awayFromLevel`, `analyticRank_eq_of_agree_awayFromLevel`.
- **Section 4 (Rational Hilbert newform and level-lowering bridge)**:
  `ratHeightOne_absNorm_prime`, `ratIdeal_span_absNorm`, `ratHeightOne_dvd_span_iff`,
  `ratHeightOne_pow_dvd_span_iff`, `classicalNewform_coeffField_eq_bot_of_rationalHilbert`,
  `classicalNewform_eq_of_matches_rationalHilbert`, `classicalNewform_rationalHilbert_compat`,
  `classicalNewform_residualModular_norm_dvd`, `classicalNewform_residualModular_int_dvd`,
  `ratElliptic_levelLowering_absNorm_mul`, `ratElliptic_levelLowering_coprime`,
  `ratElliptic_levelLoweringFactor_squarefree`, `ratElliptic_levelLowering_analyticConductor_mul`,
  `levelOne_old_new_hilbert_vanishing`, `ofJ0_rat_levelLowering_witness`.

## Formalization notes

None.
-/

public section

open scoped NumberField ModularForm

namespace NumberTheory.ArtinNewformInterop

/-! ### Section 1: Atkin–Lehner Old/New Subspaces and Petersson Orthogonality -/

section AtkinLehnerSplitting

/-- Monotonicity of the predicate-indexed oldform subspace `TauCeti.cuspFormsOldOf` with respect to
pointwise implication on level predicates. -/
theorem cuspFormsOldOf_mono {N : ℕ} [NeZero N] {k : ℤ} {P Q : ℕ → Prop} (hPQ : ∀ M, P M → Q M) :
    TauCeti.cuspFormsOldOf N k P ≤ TauCeti.cuspFormsOldOf N k Q := by
  refine TauCeti.cuspFormsOldOf_le fun M d h hP f ↦ ?_
  exact TauCeti.levelRaise_mem_cuspFormsOldOf h (hPQ M hP) k f

/-- Any predicate-indexed oldform subspace whose predicate excludes the top level `N` is contained
in the full old subspace `TauCeti.cuspFormsOld N k`. -/
theorem cuspFormsOldOf_le_cuspFormsOld {N : ℕ} [NeZero N] {k : ℤ} {P : ℕ → Prop}
    (hP : ∀ M, P M → M ≠ N) :
    TauCeti.cuspFormsOldOf N k P ≤ TauCeti.cuspFormsOld N k := by
  rw [TauCeti.cuspFormsOld_def]
  exact cuspFormsOldOf_mono hP

/-- The new subspace `TauCeti.cuspFormsNew N k` is Petersson-orthogonal to every proper
predicate-indexed oldform subspace `TauCeti.cuspFormsOldOf N k P`. -/
theorem cuspFormsNew_le_peterssonOrthogonal_cuspFormsOldOf {N : ℕ} [NeZero N] {k : ℤ}
    {P : ℕ → Prop} (hP : ∀ M, P M → M ≠ N) :
    TauCeti.cuspFormsNew N k ≤
      TauCeti.CuspForm.peterssonOrthogonal (TauCeti.cuspFormsOldOf N k P) := by
  rw [TauCeti.cuspFormsNew_def]
  exact TauCeti.CuspForm.peterssonOrthogonal_le (cuspFormsOldOf_le_cuspFormsOld hP)

/-- **Atkin–Lehner Petersson splitting of $S_k(\Gamma_1(N))$**: the old and new subspaces are
disjoint, span the full cusp form space, are mutually Petersson-orthogonal, and yield a unique
direct-sum decomposition of every cusp form. -/
theorem cuspForms_old_new_orthogonal_disjoint (N : ℕ) [NeZero N] (k : ℤ) :
    Disjoint (TauCeti.cuspFormsOld N k) (TauCeti.cuspFormsNew N k) ∧
    TauCeti.cuspFormsOld N k ⊔ TauCeti.cuspFormsNew N k = ⊤ ∧
    (∀ f ∈ TauCeti.cuspFormsOld N k, ∀ g ∈ TauCeti.cuspFormsNew N k,
      CuspForm.peterssonInnerCosets f g = 0) ∧
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k,
      ∃! p : TauCeti.cuspFormsOld N k × TauCeti.cuspFormsNew N k,
        (p.1 : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) +
          (p.2 : _) = f := by
  have hdisj := TauCeti.disjoint_cuspFormsOld_cuspFormsNew N k
  have hsup := TauCeti.sup_cuspFormsOld_cuspFormsNew_eq_top N k
  refine ⟨hdisj, hsup, ?_, ?_⟩
  · intro f hf g hg
    rw [TauCeti.cuspFormsNew_def, TauCeti.CuspForm.mem_peterssonOrthogonal_iff] at hg
    exact hg f hf
  · intro f
    have hf : f ∈ TauCeti.cuspFormsOld N k ⊔ TauCeti.cuspFormsNew N k := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨f_old, hf_old, f_new, hf_new, hsum⟩ := Submodule.mem_sup.mp hf
    refine ⟨(⟨f_old, hf_old⟩, ⟨f_new, hf_new⟩), hsum, ?_⟩
    rintro ⟨⟨g_old, hg_old⟩, ⟨g_new, hg_new⟩⟩ hsum'
    have hdiff : g_old - f_old = f_new - g_new := by
      have h1 : g_old + g_new = f_old + f_new := hsum'.trans hsum.symm
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using h1)
    have hmem_old : g_old - f_old ∈ TauCeti.cuspFormsOld N k :=
      Submodule.sub_mem _ hg_old hf_old
    have hmem_new : g_old - f_old ∈ TauCeti.cuspFormsNew N k := by
      rw [hdiff]
      exact Submodule.sub_mem _ hf_new hg_new
    have hzero : g_old - f_old = 0 :=
      Submodule.disjoint_def.mp hdisj _ hmem_old hmem_new
    have h1 : g_old = f_old := sub_eq_zero.mp hzero
    have h2 : g_new = f_new := by
      rw [hzero] at hdiff
      exact (sub_eq_zero.mp hdiff.symm).symm
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- At level $1$, the old subspace of $S_k(\Gamma_1(1))$ is trivial. -/
theorem cuspFormsOld_eq_bot_at_level_one (k : ℤ) :
    TauCeti.cuspFormsOld 1 k = ⊥ :=
  TauCeti.cuspFormsOld_one k

/-- At level $1$, the new subspace of $S_k(\Gamma_1(1))$ is the entire cusp form space. -/
theorem cuspFormsNew_eq_top_at_level_one (k : ℤ) :
    TauCeti.cuspFormsNew 1 k = ⊤ :=
  TauCeti.cuspFormsNew_one k

/-- No classical newform lies in the old subspace. -/
theorem newform_not_mem_cuspFormsOld {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) :
    f.toCuspForm ∉ TauCeti.cuspFormsOld N k := by
  intro hold
  exact f.ne_zero
    (Submodule.disjoint_def.mp (TauCeti.disjoint_cuspFormsOld_cuspFormsNew N k)
      _ hold f.isNew)

/-- Distinct classical newforms of the same level and weight are Petersson-orthogonal. -/
theorem newform_petersson_orthogonal_of_ne {N : ℕ} [NeZero N] {k : ℤ}
    {f g : HeckeRing.GL2.Newform N k} (hfg : f ≠ g) :
    CuspForm.peterssonInnerCosets f.toCuspForm g.toCuspForm = 0 :=
  HeckeRing.GL2.Newform.peterssonInnerCosets_eq_zero_of_ne hfg

/-- The complex dimension of the new subspace `TauCeti.cuspFormsNew N k` equals the cardinality of
the set of normalized newforms of level `N` and weight `k`. -/
theorem cuspFormsNew_finrank_eq_card_newforms (N : ℕ) [NeZero N] (k : ℤ) :
    Module.finrank ℂ (TauCeti.cuspFormsNew N k) = Nat.card (HeckeRing.GL2.Newform N k) :=
  Module.finrank_eq_nat_card_basis (HeckeRing.GL2.Newform.basis N k)

/-- Divisibility antitonicity of the divisor-filtered old subspaces `TauCeti.cuspFormsOldMultiples`.
-/
theorem cuspFormsOldMultiples_antitone_dvd (N : ℕ) [NeZero N] (k : ℤ) {m m' : ℕ} (h : m' ∣ m) :
    TauCeti.cuspFormsOldMultiples N k m ≤ TauCeti.cuspFormsOldMultiples N k m' :=
  TauCeti.cuspFormsOldMultiples_le_of_dvd N k h

/-- By Atkin–Lehner descent, no classical newform of level `N` has its $q$-expansion supported
entirely on multiples of a nontrivial divisor `l ∣ N`. -/
theorem newform_exists_coeff_ne_zero_not_dvd {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {l : ℕ} (hl : l ≠ 1) (hlN : l ∣ N) :
    ∃ n : ℕ, ¬ l ∣ n ∧ (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n ≠ 0 := by
  by_contra h
  push Not at h
  have : NeZero l := NeZero.of_dvd hlN
  have hfχ : f.toCuspForm ∈ TauCeti.cuspFormCharSpace k f.dirichletLift.toUnitHom := by
    rw [f.dirichletLift_toUnitHom]
    exact f.mem_charSpace
  have hold : f.toCuspForm ∈ TauCeti.cuspFormsOld N k :=
    TauCeti.mem_cuspFormsOld_of_qExpansionSupportedOnDvd hl hlN f.dirichletLift hfχ
      (TauCeti.qExpansionSupportedOnDvd_iff.mpr (PowerSeries.isSupportedOnDvd_iff.mpr h))
  exact newform_not_mem_cuspFormsOld f hold

end AtkinLehnerSplitting

/-! ### Section 2: Eigenforms, Strong Multiplicity One, and Coefficient Fields -/

section EigenformsAndStrongMultiplicityOne

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Every classical newform's good Hecke eigenvalue equals its corresponding $q$-expansion
coefficient. -/
theorem newform_eigenvalue_eq_qExpansion_coeff (f : HeckeRing.GL2.Newform N k) (n : ℕ+)
    (hn : Nat.Coprime (n : ℕ) N) :
    f.eigenvalue n hn = (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff (n : ℕ) := by
  have h1 : f.toEigenform.toEigenformAwayFromLevel.eigenvalue n hn = f.eigenvalue n hn := by
    rw [f.toEigenform_toEigenformAwayFromLevel]
  rw [← h1, f.toEigenform.toEigenformAwayFromLevel_eigenvalue n hn,
    f.toEigenform_eigenvalue_eq_qExpansion_coeff n]

/-- **Strong multiplicity one away from the level for normalized new eigenforms**: two normalized
full `HeckeRing.GL2.Eigenform`s lying in the new subspace with the same nebentypus whose Hecke
eigenvalues agree at all primes $p \nmid N$ outside a finite set `S` are equal. -/
theorem eigenform_strongMultiplicityOne_awayFromLevel {f g : HeckeRing.GL2.Eigenform N k}
    (hf_new : f.toCuspForm ∈ TauCeti.cuspFormsNew N k)
    (hg_new : g.toCuspForm ∈ TauCeti.cuspFormsNew N k)
    (hf_norm : (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (hg_norm : (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hχ : f.χ = g.χ) {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p N → p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ = g.eigenvalue ⟨p, hp.pos⟩) :
    f = g := by
  let f_new : HeckeRing.GL2.Newform N k :=
    { toEigenformAwayFromLevel := f.toEigenformAwayFromLevel
      isNew := by rw [f.toEigenformAwayFromLevel_toCuspForm]; exact hf_new
      isNorm := by rw [f.toEigenformAwayFromLevel_toCuspForm]; exact hf_norm }
  let g_new : HeckeRing.GL2.Newform N k :=
    { toEigenformAwayFromLevel := g.toEigenformAwayFromLevel
      isNew := by rw [g.toEigenformAwayFromLevel_toCuspForm]; exact hg_new
      isNorm := by rw [g.toEigenformAwayFromLevel_toCuspForm]; exact hg_norm }
  have hχ' : f_new.χ = g_new.χ := by
    change f.toEigenformAwayFromLevel.χ = g.toEigenformAwayFromLevel.χ
    rw [f.toEigenformAwayFromLevel_χ, g.toEigenformAwayFromLevel_χ, hχ]
  have heq_new : f_new = g_new :=
    HeckeRing.GL2.Newform.eq_of_forall_notMem_prime_eigenvalue_eq hχ' (S := S)
      fun p hp hpN hpS ↦ by
        let n : ℕ+ := ⟨p, hp.pos⟩
        change f.toEigenformAwayFromLevel.eigenvalue n hpN =
          g.toEigenformAwayFromLevel.eigenvalue n hpN
        rw [f.toEigenformAwayFromLevel_eigenvalue n hpN,
          g.toEigenformAwayFromLevel_eigenvalue n hpN]
        exact h p hp hpN hpS
  have hcusp : f.toCuspForm = g.toCuspForm := by
    have h0 := congrArg (fun x : HeckeRing.GL2.Newform N k ↦ x.toCuspForm) heq_new
    simpa [f_new, g_new, f.toEigenformAwayFromLevel_toCuspForm,
      g.toEigenformAwayFromLevel_toCuspForm] using h0
  exact HeckeRing.GL2.Eigenform.ext hcusp

/-- Under the hypotheses of `eigenform_strongMultiplicityOne_awayFromLevel`, the two eigenforms
agree on every Hecke eigenvalue and every $q$-expansion coefficient (including at bad primes and
primes in `S`). -/
theorem eigenform_eigenvalues_eq_of_agree_awayFromLevel
    {f g : HeckeRing.GL2.Eigenform N k}
    (hf_new : f.toCuspForm ∈ TauCeti.cuspFormsNew N k)
    (hg_new : g.toCuspForm ∈ TauCeti.cuspFormsNew N k)
    (hf_norm : (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (hg_norm : (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hχ : f.χ = g.χ) {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p N → p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ = g.eigenvalue ⟨p, hp.pos⟩) :
    (∀ n : ℕ+, f.eigenvalue n = g.eigenvalue n) ∧
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n =
      (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n) := by
  obtain rfl := eigenform_strongMultiplicityOne_awayFromLevel
    hf_new hg_new hf_norm hg_norm hχ h
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Strong multiplicity one away from the level for classical newforms**: two newforms of the
same level, weight, and nebentypus whose good prime Hecke eigenvalues agree outside a finite set
`S` are equal. -/
theorem newform_strongMultiplicityOne_awayFromLevel {f g : HeckeRing.GL2.Newform N k}
    (hχ : f.χ = g.χ) {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N), p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ hpN = g.eigenvalue ⟨p, hp.pos⟩ hpN) :
    f = g :=
  HeckeRing.GL2.Newform.eq_of_forall_notMem_prime_eigenvalue_eq hχ h

/-- **Cross-level strong multiplicity one**: two classical newforms of the same weight whose
nebentypes induce the same character modulo $\mathrm{lcm}(N, M)$ and whose Hecke eigenvalues agree
at all primes $p \nmid N M$ outside a finite set `S` have equal levels $N = M$ and identical
underlying functions on the upper half-plane. -/
theorem newform_level_eq_of_agree_awayFromLevel {M : ℕ} [NeZero M]
    (f : HeckeRing.GL2.Newform N k) (g : HeckeRing.GL2.Newform M k)
    (hχ : f.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_left N M)) =
      g.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_right N M)))
    {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N) (hpM : Nat.Coprime p M), p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ hpN = g.eigenvalue ⟨p, hp.pos⟩ hpM) :
    N = M ∧ ⇑f.toCuspForm = ⇑g.toCuspForm :=
  HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq f g hχ h

/-- Every full `HeckeRing.GL2.Eigenform` of level `N` arises from an underlying classical newform
of some dividing level $M \mid N$ sharing all good prime Hecke eigenvalues away from `N`. -/
theorem eigenform_exists_underlying_newform (f : HeckeRing.GL2.Eigenform N k) :
    ∃ (M : ℕ) (_ : NeZero M) (hM : M ∣ N) (g : HeckeRing.GL2.Newform M k),
      ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
        g.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hM) = f.eigenvalue ⟨p, hp.pos⟩ := by
  obtain ⟨M, hM0, hM, g, hg⟩ :=
    HeckeRing.GL2.EigenformAwayFromLevel.exists_newform_eigenvalue_eq f.toEigenformAwayFromLevel
  refine ⟨M, hM0, hM, g, fun p hp hpN ↦ ?_⟩
  let n : ℕ+ := ⟨p, hp.pos⟩
  rw [hg p hp hpN, f.toEigenformAwayFromLevel_eigenvalue n hpN]

/-- **Multiplicity one in the new subspace**: any cusp form in the character space of a classical
newform `f` that lies in `TauCeti.cuspFormsNew N k` and shares the good prime Hecke action of `f`
is a scalar multiple of `f`. -/
theorem newform_multiplicityOne_eq_smul (f : HeckeRing.GL2.Newform N k)
    {g : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k}
    (hgχ : g ∈ TauCeti.cuspFormCharSpace k f.χ) (hgnew : g ∈ TauCeti.cuspFormsNew N k)
    (heig : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
      HeckeRing.GL2.heckeRingHomCuspCharSpace k f.χ (HeckeRing.GL2.heckeTCompositeGamma0 N p)
        ⟨g, hgχ⟩ = f.eigenvalue ⟨p, hp.pos⟩ hpN • (⟨g, hgχ⟩ : TauCeti.cuspFormCharSpace k f.χ)) :
    ∃ c : ℂ, g = c • f.toCuspForm := by
  obtain ⟨c, hc⟩ :=
    HeckeRing.GL2.exists_eq_smul_of_forall_prime_heckeRingHomCusp_of_mem_cuspFormsNew
      (f := (⟨f.toCuspForm, f.mem_charSpace⟩ : TauCeti.cuspFormCharSpace k f.χ))
      (g := (⟨g, hgχ⟩ : TauCeti.cuspFormCharSpace k f.χ))
      (fun p hp hpN ↦ ⟨f.eigenvalue ⟨p, hp.pos⟩ hpN,
        f.isEigen ⟨p, hp.pos⟩ hpN, heig p hp hpN⟩)
      f.isNew hgnew f.ne_zero
  exact ⟨c, hc⟩

/-- For weight $k \ge 2$, the coefficient field of a classical newform is a number field and every
$q$-expansion coefficient is an algebraic integer. -/
theorem classicalNewform_coeffField_integrality (f : HeckeRing.GL2.Newform N k) (_hk : 2 ≤ k) :
    NumberField (TauCeti.CoefficientField f) ∧
    ∀ n : ℕ, IsIntegral ℤ ((UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n) :=
  ⟨TauCeti.numberField_CoefficientField f, fun n ↦ f.isIntegral_qExpansion_coeff n⟩

/-- Rationality-to-integrality descent for classical newforms: if $k \ge 2$ and
`TauCeti.CoefficientField f = ⊥`, then every positive-index $q$-expansion coefficient of `f` is a
rational integer. -/
theorem classicalNewform_exists_int_coeff_of_coeffField_eq_bot (f : HeckeRing.GL2.Newform N k)
    (_hk : 2 ≤ k) (hbot : TauCeti.CoefficientField f = ⊥) (n : ℕ+) :
    ∃ m : ℤ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff (n : ℕ) = (m : ℂ) := by
  have hmem : (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff (n : ℕ) ∈
      (⊥ : IntermediateField ℚ ℂ) := by
    rw [← hbot]
    exact TauCeti.coeff_mem_CoefficientField f n
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  have hintC : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
    rw [hq]
    exact f.isIntegral_qExpansion_coeff n
  have hintQ : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp hintC
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hintQ
  refine ⟨m, ?_⟩
  rw [← hq, ← hm]
  simp

/-- Rationality-to-integrality descent for good Hecke eigenvalues of a classical newform: if
$k \ge 2$ and `TauCeti.CoefficientField f = ⊥`, then every good Hecke eigenvalue of `f` is a
rational integer. -/
theorem classicalNewform_exists_int_eigenvalue_of_coeffField_eq_bot (f : HeckeRing.GL2.Newform N k)
    (hk : 2 ≤ k) (hbot : TauCeti.CoefficientField f = ⊥) (n : ℕ+) (hn : Nat.Coprime (n : ℕ) N) :
    ∃ m : ℤ, f.eigenvalue n hn = (m : ℂ) := by
  rw [newform_eigenvalue_eq_qExpansion_coeff f n hn]
  exact classicalNewform_exists_int_coeff_of_coeffField_eq_bot f hk hbot n

end EigenformsAndStrongMultiplicityOne

/-! ### Section 3: Iwaniec–Kowalski Analytic Conductor and Rank -/

section AnalyticConductorAndRank

/-- The archimedean factor $(\|s\| + 3)(\|s + 1\| + 3)$ appearing in the Iwaniec–Kowalski analytic
conductor of a classical $\mathrm{GL}_2$ newform in the arithmetic $s$-coordinate. -/
noncomputable def archimedeanConductorFactor (s : ℂ) : ℝ :=
  (‖s‖ + 3) * (‖s + 1‖ + 3)

/-- Definitional formula for `archimedeanConductorFactor`. -/
@[simp]
theorem archimedeanConductorFactor_def (s : ℂ) :
    archimedeanConductorFactor s = (‖s‖ + 3) * (‖s + 1‖ + 3) := by
  rw [archimedeanConductorFactor]

/-- Sharp universal lower bound $9 \le (\|s\| + 3)(\|s + 1\| + 3)$ for the archimedean conductor
factor. -/
theorem archimedeanConductorFactor_ge_nine (s : ℂ) :
    9 ≤ archimedeanConductorFactor s := by
  rw [archimedeanConductorFactor_def]
  nlinarith [norm_nonneg s, norm_nonneg (s + 1)]

/-- Positivity of the archimedean conductor factor at every complex parameter `s`. -/
theorem archimedeanConductorFactor_pos (s : ℂ) :
    0 < archimedeanConductorFactor s := by
  linarith [archimedeanConductorFactor_ge_nine s]

/-- Evaluation of the archimedean conductor factor at a nonnegative real parameter $x \ge 0$. -/
theorem archimedeanConductorFactor_of_nonneg_real {x : ℝ} (hx : 0 ≤ x) :
    archimedeanConductorFactor (x : ℂ) = (x + 3) * (x + 4) := by
  rw [archimedeanConductorFactor_def]
  have h1 : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have h2 : ‖(x : ℂ) + 1‖ = x + 1 := by
    have hcast : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [h1, h2]
  ring

/-- Concrete evaluation at the weight-two central point $s = 1$: the archimedean conductor factor
equals $20$. -/
theorem archimedeanConductorFactor_one :
    archimedeanConductorFactor 1 = 20 := by
  rw [← Complex.ofReal_one, archimedeanConductorFactor_of_nonneg_real (by norm_num)]
  norm_num

/-- Concrete evaluation at $s = 0$: the archimedean conductor factor equals $12$. -/
theorem archimedeanConductorFactor_zero :
    archimedeanConductorFactor 0 = 12 := by
  rw [← Complex.ofReal_zero, archimedeanConductorFactor_of_nonneg_real (le_refl (0 : ℝ))]
  norm_num

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- Prime-power local-factor product decomposition of the analytic conductor at any complex
parameter `s`. -/
theorem analyticConductorAt_eq_primeFactors_mul (f : HeckeRing.GL2.Newform N k) (s : ℂ) :
    f.analyticConductorAt s =
      (∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p)) * archimedeanConductorFactor s := by
  rw [f.analyticConductorAt_eq s, archimedeanConductorFactor_def, mul_assoc]
  congr 1
  have hfac : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (NeZero.ne N)
  have hfacR : (∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p)) = (N : ℝ) := by
    exact_mod_cast hfac
  exact hfacR.symm

/-- **Local-factor multiplicativity and positivity bounds for the Iwaniec–Kowalski analytic
conductor**: for any classical newform `f` of level `N` and weight `k`, $q(f) > 0$,
$9 N \le q(f)$, $q(f)$ factors into the product of local prime-power conductors times the
archimedean factor at $k / 2$, and every prime $p \mid N$ satisfies $p^{v_p(N)} > 1$ and
$9 p^{v_p(N)} \le q(f)$. -/
theorem analyticConductor_mul_primeFactors_pos (f : HeckeRing.GL2.Newform N k) :
    0 < f.analyticConductor ∧
    9 * (N : ℝ) ≤ f.analyticConductor ∧
    f.analyticConductor =
      (∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p)) *
        archimedeanConductorFactor ((k : ℂ) / 2) ∧
    ∀ p ∈ N.primeFactors,
      1 < (p : ℝ) ^ (N.factorization p) ∧
        (p : ℝ) ^ (N.factorization p) * 9 ≤ f.analyticConductor := by
  have hpos : 0 < f.analyticConductor := f.analyticConductor_pos
  have hge9 : 9 * (N : ℝ) ≤ f.analyticConductor := by
    rw [f.analyticConductor_def, f.analyticConductorAt_eq, mul_assoc]
    have harch : 9 ≤ archimedeanConductorFactor ((k : ℂ) / 2) :=
      archimedeanConductorFactor_ge_nine ((k : ℂ) / 2)
    rw [archimedeanConductorFactor_def] at harch
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hprod : f.analyticConductor =
      (∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p)) *
        archimedeanConductorFactor ((k : ℂ) / 2) := by
    rw [f.analyticConductor_def]
    exact analyticConductorAt_eq_primeFactors_mul f ((k : ℂ) / 2)
  refine ⟨hpos, hge9, hprod, ?_⟩
  intro p hp
  obtain ⟨hp_prime, hp_dvd, hN_ne⟩ := Nat.mem_primeFactors.mp hp
  have hexp_pos : 0 < N.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime hN_ne hp_dvd
  have hgt1 : 1 < (p : ℝ) ^ (N.factorization p) := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    exact one_lt_pow₀ hp1 hexp_pos.ne'
  have hpow_le : (p : ℝ) ^ (N.factorization p) ≤ (N : ℝ) := by
    have hdvd : p ^ N.factorization p ∣ N := Nat.ordProj_dvd N p
    have hle : p ^ N.factorization p ≤ N := Nat.le_of_dvd (NeZero.pos N) hdvd
    exact_mod_cast hle
  exact ⟨hgt1, by linarith⟩

/-- Multiplicative scaling of the analytic conductor at `s` when levels satisfy $N = c M$. -/
theorem analyticConductorAt_mul_level (f : HeckeRing.GL2.Newform N k)
    (g : HeckeRing.GL2.Newform M k) {c : ℕ} (hNM : N = c * M) (s : ℂ) :
    f.analyticConductorAt s = (c : ℝ) * g.analyticConductorAt s := by
  rw [f.analyticConductorAt_eq s, g.analyticConductorAt_eq s, hNM]
  push_cast
  ring

/-- The ratio of central analytic conductors of two same-weight newforms equals the ratio of their
levels. -/
theorem analyticConductor_ratio_eq_level_ratio (f : HeckeRing.GL2.Newform N k)
    (g : HeckeRing.GL2.Newform M k) :
    f.analyticConductor / g.analyticConductor = (N : ℝ) / (M : ℝ) := by
  rw [f.analyticConductor_def, g.analyticConductor_def, f.analyticConductorAt_eq,
    g.analyticConductorAt_eq, mul_assoc, mul_assoc]
  have harch_ne : (‖(k : ℂ) / 2‖ + 3) * (‖(k : ℂ) / 2 + 1‖ + 3) ≠ 0 :=
    (archimedeanConductorFactor_pos ((k : ℂ) / 2)).ne'
  exact mul_div_mul_right (N : ℝ) (M : ℝ) harch_ne

/-- Monotonicity of the central analytic conductor with respect to the level for fixed weight. -/
theorem analyticConductor_mono_level (f : HeckeRing.GL2.Newform N k)
    (g : HeckeRing.GL2.Newform M k) (hNM : N ≤ M) :
    f.analyticConductor ≤ g.analyticConductor := by
  rw [f.analyticConductor_def, g.analyticConductor_def, f.analyticConductorAt_eq,
    g.analyticConductorAt_eq, mul_assoc, mul_assoc]
  have harch_nonneg : 0 ≤ (‖(k : ℂ) / 2‖ + 3) * (‖(k : ℂ) / 2 + 1‖ + 3) :=
    (archimedeanConductorFactor_pos ((k : ℂ) / 2)).le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNM) harch_nonneg

/-- Exact central analytic conductor formula for a classical weight-two newform: $q(f) = 20 N$. -/
theorem analyticConductor_weight_two (f : HeckeRing.GL2.Newform N 2) :
    f.analyticConductor = 20 * (N : ℝ) := by
  rw [f.analyticConductor_def, f.analyticConductorAt_eq, mul_assoc]
  have h2 : ((2 : ℤ) : ℂ) / 2 = 1 := by norm_num
  rw [h2]
  have h1 : (‖(1 : ℂ)‖ + 3) * (‖(1 : ℂ) + 1‖ + 3) = 20 := archimedeanConductorFactor_one
  rw [h1, mul_comm]

/-- Away-from-level Hecke agreement with compatible nebentypes forces equal analytic conductors. -/
theorem analyticConductor_eq_of_agree_awayFromLevel (f : HeckeRing.GL2.Newform N k)
    (g : HeckeRing.GL2.Newform M k)
    (hχ : f.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_left N M)) =
      g.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_right N M)))
    {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N) (hpM : Nat.Coprime p M), p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ hpN = g.eigenvalue ⟨p, hp.pos⟩ hpM) :
    f.analyticConductor = g.analyticConductor := by
  obtain ⟨rfl, _⟩ := newform_level_eq_of_agree_awayFromLevel f g hχ h
  rw [f.analyticConductor_eq, g.analyticConductor_eq]

/-- Away-from-level Hecke agreement with compatible nebentypes forces equal analytic ranks. -/
theorem analyticRank_eq_of_agree_awayFromLevel (f : HeckeRing.GL2.Newform N k)
    (g : HeckeRing.GL2.Newform M k) (hk : 0 < k)
    (hχ : f.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_left N M)) =
      g.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_right N M)))
    {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N) (hpM : Nat.Coprime p M), p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ hpN = g.eigenvalue ⟨p, hp.pos⟩ hpM) :
    f.analyticRank hk = g.analyticRank hk := by
  obtain ⟨rfl, hcoe⟩ := newform_level_eq_of_agree_awayFromLevel f g hχ h
  have hfg : f = g := HeckeRing.GL2.Newform.ext (DFunLike.coe_injective hcoe)
  rw [hfg]

end AnalyticConductorAndRank

/-! ### Section 4: Classical ↔ Rational Hilbert Newform and Level-Lowering Bridge over `ℚ` -/

section ClassicalHilbertAndLevelLowering

/-- Every height-one prime ideal of `𝓞 ℚ` has prime absolute norm. -/
theorem ratHeightOne_absNorm_prime (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator v

/-- The absolute norm of the principal ideal `(N) ⊆ 𝓞 ℚ` equals `N`. -/
theorem ratIdeal_span_absNorm (N : ℕ) :
    Ideal.absNorm (Ideal.span {(N : 𝓞 ℚ)}) = N := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- Divisibility of a rational principal ideal `(N) ⊆ 𝓞 ℚ` by a height-one prime `v` is equivalent
to divisibility of `N` by `Ideal.absNorm v.asIdeal`. -/
theorem ratHeightOne_dvd_span_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (N : ℕ) :
    v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} ↔ Ideal.absNorm v.asIdeal ∣ N := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]

/-- Prime-power divisibility of a rational principal ideal `(N) ⊆ 𝓞 ℚ` is equivalent to
prime-power divisibility in `ℕ`. -/
theorem ratHeightOne_pow_dvd_span_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (N k : ℕ) :
    v.asIdeal ^ k ∣ Ideal.span {(N : 𝓞 ℚ)} ↔ Ideal.absNorm v.asIdeal ^ k ∣ N := by
  have hv : v.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 ℚ)} :=
    (Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal).symm
  conv_lhs => rw [hv]
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  constructor
  · rintro ⟨x, hx⟩
    have hZ := congrArg Rat.ringOfIntegersEquiv hx
    rw [map_mul, map_natCast, map_natCast] at hZ
    exact Int.ofNat_dvd.mp ⟨Rat.ringOfIntegersEquiv x, hZ⟩
  · rintro ⟨d, hd⟩
    refine ⟨(d : 𝓞 ℚ), ?_⟩
    exact_mod_cast hd

private lemma ratIdeal_dvd_iff_absNorm_dvd (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (I : Ideal (𝓞 ℚ)) :
    v.asIdeal ∣ I ↔ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm I := by
  conv_lhs => rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self I]
  exact ratHeightOne_dvd_span_iff v (Ideal.absNorm I)

private lemma ratIdeal_pow_dvd_iff_absNorm_dvd (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (I : Ideal (𝓞 ℚ)) (k : ℕ) :
    v.asIdeal ^ k ∣ I ↔ Ideal.absNorm v.asIdeal ^ k ∣ Ideal.absNorm I := by
  conv_lhs => rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self I]
  exact ratHeightOne_pow_dvd_span_iff v (Ideal.absNorm I) k

/-- Coefficient field inclusion and rational descent: if a classical weight-two newform `f_cl` of
level `N` matches a rational Hilbert newform `f_hilb` of level `n = (N)` at all good primes
outside a finite set `S`, then `f_hilb.coeffField ≤ TauCeti.CoefficientField f_cl`, and hence
`TauCeti.CoefficientField f_cl = ⊥` forces `f_hilb.coeffField = ⊥`. -/
theorem classicalNewform_coeffField_eq_bot_of_rationalHilbert {N : ℕ} [NeZero N]
    {n : Ideal (𝓞 ℚ)} (hn : n = Ideal.span {(N : 𝓞 ℚ)})
    (f_cl : HeckeRing.GL2.Newform N 2) (f_hilb : HilbertModular.Newform ℚ n)
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))}
    (hmatch : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      ¬ v.asIdeal ∣ n → v ∉ S →
      ∀ (hp : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N),
        f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop =
          ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ)) :
    f_hilb.coeffField ≤ TauCeti.CoefficientField f_cl ∧
    (TauCeti.CoefficientField f_cl = ⊥ → f_hilb.coeffField = ⊥) := by
  have hle : f_hilb.coeffField ≤ TauCeti.CoefficientField f_cl := by
    rw [f_hilb.coeffField_eq_adjoin_cofinite (S : Set _) S.finite_toSet,
      IntermediateField.adjoin_le_iff]
    rintro x ⟨⟨v, hvn, hvS⟩, rfl⟩
    have hp : (Ideal.absNorm v.asIdeal).Prime := ratHeightOne_absNorm_prime v
    have hndvd : ¬ Ideal.absNorm v.asIdeal ∣ N := by
      rw [← ratHeightOne_dvd_span_iff v N, ← hn]
      exact hvn
    have hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N :=
      hp.coprime_iff_not_dvd.mpr hndvd
    dsimp only
    rw [← hmatch v hvn hvS hp hcop,
      newform_eigenvalue_eq_qExpansion_coeff f_cl ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop]
    exact TauCeti.coeff_mem_CoefficientField f_cl ⟨Ideal.absNorm v.asIdeal, hp.pos⟩
  exact ⟨hle, fun hbot ↦ le_bot_iff.mp (hbot ▸ hle)⟩

/-- Uniqueness of a classical weight-two newform matching a rational Hilbert newform: if `f_cl`
and `g_cl` share level `N` and nebentypus `χ` and both match the good Hecke eigenvalues of a
rational Hilbert newform `f_hilb` outside finite exceptional sets `S₁, S₂`, then `f_cl = g_cl`. -/
theorem classicalNewform_eq_of_matches_rationalHilbert {N : ℕ} [NeZero N]
    {n : Ideal (𝓞 ℚ)} (hn : n = Ideal.span {(N : 𝓞 ℚ)})
    {f_cl g_cl : HeckeRing.GL2.Newform N 2} (hχ : f_cl.χ = g_cl.χ)
    (f_hilb : HilbertModular.Newform ℚ n)
    {S₁ S₂ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))}
    (hf : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      ¬ v.asIdeal ∣ n → v ∉ S₁ →
      ∀ (hp : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N),
        f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop =
          ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ))
    (hg : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      ¬ v.asIdeal ∣ n → v ∉ S₂ →
      ∀ (hp : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N),
        g_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop =
          ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ)) :
    f_cl = g_cl := by
  classical
  let T : Finset ℕ := (S₁ ∪ S₂).image fun v ↦ Ideal.absNorm v.asIdeal
  refine newform_strongMultiplicityOne_awayFromLevel hχ (S := T) fun p hp hpN hpT ↦ ?_
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  have hvn : ¬ v.asIdeal ∣ n := by
    rw [hn, ratHeightOne_dvd_span_iff, hv]
    exact hp.coprime_iff_not_dvd.mp hpN
  have hv1 : v ∉ S₁ := fun hmem ↦ hpT (Finset.mem_image.mpr
    ⟨v, Finset.mem_union_left S₂ hmem, hv⟩)
  have hv2 : v ∉ S₂ := fun hmem ↦ hpT (Finset.mem_image.mpr
    ⟨v, Finset.mem_union_right S₁ hmem, hv⟩)
  have hpv : (Ideal.absNorm v.asIdeal).Prime := hv ▸ hp
  have hcopv : Nat.Coprime (Ideal.absNorm v.asIdeal) N := hv ▸ hpN
  have hf_eq := hf v hvn hv1 hpv hcopv
  have hg_eq := hg v hvn hv2 hpv hcopv
  have heq : f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcopv =
      g_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcopv :=
    hf_eq.trans hg_eq.symm
  cases hv
  exact heq

/-- **Classical-to-rational-Hilbert newform compatibility bridge**: when a classical weight-two
newform `f_cl` of level `N` and a rational Hilbert newform `f_hilb` of level `n = (N)` have
matching Hecke eigenvalues at all good rational primes outside a finite set `S`, we obtain:
1. coefficient field inclusion `f_hilb.coeffField ≤ TauCeti.CoefficientField f_cl`, together with
   rational descent (`TauCeti.CoefficientField f_cl = ⊥ → f_hilb.coeffField = ⊥`) and rational
   integrality of both Fourier coefficients and Hilbert Hecke eigenvalues;
2. Archimedean Ramanujan–Petersson transport for `f_cl` at all matching good primes;
3. the exact analytic conductor identity `f_cl.analyticConductor = 20 * (Ideal.absNorm n : ℝ)`;
4. uniqueness of `f_cl` among classical weight-two newforms of level `N` and nebentypus `f_cl.χ`
   matching `f_hilb` away from a finite set of primes. -/
theorem classicalNewform_rationalHilbert_compat {N : ℕ} [NeZero N]
    {n : Ideal (𝓞 ℚ)} (hn : n = Ideal.span {(N : 𝓞 ℚ)})
    (f_cl : HeckeRing.GL2.Newform N 2) (f_hilb : HilbertModular.Newform ℚ n)
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))}
    (hmatch : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      ¬ v.asIdeal ∣ n → v ∉ S →
      ∀ (hp : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N),
        f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop =
          ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ)) :
    (f_hilb.coeffField ≤ TauCeti.CoefficientField f_cl ∧
      (TauCeti.CoefficientField f_cl = ⊥ →
        f_hilb.coeffField = ⊥ ∧
        (∀ m : ℕ+, ∃ a : ℤ, (UpperHalfPlane.qExpansion 1 f_cl.toCuspForm).coeff (m : ℕ) = (a : ℂ)) ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
          ∃ a : ℤ, (f_hilb.heckeEigenvalue v : f_hilb.coeffField) = (a : f_hilb.coeffField))) ∧
    (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      ¬ v.asIdeal ∣ n → v ∉ S →
      ∀ (hp : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N),
        ‖f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop‖ ≤
          2 * Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)) ∧
    f_cl.analyticConductor = 20 * (Ideal.absNorm n : ℝ) ∧
    ∀ (g_cl : HeckeRing.GL2.Newform N 2)
      {S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))},
      g_cl.χ = f_cl.χ →
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
        ¬ v.asIdeal ∣ n → v ∉ S' →
        ∀ (hp : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N),
          g_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hp.pos⟩ hcop =
            ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ)) →
      g_cl = f_cl := by
  obtain ⟨hle, hbot_imp⟩ :=
    classicalNewform_coeffField_eq_bot_of_rationalHilbert hn f_cl f_hilb hmatch
  refine ⟨⟨hle, fun hbot ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hbot_hilb : f_hilb.coeffField = ⊥ := hbot_imp hbot
    exact ⟨hbot_hilb,
      fun m ↦ classicalNewform_exists_int_coeff_of_coeffField_eq_bot f_cl (by norm_num) hbot m,
      fun v ↦ f_hilb.exists_int_eq_of_coeffField_eq_bot hbot_hilb v⟩
  · intro v hvn hvS hp hcop
    rw [hmatch v hvn hvS hp hcop]
    exact f_hilb.heckeEigenvalue_bound v hvn (IntermediateField.val f_hilb.coeffField)
  · rw [hn, ratIdeal_span_absNorm, analyticConductor_weight_two]
  · intro g_cl S' hχ hg
    exact classicalNewform_eq_of_matches_rationalHilbert hn hχ f_hilb hg hmatch

/-- Transport of residual modularity norm-divisibility to a classical weight-two newform: when
`f_cl` matches a residually modular rational Hilbert newform `f_hilb` at a good prime `v` where
`W` has good reduction and `a_v(f_cl) ≠ a_v(W)`, `p` divides the nonzero rational norm of
`a_v(f_hilb) - a_v(W)`. -/
theorem classicalNewform_residualModular_norm_dvd {N : ℕ} [NeZero N]
    {n : Ideal (𝓞 ℚ)} {W : WeierstrassCurve ℚ} {p : ℕ}
    (f_cl : HeckeRing.GL2.Newform N 2) (f_hilb : HilbertModular.Newform ℚ n)
    {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f_hilb.coeffField)}
    (hres : HilbertModular.IsResidualModular ℚ W p f_hilb ω)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hvn : ¬ v.asIdeal ∣ n) (hvp : (p : 𝓞 ℚ) ∉ v.asIdeal)
    (hpv : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N)
    (hmatch_v : f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcop =
      ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ))
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal))
    (hne : f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcop ≠
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : ℂ)) :
    p ∣ (Algebra.norm ℤ (f_hilb.heckeEigenvalue v -
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f_hilb.coeffField))).natAbs ∧
    Algebra.norm ℤ (f_hilb.heckeEigenvalue v -
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f_hilb.coeffField)) ≠ 0 := by
  have hne_hilb : f_hilb.heckeEigenvalue v ≠
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f_hilb.coeffField) := by
    intro heq
    apply hne
    rw [hmatch_v, heq]
    simp
  exact hres.dvd_norm_sub_of_good hvn hvp hgood hne_hilb

/-- Direct integer congruence transport under residual modularity: when a classical newform
eigenvalue at a good prime `v` equals a rational integer `m` and matches a residually modular
rational Hilbert newform `f_hilb`, `p` divides `|m - a_v(W)|`. -/
theorem classicalNewform_residualModular_int_dvd {N : ℕ} [NeZero N]
    {n : Ideal (𝓞 ℚ)} {W : WeierstrassCurve ℚ} {p : ℕ}
    (f_cl : HeckeRing.GL2.Newform N 2) (f_hilb : HilbertModular.Newform ℚ n)
    {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f_hilb.coeffField)}
    (hres : HilbertModular.IsResidualModular ℚ W p f_hilb ω)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hvn : ¬ v.asIdeal ∣ n) (hvp : (p : 𝓞 ℚ) ∉ v.asIdeal)
    (hpv : (Ideal.absNorm v.asIdeal).Prime) (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) N)
    (hmatch_v : f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcop =
      ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ))
    {m : ℤ} (hm : f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcop = (m : ℂ))
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal)) :
    p ∣ (m - (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
      (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ)).natAbs := by
  set aW : ℤ := (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
    (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ)
  by_cases hEq : m = aW
  · simp [hEq]
  · have hne_cl : f_cl.eigenvalue ⟨Ideal.absNorm v.asIdeal, hpv.pos⟩ hcop ≠ (aW : ℂ) := by
      rw [hm]
      exact_mod_cast hEq
    have hnorm := classicalNewform_residualModular_norm_dvd f_cl f_hilb hres
      hvn hvp hpv hcop hmatch_v hgood hne_cl
    have hval_eq : f_hilb.heckeEigenvalue v = (m : 𝓞 f_hilb.coeffField) := by
      apply Subtype.ext
      apply Subtype.ext
      have h0 : ((f_hilb.heckeEigenvalue v : f_hilb.coeffField) : ℂ) = (m : ℂ) :=
        hmatch_v.symm.trans hm
      exact_mod_cast h0
    have hsub_eq : f_hilb.heckeEigenvalue v - (aW : 𝓞 f_hilb.coeffField) =
        algebraMap ℤ (𝓞 f_hilb.coeffField) (m - aW) := by
      rw [hval_eq, map_sub]
      simp
    have hnorm_val : Algebra.norm ℤ (f_hilb.heckeEigenvalue v - (aW : 𝓞 f_hilb.coeffField)) =
        (m - aW) ^ Module.finrank ℤ (𝓞 f_hilb.coeffField) := by
      rw [hsub_eq, Algebra.norm_algebraMap]
    have hdvd_pow : p ∣ (m - aW).natAbs ^ Module.finrank ℤ (𝓞 f_hilb.coeffField) := by
      have h1 := hnorm.1
      rw [hnorm_val, Int.natAbs_pow] at h1
      exact h1
    exact ((HilbertModular.isResidualModular_iff ℚ W p f_hilb ω).mp hres).1.dvd_of_dvd_pow
      hdvd_pow

/-- Multiplicative norm factorization of the level-lowering conductor decomposition over `ℚ`:
$\mathrm{Nm}(\mathfrak{n}_p) \cdot \mathrm{Nm}(\mathfrak{m}_p) = \mathrm{Nm}(\mathfrak{n})$. -/
theorem ratElliptic_levelLowering_absNorm_mul (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) :
    Ideal.absNorm (W.levelLoweringIdeal ℚ p) * Ideal.absNorm (W.levelLoweringFactor ℚ p) =
      Ideal.absNorm (W.algorithmicConductor (𝓞 ℚ)) := by
  rw [← map_mul, W.levelLoweringIdeal_mul_levelLoweringFactor ℚ p]

/-- Over `ℚ`, the lowered level $\mathrm{Nm}(\mathfrak{n}_p)$ and the level-lowering divisor
$\mathrm{Nm}(\mathfrak{m}_p)$ are coprime. -/
theorem ratElliptic_levelLowering_coprime (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) :
    Nat.Coprime (Ideal.absNorm (W.levelLoweringIdeal ℚ p))
      (Ideal.absNorm (W.levelLoweringFactor ℚ p)) := by
  refine Nat.coprime_of_dvd fun q hq hq1 hq2 ↦ ?_
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hq
  have hv1 : v.asIdeal ∣ W.levelLoweringIdeal ℚ p :=
    (ratIdeal_dvd_iff_absNorm_dvd v _).mpr (hv ▸ hq1)
  have hv2 : v.asIdeal ∣ W.levelLoweringFactor ℚ p :=
    (ratIdeal_dvd_iff_absNorm_dvd v _).mpr (hv ▸ hq2)
  have hpos1 : 0 < WeierstrassCurve.loweredLevelExp p
      (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
      (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) :=
    (W.dvd_levelLoweringIdeal_iff ℚ p v).mp hv1
  have hle2 : 1 ≤ (Associates.mk v.asIdeal).count
      (Associates.mk (W.levelLoweringFactor ℚ p)).factors := by
    rw [IsDedekindDomain.HeightOneSpectrum.le_count_associates_iff_le_pow v
      (W.levelLoweringFactor_ne_bot ℚ p), pow_one, ← Ideal.dvd_iff_le]
    exact hv2
  rw [W.count_levelLoweringFactor ℚ p v, WeierstrassCurve.levelLoweringDivisorExp_def] at hle2
  split_ifs at hle2 with hcond
  · rcases hcond with ⟨hfq, hdiv⟩
    rw [hfq, WeierstrassCurve.loweredLevelExp_eq_zero_of_one_of_dvd hdiv] at hpos1
    exact Nat.lt_irrefl 0 hpos1
  · exact Nat.not_succ_le_zero 0 hle2

/-- Over `ℚ`, the level-lowering divisor $\mathrm{Nm}(\mathfrak{m}_p)$ is squarefree. -/
theorem ratElliptic_levelLoweringFactor_squarefree (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) :
    Squarefree (Ideal.absNorm (W.levelLoweringFactor ℚ p)) := by
  have hne : Ideal.absNorm (W.levelLoweringFactor ℚ p) ≠ 0 :=
    (Ideal.absNorm_eq_zero_iff.not).mpr (W.levelLoweringFactor_ne_bot ℚ p)
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hq
  have hv2 : v.asIdeal ^ 2 ∣ W.levelLoweringFactor ℚ p := by
    rw [ratIdeal_pow_dvd_iff_absNorm_dvd, hv, sq]
    exact hq2
  have hcount : 2 ≤ (Associates.mk v.asIdeal).count
      (Associates.mk (W.levelLoweringFactor ℚ p)).factors := by
    rw [IsDedekindDomain.HeightOneSpectrum.le_count_associates_iff_le_pow v
      (W.levelLoweringFactor_ne_bot ℚ p), ← Ideal.dvd_iff_le]
    exact hv2
  rw [W.count_levelLoweringFactor ℚ p v, WeierstrassCurve.levelLoweringDivisorExp_def] at hcount
  split_ifs at hcount <;> omega

/-- Exact analytic conductor scaling under elliptic-curve level lowering over `ℚ`: if `f_orig` is
a weight-two classical newform at the conductor level $N = \mathrm{Nm}(\mathfrak{n})$ and `f_low`
is a weight-two classical newform at the lowered level $N_p = \mathrm{Nm}(\mathfrak{n}_p)$, then
$q(f_{\mathrm{orig}}) = \mathrm{Nm}(\mathfrak{m}_p) \cdot q(f_{\mathrm{low}})$ and
$q(f_{\mathrm{low}}) \le q(f_{\mathrm{orig}})$. -/
theorem ratElliptic_levelLowering_analyticConductor_mul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) {N N_p : ℕ} [NeZero N] [NeZero N_p]
    (hN : N = Ideal.absNorm (W.algorithmicConductor (𝓞 ℚ)))
    (hNp : N_p = Ideal.absNorm (W.levelLoweringIdeal ℚ p))
    (f_orig : HeckeRing.GL2.Newform N 2) (f_low : HeckeRing.GL2.Newform N_p 2) :
    f_orig.analyticConductor =
      (Ideal.absNorm (W.levelLoweringFactor ℚ p) : ℝ) * f_low.analyticConductor ∧
    f_low.analyticConductor ≤ f_orig.analyticConductor := by
  have hmul : N_p * Ideal.absNorm (W.levelLoweringFactor ℚ p) = N := by
    rw [hNp, hN]
    exact ratElliptic_levelLowering_absNorm_mul W p
  have hm_ne : Ideal.absNorm (W.levelLoweringFactor ℚ p) ≠ 0 :=
    (Ideal.absNorm_eq_zero_iff.not).mpr (W.levelLoweringFactor_ne_bot ℚ p)
  have hle : N_p ≤ N := by
    rw [← hmul]
    exact Nat.le_mul_of_pos_right N_p (Nat.pos_iff_ne_zero.mpr hm_ne)
  refine ⟨?_, analyticConductor_mono_level f_low f_orig hle⟩
  rw [analyticConductor_weight_two f_orig, analyticConductor_weight_two f_low, ← hmul]
  push_cast
  ring

/-- Concrete level-one vanishing witness combining classical Atkin–Lehner subspaces and rational
Hilbert weight-two newforms. -/
theorem levelOne_old_new_hilbert_vanishing :
    TauCeti.cuspFormsOld 1 2 = ⊥ ∧
    TauCeti.cuspFormsNew 1 2 = ⊤ ∧
    HilbertModular.oldformSubmodule ℚ ⊤ = ⊥ ∧
    IsEmpty (HilbertModular.Newform ℚ ⊤) :=
  ⟨cuspFormsOld_eq_bot_at_level_one 2,
    cuspFormsNew_eq_top_at_level_one 2,
    HilbertModular.oldformSubmodule_top ℚ,
    HilbertModular.isEmpty_newform_rat_top⟩

/-- Concrete non-vacuity witness for level-lowering conductor factorization on the $j = 0$ rational
elliptic curve `WeierstrassCurve.ofJ0 ℚ`. -/
theorem ofJ0_rat_levelLowering_witness (p : ℕ) :
    have : (WeierstrassCurve.ofJ0 ℚ).IsElliptic := WeierstrassCurve.isElliptic_ofJ0_rat
    Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).levelLoweringIdeal ℚ p) *
        Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).levelLoweringFactor ℚ p) =
      Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).algorithmicConductor (𝓞 ℚ)) ∧
    Nat.Coprime
      (Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).levelLoweringIdeal ℚ p))
      (Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).levelLoweringFactor ℚ p)) ∧
    Squarefree (Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).levelLoweringFactor ℚ p)) ∧
    0 < Ideal.absNorm ((WeierstrassCurve.ofJ0 ℚ).algorithmicConductor (𝓞 ℚ)) := by
  have : (WeierstrassCurve.ofJ0 ℚ).IsElliptic := WeierstrassCurve.isElliptic_ofJ0_rat
  refine ⟨ratElliptic_levelLowering_absNorm_mul (WeierstrassCurve.ofJ0 ℚ) p,
    ratElliptic_levelLowering_coprime (WeierstrassCurve.ofJ0 ℚ) p,
    ratElliptic_levelLoweringFactor_squarefree (WeierstrassCurve.ofJ0 ℚ) p, ?_⟩
  exact Nat.pos_iff_ne_zero.mpr
    ((Ideal.absNorm_eq_zero_iff.not).mpr
      ((WeierstrassCurve.ofJ0 ℚ).algorithmicConductor_ne_bot (𝓞 ℚ)))

end ClassicalHilbertAndLevelLowering

end NumberTheory.ArtinNewformInterop
