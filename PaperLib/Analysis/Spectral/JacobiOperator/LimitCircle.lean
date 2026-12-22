/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.Unbounded
public import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtension

/-!
# Limit-Circle Jacobi Operators, Berezanskii Growth Criteria, and Phase Conjugation

Theory of limit-circle half-line Jacobi operators on $\ell^2(\mathbb{N}; \mathbb{C})$:
the canonical formal eigensolution sequence $u^{(z)}$, identification of the deficiency subspaces
$K_z(\overline{J_{\min}(a, b)}) = K_z(J_{\min}(a, b)) = \mathbb{C} u^{(z)}$ and $(1, 1)$
circle classification of all self-adjoint extensions, the ratio criterion and Berezanskii's
growth criterion, unitary phase conjugation $f_n \mapsto i^n f_n$ and general unitary transfer
of $(1, 1)$ deficiency indices and self-adjoint extension families, and positive/negative
sharpness witnesses.

## Main declarations

* `formalEigenSeq`, `formalEigenSeq_conj`, `memℓp_formalEigenSeq_conj_iff`,
  `halfLineFormalDiff_formalEigenSeq`, `eq_smul_formalEigenSeq`: canonical formal eigensolution
  normalized at $u_0 = 1$, conjugation symmetry, and uniqueness of formal solutions.
* `deficiencySubspace_minimalHalfLineJacobi_eq`,
  `deficiencySubspace_closure_minimalHalfLineJacobi_eq`,
  `rank_deficiencySubspace_closure_minimalHalfLineJacobi_eq_one_of_memℓp`,
  `hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_memℓp`,
  `not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_memℓp`,
  `unitFormalEigenVec`, `selfAdjointExtensionsEquivCircleOfMemℓp`: deficiency subspace
  identification, $(1, 1)$ indices, and canonical bijection with `Circle`.
* `memℓp_formalEigenSeq_of_ratio_le`, `memℓp_formalEigenSeq_of_berezanskii`,
  `hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_berezanskii`,
  `not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_berezanskii`,
  `selfAdjointExtensionsEquivCircleOfBerezanskii`: ratio and Berezanskii growth criteria.
* `phaseUnitary`, `phaseUnitary_mem_finiteSupportSubmodule_iff`,
  `unitaryConj_phaseUnitary_minimalHalfLineJacobi_domain`,
  `unitaryConj_phaseUnitary_minimalHalfLineJacobi_apply_single`,
  `deficiencySubspace_unitaryConj`, `finrank_deficiencySubspace_unitaryConj`,
  `rank_deficiencySubspace_unitaryConj`, `hasDeficiencyIndices_unitaryConj_iff`,
  `hasDeficiencyIndicesOneOne_unitaryConj_iff`,
  `hasDeficiencyIndicesOneOne_closure_unitaryConj_iff`,
  `selfAdjointExtensionsEquivOfUnitaryConj`: phase conjugation and general unitary transfer.
* `hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_pow_two`,
  `not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_pow_two`,
  `exists_distinct_selfAdjoint_extensions_pow_two`,
  `hasDeficiencyIndicesOneOne_closure_unitaryConj_phaseUnitary_pow_two`,
  `not_summable_inv_one`, `isEssentiallySelfAdjoint_minimalHalfLineJacobi_one_zero`: positive and
  negative sharpness witnesses.

## References

* Yu. M. Berezanskii, *Expansions in Eigenfunctions of Selfadjoint Operators*, AMS (1968),
  Ch. VII, §1.
* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, AMS (2000), Ch. 2.
* B. Simon, *The Classical Moment Problem as a Self-Adjoint Finite Difference Operator*,
  Adv. Math. 137 (1998), 82–203.
* M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, S. Arjika,
  *${\theta}(\hat{x},\hat{p})-$deformation of the harmonic oscillator in a $2D-$phase space*,
  arXiv:1211.0308 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap

namespace JacobiOperator

private lemma pmap_congr_fun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by
  subst h
  rfl

/-! ### Canonical Formal Eigensolution Sequence -/

/-- The canonical formal eigensolution sequence $u^{(z)} : \mathbb{N} \to \mathbb{C}$ solving
$\tau_{a,b}^+ u^{(z)} = z u^{(z)}$ with normalization $u^{(z)}_0 = 1$ (when $a_n \ne 0$ for all
$n \in \mathbb{N}$). -/
def formalEigenSeq (a b : ℕ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (z - (b 0 : ℂ)) / (a 0 : ℂ)
  | n + 2 =>
      ((z - (b (n + 1) : ℂ)) * formalEigenSeq a b z (n + 1) -
        (a n : ℂ) * formalEigenSeq a b z n) / (a (n + 1) : ℂ)

@[simp, grind =]
lemma formalEigenSeq_zero (a b : ℕ → ℝ) (z : ℂ) :
    formalEigenSeq a b z 0 = 1 := by rfl

@[simp, grind =]
lemma formalEigenSeq_one (a b : ℕ → ℝ) (z : ℂ) :
    formalEigenSeq a b z 1 = (z - (b 0 : ℂ)) / (a 0 : ℂ) := by rfl

@[simp, grind =]
lemma formalEigenSeq_succ_succ (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    formalEigenSeq a b z (n + 2) =
      ((z - (b (n + 1) : ℂ)) * formalEigenSeq a b z (n + 1) -
        (a n : ℂ) * formalEigenSeq a b z n) / (a (n + 1) : ℂ) := by rfl

/-- The canonical formal eigensolution sequence does not vanish identically. -/
lemma formalEigenSeq_ne_zero (a b : ℕ → ℝ) (z : ℂ) : formalEigenSeq a b z ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : ℕ → ℂ ↦ f 0) h
  simp only [formalEigenSeq_zero, Pi.zero_apply, one_ne_zero] at h0

/-- Conjugation symmetry of the canonical formal eigensolution for real coefficients $a, b$. -/
theorem formalEigenSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    formalEigenSeq a b (star z) n = star (formalEigenSeq a b z n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [formalEigenSeq_one, RCLike.star_def, map_div₀, map_sub, Complex.conj_ofReal]
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      rw [formalEigenSeq_succ_succ, formalEigenSeq_succ_succ, hk0, hk1]
      simp only [RCLike.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal]

/-- Square-summability of `formalEigenSeq a b z` is invariant under complex conjugation of `z`. -/
theorem memℓp_formalEigenSeq_conj_iff (a b : ℕ → ℝ) (z : ℂ) :
    Memℓp (formalEigenSeq a b (star z)) 2 ↔ Memℓp (formalEigenSeq a b z) 2 := by
  have hnorm : ∀ n, ‖formalEigenSeq a b (star z) n‖ = ‖formalEigenSeq a b z n‖ := fun n ↦ by
    rw [formalEigenSeq_conj, norm_star]
  exact ⟨fun h ↦ Memℓp.mono' h (fun n ↦ (hnorm n).ge),
    fun h ↦ Memℓp.mono' h (fun n ↦ (hnorm n).le)⟩

/-- When $a_n \ne 0$ for all $n \in \mathbb{N}$, `formalEigenSeq a b z` solves the formal
eigenvalue equation $\tau_{a,b}^+ u = z u$. -/
theorem halfLineFormalDiff_formalEigenSeq {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (z : ℂ) (n : ℕ) :
    halfLineFormalDiff a b (formalEigenSeq a b z) n = z * formalEigenSeq a b z n := by
  cases n with
  | zero =>
    have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha 0)
    simp only [halfLineFormalDiff_zero, formalEigenSeq_one, formalEigenSeq_zero,
      mul_div_cancel₀ _ ha0, mul_one]
    ring
  | succ k =>
    have hak : (a (k + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha (k + 1))
    simp only [halfLineFormalDiff_succ, formalEigenSeq_succ_succ, mul_div_cancel₀ _ hak]
    ring

/-- Every formal eigensolution of $\tau_{a,b}^+ u = z u$ with nonvanishing off-diagonal entries
$a_n \ne 0$ is a scalar multiple $u_n = u_0 u^{(z)}_n$ of the canonical formal eigensolution. -/
theorem eq_smul_formalEigenSeq {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {u : ℕ → ℂ} {z : ℂ}
    (hu : ∀ n, halfLineFormalDiff a b u n = z * u n) (n : ℕ) :
    u n = u 0 * formalEigenSeq a b z n := by
  let w : ℕ → ℂ := fun k ↦ u k - u 0 * formalEigenSeq a b z k
  have hw_eq : ∀ k, halfLineFormalDiff a b w k = z * w k := by
    intro k
    have hw_fun : w = u + (-u 0) • formalEigenSeq a b z := by
      ext m; simp [w, sub_eq_add_neg]
    rw [hw_fun, halfLineFormalDiff_add, halfLineFormalDiff_smul, hu k,
      halfLineFormalDiff_formalEigenSeq ha z k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw0 : w 0 = 0 := by simp [w]
  exact sub_eq_zero.mp (eq_zero_of_halfLineFormalDiff_eq_smul_of_zero ha hw_eq hw0 n)

/-! ### Deficiency Subspace Identification and `(1, 1)` Classification -/

private lemma deficiencySubspace_closure_eq_of_isClosable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hc : T.IsClosable) (z : ℂ) : T.closure.deficiencySubspace z = T.deficiencySubspace z := by
  have hd_cl : Dense (T.closure.domain : Set H) := LinearPMap.dense_closure_domain hd
  have hadj := hc.adjoint_closure hd
  ext u
  rw [LinearPMap.mem_deficiencySubspace_iff_adjoint hd_cl,
    LinearPMap.mem_deficiencySubspace_iff_adjoint hd]
  exact ⟨fun ⟨hu, heq⟩ ↦
      have hu' : u ∈ T†.domain := hadj ▸ hu
      ⟨hu', (pmap_congr_fun hadj hu hu').symm.trans heq⟩,
    fun ⟨hu, heq⟩ ↦
      have hu' : u ∈ T.closure†.domain := hadj.symm ▸ hu
      ⟨hu', (pmap_congr_fun hadj hu' hu).trans heq⟩⟩

/-- When $a_n \ne 0$ for all $n$ and `formalEigenSeq a b z` lies in
$\ell^2(\mathbb{N}; \mathbb{C})$, the deficiency subspace of `minimalHalfLineJacobi a b` at $z$
is spanned by `formalEigenSeq a b z`. -/
theorem deficiencySubspace_minimalHalfLineJacobi_eq {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {z : ℂ}
    (hmem : Memℓp (formalEigenSeq a b z) 2) :
    (minimalHalfLineJacobi a b).deficiencySubspace z =
      Submodule.span ℂ {⟨formalEigenSeq a b z, hmem⟩} := by
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨formalEigenSeq a b z, hmem⟩
  have hd : Dense ((minimalHalfLineJacobi a b).domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [minimalHalfLineJacobi_domain]; exact dense_finiteSupportSubmodule
  have hadj := adjoint_minimalHalfLineJacobi a b
  have hv_max : v ∈ (maximalHalfLineJacobi a b).domain := by
    rw [mem_maximalHalfLineJacobi_domain_iff]
    have hdiff : halfLineFormalDiff a b (v : ℕ → ℂ) = z • (v : ℕ → ℂ) :=
      funext (halfLineFormalDiff_formalEigenSeq ha z)
    exact hdiff ▸ hmem.const_smul z
  have hv_def : v ∈ (minimalHalfLineJacobi a b).deficiencySubspace z := by
    rw [LinearPMap.mem_deficiencySubspace_iff_adjoint hd]
    have hv_adj : v ∈ (minimalHalfLineJacobi a b)†.domain := hadj ▸ hv_max
    refine ⟨hv_adj, ?_⟩
    rw [pmap_congr_fun hadj hv_adj hv_max]
    ext n; rw [maximalHalfLineJacobi_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact halfLineFormalDiff_formalEigenSeq ha z n
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_def))
  obtain ⟨hu_adj, hu_eq⟩ := (LinearPMap.mem_deficiencySubspace_iff_adjoint hd).mp hu
  have hu_max : u ∈ (maximalHalfLineJacobi a b).domain := hadj ▸ hu_adj
  have hsol : ∀ n, halfLineFormalDiff a b (u : ℕ → ℂ) n = z * u n := fun n ↦ by
    have h := congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hu_eq
    rwa [pmap_congr_fun hadj hu_adj hu_max, maximalHalfLineJacobi_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul] at h
  exact Submodule.mem_span_singleton.mpr ⟨u 0, lp.ext (funext fun n ↦
    (eq_smul_formalEigenSeq ha hsol n).symm)⟩

/-- Under the hypotheses of `deficiencySubspace_minimalHalfLineJacobi_eq`, the closure of
`minimalHalfLineJacobi a b` has the exact same one-dimensional deficiency subspace spanned by
`formalEigenSeq a b z`. -/
theorem deficiencySubspace_closure_minimalHalfLineJacobi_eq {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {z : ℂ} (hmem : Memℓp (formalEigenSeq a b z) 2) :
    (minimalHalfLineJacobi a b).closure.deficiencySubspace z =
      Submodule.span ℂ {⟨formalEigenSeq a b z, hmem⟩} := by
  have hd : Dense ((minimalHalfLineJacobi a b).domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [minimalHalfLineJacobi_domain]; exact dense_finiteSupportSubmodule
  rw [deficiencySubspace_closure_eq_of_isClosable hd
    ((isFormalAdjoint_minimalHalfLineJacobi a b).isClosable hd) z]
  exact deficiencySubspace_minimalHalfLineJacobi_eq ha hmem

/-- When $a_n \ne 0$ for all $n$ and `formalEigenSeq a b z` lies in
$\ell^2(\mathbb{N}; \mathbb{C})$, the deficiency subspace of `(minimalHalfLineJacobi a b).closure`
at $z$ has complex rank $1$. -/
theorem rank_deficiencySubspace_closure_minimalHalfLineJacobi_eq_one_of_memℓp
    {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {z : ℂ} (hmem : Memℓp (formalEigenSeq a b z) 2) :
    Module.rank ℂ ((minimalHalfLineJacobi a b).closure.deficiencySubspace z) = 1 := by
  rw [deficiencySubspace_closure_minimalHalfLineJacobi_eq ha hmem]
  have hv_ne : (⟨formalEigenSeq a b z, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 := fun h0 ↦
    formalEigenSeq_ne_zero a b z (funext fun n ↦ congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) h0)
  exact Module.rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton hv_ne)

/-- If $a_n \ne 0$ for all $n$ and both `formalEigenSeq a b Complex.I` and
`formalEigenSeq a b (-Complex.I)` lie in $\ell^2(\mathbb{N}; \mathbb{C})$, then
`(minimalHalfLineJacobi a b).closure` has deficiency indices $(1, 1)$. -/
theorem hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_memℓp
    {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (hpos : Memℓp (formalEigenSeq a b Complex.I) 2)
    (hneg : Memℓp (formalEigenSeq a b (-Complex.I)) 2) :
    (minimalHalfLineJacobi a b).closure.HasDeficiencyIndicesOneOne :=
  (LinearPMap.hasDeficiencyIndices_iff (minimalHalfLineJacobi a b).closure 1 1).mpr
    ⟨rank_deficiencySubspace_closure_minimalHalfLineJacobi_eq_one_of_memℓp ha hpos,
      rank_deficiencySubspace_closure_minimalHalfLineJacobi_eq_one_of_memℓp ha hneg⟩

/-- If $a_n \ne 0$ for all $n$ and both `formalEigenSeq a b (±Complex.I)` lie in
$\ell^2(\mathbb{N}; \mathbb{C})$, then `minimalHalfLineJacobi a b` is not essentially self-adjoint.
-/
theorem not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_memℓp
    {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (hpos : Memℓp (formalEigenSeq a b Complex.I) 2)
    (hneg : Memℓp (formalEigenSeq a b (-Complex.I)) 2) :
    ¬ (minimalHalfLineJacobi a b).IsEssentiallySelfAdjoint :=
  LinearPMap.not_isEssentiallySelfAdjoint_of_closure_hasDeficiencyIndicesOneOne
    (by rw [minimalHalfLineJacobi_domain]; exact dense_finiteSupportSubmodule)
    (isFormalAdjoint_minimalHalfLineJacobi a b)
    (hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_memℓp ha hpos hneg)

/-- The $\ell^2$-normalized canonical formal eigensolution vector at spectral parameter $z$, when
`formalEigenSeq a b z` belongs to $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def unitFormalEigenVec (a b : ℕ → ℝ) (z : ℂ) (hmem : Memℓp (formalEigenSeq a b z) 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  (‖(⟨formalEigenSeq a b z, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖⁻¹ : ℝ) •
    (⟨formalEigenSeq a b z, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)

/-- Definitional expansion of `unitFormalEigenVec`. -/
lemma unitFormalEigenVec_def (a b : ℕ → ℝ) (z : ℂ) (hmem : Memℓp (formalEigenSeq a b z) 2) :
    unitFormalEigenVec a b z hmem =
      (‖(⟨formalEigenSeq a b z, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖⁻¹ : ℝ) •
        (⟨formalEigenSeq a b z, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) := rfl

@[simp]
lemma norm_unitFormalEigenVec (a b : ℕ → ℝ) (z : ℂ) (hmem : Memℓp (formalEigenSeq a b z) 2) :
    ‖unitFormalEigenVec a b z hmem‖ = 1 := by
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨formalEigenSeq a b z, hmem⟩
  have hv_ne : v ≠ 0 := fun h0 ↦
    formalEigenSeq_ne_zero a b z (funext fun n ↦ congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) h0)
  rw [unitFormalEigenVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- `unitFormalEigenVec` lies in the deficiency subspace of `(minimalHalfLineJacobi a b).closure`.
-/
lemma unitFormalEigenVec_mem_deficiencySubspace_closure {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (z : ℂ) (hmem : Memℓp (formalEigenSeq a b z) 2) :
    unitFormalEigenVec a b z hmem ∈ (minimalHalfLineJacobi a b).closure.deficiencySubspace z := by
  rw [unitFormalEigenVec_def, deficiencySubspace_closure_minimalHalfLineJacobi_eq ha hmem,
    Submodule.mem_span_singleton]
  exact ⟨((‖(⟨formalEigenSeq a b z, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖⁻¹ : ℝ) : ℂ), rfl⟩

/-- Canonical `Circle`-parametrization of all self-adjoint extensions of `minimalHalfLineJacobi a b`
when $a_n \ne 0$ for all $n$ and both `formalEigenSeq a b (±Complex.I)` lie in
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
def selfAdjointExtensionsEquivCircleOfMemℓp (a b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0)
    (hpos : Memℓp (formalEigenSeq a b Complex.I) 2)
    (hneg : Memℓp (formalEigenSeq a b (-Complex.I)) 2) :
    {A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 //
      minimalHalfLineJacobi a b ≤ A ∧ IsSelfAdjoint A} ≃ Circle :=
  LinearPMap.oneParamExtensionEquivCircleOfClosure (minimalHalfLineJacobi a b)
    (by rw [minimalHalfLineJacobi_domain]; exact dense_finiteSupportSubmodule)
    (isFormalAdjoint_minimalHalfLineJacobi a b)
    (hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_memℓp ha hpos hneg)
    (by rw [LinearPMap.deficiencyPlus_def]
        exact unitFormalEigenVec_mem_deficiencySubspace_closure ha Complex.I hpos)
    (by rw [LinearPMap.deficiencyMinus_def]
        exact unitFormalEigenVec_mem_deficiencySubspace_closure ha (-Complex.I) hneg)
    (norm_unitFormalEigenVec a b Complex.I hpos)
    (norm_unitFormalEigenVec a b (-Complex.I) hneg)

/-- Definitional expansion of `selfAdjointExtensionsEquivCircleOfMemℓp`. -/
theorem selfAdjointExtensionsEquivCircleOfMemℓp_def (a b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0)
    (hpos : Memℓp (formalEigenSeq a b Complex.I) 2)
    (hneg : Memℓp (formalEigenSeq a b (-Complex.I)) 2) :
    selfAdjointExtensionsEquivCircleOfMemℓp a b ha hpos hneg =
      LinearPMap.oneParamExtensionEquivCircleOfClosure (minimalHalfLineJacobi a b)
        (by rw [minimalHalfLineJacobi_domain]; exact dense_finiteSupportSubmodule)
        (isFormalAdjoint_minimalHalfLineJacobi a b)
        (hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_memℓp ha hpos hneg)
        (by rw [LinearPMap.deficiencyPlus_def]
            exact unitFormalEigenVec_mem_deficiencySubspace_closure ha Complex.I hpos)
        (by rw [LinearPMap.deficiencyMinus_def]
            exact unitFormalEigenVec_mem_deficiencySubspace_closure ha (-Complex.I) hneg)
        (norm_unitFormalEigenVec a b Complex.I hpos)
        (norm_unitFormalEigenVec a b (-Complex.I) hneg) := rfl

@[simp]
theorem selfAdjointExtensionsEquivCircleOfMemℓp_symm_apply (a b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0)
    (hpos : Memℓp (formalEigenSeq a b Complex.I) 2)
    (hneg : Memℓp (formalEigenSeq a b (-Complex.I)) 2) (ζ : Circle) :
    ((selfAdjointExtensionsEquivCircleOfMemℓp a b ha hpos hneg).symm ζ :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      LinearPMap.oneParamExtension (minimalHalfLineJacobi a b).closure
        (unitFormalEigenVec a b Complex.I hpos) (unitFormalEigenVec a b (-Complex.I) hneg) ζ :=
  rfl

/-! ### Ratio Criterion and Berezanskii's Growth Criterion -/

private lemma norm_formalEigenSeq_succ_succ_le (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    ‖formalEigenSeq a b z (n + 2)‖ ≤
      ((‖z‖ + |b (n + 1)|) / |a (n + 1)|) * ‖formalEigenSeq a b z (n + 1)‖ +
        (|a n| / |a (n + 1)|) * ‖formalEigenSeq a b z n‖ := by
  rw [formalEigenSeq_succ_succ, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hzb : ‖z - (b (n + 1) : ℂ)‖ ≤ ‖z‖ + |b (n + 1)| := by
    calc ‖z - (b (n + 1) : ℂ)‖ ≤ ‖z‖ + ‖(b (n + 1) : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + |b (n + 1)| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hnum : ‖(z - (b (n + 1) : ℂ)) * formalEigenSeq a b z (n + 1) -
        (a n : ℂ) * formalEigenSeq a b z n‖ ≤
      (‖z‖ + |b (n + 1)|) * ‖formalEigenSeq a b z (n + 1)‖ + |a n| * ‖formalEigenSeq a b z n‖ := by
    calc ‖(z - (b (n + 1) : ℂ)) * formalEigenSeq a b z (n + 1) -
            (a n : ℂ) * formalEigenSeq a b z n‖
        ≤ ‖(z - (b (n + 1) : ℂ)) * formalEigenSeq a b z (n + 1)‖ +
            ‖(a n : ℂ) * formalEigenSeq a b z n‖ := norm_sub_le _ _
      _ ≤ (‖z‖ + |b (n + 1)|) * ‖formalEigenSeq a b z (n + 1)‖ +
            |a n| * ‖formalEigenSeq a b z n‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  calc ‖(z - (b (n + 1) : ℂ)) * formalEigenSeq a b z (n + 1) -
          (a n : ℂ) * formalEigenSeq a b z n‖ / |a (n + 1)|
      ≤ ((‖z‖ + |b (n + 1)|) * ‖formalEigenSeq a b z (n + 1)‖ +
          |a n| * ‖formalEigenSeq a b z n‖) / |a (n + 1)| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg _)
    _ = ((‖z‖ + |b (n + 1)|) / |a (n + 1)|) * ‖formalEigenSeq a b z (n + 1)‖ +
          (|a n| / |a (n + 1)|) * ‖formalEigenSeq a b z n‖ := by ring

private lemma memℓp_two_of_nat_add_sq_le {f : ℕ → ℂ} (N : ℕ) {w : ℕ → ℝ}
    (hw : Summable w) (hle : ∀ k : ℕ, ‖f (N + k)‖ ^ 2 ≤ w k) : Memℓp f 2 := by
  have hshift : Summable (fun k : ℕ ↦ ‖f (k + N)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by simpa only [Nat.add_comm k N] using hle k) hw
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (summable_nat_add_iff N).mp hshift

/-- **Ratio criterion for $\ell^2$ membership.** If $a_n \ne 0$ for all $n$, the off-diagonal
ratios satisfy $|a_n| / |a_{n+1}| \le r < 1$ eventually, and $(|z| + |b_n|) / |a_n| \to 0$, then
`formalEigenSeq a b z` belongs to $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem memℓp_formalEigenSeq_of_ratio_le {a b : ℕ → ℝ} (_ha : ∀ n, a n ≠ 0) {z : ℂ}
    (hr : ∃ (r : ℝ) (N₀ : ℕ), r < 1 ∧ ∀ n ≥ N₀, |a n| / |a (n + 1)| ≤ r)
    (htend : Filter.Tendsto (fun n ↦ (‖z‖ + |b n|) / |a n|) Filter.atTop (nhds 0)) :
    Memℓp (formalEigenSeq a b z) 2 := by
  obtain ⟨r, N₀, hr_lt, hratio⟩ := hr
  let r₀ : ℝ := max r 0
  have hsqrt_lt : Real.sqrt r₀ < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact max_lt hr_lt zero_lt_one)
  let s : ℝ := (1 + Real.sqrt r₀) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith [Real.sqrt_nonneg r₀]
  have hs_lt : s < 1 := by dsimp only [s]; linarith
  have heps_pos : 0 < (s ^ 2 - r₀) / s :=
    div_pos (sub_pos.mpr ((Real.sqrt_lt' hs_pos).mp (by dsimp only [s]; linarith))) hs_pos
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend).2 _ heps_pos |>.mono fun _ h ↦ h.le)
  let N : ℕ := max N₀ N₁
  let M : ℝ := max (‖formalEigenSeq a b z N‖ / s ^ N)
    (‖formalEigenSeq a b z (N + 1)‖ / s ^ (N + 1))
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hbound : ∀ k : ℕ, ‖formalEigenSeq a b z (N + k)‖ ≤ M * s ^ (N + k) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => rw [add_zero]; exact (div_le_iff₀ (pow_pos hs_pos N)).mp (le_max_left _ _)
      | 1 => exact (div_le_iff₀ (pow_pos hs_pos (N + 1))).mp (le_max_right _ _)
      | m + 2 =>
        have hm0 : ‖formalEigenSeq a b z (N + m)‖ ≤ M * s ^ (N + m) := ih m (by omega)
        have hm1 : ‖formalEigenSeq a b z (N + m + 1)‖ ≤ M * s ^ (N + m + 1) := by
          simpa only [Nat.add_assoc] using ih (m + 1) (by omega)
        have hrat : |a (N + m)| / |a (N + m + 1)| ≤ r₀ :=
          (hratio (N + m) (le_trans (le_max_left N₀ N₁) (Nat.le_add_right N m))).trans
            (le_max_left r 0)
        have hdiag : (‖z‖ + |b (N + m + 1)|) / |a (N + m + 1)| ≤ (s ^ 2 - r₀) / s :=
          hN₁ (N + m + 1) (by have h := le_max_right N₀ N₁; omega)
        calc ‖formalEigenSeq a b z (N + (m + 2))‖
            = ‖formalEigenSeq a b z (N + m + 2)‖ := by rw [Nat.add_assoc]
          _ ≤ ((‖z‖ + |b (N + m + 1)|) / |a (N + m + 1)|) * ‖formalEigenSeq a b z (N + m + 1)‖ +
                (|a (N + m)| / |a (N + m + 1)|) * ‖formalEigenSeq a b z (N + m)‖ :=
              norm_formalEigenSeq_succ_succ_le a b z (N + m)
          _ ≤ ((s ^ 2 - r₀) / s) * (M * s ^ (N + m + 1)) + r₀ * (M * s ^ (N + m)) := by gcongr
          _ = M * s ^ (N + (m + 2)) := by
              rw [show N + (m + 2) = (N + m) + 2 by omega, pow_add _ (N + m) 2,
                pow_add _ (N + m) 1, pow_one]
              field_simp [hs_pos.ne']; ring
  refine memℓp_two_of_nat_add_sq_le N ((summable_geometric_of_lt_one (sq_nonneg s)
    (by nlinarith [hs_pos, hs_lt])).mul_left (M ^ 2 * (s ^ 2) ^ N)) fun k ↦ ?_
  calc ‖formalEigenSeq a b z (N + k)‖ ^ 2
      ≤ (M * s ^ (N + k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2
    _ = (M ^ 2 * (s ^ 2) ^ N) * (s ^ 2) ^ k := by
        rw [mul_pow, pow_add, mul_pow, pow_right_comm s N 2, pow_right_comm s k 2, mul_assoc]

/-- **Berezanskii's growth criterion.** If $a_n > 0$ for all $n$, $(b_n)$ is bounded,
$\sum_{n=0}^{\infty} a_n^{-1} < \infty$, and $a_{n+2} a_n \le a_{n+1}^2$ for all sufficiently
large $n$ (log-concavity), then `formalEigenSeq a b z` lies in $\ell^2(\mathbb{N}; \mathbb{C})$
for every $z \in \mathbb{C}$. -/
theorem memℓp_formalEigenSeq_of_berezanskii {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hb : ∃ C : ℝ, ∀ n, |b n| ≤ C) (hsum : Summable (fun n ↦ (a n)⁻¹))
    (hlog : ∃ N₀ : ℕ, ∀ n ≥ N₀, a (n + 2) * a n ≤ (a (n + 1)) ^ 2) (z : ℂ) :
    Memℓp (formalEigenSeq a b z) 2 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨N₀, hconv⟩ := hlog
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg (b 0)) (hC 0)
  have hratio_mono : ∀ k : ℕ, a (N₀ + k + 1) / a (N₀ + k) ≤ a (N₀ + 1) / a N₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : a (N₀ + k + 2) / a (N₀ + k + 1) ≤ a (N₀ + k + 1) / a (N₀ + k) := by
        rw [div_le_div_iff₀ (ha (N₀ + k + 1)) (ha (N₀ + k))]
        have hlc := hconv (N₀ + k) (Nat.le_add_right N₀ k)
        linarith [show (a (N₀ + k + 1)) ^ 2 = a (N₀ + k + 1) * a (N₀ + k + 1) from sq _]
      rw [show N₀ + (k + 1) + 1 = N₀ + k + 2 by omega]
      exact hstep.trans ih
  let K : ℝ := Real.sqrt (a (N₀ + 1) / a N₀)
  let M₀ : ℝ := (‖z‖ + C) * K
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (add_nonneg (norm_nonneg z) hC_nonneg) (Real.sqrt_nonneg _)
  let x : ℕ → ℝ := fun n ↦ Real.sqrt (a n) * ‖formalEigenSeq a b z n‖
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hx_step : ∀ n ≥ N₀, x (n + 2) ≤ (M₀ * (a (n + 1))⁻¹) * x (n + 1) + x n := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have ha0 := ha (N₀ + k); have ha1 := ha (N₀ + k + 1); have ha2 := ha (N₀ + k + 2)
    have hs0 : 0 < Real.sqrt (a (N₀ + k)) := Real.sqrt_pos.mpr ha0
    have hs1 : 0 < Real.sqrt (a (N₀ + k + 1)) := Real.sqrt_pos.mpr ha1
    have hsqrt_rat : Real.sqrt (a (N₀ + k + 2)) / Real.sqrt (a (N₀ + k + 1)) ≤ K := by
      rw [← Real.sqrt_div ha2.le]
      exact Real.sqrt_le_sqrt (by simpa only [Nat.add_assoc] using hratio_mono (k + 1))
    have hb_le : ‖z‖ + |b (N₀ + k + 1)| ≤ ‖z‖ + C := add_le_add_right (hC _) _
    have hterm1 : Real.sqrt (a (N₀ + k + 2)) * (((‖z‖ + |b (N₀ + k + 1)|) / |a (N₀ + k + 1)|) *
        ‖formalEigenSeq a b z (N₀ + k + 1)‖) ≤ (M₀ * (a (N₀ + k + 1))⁻¹) * x (N₀ + k + 1) := by
      calc _ = (‖z‖ + |b (N₀ + k + 1)|) * (Real.sqrt (a (N₀ + k + 2)) /
            Real.sqrt (a (N₀ + k + 1))) * (a (N₀ + k + 1))⁻¹ * x (N₀ + k + 1) := by
            rw [abs_of_pos ha1]; dsimp only [x]; field_simp [hs1.ne', ha1.ne']
        _ ≤ (‖z‖ + C) * K * (a (N₀ + k + 1))⁻¹ * x (N₀ + k + 1) := by gcongr
        _ = (M₀ * (a (N₀ + k + 1))⁻¹) * x (N₀ + k + 1) := by dsimp only [M₀]
    have hsqrt_le : Real.sqrt (a (N₀ + k + 2)) * Real.sqrt (a (N₀ + k)) ≤ a (N₀ + k + 1) := by
      rw [← Real.sqrt_mul ha2.le]
      exact (Real.sqrt_le_sqrt (hconv (N₀ + k) hn)).trans_eq (Real.sqrt_sq ha1.le)
    have hrat_le : Real.sqrt (a (N₀ + k + 2)) * (a (N₀ + k) / a (N₀ + k + 1)) /
        Real.sqrt (a (N₀ + k)) ≤ 1 := by
      rw [div_le_one hs0, mul_div_assoc', div_le_iff₀ ha1]
      calc Real.sqrt (a (N₀ + k + 2)) * a (N₀ + k)
          = (Real.sqrt (a (N₀ + k + 2)) * Real.sqrt (a (N₀ + k))) * Real.sqrt (a (N₀ + k)) := by
            conv_lhs => rw [← Real.mul_self_sqrt ha0.le]
            ring
        _ ≤ a (N₀ + k + 1) * Real.sqrt (a (N₀ + k)) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
        _ = Real.sqrt (a (N₀ + k)) * a (N₀ + k + 1) := mul_comm _ _
    have hterm2 : Real.sqrt (a (N₀ + k + 2)) *
        ((|a (N₀ + k)| / |a (N₀ + k + 1)|) * ‖formalEigenSeq a b z (N₀ + k)‖) ≤ x (N₀ + k) := by
      calc _ = (Real.sqrt (a (N₀ + k + 2)) * (a (N₀ + k) / a (N₀ + k + 1)) /
            Real.sqrt (a (N₀ + k))) * x (N₀ + k) := by
            rw [abs_of_pos ha0, abs_of_pos ha1]; dsimp only [x]; field_simp [hs0.ne']
        _ ≤ 1 * x (N₀ + k) := mul_le_mul_of_nonneg_right hrat_le (hx_nonneg _)
        _ = x (N₀ + k) := one_mul _
    have hmul := mul_le_mul_of_nonneg_left (norm_formalEigenSeq_succ_succ_le a b z (N₀ + k))
      (Real.sqrt_nonneg (a (N₀ + k + 2)))
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add hterm1 hterm2)
  let y : ℕ → ℝ := fun n ↦ max (x n) (x (n + 1))
  have hy_nonneg : ∀ n, 0 ≤ y n := fun n ↦ le_trans (hx_nonneg n) (le_max_left _ _)
  have hy_step : ∀ n ≥ N₀, y (n + 1) ≤ Real.exp (M₀ * (a (n + 1))⁻¹) * y n := fun n hn ↦ by
    let eps : ℝ := M₀ * (a (n + 1))⁻¹
    have heps : 0 ≤ eps := mul_nonneg hM₀_nonneg (inv_nonneg.mpr (ha (n + 1)).le)
    have hx1 : x (n + 1) ≤ (1 + eps) * y n :=
      (le_max_right _ _).trans (le_mul_of_one_le_left (hy_nonneg n) (by linarith))
    have hx2 : x (n + 2) ≤ (1 + eps) * y n := (hx_step n hn).trans (by
      calc eps * x (n + 1) + x n ≤ eps * y n + y n := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_right _ _) heps) (le_max_left _ _)
        _ = (1 + eps) * y n := by ring)
    exact (max_le hx1 hx2).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp eps]) (hy_nonneg n))
  have hy_bound : ∀ k : ℕ,
      y (N₀ + k) ≤ Real.exp (∑ j ∈ Finset.range k, M₀ * (a (N₀ + j + 1))⁻¹) * y N₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc y (N₀ + (k + 1)) = y ((N₀ + k) + 1) := by rw [Nat.add_assoc]
        _ ≤ Real.exp (M₀ * (a (N₀ + k + 1))⁻¹) * y (N₀ + k) :=
            hy_step (N₀ + k) (Nat.le_add_right N₀ k)
        _ ≤ Real.exp (M₀ * (a (N₀ + k + 1))⁻¹) *
            (Real.exp (∑ j ∈ Finset.range k, M₀ * (a (N₀ + j + 1))⁻¹) * y N₀) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos (M₀ * (a (N₀ + k + 1))⁻¹)).le
        _ = Real.exp (∑ j ∈ Finset.range (k + 1), M₀ * (a (N₀ + j + 1))⁻¹) * y N₀ := by
            rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
  let B : ℝ := Real.exp (M₀ * ∑' m, (a m)⁻¹) * y N₀
  have hx_bound : ∀ k : ℕ, x (N₀ + k) ≤ B := fun k ↦ by
    have hinj : Set.InjOn (fun j : ℕ ↦ N₀ + j + 1) (Finset.range k : Set ℕ) :=
      fun _ _ _ _ h ↦ by dsimp only at h; omega
    have hsum_le : ∑ j ∈ Finset.range k, M₀ * (a (N₀ + j + 1))⁻¹ ≤ M₀ * ∑' m, (a m)⁻¹ := by
      rw [← Finset.mul_sum, ← Finset.sum_image (f := fun m ↦ (a m)⁻¹) hinj]
      exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum _ fun m _ ↦ inv_nonneg.mpr (ha m).le) hM₀_nonneg
    exact (le_max_left _ _).trans ((hy_bound k).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) (hy_nonneg N₀)))
  refine memℓp_two_of_nat_add_sq_le N₀ (((summable_nat_add_iff N₀).mpr hsum).mul_left (B ^ 2))
    fun k ↦ ?_
  rw [Nat.add_comm k N₀, ← div_eq_mul_inv, le_div_iff₀' (ha (N₀ + k))]
  calc a (N₀ + k) * ‖formalEigenSeq a b z (N₀ + k)‖ ^ 2
      = (x (N₀ + k)) ^ 2 := by dsimp only [x]; rw [mul_pow, Real.sq_sqrt (ha (N₀ + k)).le]
    _ ≤ B ^ 2 := pow_le_pow_left₀ (hx_nonneg _) (hx_bound k) 2

/-- **Berezanskii $(1, 1)$ deficiency classification.** Under Berezanskii's growth hypotheses,
`(minimalHalfLineJacobi a b).closure` has deficiency indices $(1, 1)$. -/
theorem hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_berezanskii
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∃ C : ℝ, ∀ n, |b n| ≤ C)
    (hsum : Summable (fun n ↦ (a n)⁻¹))
    (hlog : ∃ N₀ : ℕ, ∀ n ≥ N₀, a (n + 2) * a n ≤ (a (n + 1)) ^ 2) :
    (minimalHalfLineJacobi a b).closure.HasDeficiencyIndicesOneOne :=
  hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_memℓp (fun n ↦ (ha n).ne')
    (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog Complex.I)
    (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog (-Complex.I))

/-- Under Berezanskii's growth hypotheses, `minimalHalfLineJacobi a b` fails to be essentially
self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_berezanskii
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∃ C : ℝ, ∀ n, |b n| ≤ C)
    (hsum : Summable (fun n ↦ (a n)⁻¹))
    (hlog : ∃ N₀ : ℕ, ∀ n ≥ N₀, a (n + 2) * a n ≤ (a (n + 1)) ^ 2) :
    ¬ (minimalHalfLineJacobi a b).IsEssentiallySelfAdjoint :=
  not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_memℓp (fun n ↦ (ha n).ne')
    (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog Complex.I)
    (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog (-Complex.I))

/-- Under Berezanskii's growth hypotheses, the self-adjoint extensions of
`minimalHalfLineJacobi a b` are in canonical bijection with `Circle`. -/
def selfAdjointExtensionsEquivCircleOfBerezanskii (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hb : ∃ C : ℝ, ∀ n, |b n| ≤ C) (hsum : Summable (fun n ↦ (a n)⁻¹))
    (hlog : ∃ N₀ : ℕ, ∀ n ≥ N₀, a (n + 2) * a n ≤ (a (n + 1)) ^ 2) :
    {A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 //
      minimalHalfLineJacobi a b ≤ A ∧ IsSelfAdjoint A} ≃ Circle :=
  selfAdjointExtensionsEquivCircleOfMemℓp a b (fun n ↦ (ha n).ne')
    (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog Complex.I)
    (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog (-Complex.I))

/-- Definitional expansion of `selfAdjointExtensionsEquivCircleOfBerezanskii`. -/
theorem selfAdjointExtensionsEquivCircleOfBerezanskii_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hb : ∃ C : ℝ, ∀ n, |b n| ≤ C) (hsum : Summable (fun n ↦ (a n)⁻¹))
    (hlog : ∃ N₀ : ℕ, ∀ n ≥ N₀, a (n + 2) * a n ≤ (a (n + 1)) ^ 2) :
    selfAdjointExtensionsEquivCircleOfBerezanskii a b ha hb hsum hlog =
      selfAdjointExtensionsEquivCircleOfMemℓp a b (fun n ↦ (ha n).ne')
        (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog Complex.I)
        (memℓp_formalEigenSeq_of_berezanskii ha hb hsum hlog (-Complex.I)) := rfl

/-! ### Unitary Phase Conjugation and General Unitary Transfer -/

/-- The unitary diagonal phase operator on $\ell^2(\mathbb{N}; \mathbb{C})$ defined by
$(U_{\mathrm{ph}} f)_n = i^n f_n$, with inverse $(U_{\mathrm{ph}}^{-1} f)_n = (-i)^n f_n$. -/
def phaseUnitary : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ Complex.I ^ n * f n, Memℓp.mono' (g := ⇑f) f.memℓp fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]⟩
  invFun f := ⟨fun n ↦ (-Complex.I) ^ n * f n, Memℓp.mono' (g := ⇑f) f.memℓp fun n ↦ by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]⟩
  left_inv f := by
    ext n; change (-Complex.I) ^ n * (Complex.I ^ n * f n) = f n
    rw [← mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]
  right_inv f := by
    ext n; change Complex.I ^ n * ((-Complex.I) ^ n * f n) = f n
    rw [← mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]
  map_add' f g := by
    ext n; change Complex.I ^ n * (f + g) n = Complex.I ^ n * f n + Complex.I ^ n * g n
    simp [mul_add]
  map_smul' c f := by
    ext n; change Complex.I ^ n * (c • f) n = c * (Complex.I ^ n * f n)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 1; refine tsum_congr fun n ↦ ?_
    change ‖Complex.I ^ n * f n‖ ^ (2 : ℝ≥0∞).toReal = ‖f n‖ ^ (2 : ℝ≥0∞).toReal; simp

/-- Definitional sequence formula for `phaseUnitary`. -/
lemma phaseUnitary_def (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (phaseUnitary f : ℕ → ℂ) = fun n ↦ Complex.I ^ n * f n := by rfl

@[simp, grind =]
lemma phaseUnitary_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    phaseUnitary f n = Complex.I ^ n * f n := by rfl

@[simp, grind =]
lemma phaseUnitary_symm_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    phaseUnitary.symm f n = (-Complex.I) ^ n * f n := by rfl

@[simp, grind =]
lemma phaseUnitary_single (n : ℕ) (c : ℂ) :
    phaseUnitary (lp.single 2 n c) = lp.single 2 n (Complex.I ^ n * c) := by
  ext m; by_cases hmn : m = n <;> simp [hmn, Pi.single_eq_of_ne]

@[simp, grind =]
lemma phaseUnitary_symm_single (n : ℕ) (c : ℂ) :
    phaseUnitary.symm (lp.single 2 n c) = lp.single 2 n ((-Complex.I) ^ n * c) := by
  ext m; by_cases hmn : m = n <;> simp [hmn, Pi.single_eq_of_ne]

@[simp, grind =]
theorem phaseUnitary_mem_finiteSupportSubmodule_iff (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    phaseUnitary f ∈ finiteSupportSubmodule ↔ f ∈ finiteSupportSubmodule := by
  rw [mem_finiteSupportSubmodule_iff, mem_finiteSupportSubmodule_iff]
  have hsupp : Function.support ((phaseUnitary f : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) =
      Function.support (f : ℕ → ℂ) := by
    ext n; simp [Function.mem_support, pow_ne_zero n Complex.I_ne_zero]
  rw [hsupp]

@[simp, grind =]
theorem phaseUnitary_symm_mem_finiteSupportSubmodule_iff (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    phaseUnitary.symm f ∈ finiteSupportSubmodule ↔ f ∈ finiteSupportSubmodule := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (phaseUnitary_mem_finiteSupportSubmodule_iff (phaseUnitary.symm f)).symm

@[simp]
theorem unitaryConj_phaseUnitary_minimalHalfLineJacobi_domain (a b : ℕ → ℝ) :
    ((minimalHalfLineJacobi a b).conj
      phaseUnitary.toContinuousLinearEquiv.toLinearEquiv).domain =
      finiteSupportSubmodule := by
  ext f
  rw [LinearPMap.mem_conj_domain_iff, minimalHalfLineJacobi_domain]
  exact phaseUnitary_symm_mem_finiteSupportSubmodule_iff f

/-- Explicit action of the phase-conjugated operator
`(minimalHalfLineJacobi a b).conj phaseUnitary.toContinuousLinearEquiv.toLinearEquiv` on canonical
basis vectors `lp.single 2 n 1`. -/
theorem unitaryConj_phaseUnitary_minimalHalfLineJacobi_apply_single (a b : ℕ → ℝ) (n : ℕ)
    (hn : lp.single 2 n (1 : ℂ) ∈
        ((minimalHalfLineJacobi a b).conj
          phaseUnitary.toContinuousLinearEquiv.toLinearEquiv).domain := by
      rw [unitaryConj_phaseUnitary_minimalHalfLineJacobi_domain]
      exact single_mem_finiteSupportSubmodule n) :
    ((minimalHalfLineJacobi a b).conj phaseUnitary.toContinuousLinearEquiv.toLinearEquiv)
        ⟨lp.single 2 n (1 : ℂ), hn⟩ =
      match n with
      | 0 =>
          (Complex.I * (a 0 : ℂ)) • lp.single 2 1 (1 : ℂ) +
            (b 0 : ℂ) • lp.single 2 0 (1 : ℂ)
      | k + 1 =>
          (Complex.I * (a (k + 1) : ℂ)) • lp.single 2 (k + 2) (1 : ℂ) +
            (b (k + 1) : ℂ) • lp.single 2 (k + 1) (1 : ℂ) -
            (Complex.I * (a k : ℂ)) • lp.single 2 k (1 : ℂ) := by
  have hsingle_smul : ∀ (m : ℕ) (c : ℂ),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 m c = c • lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ) := by
    intro m c; ext r; simp [lp.single_apply, Pi.single_apply]
  have hpow : ∀ k : ℕ, (-Complex.I) ^ k * Complex.I ^ k = 1 := fun k ↦ by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  rw [LinearPMap.conj_apply]
  have hn_min : lp.single 2 n (1 : ℂ) ∈ (minimalHalfLineJacobi a b).domain :=
    (minimalHalfLineJacobi_domain a b).symm ▸ single_mem_finiteSupportSubmodule n
  cases n with
  | zero =>
    have harg :
        (⟨phaseUnitary.toContinuousLinearEquiv.toLinearEquiv.symm (lp.single 2 0 (1 : ℂ)),
          LinearPMap.mem_conj_domain_iff.mp hn⟩ : (minimalHalfLineJacobi a b).domain) =
          ⟨lp.single 2 0 (1 : ℂ), hn_min⟩ := by ext m; simp
    rw [harg, minimalHalfLineJacobi_apply_single a b 0 hn_min]
    change phaseUnitary _ = _
    simp only [map_add, map_smul, phaseUnitary_single, mul_one, pow_zero, pow_one]
    rw [hsingle_smul 1 Complex.I, smul_smul, mul_comm (a 0 : ℂ) Complex.I]
  | succ k =>
    have harg :
        (⟨phaseUnitary.toContinuousLinearEquiv.toLinearEquiv.symm (lp.single 2 (k + 1) (1 : ℂ)),
          LinearPMap.mem_conj_domain_iff.mp hn⟩ : (minimalHalfLineJacobi a b).domain) =
          ((-Complex.I) ^ (k + 1)) • ⟨lp.single 2 (k + 1) (1 : ℂ), hn_min⟩ := Subtype.ext (by
      change phaseUnitary.symm (lp.single 2 (k + 1) (1 : ℂ)) =
        (-Complex.I) ^ (k + 1) • lp.single 2 (k + 1) (1 : ℂ)
      rw [phaseUnitary_symm_single, mul_one, hsingle_smul (k + 1)])
    rw [harg, (minimalHalfLineJacobi a b).map_smul,
      minimalHalfLineJacobi_apply_single a b (k + 1) hn_min]
    change phaseUnitary _ = _
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul, phaseUnitary_single,
      phaseUnitary_single, phaseUnitary_single, mul_one, mul_one, mul_one, hsingle_smul (k + 2),
      hsingle_smul (k + 1), hsingle_smul k]
    have h1 : (-Complex.I) ^ (k + 1) * ((a (k + 1) : ℂ) * Complex.I ^ (k + 2)) =
        Complex.I * (a (k + 1) : ℂ) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
      linear_combination (Complex.I * (a (k + 1) : ℂ)) * hpow (k + 1)
    have h2 : (-Complex.I) ^ (k + 1) * ((b (k + 1) : ℂ) * Complex.I ^ (k + 1)) =
        (b (k + 1) : ℂ) := by
      linear_combination (b (k + 1) : ℂ) * hpow (k + 1)
    have h3 : (-Complex.I) ^ (k + 1) * ((a k : ℂ) * Complex.I ^ k) = -(Complex.I * (a k : ℂ)) := by
      rw [pow_succ]; linear_combination (-(Complex.I * (a k : ℂ))) * hpow k
    simp only [smul_add, smul_smul, h1, h2, h3, neg_smul, sub_eq_add_neg]

section UnitaryTransferRCLike

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

/-- Canonical bijection between self-adjoint extensions of `T` and self-adjoint extensions of
`T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')`. -/
def selfAdjointExtensionsEquivOfUnitaryConj (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H) :
    {A : H →ₗ.[𝕜] H // T ≤ A ∧ IsSelfAdjoint A} ≃
      {B : H' →ₗ.[𝕜] H' //
        T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') ≤ B ∧ IsSelfAdjoint B} where
  toFun A :=
    ⟨A.val.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H'),
      LinearPMap.conj_le_conj_iff.mpr A.property.1, A.property.2.conj U⟩
  invFun B :=
    ⟨B.val.conj ((U.symm : H' ≃L[𝕜] H) : H' ≃ₗ[𝕜] H), by
      simpa using
        LinearPMap.conj_le_conj_iff
          (e := ((U.symm : H' ≃L[𝕜] H) : H' ≃ₗ[𝕜] H)).mpr B.property.1,
      B.property.2.conj U.symm⟩
  left_inv A := by ext1; simp
  right_inv B := by ext1; simp

@[simp, grind =]
theorem selfAdjointExtensionsEquivOfUnitaryConj_apply (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H)
    (A : {A : H →ₗ.[𝕜] H // T ≤ A ∧ IsSelfAdjoint A}) :
    (selfAdjointExtensionsEquivOfUnitaryConj U T A : H' →ₗ.[𝕜] H') =
      A.val.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') := rfl

@[simp, grind =]
theorem selfAdjointExtensionsEquivOfUnitaryConj_symm_apply (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H)
    (B : {B : H' →ₗ.[𝕜] H' //
      T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') ≤ B ∧ IsSelfAdjoint B}) :
    ((selfAdjointExtensionsEquivOfUnitaryConj U T).symm B : H →ₗ.[𝕜] H) =
      B.val.conj ((U.symm : H' ≃L[𝕜] H) : H' ≃ₗ[𝕜] H) := rfl

end UnitaryTransferRCLike

section UnitaryTransferComplex

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Unitary conjugation maps each deficiency subspace $K_z(T)$ to $K_z(U T U^{-1})$. -/
theorem deficiencySubspace_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).deficiencySubspace z =
      (T.deficiencySubspace z).map U.toLinearMap := by
  let e : H ≃ₗ[ℂ] H' := ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')
  ext u'
  rw [LinearPMap.mem_deficiencySubspace_iff, Submodule.mem_map]
  constructor
  · intro hu'
    refine ⟨U.symm u', ?_, U.apply_symm_apply u'⟩
    rw [LinearPMap.mem_deficiencySubspace_iff]
    intro x
    have h := hu' ⟨U (x : H), LinearPMap.map_mem_conj_domain (e := e) x⟩
    have h1 : (T.conj e) ⟨U (x : H), LinearPMap.map_mem_conj_domain (e := e) x⟩ = U (T x) :=
      LinearPMap.conj_apply_map (e := e) x
    rw [h1, ← map_smul, ← map_sub] at h
    simpa only [← U.inner_map_map, U.apply_symm_apply] using h
  · rintro ⟨u, hu, rfl⟩
    rw [LinearPMap.mem_deficiencySubspace_iff] at hu
    intro x'
    let x : T.domain := ⟨U.symm (x' : H'), LinearPMap.mem_conj_domain_iff.mp x'.property⟩
    have h1 : (T.conj e) x' = U (T x) := by
      rw [LinearPMap.conj_apply]; rfl
    have h2 : (x' : H') = U (x : H) := (U.apply_symm_apply (x' : H')).symm
    rw [h1, h2, ← map_smul, ← map_sub]
    exact (U.inner_map_map u _).trans (hu x)

/-- Unitary conjugation preserves the complex `Module.finrank` of every deficiency subspace. -/
theorem finrank_deficiencySubspace_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    Module.finrank ℂ ((T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).deficiencySubspace z) =
      Module.finrank ℂ (T.deficiencySubspace z) := by
  rw [deficiencySubspace_unitaryConj]
  exact U.toLinearEquiv.finrank_map_eq (T.deficiencySubspace z)

section Complete

variable [CompleteSpace H] [CompleteSpace H']

/-- Unitary conjugation preserves and reflects deficiency indices $(1, 1)$. -/
theorem hasDeficiencyIndicesOneOne_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).HasDeficiencyIndicesOneOne ↔
      T.HasDeficiencyIndicesOneOne := by
  simp only [LinearPMap.hasDeficiencyIndicesOneOne_iff_finrank,
    finrank_deficiencySubspace_unitaryConj]

/-- Unitary conjugation preserves and reflects deficiency indices $(1, 1)$ of operator closures. -/
theorem hasDeficiencyIndicesOneOne_closure_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).closure.HasDeficiencyIndicesOneOne ↔
      T.closure.HasDeficiencyIndicesOneOne := by
  rw [LinearPMap.closure_conj (U : H ≃L[ℂ] H'), hasDeficiencyIndicesOneOne_unitaryConj_iff]

end Complete

end UnitaryTransferComplex

section UnitaryTransferSameUniv

universe u

variable {H H' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Unitary conjugation preserves the complex `Module.rank` of every deficiency subspace within the
same universe. -/
theorem rank_deficiencySubspace_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    Module.rank ℂ ((T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).deficiencySubspace z) =
      Module.rank ℂ (T.deficiencySubspace z) := by
  rw [deficiencySubspace_unitaryConj]
  exact ((T.deficiencySubspace z).equivMapOfInjective U.toLinearMap U.injective).rank_eq.symm

/-- Unitary conjugation preserves and reflects paired deficiency indices $(n_+, n_-)$ within the
same universe. -/
theorem hasDeficiencyIndices_unitaryConj_iff [CompleteSpace H] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (nPos nNeg : Cardinal) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).HasDeficiencyIndices nPos nNeg ↔
      T.HasDeficiencyIndices nPos nNeg := by
  simp only [LinearPMap.hasDeficiencyIndices_iff, rank_deficiencySubspace_unitaryConj]

end UnitaryTransferSameUniv

/-! ### Positive Limit-Circle Witness and Negative Sharpness Witness -/

private lemma berezanskii_pow_two_hypotheses :
    (∀ n : ℕ, 0 < (2 : ℝ) ^ n) ∧
      (∃ C : ℝ, ∀ n : ℕ, |(0 : ℕ → ℝ) n| ≤ C) ∧
      Summable (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ (n + 1)) ^ 2) :=
  ⟨fun _ ↦ by positivity, ⟨0, fun _ ↦ by simp⟩,
    (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).congr
      fun n ↦ by rw [inv_pow],
    ⟨0, fun n _ ↦ le_of_eq (by ring)⟩⟩

/-- **Positive limit-circle witness.** For $a_n = 2^n$ and $b = 0$, the closure of
`minimalHalfLineJacobi a 0` has deficiency indices $(1, 1)$. -/
theorem hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_pow_two :
    (minimalHalfLineJacobi (fun n : ℕ ↦ (2 : ℝ) ^ n) 0).closure.HasDeficiencyIndicesOneOne :=
  hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_berezanskii
    berezanskii_pow_two_hypotheses.1 berezanskii_pow_two_hypotheses.2.1
    berezanskii_pow_two_hypotheses.2.2.1 berezanskii_pow_two_hypotheses.2.2.2

/-- For $a_n = 2^n$ and $b = 0$, `minimalHalfLineJacobi a 0` is not essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_pow_two :
    ¬ (minimalHalfLineJacobi (fun n : ℕ ↦ (2 : ℝ) ^ n) 0).IsEssentiallySelfAdjoint :=
  not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_berezanskii
    berezanskii_pow_two_hypotheses.1 berezanskii_pow_two_hypotheses.2.1
    berezanskii_pow_two_hypotheses.2.2.1 berezanskii_pow_two_hypotheses.2.2.2

/-- For $a_n = 2^n$ and $b = 0$, `minimalHalfLineJacobi a 0` admits distinct self-adjoint
extensions parametrized by `Circle`. -/
theorem exists_distinct_selfAdjoint_extensions_pow_two :
    ∃ A₁ A₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      minimalHalfLineJacobi (fun n : ℕ ↦ (2 : ℝ) ^ n) 0 ≤ A₁ ∧ IsSelfAdjoint A₁ ∧
      minimalHalfLineJacobi (fun n : ℕ ↦ (2 : ℝ) ^ n) 0 ≤ A₂ ∧ IsSelfAdjoint A₂ ∧ A₁ ≠ A₂ := by
  let e := selfAdjointExtensionsEquivCircleOfBerezanskii (fun n : ℕ ↦ (2 : ℝ) ^ n) 0
    berezanskii_pow_two_hypotheses.1 berezanskii_pow_two_hypotheses.2.1
    berezanskii_pow_two_hypotheses.2.2.1 berezanskii_pow_two_hypotheses.2.2.2
  exact ⟨(e.symm 1).val, (e.symm (-1)).val, (e.symm 1).property.1, (e.symm 1).property.2,
    (e.symm (-1)).property.1, (e.symm (-1)).property.2,
    fun hEq ↦ (Circle.neg_ne_self (1 : Circle)).symm (e.symm.injective (Subtype.ext hEq))⟩

/-- Conjugating the $a_n = 2^n, b = 0$ witness by `phaseUnitary` preserves deficiency indices
$(1, 1)$ of its closure. -/
theorem hasDeficiencyIndicesOneOne_closure_unitaryConj_phaseUnitary_pow_two :
    ((minimalHalfLineJacobi (fun n : ℕ ↦ (2 : ℝ) ^ n) 0).conj
      phaseUnitary.toContinuousLinearEquiv.toLinearEquiv).closure.HasDeficiencyIndicesOneOne :=
  (hasDeficiencyIndicesOneOne_closure_unitaryConj_iff phaseUnitary
    (minimalHalfLineJacobi (fun n : ℕ ↦ (2 : ℝ) ^ n) 0)).mpr
    hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_pow_two

/-- **Negative sharpness witness (summability failure).** The constant off-diagonal sequence
$a_n = 1$ satisfies $a_n > 0$ and log-concavity $a_{n+2} a_n \le a_{n+1}^2$, and $b = 0$ is
bounded, yet $\sum_{n=0}^{\infty} a_n^{-1}$ diverges. -/
theorem not_summable_inv_one : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)⁻¹) := by
  intro hsum
  have ht : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    have hcof := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hcof
    simpa only [inv_one] using hcof
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- **Negative sharpness witness (essential self-adjointness).** For $a_n = 1$ and $b = 0$,
`minimalHalfLineJacobi (fun _ ↦ 1) 0` is essentially self-adjoint, witnessed by the non-$\ell^2$
formal eigensolution $v_n = n + 1$ at $\lambda = 2$. -/
theorem isEssentiallySelfAdjoint_minimalHalfLineJacobi_one_zero :
    (minimalHalfLineJacobi (fun _ : ℕ ↦ (1 : ℝ)) 0).IsEssentiallySelfAdjoint := by
  have hv : ∀ n : ℕ,
      halfLineFormalDiff (fun _ : ℕ ↦ (1 : ℝ)) 0 (fun k ↦ (((k + 1 : ℝ)) : ℂ)) n =
        ((2 : ℝ) : ℂ) * (((n + 1 : ℝ)) : ℂ) := fun n ↦ by
    cases n with
    | zero =>
      simp only [halfLineFormalDiff_zero, Pi.zero_apply, Complex.ofReal_one, Complex.ofReal_zero,
        Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero]
      push_cast; ring
    | succ k =>
      simp only [halfLineFormalDiff_succ, Pi.zero_apply, Complex.ofReal_one, Complex.ofReal_zero,
        one_mul, zero_mul, add_zero]
      push_cast; ring
  refine isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq
    (fun _ ↦ zero_lt_one) hv fun hsum ↦ ?_
  have ht : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    have hcof := hsum.tendsto_cofinite_zero; rwa [Nat.cofinite_eq_atTop] at hcof
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith)
  linarith

end JacobiOperator

end
