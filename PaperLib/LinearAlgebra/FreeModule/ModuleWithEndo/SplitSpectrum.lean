module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Eigenvalues, Semisimplicity, and Upper-Triangular Split Spectrum

This module formalizes spectral notions for modules equipped with a linear endomorphism over a
commutative ring and over fields:
1. Eigenvalues (`HasEigenvalue`), agreement with `Module.End.HasEigenvalue` and nonzero eigenspaces
   (`hasEigenvalue_iff_end_hasEigenvalue`, `hasEigenvalue_iff_eigenspace_ne_bot`), invariance under
   categorical isomorphisms and intertwining linear equivalences (`hasEigenvalue_iff_of_iso`,
   `hasEigenvalue_iff_of_linearEquiv`), scalar rescaling laws (`hasEigenvalue_neg_smul_iff`,
   `hasEigenvalue_inv_neg_smul_iff`), and non-degeneracy witnesses on `zeroEndo` and `idEndo`.
2. Semisimplicity (`IsSemisimple`) via eigenvector bases, eigenspace-span and module-theoretic
   semisimplicity bridges (`IsSemisimple.iSup_eigenspace_eq_top`, `IsSemisimple.endIsSemisimple`),
   invariance under intertwining equivalences and isomorphisms (`isSemisimple_iff_of_linearEquiv`,
   `isSemisimple_iff_of_iso`), vanishing of nilpotent semisimple endomorphisms over reduced rings
   (`eq_zero_of_isSemisimple_of_comp_self_eq_zero`), the rank-two non-scalar diagonal projection
   (`diagZeroOneFinTwo`, `isSemisimple_diagZeroOneFinTwo`), and the non-semisimple nilpotent Jordan
   block witness (`nilpotentTwoByTwo`, `not_isSemisimple_nilpotentTwoByTwo`).
3. Upper-triangular split-spectrum objects (`HasSplitSpectrum`) over a field $\overline{K}$ in a
   finite linearly ordered basis, realization of all eigenvalues among diagonal entries
   (`hasEigenvalue_imp_eq_diag_of_hasSplitSpectrum`), invariance under isomorphisms and scalar
   rescaling (`hasSplitSpectrum_iff_of_iso`, `hasSplitSpectrum_smul_endo`,
   `hasSplitSpectrum_baseChangeObj_smul_endo`), split spectrum of rank-one objects and rank-two
   diagonal and nilpotent Jordan block objects (`hasSplitSpectrum_diagZeroOneFinTwo`,
   `hasSplitSpectrum_nilpotentTwoByTwo`), and the rational quarter-turn rotation non-tautology
   witness (`quarterTurnRat`, `not_hasSplitSpectrum_quarterTurnRat`).

## Main declarations

- `ModuleWithEndo.HasEigenvalue`, `ModuleWithEndo.hasEigenvalue_iff`,
  `ModuleWithEndo.hasEigenvalue_iff_end_hasEigenvalue`: eigenvalue predicate for linear
  endomorphisms and bridge to `Module.End.HasEigenvalue`.
- `ModuleWithEndo.IsSemisimple`, `ModuleWithEndo.isSemisimple_iff`,
  `ModuleWithEndo.IsSemisimple.endIsSemisimple`, `ModuleWithEndo.diagZeroOneFinTwo`,
  `ModuleWithEndo.nilpotentTwoByTwo`: semisimplicity via eigenvector bases, bridge to
  `Module.End.IsSemisimple`, and rank-two diagonal and nilpotent Jordan block models.
- `ModuleWithEndo.HasSplitSpectrum`, `ModuleWithEndo.hasSplitSpectrum_iff`,
  `ModuleWithEndo.quarterTurnRat`: upper-triangular split-spectrum predicate over fields and
  rational rotation witness.
-/

public section

namespace PaperLib

section EndoSplitSpectrum

/- `ModuleWithEndo.{u} R` bundles a `Type u` module over `R : Type u`, and basis index types in
`IsSemisimple` and `HasSplitSpectrum` are quantified in the same universe `u`. -/
universe u

open CategoryTheory

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- An element $\mu \in R$ is an eigenvalue of an $R$-linear endomorphism $f : M \toₗ[R] M$ if
there exists a nonzero vector $v \in M$ such that $f(v) = \mu \cdot v$. -/
@[expose]
def HasEigenvalue {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (μ : R) : Prop :=
  ∃ v : M, v ≠ 0 ∧ f v = μ • v

/-- Equational unfolding of `HasEigenvalue`. -/
lemma hasEigenvalue_def {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (μ : R) :
    HasEigenvalue f μ = (∃ v : M, v ≠ 0 ∧ f v = μ • v) :=
  rfl

/-- Unfolding characterization of `HasEigenvalue`. -/
@[grind =]
lemma hasEigenvalue_iff {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (μ : R) :
    HasEigenvalue f μ ↔ ∃ v : M, v ≠ 0 ∧ f v = μ • v :=
  Iff.rfl

/-- `ModuleWithEndo.HasEigenvalue` agrees with `Module.End.HasEigenvalue` for any $R$-linear
endomorphism $f : M \toₗ[R] M$. -/
lemma hasEigenvalue_iff_end_hasEigenvalue {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (μ : R) :
    HasEigenvalue f μ ↔ Module.End.HasEigenvalue f μ := by
  constructor
  · rintro ⟨v, hv, hfv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hfv, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

/-- A scalar $\mu \in R$ satisfies `HasEigenvalue f μ` if and only if the eigenspace
`Module.End.eigenspace f μ` is nonzero. -/
lemma hasEigenvalue_iff_eigenspace_ne_bot {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (μ : R) :
    HasEigenvalue f μ ↔ Module.End.eigenspace f μ ≠ ⊥ :=
  (hasEigenvalue_iff_end_hasEigenvalue f μ).trans Module.End.hasEigenvalue_iff

/-- Over a nontrivial ring $R$, the identity endomorphism on $R$ has eigenvalue $1$. -/
@[simp]
lemma hasEigenvalue_id_one [Nontrivial R] :
    HasEigenvalue (LinearMap.id : R →ₗ[R] R) (1 : R) :=
  ⟨1, one_ne_zero, by simp⟩

/-- Over any commutative ring $R$, the zero endomorphism on $R$ does not have eigenvalue $1$. -/
@[simp]
lemma not_hasEigenvalue_zero_one :
    ¬ HasEigenvalue (0 : R →ₗ[R] R) (1 : R) := by
  rintro ⟨v, hv, h⟩
  simp only [LinearMap.zero_apply, one_smul] at h
  exact hv h.symm

/-- On any nontrivial ring $R$, $0$ is an eigenvalue of `(zeroEndo R).endo`. -/
lemma hasEigenvalue_zero_of_nontrivial [Nontrivial R] :
    HasEigenvalue (zeroEndo R).endo 0 :=
  ⟨1, one_ne_zero, by simp⟩

/-- Non-tautology of `HasEigenvalue`: over a domain $R$, the zero-endomorphism object `zeroEndo R`
has no nonzero eigenvalues. -/
lemma not_hasEigenvalue_zeroEndo_of_ne_zero [IsDomain R] {α : R} (hα : α ≠ 0) :
    ¬ HasEigenvalue (zeroEndo R).endo α := by
  rintro ⟨v, hv, heq⟩
  simp only [LinearMap.zero_apply, smul_eq_mul, eq_comm, mul_eq_zero] at heq
  exact heq.elim hα hv

private lemma hasEigenvalue_of_linearEquiv
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) {f₁ : M₁ →ₗ[R] M₁} {f₂ : M₂ →ₗ[R] M₂}
    (hcomm : ∀ m : M₁, e (f₁ m) = f₂ (e m)) {μ : R} (h : HasEigenvalue f₁ μ) :
    HasEigenvalue f₂ μ := by
  rcases h with ⟨v, hv, hfv⟩
  exact ⟨e v, e.map_ne_zero_iff.mpr hv, by rw [← hcomm v, hfv, map_smul]⟩

/-- Isomorphic objects in `ModuleWithEndo R` have the same eigenvalues. -/
lemma hasEigenvalue_iff_of_iso {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) (μ : R) :
    HasEigenvalue X.endo μ ↔ HasEigenvalue Y.endo μ :=
  ⟨hasEigenvalue_of_linearEquiv (isoToLinearEquiv e) (isoToLinearEquiv_endo e),
    hasEigenvalue_of_linearEquiv (isoToLinearEquiv e.symm) (isoToLinearEquiv_endo e.symm)⟩

/-- Endomorphisms intertwined by a linear equivalence have the same eigenvalues. -/
lemma hasEigenvalue_iff_of_linearEquiv
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) {f₁ : M₁ →ₗ[R] M₁} {f₂ : M₂ →ₗ[R] M₂}
    (hcomm : ∀ m : M₁, e (f₁ m) = f₂ (e m)) (μ : R) :
    HasEigenvalue f₁ μ ↔ HasEigenvalue f₂ μ :=
  ⟨hasEigenvalue_of_linearEquiv e hcomm,
    hasEigenvalue_of_linearEquiv e.symm fun w ↦
      e.injective (by rw [e.apply_symm_apply, hcomm, e.apply_symm_apply])⟩

/-- Rescaling an endomorphism $f : M \toₗ[K] M$ over a field $K$ by $-d$ ($d \ne 0$) scales
eigenvalues by $-d$: $\mu$ is an eigenvalue of $(-d) \cdot f$ if and only if $-\mu / d$ is an
eigenvalue of $f$. -/
lemma hasEigenvalue_neg_smul_iff {K : Type*} [Field K]
    {M : Type*} [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] M) {d : K} (hd : d ≠ 0) (μ : K) :
    HasEigenvalue ((-d) • f) μ ↔ HasEigenvalue f (-μ / d) := by
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congr_arg ((-d)⁻¹ • ·) h
    rw [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hd), one_smul,
      smul_smul, inv_neg, neg_mul, ← div_eq_inv_mul, ← neg_div] at h1
    exact h1
  · rw [LinearMap.smul_apply, h, smul_smul]
    congr 1
    field_simp [hd]

/-- Rescaling an endomorphism $f : M \toₗ[K] M$ over a field $K$ by $(-d)^{-1}$ ($d \ne 0$)
scales eigenvalues by $(-d)^{-1}$: $\mu$ is an eigenvalue of $(-d)^{-1} f$ if and only if
$-d \mu$ is an eigenvalue of $f$. -/
lemma hasEigenvalue_inv_neg_smul_iff {K : Type*} [Field K]
    {M : Type*} [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] M) {d : K} (hd : d ≠ 0) (μ : K) :
    HasEigenvalue ((-d)⁻¹ • f) μ ↔ HasEigenvalue f (-d * μ) := by
  have h := hasEigenvalue_neg_smul_iff f (inv_ne_zero hd) μ
  have hscalar : -μ / d⁻¹ = -d * μ := by rw [div_inv_eq_mul]; ring
  rwa [← inv_neg, hscalar] at h

/-- An $R$-linear endomorphism $f : M \toₗ[R] M$ is semisimple (diagonalizable over $R$) if $M$
admits an $R$-basis of eigenvectors of $f$. -/
@[expose]
def IsSemisimple {M : Type u} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) : Prop :=
  ∃ (ι : Type u) (b : Module.Basis ι R M) (μ : ι → R), ∀ i : ι, f (b i) = μ i • b i

/-- Equational unfolding of `ModuleWithEndo.IsSemisimple`. -/
lemma isSemisimple_def {M : Type u} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) :
    IsSemisimple f =
      (∃ (ι : Type u) (b : Module.Basis ι R M) (μ : ι → R), ∀ i : ι, f (b i) = μ i • b i) :=
  rfl

/-- Unfolding characterization of `ModuleWithEndo.IsSemisimple`. -/
@[grind =]
lemma isSemisimple_iff {M : Type u} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) :
    IsSemisimple f ↔
      ∃ (ι : Type u) (b : Module.Basis ι R M) (μ : ι → R), ∀ i : ι, f (b i) = μ i • b i :=
  Iff.rfl

/-- An endomorphism admitting a basis of eigenvectors is semisimple. -/
lemma isSemisimple_of_basis_smul {M : Type u} [AddCommGroup M] [Module R M]
    {f : M →ₗ[R] M} {ι : Type u} (b : Module.Basis ι R M) (μ : ι → R)
    (hb : ∀ i : ι, f (b i) = μ i • b i) :
    IsSemisimple f :=
  ⟨ι, b, μ, hb⟩

/-- If an $R$-linear endomorphism $f : M \toₗ[R] M$ admits an eigenvector basis (`IsSemisimple f`),
then its eigenspaces span $M$. -/
lemma IsSemisimple.iSup_eigenspace_eq_top {M : Type u} [AddCommGroup M] [Module R M]
    {f : M →ₗ[R] M} (hf : IsSemisimple f) :
    (⨆ μ : R, Module.End.eigenspace f μ) = ⊤ := by
  rcases hf with ⟨ι, b, μ, hb⟩
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (μ i) (Module.End.mem_eigenspace_iff.mpr (hb i))

/-- Over a semisimple $R$-module $M$ (in particular, over any field), diagonalizability via an
eigenvector basis (`ModuleWithEndo.IsSemisimple f`) implies module-theoretic semisimplicity
(`Module.End.IsSemisimple f`). -/
theorem IsSemisimple.endIsSemisimple {M : Type u} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] {f : M →ₗ[R] M} (hf : IsSemisimple f) :
    Module.End.IsSemisimple f :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top hf.iSup_eigenspace_eq_top

/-- Over a reduced ring $R$, a semisimple endomorphism $f$ satisfying $f \circ f = 0$ is zero. -/
lemma eq_zero_of_isSemisimple_of_comp_self_eq_zero [IsReduced R]
    {M : Type u} [AddCommGroup M] [Module R M] {f : M →ₗ[R] M}
    (hss : IsSemisimple f) (hnil : f.comp f = 0) :
    f = 0 := by
  rcases hss with ⟨ι, b, μ, hb⟩
  apply b.ext
  intro i
  have h2 : f (f (b i)) = 0 := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hnil (b i)
  rw [hb i, map_smul, hb i, smul_smul] at h2
  have hcoeff : μ i * μ i = 0 := by
    have hrepr := congr_arg (fun x ↦ b.repr x i) h2
    simpa [Module.Basis.repr_self, Finsupp.single_eq_same] using hrepr
  have hμ : μ i = 0 := IsReduced.eq_zero (μ i) ⟨2, by simpa [sq] using hcoeff⟩
  simp [hb i, hμ]

private lemma isSemisimple_of_linearEquiv
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) {f₁ : M₁ →ₗ[R] M₁} {f₂ : M₂ →ₗ[R] M₂}
    (hcomm : ∀ m : M₁, e (f₁ m) = f₂ (e m)) (h : IsSemisimple f₁) :
    IsSemisimple f₂ := by
  rcases h with ⟨ι, b, μ, hb⟩
  exact ⟨ι, b.map e, μ, fun i ↦ by simp [← hcomm (b i), hb i]⟩

/-- Endomorphisms intertwined by a linear equivalence are simultaneously semisimple. -/
lemma isSemisimple_iff_of_linearEquiv
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) {f₁ : M₁ →ₗ[R] M₁} {f₂ : M₂ →ₗ[R] M₂}
    (hcomm : ∀ m : M₁, e (f₁ m) = f₂ (e m)) :
    IsSemisimple f₁ ↔ IsSemisimple f₂ :=
  ⟨isSemisimple_of_linearEquiv e hcomm,
    isSemisimple_of_linearEquiv e.symm fun w ↦
      e.injective (by rw [e.apply_symm_apply, hcomm, e.apply_symm_apply])⟩

/-- Isomorphic objects in `ModuleWithEndo R` have simultaneously semisimple endomorphisms. -/
lemma isSemisimple_iff_of_iso {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) :
    IsSemisimple X.endo ↔ IsSemisimple Y.endo :=
  isSemisimple_iff_of_linearEquiv (isoToLinearEquiv e) (isoToLinearEquiv_endo e)

variable (R) in
/-- The zero endomorphism on `zeroEndo R` is semisimple. -/
lemma isSemisimple_zeroEndo :
    IsSemisimple (zeroEndo R).endo :=
  ⟨PUnit.{u + 1}, Module.Basis.singleton PUnit R, fun _ ↦ 0, fun _ ↦ by simp⟩

variable (R) in
/-- The rank-$2$ free module `Fin 2 → R` equipped with the non-scalar diagonal coordinate
projection $(x_0, x_1) \mapsto (0, x_1)$ having eigenvalues $0$ and $1$. -/
abbrev diagZeroOneFinTwo : ModuleWithEndo.{u} R where
  M := Fin 2 → R
  endo := LinearMap.single R (fun _ : Fin 2 ↦ R) 1 ∘ₗ LinearMap.proj 1

variable (R) in
/-- Equational unfolding of `diagZeroOneFinTwo R`. -/
lemma diagZeroOneFinTwo_def :
    diagZeroOneFinTwo R =
      { M := Fin 2 → R
        endo := LinearMap.single R (fun _ : Fin 2 ↦ R) 1 ∘ₗ LinearMap.proj 1 } :=
  rfl

variable (R) in
/-- Underlying carrier of `diagZeroOneFinTwo R`. -/
lemma diagZeroOneFinTwo_M : (diagZeroOneFinTwo R).M = (Fin 2 → R) :=
  rfl

variable (R) in
/-- Distinguished endomorphism of `diagZeroOneFinTwo R`. -/
lemma diagZeroOneFinTwo_endo :
    (diagZeroOneFinTwo R).endo =
      LinearMap.single R (fun _ : Fin 2 ↦ R) 1 ∘ₗ LinearMap.proj 1 :=
  rfl

/-- Over any nontrivial commutative ring $R$, the endomorphism of `diagZeroOneFinTwo R` is not a
scalar multiple $c \cdot \mathrm{id}$ of the identity map. -/
lemma diagZeroOneFinTwo_endo_ne_smul_id [Nontrivial R] (c : R) :
    (diagZeroOneFinTwo R).endo ≠ c • LinearMap.id := by
  intro h
  have h0 : (0 : R) = c := by
    simpa using congr_fun (LinearMap.congr_fun h (fun _ : Fin 2 ↦ (1 : R))) 0
  have h1 : (1 : R) = c := by
    simpa using congr_fun (LinearMap.congr_fun h (fun _ : Fin 2 ↦ (1 : R))) 1
  exact one_ne_zero (h1.trans h0.symm)

variable (R) in
/-- The rank-$2$ diagonal projection `diagZeroOneFinTwo R` on `Fin 2 → R` is semisimple with
eigenvector basis `Pi.basisFun R (Fin 2)` and eigenvalues $(0, 1)$. -/
lemma isSemisimple_diagZeroOneFinTwo :
    IsSemisimple (diagZeroOneFinTwo R).endo := by
  refine ⟨ULift.{u} (Fin 2), (Pi.basisFun R (Fin 2)).reindex Equiv.ulift.symm,
    fun i ↦ if i.down = 0 then 0 else 1, fun ⟨i⟩ ↦ ?_⟩
  fin_cases i <;> ext j <;> fin_cases j <;> simp

variable (R) in
/-- The rank-$2$ module $R \times R$ equipped with the nilpotent Jordan block endomorphism
$(x, y) \mapsto (y, 0)$. -/
abbrev nilpotentTwoByTwo : ModuleWithEndo.{u} R where
  M := R × R
  endo := LinearMap.inl R R R ∘ₗ LinearMap.snd R R R

variable (R) in
/-- Equational unfolding of `nilpotentTwoByTwo R`. -/
lemma nilpotentTwoByTwo_def :
    nilpotentTwoByTwo R =
      { M := R × R
        endo := LinearMap.inl R R R ∘ₗ LinearMap.snd R R R } :=
  rfl

variable (R) in
/-- Underlying carrier of `nilpotentTwoByTwo R`. -/
lemma nilpotentTwoByTwo_M : (nilpotentTwoByTwo R).M = (R × R) :=
  rfl

/-- Action of the nilpotent Jordan block endomorphism `(nilpotentTwoByTwo R).endo`. -/
lemma nilpotentTwoByTwo_endo_apply (p : R × R) :
    (nilpotentTwoByTwo R).endo p = (p.2, 0) :=
  rfl

variable (R) in
/-- Non-tautology of `ModuleWithEndo.IsSemisimple`: over any nontrivial reduced ring $R$, the
nonzero nilpotent Jordan block `nilpotentTwoByTwo R` is not semisimple. -/
lemma not_isSemisimple_nilpotentTwoByTwo [IsReduced R] [Nontrivial R] :
    ¬ IsSemisimple (nilpotentTwoByTwo R).endo := by
  intro hss
  have hnil : (nilpotentTwoByTwo R).endo.comp (nilpotentTwoByTwo R).endo = 0 :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have h0 := eq_zero_of_isSemisimple_of_comp_self_eq_zero hss hnil
  have h1 : (1 : R) = 0 := by
    simpa using congr_arg Prod.fst (LinearMap.congr_fun h0 ((0 : R), (1 : R)))
  exact one_ne_zero h1

/-- An object $U \in \mathrm{Mod}_{\overline{K}}^{\mathrm{end}}$ over a field $\overline{K}$ has
split spectrum if $U.M$ admits a finite linearly ordered $\overline{K}$-basis
$b = (b_i)_{i \in \iota}$ with respect to which $U.\mathrm{endo}$ is upper-triangular with diagonal
entries $\mathrm{diag} : \iota \to \overline{K}$, and each diagonal entry $\mathrm{diag}(i)$ is
realized as an eigenvalue of $U.\mathrm{endo}$. -/
@[expose]
def HasSplitSpectrum {Kbar : Type u} [Field Kbar] (U : ModuleWithEndo.{u} Kbar) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι)
    (b : Module.Basis ι Kbar U.M) (diag : ι → Kbar),
    (∀ j i : ι, j < i → b.repr (U.endo (b j)) i = 0) ∧
    (∀ j : ι, b.repr (U.endo (b j)) j = diag j) ∧
    (∀ i : ι, HasEigenvalue U.endo (diag i))

/-- Equational unfolding of `HasSplitSpectrum`. -/
lemma hasSplitSpectrum_def {Kbar : Type u} [Field Kbar] (U : ModuleWithEndo.{u} Kbar) :
    HasSplitSpectrum U =
      (∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι)
        (b : Module.Basis ι Kbar U.M) (diag : ι → Kbar),
        (∀ j i : ι, j < i → b.repr (U.endo (b j)) i = 0) ∧
        (∀ j : ι, b.repr (U.endo (b j)) j = diag j) ∧
        (∀ i : ι, HasEigenvalue U.endo (diag i))) :=
  rfl

/-- Unfolding characterization of `HasSplitSpectrum`. -/
@[grind =]
lemma hasSplitSpectrum_iff {Kbar : Type u} [Field Kbar] (U : ModuleWithEndo.{u} Kbar) :
    HasSplitSpectrum U ↔
      ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι)
        (b : Module.Basis ι Kbar U.M) (diag : ι → Kbar),
        (∀ j i : ι, j < i → b.repr (U.endo (b j)) i = 0) ∧
        (∀ j : ι, b.repr (U.endo (b j)) j = diag j) ∧
        (∀ i : ι, HasEigenvalue U.endo (diag i)) :=
  Iff.rfl

/-- If an endomorphism $f : M \toₗ[\overline{K}] M$ over a field $\overline{K}$ is
upper-triangular with diagonal entries $\mathrm{diag} : \iota \to \overline{K}$ with respect to a
finite linearly ordered basis $b$, then every eigenvalue $\mu$ of $f$ equals $\mathrm{diag}(i)$ for
some $i \in \iota$. -/
lemma hasEigenvalue_imp_eq_diag_of_hasSplitSpectrum {Kbar : Type u} [Field Kbar]
    {M : Type u} [AddCommGroup M] [Module Kbar M] {f : M →ₗ[Kbar] M}
    {ι : Type u} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι Kbar M) (diag : ι → Kbar)
    (h_up : ∀ j i : ι, j < i → b.repr (f (b j)) i = 0)
    (h_diag : ∀ j : ι, b.repr (f (b j)) j = diag j)
    {μ : Kbar} (hμ : HasEigenvalue f μ) :
    ∃ i : ι, μ = diag i := by
  cases nonempty_fintype ι
  rcases hμ with ⟨v, hv, hfv⟩
  have hsupp : (b.repr v).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (b.repr.map_ne_zero_iff.mpr hv)
  let m : ι := (b.repr v).support.max' hsupp
  have hm_mem : m ∈ (b.repr v).support := Finset.max'_mem _ hsupp
  have hm_ne : b.repr v m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
  have h1 : b.repr (f v) m = μ * b.repr v m := by
    rw [hfv, map_smul, smul_apply, smul_eq_mul]
  have h2 : b.repr (f v) m = diag m * b.repr v m := by
    conv_lhs => rw [← b.sum_repr v, map_sum, map_sum]
    rw [sum_apply, Finset.sum_eq_single m]
    · simp [h_diag m, mul_comm]
    · intro j _ hjm
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · simp [h_up j m hlt]
      · have hj_zero : b.repr v j = 0 := by
          by_contra hj_ne
          exact not_le_of_gt hgt (Finset.le_max' _ j (Finsupp.mem_support_iff.mpr hj_ne))
        simp [hj_zero]
    · intro hm_univ
      exact False.elim (hm_univ (Finset.mem_univ m))
  exact ⟨m, mul_right_cancel₀ hm_ne (h1.symm.trans h2)⟩

/-- Transporting `HasSplitSpectrum` along a morphism-induced isomorphism in
`ModuleWithEndo.{u} Kbar`. -/
lemma hasSplitSpectrum_of_iso {Kbar : Type u} [Field Kbar]
    {U W : ModuleWithEndo.{u} Kbar} (e : U ≅ W) (hU : HasSplitSpectrum U) :
    HasSplitSpectrum W := by
  rcases hU with ⟨ι, hfin, hord, b, diag, h_up, h_diag, h_eig⟩
  let eL := isoToLinearEquiv e
  have hrepr (j : ι) : (b.map eL).repr (W.endo ((b.map eL) j)) = b.repr (U.endo (b j)) := by
    rw [Module.Basis.map_repr, Module.Basis.map_apply, LinearEquiv.trans_apply,
      ← isoToLinearEquiv_endo e (b j), eL.symm_apply_apply]
  refine ⟨ι, hfin, hord, b.map eL, diag, ?_, ?_, ?_⟩
  · intro j i hji
    rw [hrepr j]
    exact h_up j i hji
  · intro j
    rw [hrepr j]
    exact h_diag j
  · intro i
    exact (hasEigenvalue_iff_of_iso e (diag i)).mp (h_eig i)

/-- Isomorphic objects in `ModuleWithEndo.{u} Kbar` simultaneously satisfy `HasSplitSpectrum`. -/
lemma hasSplitSpectrum_iff_of_iso {Kbar : Type u} [Field Kbar]
    {U W : ModuleWithEndo.{u} Kbar} (e : U ≅ W) :
    HasSplitSpectrum U ↔ HasSplitSpectrum W :=
  ⟨hasSplitSpectrum_of_iso e, hasSplitSpectrum_of_iso e.symm⟩

/-- Scaling the endomorphism of $U \in \mathrm{Mod}_{\overline{K}}^{\mathrm{end}}$ by any scalar
$c \in \overline{K}$ preserves `HasSplitSpectrum`. -/
lemma hasSplitSpectrum_smul_endo {Kbar : Type u} [Field Kbar]
    {U : ModuleWithEndo.{u} Kbar} (hU : HasSplitSpectrum U) (c : Kbar) :
    HasSplitSpectrum ({ M := U.M, endo := c • U.endo } : ModuleWithEndo.{u} Kbar) := by
  rcases hU with ⟨ι, hfin, hord, b, diag, h_up, h_diag, h_eig⟩
  refine ⟨ι, hfin, hord, b, fun i ↦ c * diag i, ?_, ?_, ?_⟩
  · intro j i hji
    simp [h_up j i hji]
  · intro j
    simp [h_diag j]
  · intro i
    rcases h_eig i with ⟨v, hv, hfv⟩
    refine ⟨v, hv, ?_⟩
    simp only [LinearMap.smul_apply, hfv, smul_smul]

/-- Base change to $\overline{K}$ of an $R$-module with endomorphism scaled by $c \in R$ preserves
`HasSplitSpectrum`. -/
lemma hasSplitSpectrum_baseChangeObj_smul_endo {Kbar : Type u} [Field Kbar] [Algebra R Kbar]
    {X : ModuleWithEndo.{u} R} (hX : HasSplitSpectrum (X.baseChangeObj Kbar)) (c : R) :
    HasSplitSpectrum
      (({ M := X.M, endo := c • X.endo } : ModuleWithEndo.{u} R).baseChangeObj Kbar) := by
  rcases hasSplitSpectrum_smul_endo hX (algebraMap R Kbar c) with
    ⟨ι, hfin, hord, b, diag, h_up, h_diag, h_eig⟩
  refine ⟨ι, hfin, hord, b, diag, ?_, ?_, ?_⟩ <;>
    rwa [baseChangeObj_smul_endo Kbar X c]

/-- A rank-$1$ vector space over $\overline{K}$ equipped with scalar multiplication by
$c \in \overline{K}$ has split spectrum. -/
lemma hasSplitSpectrum_scalarEndo {Kbar : Type u} [Field Kbar] (c : Kbar) :
    HasSplitSpectrum ({ M := Kbar, endo := c • LinearMap.id } : ModuleWithEndo.{u} Kbar) := by
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance,
    Module.Basis.singleton PUnit.{u + 1} Kbar, fun _ ↦ c, ?_, ?_, ?_⟩
  · intro j i hji
    exact False.elim (lt_irrefl _ (Subsingleton.elim j i ▸ hji))
  · intro j
    simp [Module.Basis.singleton_apply, Module.Basis.singleton_repr]
  · intro _
    exact ⟨1, one_ne_zero, by simp⟩

/-- The rank-$1$ zero-endomorphism object `zeroEndo Kbar` over a field $\overline{K}$ has split
spectrum. -/
lemma hasSplitSpectrum_zeroEndo (Kbar : Type u) [Field Kbar] :
    HasSplitSpectrum (zeroEndo Kbar) := by
  simpa using hasSplitSpectrum_scalarEndo (0 : Kbar)

/-- The base change of `{ M := R, endo := c • LinearMap.id }` to any $R$-algebra field
$\overline{K}$ has split spectrum. -/
lemma hasSplitSpectrum_baseChangeObj_scalarEndo (Kbar : Type u) [Field Kbar] [Algebra R Kbar]
    (c : R) :
    HasSplitSpectrum
      (({ M := R, endo := c • LinearMap.id } : ModuleWithEndo.{u} R).baseChangeObj Kbar) :=
  (hasSplitSpectrum_iff_of_iso (baseChangeScalarEndoIso Kbar c)).mpr
    (hasSplitSpectrum_scalarEndo (algebraMap R Kbar c))

/-- The base change of `zeroEndo R` to any $R$-algebra field $\overline{K}$ has split
spectrum. -/
lemma hasSplitSpectrum_baseChangeObj_zeroEndo (Kbar : Type u) [Field Kbar] [Algebra R Kbar] :
    HasSplitSpectrum ((zeroEndo R).baseChangeObj Kbar) :=
  (hasSplitSpectrum_iff_of_iso (baseChangeZeroEndoIso Kbar)).mpr (hasSplitSpectrum_zeroEndo Kbar)

private lemma ulift_fin_two_eq_of_lt {j i : ULift.{u} (Fin 2)} (h : j < i) :
    j = ⟨0⟩ ∧ i = ⟨1⟩ := by
  rcases j with ⟨j⟩
  rcases i with ⟨i⟩
  have hlt : j < i := h
  fin_cases j <;> fin_cases i <;> simp_all

/-- Over any field $K$, the rank-$2$ non-scalar diagonal object `diagZeroOneFinTwo K` on
`Fin 2 → K` has split spectrum with eigenvalues $(0, 1)$. -/
lemma hasSplitSpectrum_diagZeroOneFinTwo (K : Type u) [Field K] :
    HasSplitSpectrum (diagZeroOneFinTwo K) := by
  refine ⟨ULift.{u} (Fin 2), inferInstance, inferInstance,
    (Pi.basisFun K (Fin 2)).reindex Equiv.ulift.symm,
    fun i ↦ if i.down = 0 then 0 else 1, ?_, ?_, ?_⟩
  · intro j i hji
    rcases ulift_fin_two_eq_of_lt hji with ⟨rfl, rfl⟩
    simp
  · rintro ⟨j⟩
    fin_cases j <;> simp
  · rintro ⟨i⟩
    refine ⟨Pi.single i 1, fun h ↦ one_ne_zero (Pi.single_eq_zero_iff.mp h), ?_⟩
    fin_cases i <;> ext j <;> fin_cases j <;> simp

/-- Over any field $K$, the rank-$2$ non-semisimple nilpotent Jordan block `nilpotentTwoByTwo K`
has split spectrum, witnessing that `HasSplitSpectrum` strictly generalizes `IsSemisimple`. -/
lemma hasSplitSpectrum_nilpotentTwoByTwo (K : Type u) [Field K] :
    HasSplitSpectrum (nilpotentTwoByTwo K) := by
  let b2 : Module.Basis (Fin 2) K (K × K) :=
    ((Module.Basis.singleton Unit K).prod (Module.Basis.singleton Unit K)).reindex
      { toFun := fun | Sum.inl _ => 0 | Sum.inr _ => 1
        invFun := fun | 0 => Sum.inl () | 1 => Sum.inr ()
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨ULift.{u} (Fin 2), inferInstance, inferInstance,
    b2.reindex Equiv.ulift.symm, fun _ ↦ 0, ?_, ?_, ?_⟩
  · intro j i hji
    rcases ulift_fin_two_eq_of_lt hji with ⟨rfl, rfl⟩
    simp [b2, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  · rintro ⟨j⟩
    fin_cases j
    · simp [b2, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    · simp [b2, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  · intro _
    exact ⟨((1 : K), (0 : K)), fun h ↦ one_ne_zero (congr_arg Prod.fst h), by simp⟩

/-- Concrete $2$-dimensional $\mathbb{Q}$-vector space $\mathbb{Q} \times \mathbb{Q}$ equipped with
the quarter-turn rotation $(x, y) \mapsto (-y, x)$ having characteristic polynomial $X^2 + 1$. -/
abbrev quarterTurnRat : ModuleWithEndo.{0} ℚ where
  M := ℚ × ℚ
  endo := LinearMap.prod (-LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)

/-- Equational unfolding of `quarterTurnRat`. -/
lemma quarterTurnRat_def :
    quarterTurnRat =
      { M := ℚ × ℚ
        endo := LinearMap.prod (-LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) } :=
  rfl

/-- Underlying carrier of `quarterTurnRat`. -/
lemma quarterTurnRat_M : quarterTurnRat.M = (ℚ × ℚ) :=
  rfl

/-- Action of the quarter-turn rotation endomorphism `quarterTurnRat.endo`. -/
lemma quarterTurnRat_endo_apply (p : ℚ × ℚ) :
    quarterTurnRat.endo p = (-p.2, p.1) :=
  rfl

/-- Non-tautology of `HasSplitSpectrum`: over $\mathbb{Q}$, the $2$-dimensional rotation
`quarterTurnRat` has no rational eigenvalues and therefore does not satisfy `HasSplitSpectrum`. -/
lemma not_hasSplitSpectrum_quarterTurnRat :
    ¬ HasSplitSpectrum quarterTurnRat := by
  rintro ⟨ι, _, _, b, diag, _, _, h_eig⟩
  have hsupp : (b.repr ((1 : ℚ), (0 : ℚ))).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, b.repr.map_ne_zero_iff]
    intro h0
    exact one_ne_zero (congr_arg Prod.fst h0)
  obtain ⟨i, _⟩ := hsupp
  rcases h_eig i with ⟨⟨x, y⟩, hne, hrot⟩
  have hx : -y = diag i * x := congr_arg Prod.fst hrot
  have hy : x = diag i * y := congr_arg Prod.snd hrot
  have hsq : (1 + diag i ^ 2) * x = 0 := by
    calc (1 + diag i ^ 2) * x
      _ = (x - diag i * y) - diag i * (-y - diag i * x) := by ring
      _ = 0 := by rw [sub_eq_zero.mpr hy, sub_eq_zero.mpr hx, mul_zero, sub_zero]
  have hpos : (1 + diag i ^ 2 : ℚ) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (diag i)))
  have hx0 : x = 0 := (mul_eq_zero.mp hsq).resolve_left hpos
  rw [hx0, mul_zero] at hx
  exact hne (Prod.ext hx0 (neg_eq_zero.mp hx))

end ModuleWithEndo

end EndoSplitSpectrum

end PaperLib
