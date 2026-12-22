module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Basic
public import TauCeti.Dynamics.CatMap

/-!
# Euclidean Hyperbolic Integer Matrices, Two-Sided Expansivity, and Arnold's Cat Map

This module develops Euclidean hyperbolic integer matrices $A \in M_d(\mathbb{Z})$, topological
conjugacy to linear Anosov toral automorphisms, dimension bounds ($d \ge 2$), two-sided expansivity
and dense periodic points for hyperbolic toral automorphisms, and explicit positive and negative
witnesses in dimension $2$ via Arnold's cat map (`TauCeti.catMap`).

## Main declarations

- `Dynamics.IsEuclideanHyperbolicMatrixWith`, `Dynamics.IsEuclideanHyperbolicMatrix`,
  `Dynamics.IsConjugateToLinearAnosov`, `Dynamics.isConjugateToLinearAnosov_iff_of_homeomorph`:
  Euclidean hyperbolic integer matrices, conjugacy to linear Anosov toral automorphisms, and
  conjugacy invariance.
- `Dynamics.IsEuclideanHyperbolicMatrixWith.unimodularInvMatrix`,
  `Dynamics.IsEuclideanHyperbolicMatrixWith.one_le_finrank_left`,
  `Dynamics.IsEuclideanHyperbolicMatrixWith.one_le_finrank_right`,
  `Dynamics.IsEuclideanHyperbolicMatrixWith.finrank_add_finrank`,
  `Dynamics.IsEuclideanHyperbolicMatrixWith.two_le_dim`,
  `Dynamics.IsEuclideanHyperbolicMatrix.two_le_dim`,
  `Dynamics.not_isEuclideanHyperbolicMatrix_zero`, `Dynamics.not_isEuclideanHyperbolicMatrix_one`,
  `Dynamics.not_isConjugateToLinearAnosov_zero`, `Dynamics.not_isConjugateToLinearAnosov_one`:
  inversion duality and dimension bounds $d \ge 2$.
- `Dynamics.IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_toralAuto`,
  `Dynamics.IsConjugateToLinearAnosov.dense_periodicPts`,
  `Dynamics.IsConjugateToLinearAnosov.closure_periodicPts`: two-sided expansivity and dense
  periodic points.
- `Dynamics.catStableVec`, `Dynamics.catUnstableVec`, `Dynamics.catStableSubmodule`,
  `Dynamics.catUnstableSubmodule`, `Dynamics.isEuclideanHyperbolicMatrixWith_catMap`,
  `Dynamics.isEuclideanHyperbolicMatrix_catMap`,
  `Dynamics.isTwoSidedExpansive_toralAuto_catMap`,
  `Dynamics.isConjugateToLinearAnosov_toralAuto_catMap`,
  `Dynamics.not_isEuclideanHyperbolicMatrix_one_matrix_two`,
  `Dynamics.not_isConjugateToLinearAnosov_refl_two`: hyperbolicity and two-sided expansivity of
  Arnold's cat map `TauCeti.catMap`, alongside negative witnesses in dimension $2$.

## References

* Mayara Antunes, Bernardo Carvalho, Margoth Tacuri, *Sensitivity, local stable/unstable sets
  and shadowing*, arXiv:2012.08894 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Matrix Metric Set Topology

/-! ### 1. Euclidean hyperbolic integer matrices and two-sided expansivity -/

section HyperbolicMatricesAndExpansivity

/-- A matrix $A \in M_d(\mathbb{Z})$ is a Euclidean hyperbolic integer matrix with complementary
nontrivial subspaces $F^s, F^u \le E_d$ and constants $C, \lambda \in \mathbb{R}$ if
$|\det A| = 1$, $1 \le C$, $0 < \lambda < 1$, $E_d = F^s \oplus F^u$ with $F^s \neq \bot$ and
$F^u \neq \bot$, $L_A(F^s) = F^s$, $L_{A^\sharp}(F^u) = F^u$, and $L_{A^k}$ (resp.\
$L_{(A^\sharp)^k}$) contracts $F^s$ (resp.\ $F^u$) by $C \lambda^k$ for all $k \in \mathbb{N}$. -/
def IsEuclideanHyperbolicMatrixWith {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (C lam : ℝ) : Prop :=
  |A.det| = 1 ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
    IsCompl Fs Fu ∧ Fs ≠ ⊥ ∧ Fu ≠ ⊥ ∧
    Submodule.map (euclideanMatrixCLM A).toLinearMap Fs = Fs ∧
    Submodule.map (euclideanMatrixCLM (unimodularInvMatrix A)).toLinearMap Fu = Fu ∧
    (∀ k : ℕ, ∀ v ∈ Fs, ‖euclideanMatrixCLM (A ^ k) v‖ ≤ C * lam ^ k * ‖v‖) ∧
    (∀ k : ℕ, ∀ w ∈ Fu,
      ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) w‖ ≤ C * lam ^ k * ‖w‖)

/-- Definitional unfolding of `Dynamics.IsEuclideanHyperbolicMatrixWith`. -/
lemma isEuclideanHyperbolicMatrixWith_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (C lam : ℝ) :
    IsEuclideanHyperbolicMatrixWith A Fs Fu C lam =
      (|A.det| = 1 ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        IsCompl Fs Fu ∧ Fs ≠ ⊥ ∧ Fu ≠ ⊥ ∧
        Submodule.map (euclideanMatrixCLM A).toLinearMap Fs = Fs ∧
        Submodule.map (euclideanMatrixCLM (unimodularInvMatrix A)).toLinearMap Fu = Fu ∧
        (∀ k : ℕ, ∀ v ∈ Fs, ‖euclideanMatrixCLM (A ^ k) v‖ ≤ C * lam ^ k * ‖v‖) ∧
        (∀ k : ℕ, ∀ w ∈ Fu,
          ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) w‖ ≤ C * lam ^ k * ‖w‖)) := rfl

/-- Characterization of `Dynamics.IsEuclideanHyperbolicMatrixWith` by unimodularity, invariant
complementary nontrivial subspaces, and exponential contraction bounds. -/
@[simp, grind =]
lemma isEuclideanHyperbolicMatrixWith_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ} :
    IsEuclideanHyperbolicMatrixWith A Fs Fu C lam ↔
      |A.det| = 1 ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        IsCompl Fs Fu ∧ Fs ≠ ⊥ ∧ Fu ≠ ⊥ ∧
        Submodule.map (euclideanMatrixCLM A).toLinearMap Fs = Fs ∧
        Submodule.map (euclideanMatrixCLM (unimodularInvMatrix A)).toLinearMap Fu = Fu ∧
        (∀ k : ℕ, ∀ v ∈ Fs, ‖euclideanMatrixCLM (A ^ k) v‖ ≤ C * lam ^ k * ‖v‖) ∧
        (∀ k : ℕ, ∀ w ∈ Fu,
          ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) w‖ ≤ C * lam ^ k * ‖w‖) :=
  Iff.rfl

/-- Existence of hyperbolic splitting data $(F^s, F^u, C, \lambda)$ for $A \in M_d(\mathbb{Z})$. -/
def IsEuclideanHyperbolicMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∃ Fs Fu C lam, IsEuclideanHyperbolicMatrixWith A Fs Fu C lam

/-- Definitional unfolding of `Dynamics.IsEuclideanHyperbolicMatrix`. -/
lemma isEuclideanHyperbolicMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    IsEuclideanHyperbolicMatrix A =
      ∃ Fs Fu C lam, IsEuclideanHyperbolicMatrixWith A Fs Fu C lam := rfl

/-- Characterization of `Dynamics.IsEuclideanHyperbolicMatrix` by existence of hyperbolic splitting
data. -/
@[simp, grind =] lemma isEuclideanHyperbolicMatrix_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} :
    IsEuclideanHyperbolicMatrix A ↔
      ∃ Fs Fu C lam, IsEuclideanHyperbolicMatrixWith A Fs Fu C lam := Iff.rfl

/-- Every Euclidean hyperbolic integer matrix is unimodular: $|\det A| = 1$. -/
theorem IsEuclideanHyperbolicMatrixWith.abs_det_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) : |A.det| = 1 := h.1

/-- Every Euclidean hyperbolic integer matrix is unimodular: $|\det A| = 1$. -/
theorem IsEuclideanHyperbolicMatrix.abs_det_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (h : IsEuclideanHyperbolicMatrix A) : |A.det| = 1 :=
  let ⟨_, _, _, _, hA⟩ := h; hA.1

/-- A homeomorphism $f : M \simeq_t M$ of a topological space $M$ is topologically conjugate to a
linear Anosov toral automorphism in dimension $d$ if $e \circ f = F_A \circ e$ for some Euclidean
hyperbolic integer matrix $A \in M_d(\mathbb{Z})$ and homeomorphism $e : M \simeq_t \mathbb{T}^d$.
-/
def IsConjugateToLinearAnosov (d : ℕ) {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M) : Prop :=
  ∃ (A : Matrix (Fin d) (Fin d) ℤ) (hA : IsEuclideanHyperbolicMatrix A)
    (e : M ≃ₜ EuclideanTorus d), Function.Semiconj e f (toralAuto hA.abs_det_eq_one)

/-- Definitional unfolding of `Dynamics.IsConjugateToLinearAnosov`. -/
lemma isConjugateToLinearAnosov_def (d : ℕ) {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M) :
    IsConjugateToLinearAnosov d f =
      ∃ (A : Matrix (Fin d) (Fin d) ℤ) (hA : IsEuclideanHyperbolicMatrix A)
        (e : M ≃ₜ EuclideanTorus d), Function.Semiconj e f (toralAuto hA.abs_det_eq_one) := rfl

/-- Characterization of `Dynamics.IsConjugateToLinearAnosov` by topological conjugacy to a
hyperbolic toral automorphism on `EuclideanTorus d`. -/
@[simp, grind =] lemma isConjugateToLinearAnosov_iff {d : ℕ} {M : Type*} [TopologicalSpace M]
    {f : M ≃ₜ M} :
    IsConjugateToLinearAnosov d f ↔
      ∃ (A : Matrix (Fin d) (Fin d) ℤ) (hA : IsEuclideanHyperbolicMatrix A)
        (e : M ≃ₜ EuclideanTorus d), Function.Semiconj e f (toralAuto hA.abs_det_eq_one) :=
  Iff.rfl

/-- Homeomorphism-conjugacy invariance of `Dynamics.IsConjugateToLinearAnosov`. -/
theorem isConjugateToLinearAnosov_iff_of_homeomorph {d : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {h : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N}
    (hconj : Function.Semiconj h f g) :
    IsConjugateToLinearAnosov d f ↔ IsConjugateToLinearAnosov d g := by
  refine ⟨fun ⟨A, hA, e, he⟩ ↦ ⟨A, hA, h.symm.trans e, fun y ↦ ?_⟩,
    fun ⟨A, hA, e, he⟩ ↦ ⟨A, hA, h.trans e, fun x ↦ ?_⟩⟩
  · have hsymm : h.symm (g y) = f (h.symm y) :=
      h.injective (by rw [h.apply_symm_apply, hconj, h.apply_symm_apply])
    exact (congrArg e hsymm).trans (he (h.symm y))
  · exact (congrArg e (hconj x)).trans (he (h x))

/-- Inversion duality for Euclidean hyperbolic integer matrices: $A^\sharp$ is Euclidean hyperbolic
with $(F^u, F^s, C, \lambda)$. -/
theorem IsEuclideanHyperbolicMatrixWith.unimodularInvMatrix {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {C lam : ℝ} (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    IsEuclideanHyperbolicMatrixWith (Dynamics.unimodularInvMatrix A) Fu Fs C lam := by
  obtain ⟨hdet, hC, hlam0, hlam1, hcompl, hFs, hFu, hmapFs, hmapFu, hconFs, hconFu⟩ := h
  have hinv := unimodularInvMatrix_unimodularInvMatrix_of_abs_det_eq_one hdet
  exact ⟨abs_det_unimodularInvMatrix hdet, hC, hlam0, hlam1, hcompl.symm, hFu, hFs, hmapFu,
    hinv.symm ▸ hmapFs, hconFu, hinv.symm ▸ hconFs⟩

/-- Positive stable dimension $\dim_{\mathbb{R}} F^s \ge 1$ for any Euclidean hyperbolic splitting.
-/
theorem IsEuclideanHyperbolicMatrixWith.one_le_finrank_left {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {C lam : ℝ} (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    1 ≤ Module.finrank ℝ Fs := by
  obtain ⟨v, hvFs, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.2.2.2.2.1
  have : Nontrivial Fs :=
    ⟨⟨0, ⟨v, hvFs⟩, fun h0 ↦ hv_ne (congrArg Subtype.val h0.symm)⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

/-- Positive unstable dimension $\dim_{\mathbb{R}} F^u \ge 1$ for any Euclidean hyperbolic
splitting. -/
theorem IsEuclideanHyperbolicMatrixWith.one_le_finrank_right {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {C lam : ℝ} (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    1 ≤ Module.finrank ℝ Fu :=
  h.unimodularInvMatrix.one_le_finrank_left

/-- Dimension sum $\dim_{\mathbb{R}} F^s + \dim_{\mathbb{R}} F^u = d$. -/
theorem IsEuclideanHyperbolicMatrixWith.finrank_add_finrank {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {C lam : ℝ} (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    Module.finrank ℝ Fs + Module.finrank ℝ Fu = d := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Fs Fu
  rw [h.2.2.2.2.1.sup_eq_top, h.2.2.2.2.1.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_euclideanSpace_fin] at hsum
  exact hsum.symm

/-- Every Euclidean hyperbolic integer matrix lives in dimension $d \ge 2$. -/
theorem IsEuclideanHyperbolicMatrixWith.two_le_dim {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) : 2 ≤ d := by
  linarith [h.one_le_finrank_left, h.one_le_finrank_right, h.finrank_add_finrank]

/-- Every Euclidean hyperbolic integer matrix lives in dimension $d \ge 2$. -/
theorem IsEuclideanHyperbolicMatrix.two_le_dim {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (h : IsEuclideanHyperbolicMatrix A) : 2 ≤ d :=
  let ⟨_, _, _, _, hA⟩ := h; hA.two_le_dim

/-- No $0 \times 0$ integer matrix is Euclidean hyperbolic. -/
theorem not_isEuclideanHyperbolicMatrix_zero (A : Matrix (Fin 0) (Fin 0) ℤ) :
    ¬ IsEuclideanHyperbolicMatrix A := fun h ↦ Nat.not_succ_le_zero 1 h.two_le_dim

/-- No $1 \times 1$ integer matrix is Euclidean hyperbolic. -/
theorem not_isEuclideanHyperbolicMatrix_one (A : Matrix (Fin 1) (Fin 1) ℤ) :
    ¬ IsEuclideanHyperbolicMatrix A := fun h ↦ by have := h.two_le_dim; omega

/-- No homeomorphism is conjugate to a linear Anosov toral automorphism in dimension $0$. -/
theorem not_isConjugateToLinearAnosov_zero {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M) :
    ¬ IsConjugateToLinearAnosov 0 f :=
  fun ⟨A, hA, _, _⟩ ↦ not_isEuclideanHyperbolicMatrix_zero A hA

/-- No homeomorphism is conjugate to a linear Anosov toral automorphism in dimension $1$. -/
theorem not_isConjugateToLinearAnosov_one {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M) :
    ¬ IsConjugateToLinearAnosov 1 f :=
  fun ⟨A, hA, _, _⟩ ↦ not_isEuclideanHyperbolicMatrix_one A hA

private lemma mul_pow_eq_one_of_mul_eq_one {R : Type*} [Semiring R] {a b : R}
    (hab : a * b = 1) (n : ℕ) : a ^ n * b ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 1) * b ^ (n + 1) = a ^ n * (a * b) * b ^ n := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = 1 := by rw [hab, mul_one, ih]

private lemma map_pow_mem_of_map_eq {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hB : |B.det| = 1)
    (hmap : Submodule.map (euclideanMatrixCLM (unimodularInvMatrix B)).toLinearMap F = F) :
    ∀ n : ℕ, ∀ w ∈ F, euclideanMatrixCLM (B ^ n) w ∈ F := by
  have hstep : ∀ w ∈ F, euclideanMatrixCLM B w ∈ F := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp (hmap.symm ▸ hw)
    change euclideanMatrixCLM B (euclideanMatrixCLM (unimodularInvMatrix B) u) ∈ F
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      mul_unimodularInvMatrix_of_abs_det_eq_one hB, euclideanMatrixCLM_one]
    exact hu
  intro n
  induction n with
  | zero => intro w hw; simpa using hw
  | succ n ih =>
    intro w hw
    rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
    exact hstep _ (ih w hw)

private lemma vu_eq_zero_of_bounded_forward_orbit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam R : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {v₀ vs vu : EuclideanSpace ℝ (Fin d)} (hvs : vs ∈ Fs) (hvu : vu ∈ Fu)
    (hv_decomp : vs + vu = v₀)
    (hfwd : ∀ n : ℕ, ‖(⇑(euclideanMatrixCLM A))^[n] v₀‖ < R) : vu = 0 := by
  obtain ⟨hdet, hC, hlam0, hlam1, _, _, _, _, hmapFu, hconFs, hconFu⟩ := h
  have hbound : ∀ n : ℕ, ‖vu‖ ≤ C * (R + C * ‖vs‖) * lam ^ n := fun n ↦ by
    have hAn_vu_mem := map_pow_mem_of_map_eq hdet hmapFu n vu hvu
    have hrec : euclideanMatrixCLM (unimodularInvMatrix A ^ n) (euclideanMatrixCLM (A ^ n) vu) =
        vu := by
      rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
        mul_pow_eq_one_of_mul_eq_one (unimodularInvMatrix_mul_of_abs_det_eq_one hdet) n,
        euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
    have hvs_n : ‖euclideanMatrixCLM (A ^ n) vs‖ ≤ C * ‖vs‖ :=
      (hconFs n vs hvs).trans <| by
        calc C * lam ^ n * ‖vs‖ ≤ C * 1 * ‖vs‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0.le hlam1.le) (by linarith))
                (norm_nonneg vs)
          _ = C * ‖vs‖ := by ring
    have hv0_n : ‖euclideanMatrixCLM (A ^ n) v₀‖ ≤ R :=
      (euclideanMatrixCLM_iterate_apply A n v₀ ▸ hfwd n).le
    have hAn_vu_norm : ‖euclideanMatrixCLM (A ^ n) vu‖ ≤ R + C * ‖vs‖ := by
      have hv0_eq : euclideanMatrixCLM (A ^ n) vu =
          euclideanMatrixCLM (A ^ n) v₀ - euclideanMatrixCLM (A ^ n) vs := by
        rw [← hv_decomp, map_add, add_sub_cancel_left]
      exact hv0_eq ▸ (norm_sub_le _ _).trans (add_le_add hv0_n hvs_n)
    calc ‖vu‖ = ‖euclideanMatrixCLM (unimodularInvMatrix A ^ n)
            (euclideanMatrixCLM (A ^ n) vu)‖ := by rw [hrec]
      _ ≤ C * lam ^ n * (R + C * ‖vs‖) :=
          (hconFu n _ hAn_vu_mem).trans (mul_le_mul_of_nonneg_left hAn_vu_norm (by positivity))
      _ = C * (R + C * ‖vs‖) * lam ^ n := by ring
  have htend : Tendsto (fun n : ℕ ↦ C * (R + C * ‖vs‖) * lam ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul (C * (R + C * ‖vs‖))
  exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound))

private lemma eq_zero_of_bounded_orbit_isEuclideanHyperbolicMatrixWith {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {C lam R : ℝ} (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (hfwd : ∀ n : ℕ, ‖(⇑(euclideanMatrixCLM A))^[n] v₀‖ < R)
    (hbwd : ∀ n : ℕ, ‖(⇑(euclideanMatrixCLM (unimodularInvMatrix A)))^[n] v₀‖ < R) :
    v₀ = 0 := by
  have htop : v₀ ∈ Fs ⊔ Fu := by rw [h.2.2.2.2.1.sup_eq_top]; trivial
  obtain ⟨vs, hvs, vu, hvu, hv_decomp⟩ := Submodule.mem_sup.mp htop
  have hvu0 := vu_eq_zero_of_bounded_forward_orbit h hvs hvu hv_decomp hfwd
  have hvs0 := vu_eq_zero_of_bounded_forward_orbit h.unimodularInvMatrix hvu hvs
    (add_comm vu vs ▸ hv_decomp) hbwd
  rw [← hv_decomp, hvs0, hvu0, add_zero]

private lemma toralAuto_zpow_natCast_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (x : EuclideanTorus d) :
    (toralAuto hA ^ (n : ℤ)) x = (⇑(toralEndo A))^[n] x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, coe_toralAuto, Function.iterate_succ_apply']

private lemma toralAuto_zpow_neg_natCast_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (x : EuclideanTorus d) :
    (toralAuto hA ^ (-(n : ℤ))) x = (⇑(toralEndo (unimodularInvMatrix A)))^[n] x := by
  rw [_root_.zpow_neg, ← _root_.inv_zpow]
  have hinv : (toralAuto hA)⁻¹ = toralAuto (abs_det_unimodularInvMatrix hA) := toralAuto_symm hA
  rw [hinv, toralAuto_zpow_natCast_apply]

/-- Two-sided expansivity of the unimodular toral automorphism $F_A : \mathbb{T}^d \simeq_t
\mathbb{T}^d$ induced by any Euclidean hyperbolic integer matrix $A \in M_d(\mathbb{Z})$. -/
theorem IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A) :
    IsTwoSidedExpansive (toralAuto h.abs_det_eq_one) := by
  obtain ⟨Fs, Fu, C, lam, hA⟩ := h
  have hdet : |A.det| = 1 := hA.abs_det_eq_one
  let Mop : ℝ := 1 + ‖euclideanMatrixCLM A‖ + ‖euclideanMatrixCLM (unimodularInvMatrix A)‖
  have hMop_pos : 0 < Mop := by
    dsimp only [Mop]
    linarith [norm_nonneg (euclideanMatrixCLM A),
      norm_nonneg (euclideanMatrixCLM (unimodularInvMatrix A))]
  let ε : ℝ := 1 / (4 * Mop)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, fun p q hpq ↦ ?_⟩
  have h0 := hpq 0
  simp only [zpow_zero, Homeomorph.one_apply, dist_eq_norm] at h0
  obtain ⟨v₀, hv₀_mk, hv₀_norm⟩ :=
    QuotientAddGroup.norm_lt_iff.mp (by linarith : ‖p - q‖ < 2 * ε)
  have hscale_of_le : ∀ {K : ℝ}, K ≤ Mop → K * (2 * ε) < 1 := fun {K} hK ↦
    calc K * (2 * ε) ≤ Mop * (2 * (1 / (4 * Mop))) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 1 / 2 := by field_simp [hMop_pos.ne']; ring
      _ < 1 := by norm_num
  have hscaleA : (1 + ‖euclideanMatrixCLM A‖) * (2 * ε) < 1 := hscale_of_le <| by
    dsimp only [Mop]; linarith [norm_nonneg (euclideanMatrixCLM (unimodularInvMatrix A))]
  have hscaleB : (1 + ‖euclideanMatrixCLM (unimodularInvMatrix A)‖) * (2 * ε) < 1 :=
    hscale_of_le <| by dsimp only [Mop]; linarith [norm_nonneg (euclideanMatrixCLM A)]
  have hmem_of_norm : ∀ (B : Matrix (Fin d) (Fin d) ℤ) (j : ℕ),
      ‖toralEndo (B ^ j) (p - q)‖ < 2 * ε →
      (⇑(toralEndo B))^[j] (euclideanTorusMk d v₀) ∈
        euclideanTorusMk d '' Metric.ball 0 (2 * ε) := fun B j hj ↦ by
    obtain ⟨m, hm_eq, hm_lt⟩ := QuotientAddGroup.norm_lt_iff.mp hj
    refine ⟨m, by simpa [Metric.mem_ball, dist_zero_right] using hm_lt, ?_⟩
    rw [← toralEndo_pow]
    exact hm_eq.trans (congrArg (toralEndo (B ^ j)) hv₀_mk.symm)
  have horbA := fun j : ℕ ↦ hmem_of_norm A j <| by
    rw [map_sub, toralEndo_pow, toralEndo_pow, ← toralAuto_zpow_natCast_apply hdet,
      ← toralAuto_zpow_natCast_apply hdet, ← dist_eq_norm]
    exact lt_of_le_of_lt (hpq (j : ℤ)) (by linarith)
  have horbB := fun j : ℕ ↦ hmem_of_norm (unimodularInvMatrix A) j <| by
    rw [map_sub, toralEndo_pow, toralEndo_pow, ← toralAuto_zpow_neg_natCast_apply hdet,
      ← toralAuto_zpow_neg_natCast_apply hdet, ← dist_eq_norm]
    exact lt_of_le_of_lt (hpq (-(j : ℤ))) (by linarith)
  have hv₀_zero := eq_zero_of_bounded_orbit_isEuclideanHyperbolicMatrixWith hA
    (norm_iterate_euclideanMatrixCLM_lt_of_forall_toralEndo_mem A hscaleA hv₀_norm horbA)
    (norm_iterate_euclideanMatrixCLM_lt_of_forall_toralEndo_mem (unimodularInvMatrix A) hscaleB
      hv₀_norm horbB)
  exact sub_eq_zero.mp ((hv₀_mk.symm.trans (congrArg (euclideanTorusMk d) hv₀_zero)).trans
    (map_zero _))

/-- Every homeomorphism topologically conjugate to a linear Anosov toral automorphism has dense
periodic points. -/
theorem IsConjugateToLinearAnosov.dense_periodicPts {d : ℕ} {M : Type*} [TopologicalSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    Dense (Function.periodicPts ⇑f) := by
  obtain ⟨A, hA, e, hconj⟩ := hf
  have hsymm : Function.Semiconj e.symm (toralAuto hA.abs_det_eq_one) f := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])
  exact (e.symm.surjective.denseRange.dense_image e.symm.continuous
    (dense_periodicPts_toralAuto hA.abs_det_eq_one)).mono
    (Set.image_subset_iff.mpr hsymm.mapsTo_periodicPts)

/-- Closure formulation $\overline{\mathrm{Per}(f)} = \mathrm{univ}$ for homeomorphisms conjugate
to linear Anosov toral automorphisms. -/
theorem IsConjugateToLinearAnosov.closure_periodicPts {d : ℕ} {M : Type*} [TopologicalSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    closure (Function.periodicPts ⇑f) = Set.univ :=
  hf.dense_periodicPts.closure_eq

end HyperbolicMatricesAndExpansivity

/-! ### 2. Arnold's cat map and dimension-2 witnesses -/

section ArnoldCatMap

/-- Stable eigenvector $(1, -(1 + \sqrt{5}) / 2) \in E_2$ of `TauCeti.catMap`. -/
noncomputable def catStableVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -((1 + Real.sqrt 5) / 2)]

/-- Definitional unfolding of `Dynamics.catStableVec`. -/
lemma catStableVec_def : catStableVec = WithLp.toLp 2 ![1, -((1 + Real.sqrt 5) / 2)] := rfl

/-- First coordinate of the stable eigenvector `Dynamics.catStableVec`. -/
@[simp, grind =] lemma catStableVec_zero : catStableVec.ofLp 0 = 1 := rfl

/-- Second coordinate of the stable eigenvector `Dynamics.catStableVec`. -/
@[simp, grind =] lemma catStableVec_one : catStableVec.ofLp 1 = -((1 + Real.sqrt 5) / 2) := rfl

/-- Unstable eigenvector $((1 + \sqrt{5}) / 2, 1) \in E_2$ of `TauCeti.catMap`. -/
noncomputable def catUnstableVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 + Real.sqrt 5) / 2, 1]

/-- Definitional unfolding of `Dynamics.catUnstableVec`. -/
lemma catUnstableVec_def : catUnstableVec = WithLp.toLp 2 ![(1 + Real.sqrt 5) / 2, 1] := rfl

/-- First coordinate of the unstable eigenvector `Dynamics.catUnstableVec`. -/
@[simp, grind =] lemma catUnstableVec_zero : catUnstableVec.ofLp 0 = (1 + Real.sqrt 5) / 2 := rfl

/-- Second coordinate of the unstable eigenvector `Dynamics.catUnstableVec`. -/
@[simp, grind =] lemma catUnstableVec_one : catUnstableVec.ofLp 1 = 1 := rfl

/-- One-dimensional stable eigenspace $F^s = \mathbb{R} \cdot (1, -(1 + \sqrt{5}) / 2) \le E_2$ of
`TauCeti.catMap`. -/
noncomputable def catStableSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ catStableVec

/-- Definitional unfolding of `Dynamics.catStableSubmodule`. -/
lemma catStableSubmodule_def : catStableSubmodule = (ℝ ∙ catStableVec) := rfl

/-- One-dimensional unstable eigenspace $F^u = \mathbb{R} \cdot ((1 + \sqrt{5}) / 2, 1) \le E_2$ of
`TauCeti.catMap`. -/
noncomputable def catUnstableSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ catUnstableVec

/-- Definitional unfolding of `Dynamics.catUnstableSubmodule`. -/
lemma catUnstableSubmodule_def : catUnstableSubmodule = (ℝ ∙ catUnstableVec) := rfl

private lemma catMap_entry_00 : TauCeti.catMap 0 0 = 2 := by rw [TauCeti.catMap_def]; rfl

private lemma catMap_entry_01 : TauCeti.catMap 0 1 = 1 := by rw [TauCeti.catMap_def]; rfl

private lemma catMap_entry_10 : TauCeti.catMap 1 0 = 1 := by rw [TauCeti.catMap_def]; rfl

private lemma catMap_entry_11 : TauCeti.catMap 1 1 = 1 := by rw [TauCeti.catMap_def]; rfl

private lemma cat_sqrt_five_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨h4 ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    h9 ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma catStableVec_ne_zero : catStableVec ≠ 0 :=
  fun h ↦ by have h0 := congrArg (fun v ↦ v.ofLp 0) h; norm_num at h0

private lemma catUnstableVec_ne_zero : catUnstableVec ≠ 0 :=
  fun h ↦ by have h1 := congrArg (fun v ↦ v.ofLp 1) h; norm_num at h1

private lemma euclideanMatrixCLM_catMap_stableVec :
    euclideanMatrixCLM TauCeti.catMap catStableVec =
      ((3 - Real.sqrt 5) / 2) • catStableVec := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      catMap_entry_00, catMap_entry_01]; ring
  · simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      catMap_entry_10, catMap_entry_11]; nlinarith [hsq]

private lemma euclideanMatrixCLM_unimodularInvMatrix_catMap_unstableVec :
    euclideanMatrixCLM (unimodularInvMatrix TauCeti.catMap) catUnstableVec =
      ((3 - Real.sqrt 5) / 2) • catUnstableVec := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      unimodularInvMatrix_def, TauCeti.det_catMap, Matrix.adjugate_fin_two, catMap_entry_11,
      catMap_entry_01]; nlinarith [hsq]
  · simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      unimodularInvMatrix_def, TauCeti.det_catMap, Matrix.adjugate_fin_two, catMap_entry_10,
      catMap_entry_00]; ring

private lemma inner_catStableVec_catUnstableVec : inner ℝ catStableVec catUnstableVec = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp

private lemma isCompl_catStableSubmodule_catUnstableSubmodule :
    IsCompl catStableSubmodule catUnstableSubmodule := by
  have hdisj : Disjoint catStableSubmodule catUnstableSubmodule := by
    rw [Submodule.disjoint_def]
    intro x hxs hxu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (catStableSubmodule_def ▸ hxs)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (catUnstableSubmodule_def ▸ hxu)
    have hinner : inner ℝ (a • catStableVec) (b • catUnstableVec) = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_catStableVec_catUnstableVec, mul_zero, mul_zero]
    exact inner_self_eq_zero.mp (hb ▸ hinner)
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq catStableSubmodule catUnstableSubmodule
  rw [hdisj.eq_bot, finrank_bot, add_zero, catStableSubmodule_def, catUnstableSubmodule_def,
    finrank_span_singleton catStableVec_ne_zero, finrank_span_singleton catUnstableVec_ne_zero]
    at hsum
  rw [finrank_euclideanSpace_fin, catStableSubmodule_def, catUnstableSubmodule_def]
  exact hsum

/-- One-dimensionality $\dim_{\mathbb{R}} F^s = 1$ of the stable eigenspace of `TauCeti.catMap`. -/
theorem finrank_catStableSubmodule : Module.finrank ℝ catStableSubmodule = 1 := by
  rw [catStableSubmodule_def, finrank_span_singleton catStableVec_ne_zero]

/-- One-dimensionality $\dim_{\mathbb{R}} F^u = 1$ of the unstable eigenspace of `TauCeti.catMap`.
-/
theorem finrank_catUnstableSubmodule : Module.finrank ℝ catUnstableSubmodule = 1 := by
  rw [catUnstableSubmodule_def, finrank_span_singleton catUnstableVec_ne_zero]

/-- Orthogonality $\langle v, w \rangle = 0$ between `Dynamics.catStableSubmodule` and
`Dynamics.catUnstableSubmodule`. -/
theorem inner_eq_zero_of_mem_catSubmodules {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ catStableSubmodule) (hw : w ∈ catUnstableSubmodule) :
    inner ℝ v w = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (catStableSubmodule_def ▸ hv)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (catUnstableSubmodule_def ▸ hw)
  rw [inner_smul_left, inner_smul_right, inner_catStableVec_catUnstableVec, mul_zero, mul_zero]

private lemma map_pow_smul_eq_of_eigenvector {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    {u : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hu : euclideanMatrixCLM B u = lam • u) (k : ℕ) :
    euclideanMatrixCLM (B ^ k) u = lam ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply, ih, map_smul, hu,
      smul_smul, pow_succ]

/-- Arnold's cat matrix `TauCeti.catMap` is Euclidean hyperbolic with $C = 1$, contraction rate
$\lambda = (3 - \sqrt{5}) / 2 \in (0, 1)$, and orthogonal $1$-dimensional eigenspaces. -/
theorem isEuclideanHyperbolicMatrixWith_catMap :
    IsEuclideanHyperbolicMatrixWith TauCeti.catMap catStableSubmodule catUnstableSubmodule
      1 ((3 - Real.sqrt 5) / 2) := by
  obtain ⟨hgt2, hlt3⟩ := cat_sqrt_five_bounds
  let lam : ℝ := (3 - Real.sqrt 5) / 2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith
  refine ⟨by rw [TauCeti.det_catMap, abs_one], le_rfl, hlam0, hlam1,
    isCompl_catStableSubmodule_catUnstableSubmodule,
    fun hbot ↦ catStableVec_ne_zero (Submodule.span_singleton_eq_bot.mp hbot),
    fun hbot ↦ catUnstableVec_ne_zero (Submodule.span_singleton_eq_bot.mp hbot),
    ?_, ?_, ?_, ?_⟩
  · rw [catStableSubmodule_def, Submodule.map_span, Set.image_singleton]
    change ℝ ∙ euclideanMatrixCLM TauCeti.catMap catStableVec = ℝ ∙ catStableVec
    rw [euclideanMatrixCLM_catMap_stableVec,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hlam0.ne')]
  · rw [catUnstableSubmodule_def, Submodule.map_span, Set.image_singleton]
    change ℝ ∙ euclideanMatrixCLM (unimodularInvMatrix TauCeti.catMap) catUnstableVec =
      ℝ ∙ catUnstableVec
    rw [euclideanMatrixCLM_unimodularInvMatrix_catMap_unstableVec,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hlam0.ne')]
  · intro k v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (catStableSubmodule_def ▸ hv)
    rw [map_smul, map_pow_smul_eq_of_eigenvector _ euclideanMatrixCLM_catMap_stableVec k,
      smul_comm, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le k), one_mul]
  · intro k w hw
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (catUnstableSubmodule_def ▸ hw)
    rw [map_smul,
      map_pow_smul_eq_of_eigenvector _ euclideanMatrixCLM_unimodularInvMatrix_catMap_unstableVec k,
      smul_comm, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le k), one_mul]

/-- Arnold's cat matrix `TauCeti.catMap` is a Euclidean hyperbolic integer matrix. -/
theorem isEuclideanHyperbolicMatrix_catMap : IsEuclideanHyperbolicMatrix TauCeti.catMap :=
  ⟨catStableSubmodule, catUnstableSubmodule, 1, (3 - Real.sqrt 5) / 2,
    isEuclideanHyperbolicMatrixWith_catMap⟩

/-- Unimodularity $|\det(\mathrm{catMap})| = 1$ of `TauCeti.catMap`. -/
theorem abs_det_catMap : |TauCeti.catMap.det| = 1 :=
  isEuclideanHyperbolicMatrix_catMap.abs_det_eq_one

/-- Arnold's cat map toral automorphism $F_P : \mathbb{T}^2 \simeq_t \mathbb{T}^2$ is two-sided
expansive. -/
theorem isTwoSidedExpansive_toralAuto_catMap :
    IsTwoSidedExpansive (toralAuto abs_det_catMap) :=
  isEuclideanHyperbolicMatrix_catMap.isTwoSidedExpansive_toralAuto

/-- Arnold's cat map toral automorphism $F_P : \mathbb{T}^2 \simeq_t \mathbb{T}^2$ is topologically
conjugate to a linear Anosov toral automorphism in dimension $2$. -/
theorem isConjugateToLinearAnosov_toralAuto_catMap :
    IsConjugateToLinearAnosov 2 (toralAuto abs_det_catMap) :=
  ⟨TauCeti.catMap, isEuclideanHyperbolicMatrix_catMap, Homeomorph.refl (EuclideanTorus 2),
    fun _ ↦ rfl⟩

/-- Negative witness in dimension $2$: the $2 \times 2$ identity matrix $I_2$ is not a Euclidean
hyperbolic integer matrix. -/
theorem not_isEuclideanHyperbolicMatrix_one_matrix_two :
    ¬ IsEuclideanHyperbolicMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨Fs, Fu, C, lam, -, hC, hlam0, hlam1, -, hFs, -, -, -, hconFs, -⟩
  obtain ⟨v, hvFs, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFs
  have hbound : ∀ k : ℕ, ‖v‖ ≤ C * ‖v‖ * lam ^ k := fun k ↦ by
    have hk := hconFs k v hvFs
    rw [one_pow, euclideanMatrixCLM_one, ContinuousLinearMap.id_apply] at hk
    linarith
  have htend : Tendsto (fun k : ℕ ↦ C * ‖v‖ * lam ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul (C * ‖v‖)
  linarith [norm_pos_iff.mpr hv_ne, ge_of_tendsto htend (Eventually.of_forall hbound)]

/-- Negative witness on `EuclideanTorus 2`: `Homeomorph.refl (EuclideanTorus 2)` is not
topologically conjugate to a linear Anosov toral automorphism in dimension $2$. -/
theorem not_isConjugateToLinearAnosov_refl_two :
    ¬ IsConjugateToLinearAnosov 2 (Homeomorph.refl (EuclideanTorus 2)) := by
  rintro ⟨A, hA, e, he⟩
  obtain ⟨c, hc_pos, hexp⟩ :=
    (isTwoSidedExpansive_iff_of_homeomorph_compactSpace (h := e) he).mpr
      hA.isTwoSidedExpansive_toralAuto
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / c)
  let δ : ℝ := 1 / ((k + 4 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_cast; omega
  have hδ_le_c : δ ≤ c := by
    have hk_real : 1 / c < ((k + 4 : ℕ) : ℝ) :=
      hk_gt.trans (by exact_mod_cast (by omega : k < k + 4))
    exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 4 : ℕ))).mpr
      (by linarith [(div_lt_iff₀ hc_pos).mp hk_real])).le
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ / 2, 0]
  have hu_norm : ‖u‖ = δ / 2 := by
    have hsq : ‖u‖ ^ 2 = (δ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, abs_of_pos hδ_pos]
    nlinarith [norm_nonneg u]
  have hmk_dist : dist (euclideanTorusMk 2 u) 0 = δ / 2 := by
    rw [← map_zero (euclideanTorusMk 2),
      dist_euclideanTorusMk_eq_of_mem_ball le_rfl
        (by rw [Metric.mem_ball, dist_zero_right, hu_norm]; linarith)
        (Metric.mem_ball_self (by norm_num)),
      dist_zero_right, hu_norm]
  have heq : euclideanTorusMk 2 u = 0 := hexp fun n ↦ by
    have h1 : Homeomorph.refl (EuclideanTorus 2) = 1 := rfl
    rw [h1, _root_.one_zpow, Homeomorph.one_apply, Homeomorph.one_apply, hmk_dist]
    linarith
  rw [heq, dist_self] at hmk_dist
  linarith

end ArnoldCatMap

end Dynamics
