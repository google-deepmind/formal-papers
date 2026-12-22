module

public import PaperLib.Analysis.OperatorSpace.Choi
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Quantum Dynamical Semigroups and Finite-Dimensional GKLS Generators

Finite-dimensional theory of completely positive trace-preserving (CPTP) matrix superoperators,
quantum dynamical semigroups $\exp(t\mathcal{L})$ on $M_n(\mathbb{C})$, the
Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) characterization of Markovian generators,
traceless subspace characteristic-polynomial factorization, and superoperator trace formulas.

## Main declarations

- `Matrix.frobeniusCompleteSpace`: Frobenius completeness instance (together with scoped
  `Matrix.Norms.Frobenius` registration of `TauCeti`'s `Matrix.frobeniusTopologicalSpace`).
- `Matrix.toCStarMatrixEnd`, `Matrix.IsCompletelyPositive`, `Matrix.IsTracePreserving`,
  `Matrix.IsCPTP`, `Matrix.PosSemidef.frobenius_norm_le_re_trace`,
  `Matrix.IsCPTP.frobenius_norm_apply_le`, `Matrix.IsCPTP.opNorm_toContinuousLinearMap_le`:
  complete positivity, trace preservation, Choi/Kraus equivalences, and Frobenius bounds.
- `Matrix.superopExp`, `Matrix.IsQDSGenerator`: superoperator semigroup $\exp(t\mathcal{L})$ and
  quantum dynamical semigroup generator predicate.
- `Matrix.gklsGenerator`, `Matrix.exists_traceless_eq_gklsGenerator`,
  `Matrix.isQDSGenerator_gklsGenerator`, `Matrix.IsQDSGenerator.exists_traceless_gklsGenerator`,
  `Matrix.isQDSGenerator_iff_exists_traceless_gklsGenerator`,
  `Matrix.isQDSGenerator_iff_exists_gklsGenerator`: GKLS generators and full characterization.
- `Matrix.tracelessSubmodule`, `Matrix.restrictTraceless`,
  `Matrix.charpoly_eq_X_mul_charpoly_restrictTraceless`,
  `Matrix.exists_norm_eq_one_trace_eq_zero_of_mem_roots_erase_zero`, `Matrix.trace_gklsGenerator`,
  `Matrix.sum_neg_re_roots_erase_zero_gklsGenerator`: traceless spectrum and superoperator trace.
- `Matrix.qubitJumpOp`, `Matrix.qubitJumpGenerator`,
  `Matrix.not_isQDSGenerator_neg_qubitJumpGenerator`: concrete $2 \times 2$ witnesses.

## References

* Dariusz Chruscinski, Ryohei Fujii, Gen Kimura, Hiromichi Ohno, *Constraints for the spectra of
  generators of quantum dynamical semigroups*, arXiv:2106.08016 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Matrix

/-- Finite matrices over a complete normed group are complete for the Frobenius uniformity. -/
protected theorem frobeniusCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.frobeniusNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))

scoped[Matrix.Norms.Frobenius] attribute [instance 2000] Matrix.frobeniusTopologicalSpace
scoped[Matrix.Norms.Frobenius] attribute [instance] Matrix.frobeniusCompleteSpace

/-! ### Completely positive and CPTP matrix superoperators -/

/-- Conjugate a linear endomorphism of `Matrix n n ℂ` to `CStarMatrix n n ℂ`. -/
def toCStarMatrixEnd {n : Type*} (Φ : Module.End ℂ (Matrix n n ℂ)) :
    Module.End ℂ (CStarMatrix n n ℂ) := CStarMatrix.ofMatrixₗ.conj Φ

theorem toCStarMatrixEnd_def {n : Type*} (Φ : Module.End ℂ (Matrix n n ℂ)) :
    toCStarMatrixEnd Φ = CStarMatrix.ofMatrixₗ.conj Φ := rfl

@[simp, grind =]
theorem toCStarMatrixEnd_apply {n : Type*} (Φ : Module.End ℂ (Matrix n n ℂ))
    (M : CStarMatrix n n ℂ) :
    toCStarMatrixEnd Φ M = CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm M)) := rfl

/-- Applying `CStarMatrix.ofMatrix.symm` after `toCStarMatrixEnd Φ` evaluates `Φ` on
`CStarMatrix.ofMatrix.symm M`. -/
theorem ofMatrix_symm_toCStarMatrixEnd_apply {n : Type*} (Φ : Module.End ℂ (Matrix n n ℂ))
    (M : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (toCStarMatrixEnd Φ M) = Φ (CStarMatrix.ofMatrix.symm M) := rfl

section CompletelyPositive
variable {n : Type*} [Fintype n]

/-- A matrix superoperator $\Phi \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ is completely
positive if all matrix amplifications preserve positivity in
`CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)`. -/
def IsCompletelyPositive (Φ : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)),
    0 ≤ M → 0 ≤ M.map (toCStarMatrixEnd Φ)

theorem isCompletelyPositive_def (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsCompletelyPositive Φ ↔ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)),
      0 ≤ M → 0 ≤ M.map (toCStarMatrixEnd Φ) := Iff.rfl

@[simp]
theorem isCompletelyPositive_id :
    IsCompletelyPositive (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) := fun _ M hM ↦ by
  have hmap : M.map (toCStarMatrixEnd LinearMap.id) = M := by ext; rfl
  exact hmap ▸ hM

@[simp]
theorem isCompletelyPositive_zero :
    IsCompletelyPositive (0 : Module.End ℂ (Matrix n n ℂ)) := fun _ M _ ↦ by
  have hmap : M.map (toCStarMatrixEnd 0) = 0 := by ext; rfl
  exact hmap ▸ le_rfl

/-- Sums of completely positive matrix superoperators are completely positive. -/
theorem IsCompletelyPositive.add {Φ Ψ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := fun k M hM ↦ by
  have hmap : M.map (toCStarMatrixEnd (Φ + Ψ)) =
      M.map (toCStarMatrixEnd Φ) + M.map (toCStarMatrixEnd Ψ) := by ext; rfl
  exact hmap ▸ add_nonneg (hΦ k M hM) (hΨ k M hM)

/-- Nonnegative real scalar multiples of completely positive maps are completely positive. -/
theorem IsCompletelyPositive.smul {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyPositive (c • Φ) := fun k M hM ↦ by
  have hmap : M.map (toCStarMatrixEnd (c • Φ)) = c • M.map (toCStarMatrixEnd Φ) := by ext; rfl
  exact hmap ▸ smul_nonneg hc (hΦ k M hM)

/-- Compositions of completely positive matrix superoperators are completely positive. -/
theorem IsCompletelyPositive.comp {Φ Ψ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ ∘ₗ Ψ) := fun k M hM ↦ by
  have hmap : M.map (toCStarMatrixEnd (Φ ∘ₗ Ψ)) =
      (M.map (toCStarMatrixEnd Ψ)).map (toCStarMatrixEnd Φ) := by ext; rfl
  exact hmap ▸ hΦ k _ (hΨ k M hM)

/-- Iterates of a completely positive matrix superoperator are completely positive. -/
theorem IsCompletelyPositive.pow {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) (m : ℕ) : IsCompletelyPositive (Φ ^ m) := by
  induction m with
  | zero => exact isCompletelyPositive_id
  | succ m ih => exact (pow_succ Φ m).symm ▸ ih.comp hΦ

/-- **Choi's Theorem** for matrix endomorphisms via `CStarMatrix.choiMatrix`. -/
theorem isCompletelyPositive_iff_choiMatrix_nonneg [DecidableEq n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsCompletelyPositive Φ ↔ 0 ≤ CStarMatrix.choiMatrix (toCStarMatrixEnd Φ) :=
  CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg (toCStarMatrixEnd Φ)

/-- Flattened `PosSemidef` Choi characterization on `Matrix (n × n) (n × n) ℂ`. -/
theorem isCompletelyPositive_iff_posSemidef [DecidableEq n] (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsCompletelyPositive Φ ↔
      (Matrix.of fun (p q : n × n) ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef := by
  rw [isCompletelyPositive_iff_choiMatrix_nonneg,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]; rfl

/-- Every finite Kraus operator sum $\rho \mapsto \sum_{s \in \iota} L_s \rho L_s^*$ is completely
positive. -/
theorem isCompletelyPositive_of_eq_sum_mul_conjTranspose {ι : Type*} [Fintype ι]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (L : ι → Matrix n n ℂ)
    (hΦ : ∀ ρ, Φ ρ = ∑ s : ι, L s * ρ * (L s)ᴴ) : IsCompletelyPositive Φ := by
  let K : ι → CStarMatrix n n ℂ := fun s ↦ CStarMatrix.ofMatrix ((L s)ᴴ)
  have heq : toCStarMatrixEnd Φ = (CStarMatrix.krausMap K).toLinearMap := by
    ext X i j
    have hX := congrArg (fun Z ↦ Z i j) (hΦ (CStarMatrix.ofMatrix.symm X))
    simp only [toCStarMatrixEnd_apply, CStarMatrix.ofMatrix_apply, hX, Matrix.sum_apply,
      CStarMatrix.toLinearMap_krausMap, CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hK : CStarMatrix.ofMatrix.symm (K s).conjTranspose = L s := by ext a b; simp [K]
    rw [← CStarMatrix.ofMatrix_symm_apply (M := (K s).conjTranspose * X * K s),
      CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, hK]; rfl
  exact fun k M hM ↦ heq ▸ (CStarMatrix.krausMap K).map_cstarMatrix_nonneg M hM

/-- **Kraus Representation Theorem**: $\Phi$ is completely positive iff
$\Phi(\rho) = \sum_{s \in n \times n} L_s \rho L_s^*$. -/
theorem isCompletelyPositive_iff_exists_kraus (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsCompletelyPositive Φ ↔
      ∃ L : (n × n) → Matrix n n ℂ, ∀ ρ, Φ ρ = ∑ s : n × n, L s * ρ * (L s)ᴴ := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨L, hL⟩ ↦ isCompletelyPositive_of_eq_sum_mul_conjTranspose L hL⟩
  obtain ⟨K, hK⟩ :=
    (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus (toCStarMatrixEnd Φ)).mp hΦ
  refine ⟨fun s ↦ (CStarMatrix.ofMatrix.symm (K s))ᴴ, fun ρ ↦ ?_⟩
  have hρ := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix ρ))
  simp only [ofMatrix_symm_toCStarMatrixEnd_apply, Equiv.symm_apply_apply] at hρ
  rw [hρ]; ext i j
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hKs : CStarMatrix.ofMatrix.symm (K s).conjTranspose =
      (CStarMatrix.ofMatrix.symm (K s))ᴴ := by ext; rfl
  rw [← CStarMatrix.ofMatrix_symm_apply (M := (K s).conjTranspose * CStarMatrix.ofMatrix ρ * K s),
    CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, hKs, Equiv.symm_apply_apply,
    conjTranspose_conjTranspose]

/-- Completely positive matrix superoperators preserve positive semidefiniteness. -/
theorem IsCompletelyPositive.posSemidef {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef := by
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ; rw [hL ρ]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun s _ ↦ hρ.mul_mul_conjTranspose_same (L s)

/-- Completely positive matrix superoperators commute with conjugate transpose. -/
theorem IsCompletelyPositive.map_conjTranspose {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) (ρ : Matrix n n ℂ) : Φ (ρᴴ) = (Φ ρ)ᴴ := by
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  rw [hL (ρᴴ), hL ρ, conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [Matrix.mul_assoc]

/-- Completely positive matrix superoperators preserve Hermitian matrices. -/
theorem IsCompletelyPositive.isHermitian {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCompletelyPositive Φ) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (Φ ρ).IsHermitian := by rw [Matrix.IsHermitian, ← hΦ.map_conjTranspose, hρ.eq]

/-- Pointwise limits of completely positive matrix superoperators are completely positive. -/
theorem isCompletelyPositive_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {Φs : α → Module.End ℂ (Matrix n n ℂ)} {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hcp : ∀ᶠ a in l, IsCompletelyPositive (Φs a))
    (htend : ∀ ρ : Matrix n n ℂ, Filter.Tendsto (fun a ↦ Φs a ρ) l (nhds (Φ ρ))) :
    IsCompletelyPositive Φ := by
  classical
  rw [isCompletelyPositive_iff_posSemidef]
  have hpi : Filter.Tendsto (fun a (p q : n × n) ↦ Φs a (Matrix.single p.1 q.1 1) p.2 q.2) l
      (nhds fun (p q : n × n) ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2) :=
    tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦
      ((continuous_id.matrix_elem p.2 q.2).tendsto _).comp (htend (Matrix.single p.1 q.1 1))
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto
    (((continuous_matrixOf.mpr continuous_id).tendsto _).comp hpi)
    (hcp.mono fun a ha ↦ (isCompletelyPositive_iff_posSemidef (Φs a)).mp ha)

open scoped Matrix.Norms.Frobenius in
/-- The cone of completely positive maps in `Matrix n n ℂ →L[ℂ] Matrix n n ℂ` is closed. -/
theorem isClosed_setOf_isCompletelyPositive :
    IsClosed {Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ | IsCompletelyPositive Φ.toLinearMap} := by
  rw [isClosed_iff_ultrafilter]; intro Φ u hu hmem
  exact isCompletelyPositive_of_tendsto (Filter.mem_map.mp hmem) fun ρ ↦
    ((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) ρ).continuous.tendsto Φ).comp hu

end CompletelyPositive

section CPTP
variable {n : Type*} [Fintype n]

/-- A matrix superoperator $\Phi$ is trace-preserving if $\mathrm{Tr}(\Phi(\rho)) =
\mathrm{Tr}(\rho)$. -/
def IsTracePreserving (Φ : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ∀ ρ : Matrix n n ℂ, (Φ ρ).trace = ρ.trace

theorem isTracePreserving_def (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsTracePreserving Φ ↔ ∀ ρ : Matrix n n ℂ, (Φ ρ).trace = ρ.trace := Iff.rfl

@[simp]
theorem isTracePreserving_id :
    IsTracePreserving (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) := fun _ ↦ rfl

/-- Compositions of trace-preserving superoperators are trace-preserving. -/
theorem IsTracePreserving.comp {Φ Ψ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) :
    IsTracePreserving (Φ ∘ₗ Ψ) := fun ρ ↦ (hΦ (Ψ ρ)).trans (hΨ ρ)

/-- A matrix superoperator is CPTP if it is completely positive and trace-preserving. -/
def IsCPTP (Φ : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

theorem isCPTP_def (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsCPTP Φ ↔ IsCompletelyPositive Φ ∧ IsTracePreserving Φ := Iff.rfl

@[simp]
theorem isCPTP_id : IsCPTP (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) :=
  ⟨isCompletelyPositive_id, isTracePreserving_id⟩

/-- Compositions of CPTP superoperators are CPTP. -/
theorem IsCPTP.comp {Φ Ψ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) : IsCPTP (Φ ∘ₗ Ψ) := ⟨hΦ.1.comp hΨ.1, hΦ.2.comp hΨ.2⟩

private lemma exists_eq_conjTranspose_mul_self {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ R : Matrix n n ℂ, M = Rᴴ * R := by
  classical
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  exact ⟨R, star_eq_conjTranspose R ▸ hR⟩

section FrobeniusBounds
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- For positive semidefinite $M \in M_n(\mathbb{C})$, $\|M\|_F \le \mathrm{Re}\,\mathrm{Tr}(M)$. -/
theorem PosSemidef.frobenius_norm_le_re_trace {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ‖M‖ ≤ M.trace.re := by
  obtain ⟨R, rfl⟩ := exists_eq_conjTranspose_mul_self hM
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  have hmul : ‖Rᴴ * R‖ ≤ ‖R‖ ^ 2 := by
    simpa [sq, frobenius_norm_conjTranspose] using frobenius_norm_mul (Rᴴ) R
  have hre : (((‖R‖ : ℂ) ^ 2)).re = ‖R‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact hre.symm ▸ hmul

private lemma posSemidef_norm_smul_one_add_of_isHermitian [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (((‖H‖ : ℂ) • (1 : Matrix n n ℂ)) + H).PosSemidef := by
  have h1H : (((‖H‖ : ℂ) • (1 : Matrix n n ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (h1H.add hH) fun v ↦ ?_
  let V : Matrix n n ℂ := Matrix.of fun i j ↦ v i * star (v j)
  have hinner : ⟪V, H⟫_ℂ = star v ⬝ᵥ (H *ᵥ v) := by
    rw [frobenius_inner_eq_sum_conj_mul, dot_mulVec_eq_sum_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [V, Matrix.of_apply, Pi.star_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]
    ring
  have hVnorm : ‖V‖ = ∑ i : n, ‖v i‖ ^ 2 := by
    have hsq : ‖V‖ ^ 2 = (∑ i : n, ‖v i‖ ^ 2) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_normSq, sq (∑ i : n, ‖v i‖ ^ 2), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change Complex.normSq (v i * star (v j)) = ‖v i‖ ^ 2 * ‖v j‖ ^ 2
      rw [Complex.normSq_mul, RCLike.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg V, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖v i‖]
  have hcs : ‖star v ⬝ᵥ (H *ᵥ v)‖ ≤ ‖H‖ * ∑ i : n, ‖v i‖ ^ 2 := by
    rw [← hinner, mul_comm, ← hVnorm]; exact norm_inner_le_norm V H
  have hre : -(‖H‖ * ∑ i : n, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ (H *ᵥ v)).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hcs)
  have him_zero : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := Complex.conj_eq_iff_im.mp <| by
    conv_lhs => rw [← RCLike.star_def, star_dotProduct, star_star, star_mulVec,
      ← dotProduct_mulVec, hH.eq]
  have hdot1 : star v ⬝ᵥ (((‖H‖ : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v) =
      ((‖H‖ * ∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; push_cast; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      change star (v i) * v i = (‖v i‖ : ℂ) ^ 2; rw [RCLike.star_def, Complex.conj_mul']
  rw [add_mulVec, dotProduct_add, hdot1, Complex.nonneg_iff]
  exact ⟨by simp only [Complex.add_re, Complex.ofReal_re]; linarith,
    by simp only [Complex.add_im, Complex.ofReal_im, him_zero, add_zero]⟩

/-- Every CPTP map satisfies $\|\Phi(H)\|_F \le |n|\,\|H\|_F$ on Hermitian matrices $H$. -/
theorem IsCPTP.frobenius_norm_apply_le_of_isHermitian {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCPTP Φ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ‖Φ H‖ ≤ (Fintype.card n : ℝ) * ‖H‖ := by
  classical
  let P₁ : Matrix n n ℂ := (1 / 2 : ℂ) • (((‖H‖ : ℂ) • (1 : Matrix n n ℂ)) + H)
  let P₂ : Matrix n n ℂ := (1 / 2 : ℂ) • (((‖H‖ : ℂ) • (1 : Matrix n n ℂ)) + (-H))
  have hP₁ : P₁.PosSemidef := by
    have heq : P₁ = (1 / 2 : ℝ) • (((‖H‖ : ℂ) • (1 : Matrix n n ℂ)) + H) := by
      ext i j; simp [P₁, Complex.real_smul]
    exact heq ▸ (posSemidef_norm_smul_one_add_of_isHermitian hH).smul (by positivity)
  have hP₂ : P₂.PosSemidef := by
    have h2 := posSemidef_norm_smul_one_add_of_isHermitian hH.neg; rw [norm_neg] at h2
    have heq : P₂ = (1 / 2 : ℝ) • (((‖H‖ : ℂ) • (1 : Matrix n n ℂ)) + (-H)) := by
      ext i j; simp [P₂, Complex.real_smul]
    exact heq ▸ h2.smul (by positivity)
  have hdecomp : H = P₁ - P₂ := by ext i j; dsimp [P₁, P₂]; ring
  have htr : (P₁ + P₂).trace.re = (Fintype.card n : ℝ) * ‖H‖ := by
    have hsum : P₁ + P₂ = (‖H‖ : ℂ) • (1 : Matrix n n ℂ) := by ext i j; dsimp [P₁, P₂]; ring
    rw [hsum, trace_smul, trace_one, smul_eq_mul]; simp [mul_comm]
  calc ‖Φ H‖ = ‖Φ P₁ - Φ P₂‖ := by rw [hdecomp, map_sub]
    _ ≤ ‖Φ P₁‖ + ‖Φ P₂‖ := norm_sub_le _ _
    _ ≤ (Φ P₁).trace.re + (Φ P₂).trace.re :=
        add_le_add (hΦ.1.posSemidef hP₁).frobenius_norm_le_re_trace
          (hΦ.1.posSemidef hP₂).frobenius_norm_le_re_trace
    _ = (P₁ + P₂).trace.re := by rw [hΦ.2 P₁, hΦ.2 P₂, trace_add, Complex.add_re]
    _ = (Fintype.card n : ℝ) * ‖H‖ := htr

/-- Uniform Frobenius-norm bound $\|\Phi(X)\|_F \le 2|n|\,\|X\|_F$ for CPTP superoperators. -/
theorem IsCPTP.frobenius_norm_apply_le {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsCPTP Φ) (X : Matrix n n ℂ) : ‖Φ X‖ ≤ 2 * (Fintype.card n : ℝ) * ‖X‖ := by
  let H₁ : Matrix n n ℂ := (1 / 2 : ℂ) • (X + Xᴴ)
  let H₂ : Matrix n n ℂ := (-Complex.I / 2) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j; simp only [H₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      RCLike.star_def, map_div₀, map_one, map_ofNat]; dsimp; ring
  have hH₂ : H₂.IsHermitian := by
    ext i j; simp only [H₂, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      RCLike.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat]; dsimp; ring
  have hX : X = H₁ + Complex.I • H₂ := by
    ext i j; simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (norm := ring_nf) ((X i j - Xᴴ i j) / 2) * Complex.I_sq
  have hnorm₁ : ‖H₁‖ ≤ ‖X‖ := by
    calc ‖H₁‖ = ‖(1 / 2 : ℂ)‖ * ‖X + Xᴴ‖ := norm_smul _ _
      _ ≤ (1 / 2) * (‖X‖ + ‖Xᴴ‖) := by gcongr; · norm_num
                                       · exact norm_add_le _ _
      _ = ‖X‖ := by rw [frobenius_norm_conjTranspose]; ring
  have hnorm₂ : ‖H₂‖ ≤ ‖X‖ := by
    have hInorm : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    calc ‖H₂‖ = ‖(-Complex.I / 2 : ℂ)‖ * ‖X - Xᴴ‖ := norm_smul _ _
      _ ≤ (1 / 2) * (‖X‖ + ‖Xᴴ‖) := by rw [hInorm]; gcongr; exact norm_sub_le _ _
      _ = ‖X‖ := by rw [frobenius_norm_conjTranspose]; ring
  calc ‖Φ X‖ = ‖Φ H₁ + Complex.I • Φ H₂‖ := by
        rw [hX, map_add Φ H₁ (Complex.I • H₂), map_smul Φ Complex.I H₂]
    _ ≤ ‖Φ H₁‖ + ‖Complex.I • Φ H₂‖ := norm_add_le _ _
    _ = ‖Φ H₁‖ + ‖Φ H₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ (Fintype.card n : ℝ) * ‖H₁‖ + (Fintype.card n : ℝ) * ‖H₂‖ :=
        add_le_add (hΦ.frobenius_norm_apply_le_of_isHermitian hH₁)
          (hΦ.frobenius_norm_apply_le_of_isHermitian hH₂)
    _ ≤ (Fintype.card n : ℝ) * ‖X‖ + (Fintype.card n : ℝ) * ‖X‖ := by gcongr
    _ = 2 * (Fintype.card n : ℝ) * ‖X‖ := by ring

/-- Uniform Frobenius operator-norm bound $\|\Phi\|_{\mathrm{op}} \le 2|n|$ for CPTP maps. -/
theorem IsCPTP.opNorm_toContinuousLinearMap_le {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : IsCPTP Φ) :
    ‖LinearMap.toContinuousLinearMap Φ‖ ≤ 2 * (Fintype.card n : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) hΦ.frobenius_norm_apply_le

end FrobeniusBounds
end CPTP

/-! ### Superoperator semigroup exponential and QDS generators -/

section SuperopExp
variable {n : Type*} [Fintype n]

section FrobeniusExp
open scoped Matrix.Norms.Frobenius

/-- Superoperator semigroup exponential $\exp(t\mathcal{L})$ on $M_n(\mathbb{C})$. -/
def superopExp (t : ℝ) (ℒ : Module.End ℂ (Matrix n n ℂ)) : Module.End ℂ (Matrix n n ℂ) :=
  (NormedSpace.exp (t • LinearMap.toContinuousLinearMap ℒ)).toLinearMap

theorem superopExp_def (t : ℝ) (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    superopExp t ℒ = (NormedSpace.exp (t • LinearMap.toContinuousLinearMap ℒ)).toLinearMap := rfl

@[simp, grind =]
theorem toContinuousLinearMap_superopExp (t : ℝ) (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    LinearMap.toContinuousLinearMap (superopExp t ℒ) =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap ℒ) := by ext ρ; rfl

@[simp]
theorem superopExp_zero (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    superopExp 0 ℒ = LinearMap.id := by
  ext ρ; simp [superopExp_def, zero_smul, NormedSpace.exp_zero]

/-- Semigroup law $\exp((s + t)\mathcal{L}) = \exp(s\mathcal{L}) \circ \exp(t\mathcal{L})$. -/
theorem superopExp_add (s t : ℝ) (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    superopExp (s + t) ℒ = (superopExp s ℒ).comp (superopExp t ℒ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
    .restrictScalars ℚ ℂ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
  let Lc := LinearMap.toContinuousLinearMap ℒ
  have hcomm : Commute (s • Lc) (t • Lc) := ((Commute.refl Lc).smul_left s).smul_right t
  refine LinearMap.ext fun ρ ↦ ?_
  change (NormedSpace.exp ((s + t) • Lc)) ρ =
    (NormedSpace.exp (s • Lc) * NormedSpace.exp (t • Lc)) ρ
  rw [add_smul, NormedSpace.exp_add_of_commute hcomm]

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}s}\big|_{s=t} \exp(s\mathcal{L})(\rho) =
\exp(t\mathcal{L})(\mathcal{L}(\rho))$. -/
theorem hasDerivAt_superopExp (ℒ : Module.End ℂ (Matrix n n ℂ)) (ρ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ superopExp s ℒ ρ) (superopExp t ℒ (ℒ ρ)) t :=
  ((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) ρ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (LinearMap.toContinuousLinearMap ℒ) t)

/-- Time derivative of $\exp(s\mathcal{L})(\rho)$ at $s = 0$ equals $\mathcal{L}(\rho)$. -/
theorem hasDerivAt_superopExp_zero (ℒ : Module.End ℂ (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ ↦ superopExp s ℒ ρ) (ℒ ρ) 0 := by simpa using hasDerivAt_superopExp ℒ ρ 0

/-- Action of $\exp(t\mathcal{L})$ on an eigenmatrix: $\mathcal{L}(u) = \mu u \implies
\exp(t\mathcal{L})(u) = \mathrm{e}^{t\mu} u$. -/
theorem superopExp_apply_of_eq_smul {ℒ : Module.End ℂ (Matrix n n ℂ)} {u : Matrix n n ℂ}
    {μ : ℂ} (hu : ℒ u = μ • u) (t : ℝ) :
    superopExp t ℒ u = Complex.exp ((t : ℂ) * μ) • u := by
  let A : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := t • LinearMap.toContinuousLinearMap ℒ
  have hpow (k : ℕ) : (A ^ k) u = (((t : ℂ) * μ) ^ k) • u := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (A ^ (k + 1)) u = A ((A ^ k) u) := by rw [pow_succ']; rfl
      have hAu : A u = ((t : ℂ) * μ) • u := by simp [A, hu, ← Complex.real_smul]
      rw [hmul, ih, map_smul, hAu, smul_smul, pow_succ]
  have hsumA := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  let ev := ContinuousLinearMap.apply ℂ (Matrix n n ℂ) u
  have hsum1 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) * ((t : ℂ) * μ) ^ k) • u)
      (superopExp t ℒ u) :=
    (hsumA.map ev ev.continuous).congr_fun fun k ↦ by simp [ev, hpow, smul_smul]
  have hsumC : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * ((t : ℂ) * μ) ^ k)
      (Complex.exp ((t : ℂ) * μ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * μ)).congr_fun fun _ ↦
      (div_eq_inv_mul _ _).symm
  let smulU : ℂ →L[ℂ] Matrix n n ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  exact hsum1.unique ((hsumC.map smulU smulU.continuous).congr_fun fun _ ↦ rfl)

/-- Whenever $\mathcal{L}$ annihilates trace, $\exp(t\mathcal{L})$ is trace-preserving. -/
theorem isTracePreserving_superopExp_of_trace_eq_zero {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : ∀ ρ, (ℒ ρ).trace = 0) (t : ℝ) : IsTracePreserving (superopExp t ℒ) := fun ρ ↦ by
  let A : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := t • LinearMap.toContinuousLinearMap ℒ
  let ev := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)).comp
    (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) ρ)
  have hterm (k : ℕ) : (if k = 0 then ρ.trace else 0) = ev ((k.factorial⁻¹ : ℂ) • A ^ k) := by
    cases k with
    | zero => simp [ev]
    | succ k =>
      have hmul : (A ^ (k + 1)) ρ = t • ℒ ((A ^ k) ρ) := by rw [pow_succ']; rfl
      have hAtr : ((A ^ (k + 1)) ρ).trace = 0 := by rw [hmul, trace_smul, hℒ, smul_zero]
      simp [ev, hAtr]
  exact (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map ev ev.continuous).congr_fun
    hterm).unique (hasSum_ite_eq 0 ρ.trace)

end FrobeniusExp

/-- A matrix superoperator $\mathcal{L}$ is a quantum dynamical semigroup (QDS) generator if
$\exp(t\mathcal{L})$ is CPTP for all $t \ge 0$. -/
def IsQDSGenerator (ℒ : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsCPTP (superopExp t ℒ)

theorem isQDSGenerator_def (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    IsQDSGenerator ℒ ↔ ∀ t : ℝ, 0 ≤ t → IsCPTP (superopExp t ℒ) := Iff.rfl

private lemma tendsto_inv_nat_add_one_nhdsWithin :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
     Filter.Eventually.of_forall fun _ ↦
       Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))⟩

private lemma eq_zero_of_hasDerivAt_zero_of_eq_on_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} (hd : HasDerivAt f f' 0)
    (hconst : ∀ t : ℝ, 0 ≤ t → f t = f 0) : f' = 0 := by
  refine tendsto_nhds_unique (hd.tendsto_slope_zero.comp tendsto_inv_nat_add_one_nhdsWithin)
    (tendsto_const_nhds.congr fun m ↦ ?_)
  dsimp; rw [zero_add, hconst (((m : ℝ) + 1)⁻¹) (by positivity), sub_self, smul_zero]

section QDSProperties
open scoped Matrix.Norms.Frobenius

/-- Every QDS generator annihilates matrix trace: $\mathrm{Tr}(\mathcal{L}(\rho)) = 0$. -/
theorem IsQDSGenerator.trace_apply_eq_zero {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) (ρ : Matrix n n ℂ) : (ℒ ρ).trace = 0 := by
  let trCLM := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)).restrictScalars ℝ
  have hd : HasDerivAt (fun t : ℝ ↦ (superopExp t ℒ ρ).trace) (ℒ ρ).trace 0 :=
    trCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_superopExp_zero ℒ ρ)
  exact eq_zero_of_hasDerivAt_zero_of_eq_on_nonneg hd fun t ht ↦ by
    rw [(hℒ t ht).2 ρ, superopExp_zero, LinearMap.id_apply]

/-- Every QDS generator commutes with conjugate transpose:
$\mathcal{L}(\rho^*) = \mathcal{L}(\rho)^*$. -/
theorem IsQDSGenerator.map_conjTranspose {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) (ρ : Matrix n n ℂ) : ℒ (ρᴴ) = (ℒ ρ)ᴴ := by
  let starLin : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := conjTranspose, map_add' := conjTranspose_add,
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
  let starCLM := LinearMap.toContinuousLinearMap starLin
  have hd₁ : HasDerivAt (fun t : ℝ ↦ superopExp t ℒ (ρᴴ)) (ℒ (ρᴴ)) 0 :=
    hasDerivAt_superopExp_zero ℒ (ρᴴ)
  have hd₂ : HasDerivAt (fun t : ℝ ↦ (superopExp t ℒ ρ)ᴴ) ((ℒ ρ)ᴴ) 0 :=
    starCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_superopExp_zero ℒ ρ)
  exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_zero_of_eq_on_nonneg (hd₁.sub hd₂) fun t ht ↦ by
    simp [(hℒ t ht).1.map_conjTranspose ρ])

/-- Every eigenvalue $\mu \in \mathbb{C}$ of a QDS generator has $\mathrm{Re}\,\mu \le 0$. -/
theorem IsQDSGenerator.re_eigenvalue_nonpos {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) {u : Matrix n n ℂ} {μ : ℂ} (hu : ℒ u = μ • u) (hu0 : u ≠ 0) :
    μ.re ≤ 0 := by
  by_contra! hpos
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let C : ℝ := 2 * (Fintype.card n : ℝ)
  have hC1 : 1 ≤ C + 1 := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
  let t : ℝ := (Real.log (C + 1) + 1) / μ.re
  have ht : 0 ≤ t := div_nonneg (add_nonneg (Real.log_nonneg hC1) zero_le_one) hpos.le
  have hbound : ‖superopExp t ℒ u‖ ≤ C * ‖u‖ := (hℒ t ht).frobenius_norm_apply_le u
  have hre : ((t : ℂ) * μ).re = Real.log (C + 1) + 1 := by
    simp [t, Complex.mul_re, div_mul_cancel₀ _ hpos.ne']
  rw [superopExp_apply_of_eq_smul hu t, norm_smul, Complex.norm_exp, hre] at hbound
  have hexp_le : Real.exp (Real.log (C + 1) + 1) ≤ C := le_of_mul_le_mul_right hbound hunorm
  have hexp_gt : C + 1 < Real.exp (Real.log (C + 1) + 1) := by
    calc C + 1 = Real.exp (Real.log (C + 1)) := (Real.exp_log (by linarith)).symm
      _ < Real.exp (Real.log (C + 1) + 1) := Real.exp_lt_exp.mpr (lt_add_one _)
  linarith

end QDSProperties
end SuperopExp

/-! ### GKLS generator and full GKLS characterization theorem -/

section GKLSGenerator
variable {n : Type*} [Fintype n]

/-- The Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) Markovian generator
$\mathcal{L}_{H,L}(\rho) = -\mathrm{i}[H, \rho] + \sum_{k \in \iota}
\bigl(L_k \rho L_k^* - \tfrac{1}{2}(L_k^* L_k \rho + \rho L_k^* L_k)\bigr)$. -/
def gklsGenerator {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := (-Complex.I) • (H * ρ - ρ * H) +
    ∑ k : ι, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k))
  map_add' ρ₁ ρ₂ := by
    have hcomm : (-Complex.I) • (H * (ρ₁ + ρ₂) - (ρ₁ + ρ₂) * H) =
        (-Complex.I) • (H * ρ₁ - ρ₁ * H) + (-Complex.I) • (H * ρ₂ - ρ₂ * H) := by
      simp only [mul_add, add_mul, smul_sub, smul_add]; abel
    have hsum : (∑ k : ι, (L k * (ρ₁ + ρ₂) * (L k)ᴴ -
          (1 / 2 : ℂ) • ((L k)ᴴ * L k * (ρ₁ + ρ₂) + (ρ₁ + ρ₂) * (L k)ᴴ * L k))) =
        (∑ k : ι, (L k * ρ₁ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ₁ + ρ₁ * (L k)ᴴ * L k))) +
        ∑ k : ι, (L k * ρ₂ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ₂ + ρ₂ * (L k)ᴴ * L k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_add, add_mul, smul_add]; abel
    rw [hcomm, hsum]; abel
  map_smul' c _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, RingHom.id_apply,
      Finset.smul_sum, smul_comm (-Complex.I) c, smul_comm (1 / 2 : ℂ) c]

theorem gklsGenerator_def {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    ⇑(gklsGenerator H L) = fun ρ ↦ (-Complex.I) • (H * ρ - ρ * H) +
      ∑ k : ι, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k)) := rfl

@[simp, grind =]
theorem gklsGenerator_apply {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    gklsGenerator H L ρ = (-Complex.I) • (H * ρ - ρ * H) +
      ∑ k : ι, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k)) := rfl

/-- Every GKLS generator annihilates matrix trace: `(gklsGenerator H L ρ).trace = 0`. -/
theorem trace_gklsGenerator_apply {ι : Type*} [Fintype ι] (H : Matrix n n ℂ)
    (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : (gklsGenerator H L ρ).trace = 0 := by
  rw [gklsGenerator_apply, trace_add, trace_smul, trace_sub, trace_mul_comm H ρ, sub_self,
    smul_zero, zero_add, trace_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 : (L k * ρ * (L k)ᴴ).trace = ((L k)ᴴ * L k * ρ).trace := by
    rw [trace_mul_cycle (L k) ρ ((L k)ᴴ), Matrix.mul_assoc]
  have h2 : (ρ * (L k)ᴴ * L k).trace = ((L k)ᴴ * L k * ρ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm ρ ((L k)ᴴ * L k)]
  rw [trace_sub, trace_smul, trace_add, h1, h2, smul_eq_mul]; ring

/-- When $H$ is Hermitian, `gklsGenerator H L` commutes with conjugate transpose. -/
theorem gklsGenerator_conjTranspose {ι : Type*} [Fintype ι] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    gklsGenerator H L (ρᴴ) = (gklsGenerator H L ρ)ᴴ := by
  simp only [gklsGenerator_apply, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sum, hH.eq, RCLike.star_def,
    map_neg, Complex.conj_I, neg_neg, map_div₀, map_one, map_ofNat]
  congr 1
  · ext i j; dsimp; ring
  · exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_assoc, add_comm (ρᴴ * _)]

private lemma gklsGenerator_eq_standard_form {ι : Type*} [Fintype ι] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    let K := (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k : ι, (L k)ᴴ * L k
    gklsGenerator H L ρ = K * ρ + ρ * Kᴴ + ∑ k : ι, L k * ρ * (L k)ᴴ := by
  intro K
  have hKH : Kᴴ = Complex.I • H - (1 / 2 : ℂ) • ∑ k : ι, (L k)ᴴ * L k := by
    simp only [K, conjTranspose_sub, conjTranspose_smul, conjTranspose_sum, conjTranspose_mul,
      conjTranspose_conjTranspose, hH.eq, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
      map_div₀, map_one, map_ofNat]
  simp only [gklsGenerator_apply, K, hKH, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    neg_mul]
  have hsum : (-(1 / 2 : ℂ) * ∑ x : ι, ((L x)ᴴ * (L x * ρ)) i j) +
      (-(1 / 2 : ℂ) * ∑ x : ι, (ρ * ((L x)ᴴ * L x)) i j) + ∑ x : ι, (L x * (ρ * (L x)ᴴ)) i j =
      ∑ x : ι, ((L x * (ρ * (L x)ᴴ)) i j -
        (1 / 2 : ℂ) * (((L x)ᴴ * (L x * ρ)) i j + (ρ * ((L x)ᴴ * L x)) i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination -hsum

/-- **GKLS Traceless Gauge Invariance**: shifting $L_k \mapsto L_k - \frac{\mathrm{Tr}(L_k)}{|n|} I$
and compensating $H$ leaves `gklsGenerator` invariant while making every jump operator traceless. -/
theorem exists_traceless_eq_gklsGenerator {ι : Type*} [Fintype ι] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) :
    ∃ (H' : Matrix n n ℂ) (L' : ι → Matrix n n ℂ),
      H'.IsHermitian ∧ (∀ k, (L' k).trace = 0) ∧ gklsGenerator H' L' = gklsGenerator H L := by
  classical
  let d : ℂ := Fintype.card n
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ι → ℂ := fun k ↦ (L k).trace / d
  let L' : ι → Matrix n n ℂ := fun k ↦ L k - c k • (1 : Matrix n n ℂ)
  let H' : Matrix n n ℂ := H + (Complex.I / 2) • ∑ k : ι, (star (c k) • L k - c k • (L k)ᴴ)
  refine ⟨H', L', ?_, fun k ↦ ?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_add, hH.eq, conjTranspose_smul, conjTranspose_sum]
    have hI : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by simp [RCLike.star_def]; ring
    rw [hI, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_conjTranspose, star_star]; abel
  · simp only [L', c, trace_sub, trace_smul, trace_one, smul_eq_mul]
    exact sub_eq_zero.mpr ((div_mul_cancel₀ _ hd).symm)
  · ext ρ i j
    have hcomm : (-Complex.I) • (H' * ρ - ρ * H') = (-Complex.I) • (H * ρ - ρ * H) +
        ∑ k : ι, (1 / 2 : ℂ) • ((star (c k) • L k - c k • (L k)ᴴ) * ρ -
          ρ * (star (c k) • L k - c k • (L k)ᴴ)) := by
      have hfac : (-Complex.I) * (Complex.I / 2) = (1 / 2 : ℂ) := by
        linear_combination -(Complex.I_sq) / 2
      let S : Matrix n n ℂ := ∑ k : ι, (star (c k) • L k - c k • (L k)ᴴ)
      have h1 : H' * ρ - ρ * H' = (H * ρ - ρ * H) + (Complex.I / 2) • (S * ρ - ρ * S) := by
        change (H + (Complex.I / 2) • S) * ρ - ρ * (H + (Complex.I / 2) • S) = _
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
      rw [h1, smul_add, smul_smul, hfac]
      simp only [S, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    have hterm (k : ι) : (1 / 2 : ℂ) • ((star (c k) • L k - c k • (L k)ᴴ) * ρ -
          ρ * (star (c k) • L k - c k • (L k)ᴴ)) +
        (L' k * ρ * (L' k)ᴴ - (1 / 2 : ℂ) • ((L' k)ᴴ * L' k * ρ + ρ * (L' k)ᴴ * L' k)) =
        L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k) := by
      simp only [L', conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have htot : gklsGenerator H' L' ρ = gklsGenerator H L ρ := by
      rw [gklsGenerator_apply, hcomm, add_assoc, ← Finset.sum_add_distrib]; simp_rw [hterm]; rfl
    exact congrArg (fun M ↦ M i j) htot

private lemma norm_pow_sub_pow_le {B : Type*} [SeminormedRing B] {X Y : B} {M : ℝ}
    (hM1 : 1 ≤ M) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) :
    ∀ k : ℕ, ‖X ^ k - Y ^ k‖ ≤ (k : ℝ) * M ^ k * ‖X - Y‖
  | 0 => by simp
  | 1 => by simpa using le_mul_of_one_le_left (norm_nonneg _) hM1
  | k + 2 => by
    have hsplit : X ^ (k + 2) - Y ^ (k + 2) =
        (X ^ (k + 1) - Y ^ (k + 1)) * X + Y ^ (k + 1) * (X - Y) := by
      simp only [pow_succ, sub_mul, mul_sub]; abel
    have hMpow : M ^ (k + 1) ≤ M ^ (k + 2) := by
      rw [pow_succ M (k + 1)]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hM1) (k + 1)) hM1
    have hYk : ‖Y ^ (k + 1)‖ ≤ M ^ (k + 2) :=
      ((norm_pow_le' Y (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg Y) hY _)).trans hMpow
    calc ‖X ^ (k + 2) - Y ^ (k + 2)‖
        ≤ ‖X ^ (k + 1) - Y ^ (k + 1)‖ * ‖X‖ + ‖Y ^ (k + 1)‖ * ‖X - Y‖ :=
          (hsplit ▸ norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖X - Y‖ * M + M ^ (k + 2) * ‖X - Y‖ :=
          add_le_add (mul_le_mul (norm_pow_sub_pow_le hM1 hX hY (k + 1)) hX (norm_nonneg _)
            (by positivity)) (mul_le_mul_of_nonneg_right hYk (norm_nonneg _))
      _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 2) * ‖X - Y‖ := by push_cast; ring

open scoped Matrix.Norms.Frobenius in
private lemma opNorm_exp_le (B : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :
    ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  have hsumB := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hsumR : HasSum (fun k : ℕ ↦ ‖B‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖B‖) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ‖B‖
  rw [← hsumB.tsum_eq, ← hsumR.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) B)).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) B)
    hsumR.summable
  cases k with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, div_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' B (Nat.succ_pos k)) (by positivity)

open scoped Matrix.Norms.Frobenius in
/-- **Reverse GKLS Theorem** (Gorini–Kossakowski–Sudarshan 1976; Lindblad 1976): for Hermitian $H$
and finite family $L : \iota \to M_n(\mathbb{C})$, `gklsGenerator H L` is a QDS generator. -/
theorem isQDSGenerator_gklsGenerator {ι : Type*} [Fintype ι] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) :
    IsQDSGenerator (gklsGenerator H L) := by
  intro t ht
  refine ⟨?_, isTracePreserving_superopExp_of_trace_eq_zero (trace_gklsGenerator_apply H L) t⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [superopExp_zero]; exact isCompletelyPositive_id
  classical
  let ℒ := gklsGenerator H L
  let K : Matrix n n ℂ := (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k : ι, (L k)ᴴ * L k
  let Qlin : Module.End ℂ (Matrix n n ℂ) :=
    { toFun := fun ρ ↦ K * ρ * Kᴴ, map_add' := fun _ _ ↦ by simp [mul_add, add_mul],
      map_smul' := fun _ _ ↦ by simp }
  let A := LinearMap.toContinuousLinearMap ℒ
  let Q := LinearMap.toContinuousLinearMap Qlin
  let T : ℝ → (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) := fun ε ↦ 1 + ε • A + (ε ^ 2) • Q
  have hT_cp {ε : ℝ} (hε : 0 ≤ ε) : IsCompletelyPositive (T ε).toLinearMap := by
    let Kr : Option ι → Matrix n n ℂ := fun o ↦
      o.elim (1 + (ε : ℂ) • K) fun k ↦ (Real.sqrt ε : ℂ) • L k
    refine isCompletelyPositive_of_eq_sum_mul_conjTranspose Kr fun ρ ↦ ?_
    rw [Fintype.sum_option]
    have hsq : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε]
    simp only [Kr, Option.elim_none, Option.elim_some, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, hsq, ← Finset.smul_sum]
    have hTρ : (T ε).toLinearMap ρ = ρ + (ε : ℂ) • ℒ ρ + ((ε : ℂ) ^ 2) • (K * ρ * Kᴴ) := by
      ext a b
      change (ρ + ε • ℒ ρ + (ε ^ 2) • (K * ρ * Kᴴ)) a b = _
      simp [Complex.real_smul]
    rw [hTρ, gklsGenerator_eq_standard_form hH L ρ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let ε : ℕ → ℝ := fun m ↦ t / ((m : ℝ) + 1)
  have hε_pos (m : ℕ) : 0 < ε m := div_pos ht_pos (by positivity)
  let C : ℝ := ‖A‖ + t * ‖Q‖
  have hC_nonneg : 0 ≤ C := add_nonneg (norm_nonneg A) (mul_nonneg ht_pos.le (norm_nonneg Q))
  let X : ℕ → (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) := fun m ↦ T (ε m)
  let Y : ℕ → (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) := fun m ↦ NormedSpace.exp (ε m • A)
  have hdiff_bound (m : ℕ) : ‖X m ^ (m + 1) - NormedSpace.exp (t • A)‖ ≤
      t * Real.exp (t * C) * ‖(ε m)⁻¹ • (X m - Y m)‖ := by
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
      .restrictScalars ℚ ℂ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    let M : ℝ := Real.exp (ε m * C)
    have hM1 : 1 ≤ M := Real.one_le_exp (mul_nonneg (hε_pos m).le hC_nonneg)
    have hε_le : ε m ≤ t := div_le_self ht_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hXm : ‖X m‖ ≤ M := by
      have hε2 : (ε m) ^ 2 * ‖Q‖ ≤ ε m * (t * ‖Q‖) := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hε_le (norm_nonneg Q)) (hε_pos m).le
      calc ‖X m‖ ≤ ‖(1 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)‖ + ‖ε m • A‖ + ‖(ε m ^ 2) • Q‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 1 + ε m * ‖A‖ + (ε m) ^ 2 * ‖Q‖ := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · rw [norm_smul, Real.norm_of_nonneg (hε_pos m).le]
            · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ 1 + ε m * C := by dsimp [C]; linarith
        _ ≤ M := by linarith [Real.add_one_le_exp (ε m * C)]
    have hYm : ‖Y m‖ ≤ M := (opNorm_exp_le _).trans <| by
      rw [norm_smul, Real.norm_of_nonneg (hε_pos m).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg ht_pos.le (norm_nonneg Q))) (hε_pos m).le)
    have hpowY : Y m ^ (m + 1) = NormedSpace.exp (t • A) := by
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 2; dsimp [ε]
      push_cast; exact mul_div_cancel₀ t (by positivity)
    have hMpow : M ^ (m + 1) = Real.exp (t * C) := by
      rw [← Real.exp_natCast_mul]; congr 1; dsimp [ε]; push_cast
      rw [← mul_assoc, mul_div_cancel₀ t (by positivity)]
    have htel := norm_pow_sub_pow_le hM1 hXm hYm (m + 1)
    rw [hpowY, hMpow] at htel
    have hnorm_inv : ((m + 1 : ℕ) : ℝ) * ‖X m - Y m‖ = t * ‖(ε m)⁻¹ • (X m - Y m)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos m).le)]; dsimp [ε]
      rw [inv_div, mul_comm t, div_mul_eq_mul_div, div_mul_cancel₀ _ ht_pos.ne']
      push_cast; ring
    calc ‖X m ^ (m + 1) - NormedSpace.exp (t • A)‖
        ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (t * C) * ‖X m - Y m‖ := htel
      _ = Real.exp (t * C) * (((m + 1 : ℕ) : ℝ) * ‖X m - Y m‖) := by ring
      _ = t * Real.exp (t * C) * ‖(ε m)⁻¹ • (X m - Y m)‖ := by rw [hnorm_inv]; ring
  have hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 := (tendsto_nhdsWithin_iff.mp tendsto_inv_nat_add_one_nhdsWithin).1.const_mul t
    simpa [ε, div_eq_mul_inv] using h1
  have hε_nhds : Filter.Tendsto ε Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hε_zero, Filter.Eventually.of_forall fun m ↦ Set.mem_compl_singleton_iff.mpr (hε_pos m).ne'⟩
  have hdA : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hslopeA : Filter.Tendsto (fun m : ℕ ↦ (ε m)⁻¹ • (Y m - 1) - A) Filter.atTop (nhds 0) :=
    ((tendsto_sub_nhds_zero_iff.mpr hdA.tendsto_slope_zero).comp hε_nhds).congr fun m ↦ by simp [Y]
  have hQ_tend : Filter.Tendsto (fun m : ℕ ↦ ε m • Q) Filter.atTop (nhds 0) := by
    simpa using hε_zero.smul_const Q
  have hXY_slope : Filter.Tendsto (fun m : ℕ ↦ (ε m)⁻¹ • (X m - Y m)) Filter.atTop (nhds 0) := by
    simpa [sub_zero] using (hQ_tend.sub hslopeA).congr fun m ↦ by
      simp only [X, T, sq, mul_smul, inv_smul_smul₀ (hε_pos m).ne', smul_sub, smul_add]; abel
  have hlim : Filter.Tendsto (fun m : ℕ ↦ X m ^ (m + 1)) Filter.atTop
      (nhds (NormedSpace.exp (t • A))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_bound
      (by simpa using tendsto_const_nhds.mul hXY_slope.norm)
  have hcp_mem (m : ℕ) : IsCompletelyPositive ((X m ^ (m + 1)).toLinearMap) := by
    have hpow_lin (k : ℕ) : (X m ^ k).toLinearMap = ((X m).toLinearMap) ^ k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        refine LinearMap.ext fun ρ ↦ ?_
        have h1 : (X m ^ (k + 1)).toLinearMap ρ = X m (((X m ^ k).toLinearMap) ρ) := by
          rw [pow_succ']; rfl
        have h2 : (((X m).toLinearMap) ^ (k + 1)) ρ = X m ((((X m).toLinearMap) ^ k) ρ) := by
          rw [pow_succ']; rfl
        rw [h1, h2, ih]
    exact hpow_lin (m + 1) ▸ (hT_cp (hε_pos m).le).pow (m + 1)
  exact isClosed_setOf_isCompletelyPositive.mem_of_tendsto hlim
    (Filter.Eventually.of_forall hcp_mem)

section ForwardGKLSHelpers
variable [DecidableEq n]

private def flatOmega : (n × n) → ℂ :=
  fun p ↦ if p.1 = p.2 then 1 else 0

private lemma sum_prod_flatOmega_mul (f : n × n → ℂ) :
    ∑ p : n × n, flatOmega p * f p = ∑ k : n, f (k, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_eq_single k fun g hg ↦ by simp [flatOmega, Ne.symm hg]]; simp [flatOmega]

private lemma sum_prod_mul_flatOmega (f : n × n → ℂ) :
    ∑ p : n × n, f p * flatOmega p = ∑ k : n, f (k, k) := by
  simp_rw [mul_comm (f _), sum_prod_flatOmega_mul]

private lemma mul_single_one_apply (A : Matrix n n ℂ) (i j α β : n) :
    (A * Matrix.single i j (1 : ℂ)) α β = if j = β then A α i else 0 := by
  change (∑ k : n, A α k * Matrix.single i j (1 : ℂ) k β) = _
  rw [Fintype.sum_eq_single i fun k hk ↦ by simp [Ne.symm hk]]
  by_cases h : j = β <;> simp [h]

private lemma single_one_mul_apply (A : Matrix n n ℂ) (i j α β : n) :
    (Matrix.single i j (1 : ℂ) * A) α β = if i = α then A j β else 0 := by
  change (∑ k : n, Matrix.single i j (1 : ℂ) α k * A k β) = _
  rw [Fintype.sum_eq_single j fun k hk ↦ by simp [Ne.symm hk]]
  by_cases h : i = α <;> simp [h]

open scoped Matrix.Norms.Frobenius in
private lemma posSemidef_proj_flatChoi [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) :
    let d : ℂ := Fintype.card n
    let P : Matrix (n × n) (n × n) ℂ :=
      (1 / d) • Matrix.of (fun p q ↦ flatOmega (n := n) p * flatOmega (n := n) q)
    let Q : Matrix (n × n) (n × n) ℂ := 1 - P
    let C := fun Φ : Module.End ℂ (Matrix n n ℂ) ↦
      Matrix.of fun (p q : n × n) ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2
    (Q * C ℒ * Q).PosSemidef ∧ Q *ᵥ flatOmega (n := n) = 0 ∧ (C ℒ).IsHermitian := by
  intro d P Q C
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hω_star (p : n × n) : (starRingEnd ℂ) (flatOmega p) = flatOmega p := by
    by_cases h : p.1 = p.2 <;> simp [flatOmega, h]
  have hPH : P.IsHermitian := by
    ext p q
    change (starRingEnd ℂ) ((1 / d) * (flatOmega q * flatOmega p)) =
      (1 / d) * (flatOmega p * flatOmega q)
    simp only [d, map_div₀, map_one, map_natCast, map_mul, hω_star, mul_comm]
  have hQH : Q.IsHermitian := isHermitian_one.sub hPH
  have hQ_ω : Q *ᵥ flatOmega (n := n) = 0 := by
    ext p
    have hPω : (P *ᵥ flatOmega (n := n)) p = flatOmega p := by
      change (∑ q : n × n, ((1 / d) * (flatOmega p * flatOmega q)) * flatOmega q) = flatOmega p
      have h1 : ∑ q : n × n, ((1 / d) * (flatOmega p * flatOmega q)) * flatOmega q =
          (1 / d) * flatOmega p * ∑ q : n × n, flatOmega q * flatOmega q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [h1, sum_prod_flatOmega_mul]
      simp only [flatOmega, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [mul_comm (1 / d), mul_assoc, one_div_mul_cancel hd, mul_one]
    simp only [Q, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, hPω, sub_self]
  have hCL_H : (C ℒ).IsHermitian := by
    ext p q
    have h1 := congrArg (fun M ↦ M p.2 q.2) (hℒ.map_conjTranspose (Matrix.single q.1 p.1 1))
    simpa [C, conjTranspose_single] using h1.symm
  refine ⟨?_, hQ_ω, hCL_H⟩
  have hQCQ_H : (Q * C ℒ * Q).IsHermitian := by
    nth_rw 1 [← hQH.eq]; exact isHermitian_conjTranspose_mul_mul Q hCL_H
  refine PosSemidef.of_dotProduct_mulVec_nonneg hQCQ_H fun x ↦ ?_
  let v := Q *ᵥ x
  have hv_sum : ∑ k : n, v (k, k) = 0 := by
    rw [← sum_prod_flatOmega_mul]
    have hω_s : star (flatOmega (n := n)) = flatOmega (n := n) := funext hω_star
    change flatOmega (n := n) ⬝ᵥ (Q *ᵥ x) = 0
    rw [← hω_s, ← hQH.eq, dotProduct_mulVec, ← star_mulVec, hQ_ω, star_zero, zero_dotProduct]
  have hv_quad : star x ⬝ᵥ ((Q * C ℒ * Q) *ᵥ x) = star v ⬝ᵥ (C ℒ *ᵥ v) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← hQH.eq,
      ← star_mulVec, hQH.eq]
  have him : (star x ⬝ᵥ ((Q * C ℒ * Q) *ᵥ x)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    conv_lhs => rw [← RCLike.star_def, star_dotProduct, star_star, star_mulVec,
      ← dotProduct_mulVec, hQCQ_H.eq]
  rw [Complex.nonneg_iff]; refine ⟨?_, him.symm⟩; rw [hv_quad]
  let f : ℝ → ℝ := fun t ↦ (star v ⬝ᵥ (C (superopExp t ℒ) *ᵥ v)).re
  have hf0 : f 0 = 0 := by
    have hid : C (superopExp 0 ℒ) *ᵥ v = 0 := by
      rw [superopExp_zero]; ext p
      have hcid : C LinearMap.id =
          Matrix.of (fun a b ↦ flatOmega (n := n) a * flatOmega (n := n) b) := by
        ext a b; simp only [C, LinearMap.id_coe, id_eq, Matrix.of_apply, Matrix.single_apply,
          flatOmega]; by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2 <;> simp [ha, hb]
      simp [hcid, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum, sum_prod_flatOmega_mul, hv_sum]
    change (star v ⬝ᵥ (C (superopExp 0 ℒ) *ᵥ v)).re = 0
    rw [hid, dotProduct_zero, Complex.zero_re]
  have hf_pos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t :=
    ((isCompletelyPositive_iff_posSemidef (superopExp t ℒ)).mp (hℒ t ht).1).re_dotProduct_nonneg v
  have hf_deriv : HasDerivAt f (star v ⬝ᵥ (C ℒ *ᵥ v)).re 0 := by
    have hterm (p q : n × n) :
        HasDerivAt (fun t : ℝ ↦ (star (v p) * (C (superopExp t ℒ) p q * v q)).re)
          (star (v p) * (C ℒ p q * v q)).re 0 := by
      let proj : Matrix n n ℂ →L[ℝ] ℝ :=
        { toFun := fun M ↦ (star (v p) * (M p.2 q.2 * v q)).re,
          map_add' := fun _ _ ↦ by simp [mul_add, add_mul],
          map_smul' := fun r M ↦ by
            simp only [Complex.real_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hmul : star (v p) * ((r : ℂ) * M p.2 q.2 * v q) =
                (r : ℂ) * (star (v p) * (M p.2 q.2 * v q)) := by ring
            rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero],
          cont := Complex.continuous_re.comp (continuous_const.mul
            ((continuous_id.matrix_elem p.2 q.2).mul continuous_const)) }
      exact proj.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_superopExp_zero ℒ (Matrix.single p.1 q.1 1))
    have hsum1 (p : n × n) :
        HasDerivAt (fun t : ℝ ↦ ∑ q : n × n, (star (v p) * (C (superopExp t ℒ) p q * v q)).re)
          (∑ q : n × n, (star (v p) * (C ℒ p q * v q)).re) 0 :=
      HasDerivAt.congr_of_eventuallyEq (HasDerivAt.sum fun q _ ↦ hterm p q)
        (Filter.Eventually.of_forall fun t ↦ by simp [Finset.sum_apply])
    have hsum2 :
        HasDerivAt (fun t : ℝ ↦ ∑ p : n × n, ∑ q : n × n,
          (star (v p) * (C (superopExp t ℒ) p q * v q)).re)
          (∑ p : n × n, ∑ q : n × n, (star (v p) * (C ℒ p q * v q)).re) 0 :=
      HasDerivAt.congr_of_eventuallyEq (HasDerivAt.sum fun p _ ↦ hsum1 p)
        (Filter.Eventually.of_forall fun t ↦ by simp [Finset.sum_apply])
    have hf_eq : f = fun t ↦ ∑ p : n × n, ∑ q : n × n,
        (star (v p) * (C (superopExp t ℒ) p q * v q)).re := by
      ext t; simp only [f, dot_mulVec_eq_sum_sum, Complex.re_sum, mul_assoc]
      exact Finset.sum_comm
    have hf'_eq : (star v ⬝ᵥ (C ℒ *ᵥ v)).re =
        ∑ p : n × n, ∑ q : n × n, (star (v p) * (C ℒ p q * v q)).re := by
      simp only [dot_mulVec_eq_sum_sum, Complex.re_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hf_eq, hf'_eq]; exact hsum2
  have hslope := hf_deriv.tendsto_slope_zero.comp tendsto_inv_nat_add_one_nhdsWithin
  refine ge_of_tendsto hslope (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp; rw [zero_add, hf0, sub_zero, inv_inv]
  exact mul_nonneg (by positivity) (hf_pos _ (by positivity))

end ForwardGKLSHelpers

/-- **Forward GKLS Theorem** with traceless jump operators (Gorini–Kossakowski–Sudarshan 1976;
Lindblad 1976): every QDS generator admits a representation `gklsGenerator H L` with $H$ Hermitian
and all $L_s$ traceless. -/
theorem IsQDSGenerator.exists_traceless_gklsGenerator {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) :
    ∃ (H : Matrix n n ℂ) (L : (n × n) → Matrix n n ℂ),
      H.IsHermitian ∧ (∀ s, (L s).trace = 0) ∧ ℒ = gklsGenerator H L := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · refine ⟨0, 0, isHermitian_zero, fun _ ↦ by simp, ?_⟩
    ext ρ i; exact (IsEmpty.false i).elim
  let d : ℂ := Fintype.card n
  let P : Matrix (n × n) (n × n) ℂ :=
    (1 / d) • Matrix.of (fun p q ↦ flatOmega (n := n) p * flatOmega (n := n) q)
  let Q : Matrix (n × n) (n × n) ℂ := 1 - P
  let C : Matrix (n × n) (n × n) ℂ :=
    Matrix.of fun (p q : n × n) ↦ ℒ (Matrix.single p.1 q.1 1) p.2 q.2
  obtain ⟨hQCQ_psd, hQ_ω, hCL_H⟩ := posSemidef_proj_flatChoi hℒ
  have hCL_eq : Cᴴ = C := hCL_H.eq
  have hQ_ω' : Q *ᵥ flatOmega (n := n) = 0 := hQ_ω
  obtain ⟨R, hR⟩ := exists_eq_conjTranspose_mul_self hQCQ_psd
  have hR' : Q * C * Q = Rᴴ * R := hR
  let L : (n × n) → Matrix n n ℂ := fun s ↦ Matrix.of fun α i ↦ star (R s (i, α))
  have hL_tr (s : n × n) : (L s).trace = 0 := by
    have hRω : R *ᵥ flatOmega (n := n) = 0 := dotProduct_star_self_eq_zero.mp <| by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hR', Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec, hQ_ω', mulVec_zero, mulVec_zero, dotProduct_zero]
    have hs := congrFun hRω s
    simp only [mulVec, dotProduct, sum_prod_mul_flatOmega, Pi.zero_apply] at hs
    simp only [L, trace, diag_apply, Matrix.of_apply, ← star_sum, hs, star_zero]
  let c₀ : ℂ := (1 / d ^ 2) * ∑ k : n, ∑ l : n, C (k, k) (l, l)
  have hc₀_conj : star c₀ = c₀ := by
    have hs : star (∑ k : n, ∑ l : n, C (k, k) (l, l)) = ∑ k : n, ∑ l : n, C (k, k) (l, l) := by
      rw [star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ by
        rw [star_sum]
        exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun M ↦ M (k, k) (l, l)) hCL_eq
    simp only [c₀, star_mul', star_div₀, star_one, star_pow, d, RCLike.star_def, map_natCast]
    rw [← RCLike.star_def, hs]
  let A : Matrix n n ℂ := Matrix.of (fun α i ↦ (1 / d) * ∑ k : n, C (i, α) (k, k)) - (c₀ / 2) • 1
  have hPC_entry (i j α β : n) : (P * C + C * P - P * C * P) (i, α) (j, β) =
      (A * Matrix.single i j (1 : ℂ) + Matrix.single i j (1 : ℂ) * Aᴴ) α β := by
    have hPC (x : n × n) : (P * C) (i, α) x =
        flatOmega (n := n) (i, α) * ((1 / d) * ∑ k : n, C (k, k) x) := by
      simp only [P, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, sum_prod_flatOmega_mul]; ring
    have hCP : (C * P) (i, α) (j, β) =
        flatOmega (n := n) (j, β) * ((1 / d) * ∑ k : n, C (i, α) (k, k)) := by
      have h1 : (C * P) (i, α) (j, β) =
          (1 / d) * ∑ x : n × n, C (i, α) x * (flatOmega x * flatOmega (j, β)) := by
        simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs : ∑ x : n × n, C (i, α) x * (flatOmega x * flatOmega (j, β)) =
          flatOmega (j, β) * ∑ k : n, C (i, α) (k, k) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, sum_prod_mul_flatOmega, mul_comm]
      rw [h1, hs]; ring
    have hPCP : (P * C * P) (i, α) (j, β) =
        flatOmega (n := n) (i, α) * flatOmega (n := n) (j, β) * c₀ := by
      change ∑ x : n × n, (P * C) (i, α) x * P x (j, β) = _
      simp only [hPC, P, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h2 : ∑ x : n × n, flatOmega (n := n) (i, α) * ((1 / d) * ∑ k : n, C (k, k) x) *
            (1 / d * (flatOmega x * flatOmega (n := n) (j, β))) =
          flatOmega (n := n) (i, α) * flatOmega (n := n) (j, β) * ((1 / d) * (1 / d) *
            ∑ x : n × n, (∑ k : n, C (k, k) x) * flatOmega x) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h2, sum_prod_mul_flatOmega, Finset.sum_comm]; simp only [c₀]; ring
    have hA_star : star (A β j) =
        (1 / d) * (∑ k : n, C (k, k) (j, β)) - (c₀ / 2) * flatOmega (n := n) (j, β) := by
      have hAj : A β j = (1 / d) * (∑ k : n, C (j, β) (k, k)) -
          (c₀ / 2) * (if β = j then 1 else 0) := by simp [A, Matrix.one_apply]
      rw [hAj, star_sub, star_mul', star_mul', star_div₀, star_one, star_sum, star_div₀, hc₀_conj]
      have hd_s : star d = d := by simp [d]
      have hC_s (k : n) : star (C (j, β) (k, k)) = C (k, k) (j, β) :=
        congrArg (fun M ↦ M (k, k) (j, β)) hCL_eq
      simp_rw [hd_s, hC_s]
      by_cases hbj : β = j
      · simp [flatOmega, hbj]
      · simp [flatOmega, hbj, Ne.symm hbj]
    have hA_val : A α i =
        (1 / d) * (∑ k : n, C (i, α) (k, k)) - (c₀ / 2) * (if α = i then 1 else 0) := by
      simp [A, Matrix.one_apply]
    rw [Matrix.sub_apply, Matrix.add_apply, hPC (j, β), hCP, hPCP, Matrix.add_apply,
      mul_single_one_apply, single_one_mul_apply, conjTranspose_apply, hA_star, hA_val]
    (by_cases h1 : i = α <;> by_cases h2 : j = β <;> simp [flatOmega, h1, h2, eq_comm]); ring
  have hℒ_form (ρ : Matrix n n ℂ) : ℒ ρ = A * ρ + ρ * Aᴴ + ∑ s : n × n, L s * ρ * (L s)ᴴ := by
    let Ψ : Module.End ℂ (Matrix n n ℂ) :=
      { toFun := fun X ↦ A * X + X * Aᴴ + ∑ s : n × n, L s * X * (L s)ᴴ,
        map_add' := fun _ _ ↦ by simp only [mul_add, add_mul, Finset.sum_add_distrib]; abel,
        map_smul' := fun _ _ ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply,
            Finset.smul_sum] }
    have hbasis (i j : n) : ℒ (Matrix.single i j (1 : ℂ)) = Ψ (Matrix.single i j (1 : ℂ)) := by
      ext α β
      have hdecomp : C (i, α) (j, β) =
          (Q * C * Q) (i, α) (j, β) + (P * C + C * P - P * C * P) (i, α) (j, β) := by
        have hM : C = Q * C * Q + (P * C + C * P - P * C * P) := by
          simp only [Q, sub_mul, mul_sub, one_mul, mul_one]; abel
        exact congrArg (fun M ↦ M (i, α) (j, β)) hM
      have hQCQ : (Q * C * Q) (i, α) (j, β) =
          ∑ s : n × n, (L s * Matrix.single i j (1 : ℂ) * (L s)ᴴ) α β := by
        have hR_ij : (Q * C * Q) (i, α) (j, β) = (Rᴴ * R) (i, α) (j, β) :=
          congrArg (fun M ↦ M (i, α) (j, β)) hR'
        rw [hR_ij, Matrix.mul_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        change star (R s (i, α)) * R s (j, β) =
          ∑ k : n, (L s * Matrix.single i j (1 : ℂ)) α k * ((L s)ᴴ) k β
        simp only [mul_single_one_apply, conjTranspose_apply, L, Matrix.of_apply, star_star]
        rw [Fintype.sum_eq_single j fun b hb ↦ by simp [Ne.symm hb]]; simp
      have hC_ij : C (i, α) (j, β) = ℒ (Matrix.single i j (1 : ℂ)) α β := rfl
      rw [hC_ij, hQCQ, hPC_entry] at hdecomp
      rw [hdecomp]; simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
        Matrix.sum_apply]; ring
    have hexp (X : Matrix n n ℂ) : X = ∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : ℂ) := by
      ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single a fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi],
        Fintype.sum_eq_single b fun j hj ↦ by simp [hj]]; simp
    have hlin : ℒ (∑ i : n, ∑ j : n, ρ i j • Matrix.single i j (1 : ℂ)) =
        Ψ (∑ i : n, ∑ j : n, ρ i j • Matrix.single i j (1 : ℂ)) := by
      simp only [map_sum, map_smul, hbasis]
    rwa [← hexp ρ] at hlin
  have hA_anti : A + Aᴴ = -∑ s : n × n, (L s)ᴴ * L s := by
    ext i j
    have htr := hℒ.trace_apply_eq_zero (Matrix.single j i (1 : ℂ))
    have hsum_tr (X : Matrix n n ℂ) :
        ∑ s : n × n, (L s * X * (L s)ᴴ).trace = ((∑ s : n × n, (L s)ᴴ * L s) * X).trace := by
      rw [Finset.sum_mul, trace_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [trace_mul_cycle (L s) X ((L s)ᴴ), Matrix.mul_assoc]
    rw [hℒ_form, trace_add, trace_add, trace_mul_comm _ Aᴴ, trace_sum, hsum_tr, ← trace_add,
      ← trace_add, ← add_mul, ← add_mul] at htr
    simp only [trace, diag_apply, mul_single_one_apply] at htr
    rw [Fintype.sum_eq_single i fun a ha ↦ by simp [Ne.symm ha]] at htr
    simp only [↓reduceIte, Matrix.add_apply, Matrix.neg_apply] at htr ⊢
    exact eq_neg_of_add_eq_zero_left htr
  let H : Matrix n n ℂ := (Complex.I / 2) • (A - Aᴴ)
  have hHH : H.IsHermitian := by
    ext i j; simp only [H, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      RCLike.star_def, map_div₀, Complex.conj_I, map_ofNat]; dsimp; ring
  have hA_eq : A = (-Complex.I) • H - (1 / 2 : ℂ) • ∑ s : n × n, (L s)ᴴ * L s := by
    ext a b; have hab := congrArg (fun M ↦ M a b) hA_anti
    simp only [H, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at hab ⊢
    linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hab + ((A a b - Aᴴ a b) / 2) * Complex.I_sq
  refine ⟨H, L, hHH, hL_tr, ?_⟩
  ext ρ i j; rw [hℒ_form ρ, gklsGenerator_eq_standard_form hHH L ρ, hA_eq]

/-- **Full GKLS Characterization Theorem** (traceless form). -/
theorem isQDSGenerator_iff_exists_traceless_gklsGenerator (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    IsQDSGenerator ℒ ↔ ∃ (H : Matrix n n ℂ) (L : (n × n) → Matrix n n ℂ),
      H.IsHermitian ∧ (∀ s, (L s).trace = 0) ∧ ℒ = gklsGenerator H L :=
  ⟨fun hℒ ↦ hℒ.exists_traceless_gklsGenerator,
   fun ⟨_, L, hH, _, hℒ⟩ ↦ hℒ ▸ isQDSGenerator_gklsGenerator hH L⟩

/-- **Full GKLS Characterization Theorem**. -/
theorem isQDSGenerator_iff_exists_gklsGenerator (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    IsQDSGenerator ℒ ↔ ∃ (H : Matrix n n ℂ) (L : (n × n) → Matrix n n ℂ),
      H.IsHermitian ∧ ℒ = gklsGenerator H L :=
  ⟨fun hℒ ↦ let ⟨H, L, hH, _, heq⟩ := hℒ.exists_traceless_gklsGenerator; ⟨H, L, hH, heq⟩,
   fun ⟨_, L, hH, hℒ⟩ ↦ hℒ ▸ isQDSGenerator_gklsGenerator hH L⟩

end GKLSGenerator

/-! ### Traceless invariant subspace, characteristic polynomial, and superoperator trace -/

section TracelessAndSpectrum

/-- The $\mathbb{C}$-linear subspace $\{X \in M_n(\mathbb{C}) : \mathrm{Tr}(X) = 0\}$ of traceless
matrices. -/
def tracelessSubmodule (n : Type*) [Fintype n] : Submodule ℂ (Matrix n n ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)

theorem tracelessSubmodule_def (n : Type*) [Fintype n] :
    tracelessSubmodule n = LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ) := rfl

@[simp, grind =]
theorem mem_tracelessSubmodule {n : Type*} [Fintype n] {X : Matrix n n ℂ} :
    X ∈ tracelessSubmodule n ↔ X.trace = 0 := Iff.rfl

section NonemptyDim
variable {n : Type*} [Fintype n]

/-- For nonempty $n$, $\dim_{\mathbb{C}}(\mathrm{tracelessSubmodule}\; n) = |n|^2 - 1$. -/
theorem finrank_tracelessSubmodule [Nonempty n] :
    Module.finrank ℂ (tracelessSubmodule n) = Fintype.card n ^ 2 - 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hsurj : Function.Surjective (Matrix.traceLinearMap n ℂ ℂ) := fun c ↦
    ⟨Matrix.single i₀ i₀ c, by simp⟩
  have hrange : Module.finrank ℂ (LinearMap.range (Matrix.traceLinearMap n ℂ ℂ)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have htot := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n ℂ ℂ)
  rw [hrange, Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at htot
  change 1 + Module.finrank ℂ (tracelessSubmodule n) = Fintype.card n ^ 2 at htot
  omega

/-- Restriction of a trace-annihilating superoperator $\mathcal{L}$ to `tracelessSubmodule n`. -/
def restrictTraceless (ℒ : Module.End ℂ (Matrix n n ℂ)) (hℒ : ∀ ρ, (ℒ ρ).trace = 0) :
    Module.End ℂ (tracelessSubmodule n) :=
  ℒ.restrict fun ρ _ ↦ mem_tracelessSubmodule.mpr (hℒ ρ)

theorem restrictTraceless_def (ℒ : Module.End ℂ (Matrix n n ℂ)) (hℒ : ∀ ρ, (ℒ ρ).trace = 0) :
    restrictTraceless ℒ hℒ = ℒ.restrict fun ρ _ ↦ mem_tracelessSubmodule.mpr (hℒ ρ) := rfl

@[simp, grind =]
theorem coe_restrictTraceless_apply (ℒ : Module.End ℂ (Matrix n n ℂ))
    (hℒ : ∀ ρ, (ℒ ρ).trace = 0) (X : tracelessSubmodule n) :
    (restrictTraceless ℒ hℒ X : Matrix n n ℂ) = ℒ X := rfl

/-- Any eigenmatrix corresponding to a nonzero eigenvalue of a trace-annihilating superoperator is
traceless. -/
theorem trace_eq_zero_of_eq_smul {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : ∀ ρ, (ℒ ρ).trace = 0)
    {u : Matrix n n ℂ} {μ : ℂ} (hu : ℒ u = μ • u) (hμ : μ ≠ 0) : u.trace = 0 := by
  have h0 : μ * u.trace = 0 := by
    simpa [trace_smul, smul_eq_mul] using (congrArg Matrix.trace hu).symm.trans (hℒ u)
  exact (mul_eq_zero.mp h0).resolve_left hμ

/-- **Characteristic Polynomial Factorization**: for nonempty $n$,
$\chi_{\mathcal{L}}(X) = X \cdot \chi_{\mathcal{L}|_{\mathcal{T}_n}}(X)$. -/
theorem charpoly_eq_X_mul_charpoly_restrictTraceless [Nonempty n]
    (ℒ : Module.End ℂ (Matrix n n ℂ)) (hℒ : ∀ ρ, (ℒ ρ).trace = 0) :
    ℒ.charpoly = Polynomial.X * (restrictTraceless ℒ hℒ).charpoly := by
  classical
  let d : ℂ := Fintype.card n
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let projTr : Matrix n n ℂ →ₗ[ℂ] tracelessSubmodule n :=
    { toFun := fun X ↦ ⟨X - (X.trace / d) • 1, by
        simp [trace_sub, trace_smul, trace_one, d, div_mul_cancel₀ _ hd]⟩,
      map_add' := fun X Y ↦ by
        ext i j; simp only [Submodule.coe_add, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, trace_add, smul_eq_mul]; ring,
      map_smul' := fun c X ↦ by
        ext i j; simp only [RingHom.id_apply, SetLike.val_smul, Matrix.sub_apply,
          Matrix.smul_apply, trace_smul, smul_eq_mul]; ring }
  let e : Matrix n n ℂ ≃ₗ[ℂ] ℂ × tracelessSubmodule n :=
    { toFun := fun X ↦ (X.trace / d, projTr X),
      invFun := fun p ↦ p.1 • (1 : Matrix n n ℂ) + p.2.val,
      left_inv := fun X ↦ by ext i j; simp [projTr],
      right_inv := fun ⟨c, Y, hY⟩ ↦ by
        have hY0 : Y.trace = 0 := hY
        ext <;> simp [projTr, trace_add, trace_smul, trace_one, hY0, d, mul_div_cancel_right₀ c hd],
      map_add' := fun X Y ↦ Prod.ext (by simp [add_div]) (map_add projTr X Y),
      map_smul' := fun c X ↦ Prod.ext (by simp [mul_div_assoc]) (map_smul projTr c X) }
  let b₁ : Module.Basis Unit ℂ ℂ := Module.Basis.singleton Unit ℂ
  let b₂ := Module.Free.chooseBasis ℂ (tracelessSubmodule n)
  let b := b₁.prod b₂
  let A₂₁ : Matrix (Module.Free.ChooseBasisIndex ℂ (tracelessSubmodule n)) Unit ℂ :=
    Matrix.of fun k _ ↦ b₂.repr ⟨ℒ 1, mem_tracelessSubmodule.mpr (hℒ 1)⟩ k
  have hmat : LinearMap.toMatrix b b (e.conj ℒ) = Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 A₂₁
      (LinearMap.toMatrix b₂ b₂ (restrictTraceless ℒ hℒ)) := by
    ext r s
    cases r with
    | inl u =>
      cases u; cases s with
      | inl v => cases v; simp [LinearMap.toMatrix_apply, b, b₁, e, hℒ]
      | inr j => simp [LinearMap.toMatrix_apply, b, b₁, e, hℒ]
    | inr i =>
      cases s with
      | inl v => cases v; simp [LinearMap.toMatrix_apply, b, b₁, A₂₁, e, projTr, hℒ]
      | inr j =>
        have heval : (e.conj ℒ) (b (Sum.inr j)) = (0, restrictTraceless ℒ hℒ (b₂ j)) := by
          have hb_inr : b (Sum.inr j) = (0, b₂ j) := by simp [b]
          have hsymm : e.symm (0, b₂ j) = (b₂ j : Matrix n n ℂ) := by simp [e]
          rw [hb_inr, LinearEquiv.conj_apply]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm]
          refine Prod.ext (by simp [e, hℒ]) (Subtype.ext ?_)
          simp [e, projTr, hℒ]
        rw [LinearMap.toMatrix_apply, heval, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
        simp [b]
  have hchar0 : (0 : Matrix Unit Unit ℂ).charpoly = Polynomial.X := by simp
  rw [← e.charpoly_conj ℒ, ← LinearMap.charpoly_toMatrix (e.conj ℒ) b, hmat,
    Matrix.charpoly_fromBlocks_zero₁₂, hchar0, LinearMap.charpoly_toMatrix]

/-- Zero is a characteristic root of any trace-annihilating superoperator for nonempty $n$. -/
theorem zero_mem_roots_charpoly [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : ∀ ρ, (ℒ ρ).trace = 0) : (0 : ℂ) ∈ ℒ.charpoly.roots := by
  rw [charpoly_eq_X_mul_charpoly_restrictTraceless ℒ hℒ,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (LinearMap.charpoly_monic _).ne_zero),
    Polynomial.roots_X]; simp

/-- Erasing one copy of $0$ from `ℒ.charpoly.roots` yields the roots of `restrictTraceless`. -/
theorem roots_charpoly_erase_zero [Nonempty n] (ℒ : Module.End ℂ (Matrix n n ℂ))
    (hℒ : ∀ ρ, (ℒ ρ).trace = 0) :
    ℒ.charpoly.roots.erase 0 = (restrictTraceless ℒ hℒ).charpoly.roots := by
  rw [charpoly_eq_X_mul_charpoly_restrictTraceless ℒ hℒ,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (LinearMap.charpoly_monic _).ne_zero),
    Polynomial.roots_X, Multiset.singleton_add, Multiset.erase_cons_head]

/-- For nonempty $n$, `ℒ.charpoly.roots.erase 0` has cardinality $|n|^2 - 1$. -/
theorem card_roots_charpoly_erase_zero [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : ∀ ρ, (ℒ ρ).trace = 0) : (ℒ.charpoly.roots.erase 0).card = Fintype.card n ^ 2 - 1 := by
  rw [roots_charpoly_erase_zero ℒ hℒ,
    ← (IsAlgClosed.splits (restrictTraceless ℒ hℒ).charpoly).natDegree_eq_card_roots,
    LinearMap.charpoly_natDegree, finrank_tracelessSubmodule]

open scoped Matrix.Norms.Frobenius in
/-- **Unit Traceless Eigenmatrix Existence**: every reduced characteristic root
$\mu \in \mathrm{roots}(\chi_{\mathcal{L}}) \setminus \{0\}$ admits $u \in M_n(\mathbb{C})$ with
$\|u\|_F = 1$, $\mathrm{Tr}(u) = 0$, and $\mathcal{L}(u) = \mu u$. -/
theorem exists_norm_eq_one_trace_eq_zero_of_mem_roots_erase_zero [Nonempty n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : ∀ ρ, (ℒ ρ).trace = 0) {μ : ℂ}
    (hμ : μ ∈ ℒ.charpoly.roots.erase 0) :
    ∃ u : Matrix n n ℂ, ‖u‖ = 1 ∧ u.trace = 0 ∧ ℒ u = μ • u := by
  rw [roots_charpoly_erase_zero ℒ hℒ] at hμ
  have hroot := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hμ
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr hroot).exists_hasEigenvector
  have hvnorm : 0 < ‖(v : Matrix n n ℂ)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv.2)
  have hℒv : ℒ v = μ • (v : Matrix n n ℂ) := by simpa using congrArg Subtype.val hv.apply_eq_smul
  refine ⟨((‖(v : Matrix n n ℂ)‖ : ℂ)⁻¹) • (v : Matrix n n ℂ), ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvnorm.le,
      inv_mul_cancel₀ hvnorm.ne']
  · simp [trace_smul, mem_tracelessSubmodule.mp v.property]
  · rw [map_smul, hℒv, smul_comm]

/-- Zero is a characteristic root of every QDS generator on a nonempty finite index type. -/
theorem IsQDSGenerator.zero_mem_roots_charpoly [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) : (0 : ℂ) ∈ ℒ.charpoly.roots :=
  Matrix.zero_mem_roots_charpoly hℒ.trace_apply_eq_zero

/-- Erasing one copy of `0` from the characteristic roots of a QDS generator leaves `|n|^2 - 1`
roots. -/
theorem IsQDSGenerator.card_roots_charpoly_erase_zero [Nonempty n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) :
    (ℒ.charpoly.roots.erase 0).card = Fintype.card n ^ 2 - 1 :=
  Matrix.card_roots_charpoly_erase_zero hℒ.trace_apply_eq_zero

open scoped Matrix.Norms.Frobenius in
/-- Every reduced characteristic root of a QDS generator admits a unit traceless eigenmatrix and
has nonpositive real part. -/
theorem IsQDSGenerator.exists_norm_eq_one_trace_eq_zero_of_mem_roots_erase_zero [Nonempty n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) {μ : ℂ}
    (hμ : μ ∈ ℒ.charpoly.roots.erase 0) :
    (∃ u : Matrix n n ℂ, ‖u‖ = 1 ∧ u.trace = 0 ∧ ℒ u = μ • u) ∧ μ.re ≤ 0 := by
  obtain ⟨u, hunorm, hutr, hu⟩ :=
    Matrix.exists_norm_eq_one_trace_eq_zero_of_mem_roots_erase_zero hℒ.trace_apply_eq_zero hμ
  have hu0 : u ≠ 0 := by rintro rfl; rw [norm_zero] at hunorm; norm_num at hunorm
  exact ⟨⟨u, hunorm, hutr, hu⟩, hℒ.re_eigenvalue_nonpos hu hu0⟩

private lemma trace_end_eq_sum [DecidableEq n] (Φ : Module.End ℂ (Matrix n n ℂ)) :
    LinearMap.trace ℂ (Matrix n n ℂ) Φ = ∑ i : n, ∑ j : n, Φ (Matrix.single i j 1) i j := by
  let b := Matrix.stdBasis ℂ n n
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  have hval := congrArg (fun Z ↦ Z i j) (b.sum_repr (Φ (Matrix.single i j 1)))
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, b,
    Matrix.stdBasis_eq_single, Matrix.single_apply, smul_eq_mul] at hval
  rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha],
    Fintype.sum_eq_single j fun c hc ↦ by simp [hc]] at hval
  simpa using hval

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- **Superoperator Trace Formula**:
$\mathrm{Tr}(\mathcal{L}_{H,L}) =
\sum_{k \in \iota} \bigl(|\mathrm{Tr}(L_k)|^2 - |n|\,\|L_k\|_F^2\bigr)$. -/
theorem trace_gklsGenerator {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    LinearMap.trace ℂ (Matrix n n ℂ) (gklsGenerator H L) =
      ∑ k : ι, (((‖(L k).trace‖ ^ 2 : ℝ) : ℂ) - (Fintype.card n : ℂ) * ((‖L k‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  rw [trace_end_eq_sum]
  have hsand (A : Matrix n n ℂ) (i j : n) :
      (A * Matrix.single i j (1 : ℂ) * Aᴴ) i j = A i i * star (A j j) := by
    change (∑ k : n, (A * Matrix.single i j (1 : ℂ)) i k * (Aᴴ) k j) = _
    simp only [mul_single_one_apply, conjTranspose_apply]
    rw [Fintype.sum_eq_single j fun b hb ↦ by simp [Ne.symm hb]]; simp
  have hentry (i j : n) : gklsGenerator H L (Matrix.single i j (1 : ℂ)) i j =
      (-Complex.I) * (H i i - H j j) + ∑ k : ι,
        (L k i i * star (L k j j) - (1 / 2 : ℂ) * (((L k)ᴴ * L k) i i + ((L k)ᴴ * L k) j j)) := by
    simp only [gklsGenerator_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.mul_assoc (Matrix.single i j (1 : ℂ)), mul_single_one_apply,
      single_one_mul_apply, ↓reduceIte, hsand, smul_eq_mul]
  simp_rw [hentry]
  have hcomm_zero : ∑ i : n, ∑ j : n, (-Complex.I) * (H i i - H j j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ (-Complex.I) * H j j)]; exact sub_self _
  simp_rw [Finset.sum_add_distrib, hcomm_zero, zero_add]
  have hswap : (∑ i : n, ∑ j : n, ∑ k : ι,
        (L k i i * star (L k j j) - (1 / 2 : ℂ) * (((L k)ᴴ * L k) i i + ((L k)ᴴ * L k) j j))) =
      ∑ k : ι, ∑ i : n, ∑ j : n,
        (L k i i * star (L k j j) - (1 / 2 : ℂ) * (((L k)ᴴ * L k) i i + ((L k)ᴴ * L k) j j)) := by
    have hinner (i : n) : (∑ j : n, ∑ k : ι,
          (L k i i * star (L k j j) - (1 / 2 : ℂ) * (((L k)ᴴ * L k) i i + ((L k)ᴴ * L k) j j))) =
        ∑ k : ι, ∑ j : n,
          (L k i i * star (L k j j) - (1 / 2 : ℂ) * (((L k)ᴴ * L k) i i + ((L k)ᴴ * L k) j j)) :=
      Finset.sum_comm
    simp_rw [hinner]; exact Finset.sum_comm
  rw [hswap]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have h1 : (∑ i : n, L k i i) * ∑ j : n, star (L k j j) = ((‖(L k).trace‖ ^ 2 : ℝ) : ℂ) := by
    have htr_conj : ∑ j : n, star (L k j j) = star ((L k).trace) := by
      simp [Matrix.trace, star_sum]
    rw [htr_conj]
    change (L k).trace * star ((L k).trace) = ((‖(L k).trace‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have h2 : ∑ i : n, ((L k)ᴴ * L k) i i = ((‖L k‖ ^ 2 : ℝ) : ℂ) := by
    change ((L k)ᴴ * L k).trace = _
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring

open scoped Matrix.Norms.Frobenius in
/-- For traceless jump operators,
$\mathrm{Tr}(\mathcal{L}_{H,L}) = -|n| \sum_{k \in \iota} \|L_k\|_F^2$. -/
theorem trace_gklsGenerator_of_trace_eq_zero {ι : Type*} [Fintype ι] (H : Matrix n n ℂ)
    {L : ι → Matrix n n ℂ} (hL : ∀ k, (L k).trace = 0) :
    LinearMap.trace ℂ (Matrix n n ℂ) (gklsGenerator H L) =
      -((Fintype.card n : ℂ) * ∑ k : ι, ((‖L k‖ ^ 2 : ℝ) : ℂ)) := by
  rw [trace_gklsGenerator]; simp [hL, Finset.mul_sum]

open scoped Matrix.Norms.Frobenius in
/-- Sum of negated real parts of reduced characteristic roots for traceless jump operators:
$\sum_{\mu \in \mathrm{roots}(\chi_{\mathcal{L}}) \setminus \{0\}} (-\mathrm{Re}\,\mu) =
|n| \sum_{k \in \iota} \|L_k\|_F^2$. -/
theorem sum_neg_re_roots_erase_zero_gklsGenerator [Nonempty n] {ι : Type*} [Fintype ι]
    (H : Matrix n n ℂ) {L : ι → Matrix n n ℂ} (hL : ∀ k, (L k).trace = 0) :
    (((gklsGenerator H L).charpoly.roots.erase 0).map (fun μ ↦ -μ.re)).sum =
      (Fintype.card n : ℝ) * ∑ k : ι, ‖L k‖ ^ 2 := by
  let ℒ := gklsGenerator H L
  have htr_roots := Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits ℒ.charpoly)
  have hcons : ℒ.charpoly.roots = 0 ::ₘ ℒ.charpoly.roots.erase 0 :=
    (Multiset.cons_erase (zero_mem_roots_charpoly (trace_gklsGenerator_apply H L))).symm
  have hsum_eq : (ℒ.charpoly.roots.erase 0).sum = LinearMap.trace ℂ (Matrix n n ℂ) ℒ := by
    rw [htr_roots]; nth_rw 2 [hcons]; rw [Multiset.sum_cons, zero_add]
  have hmap_re : ((ℒ.charpoly.roots.erase 0).map (fun μ : ℂ ↦ -μ.re)).sum =
      -((ℒ.charpoly.roots.erase 0).sum).re := by
    have hlin : (fun μ : ℂ ↦ -μ.re) = ((-Complex.reAddGroupHom) : ℂ →+ ℝ) := rfl
    rw [hlin, ← AddMonoidHom.map_multiset_sum]; rfl
  rw [hmap_re, hsum_eq, trace_gklsGenerator_of_trace_eq_zero H hL]
  simp only [Complex.neg_re, neg_neg, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.re_sum, Complex.ofReal_re]

end NonemptyDim
end TracelessAndSpectrum

/-! ### Concrete $2 \times 2$ qubit jump generator and non-QDS counterexample -/

section QubitWitnesses

/-- Single qubit amplitude-damping jump operator $E_{0,1} \in M_2(\mathbb{C})$. -/
def qubitJumpOp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

theorem qubitJumpOp_def : qubitJumpOp = Matrix.single 0 1 1 := rfl

@[simp]
theorem trace_qubitJumpOp : qubitJumpOp.trace = 0 := by simp [qubitJumpOp_def, Matrix.trace]

open scoped Matrix.Norms.Frobenius in
@[simp] theorem norm_qubitJumpOp : ‖qubitJumpOp‖ = 1 := by
  have hsq : ‖qubitJumpOp‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, qubitJumpOp_def, Matrix.single_apply]; norm_num
  nlinarith [norm_nonneg qubitJumpOp]

/-- Purely dissipative qubit jump GKLS generator on $M_2(\mathbb{C})$ with $L = E_{0,1}$. -/
def qubitJumpGenerator : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  gklsGenerator 0 (fun _ : Unit ↦ qubitJumpOp)

theorem qubitJumpGenerator_def :
    qubitJumpGenerator = gklsGenerator 0 (fun _ : Unit ↦ qubitJumpOp) := rfl

/-- `qubitJumpGenerator` is a quantum dynamical semigroup generator. -/
theorem isQDSGenerator_qubitJumpGenerator : IsQDSGenerator qubitJumpGenerator :=
  isQDSGenerator_gklsGenerator isHermitian_zero _

open scoped Matrix.Norms.Frobenius in
@[simp] theorem trace_qubitJumpGenerator :
    LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) ℂ) qubitJumpGenerator = -2 := by
  rw [qubitJumpGenerator_def, trace_gklsGenerator_of_trace_eq_zero 0 (fun _ ↦ trace_qubitJumpOp)]
  simp [norm_qubitJumpOp]

/-- Explicit traceless eigenmatrix $E_{1,1} - E_{0,0}$ of `qubitJumpGenerator` with $\mu = -1$. -/
theorem qubitJumpGenerator_eigenmatrix :
    qubitJumpGenerator (Matrix.single 1 1 1 - Matrix.single 0 0 1) =
      (-1 : ℂ) • (Matrix.single 1 1 1 - Matrix.single 0 0 1) := by
  ext i j; (fin_cases i <;> fin_cases j <;>
    simp [qubitJumpGenerator_def, gklsGenerator_apply, qubitJumpOp_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply]); norm_num

/-- `-qubitJumpGenerator` annihilates matrix trace. -/
theorem trace_neg_qubitJumpGenerator_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ((-qubitJumpGenerator) ρ).trace = 0 := by
  rw [LinearMap.neg_apply, trace_neg, qubitJumpGenerator_def, trace_gklsGenerator_apply, neg_zero]

/-- `-qubitJumpGenerator` commutes with conjugate transpose. -/
theorem neg_qubitJumpGenerator_conjTranspose (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (-qubitJumpGenerator) (ρᴴ) = ((-qubitJumpGenerator) ρ)ᴴ := by
  simp [qubitJumpGenerator_def, gklsGenerator_conjTranspose isHermitian_zero]

/-- **Sharpness Counterexample**: `-qubitJumpGenerator` is trace-annihilating and
involution-preserving on $M_2(\mathbb{C})$, yet fails to be a QDS generator. -/
theorem not_isQDSGenerator_neg_qubitJumpGenerator : ¬ IsQDSGenerator (-qubitJumpGenerator) := by
  intro hneg
  let u : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1 - Matrix.single 0 0 1
  have hu0 : u ≠ 0 := fun h ↦ by have h11 := congrArg (fun M ↦ M 1 1) h; simp [u] at h11
  have heig : (-qubitJumpGenerator) u = (1 : ℂ) • u := by simp [u, qubitJumpGenerator_eigenmatrix]
  have hre := hneg.re_eigenvalue_nonpos heig hu0; norm_num at hre

end QubitWitnesses
end Matrix
