module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time Quantum Walks, Perfect State Transfer, and Pretty Good State Transfer

This module develops continuous-time quantum walks, perfect state transfer (PST), vertex and graph
periodicity, Godsil's eigenvalue-ratio condition, strong cospectrality, and pretty good state
transfer (PGST) on finite simple graphs `G : SimpleGraph V`.

The transition matrix `G.quantumWalk t := NormedSpace.exp ((Complex.I * (t : ℂ)) • G.adjMatrix ℂ)`
is symmetric and unitary and admits the spectral decomposition
`G.quantumWalk t = ∑ θ ∈ G.spectrumMultiset.toFinset, exp (i t θ) • (G.spectralProj θ).map ℝ→ℂ`.
From this we establish Godsil's rationality criterion for periodicity and PST, the necessity of
strong cospectrality, equal vertex degrees, and automorphism-fixing for PGST, and the bipartite
phase restriction (`±1` within a color class, `±i` across color classes) with respect to canonical
`SimpleGraph.Coloring Bool` colorings.

## Main declarations

- **Quantum walk & spectral decomposition**: `SimpleGraph.quantumWalk`,
  `SimpleGraph.quantumWalk_zero`, `SimpleGraph.quantumWalk_add`,
  `SimpleGraph.quantumWalk_transpose`, `SimpleGraph.quantumWalk_conjTranspose`,
  `SimpleGraph.quantumWalk_mul_conjTranspose`, `SimpleGraph.sum_norm_sq_quantumWalk_eq_one`,
  `SimpleGraph.norm_quantumWalk_apply_le_one`, `SimpleGraph.quantumWalk_eq_sum_spectralProj`,
  `SimpleGraph.quantumWalk_apply_eq_sum_spectralProj`,
  `SimpleGraph.quantumWalk_apply_eq_sum_eigenvalueSupport`,
  `SimpleGraph.spectralProj_map_mul_quantumWalk`, `SimpleGraph.Iso.quantumWalk_apply`,
  `SimpleGraph.quantumWalk_continuous`, `SimpleGraph.quantumWalk_mulVec_single_eq_smul_iff`,
  `SimpleGraph.Coloring.star_quantumWalk_apply`,
  `SimpleGraph.Coloring.quantumWalk_apply_im_eq_zero`,
  `SimpleGraph.Coloring.quantumWalk_apply_re_eq_zero`.
- **PST, periodicity & Godsil's ratio theorem**: `SimpleGraph.HasPerfectStateTransferAt`,
  `SimpleGraph.hasPerfectStateTransferAt_iff_norm_eq_one`, `SimpleGraph.HasPerfectStateTransfer`,
  `SimpleGraph.IsPeriodicAt`, `SimpleGraph.isPeriodicAt_iff_norm_eq_one`,
  `SimpleGraph.IsPeriodicGraph`, `SimpleGraph.HasPerfectStateTransferAt.isPeriodicAt_two_mul`,
  `SimpleGraph.IsPeriodicAt.exp_sub_eq_one`, `SimpleGraph.IsPeriodicAt.ratio_mem_range_ratCast`,
  `SimpleGraph.HasPerfectStateTransfer.ratio_mem_range_ratCast`.
- **Strong cospectrality & PGST**: `SimpleGraph.AreStronglyCospectral`,
  `SimpleGraph.AreStronglyCospectral.eigenvalueSupport_eq`,
  `SimpleGraph.AreStronglyCospectral.degree_eq`, `SimpleGraph.HasPGSTWith`,
  `SimpleGraph.hasPGSTWith_iff_tendsto_mulVec`, `SimpleGraph.HasPGSTWithin`,
  `SimpleGraph.HasPrettyGoodStateTransfer`,
  `SimpleGraph.hasPrettyGoodStateTransfer_iff_forall_lt_norm`,
  `SimpleGraph.hasPrettyGoodStateTransfer_iff_exists_phase_forall`,
  `SimpleGraph.HasPGSTWith.tendsto_exp_mul_spectralProj`,
  `SimpleGraph.HasPrettyGoodStateTransfer.areStronglyCospectral`,
  `SimpleGraph.HasPrettyGoodStateTransfer.degree_eq`,
  `SimpleGraph.HasPrettyGoodStateTransfer.aut_eq_of_eq`,
  `SimpleGraph.Coloring.hasPGSTWith_phase_eq_one_or_neg_one`,
  `SimpleGraph.Coloring.hasPGSTWith_phase_eq_I_or_neg_I`.
- **Concrete witnesses**: `SimpleGraph.hasPerfectStateTransferAt_pathGraph_two`,
  `SimpleGraph.isPeriodicAt_pathGraph_two`, `SimpleGraph.isPeriodicGraph_pathGraph_two`,
  `SimpleGraph.not_isPeriodicAt_pathGraph_two_half_pi`,
  `SimpleGraph.not_areStronglyCospectral_pathGraph_three_zero_one`,
  `SimpleGraph.not_hasPrettyGoodStateTransfer_pathGraph_three_zero_one`.

## References

* Milan Bašić, Aleksandar Ilić, Aleksandar Stamenković, *Maximal diameter of integral circulant
  graphs*, arXiv:2307.09081 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Topology

namespace SimpleGraph

private lemma complex_eq_one_or_neg_one {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have hsq : z.re ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq, hnorm, one_pow] at h; exact h
  exact (sq_eq_one_iff.mp hsq).imp (fun h ↦ Complex.ext h him)
    fun h ↦ Complex.ext (by simpa using h) (by simpa using him)

private lemma complex_eq_I_or_neg_I {z : ℂ} (hnorm : ‖z‖ = 1) (hre : z.re = 0) :
    z = Complex.I ∨ z = -Complex.I := by
  have hsq : z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hre, mul_zero, zero_add, ← sq, hnorm, one_pow] at h; exact h
  exact (sq_eq_one_iff.mp hsq).imp (fun h ↦ Complex.ext hre h)
    fun h ↦ Complex.ext (by simpa using hre) (by simpa using h)

/-! ### 1. Continuous-Time Quantum Walk and Spectral Decomposition -/

section QuantumWalk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The continuous-time quantum walk transition matrix `U(t) = exp(i t A)` of `G` at time `t`. -/
noncomputable def quantumWalk (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • G.adjMatrix ℂ)

/-- Definitional expansion of `SimpleGraph.quantumWalk`. -/
theorem quantumWalk_def (t : ℝ) :
    G.quantumWalk t = NormedSpace.exp ((Complex.I * (t : ℂ)) • G.adjMatrix ℂ) := by rfl

/-- At time `0`, `G.quantumWalk 0 = 1`. -/
@[simp, grind =]
theorem quantumWalk_zero : G.quantumWalk 0 = 1 := by
  simp [quantumWalk_def, NormedSpace.exp_zero]

/-- One-parameter group law: `U(s + t) = U(s) * U(t)`. -/
theorem quantumWalk_add (s t : ℝ) :
    G.quantumWalk (s + t) = G.quantumWalk s * G.quantumWalk t := by
  rw [quantumWalk_def, quantumWalk_def, quantumWalk_def, ← Matrix.exp_add_of_commute]
  · congr 1; push_cast; rw [mul_add, add_smul]
  · exact ((Commute.refl (G.adjMatrix ℂ)).smul_left _).smul_right _

/-- Symmetry of the transition matrix: `(G.quantumWalk t)ᵀ = G.quantumWalk t`. -/
@[simp, grind =]
theorem quantumWalk_transpose (t : ℝ) : (G.quantumWalk t)ᵀ = G.quantumWalk t := by
  rw [quantumWalk_def, ← Matrix.exp_transpose, Matrix.transpose_smul, transpose_adjMatrix]

/-- Entrywise symmetry: `U(t)_{u, v} = U(t)_{v, u}`. -/
theorem quantumWalk_apply_comm (t : ℝ) (u v : V) :
    G.quantumWalk t u v = G.quantumWalk t v u := by
  simpa using congrArg (fun M : Matrix V V ℂ ↦ M v u) (G.quantumWalk_transpose t)

/-- Conjugate transpose time reversal: `(G.quantumWalk t)ᴴ = G.quantumWalk (-t)`. -/
@[simp, grind =]
theorem quantumWalk_conjTranspose (t : ℝ) : (G.quantumWalk t)ᴴ = G.quantumWalk (-t) := by
  rw [quantumWalk_def, quantumWalk_def, ← Matrix.exp_conjTranspose]
  congr 1; ext u v
  by_cases hadj : G.Adj u v
  · simp [Matrix.conjTranspose_apply, adjMatrix_apply, hadj, hadj.symm]
  · have hvu : ¬ G.Adj v u := fun h ↦ hadj h.symm
    simp [Matrix.conjTranspose_apply, adjMatrix_apply, hadj, hvu]

/-- Right unitarity: `U(t) * U(t)ᴴ = 1`. -/
theorem quantumWalk_mul_conjTranspose (t : ℝ) : G.quantumWalk t * (G.quantumWalk t)ᴴ = 1 := by
  rw [G.quantumWalk_conjTranspose, ← G.quantumWalk_add, add_neg_cancel, G.quantumWalk_zero]

/-- Left unitarity: `U(t)ᴴ * U(t) = 1`. -/
theorem quantumWalk_conjTranspose_mul (t : ℝ) : (G.quantumWalk t)ᴴ * G.quantumWalk t = 1 := by
  rw [G.quantumWalk_conjTranspose, ← G.quantumWalk_add, neg_add_cancel, G.quantumWalk_zero]

/-- Probability conservation: `∑ v, ‖G.quantumWalk t u v‖ ^ 2 = 1`. -/
theorem sum_norm_sq_quantumWalk_eq_one (t : ℝ) (u : V) :
    ∑ v : V, ‖G.quantumWalk t u v‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix V V ℂ ↦ (M u u).re) (G.quantumWalk_mul_conjTranspose t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Every entry of `G.quantumWalk t` has modulus at most `1`. -/
theorem norm_quantumWalk_apply_le_one (t : ℝ) (u v : V) : ‖G.quantumWalk t u v‖ ≤ 1 := by
  have hsq : ‖G.quantumWalk t u v‖ ^ 2 ≤ 1 := by
    rw [← G.sum_norm_sq_quantumWalk_eq_one t u]
    exact Finset.single_le_sum (f := fun w ↦ ‖G.quantumWalk t u w‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
  nlinarith [norm_nonneg (G.quantumWalk t u v)]

private lemma adjMatrix_complex_pow_eq_map (k : ℕ) :
    (G.adjMatrix ℂ) ^ k = ((G.adjMatrix ℝ) ^ k).map Complex.ofRealHom := by
  have h1 : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofRealHom := by
    ext u v; simp [adjMatrix_apply]
  induction k with
  | zero => ext u v; by_cases h : u = v <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih, h1, ← Matrix.map_mul]

/-- **Spectral decomposition of the continuous-time quantum walk**:
`G.quantumWalk t = ∑ θ ∈ G.spectrumMultiset.toFinset, exp (i t θ) • (E_θ).map ℝ→ℂ`. -/
theorem quantumWalk_eq_sum_spectralProj (t : ℝ) :
    G.quantumWalk t =
      ∑ θ ∈ G.spectrumMultiset.toFinset,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
          (G.spectralProj θ).map Complex.ofRealHom := by
  rw [quantumWalk_def, NormedSpace.exp_eq_tsum_rat]
  have hterm (k : ℕ) :
      (k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • G.adjMatrix ℂ) ^ k =
        ∑ θ ∈ G.spectrumMultiset.toFinset,
          ((k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * (θ : ℂ)) ^ k) •
            (G.spectralProj θ).map Complex.ofRealHom := by
    rw [smul_pow, G.adjMatrix_complex_pow_eq_map,
      ← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow k, ← spectrumMultiset_def]
    ext u v
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, smul_eq_mul, Finset.mul_sum,
      Rat.smul_def, mul_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  refine (hasSum_sum fun θ _ ↦ ?_).tsum_eq
  have hexp : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * (θ : ℂ)) ^ k)
      (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (Complex.I * (t : ℂ) * (θ : ℂ))
  exact hexp.smul_const ((G.spectralProj θ).map Complex.ofRealHom)

/-- Entrywise spectral decomposition of `G.quantumWalk t` over `G.spectrumMultiset.toFinset`. -/
theorem quantumWalk_apply_eq_sum_spectralProj (t : ℝ) (u v : V) :
    G.quantumWalk t u v =
      ∑ θ ∈ G.spectrumMultiset.toFinset,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * (G.spectralProj θ u v : ℂ) := by
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    smul_eq_mul] using congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_eq_sum_spectralProj t)

/-- Support-restricted entrywise spectral decomposition over `G.eigenvalueSupport u`. -/
theorem quantumWalk_apply_eq_sum_eigenvalueSupport (t : ℝ) (u v : V) :
    G.quantumWalk t u v =
      ∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * (G.spectralProj θ u v : ℂ) := by
  rw [G.quantumWalk_apply_eq_sum_spectralProj, spectrumMultiset_def]
  symm
  refine Finset.sum_subset (G.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦ ?_
  rw [G.spectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left hnot v]; simp

/-- Left multiplication of `G.quantumWalk t` by `E_θ` scales `E_θ` by `exp (i t θ)`. -/
theorem spectralProj_map_mul_quantumWalk (θ t : ℝ) :
    (G.spectralProj θ).map Complex.ofRealHom * G.quantumWalk t =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
        (G.spectralProj θ).map Complex.ofRealHom := by
  rw [G.quantumWalk_eq_sum_spectralProj, Matrix.mul_sum]
  by_cases hθ : θ ∈ G.spectrumMultiset.toFinset
  · rw [Finset.sum_eq_single θ]
    · rw [Matrix.mul_smul, ← Matrix.map_mul, G.spectralProj_mul_self]
    · intro μ _ hne
      rw [Matrix.mul_smul, ← Matrix.map_mul, G.spectralProj_mul_spectralProj_of_ne hne.symm,
        Matrix.map_zero _ (map_zero Complex.ofRealHom), smul_zero]
    · intro hnot; exact absurd hθ hnot
  · rw [spectrumMultiset_def] at hθ; simp [G.spectralProj_eq_zero_of_notMem hθ]

/-- Every entry `t ↦ G.quantumWalk t u v` is continuous in `t : ℝ`. -/
theorem quantumWalk_continuous (u v : V) : Continuous (fun t : ℝ ↦ G.quantumWalk t u v) := by
  simp_rw [G.quantumWalk_apply_eq_sum_spectralProj]; fun_prop

/-- Unitary column criterion: `U(t) e_u = γ e_v` iff `U(t)_{u, v} = γ` and `‖γ‖ = 1`. -/
theorem quantumWalk_mulVec_single_eq_smul_iff (t : ℝ) (u v : V) (γ : ℂ) :
    G.quantumWalk t *ᵥ Pi.single u 1 = γ • Pi.single v 1 ↔
      G.quantumWalk t u v = γ ∧ ‖γ‖ = 1 := by
  constructor
  · intro h
    have huv : G.quantumWalk t u v = γ := by
      simpa [G.quantumWalk_apply_comm t v u] using congrFun h v
    refine ⟨huv, ?_⟩
    have hsum := G.sum_norm_sq_quantumWalk_eq_one t u
    have hcoord (w : V) : G.quantumWalk t u w = (γ • Pi.single v (1 : ℂ)) w := by
      rw [G.quantumWalk_apply_comm t u w]; simpa using congrFun h w
    simp_rw [hcoord] at hsum
    have hnorm_sq : ‖γ‖ ^ 2 = 1 := by
      rw [← hsum, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    nlinarith [norm_nonneg γ]
  · rintro ⟨huv, hγ⟩; funext w
    rw [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm t w u]
    by_cases hw : w = v
    · subst hw; simp [huv]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hw, smul_zero]
      have hsplit := Finset.add_sum_erase Finset.univ (fun x ↦ ‖G.quantumWalk t u x‖ ^ 2)
        (Finset.mem_univ v)
      rw [G.sum_norm_sq_quantumWalk_eq_one, huv, hγ, one_pow] at hsplit
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (by linarith : ∑ x ∈ Finset.univ.erase v, ‖G.quantumWalk t u x‖ ^ 2 = 0) w
        (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

end QuantumWalk

section QuantumWalkSymmetries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph isomorphisms preserve entries of `quantumWalk`. -/
@[simp, grind =]
theorem Iso.quantumWalk_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (t : ℝ) (u v : V) : H.quantumWalk t (e u) (e v) = G.quantumWalk t u v := by
  rw [H.quantumWalk_apply_eq_sum_spectralProj, G.quantumWalk_apply_eq_sum_spectralProj,
    e.spectrumMultiset_eq]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [e.spectralProj_apply]

/-- **Bipartite conjugation parity**: for `c : G.Coloring Bool`, conjugation fixes `U(t)_{u, v}`
when `c u = c v` and negates it when `c u ≠ c v`. -/
theorem Coloring.star_quantumWalk_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (t : ℝ) (u v : V) :
    star (G.quantumWalk t u v) = (if c u = c v then 1 else -1) * G.quantumWalk t u v := by
  have hcol : G.Colorable 2 := by simpa using c.colorable
  rw [G.quantumWalk_apply_eq_sum_spectralProj, star_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun θ _ ↦ -θ)
    (fun θ hθ ↦ by
      rw [Multiset.mem_toFinset] at hθ ⊢; exact (hcol.neg_mem_spectrumMultiset_iff θ).mpr hθ)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun θ hθ ↦ ⟨-θ, by
      rw [Multiset.mem_toFinset] at hθ ⊢; exact (hcol.neg_mem_spectrumMultiset_iff θ).mpr hθ,
      neg_neg θ⟩)
    (fun θ _ ↦ ?_)
  have hstar_exp : star (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * (t : ℂ) * ((-θ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_assoc]
  rw [star_mul', hstar_exp, Complex.star_def, Complex.conj_ofReal, c.spectralProj_neg_apply θ u v]
  split_ifs <;> simp [mul_left_comm, mul_comm]

/-- In a `Bool`-colored graph, `U(t)_{u, v}` is real whenever `c u = c v`. -/
theorem Coloring.quantumWalk_apply_im_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (t : ℝ) {u v : V} (h : c u = c v) : (G.quantumWalk t u v).im = 0 := by
  have hstar := c.star_quantumWalk_apply t u v
  simp only [h, ↓reduceIte, one_mul, Complex.star_def] at hstar
  have him := congrArg Complex.im hstar; simp only [Complex.conj_im] at him; linarith

/-- In a `Bool`-colored graph, `U(t)_{u, v}` is purely imaginary whenever `c u ≠ c v`. -/
theorem Coloring.quantumWalk_apply_re_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (t : ℝ) {u v : V} (h : c u ≠ c v) : (G.quantumWalk t u v).re = 0 := by
  have hstar := c.star_quantumWalk_apply t u v
  simp only [h, ↓reduceIte, neg_one_mul, Complex.star_def] at hstar
  have hre := congrArg Complex.re hstar
  simp only [Complex.conj_re, Complex.neg_re] at hre; linarith

end QuantumWalkSymmetries

/-! ### 2. Perfect State Transfer, Periodicity, and Godsil's Ratio Condition -/

section PSTAndPeriodicity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` exhibits **perfect state transfer (PST)** from `u` to `v` at `τ > 0` if `u ≠ v` and
`U(τ) e_u = γ • e_v` for some unit phase `γ : ℂ`. -/
def HasPerfectStateTransferAt (u v : V) (τ : ℝ) : Prop :=
  u ≠ v ∧ 0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single v 1

theorem hasPerfectStateTransferAt_def (u v : V) (τ : ℝ) :
    G.HasPerfectStateTransferAt u v τ ↔
      u ≠ v ∧ 0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single v 1 :=
  by rfl

/-- Entrywise modulus criterion for PST at time `τ`: `u ≠ v ∧ 0 < τ ∧ ‖U(τ)_{u, v}‖ = 1`. -/
theorem hasPerfectStateTransferAt_iff_norm_eq_one (u v : V) (τ : ℝ) :
    G.HasPerfectStateTransferAt u v τ ↔ u ≠ v ∧ 0 < τ ∧ ‖G.quantumWalk τ u v‖ = 1 := by
  rw [hasPerfectStateTransferAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun hnorm ↦ ?_⟩
  · rintro ⟨γ, hγ, hmul⟩; rw [((G.quantumWalk_mulVec_single_eq_smul_iff τ u v γ).mp hmul).1, hγ]
  · exact ⟨G.quantumWalk τ u v, hnorm,
      (G.quantumWalk_mulVec_single_eq_smul_iff τ u v _).mpr ⟨rfl, hnorm⟩⟩

/-- Phase-unrestricted vector equivalence for `HasPerfectStateTransferAt`. -/
theorem hasPerfectStateTransferAt_iff_exists_mulVec (u v : V) (τ : ℝ) :
    G.HasPerfectStateTransferAt u v τ ↔
      u ≠ v ∧ 0 < τ ∧ ∃ γ : ℂ, G.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single v 1 := by
  rw [hasPerfectStateTransferAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨γ, _, hmul⟩ ↦ ⟨γ, hmul⟩, fun ⟨γ, hmul⟩ ↦
      ⟨γ, ((G.quantumWalk_mulVec_single_eq_smul_iff τ u v γ).mp hmul).2, hmul⟩⟩

/-- `G` exhibits **perfect state transfer (PST)** between `u` and `v` if PST occurs at some `τ`. -/
def HasPerfectStateTransfer (u v : V) : Prop := ∃ τ : ℝ, G.HasPerfectStateTransferAt u v τ

theorem hasPerfectStateTransfer_def (u v : V) :
    G.HasPerfectStateTransfer u v ↔ ∃ τ : ℝ, G.HasPerfectStateTransferAt u v τ := by rfl

/-- `G` is **periodic at `u` with period `τ > 0`** if `U(τ) e_u = γ • e_u` for a unit phase `γ`. -/
def IsPeriodicAt (u : V) (τ : ℝ) : Prop :=
  0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single u 1

theorem isPeriodicAt_def (u : V) (τ : ℝ) :
    G.IsPeriodicAt u τ ↔
      0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ G.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single u 1 := by rfl

/-- Entrywise modulus criterion for periodicity at `u`: `0 < τ ∧ ‖U(τ)_{u, u}‖ = 1`. -/
theorem isPeriodicAt_iff_norm_eq_one (u : V) (τ : ℝ) :
    G.IsPeriodicAt u τ ↔ 0 < τ ∧ ‖G.quantumWalk τ u u‖ = 1 := by
  rw [isPeriodicAt_def]
  refine and_congr_right fun _ ↦ ⟨?_, fun hnorm ↦ ?_⟩
  · rintro ⟨γ, hγ, hmul⟩; rw [((G.quantumWalk_mulVec_single_eq_smul_iff τ u u γ).mp hmul).1, hγ]
  · exact ⟨G.quantumWalk τ u u, hnorm,
      (G.quantumWalk_mulVec_single_eq_smul_iff τ u u _).mpr ⟨rfl, hnorm⟩⟩

/-- Phase-unrestricted vector equivalence for `IsPeriodicAt`. -/
theorem isPeriodicAt_iff_exists_mulVec (u : V) (τ : ℝ) :
    G.IsPeriodicAt u τ ↔ 0 < τ ∧ ∃ γ : ℂ, G.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single u 1 := by
  rw [isPeriodicAt_def]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨γ, _, hmul⟩ ↦ ⟨γ, hmul⟩, fun ⟨γ, hmul⟩ ↦
      ⟨γ, ((G.quantumWalk_mulVec_single_eq_smul_iff τ u u γ).mp hmul).2, hmul⟩⟩

/-- `G` is a **periodic graph** if every vertex is periodic with a common period `τ`. -/
def IsPeriodicGraph : Prop := ∃ τ : ℝ, ∀ u : V, G.IsPeriodicAt u τ

theorem isPeriodicGraph_def : G.IsPeriodicGraph ↔ ∃ τ : ℝ, ∀ u : V, G.IsPeriodicAt u τ := by rfl

end PSTAndPeriodicity

section PSTAndPeriodicityProperties

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- PST at time `τ` is symmetric in `u` and `v`. -/
theorem HasPerfectStateTransferAt.symm {u v : V} {τ : ℝ} (h : G.HasPerfectStateTransferAt u v τ) :
    G.HasPerfectStateTransferAt v u τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one] at h ⊢
  exact ⟨h.1.symm, h.2.1, by rw [G.quantumWalk_apply_comm τ v u]; exact h.2.2⟩

/-- PST is symmetric in `u` and `v`. -/
theorem HasPerfectStateTransfer.symm {u v : V} (h : G.HasPerfectStateTransfer u v) :
    G.HasPerfectStateTransfer v u := h.imp fun _ hτ ↦ hτ.symm

/-- PST between `u` and `v` at time `τ` implies periodicity at `u` with period `2 * τ`. -/
theorem HasPerfectStateTransferAt.isPeriodicAt_two_mul {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) : G.IsPeriodicAt u (2 * τ) := by
  obtain ⟨_, hτ, γ, hγ, hmul_u⟩ := h
  obtain ⟨huv, _⟩ := (G.quantumWalk_mulVec_single_eq_smul_iff τ u v γ).mp hmul_u
  have hmul_v : G.quantumWalk τ *ᵥ Pi.single v 1 = γ • Pi.single u 1 :=
    (G.quantumWalk_mulVec_single_eq_smul_iff τ v u γ).mpr
      ⟨by rwa [G.quantumWalk_apply_comm τ v u], hγ⟩
  refine ⟨by linarith, γ ^ 2, by rw [norm_pow, hγ, one_pow], ?_⟩
  rw [two_mul, G.quantumWalk_add, ← Matrix.mulVec_mulVec, hmul_u, Matrix.mulVec_smul, hmul_v,
    smul_smul, sq]

/-- Periodicity at `u` with period `τ` yields `exp (i τ (θ₁ - θ₂)) = 1` on `eigenvalueSupport u`. -/
theorem IsPeriodicAt.exp_sub_eq_one {u : V} {τ : ℝ} (h : G.IsPeriodicAt u τ) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ G.eigenvalueSupport u) (h₂ : θ₂ ∈ G.eigenvalueSupport u) :
    Complex.exp (Complex.I * (τ : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 := by
  obtain ⟨_, γ, hγ, hmul⟩ := h
  have hexp_eq : ∀ θ ∈ G.eigenvalueSupport u,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = γ := fun θ hθ ↦ by
    have hproj := congrArg (fun x ↦ ((G.spectralProj θ).map Complex.ofRealHom *ᵥ x) u) hmul
    rw [Matrix.mulVec_mulVec, G.spectralProj_map_mul_quantumWalk, Matrix.smul_mulVec,
      Matrix.mulVec_smul] at hproj
    simp only [Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul] at hproj
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
      ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hθ)) hproj
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  rw [show Complex.I * (τ : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ) =
      Complex.I * (τ : ℂ) * (θ₁ : ℂ) - Complex.I * (τ : ℂ) * (θ₂ : ℂ) by push_cast; ring,
    Complex.exp_sub, hexp_eq θ₁ h₁, hexp_eq θ₂ h₂, div_self hγ_ne]

/-- **Godsil's periodicity ratio condition**: if `G` is periodic at `u`, then for all
`θ₁, θ₂, θ₃, θ₄ ∈ G.eigenvalueSupport u` with `θ₃ ≠ θ₄`, `(θ₁ - θ₂) / (θ₃ - θ₄)` is rational. -/
theorem IsPeriodicAt.ratio_mem_range_ratCast {u : V} {τ : ℝ} (h : G.IsPeriodicAt u τ)
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (h₁ : θ₁ ∈ G.eigenvalueSupport u) (h₂ : θ₂ ∈ G.eigenvalueSupport u)
    (h₃ : θ₃ ∈ G.eigenvalueSupport u) (h₄ : θ₄ ∈ G.eigenvalueSupport u) (hne : θ₃ ≠ θ₄) :
    (θ₁ - θ₂) / (θ₃ - θ₄) ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hreal {a b : ℝ} (ha : a ∈ G.eigenvalueSupport u) (hb : b ∈ G.eigenvalueSupport u) :
      ∃ k : ℤ, τ * (a - b) = (k : ℝ) * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (h.exp_sub_eq_one ha hb)
    exact ⟨k, by
      simpa [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.im hk⟩
  obtain ⟨n, hreal_n⟩ := hreal h₁ h₂
  obtain ⟨m, hreal_m⟩ := hreal h₃ h₄
  have hτ_ne : τ ≠ 0 := ne_of_gt h.1
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := fun hm0 ↦ sub_ne_zero.mpr hne
    ((mul_eq_zero.mp (by rw [hreal_m, hm0, zero_mul] : τ * (θ₃ - θ₄) = 0)).resolve_left hτ_ne)
  refine ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [← mul_div_mul_right _ _ hpi_ne, ← hreal_n, ← hreal_m, mul_div_mul_left _ _ hτ_ne]

/-- **Godsil's ratio condition for PST**: if `G` has PST from `u` to `v`, then for all
`θ₁, θ₂, θ₃, θ₄ ∈ G.eigenvalueSupport u` with `θ₃ ≠ θ₄`, `(θ₁ - θ₂) / (θ₃ - θ₄)` is rational. -/
theorem HasPerfectStateTransfer.ratio_mem_range_ratCast {u v : V}
    (h : G.HasPerfectStateTransfer u v) {θ₁ θ₂ θ₃ θ₄ : ℝ} (h₁ : θ₁ ∈ G.eigenvalueSupport u)
    (h₂ : θ₂ ∈ G.eigenvalueSupport u) (h₃ : θ₃ ∈ G.eigenvalueSupport u)
    (h₄ : θ₄ ∈ G.eigenvalueSupport u) (hne : θ₃ ≠ θ₄) :
    (θ₁ - θ₂) / (θ₃ - θ₄) ∈ Set.range ((↑) : ℚ → ℝ) :=
  let ⟨_, hτ⟩ := h
  hτ.isPeriodicAt_two_mul.ratio_mem_range_ratCast h₁ h₂ h₃ h₄ hne

end PSTAndPeriodicityProperties

section PSTIso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem Iso.hasPerfectStateTransferAt_iff (e : G ≃g H) (u v : V) (τ : ℝ) :
    H.HasPerfectStateTransferAt (e u) (e v) τ ↔ G.HasPerfectStateTransferAt u v τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one, hasPerfectStateTransferAt_iff_norm_eq_one,
    e.quantumWalk_apply, e.injective.ne_iff]

theorem Iso.hasPerfectStateTransfer_iff (e : G ≃g H) (u v : V) :
    H.HasPerfectStateTransfer (e u) (e v) ↔ G.HasPerfectStateTransfer u v := by
  simp only [hasPerfectStateTransfer_def, e.hasPerfectStateTransferAt_iff]

theorem Iso.isPeriodicAt_iff (e : G ≃g H) (u : V) (τ : ℝ) :
    H.IsPeriodicAt (e u) τ ↔ G.IsPeriodicAt u τ := by
  rw [isPeriodicAt_iff_norm_eq_one, isPeriodicAt_iff_norm_eq_one, e.quantumWalk_apply]

theorem Iso.isPeriodicGraph_iff (e : G ≃g H) : H.IsPeriodicGraph ↔ G.IsPeriodicGraph := by
  simp only [isPeriodicGraph_def]
  exact exists_congr fun τ ↦
    ⟨fun h u ↦ (e.isPeriodicAt_iff u τ).mp (h (e u)),
      fun h w ↦ by simpa using (e.isPeriodicAt_iff (e.symm w) τ).mpr (h (e.symm w))⟩

end PSTIso

/-! ### 3. Strong Cospectrality and Pretty Good State Transfer -/

section StrongCospectralAndPGSTDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices `u` and `v` are **strongly cospectral** if `E_θ e_u = ± E_θ e_v` for all `θ : ℝ`. -/
def AreStronglyCospectral (u v : V) : Prop :=
  ∀ θ : ℝ, G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1 ∨
    G.spectralProj θ *ᵥ Pi.single u 1 = -(G.spectralProj θ *ᵥ Pi.single v 1)

theorem areStronglyCospectral_def (u v : V) :
    G.AreStronglyCospectral u v ↔
      ∀ θ : ℝ, G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1 ∨
        G.spectralProj θ *ᵥ Pi.single u 1 = -(G.spectralProj θ *ᵥ Pi.single v 1) := by rfl

/-- Strong cospectrality need only be checked on `G.spectrumMultiset.toFinset`. -/
theorem areStronglyCospectral_iff_forall_mem_spectrum (u v : V) :
    G.AreStronglyCospectral u v ↔
      ∀ θ ∈ G.spectrumMultiset.toFinset,
        G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1 ∨
          G.spectralProj θ *ᵥ Pi.single u 1 = -(G.spectralProj θ *ᵥ Pi.single v 1) := by
  refine ⟨fun h θ _ ↦ h θ, fun h θ ↦ ?_⟩
  by_cases hθ : θ ∈ G.spectrumMultiset.toFinset
  · exact h θ hθ
  · rw [spectrumMultiset_def] at hθ
    left; rw [G.spectralProj_eq_zero_of_notMem hθ, Matrix.zero_mulVec, Matrix.zero_mulVec]

/-- Every vertex is strongly cospectral with itself. -/
theorem AreStronglyCospectral.refl (u : V) : G.AreStronglyCospectral u u := fun _ ↦ Or.inl rfl

/-- `G` exhibits **pretty good state transfer (PGST)** between `u` and `v` with phase `γ` along
sequence `t : ℕ → ℝ` if `u ≠ v`, `‖γ‖ = 1`, and `G.quantumWalk (t n) u v → γ`. -/
def HasPGSTWith (u v : V) (γ : ℂ) (t : ℕ → ℝ) : Prop :=
  u ≠ v ∧ ‖γ‖ = 1 ∧ Filter.Tendsto (fun n ↦ G.quantumWalk (t n) u v) Filter.atTop (𝓝 γ)

theorem hasPGSTWith_def (u v : V) (γ : ℂ) (t : ℕ → ℝ) :
    G.HasPGSTWith u v γ t ↔
      u ≠ v ∧ ‖γ‖ = 1 ∧ Filter.Tendsto (fun n ↦ G.quantumWalk (t n) u v) Filter.atTop (𝓝 γ) :=
  by rfl

/-- Equivalence of `G.HasPGSTWith u v γ t` with vector convergence `U(t_n) e_u → γ e_v`. -/
theorem hasPGSTWith_iff_tendsto_mulVec (u v : V) (γ : ℂ) (t : ℕ → ℝ) :
    G.HasPGSTWith u v γ t ↔
      u ≠ v ∧
        Filter.Tendsto (fun n ↦ G.quantumWalk (t n) *ᵥ Pi.single u 1) Filter.atTop
          (𝓝 (γ • Pi.single v 1)) := by
  rw [hasPGSTWith_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hγ, htend⟩
    rw [tendsto_pi_nhds]; intro w
    simp_rw [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm _ w u]
    by_cases hw : w = v
    · subst hw; simpa using htend
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hw, smul_zero]
      have htop : Filter.Tendsto (fun n ↦ 1 - ‖G.quantumWalk (t n) u v‖ ^ 2) Filter.atTop (𝓝 0) :=
        by simpa [hγ] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((htend.norm).pow 2)
      have hnorm_sq : Filter.Tendsto (fun n ↦ ‖G.quantumWalk (t n) u w‖ ^ 2) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ ({v, w} : Finset V))
              (fun x _ _ ↦ sq_nonneg (‖G.quantumWalk (t n) u x‖))
            rw [G.sum_norm_sq_quantumWalk_eq_one, Finset.sum_pair (Ne.symm hw)] at hle; linarith)
          htop
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto 0).comp hnorm_sq)
  · intro htend
    have htend_v : Filter.Tendsto (fun n ↦ G.quantumWalk (t n) u v) Filter.atTop (𝓝 γ) := by
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm _ v u,
        Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using (tendsto_pi_nhds.mp htend) v
    have hcont : Continuous (fun x : V → ℂ ↦ ∑ w : V, ‖x w‖ ^ 2) := by fun_prop
    have hsum_eq (n : ℕ) : ∑ w : V, ‖(G.quantumWalk (t n) *ᵥ Pi.single u 1) w‖ ^ 2 = 1 := by
      simp_rw [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm _ _ u]
      exact G.sum_norm_sq_quantumWalk_eq_one (t n) u
    have heq := tendsto_nhds_unique ((hcont.tendsto _).comp htend)
      (by simp_rw [Function.comp_def, hsum_eq]; exact tendsto_const_nhds)
    have hnorm_sq : ‖γ‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single v] at heq
      · simpa using heq
      · intro w _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    exact ⟨by nlinarith [norm_nonneg γ], htend_v⟩

/-- `G` exhibits PGST between `u` and `v` within a time set `S : Set ℝ`. -/
def HasPGSTWithin (u v : V) (S : Set ℝ) : Prop :=
  ∃ γ : ℂ, ∃ t : ℕ → ℝ, (∀ n, t n ∈ S) ∧ G.HasPGSTWith u v γ t

theorem hasPGSTWithin_def (u v : V) (S : Set ℝ) :
    G.HasPGSTWithin u v S ↔ ∃ γ : ℂ, ∃ t : ℕ → ℝ, (∀ n, t n ∈ S) ∧ G.HasPGSTWith u v γ t :=
  by rfl

/-- `G` exhibits **pretty good state transfer (PGST)** between `u` and `v`. -/
def HasPrettyGoodStateTransfer (u v : V) : Prop := ∃ γ : ℂ, ∃ t : ℕ → ℝ, G.HasPGSTWith u v γ t

theorem hasPrettyGoodStateTransfer_def (u v : V) :
    G.HasPrettyGoodStateTransfer u v ↔ ∃ γ : ℂ, ∃ t : ℕ → ℝ, G.HasPGSTWith u v γ t := by rfl

/-- Epsilon-fidelity characterization of PGST. -/
theorem hasPrettyGoodStateTransfer_iff_forall_lt_norm (u v : V) :
    G.HasPrettyGoodStateTransfer u v ↔
      u ≠ v ∧ ∀ ε > 0, ∃ t : ℝ, 1 - ε < ‖G.quantumWalk t u v‖ := by
  constructor
  · rintro ⟨γ, t, hne, hγ, htend⟩
    refine ⟨hne, fun ε hε ↦ ?_⟩
    have hnorm : Filter.Tendsto (fun n ↦ ‖G.quantumWalk (t n) u v‖) Filter.atTop (𝓝 1) := by
      simpa [hγ] using htend.norm
    obtain ⟨n, hn⟩ := (hnorm.eventually (Ioi_mem_nhds (by linarith : (1 - ε : ℝ) < 1))).exists
    exact ⟨t n, hn⟩
  · rintro ⟨hne, hε⟩
    choose t ht using fun n : ℕ ↦ hε (1 / ((n : ℝ) + 1)) (by positivity)
    have hmem : ∀ n : ℕ, G.quantumWalk (t n) u v ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using G.norm_quantumWalk_apply_le_one (t n) u v
    obtain ⟨γ, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
    have hle : Filter.Tendsto (fun n ↦ 1 - 1 / ((φ n : ℝ) + 1)) Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    exact ⟨γ, t ∘ φ, hne, le_antisymm
      (le_of_tendsto' hφ_tend.norm fun n ↦ G.norm_quantumWalk_apply_le_one (t (φ n)) u v)
      (le_of_tendsto_of_tendsto' hle hφ_tend.norm fun n ↦ le_of_lt (ht (φ n))), hφ_tend⟩

/-- Phase-explicit epsilon characterization of PGST. -/
theorem hasPrettyGoodStateTransfer_iff_exists_phase_forall (u v : V) :
    G.HasPrettyGoodStateTransfer u v ↔
      u ≠ v ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ ε > 0, ∃ t : ℝ, ‖G.quantumWalk t u v - γ‖ < ε := by
  constructor
  · rintro ⟨γ, t, hne, hγ, htend⟩
    refine ⟨hne, γ, hγ, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    exact ⟨t N, by simpa [Complex.dist_eq] using hN N le_rfl⟩
  · rintro ⟨hne, γ, hγ, hε⟩
    choose t ht using fun n : ℕ ↦ hε (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨γ, t, hne, hγ, Metric.tendsto_atTop.mpr fun ε hε_pos ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hstep : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    rw [Complex.dist_eq]; exact ((ht n).trans_le hstep).trans hN

end StrongCospectralAndPGSTDefs

section StrongCospectralAndPGSTProperties

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Strong cospectrality is symmetric. -/
theorem AreStronglyCospectral.symm {u v : V} (h : G.AreStronglyCospectral u v) :
    G.AreStronglyCospectral v u := fun θ ↦
  (h θ).imp Eq.symm fun h2 ↦ neg_eq_iff_eq_neg.mp h2.symm

/-- Strong cospectrality is transitive. -/
theorem AreStronglyCospectral.trans {u v w : V} (h₁ : G.AreStronglyCospectral u v)
    (h₂ : G.AreStronglyCospectral v w) : G.AreStronglyCospectral u w := fun θ ↦ by
  rcases h₁ θ with hu | hu <;> rcases h₂ θ with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (congrArg Neg.neg hv))
  · exact Or.inl (hu.trans (by rw [hv, neg_neg]))

/-- Strongly cospectral vertices have equal diagonal spectral projection entries. -/
theorem AreStronglyCospectral.spectralProj_diag_eq {u v : V} (h : G.AreStronglyCospectral u v)
    (θ : ℝ) : G.spectralProj θ u u = G.spectralProj θ v v := by
  rw [G.spectralProj_diag_eq_dotProduct θ u, G.spectralProj_diag_eq_dotProduct θ v]
  rcases h θ with h1 | h2
  · rw [h1]
  · rw [h2, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Strongly cospectral vertices have identical eigenvalue supports. -/
theorem AreStronglyCospectral.eigenvalueSupport_eq {u v : V} (h : G.AreStronglyCospectral u v) :
    G.eigenvalueSupport u = G.eigenvalueSupport v := by
  ext θ
  rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
    G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero, h.spectralProj_diag_eq θ]

/-- Strongly cospectral vertices have equal closed-walk counts `((G.adjMatrix ℝ) ^ k) u u`. -/
theorem AreStronglyCospectral.adjMatrix_pow_diag_eq {u v : V} (h : G.AreStronglyCospectral u v)
    (k : ℕ) : ((G.adjMatrix ℝ) ^ k) u u = ((G.adjMatrix ℝ) ^ k) v v := by
  rw [← G.sum_pow_mul_spectralProj_eigenvalueSupport_diag u k,
    ← G.sum_pow_mul_spectralProj_eigenvalueSupport_diag v k, h.eigenvalueSupport_eq]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [h.spectralProj_diag_eq θ]

/-- Strongly cospectral vertices have equal degrees. -/
theorem AreStronglyCospectral.degree_eq {u v : V} (h : G.AreStronglyCospectral u v) :
    G.degree u = G.degree v := by
  have hdeg (x : V) : ((G.adjMatrix ℝ) ^ 2) x x = (G.degree x : ℝ) := by
    rw [sq, Matrix.mul_apply, ← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    have hterm (w : V) : G.adjMatrix ℝ x w * G.adjMatrix ℝ w x = if G.Adj x w then 1 else 0 := by
      by_cases hadj : G.Adj x w
      · simp [adjMatrix_apply, hadj, hadj.symm]
      · have hwx : ¬ G.Adj w x := fun h ↦ hadj h.symm
        simp [adjMatrix_apply, hadj, hwx]
    simp_rw [hterm, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
  have h2 := h.adjMatrix_pow_diag_eq 2; rw [hdeg u, hdeg v] at h2; exact Nat.cast_injective h2

/-- `HasPGSTWith` is symmetric in `u` and `v`. -/
theorem HasPGSTWith.symm {u v : V} {γ : ℂ} {t : ℕ → ℝ} (h : G.HasPGSTWith u v γ t) :
    G.HasPGSTWith v u γ t :=
  ⟨h.1.symm, h.2.1, by simpa only [G.quantumWalk_apply_comm _ v u] using h.2.2⟩

/-- `HasPGSTWithin` is symmetric in `u` and `v`. -/
theorem HasPGSTWithin.symm {u v : V} {S : Set ℝ} (h : G.HasPGSTWithin u v S) :
    G.HasPGSTWithin v u S := let ⟨γ, t, htS, hpgst⟩ := h; ⟨γ, t, htS, hpgst.symm⟩

/-- `HasPrettyGoodStateTransfer` is symmetric in `u` and `v`. -/
theorem HasPrettyGoodStateTransfer.symm {u v : V} (h : G.HasPrettyGoodStateTransfer u v) :
    G.HasPrettyGoodStateTransfer v u := let ⟨γ, t, hpgst⟩ := h; ⟨γ, t, hpgst.symm⟩

/-- PGST within any time subset `S ⊆ ℝ` implies unconstrained PGST. -/
theorem HasPGSTWithin.hasPrettyGoodStateTransfer {u v : V} {S : Set ℝ} (h : G.HasPGSTWithin u v S) :
    G.HasPrettyGoodStateTransfer u v := let ⟨γ, t, _, hpgst⟩ := h; ⟨γ, t, hpgst⟩

/-- PST at time `τ` yields PGST along the constant sequence `n ↦ τ`. -/
theorem HasPerfectStateTransferAt.hasPGSTWith {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) : ∃ γ : ℂ, G.HasPGSTWith u v γ (fun _ ↦ τ) := by
  obtain ⟨hne, _, γ, hγ, hmul⟩ := h
  obtain ⟨huv, _⟩ := (G.quantumWalk_mulVec_single_eq_smul_iff τ u v γ).mp hmul
  exact ⟨γ, hne, hγ, by simp [huv]⟩

/-- PST implies PGST. -/
theorem HasPerfectStateTransfer.hasPrettyGoodStateTransfer {u v : V}
    (h : G.HasPerfectStateTransfer u v) : G.HasPrettyGoodStateTransfer u v :=
  let ⟨τ, hτ⟩ := h; let ⟨γ, hγ⟩ := hτ.hasPGSTWith; ⟨γ, fun _ ↦ τ, hγ⟩

/-- Spectral phase-projection limit: `exp (i t_n θ) * E_θ(w, u) → γ * E_θ(w, v)`. -/
theorem HasPGSTWith.tendsto_exp_mul_spectralProj {u v : V} {γ : ℂ} {t : ℕ → ℝ}
    (h : G.HasPGSTWith u v γ t) (θ : ℝ) (w : V) :
    Filter.Tendsto
      (fun n ↦ Complex.exp (Complex.I * (t n : ℂ) * (θ : ℂ)) * (G.spectralProj θ w u : ℂ))
      Filter.atTop (𝓝 (γ * (G.spectralProj θ w v : ℂ))) := by
  have hvec := ((G.hasPGSTWith_iff_tendsto_mulVec u v γ t).mp h).2
  have hcont : Continuous (fun x : V → ℂ ↦ ((G.spectralProj θ).map Complex.ofRealHom *ᵥ x) w) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have heq (n : ℕ) :
      ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (G.quantumWalk (t n) *ᵥ Pi.single u 1)) w =
        Complex.exp (Complex.I * (t n : ℂ) * (θ : ℂ)) * (G.spectralProj θ w u : ℂ) := by
    rw [Matrix.mulVec_mulVec, G.spectralProj_map_mul_quantumWalk, Matrix.smul_mulVec]; simp
  have hrhs : ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (γ • Pi.single v 1)) w =
      γ * (G.spectralProj θ w v : ℂ) := by rw [Matrix.mulVec_smul]; simp
  simpa only [Function.comp_def, heq, hrhs] using (hcont.tendsto _).comp hvec

/-- If `G.HasPGSTWith u v γ t`, `θ ∈ σ_u`, and `E_θ(u, v) = E_θ(u, u)`, then `exp(i t_n θ) → γ`. -/
theorem HasPGSTWith.tendsto_exp_of_spectralProj_apply_eq {u v : V} {γ : ℂ} {t : ℕ → ℝ}
    (h : G.HasPGSTWith u v γ t) {θ : ℝ} (hθ : θ ∈ G.eigenvalueSupport u)
    (heq : G.spectralProj θ u v = G.spectralProj θ u u) :
    Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * (t n : ℂ) * (θ : ℂ))) Filter.atTop (𝓝 γ) := by
  have hdiag : (G.spectralProj θ u u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hθ)
  have hlim := (h.tendsto_exp_mul_spectralProj θ u).div_const (G.spectralProj θ u u : ℂ)
  rw [heq, mul_div_cancel_right₀ γ hdiag] at hlim
  simpa only [mul_div_cancel_right₀ _ hdiag] using hlim

/-- For `HasPGSTWith u v γ t`, `θ ∈ σ_u`, and `E_θ(u, v) = -E_θ(u, u)`, `exp(i t_n θ) → -γ`. -/
theorem HasPGSTWith.tendsto_exp_of_spectralProj_apply_eq_neg {u v : V} {γ : ℂ} {t : ℕ → ℝ}
    (h : G.HasPGSTWith u v γ t) {θ : ℝ} (hθ : θ ∈ G.eigenvalueSupport u)
    (heq : G.spectralProj θ u v = -G.spectralProj θ u u) :
    Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * (t n : ℂ) * (θ : ℂ))) Filter.atTop
      (𝓝 (-γ)) := by
  have hdiag : (G.spectralProj θ u u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hθ)
  have hlim := (h.tendsto_exp_mul_spectralProj θ u).div_const (G.spectralProj θ u u : ℂ)
  rw [heq, Complex.ofReal_neg, mul_neg, neg_div, mul_div_cancel_right₀ γ hdiag] at hlim
  simpa only [mul_div_cancel_right₀ _ hdiag] using hlim

/-- **PGST implies strong cospectrality**: PGST between `u` and `v` forces strong cospectrality. -/
theorem HasPrettyGoodStateTransfer.areStronglyCospectral {u v : V}
    (h : G.HasPrettyGoodStateTransfer u v) : G.AreStronglyCospectral u v := by
  obtain ⟨γ, t, hpgst⟩ := h
  have hγ : ‖γ‖ = 1 := hpgst.2.1
  intro θ
  have hnorm_exp (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [show Complex.I * (r : ℂ) * (θ : ℂ) = ((r * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmem : ∀ n : ℕ, Complex.exp (Complex.I * (t n : ℂ) * (θ : ℂ)) ∈
      Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
    simp [Metric.mem_closedBall, dist_zero_right, hnorm_exp]
  obtain ⟨μ, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  have hμ : ‖μ‖ = 1 := tendsto_nhds_unique hφ_tend.norm
    (by simp_rw [Function.comp_def, hnorm_exp]; exact tendsto_const_nhds)
  have hcoord (w : V) : μ * (G.spectralProj θ w u : ℂ) = γ * (G.spectralProj θ w v : ℂ) :=
    tendsto_nhds_unique (hφ_tend.mul tendsto_const_nhds)
      ((hpgst.tendsto_exp_mul_spectralProj θ w).comp hφ_mono.tendsto_atTop)
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  let α : ℂ := γ⁻¹ * μ
  have hα_norm : ‖α‖ = 1 := by simp [α, hγ, hμ]
  have hα_coord (w : V) : α * (G.spectralProj θ w u : ℂ) = (G.spectralProj θ w v : ℂ) := by
    rw [show α * (G.spectralProj θ w u : ℂ) = γ⁻¹ * (μ * (G.spectralProj θ w u : ℂ)) by ring,
      hcoord w, inv_mul_cancel_left₀ hγ_ne]
  by_cases hu0 : G.spectralProj θ *ᵥ Pi.single u 1 = 0
  · left; rw [hu0]; funext w
    have hwu : G.spectralProj θ w u = 0 := by simpa using congrFun hu0 w
    have hwv : (G.spectralProj θ w v : ℂ) = 0 := by rw [← hα_coord w, hwu]; simp
    simpa using (Complex.ofReal_eq_zero.mp hwv).symm
  · have ⟨w₀, hw₀⟩ : ∃ w₀ : V, G.spectralProj θ w₀ u ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext fun w ↦ by simpa using hall w)
    have him : α.im = 0 := by
      have h0 := congrArg Complex.im (hα_coord w₀)
      simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hw₀
    rcases complex_eq_one_or_neg_one hα_norm him with hα1 | hαneg
    · left; funext w
      have hw := hα_coord w; rw [hα1, one_mul] at hw; simpa using Complex.ofReal_inj.mp hw
    · right; funext w
      have hw := hα_coord w; rw [hαneg, neg_one_mul, ← Complex.ofReal_neg] at hw
      simpa using neg_eq_iff_eq_neg.mp (Complex.ofReal_inj.mp hw)

/-- Vertices exhibiting PGST have identical eigenvalue supports. -/
theorem HasPrettyGoodStateTransfer.eigenvalueSupport_eq {u v : V}
    (h : G.HasPrettyGoodStateTransfer u v) : G.eigenvalueSupport u = G.eigenvalueSupport v :=
  h.areStronglyCospectral.eigenvalueSupport_eq

/-- Vertices exhibiting PGST have equal degrees. -/
theorem HasPrettyGoodStateTransfer.degree_eq {u v : V} (h : G.HasPrettyGoodStateTransfer u v) :
    G.degree u = G.degree v := h.areStronglyCospectral.degree_eq

/-- Every graph automorphism of `G` fixing `u` fixes any vertex `v` with PGST from `u`. -/
theorem HasPrettyGoodStateTransfer.aut_eq_of_eq {u v : V} (h : G.HasPrettyGoodStateTransfer u v)
    (φ : G ≃g G) (hφu : φ u = u) : φ v = v := by
  by_contra hφv
  obtain ⟨γ, t, _, hγ, htend⟩ := h
  have htend_φ : Filter.Tendsto (fun n ↦ G.quantumWalk (t n) u (φ v)) Filter.atTop (𝓝 γ) := by
    have heq (n : ℕ) : G.quantumWalk (t n) u (φ v) = G.quantumWalk (t n) u v := by
      conv_lhs => rw [← hφu]
      exact φ.quantumWalk_apply (t n) u v
    simpa only [heq] using htend
  have hsum_tend : Filter.Tendsto
      (fun n ↦ ‖G.quantumWalk (t n) u v‖ ^ 2 + ‖G.quantumWalk (t n) u (φ v)‖ ^ 2)
      Filter.atTop (𝓝 (2 : ℝ)) := by
    simpa [hγ, one_add_one_eq_two] using ((htend.norm).pow 2).add ((htend_φ.norm).pow 2)
  have hle (n : ℕ) : ‖G.quantumWalk (t n) u v‖ ^ 2 + ‖G.quantumWalk (t n) u (φ v)‖ ^ 2 ≤ 1 := by
    have hbound := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v, φ v} : Finset V))
      (fun w _ _ ↦ sq_nonneg (‖G.quantumWalk (t n) u w‖))
    rw [G.sum_norm_sq_quantumWalk_eq_one, Finset.sum_pair (Ne.symm hφv)] at hbound; exact hbound
  have hcontra : (2 : ℝ) ≤ 1 := le_of_tendsto' hsum_tend hle
  norm_num at hcontra

/-- **Bipartite PGST phase restriction (same color)**: `c u = c v` forces `γ = 1 ∨ γ = -1`. -/
theorem Coloring.hasPGSTWith_phase_eq_one_or_neg_one (c : G.Coloring Bool) {u v : V} {γ : ℂ}
    {t : ℕ → ℝ} (h : G.HasPGSTWith u v γ t) (hcol : c u = c v) : γ = 1 ∨ γ = -1 := by
  have hconst : Filter.Tendsto (Complex.im ∘ fun n ↦ G.quantumWalk (t n) u v) Filter.atTop
      (𝓝 (0 : ℝ)) := by
    simp_rw [Function.comp_def, c.quantumWalk_apply_im_eq_zero _ hcol]; exact tendsto_const_nhds
  exact complex_eq_one_or_neg_one h.2.1
    (tendsto_nhds_unique ((Complex.continuous_im.tendsto γ).comp h.2.2) hconst)

/-- **Bipartite PGST phase restriction (opposite colors)**: `c u ≠ c v` forces `γ = I ∨ γ = -I`. -/
theorem Coloring.hasPGSTWith_phase_eq_I_or_neg_I (c : G.Coloring Bool) {u v : V} {γ : ℂ}
    {t : ℕ → ℝ} (h : G.HasPGSTWith u v γ t) (hcol : c u ≠ c v) :
    γ = Complex.I ∨ γ = -Complex.I := by
  have hconst : Filter.Tendsto (Complex.re ∘ fun n ↦ G.quantumWalk (t n) u v) Filter.atTop
      (𝓝 (0 : ℝ)) := by
    simp_rw [Function.comp_def, c.quantumWalk_apply_re_eq_zero _ hcol]; exact tendsto_const_nhds
  exact complex_eq_I_or_neg_I h.2.1
    (tendsto_nhds_unique ((Complex.continuous_re.tendsto γ).comp h.2.2) hconst)

end StrongCospectralAndPGSTProperties

section PGSTIso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem Iso.areStronglyCospectral_iff (e : G ≃g H) (u v : V) :
    H.AreStronglyCospectral (e u) (e v) ↔ G.AreStronglyCospectral u v := by
  simp only [areStronglyCospectral_def]
  refine forall_congr' fun θ ↦ ?_
  have hiff (s : ℝ) :
      (∀ y, H.spectralProj θ y (e u) = s * H.spectralProj θ y (e v)) ↔
        (∀ w, G.spectralProj θ w u = s * G.spectralProj θ w v) :=
    ⟨fun h w ↦ by simpa [e.spectralProj_apply] using h (e w), fun h y ↦ by
      have hu := e.spectralProj_apply θ (e.symm y) u
      have hv := e.spectralProj_apply θ (e.symm y) v
      rw [e.apply_symm_apply] at hu hv; rw [hu, hv]; exact h (e.symm y)⟩
  simpa only [funext_iff, Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, one_mul,
    neg_one_mul] using or_congr (hiff 1) (hiff (-1))

theorem Iso.hasPGSTWith_iff (e : G ≃g H) (u v : V) (γ : ℂ) (t : ℕ → ℝ) :
    H.HasPGSTWith (e u) (e v) γ t ↔ G.HasPGSTWith u v γ t := by
  simp only [hasPGSTWith_def, e.quantumWalk_apply, e.injective.ne_iff]

theorem Iso.hasPGSTWithin_iff (e : G ≃g H) (u v : V) (S : Set ℝ) :
    H.HasPGSTWithin (e u) (e v) S ↔ G.HasPGSTWithin u v S := by
  simp only [hasPGSTWithin_def, e.hasPGSTWith_iff]

theorem Iso.hasPrettyGoodStateTransfer_iff (e : G ≃g H) (u v : V) :
    H.HasPrettyGoodStateTransfer (e u) (e v) ↔ G.HasPrettyGoodStateTransfer u v := by
  simp only [hasPrettyGoodStateTransfer_def, e.hasPGSTWith_iff]

end PGSTIso

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `pathGraph 2` and `pathGraph 3` -/

section ConcreteWitnesses

/-- On `pathGraph 2`, `(pathGraph 2).quantumWalk t 0 0 = cos t`. -/
theorem quantumWalk_pathGraph_two_zero_zero (t : ℝ) :
    (pathGraph 2).quantumWalk t 0 0 = Complex.cos t := by
  rw [(pathGraph 2).quantumWalk_apply_eq_sum_eigenvalueSupport,
    eigenvalueSupport_pathGraph_two_zero, Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 1),
    spectralProj_pathGraph_two_neg_one, spectralProj_pathGraph_two_one, Complex.cos]
  simp only [↓reduceIte]; push_cast; ring_nf

/-- On `pathGraph 2`, `(pathGraph 2).quantumWalk t 0 1 = i * sin t`. -/
theorem quantumWalk_pathGraph_two_zero_one (t : ℝ) :
    (pathGraph 2).quantumWalk t 0 1 = Complex.I * Complex.sin t := by
  rw [(pathGraph 2).quantumWalk_apply_eq_sum_eigenvalueSupport,
    eigenvalueSupport_pathGraph_two_zero, Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 1),
    spectralProj_pathGraph_two_neg_one, spectralProj_pathGraph_two_one, Complex.sin]
  simp only [show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  field_simp [Complex.I_ne_zero]
  linear_combination
    (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ)))) * hI

/-- Positive witness: `pathGraph 2` exhibits PST between `0` and `1` at `π / 2`. -/
theorem hasPerfectStateTransferAt_pathGraph_two :
    (pathGraph 2).HasPerfectStateTransferAt 0 1 (Real.pi / 2) := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  rw [quantumWalk_pathGraph_two_zero_one, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp

/-- Positive witness: `pathGraph 2` exhibits PST between `0` and `1`. -/
theorem hasPerfectStateTransfer_pathGraph_two : (pathGraph 2).HasPerfectStateTransfer 0 1 :=
  ⟨Real.pi / 2, hasPerfectStateTransferAt_pathGraph_two⟩

/-- Positive witness: `pathGraph 2` exhibits PGST between `0` and `1`. -/
theorem hasPrettyGoodStateTransfer_pathGraph_two : (pathGraph 2).HasPrettyGoodStateTransfer 0 1 :=
  hasPerfectStateTransfer_pathGraph_two.hasPrettyGoodStateTransfer

/-- Positive witness: `pathGraph 2` is periodic at vertex `0` with period `π`. -/
theorem isPeriodicAt_pathGraph_two : (pathGraph 2).IsPeriodicAt 0 Real.pi := by
  have h := hasPerfectStateTransferAt_pathGraph_two.isPeriodicAt_two_mul
  rwa [mul_div_cancel₀ _ two_ne_zero] at h

/-- Negative witness: `pathGraph 2` is not periodic at vertex `0` with period `π / 2`. -/
theorem not_isPeriodicAt_pathGraph_two_half_pi :
    ¬ (pathGraph 2).IsPeriodicAt 0 (Real.pi / 2) := by
  rw [isPeriodicAt_iff_norm_eq_one, quantumWalk_pathGraph_two_zero_zero, ← Complex.ofReal_cos,
    Real.cos_pi_div_two]
  simp

/-- Positive witness: `pathGraph 2` is a periodic graph (with common period `π`). -/
theorem isPeriodicGraph_pathGraph_two : (pathGraph 2).IsPeriodicGraph := by
  refine ⟨Real.pi, fun u ↦ ?_⟩
  fin_cases u
  · exact isPeriodicAt_pathGraph_two
  · have h := hasPerfectStateTransferAt_pathGraph_two.symm.isPeriodicAt_two_mul
    rwa [mul_div_cancel₀ _ two_ne_zero] at h

/-- Positive witness: vertices `0` and `1` of `pathGraph 2` are strongly cospectral. -/
theorem areStronglyCospectral_pathGraph_two : (pathGraph 2).AreStronglyCospectral 0 1 :=
  hasPrettyGoodStateTransfer_pathGraph_two.areStronglyCospectral

/-- Negative witness: vertices `0` and `1` of `pathGraph 3` are not strongly cospectral. -/
theorem not_areStronglyCospectral_pathGraph_three_zero_one :
    ¬ (pathGraph 3).AreStronglyCospectral 0 1 := fun h ↦ by
  have hdeg := h.degree_eq
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  omega

/-- Negative witness: `pathGraph 3` does not exhibit PGST between `0` and `1`. -/
theorem not_hasPrettyGoodStateTransfer_pathGraph_three_zero_one :
    ¬ (pathGraph 3).HasPrettyGoodStateTransfer 0 1 :=
  fun h ↦ not_areStronglyCospectral_pathGraph_three_zero_one h.areStronglyCospectral

/-- Negative witness: `pathGraph 3` does not exhibit PST between `0` and `1`. -/
theorem not_hasPerfectStateTransfer_pathGraph_three_zero_one :
    ¬ (pathGraph 3).HasPerfectStateTransfer 0 1 :=
  fun h ↦ not_hasPrettyGoodStateTransfer_pathGraph_three_zero_one h.hasPrettyGoodStateTransfer

end ConcreteWitnesses

end SimpleGraph
