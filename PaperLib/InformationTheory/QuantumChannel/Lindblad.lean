module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite-Dimensional GKSL Lindblad Generators and Quantum Dynamical Semigroups

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theory of continuous-time
quantum dynamical semigroups `t ↦ expSuperop t L`:

1. **Lindblad terms, Kossakowski dissipators, and commutator derivations**:
   `Matrix.lindbladTerm`, `Matrix.lindbladTermLinearMap`, `Matrix.lindbladDissipator`,
   `Matrix.commutatorDerivation`, and the complex Hamiltonian GKSL generator
   `Matrix.gkslGenerator`, together with trace-annihilation and star-preservation laws.
2. **Superoperator exponentials and semigroup calculus**:
   `Matrix.expSuperop`, the semigroup law `expSuperop_add`, derivative rules
   `hasDerivAt_expSuperop_apply` and `hasDerivAt_expSuperop_entry`, and the trace-preservation and
   star-preservation characterizations `isTracePreservingMap_expSuperop_iff` and
   `isStarPreservingMap_expSuperop_iff`.
3. **Sufficiency over `ℝ` and `ℂ`**:
   For any skew-Hermitian `K : Matrix n n 𝕜` (`Kᴴ = -K`) and positive semidefinite Kossakowski
   matrix `α : Matrix ι ι 𝕜`, `expSuperop t (commutatorDerivation K + lindbladDissipator α F)` is
   completely positive and trace-preserving for all `0 ≤ t`.
4. **Full GKSL equivalence over `ℂ`**:
   `Matrix.isQuantumChannel_expSuperop_iff_exists_gksl` (and its `2 ≤ Fintype.card n` and
   diagonalized jump-operator corollaries), characterizing generators of quantum-channel
   semigroups on `Matrix n n ℂ` for `[Nonempty n]`, plus `Fin 2` sanity and sharpness witnesses.

## Main declarations

- `Matrix.lindbladTerm`, `Matrix.lindbladTermLinearMap`, `Matrix.lindbladDissipator`,
  `Matrix.commutatorDerivation`, `Matrix.gkslGenerator`.
- `Matrix.expSuperop`, `Matrix.expSuperop_zero`, `Matrix.expSuperop_add`,
  `Matrix.hasDerivAt_expSuperop_apply`, `Matrix.isTracePreservingMap_expSuperop_iff`,
  `Matrix.isStarPreservingMap_expSuperop_iff`.
- `Matrix.isCompletelyPositiveMap_unitaryChannel`,
  `Matrix.isCompletelyPositiveMap_expSuperop_of_lindblad`,
  `Matrix.isTracePreservingMap_expSuperop_of_lindblad`,
  `Matrix.isQuantumChannel_expSuperop_gkslGenerator`.
- `Matrix.isQuantumChannel_expSuperop_iff_exists_gksl`,
  `Matrix.isQuantumChannel_expSuperop_iff_exists_gksl_of_two_le_card`,
  `Matrix.isQuantumChannel_expSuperop_iff_exists_lindblad_jump`.
- `Matrix.exists_gkslGenerator_qubit_witness`,
  `Matrix.exists_isStarPreserving_traceZero_not_cp_expSuperop_fin_two`.

## References

* Michel Berthier, Gabriel Niebel, Edoardo Provenzi, *Markovian dynamics of single-rebit open
  quantum systems with applications to colour perception*, arXiv:2606.08117 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-! ### Section 1: Lindblad Dissipators, Commutator Derivations, and GKSL Generators -/

section Generators

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The off-diagonal **Lindblad dissipator term**
`2 • (F * X * Gᴴ) - (Gᴴ * F * X + X * (Gᴴ * F))` associated with jump matrices
`F, G : Matrix n n 𝕜` acting on `X : Matrix n n 𝕜`. -/
def lindbladTerm (F G X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (2 : 𝕜) • (F * X * Gᴴ) - (Gᴴ * F * X + X * (Gᴴ * F))

/-- Definitional expansion of `Matrix.lindbladTerm`. -/
theorem lindbladTerm_def (F G X : Matrix n n 𝕜) :
    lindbladTerm F G X = (2 : 𝕜) • (F * X * Gᴴ) - (Gᴴ * F * X + X * (Gᴴ * F)) := by rfl

/-- Every Lindblad dissipator term has trace zero. -/
@[simp]
theorem trace_lindbladTerm (F G X : Matrix n n 𝕜) : (lindbladTerm F G X).trace = 0 := by
  rw [lindbladTerm_def, trace_sub, trace_add, trace_smul]
  have h1 : (F * X * Gᴴ).trace = (Gᴴ * F * X).trace := by rw [trace_mul_cycle, Matrix.mul_assoc]
  have h2 : (X * (Gᴴ * F)).trace = (Gᴴ * F * X).trace := trace_mul_comm _ _
  rw [h1, h2, two_smul, sub_self]

/-- Conjugate transpose symmetry of `Matrix.lindbladTerm`:
`(lindbladTerm F G X)ᴴ = lindbladTerm G F Xᴴ`. -/
@[simp]
theorem conjTranspose_lindbladTerm (F G X : Matrix n n 𝕜) :
    (lindbladTerm F G X)ᴴ = lindbladTerm G F Xᴴ := by
  simp only [lindbladTerm_def, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat, ← Matrix.mul_assoc]
  rw [add_comm (Xᴴ * Fᴴ * G) (Fᴴ * G * Xᴴ)]

/-- `Matrix.lindbladTerm F G` bundled as a `𝕜`-linear map on `Matrix n n 𝕜`. -/
def lindbladTermLinearMap (F G : Matrix n n 𝕜) : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := lindbladTerm F G X
  map_add' X Y := by simp only [lindbladTerm_def, Matrix.mul_add, Matrix.add_mul, smul_add]; abel
  map_smul' c X := by
    simp only [lindbladTerm_def, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub,
      smul_add, smul_comm (2 : 𝕜) c]

/-- Definitional expansion of `Matrix.lindbladTermLinearMap`. -/
theorem lindbladTermLinearMap_def (F G : Matrix n n 𝕜) :
    ⇑(lindbladTermLinearMap F G) = lindbladTerm F G := by rfl

/-- Evaluation of `Matrix.lindbladTermLinearMap`. -/
@[simp, grind =]
theorem lindbladTermLinearMap_apply (F G X : Matrix n n 𝕜) :
    lindbladTermLinearMap F G X = lindbladTerm F G X := by rfl

/-- The **Kossakowski–Lindblad dissipator**
`X ↦ ∑ k, ∑ l, α k l • lindbladTerm (F k) (F l) X` associated with coefficient matrix
`α : Matrix ι ι 𝕜` and operator family `F : ι → Matrix n n 𝕜`. -/
def lindbladDissipator {ι : Type*} [Fintype ι] (α : Matrix ι ι 𝕜)
    (F : ι → Matrix n n 𝕜) : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 :=
  ∑ k, ∑ l, α k l • lindbladTermLinearMap (F k) (F l)

/-- Definitional expansion of `Matrix.lindbladDissipator`. -/
theorem lindbladDissipator_def {ι : Type*} [Fintype ι] (α : Matrix ι ι 𝕜)
    (F : ι → Matrix n n 𝕜) :
    lindbladDissipator α F = ∑ k, ∑ l, α k l • lindbladTermLinearMap (F k) (F l) := by rfl

/-- Evaluation of `Matrix.lindbladDissipator` at `X`. -/
@[simp, grind =]
theorem lindbladDissipator_apply {ι : Type*} [Fintype ι] (α : Matrix ι ι 𝕜)
    (F : ι → Matrix n n 𝕜) (X : Matrix n n 𝕜) :
    lindbladDissipator α F X = ∑ k, ∑ l, α k l • lindbladTerm (F k) (F l) X := by
  simp [lindbladDissipator_def, LinearMap.sum_apply]

/-- The Kossakowski–Lindblad dissipator annihilates the trace of every matrix. -/
theorem trace_lindbladDissipator_apply {ι : Type*} [Fintype ι] (α : Matrix ι ι 𝕜)
    (F : ι → Matrix n n 𝕜) (X : Matrix n n 𝕜) :
    (lindbladDissipator α F X).trace = 0 := by
  simp [lindbladDissipator_apply, trace_sum]

/-- When the Kossakowski matrix `α` is Hermitian, `lindbladDissipator α F` is star-preserving. -/
theorem isStarPreservingMap_lindbladDissipator {ι : Type*} [Fintype ι]
    {α : Matrix ι ι 𝕜} (hα : α.IsHermitian) (F : ι → Matrix n n 𝕜) :
    IsStarPreservingMap (lindbladDissipator α F) := by
  intro X
  simp only [lindbladDissipator_apply, conjTranspose_sum, conjTranspose_smul,
    conjTranspose_lindbladTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : star (α l k) = α k l := by simpa [conjTranspose_apply] using congr_fun₂ hα k l
  rw [hentry]

/-- The **commutator derivation** `X ↦ K * X - X * K` associated with `K : Matrix n n 𝕜`. -/
def commutatorDerivation (K : Matrix n n 𝕜) : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := K * X - X * K
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Definitional expansion of `Matrix.commutatorDerivation`. -/
theorem commutatorDerivation_def (K : Matrix n n 𝕜) :
    ⇑(commutatorDerivation K) = fun X ↦ K * X - X * K := by rfl

/-- Evaluation of `Matrix.commutatorDerivation` at `X`. -/
@[simp, grind =]
theorem commutatorDerivation_apply (K X : Matrix n n 𝕜) :
    commutatorDerivation K X = K * X - X * K := by rfl

/-- Every commutator derivation annihilates the trace. -/
theorem trace_commutatorDerivation_apply (K X : Matrix n n 𝕜) :
    (commutatorDerivation K X).trace = 0 := by
  rw [commutatorDerivation_apply, trace_sub, trace_mul_comm K X, sub_self]

/-- For skew-Hermitian `K` (`Kᴴ = -K`), `commutatorDerivation K` is star-preserving. -/
theorem isStarPreservingMap_commutatorDerivation {K : Matrix n n 𝕜} (hK : Kᴴ = -K) :
    IsStarPreservingMap (commutatorDerivation K) := by
  intro X
  simp only [commutatorDerivation_apply, conjTranspose_sub, conjTranspose_mul, hK,
    Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- The **GKSL generator** `X ↦ -I • (H * X - X * H) + lindbladDissipator α F X` on
`Matrix n n ℂ` with Hamiltonian `H`, Kossakowski matrix `α`, and jump operators `F`. -/
def gkslGenerator {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (α : Matrix ι ι ℂ)
    (F : ι → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  -Complex.I • commutatorDerivation H + lindbladDissipator α F

/-- Definitional expansion of `Matrix.gkslGenerator`. -/
theorem gkslGenerator_def {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (α : Matrix ι ι ℂ)
    (F : ι → Matrix n n ℂ) :
    gkslGenerator H α F = -Complex.I • commutatorDerivation H + lindbladDissipator α F := by rfl

/-- Evaluation of `Matrix.gkslGenerator` at `X`. -/
@[simp, grind =]
theorem gkslGenerator_apply {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (α : Matrix ι ι ℂ)
    (F : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    gkslGenerator H α F X = -Complex.I • (H * X - X * H) + lindbladDissipator α F X := by rfl

/-- `gkslGenerator H α F` equals `commutatorDerivation (-Complex.I • H) + lindbladDissipator α F`.
-/
theorem gkslGenerator_eq_commutatorDerivation_add {ι : Type*} [Fintype ι] (H : Matrix n n ℂ)
    (α : Matrix ι ι ℂ) (F : ι → Matrix n n ℂ) :
    gkslGenerator H α F = commutatorDerivation (-Complex.I • H) + lindbladDissipator α F := by
  ext1 X; simp [gkslGenerator_apply, commutatorDerivation_apply, smul_sub]

/-- Every GKSL generator annihilates the trace. -/
theorem trace_gkslGenerator_apply {ι : Type*} [Fintype ι] (H : Matrix n n ℂ)
    (α : Matrix ι ι ℂ) (F : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    (gkslGenerator H α F X).trace = 0 := by
  rw [gkslGenerator_apply, trace_add, trace_smul, trace_sub, trace_mul_comm H X, sub_self,
    smul_zero, zero_add, trace_lindbladDissipator_apply]

/-- When `H` and `α` are Hermitian, `gkslGenerator H α F` is star-preserving. -/
theorem isStarPreservingMap_gkslGenerator {ι : Type*} [Fintype ι] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {α : Matrix ι ι ℂ} (hα : α.IsHermitian) (F : ι → Matrix n n ℂ) :
    IsStarPreservingMap (gkslGenerator H α F) := by
  rw [gkslGenerator_eq_commutatorDerivation_add]
  have hK : (-Complex.I • H)ᴴ = -(-Complex.I • H) := by
    rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, hH.eq, neg_smul,
      neg_neg]
  intro X
  simp only [LinearMap.add_apply, conjTranspose_add,
    isStarPreservingMap_commutatorDerivation hK X, isStarPreservingMap_lindbladDissipator hα F X]

end Generators

/-! ### Section 2: Superoperator Exponentials and Semigroup Calculus -/

section NormedAlgebraHelpers

private lemma exp_add_of_commute_rclike {𝕜 : Type*} [RCLike 𝕜] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] {a b : 𝔸} (h : Commute a b) :
    NormedSpace.exp (a + b) = NormedSpace.exp a * NormedSpace.exp b :=
  NormedSpace.exp_add_of_commute_of_mem_ball h
    ((NormedSpace.expSeries_radius_eq_top 𝕜 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top 𝕜 𝔸).symm ▸ edist_lt_top _ _)

private lemma hasDerivAt_exp_ofReal_smul (𝕜 : Type*) [RCLike 𝕜] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [NormedSpace ℝ 𝔸] [IsScalarTower ℝ 𝕜 𝔸] [CompleteSpace 𝔸]
    (a : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • a))
      (a * NormedSpace.exp ((t : 𝕜) • a)) t := by
  have h1 : HasFDerivAt (fun z : 𝕜 ↦ NormedSpace.exp (z • a))
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (a * NormedSpace.exp ((t : 𝕜) • a))) (t : 𝕜) :=
    (hasDerivAt_exp_smul_const' a (t : 𝕜)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) 1 t := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
  simpa [Function.comp_def] using (h1.restrictScalars ℝ).comp_hasDerivAt t h3

private lemma norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] (u v : 𝔸) {M : ℝ} (hM : 0 ≤ M)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ∀ k : ℕ, 1 ≤ k → ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖u - v‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsplit : u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + (u - v) * v ^ k := by
        simp only [pow_succ']; noncomm_ring
      have hvk : ‖v ^ k‖ ≤ M ^ k :=
        (norm_pow_le' v hk1).trans (pow_le_pow_left₀ (norm_nonneg v) hv k)
      have hpow : M * M ^ (k - 1) = M ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      calc ‖u ^ (k + 1) - v ^ (k + 1)‖
          ≤ ‖u‖ * ‖u ^ k - v ^ k‖ + ‖u - v‖ * ‖v ^ k‖ := by
            rw [hsplit]
            exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ M * ((k : ℝ) * M ^ (k - 1) * ‖u - v‖) + ‖u - v‖ * M ^ k :=
            add_le_add (mul_le_mul hu (ih hk1) (norm_nonneg _) hM)
              (mul_le_mul_of_nonneg_left hvk (norm_nonneg _))
        _ = ((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖ := by
            push_cast; rw [← hpow]; ring

private lemma tendsto_exp_mul_euler_pow_ring (𝕜 : Type*) [RCLike 𝕜] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [NormedAlgebra ℝ 𝔸] [IsScalarTower ℝ 𝕜 𝔸] [CompleteSpace 𝔸]
    (h1_norm : ‖(1 : 𝔸)‖ ≤ 1) (a b : 𝔸) :
    Tendsto (fun m : ℕ ↦
      (NormedSpace.exp (((1 / (m : ℝ) : ℝ) : 𝕜) • a) *
        (1 + ((1 / (m : ℝ) : ℝ) : 𝕜) • b)) ^ m)
      atTop (𝓝 (NormedSpace.exp (a + b))) := by
  let f : ℝ → 𝔸 := fun s ↦ NormedSpace.exp ((s : 𝕜) • a) * (1 + (s : 𝕜) • b)
  let g : ℝ → 𝔸 := fun s ↦ NormedSpace.exp ((s : 𝕜) • (a + b))
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = 1 := by simp [g]
  have hda : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • a)) a 0 := by
    simpa using hasDerivAt_exp_ofReal_smul 𝕜 a 0
  have hdb : HasDerivAt (fun s : ℝ ↦ (1 : 𝔸) + (s : 𝕜) • b) b 0 := by
    have hfun : (fun s : ℝ ↦ (1 : 𝔸) + s • b) = fun s : ℝ ↦ (1 : 𝔸) + (s : 𝕜) • b := by
      ext s; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) s b]
    rw [← hfun]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (1 : 𝔸)
  have hdf : HasDerivAt f (a + b) 0 := by convert hda.mul hdb using 1; simp
  have hdg : HasDerivAt g (a + b) 0 := by
    have hg1 := hasDerivAt_exp_ofReal_smul 𝕜 (a + b) 0
    rwa [RCLike.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one] at hg1
  let C : ℝ := ‖a + b‖ + 1
  have hbound_near (h : ℝ → 𝔸) (hh0 : h 0 = 1) (hdh : HasDerivAt h (a + b) 0) :
      ∀ᶠ s : ℝ in 𝓝 0, ‖h s‖ ≤ Real.exp (C * |s|) := by
    filter_upwards [hdh.hasFDerivAt.isLittleO.bound zero_lt_one] with s hs
    have hs' : ‖h s - 1 - s • (a + b)‖ ≤ |s| := by simpa [hh0, sub_zero] using hs
    have h1 : ‖h s - 1‖ ≤ C * |s| := by
      have ht := norm_add_le (h s - 1 - s • (a + b)) (s • (a + b))
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at ht
      dsimp [C]; linarith
    have h2 : ‖h s‖ ≤ 1 + C * |s| := by
      have ht := norm_add_le (1 : 𝔸) (h s - 1); rw [add_sub_cancel] at ht; linarith
    exact h2.trans (by linarith [Real.add_one_le_exp (C * |s|)])
  have hd_sub : HasDerivAt (fun s : ℝ ↦ f s - g s) 0 0 := by
    have h := hdf.sub hdg; rwa [sub_self] at h
  have hdiff_near {ε' : ℝ} (hε' : 0 < ε') : ∀ᶠ s : ℝ in 𝓝 0, ‖f s - g s‖ ≤ ε' * |s| := by
    filter_upwards [hd_sub.hasFDerivAt.isLittleO.bound hε'] with s hs
    simpa [hf0, hg0, sub_zero] using hs
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' : ℝ := ε / (2 * Real.exp C)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hev := tendsto_one_div_atTop_nhds_zero_nat.eventually
    ((hbound_near f hf0 hdf).and ((hbound_near g hg0 hdg).and (hdiff_near hε')))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hbf, hbg, hbdiff⟩ := hN m (le_of_max_le_left hm)
  have habs : |(1 : ℝ) / (m : ℝ)| = 1 / (m : ℝ) := abs_of_pos (div_pos one_pos hm_pos)
  rw [habs] at hbf hbg hbdiff
  set M : ℝ := Real.exp (C * (1 / (m : ℝ)))
  have hM_pow : M ^ (m - 1) ≤ Real.exp C := by
    calc M ^ (m - 1) ≤ M ^ m :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.sub_le m 1)
      _ = Real.exp ((m : ℝ) * (C * (1 / (m : ℝ)))) := by dsimp [M]; rw [← Real.exp_natCast_mul]
      _ = Real.exp C := by congr 1; field_simp [hm_pos.ne']
  have hexp_pow (z : 𝕜) (k : ℕ) :
      NormedSpace.exp (z • (a + b)) ^ k = NormedSpace.exp (((k : 𝕜) * z) • (a + b)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomm : Commute (((k : 𝕜) * z) • (a + b)) (z • (a + b)) :=
        ((Commute.refl (a + b)).smul_left _).smul_right _
      rw [pow_succ, ih, ← exp_add_of_commute_rclike (𝕜 := 𝕜) hcomm, ← add_smul]
      push_cast; rw [add_one_mul]
  have hg_pow : g (1 / (m : ℝ)) ^ m = NormedSpace.exp (a + b) := by
    dsimp [g]
    have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hexp_pow, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_natCast,
      mul_one_div_cancel hm_ne, one_smul]
  rw [dist_eq_norm, ← hg_pow]
  calc ‖f (1 / (m : ℝ)) ^ m - g (1 / (m : ℝ)) ^ m‖
      ≤ (m : ℝ) * M ^ (m - 1) * ‖f (1 / (m : ℝ)) - g (1 / (m : ℝ))‖ :=
        norm_pow_sub_pow_le _ _ (Real.exp_pos _).le hbf hbg m hm1
    _ ≤ (m : ℝ) * Real.exp C * (ε' * (1 / (m : ℝ))) := by gcongr
    _ = ε / 2 := by dsimp [ε']; field_simp [hm_pos.ne', (Real.exp_pos C).ne']
    _ < ε := half_lt_self hε

end NormedAlgebraHelpers

section ExpSuperop

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **superoperator exponential** `exp (t • L)` of a linear superoperator
`L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜` at time `t : ℝ`. -/
def expSuperop (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 :=
  (NormedSpace.exp ((t : 𝕜) • L.toContinuousLinearMap)).toLinearMap

/-- Definitional expansion of `Matrix.expSuperop`. -/
theorem expSuperop_def (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    expSuperop t L = (NormedSpace.exp ((t : 𝕜) • L.toContinuousLinearMap)).toLinearMap := by rfl

private lemma toCLM_expSuperop (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    (expSuperop t L).toContinuousLinearMap =
      NormedSpace.exp ((t : 𝕜) • L.toContinuousLinearMap) := by
  ext1 X; rfl

/-- At `t = 0`, `expSuperop 0 L` is the identity linear map. -/
@[simp]
theorem expSuperop_zero (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    expSuperop 0 L = LinearMap.id := by ext1 X; simp [expSuperop_def]

/-- Evaluation of `expSuperop 0 L` at `X`. -/
theorem expSuperop_zero_apply (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) (X : Matrix n n 𝕜) :
    expSuperop 0 L X = X := by simp

/-- The exponential of the zero superoperator is the identity map at every time `t`. -/
@[simp]
theorem expSuperop_zero_right (t : ℝ) :
    expSuperop t (0 : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) = LinearMap.id := by
  ext1 X; simp [expSuperop_def]

/-- **One-parameter group law** for `Matrix.expSuperop`:
`expSuperop (s + t) L = (expSuperop s L).comp (expSuperop t L)`. -/
theorem expSuperop_add (s t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    expSuperop (s + t) L = (expSuperop s L).comp (expSuperop t L) := by
  let A := L.toContinuousLinearMap
  have hcomm : Commute ((s : 𝕜) • A) ((t : 𝕜) • A) :=
    ((Commute.refl A).smul_left (s : 𝕜)).smul_right (t : 𝕜)
  have hexp : NormedSpace.exp (((s + t : ℝ) : 𝕜) • A) =
      NormedSpace.exp ((s : 𝕜) • A) * NormedSpace.exp ((t : 𝕜) • A) := by
    rw [RCLike.ofReal_add, add_smul, exp_add_of_commute_rclike (𝕜 := 𝕜) hcomm]
  ext1 X
  exact congrArg (fun f : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 ↦ f X) hexp

/-- Pointwise semigroup evaluation for `Matrix.expSuperop`. -/
theorem expSuperop_add_apply (s t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) (X : Matrix n n 𝕜) :
    expSuperop (s + t) L X = expSuperop s L (expSuperop t L X) := by
  rw [expSuperop_add, LinearMap.comp_apply]

/-- `expSuperop (-t) L` is the left inverse of `expSuperop t L`. -/
@[simp]
theorem expSuperop_neg_comp (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    (expSuperop (-t) L).comp (expSuperop t L) = LinearMap.id := by
  rw [← expSuperop_add, neg_add_cancel, expSuperop_zero]

/-- `expSuperop (-t) L` is the right inverse of `expSuperop t L`. -/
@[simp]
theorem comp_expSuperop_neg (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    (expSuperop t L).comp (expSuperop (-t) L) = LinearMap.id := by
  rw [← expSuperop_add, add_neg_cancel, expSuperop_zero]

/-- Rescaling identity `expSuperop (s * t) L = expSuperop s (t • L)`. -/
theorem expSuperop_mul (s t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    expSuperop (s * t) L = expSuperop s (t • L) := by
  ext1 X
  have hsmul : ((s * t : ℝ) : 𝕜) • L.toContinuousLinearMap =
      (s : 𝕜) • (t • L).toContinuousLinearMap := by
    ext1 Y
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t (L Y), smul_smul, RCLike.ofReal_mul]
  rw [expSuperop_def, expSuperop_def, hsmul]

/-- Natural-number iterate law `expSuperop (m * t) L = (expSuperop t L) ^ m`. -/
theorem expSuperop_nsmul (m : ℕ) (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    expSuperop (m * t) L = (expSuperop t L) ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul, expSuperop_zero, pow_zero]; rfl
  | succ m ih => push_cast; rw [add_one_mul, add_comm, expSuperop_add, ih, pow_succ']; rfl

/-- Every superoperator `L` commutes with its exponential `expSuperop t L`. -/
theorem apply_expSuperop_comm (t : ℝ) (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) (X : Matrix n n 𝕜) :
    L (expSuperop t L X) = expSuperop t L (L X) := by
  let A := L.toContinuousLinearMap
  have hcomm : Commute A (NormedSpace.exp ((t : 𝕜) • A)) :=
    ((Commute.refl A).smul_right (t : 𝕜)).exp_right
  exact congrArg (fun f : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 ↦ f X) hcomm.eq

/-- **Time-derivative of the superoperator semigroup**: `s ↦ expSuperop s L X` has derivative
`L (expSuperop t L X)` at every `t : ℝ`. -/
theorem hasDerivAt_expSuperop_apply (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (X : Matrix n n 𝕜) (t : ℝ) :
    let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    HasDerivAt (fun s : ℝ ↦ expSuperop s L X) (L (expSuperop t L X)) t := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let ev : (Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜) →L[ℝ] Matrix n n 𝕜 :=
    (ContinuousLinearMap.apply 𝕜 (Matrix n n 𝕜) X).restrictScalars ℝ
  have hd := ev.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_ofReal_smul 𝕜 L.toContinuousLinearMap t)
  simpa [ev, Function.comp_def, expSuperop_def] using hd

/-- Entrywise time-derivative of `s ↦ expSuperop s L X i j` at `t : ℝ`. -/
theorem hasDerivAt_expSuperop_entry (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (X : Matrix n n 𝕜) (i j : n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expSuperop s L X i j) (L (expSuperop t L X) i j) t := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let proj : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact proj.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expSuperop_apply L X t)

private lemma eq_expSuperop_of_hasDerivAt_entry (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (y : ℝ → Matrix n n 𝕜)
    (hy : ∀ s i j, HasDerivAt (fun u : ℝ ↦ y u i j) (L (y s) i j) s) (t : ℝ) :
    y t = expSuperop t L (y 0) := by
  have hinv_entry (M : Matrix n n 𝕜) (i j : n) (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ expSuperop (-u) L M i j) (-(L (expSuperop (-s) L M) i j)) s := by
    have hexp_neg (u : ℝ) : expSuperop (-u) L = expSuperop u (-L) := by
      simpa using expSuperop_mul u (-1) L
    simpa only [← hexp_neg, LinearMap.neg_apply, Matrix.neg_apply] using
      hasDerivAt_expSuperop_entry (-L) M i j s
  have hdecomp (Z : Matrix n n 𝕜) : Z = ∑ p : n, ∑ q : n, Z p q • Matrix.single p q (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single Z]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [smul_single, smul_eq_mul, mul_one]
  have happly_decomp (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) (Z : Matrix n n 𝕜) (i j : n) :
      ∑ p : n, ∑ q : n, Z p q * Φ (Matrix.single p q 1) i j = Φ Z i j := by
    conv_rhs => rw [hdecomp Z]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hconst_ij (i j : n) : expSuperop (-t) L (y t) i j = y 0 i j := by
    let φ : ℝ → 𝕜 := fun u ↦
      ∑ p : n, ∑ q : n, y u p q * expSuperop (-u) L (Matrix.single p q 1) i j
    have hφ_deriv (s : ℝ) : HasDerivAt φ 0 s := by
      have hsum : HasDerivAt φ
          (∑ p : n, ∑ q : n,
            (L (y s) p q * expSuperop (-s) L (Matrix.single p q 1) i j +
              y s p q * (-(L (expSuperop (-s) L (Matrix.single p q 1)) i j)))) s :=
        HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦
          (hy s p q).mul (hinv_entry (Matrix.single p q 1) i j s)
      have ht2 : ∑ p : n, ∑ q : n, y s p q * L (expSuperop (-s) L (Matrix.single p q 1)) i j =
          L (expSuperop (-s) L (y s)) i j := happly_decomp (L.comp (expSuperop (-s) L)) (y s) i j
      have hval : (∑ p : n, ∑ q : n,
          (L (y s) p q * expSuperop (-s) L (Matrix.single p q 1) i j +
            y s p q * (-(L (expSuperop (-s) L (Matrix.single p q 1)) i j)))) = 0 := by
        simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          happly_decomp (expSuperop (-s) L) (L (y s)) i j, ht2,
          apply_expSuperop_comm (-s) L (y s), add_neg_cancel]
      rwa [hval] at hsum
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
      (fun s ↦ (hφ_deriv s).deriv) t 0
    dsimp only [φ] at hc
    rwa [happly_decomp (expSuperop (-t) L) (y t) i j,
      happly_decomp (expSuperop (-0) L) (y 0) i j, neg_zero, expSuperop_zero_apply] at hc
  have happ := congrArg (expSuperop t L) (Matrix.ext hconst_ij)
  rw [← LinearMap.comp_apply, comp_expSuperop_neg, LinearMap.id_apply] at happ
  exact happ

private lemma isTracePreservingMap_expSuperop_of_trace_zero
    {L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hL : ∀ Y : Matrix n n 𝕜, (L Y).trace = 0) (t : ℝ) :
    IsTracePreservingMap (expSuperop t L) := by
  intro X
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ (expSuperop u L X).trace) 0 s := by
    have hc : HasDerivAt (fun u : ℝ ↦ ∑ i : n, expSuperop u L X i i)
        (∑ i : n, L (expSuperop s L X) i i) s :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_expSuperop_entry L X i i s
    have htr : ∑ i : n, L (expSuperop s L X) i i = (L (expSuperop s L X)).trace := rfl
    rwa [htr, hL (expSuperop s L X)] at hc
  simpa [Matrix.trace, Matrix.diag] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Trace-preservation characterization for dynamical semigroups**: `expSuperop t L` is
trace-preserving for all `t ≥ 0` if and only if `(L X).trace = 0` for all `X`. -/
theorem isTracePreservingMap_expSuperop_iff (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    (∀ t : ℝ, 0 ≤ t → IsTracePreservingMap (expSuperop t L)) ↔
      ∀ X : Matrix n n 𝕜, (L X).trace = 0 := by
  refine ⟨fun h X ↦ ?_, fun hL t _ ↦ isTracePreservingMap_expSuperop_of_trace_zero hL t⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (expSuperop s L X).trace) (L X).trace 0 := by
    simpa [Matrix.trace, Matrix.diag] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_expSuperop_entry L X i i 0
  have hd_zero : HasDerivWithinAt (fun s : ℝ ↦ (expSuperop s L X).trace) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) X.trace).congr (fun s hs ↦ h s hs X) (h 0 le_rfl X)
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  exact (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hd_zero.derivWithin hu)

/-- **Star-preservation characterization for dynamical semigroups**: `expSuperop t L` is
star-preserving for all `t ≥ 0` if and only if `L` is star-preserving. -/
theorem isStarPreservingMap_expSuperop_iff (L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    (∀ t : ℝ, 0 ≤ t → IsStarPreservingMap (expSuperop t L)) ↔ IsStarPreservingMap L := by
  have hstar_deriv (Y : Matrix n n 𝕜) (i j : n) (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ (expSuperop u L Y)ᴴ i j) ((L (expSuperop s L Y))ᴴ i j) s := by
    let hconj : 𝕜 →L[ℝ] 𝕜 := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap
    simpa [Function.comp_def, conjTranspose_apply, hconj] using
      hconj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expSuperop_entry L Y j i s)
  refine ⟨fun h X ↦ ?_, fun hL t _ X ↦ ?_⟩
  · ext i j
    have hd1 : HasDerivAt (fun s : ℝ ↦ expSuperop s L Xᴴ i j) (L Xᴴ i j) 0 := by
      simpa using hasDerivAt_expSuperop_entry L Xᴴ i j 0
    have hd2 : HasDerivAt (fun s : ℝ ↦ (expSuperop s L X)ᴴ i j) ((L X)ᴴ i j) 0 := by
      simpa using hstar_deriv X i j 0
    have hw2 : HasDerivWithinAt (fun s : ℝ ↦ expSuperop s L Xᴴ i j) ((L X)ᴴ i j) (Set.Ici 0) 0 :=
      hd2.hasDerivWithinAt.congr (fun s hs ↦ congr_fun₂ (h s hs X) i j)
        (congr_fun₂ (h 0 le_rfl X) i j)
    have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    exact (hd1.hasDerivWithinAt.derivWithin hu).symm.trans (hw2.derivWithin hu)
  · let g : ℝ → Matrix n n 𝕜 := fun u ↦ expSuperop u L Xᴴ - (expSuperop u L X)ᴴ
    have hg (s : ℝ) (i j : n) : HasDerivAt (fun u : ℝ ↦ g u i j) (L (g s) i j) s := by
      have hsub := (hasDerivAt_expSuperop_entry L Xᴴ i j s).sub (hstar_deriv X i j s)
      have hrhs : L (expSuperop s L Xᴴ) i j - (L (expSuperop s L X))ᴴ i j = L (g s) i j := by
        rw [← hL (expSuperop s L X)]; simp [g, map_sub]
      rwa [hrhs] at hsub
    have hsol := eq_expSuperop_of_hasDerivAt_entry L g hg t
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, map_zero] at hsol; exact sub_eq_zero.mp hsol

end ExpSuperop

/-! ### Section 3: Sufficiency of GKSL / Lindblad Structure over `ℝ` and `ℂ` -/

section Sufficiency

section CPAlgebra

variable {𝕜 m n p : Type*} [RCLike 𝕜]

private lemma isCompletelyPositiveMap_id :
    IsCompletelyPositiveMap (LinearMap.id : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :=
  fun k _ hX ↦ by simpa only [idTensorMap_id, LinearMap.id_apply] using hX

private lemma isCompletelyPositiveMap_comp
    {Ψ : Matrix n n 𝕜 →ₗ[𝕜] Matrix p p 𝕜} {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΨ : IsCompletelyPositiveMap Ψ) (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (Ψ.comp Φ) :=
  fun k _ hX ↦ by rw [idTensorMap_comp, LinearMap.comp_apply]; exact hΨ k (hΦ k hX)

private lemma isCompletelyPositiveMap_add
    {Φ Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) (hΨ : IsCompletelyPositiveMap Ψ) :
    IsCompletelyPositiveMap (Φ + Ψ) :=
  fun k X hX ↦ (show idTensorMap (Fin k) (Φ + Ψ) X = idTensorMap (Fin k) Φ X +
    idTensorMap (Fin k) Ψ X by ext; rfl) ▸ (hΦ k hX).add (hΨ k hX)

private lemma isCompletelyPositiveMap_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (c • Φ) :=
  fun k X hX ↦ (show idTensorMap (Fin k) (c • Φ) X = c • idTensorMap (Fin k) Φ X by ext; rfl) ▸
    (hΦ k hX).smul hc

private lemma isCompletelyPositiveMap_pow {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) (r : ℕ) : IsCompletelyPositiveMap (Φ ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact isCompletelyPositiveMap_id
  | succ r ih => rw [pow_succ']; exact isCompletelyPositiveMap_comp hΦ ih

/-- Every congruence superoperator `unitaryChannel U` (`X ↦ U * X * Uᴴ`) is completely positive
over `[RCLike 𝕜]` (without any unitarity or isometry assumption on `U`). -/
theorem isCompletelyPositiveMap_unitaryChannel [Fintype m] [Finite n]
    (U : Matrix n m 𝕜) : IsCompletelyPositiveMap (unitaryChannel U) := by
  intro k X hX
  have hleft (a d : Fin k) (i : n) (q : m) :
      (((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ U) * X) (a, i) (d, q) =
        ∑ p : m, U i p * X (a, p) (d, q) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]; · simp
    · intro c _ hca; simp [hca.symm]
    · simp
  have hconj : idTensorMap (Fin k) (unitaryChannel U) X =
      ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ U) * X * ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ U)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [idTensorMap_apply, unitaryChannel_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      hleft, conjTranspose_apply, kronecker_apply, Matrix.one_apply, submatrix_apply]
    rw [Finset.sum_eq_single b]; · simp [Finset.sum_mul, mul_assoc]
    · intro d _ hdb; simp [hdb.symm]
    · simp
  rw [hconj]; exact hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ U)

private lemma isCompletelyPositiveMap_krausChannel {ι : Type*} [Fintype ι] [Fintype m] [Finite n]
    (K : ι → Matrix n m 𝕜) : IsCompletelyPositiveMap (krausChannel K) := by
  intro k X hX
  have hsum : idTensorMap (Fin k) (krausChannel K) X =
      ∑ r, idTensorMap (Fin k) (unitaryChannel (K r)) X := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
  rw [hsum]; exact posSemidef_sum _ fun r _ ↦ isCompletelyPositiveMap_unitaryChannel (K r) k hX

private lemma isCompletelyPositiveMap_of_entry_tendsto
    {Φseq : ℕ → Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜} {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hlim : ∀ Y i j, Tendsto (fun m ↦ Φseq m Y i j) atTop (𝓝 (Φ Y i j)))
    (hcp : ∀ m, IsCompletelyPositiveMap (Φseq m)) : IsCompletelyPositiveMap Φ := by
  intro k X hX
  have hconv : Tendsto (fun m ↦ idTensorMap (Fin k) (Φseq m) X) atTop
      (𝓝 (idTensorMap (Fin k) Φ X)) :=
    tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ by
      simp only [idTensorMap_apply]; exact hlim (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hconv
    (Eventually.of_forall fun m ↦ hcp m k hX)

end CPAlgebra

section SemigroupSplit

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private def leftRightMul (G : Matrix n n 𝕜) : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := G * X + X * Gᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add]

private lemma hasDerivAt_matrix_exp_entry (G : Matrix n n 𝕜) (i j : n) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • G) i j)
      ((G * NormedSpace.exp (s • G)) i j) s := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let proj : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : 𝕜) • G) i j)
      ((G * NormedSpace.exp ((s : 𝕜) • G)) i j) s :=
    proj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_ofReal_smul 𝕜 G s)
  have hfun : (fun u : ℝ ↦ NormedSpace.exp ((u : 𝕜) • G) i j) =
      fun u : ℝ ↦ NormedSpace.exp (u • G) i j := by
    ext u; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) u G]
  rwa [hfun, ← RCLike.real_smul_eq_coe_smul (K := 𝕜) s G] at hd

private lemma expSuperop_leftRightMul (t : ℝ) (G : Matrix n n 𝕜) :
    expSuperop t (leftRightMul G) = unitaryChannel (NormedSpace.exp (t • G)) := by
  ext1 X
  let y : ℝ → Matrix n n 𝕜 := fun u ↦ NormedSpace.exp (u • G) * X * (NormedSpace.exp (u • G))ᴴ
  have hy_deriv (s : ℝ) (i j : n) :
      HasDerivAt (fun u : ℝ ↦ y u i j) (leftRightMul G (y s) i j) s := by
    let hconj : 𝕜 →L[ℝ] 𝕜 := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap
    have hstar (p q : n) : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • G))ᴴ p q)
        (((NormedSpace.exp (s • G))ᴴ * Gᴴ) p q) s := by
      have hc := hconj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_matrix_exp_entry G q p s)
      have hrhs : star ((G * NormedSpace.exp (s • G)) q p) =
          ((NormedSpace.exp (s • G))ᴴ * Gᴴ) p q := by rw [← conjTranspose_apply, conjTranspose_mul]
      simpa only [Function.comp_def, hconj, RCLike.conjCLE_apply, ContinuousLinearEquiv.coe_coe,
        ← RCLike.star_def, conjTranspose_apply, hrhs] using hc
    have hprod := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        ((hasDerivAt_matrix_exp_entry G i k s).mul_const (X k l)).mul (hstar l j)
    have hlhs_eq (u : ℝ) : y u i j =
        ∑ k : n, ∑ l : n, NormedSpace.exp (u • G) i k * X k l * (NormedSpace.exp (u • G))ᴴ l j := by
      simp only [y, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have ht1 : ∑ k : n, ∑ l : n,
        (G * NormedSpace.exp (s • G)) i k * X k l * (NormedSpace.exp (s • G))ᴴ l j =
          (G * y s) i j := by
      rw [show G * y s = (G * NormedSpace.exp (s • G)) * X * (NormedSpace.exp (s • G))ᴴ by
        simp [y, Matrix.mul_assoc]]
      simp only [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
    have ht2 : ∑ k : n, ∑ l : n,
        NormedSpace.exp (s • G) i k * X k l * (((NormedSpace.exp (s • G))ᴴ * Gᴴ) l j) =
          (y s * Gᴴ) i j := by
      rw [show y s * Gᴴ = NormedSpace.exp (s • G) * X * ((NormedSpace.exp (s • G))ᴴ * Gᴴ) by
        simp [y, Matrix.mul_assoc]]
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    have hrhs_eq : (∑ k : n, ∑ l : n,
        ((G * NormedSpace.exp (s • G)) i k * X k l * (NormedSpace.exp (s • G))ᴴ l j +
          NormedSpace.exp (s • G) i k * X k l * (((NormedSpace.exp (s • G))ᴴ * Gᴴ) l j))) =
        leftRightMul G (y s) i j := by simp only [Finset.sum_add_distrib, ht1, ht2]; rfl
    simpa only [Pi.mul_apply, ← hlhs_eq, hrhs_eq] using hprod
  have hsol := eq_expSuperop_of_hasDerivAt_entry (leftRightMul G) y hy_deriv t
  have hy0 : y 0 = X := by simp [y]
  rw [hy0] at hsol; exact hsol.symm

/-- **Sufficiency of Lindblad form for complete positivity** (over `ℝ` or `ℂ`):
for any skew-Hermitian `K : Matrix n n 𝕜` (`Kᴴ = -K`), positive semidefinite Kossakowski matrix
`α : Matrix ι ι 𝕜`, and jump operators `F : ι → Matrix n n 𝕜`, the semigroup
`expSuperop t (commutatorDerivation K + lindbladDissipator α F)` is completely positive for all
`0 ≤ t`. -/
theorem isCompletelyPositiveMap_expSuperop_of_lindblad {ι : Type*} [Fintype ι]
    {K : Matrix n n 𝕜} (hK : Kᴴ = -K) {α : Matrix ι ι 𝕜} (hα : α.PosSemidef)
    (F : ι → Matrix n n 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    IsCompletelyPositiveMap (expSuperop t (commutatorDerivation K + lindbladDissipator α F)) := by
  classical
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let clmAlgReal : NormedAlgebra ℝ (Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜) :=
    { algebraMap :=
        { toFun := fun r ↦ (r : 𝕜) • (1 : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜)
          map_one' := by simp
          map_mul' := fun r s ↦ by
            ext1 Y; change (((r * s : ℝ) : 𝕜) • Y) = (r : 𝕜) • (s : 𝕜) • Y
            rw [smul_smul, RCLike.ofReal_mul]
          map_zero' := by simp
          map_add' := fun r s ↦ by ext1 Y; simp [add_smul] }
      commutes' := fun r f ↦ by ext1 Y; simp
      smul_def' := fun r f ↦ by
        ext1 Y; exact RCLike.real_smul_eq_coe_smul (K := 𝕜) r (f Y)
      norm_smul_le := norm_smul_le }
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hα.nonneg
  let M : ι → Matrix n n 𝕜 := fun m ↦ ∑ k, star (B m k) • F k
  let R : Matrix n n 𝕜 := ∑ m, (M m)ᴴ * M m
  have hR_herm : Rᴴ = R := by simp [R, conjTranspose_sum]
  have hα_entry (k l : ι) : α k l = ∑ m, star (B m k) * B m l := by
    simpa [star_eq_conjTranspose, Matrix.mul_apply] using congr_fun₂ hB k l
  have hreord (g : ι → ι → Matrix n n 𝕜) :
      ∑ m, ∑ k, ∑ l, (star (B m k) * B m l) • g k l = ∑ k, ∑ l, α k l • g k l := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul, ← hα_entry k l]
  have hjump (X : Matrix n n 𝕜) :
      ∑ k, ∑ l, α k l • (F k * X * (F l)ᴴ) = ∑ m, M m * X * (M m)ᴴ := by
    rw [← hreord (fun k l ↦ F k * X * (F l)ᴴ)]; symm
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [M, conjTranspose_sum, conjTranspose_smul, star_star, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (B m l)]
  have hR_eq : R = ∑ k, ∑ l, α k l • ((F l)ᴴ * F k) := by
    rw [← hreord (fun k l ↦ (F l)ᴴ * F k)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [M, conjTranspose_sum, conjTranspose_smul, star_star, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  let A_op : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 := leftRightMul (K - R)
  let B_op : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 := (2 : ℝ) • krausChannel M
  have hsplit : commutatorDerivation K + lindbladDissipator α F = A_op + B_op := by
    ext1 X
    have hA : A_op X = (K * X - X * K) - (R * X + X * R) := by
      simp only [A_op, leftRightMul, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sub, hK,
        hR_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg]; abel
    have hB_apply : B_op X = (2 : 𝕜) • ∑ k, ∑ l, α k l • (F k * X * (F l)ᴴ) := by
      change (2 : ℝ) • krausChannel M X = _
      rw [krausChannel_apply, ← hjump X, RCLike.real_smul_eq_coe_smul (K := 𝕜) 2]; push_cast; rfl
    have hanti : R * X + X * R = ∑ k, ∑ l, α k l • ((F l)ᴴ * F k * X + X * ((F l)ᴴ * F k)) := by
      simp only [hR_eq, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        ← Finset.sum_add_distrib, ← smul_add, Matrix.mul_assoc]
    simp only [LinearMap.add_apply, commutatorDerivation_apply, lindbladDissipator_apply,
      lindbladTerm_def, hA, hB_apply, hanti, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
      smul_comm (2 : 𝕜)]
    abel
  rw [hsplit]
  let a : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 := (t • A_op).toContinuousLinearMap
  let b : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 := (t • B_op).toContinuousLinearMap
  let Φseq : ℕ → Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 := fun m ↦
    (NormedSpace.exp (((1 / (m : ℝ) : ℝ) : 𝕜) • a) * (1 + ((1 / (m : ℝ) : ℝ) : 𝕜) • b)) ^ m
  have hlim : Tendsto Φseq atTop (𝓝 ((expSuperop t (A_op + B_op)).toContinuousLinearMap)) := by
    have hab : a + b = (t : 𝕜) • (A_op + B_op).toContinuousLinearMap := by
      ext1 Y; change t • A_op Y + t • B_op Y = (t : 𝕜) • (A_op Y + B_op Y)
      rw [← smul_add, RCLike.real_smul_eq_coe_smul (K := 𝕜) t (A_op Y + B_op Y)]
    rw [toCLM_expSuperop, ← hab]
    exact tendsto_exp_mul_euler_pow_ring 𝕜 ContinuousLinearMap.norm_id_le a b
  have hlim_entry (Y : Matrix n n 𝕜) (i j : n) :
      Tendsto (fun m ↦ (Φseq m).toLinearMap Y i j) atTop
        (𝓝 (expSuperop t (A_op + B_op) Y i j)) := by
    have hev := ((ContinuousLinearMap.apply 𝕜 (Matrix n n 𝕜) Y).continuous.tendsto _).comp hlim
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hev i) j
  have hcp_seq (m : ℕ) : IsCompletelyPositiveMap (Φseq m).toLinearMap := by
    have hA_cp : IsCompletelyPositiveMap
        (NormedSpace.exp (((1 / (m : ℝ) : ℝ) : 𝕜) • a)).toLinearMap := by
      have heq : (NormedSpace.exp (((1 / (m : ℝ) : ℝ) : 𝕜) • a)).toLinearMap =
          expSuperop ((1 / (m : ℝ)) * t) A_op := by
        have hsmul : ((1 / (m : ℝ) : ℝ) : 𝕜) • a =
            (((1 / (m : ℝ)) * t : ℝ) : 𝕜) • A_op.toContinuousLinearMap := by
          ext1 Z
          simp only [a, smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t (A_op Z), smul_smul, RCLike.ofReal_mul]
        rw [expSuperop_def, hsmul]
      rw [heq, expSuperop_leftRightMul]; exact isCompletelyPositiveMap_unitaryChannel _
    have hB_cp : IsCompletelyPositiveMap ((1 : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜) +
        ((1 / (m : ℝ) : ℝ) : 𝕜) • b).toLinearMap := by
      have heq : ((1 : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜) +
          ((1 / (m : ℝ) : ℝ) : 𝕜) • b).toLinearMap =
          LinearMap.id + (((1 / (m : ℝ)) * t * 2) • krausChannel M) := by
        ext1 Y
        change Y + ((1 / (m : ℝ) : ℝ) : 𝕜) • t • (2 : ℝ) • krausChannel M Y =
          Y + ((1 / (m : ℝ)) * t * 2) • krausChannel M Y
        rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) (1 / (m : ℝ)) _, smul_smul, smul_smul]
      rw [heq]
      exact isCompletelyPositiveMap_add isCompletelyPositiveMap_id
        (isCompletelyPositiveMap_smul_of_nonneg (by positivity)
          (isCompletelyPositiveMap_krausChannel M))
    have hpow (U : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜) (k : ℕ) :
        (U ^ k).toLinearMap = U.toLinearMap ^ k := by
      induction k with
      | zero => rfl
      | succ k ihk => rw [pow_succ', pow_succ', ← ihk]; rfl
    rw [hpow _ m]
    exact isCompletelyPositiveMap_pow (isCompletelyPositiveMap_comp hA_cp hB_cp) m
  exact isCompletelyPositiveMap_of_entry_tendsto hlim_entry hcp_seq

/-- **Trace-preservation of Lindblad semigroups** (over `ℝ` or `ℂ`): for any `K : Matrix n n 𝕜`,
`α : Matrix ι ι 𝕜`, and `F : ι → Matrix n n 𝕜`,
`expSuperop t (commutatorDerivation K + lindbladDissipator α F)` is trace-preserving for all
`t : ℝ`. -/
theorem isTracePreservingMap_expSuperop_of_lindblad {ι : Type*} [Fintype ι]
    (K : Matrix n n 𝕜) (α : Matrix ι ι 𝕜) (F : ι → Matrix n n 𝕜) (t : ℝ) :
    IsTracePreservingMap (expSuperop t (commutatorDerivation K + lindbladDissipator α F)) :=
  isTracePreservingMap_expSuperop_of_trace_zero
    (fun Y ↦ by
      rw [LinearMap.add_apply, trace_add, trace_commutatorDerivation_apply,
        trace_lindbladDissipator_apply, add_zero]) t

/-- **Sufficiency for complex GKSL generators**: for any Hermitian Hamiltonian `H : Matrix n n ℂ`
and positive semidefinite Kossakowski matrix `α : Matrix ι ι ℂ`,
`expSuperop t (gkslGenerator H α F)` is a quantum channel for all `0 ≤ t`. -/
theorem isQuantumChannel_expSuperop_gkslGenerator {ι : Type*} [Fintype ι]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {α : Matrix ι ι ℂ} (hα : α.PosSemidef)
    (F : ι → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    IsQuantumChannel (expSuperop t (gkslGenerator H α F)) := by
  rw [gkslGenerator_eq_commutatorDerivation_add, isQuantumChannel_iff]
  have hK : (-Complex.I • H)ᴴ = -(-Complex.I • H) := by
    rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, hH.eq, neg_smul,
      neg_neg]
  exact ⟨isCompletelyPositiveMap_expSuperop_of_lindblad hK hα F ht,
    isTracePreservingMap_expSuperop_of_lindblad (-Complex.I • H) α F t⟩

end SemigroupSplit

end Sufficiency

/-! ### Section 4: Full GKSL Equivalence Theorem over `ℂ` -/

section GKSLEquivalence

section Helpers

private def matEuclEquiv {n : Type*} : Matrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun A := WithLp.toLp 2 fun p : n × n ↦ A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma inner_matEuclEquiv {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ⟪matEuclEquiv A, matEuclEquiv B⟫_ℂ = (Aᴴ * B).trace := by
  simp only [matEuclEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
    RCLike.inner_apply', Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]

private lemma exists_traceless_orthonormal_basis {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] :
    ∃ F : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ,
      (∀ k, (F k).trace = 0) ∧
      (∀ k l, (F k * (F l)ᴴ).trace = if k = l then 1 else 0) ∧
      ∀ Y : Matrix n n ℂ,
        Y = ((Fintype.card n : ℂ)⁻¹ * Y.trace) • (1 : Matrix n n ℂ) +
          ∑ k : Fin (Fintype.card n ^ 2 - 1), ((F k)ᴴ * Y).trace • F k := by
  let u₁ : EuclideanSpace ℂ (n × n) := matEuclEquiv (1 : Matrix n n ℂ)
  have hu₁_ne : u₁ ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    intro h0
    have h1 : (matEuclEquiv.symm u₁) i₀ i₀ = (matEuclEquiv.symm 0) i₀ i₀ := by rw [h0]
    simp [u₁] at h1
  let S : Submodule ℂ (EuclideanSpace ℂ (n × n)) := Submodule.span ℂ {u₁}
  have hfinS : Module.finrank ℂ S = 1 := finrank_span_singleton hu₁_ne
  have hfinE : Module.finrank ℂ (EuclideanSpace ℂ (n × n)) = Fintype.card n ^ 2 := by
    rw [finrank_euclideanSpace, Fintype.card_prod, sq]
  have hdim : Module.finrank ℂ Sᗮ = Fintype.card n ^ 2 - 1 := by
    have hsum := S.finrank_add_finrank_orthogonal
    rw [hfinS, hfinE] at hsum; omega
  let bS : OrthonormalBasis (Fin (Fintype.card n ^ 2 - 1)) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hdim)
  let F : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ := fun k ↦ matEuclEquiv.symm (bS k).val
  have hF_eucl (k : Fin (Fintype.card n ^ 2 - 1)) : matEuclEquiv (F k) = (bS k).val :=
    matEuclEquiv.apply_symm_apply _
  have hF_tr (k : Fin (Fintype.card n ^ 2 - 1)) : (F k).trace = 0 := by
    have horth : ⟪u₁, (bS k).val⟫_ℂ = 0 := (bS k).property u₁ (Submodule.mem_span_singleton_self u₁)
    rw [← hF_eucl k, inner_matEuclEquiv, conjTranspose_one, Matrix.one_mul] at horth
    exact horth
  have hF_on (k l : Fin (Fintype.card n ^ 2 - 1)) :
      (F k * (F l)ᴴ).trace = if k = l then 1 else 0 := by
    rw [trace_mul_comm, ← inner_matEuclEquiv, hF_eucl l, hF_eucl k, ← Submodule.coe_inner]
    convert orthonormal_iff_ite.mp bS.orthonormal l k using 1; exact if_congr eq_comm rfl rfl
  refine ⟨F, hF_tr, hF_on, fun Y ↦ ?_⟩
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Y₀ : Matrix n n ℂ := ((Fintype.card n : ℂ)⁻¹ * Y.trace) • (1 : Matrix n n ℂ)
  have hYperp_mem : matEuclEquiv (Y - Y₀) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_matEuclEquiv, Matrix.mul_one,
      trace_conjTranspose, star_eq_zero, trace_sub, trace_smul, trace_one, smul_eq_mul, mul_assoc,
      mul_comm Y.trace, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul, sub_self]
  let y_perp : Sᗮ := ⟨matEuclEquiv (Y - Y₀), hYperp_mem⟩
  have hval := congrArg (fun z : Sᗮ ↦ matEuclEquiv.symm z.val) (bS.sum_repr' y_perp)
  simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul,
    LinearEquiv.symm_apply_apply, y_perp] at hval
  have hcoeff (k : Fin (Fintype.card n ^ 2 - 1)) :
      ⟪bS k, (⟨matEuclEquiv (Y - Y₀), hYperp_mem⟩ : Sᗮ)⟫_ℂ = ((F k)ᴴ * Y).trace := by
    rw [Submodule.coe_inner, ← hF_eucl k, inner_matEuclEquiv, Matrix.mul_sub, trace_sub,
      Matrix.mul_smul, trace_smul, Matrix.mul_one, trace_conjTranspose, hF_tr k, star_zero,
      smul_zero, sub_zero]
  exact eq_add_of_sub_eq' (by rw [← hval]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k])

private def bellVec {n : Type*} [DecidableEq n] : n × n → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0

private def choiState {n : Type*} [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  vecMulVec bellVec (star bellVec)

private lemma choiState_posSemidef {n : Type*} [Finite n] [DecidableEq n] :
    (choiState (n := n)).PosSemidef :=
  posSemidef_vecMulVec_self_star bellVec

private lemma choiState_submatrix {n : Type*} [DecidableEq n] (i j : n) :
    (choiState (n := n)).submatrix (i, ·) (j, ·) = Matrix.single i j 1 := by
  ext a b
  simp only [choiState, submatrix_apply, vecMulVec_apply, bellVec, Pi.star_apply,
    Matrix.single_apply]
  by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hia, hjb]

private lemma idTensorMap_choiState_apply {n : Type*} [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (i a j b : n) :
    idTensorMap n Φ choiState (i, a) (j, b) = Φ (Matrix.single i j 1) a b := by
  rw [idTensorMap_apply, choiState_submatrix]

private def matVec {n : Type*} (A : Matrix n n ℂ) : n × n → ℂ := fun p ↦ A p.2 p.1

private lemma star_bellVec_dotProduct_matVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : star bellVec ⬝ᵥ matVec A = A.trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, bellVec, matVec, Matrix.trace,
    Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · simp

private lemma re_dotProduct_choi_nonneg_of_cp {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcp : ∀ t : ℝ, 0 ≤ t → IsCompletelyPositiveMap (expSuperop t L))
    {w : n × n → ℂ} (hw : star bellVec ⬝ᵥ w = 0) :
    0 ≤ RCLike.re (star w ⬝ᵥ (idTensorMap n L choiState *ᵥ w)) := by
  let q : ℝ → ℝ := fun s ↦ RCLike.re (star w ⬝ᵥ (idTensorMap n (expSuperop s L) choiState *ᵥ w))
  have hchoi_mulVec : choiState *ᵥ w = 0 := by
    ext p
    simp only [choiState, mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
      Pi.zero_apply]
    change bellVec p * (star bellVec ⬝ᵥ w) = 0; rw [hw, mul_zero]
  have hq0 : q 0 = 0 := by simp [q, expSuperop_zero, idTensorMap_id, hchoi_mulVec]
  have hq_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ q s :=
    ((hcp s hs).isPositiveMap_idTensorMap n choiState_posSemidef).re_dotProduct_nonneg w
  have hexpand (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
      RCLike.re (star w ⬝ᵥ (idTensorMap n Φ choiState *ᵥ w)) =
        ∑ p : n × n, ∑ r : n × n,
          RCLike.re (star (w p) * Φ (Matrix.single p.1 r.1 1) p.2 r.2 * w r) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, map_sum, mul_assoc]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Pi.star_apply, idTensorMap_choiState_apply]
  have hq_deriv : HasDerivAt q (RCLike.re (star w ⬝ᵥ (idTensorMap n L choiState *ᵥ w))) 0 := by
    have hterm (p r : n × n) : HasDerivAt
        (fun s : ℝ ↦ RCLike.re
          (star (w p) * expSuperop s L (Matrix.single p.1 r.1 1) p.2 r.2 * w r))
        (RCLike.re (star (w p) * L (Matrix.single p.1 r.1 1) p.2 r.2 * w r)) 0 := by
      have hd1 := ((hasDerivAt_expSuperop_entry L (Matrix.single p.1 r.1 1) p.2 r.2 0).const_mul
        (star (w p))).mul_const (w r)
      simpa [Function.comp_def] using (RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivAt 0 hd1
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hterm p r
    rw [← hexpand L] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hexpand (expSuperop s L))
  have hlim : Tendsto (slope q 0) (𝓝[>] 0)
      (𝓝 (RCLike.re (star w ⬝ᵥ (idTensorMap n L choiState *ᵥ w)))) :=
    (hasDerivAt_iff_tendsto_slope.mp hq_deriv).mono_left
      (nhdsWithin_mono 0 fun x (hx : (0 : ℝ) < x) ↦ hx.ne')
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [slope_def_field, hq0, sub_zero, sub_zero]; exact div_nonneg (hq_nonneg hs.le) hs.le

end Helpers

/-- **Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) Theorem**:
on a nonempty finite index type `n`, a `ℂ`-linear superoperator
`L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` generates a semigroup `(expSuperop t L)_{t ≥ 0}` of quantum
channels if and only if there exist a traceless Hermitian Hamiltonian `H : Matrix n n ℂ`, a
traceless Hilbert–Schmidt orthonormal family `F : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ`,
and a positive semidefinite Kossakowski matrix `α` such that `L = gkslGenerator H α F`. -/
theorem isQuantumChannel_expSuperop_iff_exists_gksl {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∀ t : ℝ, 0 ≤ t → IsQuantumChannel (expSuperop t L)) ↔
      ∃ (H : Matrix n n ℂ) (F : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ)
        (α : Matrix (Fin (Fintype.card n ^ 2 - 1)) (Fin (Fintype.card n ^ 2 - 1)) ℂ),
        H.IsHermitian ∧ H.trace = 0 ∧ (∀ k, (F k).trace = 0) ∧
          (∀ k l, (F k * (F l)ᴴ).trace = if k = l then 1 else 0) ∧
          α.PosSemidef ∧ L = gkslGenerator H α F := by
  refine ⟨fun hch ↦ ?_, ?_⟩
  · rcases exists_traceless_orthonormal_basis (n := n) with ⟨F, hF_tr, hF_on, hF_span⟩
    have htp : ∀ X, (L X).trace = 0 :=
      (isTracePreservingMap_expSuperop_iff L).mp fun t ht ↦ (hch t ht).2
    have hstarL : IsStarPreservingMap L :=
      (isStarPreservingMap_expSuperop_iff L).mp fun t ht ↦ (hch t ht).isStarPreservingMap
    let d : ℕ := Fintype.card n
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let c₀ : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹
    have hc₀_star : star c₀ = c₀ := by simp [c₀]
    have hc₀_sq : c₀ * c₀ = (d : ℂ)⁻¹ := by
      dsimp [c₀]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
    let G : Option (Fin (d ^ 2 - 1)) → Matrix n n ℂ :=
      fun μ ↦ Option.elim μ (c₀ • (1 : Matrix n n ℂ)) F
    have hG_span (Y : Matrix n n ℂ) : Y = ∑ μ, ((G μ)ᴴ * Y).trace • G μ := by
      rw [Fintype.sum_option]
      have hnone : ((G none)ᴴ * Y).trace • G none =
          ((d : ℂ)⁻¹ * Y.trace) • (1 : Matrix n n ℂ) := by
        simp only [G, Option.elim_none, conjTranspose_smul, hc₀_star, conjTranspose_one,
          Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_smul, smul_eq_mul]
        rw [mul_comm c₀ Y.trace, mul_assoc, hc₀_sq, mul_comm Y.trace]
      rw [hnone]; exact hF_span Y
    let J : Matrix (n × n) (n × n) ℂ := idTensorMap n L choiState
    have hJ_herm : J.IsHermitian := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [J, conjTranspose_apply, idTensorMap_choiState_apply]
      have hs : star (L (Matrix.single j i 1) b a) = (L (Matrix.single j i 1))ᴴ a b := rfl
      rw [hs, ← hstarL (Matrix.single j i 1), conjTranspose_single, star_one]
    let γ : Option (Fin (d ^ 2 - 1)) → Option (Fin (d ^ 2 - 1)) → ℂ :=
      fun μ ν ↦ star (matVec (G μ)) ⬝ᵥ (J *ᵥ matVec (G ν))
    have hγ_star (μ ν : Option (Fin (d ^ 2 - 1))) : star (γ μ ν) = γ ν μ := by
      rw [show γ μ ν = star (matVec (G μ)) ⬝ᵥ (J *ᵥ matVec (G ν)) from rfl,
        star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hJ_herm.eq]
    have hvec_basis (p : n × n) :
        Pi.single p (1 : ℂ) = ∑ μ, star (matVec (G μ) p) • matVec (G μ) := by
      have hW := hG_span (Matrix.single p.2 p.1 1)
      have htr (μ : Option (Fin (d ^ 2 - 1))) :
          ((G μ)ᴴ * Matrix.single p.2 p.1 1).trace = star (matVec (G μ) p) := by
        rw [Matrix.trace_mul_comm, Matrix.trace_single_mul]; simp [matVec]
      ext q
      have hq := congr_fun₂ hW q.2 q.1
      simp only [htr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hq
      have hlhs : (Pi.single p (1 : ℂ) : n × n → ℂ) q =
          Matrix.single p.2 p.1 (1 : ℂ) q.2 q.1 := by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp [Pi.single_apply, Matrix.single_apply, eq_comm, and_comm]
      rw [hlhs, hq]; simp [matVec]
    have hL_expand (X : Matrix n n ℂ) : L X = ∑ μ, ∑ ν, γ μ ν • (G μ * X * (G ν)ᴴ) := by
      have hsingle (i j : n) :
          L (Matrix.single i j 1) = ∑ μ, ∑ ν, γ μ ν • (G μ * Matrix.single i j 1 * (G ν)ᴴ) := by
        ext a b
        have he1 : L (Matrix.single i j 1) a b =
            star (Pi.single (i, a) (1 : ℂ)) ⬝ᵥ (J *ᵥ Pi.single (j, b) (1 : ℂ)) := by
          rw [mulVec_single]; simp [J, choiState_submatrix]
        have hmul_ab (μ ν : Option (Fin (d ^ 2 - 1))) :
            (G μ * Matrix.single i j (1 : ℂ) * (G ν)ᴴ) a b =
              matVec (G μ) (i, a) * star (matVec (G ν) (j, b)) := by
          simp only [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, mul_ite, mul_one,
            mul_zero]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp [matVec]
            · intro k _ hki; simp [hki.symm]
            · simp
          · intro k _ hkj; simp [hkj.symm]
          · simp
        rw [he1, hvec_basis (i, a), hvec_basis (j, b), star_sum, mulVec_sum, dotProduct_sum]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp only [star_smul, star_star, mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, γ, hmul_ab]
        ring
      have hX : X = ∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [matrix_eq_sum_single X]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_single, smul_eq_mul, mul_one]
      have hLHS : L X = ∑ p : n × n,
          ∑ κ : Option (Fin (d ^ 2 - 1)) × Option (Fin (d ^ 2 - 1)),
            (X p.1 p.2 * γ κ.1 κ.2) • (G κ.1 * Matrix.single p.1 p.2 1 * (G κ.2)ᴴ) := by
        conv_lhs => rw [hX]
        simp only [map_sum, map_smul, hsingle, Finset.smul_sum, ← Fintype.sum_prod_type',
          smul_smul]
      have hRHS : ∑ μ, ∑ ν, γ μ ν • (G μ * X * (G ν)ᴴ) =
          ∑ κ : Option (Fin (d ^ 2 - 1)) × Option (Fin (d ^ 2 - 1)), ∑ p : n × n,
            (X p.1 p.2 * γ κ.1 κ.2) • (G κ.1 * Matrix.single p.1 p.2 1 * (G κ.2)ᴴ) := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        have hterm : G κ.1 * X * (G κ.2)ᴴ =
            ∑ p : n × n, X p.1 p.2 • (G κ.1 * Matrix.single p.1 p.2 1 * (G κ.2)ᴴ) := by
          conv_lhs => rw [hX]
          simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            ← Fintype.sum_prod_type']
        rw [hterm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, mul_comm (γ κ.1 κ.2)]
      rw [hLHS, hRHS, Finset.sum_comm]
    let C : Matrix n n ℂ :=
      ((2 : ℂ)⁻¹ * (d : ℂ)⁻¹ * γ none none) • (1 : Matrix n n ℂ) +
        ∑ k : Fin (d ^ 2 - 1), (c₀ * γ (some k) none) • F k
    have hC_star : Cᴴ =
        ((2 : ℂ)⁻¹ * (d : ℂ)⁻¹ * γ none none) • (1 : Matrix n n ℂ) +
          ∑ k : Fin (d ^ 2 - 1), (c₀ * γ none (some k)) • (F k)ᴴ := by
      have hhalf : star ((2 : ℂ)⁻¹ * (d : ℂ)⁻¹ * γ none none) =
          (2 : ℂ)⁻¹ * (d : ℂ)⁻¹ * γ none none := by simp [star_mul, hγ_star none none]; ring
      simp only [C, conjTranspose_add, conjTranspose_smul, conjTranspose_sum, conjTranspose_one,
        hhalf, star_mul, hc₀_star, hγ_star (some _) none]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (γ none (some k)) c₀]
    have hL_split (X : Matrix n n ℂ) :
        L X = C * X + X * Cᴴ + ∑ k, ∑ l, γ (some k) (some l) • (F k * X * (F l)ᴴ) := by
      have hnn : γ none none • (G none * X * (G none)ᴴ) = ((d : ℂ)⁻¹ * γ none none) • X := by
        simp only [G, Option.elim_none, conjTranspose_smul, hc₀_star, conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
        rw [hc₀_sq, mul_comm (γ none none)]
      have hsn (k) : γ (some k) none • (G (some k) * X * (G none)ᴴ) =
          (c₀ * γ (some k) none) • (F k * X) := by simp [G, hc₀_star, smul_smul, mul_comm c₀]
      have hns (l) : γ none (some l) • (G none * X * (G (some l))ᴴ) =
          (c₀ * γ none (some l)) • (X * (F l)ᴴ) := by simp [G, smul_smul, mul_comm c₀]
      have hCX : C * X + X * Cᴴ = ((d : ℂ)⁻¹ * γ none none) • X +
          ∑ k : Fin (d ^ 2 - 1), (c₀ * γ (some k) none) • (F k * X) +
          ∑ l : Fin (d ^ 2 - 1), (c₀ * γ none (some l)) • (X * (F l)ᴴ) := by
        rw [hC_star]
        simp only [C, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Finset.sum_mul, Finset.mul_sum]
        have hhalf_sum : ((2 : ℂ)⁻¹ * (d : ℂ)⁻¹ * γ none none) • X +
            ((2 : ℂ)⁻¹ * (d : ℂ)⁻¹ * γ none none) • X = ((d : ℂ)⁻¹ * γ none none) • X := by
          rw [← add_smul]; congr 1; ring
        rw [← hhalf_sum]; abel
      rw [hL_expand X, hCX, Fintype.sum_option]; simp_rw [Fintype.sum_option]
      simp only [Finset.sum_add_distrib, hnn, hsn, hns]; dsimp [G]; abel
    have hC_add : C + Cᴴ = -∑ k, ∑ l, γ (some k) (some l) • ((F l)ᴴ * F k) := by
      set M : Matrix n n ℂ := C + Cᴴ + ∑ k, ∑ l, γ (some k) (some l) • ((F l)ᴴ * F k)
      have hM_tr (X : Matrix n n ℂ) : (M * X).trace = 0 := by
        have h0 := htp X
        rw [hL_split X, trace_add, trace_add, trace_mul_comm X Cᴴ] at h0
        have hsum_tr : (∑ k, ∑ l, γ (some k) (some l) • (F k * X * (F l)ᴴ)).trace =
            ((∑ k, ∑ l, γ (some k) (some l) • ((F l)ᴴ * F k)) * X).trace := by
          simp only [trace_sum, trace_smul, Finset.sum_mul, Matrix.smul_mul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [trace_mul_cycle (F k) X (F l)ᴴ, Matrix.mul_assoc]
        rw [hsum_tr] at h0; simpa [M, Matrix.add_mul, trace_add] using h0
      have hM0 : M = 0 := by
        ext i j; have htr := hM_tr (Matrix.single j i (1 : ℂ))
        have hsingle_tr : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
          simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single i]
          · simp only [and_true]; rw [Finset.sum_eq_single j]
            · simp
            · intro b _ h; simp [h.symm]
            · simp
          · intro a _ h; simp [h.symm]
          · simp
        rwa [hsingle_tr] at htr
      exact eq_neg_of_add_eq_zero_left hM0
    let α : Matrix (Fin (d ^ 2 - 1)) (Fin (d ^ 2 - 1)) ℂ :=
      Matrix.of fun k l ↦ (2 : ℂ)⁻¹ * γ (some k) (some l)
    let H_raw : Matrix n n ℂ := (Complex.I / 2) • (C - Cᴴ)
    let H : Matrix n n ℂ := H_raw - ((d : ℂ)⁻¹ * H_raw.trace) • (1 : Matrix n n ℂ)
    have hH_raw : H_raw.IsHermitian := by
      have hs : star (Complex.I / 2) = -(Complex.I / 2) := by simp [neg_div]
      rw [IsHermitian]
      simp only [H_raw, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hs]
      rw [neg_smul, ← smul_neg, neg_sub]
    have hH : H.IsHermitian := by
      have htr_star : star H_raw.trace = H_raw.trace := by rw [← trace_conjTranspose, hH_raw.eq]
      rw [IsHermitian]
      simp only [H, conjTranspose_sub, hH_raw.eq, conjTranspose_smul, conjTranspose_one, star_mul,
        htr_star, star_inv₀, star_natCast]
      rw [mul_comm H_raw.trace]
    have hH_tr : H.trace = 0 := by
      simp only [H, trace_sub, trace_smul, trace_one, smul_eq_mul]
      rw [mul_assoc, mul_comm H_raw.trace, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul, sub_self]
    have hL_eq : L = gkslGenerator H α F := by
      ext1 X
      have hcomm : H * X - X * H = H_raw * X - X * H_raw := by
        simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]; abel
      have hIH : -Complex.I • H_raw = (2 : ℂ)⁻¹ • (C - Cᴴ) := by
        dsimp [H_raw]; rw [smul_smul]; congr 1
        calc (-Complex.I) * (Complex.I / 2) = (-(Complex.I * Complex.I)) / 2 := by ring
          _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I, neg_neg, one_div]
      have hHam : -Complex.I • (H * X - X * H) =
          (2 : ℂ)⁻¹ • (C * X - Cᴴ * X - X * C + X * Cᴴ) := by
        rw [hcomm, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, hIH]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]; module
      have hDiss : lindbladDissipator α F X =
          ∑ k, ∑ l, γ (some k) (some l) • (F k * X * (F l)ᴴ) +
            (2 : ℂ)⁻¹ • (C * X + Cᴴ * X + X * C + X * Cᴴ) := by
        have h2a (k l : Fin (d ^ 2 - 1)) :
            α k l • (2 : ℂ) • (F k * X * (F l)ᴴ) = γ (some k) (some l) • (F k * X * (F l)ᴴ) := by
          rw [smul_smul]; congr 1; dsimp [α]; ring
        have hanti : ∑ k, ∑ l, α k l • ((F l)ᴴ * F k * X + X * ((F l)ᴴ * F k)) =
            -((2 : ℂ)⁻¹ • (C * X + Cᴴ * X + X * C + X * Cᴴ)) := by
          have hsum_anti :
              ∑ k, ∑ l, α k l • ((F l)ᴴ * F k * X + X * ((F l)ᴴ * F k)) =
                (2 : ℂ)⁻¹ • ((∑ k, ∑ l, γ (some k) (some l) • ((F l)ᴴ * F k)) * X +
                  X * (∑ k, ∑ l, γ (some k) (some l) • ((F l)ᴴ * F k))) := by
            simp only [α, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
              Matrix.mul_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
              Matrix.mul_assoc]
          rw [hsum_anti, ← neg_eq_iff_eq_neg.mpr hC_add]
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_add, Matrix.add_mul, Matrix.mul_add]
          module
        simp only [lindbladDissipator_apply, lindbladTerm_def, smul_sub, Finset.sum_sub_distrib,
          h2a, hanti, sub_neg_eq_add]
      rw [gkslGenerator_apply, hHam, hDiss, hL_split X]
      have hcomb : (2 : ℂ)⁻¹ • (C * X - Cᴴ * X - X * C + X * Cᴴ) +
          (2 : ℂ)⁻¹ • (C * X + Cᴴ * X + X * C + X * Cᴴ) = C * X + X * Cᴴ := by module
      rw [add_comm (∑ k, ∑ l, γ (some k) (some l) • (F k * X * (F l)ᴴ)), ← add_assoc, hcomb]
    have hα_herm : α.IsHermitian := by
      ext k l
      simp only [conjTranspose_apply, α, Matrix.of_apply, star_mul, hγ_star]
      have hs2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
      rw [hs2, mul_comm]
    have hα_psd : α.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hα_herm fun v ↦ ?_
      let w : n × n → ℂ := matVec (∑ k : Fin (d ^ 2 - 1), v k • F k)
      have hw_tr : star bellVec ⬝ᵥ w = 0 := by
        rw [star_bellVec_dotProduct_matVec, trace_sum]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [trace_smul, hF_tr k, smul_zero]
      have hw_eq : w = ∑ k : Fin (d ^ 2 - 1), v k • matVec (F k) := by
        ext ⟨i, j⟩; simp [w, matVec, Matrix.sum_apply, Matrix.smul_apply]
      have hquad_eq : star v ⬝ᵥ (α *ᵥ v) = (2 : ℂ)⁻¹ * (star w ⬝ᵥ (J *ᵥ w)) := by
        have h1 : star w ⬝ᵥ (J *ᵥ w) =
            ∑ k : Fin (d ^ 2 - 1), ∑ l : Fin (d ^ 2 - 1),
              star (v k) * γ (some k) (some l) * v l := by
          rw [hw_eq, star_sum, sum_dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mulVec_sum, dotProduct_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, γ, G,
            Option.elim_some]; ring
        have h2 : star v ⬝ᵥ (α *ᵥ v) = (2 : ℂ)⁻¹ *
            ∑ k : Fin (d ^ 2 - 1), ∑ l : Fin (d ^ 2 - 1),
              star (v k) * γ (some k) (some l) * v l := by
          simp only [dotProduct, mulVec, Pi.star_apply, α, Matrix.of_apply]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        rw [h1, h2]
      have hre : 0 ≤ (star v ⬝ᵥ (α *ᵥ v)).re := by
        have hnonneg := re_dotProduct_choi_nonneg_of_cp (fun t ht ↦ (hch t ht).1) hw_tr
        rw [hquad_eq, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        exact mul_nonneg (by norm_num) hnonneg
      have him : (star v ⬝ᵥ (α *ᵥ v)).im = 0 := by
        have hs : star (star v ⬝ᵥ (α *ᵥ v)) = star v ⬝ᵥ (α *ᵥ v) := by
          conv_lhs => rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hα_herm.eq]
        exact Complex.conj_eq_iff_im.mp hs
      exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
    exact ⟨H, F, α, hH, hH_tr, hF_tr, hF_on, hα_psd, hL_eq⟩
  · rintro ⟨H, F, α, hH, _, _, _, hα, rfl⟩ t ht
    exact isQuantumChannel_expSuperop_gkslGenerator hH hα F ht

/-- Specialization of the GKSL equivalence to systems of dimension `2 ≤ Fintype.card n`. -/
theorem isQuantumChannel_expSuperop_iff_exists_gksl_of_two_le_card {n : Type*}
    [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∀ t : ℝ, 0 ≤ t → IsQuantumChannel (expSuperop t L)) ↔
      ∃ (H : Matrix n n ℂ) (F : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ)
        (α : Matrix (Fin (Fintype.card n ^ 2 - 1)) (Fin (Fintype.card n ^ 2 - 1)) ℂ),
        H.IsHermitian ∧ H.trace = 0 ∧ (∀ k, (F k).trace = 0) ∧
          (∀ k l, (F k * (F l)ᴴ).trace = if k = l then 1 else 0) ∧
          α.PosSemidef ∧ L = gkslGenerator H α F := by
  have : Nonempty n := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn)
  exact isQuantumChannel_expSuperop_iff_exists_gksl L

/-- **Diagonalized Lindblad jump-operator equivalence over `ℂ`**:
on a nonempty finite index type `n`, `(expSuperop t L)_{t ≥ 0}` is a quantum-channel semigroup if
and only if there exist a traceless Hermitian Hamiltonian `H` and traceless, mutually
Hilbert–Schmidt orthogonal jump operators `L_jump : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ`
such that `L = -I • commutatorDerivation H + ∑ k, lindbladTermLinearMap (L_jump k) (L_jump k)`. -/
theorem isQuantumChannel_expSuperop_iff_exists_lindblad_jump {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∀ t : ℝ, 0 ≤ t → IsQuantumChannel (expSuperop t L)) ↔
      ∃ (H : Matrix n n ℂ)
        (L_jump : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ),
        H.IsHermitian ∧ H.trace = 0 ∧ (∀ k, (L_jump k).trace = 0) ∧
          (∀ k l, k ≠ l → (L_jump k * (L_jump l)ᴴ).trace = 0) ∧
          L = -Complex.I • commutatorDerivation H +
            ∑ k, lindbladTermLinearMap (L_jump k) (L_jump k) := by
  refine ⟨fun hch ↦ ?_, ?_⟩
  · obtain ⟨H, F, α, hH, hHtr, hFtr, hFon, hα, rfl⟩ :=
      (isQuantumChannel_expSuperop_iff_exists_gksl L).mp hch
    let U : Matrix (Fin (Fintype.card n ^ 2 - 1)) (Fin (Fintype.card n ^ 2 - 1)) ℂ :=
      (hα.1.eigenvectorUnitary : Matrix _ _ ℂ)
    let μ : Fin (Fintype.card n ^ 2 - 1) → ℝ := hα.1.eigenvalues
    let L_jump : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ :=
      fun r ↦ ((Real.sqrt (μ r) : ℝ) : ℂ) • ∑ k, U k r • F k
    refine ⟨H, L_jump, hH, hHtr, ?_, ?_, ?_⟩
    · intro r; simp only [L_jump, trace_smul, trace_sum, hFtr, smul_zero, Finset.sum_const_zero]
    · intro r s hrs
      have hprod : L_jump r * (L_jump s)ᴴ =
          ((Real.sqrt (μ r) : ℂ) * (Real.sqrt (μ s) : ℂ)) •
            ∑ k, ∑ l, (U k r * star (U l s)) • (F k * (F l)ᴴ) := by
        simp only [L_jump, conjTranspose_smul, conjTranspose_sum, Complex.star_def, map_mul,
          Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
          Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by congr 1; ring
      rw [hprod, trace_smul, trace_sum]
      have hcol : ∑ k, U k r * star (U k s) = 0 := by
        have hu : Uᴴ * U = 1 := by
          simpa [star_eq_conjTranspose, U] using Unitary.coe_star_mul_self hα.1.eigenvectorUnitary
        have hsr := congr_fun₂ hu s r
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hrs.symm,
          ↓reduceIte] at hsr
        convert hsr using 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hsum0 : (∑ k, (∑ l, (U k r * star (U l s)) • (F k * (F l)ᴴ)).trace) = 0 := by
        calc ∑ k, (∑ l, (U k r * star (U l s)) • (F k * (F l)ᴴ)).trace
            = ∑ k, ∑ l, (U k r * star (U l s)) * (F k * (F l)ᴴ).trace :=
              Finset.sum_congr rfl fun k _ ↦ by simp only [trace_sum, trace_smul, smul_eq_mul]
          _ = ∑ k, U k r * star (U k s) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp_rw [hFon k]; rw [Finset.sum_eq_single k]; · simp
              · intro l _ h; simp [h.symm]
              · simp
          _ = 0 := hcol
      rw [hsum0, smul_zero]
    · ext1 X
      simp only [gkslGenerator_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, lindbladTermLinearMap_apply, lindbladDissipator_apply]
      congr 1
      have hterm (r : Fin (Fintype.card n ^ 2 - 1)) :
          lindbladTerm (L_jump r) (L_jump r) X =
            ∑ k, ∑ l, ((μ r : ℂ) * U k r * star (U l r)) • lindbladTerm (F k) (F l) X := by
        have hsqrt_sq : (Real.sqrt (μ r) : ℂ) * (Real.sqrt (μ r) : ℂ) = (μ r : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hα.eigenvalues_nonneg r)]
        have hl1 : L_jump r * X * (L_jump r)ᴴ =
            ∑ k, ∑ l, ((μ r : ℂ) * U k r * star (U l r)) • (F k * X * (F l)ᴴ) := by
          simp only [L_jump, conjTranspose_smul, conjTranspose_sum, Complex.star_def, map_mul,
            Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
            Finset.mul_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1; rw [← hsqrt_sq]; ring
        have hl2 : (L_jump r)ᴴ * L_jump r =
            ∑ k, ∑ l, ((μ r : ℂ) * U k r * star (U l r)) • ((F l)ᴴ * F k) := by
          simp only [L_jump, conjTranspose_smul, conjTranspose_sum, Complex.star_def, map_mul,
            Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
            Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1; rw [← hsqrt_sq]; ring
        simp only [lindbladTerm_def, hl1, hl2, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
          Matrix.mul_smul, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← smul_add, ← smul_sub, smul_comm (2 : ℂ)]
      calc ∑ k, ∑ l, α k l • lindbladTerm (F k) (F l) X
          = ∑ k, ∑ l, (∑ r, (μ r : ℂ) * U k r * star (U l r)) • lindbladTerm (F k) (F l) X := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hα.1.apply_eq_sum_eigenvalues k l]; rfl
        _ = ∑ k, ∑ l, ∑ r, ((μ r : ℂ) * U k r * star (U l r)) • lindbladTerm (F k) (F l) X :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul ..
        _ = ∑ r, ∑ k, ∑ l, ((μ r : ℂ) * U k r * star (U l r)) • lindbladTerm (F k) (F l) X := by
            rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
        _ = ∑ r, lindbladTerm (L_jump r) (L_jump r) X :=
            (Finset.sum_congr rfl fun r _ ↦ hterm r).symm
  · rintro ⟨H, L_jump, hH, _, _, _, rfl⟩ t ht
    have hdiag :
        -Complex.I • commutatorDerivation H + ∑ k, lindbladTermLinearMap (L_jump k) (L_jump k) =
          gkslGenerator H (1 : Matrix _ _ ℂ) L_jump := by
      ext1 X
      simp only [gkslGenerator_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, lindbladTermLinearMap_apply, lindbladDissipator_apply,
        Matrix.one_apply, ite_smul, one_smul, zero_smul]
      congr 1; symm
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ h; simp [h.symm]
      · simp
    rw [hdiag]
    exact isQuantumChannel_expSuperop_gkslGenerator hH Matrix.PosSemidef.one L_jump ht

/-- Concrete qubit (`Fin 2`) witness of a genuinely dissipative GKSL generator whose semigroup is
a quantum channel for all `t ≥ 0`. -/
theorem exists_gkslGenerator_qubit_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (α : Matrix (Fin 1) (Fin 1) ℂ)
      (F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧ H.trace = 0 ∧ H ≠ 0 ∧ α.PosSemidef ∧
        lindbladDissipator α F ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → IsQuantumChannel (expSuperop t (gkslGenerator H α F)) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let α : Matrix (Fin 1) (Fin 1) ℂ := 1
  let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![0, 1; 0, 0]
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hHtr : H.trace = 0 := by simp [H, Matrix.trace, Fin.sum_univ_two]
  have hHne : H ≠ 0 := fun h0 ↦ by have h00 := congr_fun₂ h0 0 0; simp [H] at h00
  have hDiss : lindbladDissipator α F ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ (LinearMap.congr_fun h0 !![0, 0; 0, 1]) 0 0
    simp [lindbladDissipator_apply, lindbladTerm_def, α, F, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] at h00
  exact ⟨H, α, F, hH, hHtr, hHne, Matrix.PosSemidef.one, hDiss,
    fun t ht ↦ isQuantumChannel_expSuperop_gkslGenerator hH Matrix.PosSemidef.one F ht⟩

/-- **Sharpness witness on `Fin 2`**: the transposition-difference generator `L X = Xᵀ - X` is
star-preserving and trace-annihilating, generates a semigroup of positive trace-preserving maps
`expSuperop t L` for all `t ≥ 0`, yet fails complete positivity of the semigroup. -/
theorem exists_isStarPreserving_traceZero_not_cp_expSuperop_fin_two :
    ∃ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsStarPreservingMap L ∧ (∀ X, (L X).trace = 0) ∧
        (∀ t : ℝ, 0 ≤ t → IsPositiveMap (expSuperop t L)) ∧
        (∀ t : ℝ, 0 ≤ t → IsTracePreservingMap (expSuperop t L)) ∧
        ¬ (∀ t : ℝ, 0 ≤ t → IsCompletelyPositiveMap (expSuperop t L)) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    transposeMap ℂ (Fin 2) - LinearMap.id
  have hstar : IsStarPreservingMap L := fun X ↦ by ext i j; simp [L, transposeMap_apply]
  have htr : ∀ X, (L X).trace = 0 := fun X ↦ by simp [L, transposeMap_apply]
  have htp : ∀ t : ℝ, 0 ≤ t → IsTracePreservingMap (expSuperop t L) :=
    (isTracePreservingMap_expSuperop_iff L).mpr htr
  have hpos : ∀ t : ℝ, 0 ≤ t → IsPositiveMap (expSuperop t L) := by
    intro t ht X hX
    let y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
      ((1 + Real.exp (-2 * u)) / 2 : ℝ) • X + ((1 - Real.exp (-2 * u)) / 2 : ℝ) • Xᵀ
    have hy_deriv (s : ℝ) (i j : Fin 2) : HasDerivAt (fun u : ℝ ↦ y u i j) (L (y s) i j) s := by
      have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
      have hc1 : HasDerivAt (fun u : ℝ ↦ (1 + Real.exp (-2 * u)) / 2) (-Real.exp (-2 * s)) s := by
        convert (hexp_d.const_add (1 : ℝ)).div_const (2 : ℝ) using 1; ring
      have hc2 : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2) (Real.exp (-2 * s)) s := by
        convert ((hasDerivAt_const s (1 : ℝ)).sub hexp_d).div_const (2 : ℝ) using 1; ring
      have hc1C := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hc1
      have hc2C := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hc2
      convert (hc1C.mul_const (X i j)).add (hc2C.mul_const (X j i)) using 1
      · ext u; simp [y, Complex.real_smul]
      · simp only [L, LinearMap.sub_apply, transposeMap_apply, LinearMap.id_apply,
          Matrix.sub_apply, transpose_apply, y, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_add,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
        ring
    have hsol := eq_expSuperop_of_hasDerivAt_entry L y hy_deriv t
    have hy0 : y 0 = X := by ext i j; simp [y]
    rw [hy0] at hsol; rw [← hsol]
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (hX.smul (by positivity)).add ((posSemidef_transpose_iff.mpr hX).smul (by linarith))
  have hnotcp : ¬ (∀ t : ℝ, 0 ≤ t → IsCompletelyPositiveMap (expSuperop t L)) := by
    intro hcp
    let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    have hw : star bellVec ⬝ᵥ w = 0 := by
      simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bellVec, w]
    have hnonneg := re_dotProduct_choi_nonneg_of_cp hcp hw
    have hval : star w ⬝ᵥ (idTensorMap (Fin 2) L choiState *ᵥ w) = -2 := by
      simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, idTensorMap_apply, L,
        transposeMap_apply, submatrix_apply, choiState, vecMulVec_apply, bellVec, w]; norm_num
    rw [hval] at hnonneg; norm_num at hnonneg
  exact ⟨L, hstar, htr, hpos, htp, hnotcp⟩
end GKSLEquivalence
end Matrix
