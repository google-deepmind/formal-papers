module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov

import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Bessel-Potential Lifting, Differential Operators, and Hilbert–Plancherel Equivalence

This module develops Fourier-multiplier lifting and differential operators on inhomogeneous Besov
spaces `TauCeti.BesovSpace F φ s p q`, proves the first-order derivative characterization of
`B^{s+1}_{p,q}(E; F)` via Bernstein and reverse Bernstein inequalities on dyadic annuli, exposes
the Hilbert–Plancherel identification `B^s_{2,2}(E; F) ≃L[ℂ] H^{s}(E, F)` via upstream
`TauCeti.BesovSpace.besselPotentialSpaceEquiv`, and constructs the critical Besov–Lebesgue
embeddings `B^{n(1/p - 1/r)}_{p,1}(E; F) →L[ℂ] L^r(E; F)` including `r = ∞`.

## Main declarations

* `TauCeti.BesovSpace.copy`, `TauCeti.BesovSpace.copyEquiv`: isometric transport along `s = s'`.
* `TemperedDistribution.memBesov_sub_besselPotential_iff`,
  `TauCeti.BesovSpace.toDistr_besselPotentialEquiv_symm`,
  `TauCeti.BesovSpace.coe_block_besselPotentialEquiv`: supplemental Bessel-potential lifting lemmas.
* `TauCeti.BesovSpace.lineDerivOpCLM`,
  `TauCeti.BesovSpace.exists_norm_lineDerivOpCLM_le`, `TemperedDistribution.MemBesov.laplacian`,
  `TauCeti.BesovSpace.laplacianCLM`: directional derivatives and Laplacian on `B^s_{p,q}`.
* `TemperedDistribution.memBesov_add_one_iff_orthonormalBasis`,
  `TemperedDistribution.memBesov_add_one_iff`, `TauCeti.BesovSpace.lineDerivOpAddOneCLM`,
  `TauCeti.BesovSpace.exists_norm_equiv_lineDerivOpAddOneCLM`: characterization of `B^{s+1}_{p,q}`.
* `TauCeti.BesovSpace.equivBesselPotentialSpace`: Hilbert–Plancherel `B^s_{2,2} ≃L[ℂ] H^s`.
* `TauCeti.BesovSpace.criticalToLpCLM`, `TauCeti.BesovSpace.criticalToLpCLM_injective`,
  `TauCeti.BesovSpace.toLinftyCLM`, `TauCeti.BesovSpace.toLinftyCLM_injective`,
  `TauCeti.BesovSpace.exists_ne_zero_criticalToLpCLM_real_complex`: critical
  `B^{n(1/p - 1/r)}_{p,1} → L^r`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric TemperedDistribution Topology
open scoped BesselPotentialSpace ContDiff ENNReal Laplacian LineDeriv SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-! ### 1. Order-Equality Transport on `BesovSpace` -/

namespace TauCeti.BesovSpace

section Copy

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
  {s s' : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Transfer an element of `BesovSpace F φ s p q` to `BesovSpace F φ s' p q` along `s = s'`. -/
def copy (s' : ℝ) (u : BesovSpace F φ s p q) (hs : s = s') : BesovSpace F φ s' p q where
  toDistr := u.toDistr
  weightedBlocks := u.weightedBlocks
  coe_weightedBlocks_apply j := hs ▸ u.coe_weightedBlocks_apply j

/-- Defining constructor formula for `TauCeti.BesovSpace.copy`. -/
theorem copy_def (s' : ℝ) (u : BesovSpace F φ s p q) (hs : s = s') :
    u.copy s' hs = ⟨u.toDistr, u.weightedBlocks, fun j ↦ hs ▸ u.coe_weightedBlocks_apply j⟩ := by
  rfl

/-- Smoothness-order transport `copy` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_copy (s' : ℝ) (u : BesovSpace F φ s p q) (hs : s = s') :
    (u.copy s' hs).toDistr = u.toDistr := by rfl

/-- Smoothness-order transport `copy` preserves the weighted Littlewood–Paley block sequence. -/
@[simp, grind =]
theorem weightedBlocks_copy (s' : ℝ) (u : BesovSpace F φ s p q) (hs : s = s') :
    (u.copy s' hs).weightedBlocks = u.weightedBlocks := by rfl

/-- Smoothness-order transport `copy` preserves each Littlewood–Paley block `u.block j`. -/
@[simp, grind =]
theorem block_copy (s' : ℝ) (u : BesovSpace F φ s p q) (hs : s = s') (j : ℕ) :
    (u.copy s' hs).block j = u.block j :=
  block_eq_of_toDistr_eq (toDistr_copy s' u hs) j

/-- Transporting along `rfl` is the identity on `BesovSpace F φ s p q`. -/
@[simp]
theorem copy_rfl (u : BesovSpace F φ s p q) : u.copy s rfl = u := ext (toDistr_copy s u rfl)

/-- Successive smoothness-order transports compose along transitivity of equality. -/
@[simp]
theorem copy_copy {s'' : ℝ} (u : BesovSpace F φ s p q) (hs : s = s') (hs' : s' = s'') :
    (u.copy s' hs).copy s'' hs' = u.copy s'' (hs.trans hs') := ext (by simp)

section NormedCopy

variable [Fact (1 ≤ q)]

/-- Smoothness-order transport `copy` preserves the Besov norm. -/
@[simp]
theorem norm_copy (s' : ℝ) (u : BesovSpace F φ s p q) (hs : s = s') :
    ‖u.copy s' hs‖ = ‖u‖ := by
  rw [← norm_weightedBlocks, ← norm_weightedBlocks, weightedBlocks_copy]

variable (F φ p q) in
/-- Isometric `ℂ`-linear equivalence between `BesovSpace F φ s p q` and `BesovSpace F φ s' p q`
induced by an equality of smoothness parameters `s = s'`. -/
def copyEquiv {s s' : ℝ} (hs : s = s') : BesovSpace F φ s p q ≃ₗᵢ[ℂ] BesovSpace F φ s' p q where
  toFun u := u.copy s' hs
  map_add' _ _ := ext (by simp)
  map_smul' _ _ := ext (by simp)
  invFun v := v.copy s hs.symm
  left_inv _ := ext (by simp)
  right_inv _ := ext (by simp)
  norm_map' u := norm_copy s' u hs

/-- Applying `copyEquiv` to `u ∈ B^s_{p, q}(E; F)` equals `u.copy s' hs`. -/
@[simp, grind =]
theorem copyEquiv_apply {s s' : ℝ} (hs : s = s') (u : BesovSpace F φ s p q) :
    copyEquiv F φ p q hs u = u.copy s' hs := by rfl

/-- The inverse of `copyEquiv F φ p q hs` is `copyEquiv F φ p q hs.symm`. -/
@[simp, grind =]
theorem copyEquiv_symm {s s' : ℝ} (hs : s = s') :
    (copyEquiv F φ p q hs).symm = copyEquiv F φ p q hs.symm := by ext1 u; exact ext rfl

/-- `copyEquiv` preserves the underlying tempered distribution. -/
@[grind =]
theorem toDistr_copyEquiv {s s' : ℝ} (hs : s = s') (u : BesovSpace F φ s p q) :
    (copyEquiv F φ p q hs u).toDistr = u.toDistr := by rfl

end NormedCopy
end Copy
end TauCeti.BesovSpace

/-! ### 2. Bessel-Potential Lifting Isomorphism -/

namespace TemperedDistribution
section BesselLifting

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
  {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `J^t u ∈ B^{s-t}_{p,q}(E; F)` if and only if `u ∈ B^s_{p,q}(E; F)`. -/
theorem memBesov_sub_besselPotential_iff {u : 𝓢'(E, F)} :
    (besselPotential E F t u).MemBesov φ (s - t) p q ↔ u.MemBesov φ s p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.besselPotential t⟩
  have h' := h.besselPotential (-t)
  rwa [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply, sub_neg_eq_add, sub_add_cancel] at h'

end BesselLifting
end TemperedDistribution

namespace TauCeti.BesovSpace
section BesselLifting

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
  {s s' : ℝ} (t : ℝ) (hs : s' = s - t) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- On underlying tempered distributions, the inverse of `besselPotentialEquiv` acts by
`J^{-t}`. -/
theorem toDistr_besselPotentialEquiv_symm (v : BesovSpace F φ s' p q) :
    ((besselPotentialEquiv F φ p q t hs).symm v).toDistr = besselPotential E F (-t) v.toDistr := by
  simp

/-- As a tempered distribution, the `j`-th Littlewood–Paley block of
`besselPotentialEquiv F φ p q t hs u` is `J^t (u.block j)`. -/
@[grind =]
theorem coe_block_besselPotentialEquiv (u : BesovSpace F φ s p q) (j : ℕ) :
    ((besselPotentialEquiv F φ p q t hs u).block j : 𝓢'(E, F)) =
      besselPotential E F t (u.block j : 𝓢'(E, F)) := by
  rw [coe_block, toDistr_besselPotentialEquiv, littlewoodPaleyBlock_besselPotential_comm,
    coe_block]

end BesselLifting
end TauCeti.BesovSpace

/-! ### 3. Directional Derivatives and the Laplacian -/

namespace TemperedDistribution
section Derivatives

variable [NormedSpace ℂ F] {φ : ContDiffBump (0 : E)}

private theorem littlewoodPaleyBlock_lineDerivOp_comm (j : ℕ) (m : E) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (∂_{m} u) = ∂_{m} (littlewoodPaleyBlock F φ j u) := by
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul,
    littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (by fun_prop) j u]

variable [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem exists_lineDerivOp_littlewoodPaleyBlock_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ j u = f → ∀ m : E,
      ∃ g : Lp F p (volume : Measure E),
        ∂_{m} (littlewoodPaleyBlock F φ j u) = g ∧ ‖g‖ ≤ C * 2 ^ j * ‖m‖ * ‖f‖ := by
  obtain ⟨C₀, _, hB⟩ :=
    TauCeti.exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F)
      (p := p) (q := p) le_rfl
  refine ⟨C₀ ^ 2 * φ.rOut, mul_nonneg (sq_nonneg C₀) φ.rOut_pos.le, fun j u f hf m ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := hB 1 (fun _ ↦ m) (mul_pos (pow_pos two_pos j) φ.rOut_pos) f
    (hf ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u)
  have hiter : ∂^{fun _ : Fin 1 ↦ m} (f : 𝓢'(E, F)) = ∂_{m} (f : 𝓢'(E, F)) := by simp
  refine ⟨g, by rw [hf, ← hiter, hg], ?_⟩
  have hexp : ((1 : ℕ) : ℝ) + Module.finrank ℝ E * (p.toReal⁻¹ - p.toReal⁻¹) = 1 := by ring
  rw [hexp, Real.rpow_one, Fin.prod_univ_one] at hgn
  exact hgn.trans_eq (by ring)

/-- **The Laplacian on Besov spaces.** For every `s : ℝ`, `1 ≤ p ≤ ∞`, and `q : ℝ≥0∞`,
`u ∈ B^s_{p,q}(E; F)` implies `Δ u ∈ B^{s-2}_{p,q}(E; F)`. -/
theorem MemBesov.laplacian {s : ℝ} {q : ℝ≥0∞} {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ s p q) :
    (Δ u).MemBesov φ (s - 2) p q := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum b]
  refine Finset.sum_induction _ (fun v : 𝓢'(E, F) ↦ v.MemBesov φ (s - 2) p q)
    (fun _ _ ↦ MemBesov.add) MemBesov.zero fun i _ ↦ ?_
  simpa only [show s - 1 - 1 = s - 2 by ring] using (hu.lineDerivOp (b i)).lineDerivOp (b i)

end Derivatives
end TemperedDistribution

namespace TauCeti.BesovSpace
section Derivatives

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}

private theorem exists_norm_lineDerivOp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (m : E)
      {u : BesovSpace F φ s p q} {v : BesovSpace F φ (s - 1) p q},
      ∂_{m} u.toDistr = v.toDistr → ‖v‖ ≤ C * ‖m‖ * ‖u‖ := by
  obtain ⟨C, hC, hD⟩ :=
    TemperedDistribution.exists_lineDerivOp_littlewoodPaleyBlock_eq_and_norm_le (F := F) (p := p) φ
  refine ⟨C, hC, fun {s q} _ m {u v} hv ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hCm : 0 ≤ C * ‖m‖ := mul_nonneg hC (norm_nonneg m)
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  calc ‖v.weightedBlocks‖ ≤ ‖((C * ‖m‖ : ℝ) : ℂ) • u.weightedBlocks‖ := lp.norm_mono hq0 fun j ↦ ?_
    _ = C * ‖m‖ * ‖u.weightedBlocks‖ := by rw [lp.norm_const_smul hq0, Complex.norm_of_nonneg hCm]
  obtain ⟨g, hg, hgf⟩ := hD j u.toDistr (u.block j) (coe_block u j).symm m
  have hvg : v.block j = g := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, coe_block, ← hv,
      TemperedDistribution.littlewoodPaleyBlock_lineDerivOp_comm, hg]
  rw [norm_weightedBlocks_apply, hvg, FunLike.coe_smul, Pi.smul_apply, norm_smul,
    Complex.norm_of_nonneg hCm, norm_weightedBlocks_apply,
    ← Real.rpow_sub_mul_mul_rpow_mul two_pos s 1 j, one_mul, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left hgf (by positivity)).trans_eq (by ring)

variable (F φ) in
/-- **Boundedness of directional derivatives on Besov spaces.** For every `s : ℝ`,
`1 ≤ p, q ≤ ∞`, and direction `m : E`, the distributional directional derivative `∂_m` restricts
to a continuous `ℂ`-linear operator `BesovSpace F φ s p q →L[ℂ] BesovSpace F φ (s - 1) p q`. -/
def lineDerivOpCLM (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : E) :
    BesovSpace F φ s p q →L[ℂ] BesovSpace F φ (s - 1) p q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (u.memBesov_toDistr.lineDerivOp m).toBesovSpace
      map_add' _ _ := ext (by simp [LineDeriv.lineDerivOp_add])
      map_smul' _ _ := ext (by simp [LineDeriv.lineDerivOp_smul]) } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_lineDerivOp_le (F := F) (p := p) φ
    exact ⟨C * ‖m‖, fun _ ↦ hC m (MemBesov.toDistr_toBesovSpace _).symm⟩

/-- On underlying tempered distributions, `lineDerivOpCLM` acts by the directional derivative
`∂_m`. -/
@[simp, grind =]
theorem toDistr_lineDerivOpCLM {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : E) (u : BesovSpace F φ s p q) :
    (lineDerivOpCLM F φ s p q m u).toDistr = ∂_{m} u.toDistr := by simp [lineDerivOpCLM]

/-- As a tempered distribution, the `j`-th Littlewood–Paley block of `lineDerivOpCLM F φ s p q m u`
is `∂_m (u.block j)`. -/
@[grind =]
theorem coe_block_lineDerivOpCLM {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : E) (u : BesovSpace F φ s p q) (j : ℕ) :
    ((lineDerivOpCLM F φ s p q m u).block j : 𝓢'(E, F)) = ∂_{m} (u.block j : 𝓢'(E, F)) := by
  rw [coe_block, toDistr_lineDerivOpCLM,
    TemperedDistribution.littlewoodPaleyBlock_lineDerivOp_comm, coe_block]

variable (F φ) in
/-- **Uniform operator bound for directional derivatives on Besov spaces.** There exists `C ≥ 0`,
depending only on `E`, `F`, `p`, and `φ`, such that
`‖lineDerivOpCLM F φ s p q m u‖ ≤ C * ‖m‖ * ‖u‖` for all `s : ℝ`, `1 ≤ q ≤ ∞`, `m : E`, and
`u : BesovSpace F φ s p q`. -/
theorem exists_norm_lineDerivOpCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (m : E) (u : BesovSpace F φ s p q),
      ‖lineDerivOpCLM F φ s p q m u‖ ≤ C * ‖m‖ * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_lineDerivOp_le (F := F) (p := p) φ
  exact ⟨C, hC, fun m u ↦ h m (toDistr_lineDerivOpCLM m u).symm⟩

variable (F φ) in
/-- **Boundedness of the Laplacian on Besov spaces.** For every `s : ℝ` and `1 ≤ p, q ≤ ∞`, the
distributional Laplacian `Δ` restricts to a continuous `ℂ`-linear operator
`BesovSpace F φ s p q →L[ℂ] BesovSpace F φ (s - 2) p q`. -/
def laplacianCLM (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace F φ s p q →L[ℂ] BesovSpace F φ (s - 2) p q :=
  (copyEquiv F φ p q (show s - 1 - 1 = s - 2 by ring)).toContinuousLinearEquiv.toContinuousLinearMap
    ∘L ∑ i : Fin (Module.finrank ℝ E),
      lineDerivOpCLM F φ (s - 1) p q (stdOrthonormalBasis ℝ E i) ∘L
        lineDerivOpCLM F φ s p q (stdOrthonormalBasis ℝ E i)

/-- On underlying tempered distributions, `laplacianCLM` acts by the distributional Laplacian
`Δ`. -/
@[simp, grind =]
theorem toDistr_laplacianCLM {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) :
    (laplacianCLM F φ s p q u).toDistr = Δ u.toDistr := by
  have hsum : ∀ (f : Fin (Module.finrank ℝ E) → BesovSpace F φ (s - 1 - 1) p q)
      (A : Finset (Fin (Module.finrank ℝ E))), (∑ i ∈ A, f i).toDistr = ∑ i ∈ A, (f i).toDistr :=
    map_sum (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : BesovSpace F φ (s - 1 - 1) p q →+ 𝓢'(E, F))
  simp only [laplacianCLM, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    toDistr_copyEquiv, hsum, toDistr_lineDerivOpCLM,
    TemperedDistribution.laplacian_eq_sum (stdOrthonormalBasis ℝ E)]

end Derivatives
end TauCeti.BesovSpace

/-! ### 4. First-Order Derivative Characterization -/

namespace TemperedDistribution
section DerivChar

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)]

private theorem exists_rpow_add_one_mul_norm_le_of_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : 𝓢'(E, F))
      (f : ℕ → Lp F p (volume : Measure E)) (g : ι → ℕ → Lp F p (volume : Measure E)),
      (∀ k, littlewoodPaleyBlock F φ k u = f k) →
      (∀ i k, littlewoodPaleyBlock F φ k (∂_{b i} u) = g i k) →
      ∀ k : ℕ, 2 ^ ((s + 1) * k) * ‖f k‖ ≤
        2 ^ (s * k) * ‖f k‖ + K * ∑ i, 2 ^ (s * k) * ‖g i k‖ := by
  set B : ℝ := 2 * φ.rOut / φ.rIn
  obtain ⟨Crev, hCrev, hrev⟩ := b.exists_norm_le_div_mul_sum_norm_of_lineDerivOp_eq (F := F) B
  have hK : 0 ≤ 2 * Crev / φ.rIn := div_nonneg (mul_nonneg zero_le_two hCrev) φ.rIn_pos.le
  refine ⟨2 * Crev / φ.rIn, hK, fun s {p} _ u f g hf hg k ↦ ?_⟩
  rcases k with _ | j
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · set R : ℝ := 2 ^ j * φ.rIn
    have hBR : B * R = 2 ^ (j + 1) * φ.rOut := by
      simp only [B, R, pow_succ]; field_simp [φ.rIn_pos.ne']
    have hvan : IsVanishingOn (𝓕 (f (j + 1) : 𝓢'(E, F)) : 𝓢'(E, F))
        (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) := by
      rw [← hf (j + 1), hBR]
      refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j u).mono fun ξ hξ ↦ ?_
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff] at hξ ⊢
      tauto
    have hderiv (i : ι) : ∂_{b i} (f (j + 1) : 𝓢'(E, F)) = g i (j + 1) := by
      rw [← hf (j + 1), ← littlewoodPaleyBlock_lineDerivOp_comm, hg i (j + 1)]
    have hle := hrev (mul_pos (pow_pos two_pos j) φ.rIn_pos) (f (j + 1)) (fun i ↦ g i (j + 1))
      hvan hderiv
    have hweight : (2 : ℝ) ^ ((s + 1) * (j + 1 : ℕ)) = 2 * 2 ^ j * 2 ^ (s * (j + 1 : ℕ)) := by
      rw [show (s + 1) * (j + 1 : ℕ) = (1 : ℝ) + j + s * (j + 1 : ℕ) by push_cast; ring,
        Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc 2 ^ ((s + 1) * (j + 1 : ℕ)) * ‖f (j + 1)‖
        ≤ 2 * 2 ^ j * 2 ^ (s * (j + 1 : ℕ)) * (Crev / R * ∑ i, ‖g i (j + 1)‖) := by
          rw [hweight]; exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * Crev / φ.rIn * ∑ i, 2 ^ (s * (j + 1 : ℕ)) * ‖g i (j + 1)‖ := by
          rw [← Finset.mul_sum]
          have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
          simp only [R]; field_simp [φ.rIn_pos.ne', h2j]

/-- **First-order derivative characterization of Besov spaces along an orthonormal basis.**
For any finite orthonormal basis `b` of `E`, `s : ℝ`, `1 ≤ p ≤ ∞`, and `q : ℝ≥0∞`,
`u ∈ B^{s+1}_{p,q}(E; F)` if and only if `u ∈ B^s_{p,q}(E; F)` and `∂_{b i} u ∈ B^s_{p,q}(E; F)`
for every `i`. -/
theorem memBesov_add_one_iff_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u : 𝓢'(E, F)} :
    u.MemBesov φ (s + 1) p q ↔
      u.MemBesov φ s p q ∧ ∀ i, (∂_{b i} u).MemBesov φ s p q := by
  refine ⟨fun hu ↦ ⟨hu.mono (by linarith) le_rfl, fun i ↦ ?_⟩, fun ⟨hu, hdu⟩ ↦ ?_⟩
  · simpa only [add_sub_cancel_right] using hu.lineDerivOp (b i)
  · obtain ⟨K, _, hbound⟩ := exists_rpow_add_one_mul_norm_le_of_orthonormalBasis (F := F) b φ
    obtain ⟨f, hf, hmem_f⟩ := memBesov_iff.1 hu
    choose g hg hmem_g using fun i ↦ memBesov_iff.1 (hdu i)
    refine memBesov_iff.2 ⟨f, hf, (hmem_f.add
      ((Memℓp.finsetSum Finset.univ fun i _ ↦ hmem_g i).const_mul K)).mono fun k ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound s u f g hf hg k

/-- **First-order derivative characterization of Besov spaces.** For all `s : ℝ`, `1 ≤ p ≤ ∞`,
and `q : ℝ≥0∞`, `u ∈ B^{s+1}_{p,q}(E; F)` if and only if `u ∈ B^s_{p,q}(E; F)` and
`∂_m u ∈ B^s_{p,q}(E; F)` for every direction `m : E`. -/
theorem memBesov_add_one_iff {u : 𝓢'(E, F)} :
    u.MemBesov φ (s + 1) p q ↔
      u.MemBesov φ s p q ∧ ∀ m : E, (∂_{m} u).MemBesov φ s p q :=
  ⟨fun hu ↦ ⟨hu.mono (by linarith) le_rfl, fun m ↦ by
      simpa only [add_sub_cancel_right] using hu.lineDerivOp m⟩,
    fun ⟨hu, hdu⟩ ↦ (memBesov_add_one_iff_orthonormalBasis (stdOrthonormalBasis ℝ E)).2
      ⟨hu, fun i ↦ hdu (stdOrthonormalBasis ℝ E i)⟩⟩

end DerivChar
end TemperedDistribution

namespace TauCeti.BesovSpace
section DerivChar

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}

variable (F φ) in
/-- Directional derivative operator `∂_m : B^{s+1}_{p,q}(E; F) →L[ℂ] B^s_{p,q}(E; F)` preserving
the underlying distributional derivative without arithmetic casts on the target smoothness `s`. -/
def lineDerivOpAddOneCLM (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : E) :
    BesovSpace F φ (s + 1) p q →L[ℂ] BesovSpace F φ s p q :=
  (copyEquiv F φ p q (add_sub_cancel_right s 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lineDerivOpCLM F φ (s + 1) p q m

/-- On underlying tempered distributions, `lineDerivOpAddOneCLM` acts by the directional derivative
`∂_m`. -/
@[simp, grind =]
theorem toDistr_lineDerivOpAddOneCLM {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : E) (u : BesovSpace F φ (s + 1) p q) :
    (lineDerivOpAddOneCLM F φ s p q m u).toDistr = ∂_{m} u.toDistr := by simp [lineDerivOpAddOneCLM]

/-- As a tempered distribution, the `j`-th Littlewood–Paley block of
`lineDerivOpAddOneCLM F φ s p q m u` is `∂_m (u.block j)`. -/
@[grind =]
theorem coe_block_lineDerivOpAddOneCLM {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : E) (u : BesovSpace F φ (s + 1) p q) (j : ℕ) :
    ((lineDerivOpAddOneCLM F φ s p q m u).block j : 𝓢'(E, F)) = ∂_{m} (u.block j : 𝓢'(E, F)) := by
  rw [coe_block, toDistr_lineDerivOpAddOneCLM,
    TemperedDistribution.littlewoodPaleyBlock_lineDerivOp_comm, coe_block]

variable (F φ) in
/-- **Two-sided first-order derivative norm equivalence on `B^{s+1}_{p,q}(E; F)`.** For any finite
orthonormal basis `b` of `E`, there exist `c₁ > 0` and `c₂ > 0`, depending only on `E`, `F`, `p`,
`φ`, and `b`, such that for every `s : ℝ`, `1 ≤ q ≤ ∞`, and `u : BesovSpace F φ (s + 1) p q`,
`c₁ ‖u‖_{B^{s+1}_{p,q}} ≤ ‖u‖_{B^s_{p,q}} + ∑ᵢ ‖∂_{bᵢ} u‖_{B^s_{p,q}} ≤ c₂ ‖u‖_{B^{s+1}_{p,q}}`. -/
theorem exists_norm_equiv_lineDerivOpAddOneCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : BesovSpace F φ (s + 1) p q),
      c₁ * ‖u‖ ≤ ‖inclusion F φ p (by linarith : s ≤ s + 1) le_rfl u‖ +
          ∑ i, ‖lineDerivOpAddOneCLM F φ s p q (b i) u‖ ∧
        ‖inclusion F φ p (by linarith : s ≤ s + 1) le_rfl u‖ +
          ∑ i, ‖lineDerivOpAddOneCLM F φ s p q (b i) u‖ ≤ c₂ * ‖u‖ := by
  obtain ⟨K, hK, hrev⟩ :=
    TemperedDistribution.exists_rpow_add_one_mul_norm_le_of_orthonormalBasis (F := F) b φ
  obtain ⟨C, _, hder⟩ := exists_norm_lineDerivOpCLM_le F φ p
  set M : ℝ := max 1 K
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
  refine ⟨M⁻¹, inv_pos.2 hM_pos, 1 + Fintype.card ι * C, by positivity, fun {s q} _ u ↦ ⟨?_, ?_⟩⟩
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    set u₀ := inclusion F φ p (by linarith : s ≤ s + 1) le_rfl u
    set d : ι → BesovSpace F φ s p q := fun i ↦ lineDerivOpAddOneCLM F φ s p q (b i) u
    set a₀ : lp (fun _ : ℕ ↦ ℝ) q := u₀.weightedBlockNorms
    set ai : ι → lp (fun _ : ℕ ↦ ℝ) q := fun i ↦ (d i).weightedBlockNorms
    have ha₀_le : ‖a₀‖ ≤ ‖u₀‖ := (norm_weightedBlockNorms u₀).le
    have hai_le (i : ι) : ‖ai i‖ ≤ ‖d i‖ := (norm_weightedBlockNorms (d i)).le
    have hd_block (i : ι) (j : ℕ) :
        littlewoodPaleyBlock F φ j (∂_{b i} u.toDistr) = ((d i).block j : 𝓢'(E, F)) := by
      rw [← toDistr_lineDerivOpAddOneCLM (s := s) (p := p) (q := q) (b i) u, ← coe_block]
    have hu_le : ‖u‖ ≤ ‖a₀ + K • ∑ i, ai i‖ := by
      rw [← norm_weightedBlocks]; refine lp.norm_mono hq0 fun k ↦ ?_
      have hk_rhs : (a₀ + K • ∑ i, ai i) k =
          2 ^ (s * k) * ‖u.block k‖ + K * ∑ i, 2 ^ (s * k) * ‖(d i).block k‖ := by
        rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          FunLike.coe_sum, Finset.sum_apply]
        simp only [a₀, ai, u₀, weightedBlockNorms_apply, block_inclusion]
      rw [norm_weightedBlocks_apply, hk_rhs, Real.norm_of_nonneg
        (add_nonneg (by positivity) (mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ by positivity)))]
      exact hrev s u.toDistr u.block (fun i j ↦ (d i).block j)
        (fun j ↦ (coe_block u j).symm) hd_block k
    refine (inv_mul_le_iff₀ hM_pos).2 (hu_le.trans ((norm_add_le _ _).trans ?_))
    rw [norm_smul, Real.norm_of_nonneg hK, mul_add]
    exact add_le_add (ha₀_le.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 K)))
      ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hai_le i)) hK).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  · have hdi (i : ι) : ‖lineDerivOpAddOneCLM F φ s p q (b i) u‖ ≤ C * ‖u‖ := by
      calc ‖lineDerivOpAddOneCLM F φ s p q (b i) u‖
          = ‖lineDerivOpCLM F φ (s + 1) p q (b i) u‖ := norm_copy s _ (add_sub_cancel_right s 1)
        _ ≤ C * ‖b i‖ * ‖u‖ := hder (b i) u
        _ = C * ‖u‖ := by rw [b.norm_eq_one i, mul_one]
    calc ‖inclusion F φ p (by linarith : s ≤ s + 1) le_rfl u‖ +
            ∑ i, ‖lineDerivOpAddOneCLM F φ s p q (b i) u‖
        ≤ ‖u‖ + ∑ _i : ι, C * ‖u‖ :=
          add_le_add (norm_inclusion_le _ _ u) (Finset.sum_le_sum fun i _ ↦ hdi i)
      _ = (1 + Fintype.card ι * C) * ‖u‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end DerivChar
end TauCeti.BesovSpace

/-! ### 5. Hilbert–Plancherel Identification `B^s_{2,2} ≃L[ℂ] H^s` -/

namespace TauCeti.BesovSpace
section HilbertPlancherel

variable [InnerProductSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}

variable (F φ) in
/-- **Hilbert–Plancherel isomorphism `B^s_{2,2}(E; F) ≃L[ℂ] H^{s}(E, F)`.** When `F` is a complex
Hilbert space, the identity on tempered distributions restricts for every `s : ℝ` to a topological
`ℂ`-linear isomorphism between `BesovSpace F φ s 2 2` and Mathlib's `H^{s}(E, F)`. -/
def equivBesselPotentialSpace (s : ℝ) :
    BesovSpace F φ s 2 2 ≃L[ℂ] H^{s}(E, F) :=
  besselPotentialSpaceEquiv F φ s

/-- The Hilbert–Plancherel isomorphism `equivBesselPotentialSpace` preserves the underlying
tempered distribution. -/
@[simp, grind =]
theorem toDistr_equivBesselPotentialSpace {s : ℝ} (u : BesovSpace F φ s 2 2) :
    (equivBesselPotentialSpace F φ s u).toDistr = u.toDistr :=
  toDistr_besselPotentialSpaceEquiv u

/-- The inverse of `equivBesselPotentialSpace` preserves the underlying tempered distribution. -/
@[simp]
theorem toDistr_equivBesselPotentialSpace_symm {s : ℝ} (w : H^{s}(E, F)) :
    ((equivBesselPotentialSpace F φ s).symm w).toDistr = w.toDistr :=
  toDistr_besselPotentialSpaceEquiv_symm w

end HilbertPlancherel

/-! ### 6. Critical Besov–Lebesgue Embedding -/

section CriticalLpEmbedding

variable [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}

variable (F φ) in
/-- **Critical Besov–Lebesgue embedding `B^{n(1/p - 1/r)}_{p,1}(E; F) →L[ℂ] L^r(E; F)`.**
For `1 ≤ p ≤ r ≤ ∞` with `n = Module.finrank ℝ E` and `1/∞ = 0`, every element of
`BesovSpace F φ (n * (p.toReal⁻¹ - r.toReal⁻¹)) p 1` is represented as a tempered distribution by a
unique element of `Lp F r (volume : Measure E)` via an injective continuous `ℂ`-linear map. -/
def criticalToLpCLM {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) :
    BesovSpace F φ (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) p 1 →L[ℂ]
      Lp F r (volume : Measure E) :=
  let hs := sub_self ((Module.finrank ℝ E : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹))
  (BesselPotentialSpace.toLpₗᵢ E F 0 r).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    toBesselPotentialSpace ∘L
      (copyEquiv F φ r 1 hs).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        inclusionOfExponentLE F φ 1 hpr

/-- Viewing `criticalToLpCLM F φ hpr u ∈ L^r(E; F)` as a tempered distribution recovers
`u.toDistr`. -/
@[simp, grind =]
theorem coe_criticalToLpCLM {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r)
    (u : BesovSpace F φ (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) p 1) :
    ((criticalToLpCLM F φ hpr u : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = u.toDistr := by
  simp only [criticalToLpCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
  set w : H^{0, r}(E, F) := toBesselPotentialSpace
    (copyEquiv F φ r 1 (sub_self (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)))
      (inclusionOfExponentLE F φ 1 hpr u))
  have hw : (w.toLp : 𝓢'(E, F)) = w.toDistr := by
    simpa only [besselPotential_zero, ContinuousLinearMap.id_apply] using
      w.bessel_toDistr_eq_toLp.symm
  rw [hw]; simp [w]

/-- **Injectivity of the critical Besov–Lebesgue embedding.** -/
theorem criticalToLpCLM_injective {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) :
    Function.Injective (criticalToLpCLM F φ hpr) := fun u v huv ↦
  ext (by rw [← coe_criticalToLpCLM hpr u, ← coe_criticalToLpCLM hpr v, huv])

variable (F φ) in
/-- **Critical Besov–`L^∞` embedding `B^{n/p}_{p,1}(E; F) →L[ℂ] L^∞(E; F)`.** Specialization of
`criticalToLpCLM` at the endpoint `r = ∞` (`1/∞ = 0`). -/
def toLinftyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BesovSpace F φ (Module.finrank ℝ E * p.toReal⁻¹) p 1 →L[ℂ]
      Lp F (∞ : ℝ≥0∞) (volume : Measure E) :=
  let hs : (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ =
      Module.finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) := by simp
  criticalToLpCLM F φ (le_top : p ≤ (∞ : ℝ≥0∞)) ∘L
    (copyEquiv F φ p 1 hs).toContinuousLinearEquiv.toContinuousLinearMap

/-- Viewing `toLinftyCLM F φ p u ∈ L^∞(E; F)` as a tempered distribution recovers `u.toDistr`. -/
@[simp, grind =]
theorem coe_toLinftyCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : BesovSpace F φ (Module.finrank ℝ E * p.toReal⁻¹) p 1) :
    ((toLinftyCLM F φ p u : Lp F (∞ : ℝ≥0∞) (volume : Measure E)) : 𝓢'(E, F)) = u.toDistr := by
  simp only [toLinftyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, coe_criticalToLpCLM, toDistr_copyEquiv]

/-- **Injectivity of the critical Besov–`L^∞` embedding.** -/
theorem toLinftyCLM_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (toLinftyCLM F φ p) := fun u v huv ↦
  ext (by rw [← coe_toLinftyCLM u, ← coe_toLinftyCLM v, huv])

/-- **Nontriviality witness for the critical Besov–Lebesgue embedding on `E = ℝ`, `F = ℂ`.**
For every `1 ≤ p ≤ r ≤ ∞` and every radial bump `φ : ContDiffBump (0 : ℝ)`, there exists a nonzero
`u ∈ B^{1/p - 1/r}_{p,1}(ℝ; ℂ)` whose image `criticalToLpCLM ℂ φ hpr u` is nonzero in
`L^r(ℝ; ℂ)`. -/
theorem exists_ne_zero_criticalToLpCLM_real_complex {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpr : p ≤ r) (φ : ContDiffBump (0 : ℝ)) :
    ∃ u : BesovSpace ℂ φ (Module.finrank ℝ ℝ * (p.toReal⁻¹ - r.toReal⁻¹)) p 1,
      u ≠ 0 ∧ criticalToLpCLM ℂ φ hpr u ≠ 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨φ.rIn / 2, φ.rIn, half_pos φ.rIn_pos, half_lt_self φ.rIn_pos⟩
  let g : 𝓢(ℝ, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  let f : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  have hg0 : g 0 = 1 := by
    change ((χ 0 : ℝ) : ℂ) = 1
    rw [χ.one_of_mem_closedBall (mem_closedBall_self (half_pos φ.rIn_pos).le), Complex.ofReal_one]
  have hf_ne : (f : 𝓢'(ℝ, ℂ)) ≠ 0 := fun h0 ↦ by
    have hF : 𝓕 (f : 𝓢'(ℝ, ℂ)) = 0 := by rw [h0]; exact map_zero (fourierCLM ℂ 𝓢'(ℝ, ℂ))
    rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
      FourierTransform.fourier_fourierInv_eq] at hF
    have hg_lp : g.toLp 2 (volume : Measure ℝ) = 0 :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, map_zero, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistribution_toLp_eq, hF]
    have hg_ae :=
      (g.coeFn_toLp (p := 2) two_ne_zero volume).symm.trans (hg_lp ▸ Lp.coeFn_zero ℂ 2 volume)
    have h10 := congrFun ((g.continuous.ae_eq_iff_eq volume continuous_zero).1 hg_ae) 0
    rw [hg0, Pi.zero_apply] at h10; exact one_ne_zero h10
  have hsupp : ∀ ξ : ℝ, 𝓕 f ξ ≠ 0 → ‖ξ‖ ≤ φ.rIn := fun ξ hξ ↦ by
    rw [FourierTransform.fourier_fourierInv_eq] at hξ
    have hχ0 : χ ξ ≠ 0 := fun h0 ↦ hξ (by change ((χ ξ : ℝ) : ℂ) = 0; simp [h0])
    exact (lt_of_not_ge fun hle ↦ hχ0 (χ.zero_of_le_dist (by simpa using hle))).le
  obtain ⟨u, hu_distr, -⟩ :=
    exists_toDistr_eq_and_norm_eq_of_norm_le
      (s := Module.finrank ℝ ℝ * (p.toReal⁻¹ - r.toReal⁻¹)) (p := p) (q := 1) (φ := φ) f hsupp
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hdu : u.toDistr = 0 := by rw [hu0, toDistr_zero]
    exact hf_ne (hu_distr.symm.trans hdu)
  exact ⟨u, hu_ne, fun hlp0 ↦ hu_ne (criticalToLpCLM_injective hpr (hlp0.trans (map_zero _).symm))⟩

end CriticalLpEmbedding
end TauCeti.BesovSpace
