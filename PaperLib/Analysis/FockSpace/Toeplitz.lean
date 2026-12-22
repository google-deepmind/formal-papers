module

public import PaperLib.Analysis.FockSpace.ExponentialType
public import PaperLib.Analysis.FockSpace.ProductFock

/-!
# Unbounded Fock Toeplitz Operators, Gaussian Invariant Spaces, and Harmonic Symbols

This module connects the derivative-norm exponential-type Banach spaces `E_r^{(d)}`
(`PaperLib.Analysis.FockSpace.ExponentialType`) and the multivariate and planar
Bargmann–Fock Hilbert spaces (`PaperLib.Analysis.FockSpace.ProductFock`,
`PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock`), and develops unbounded
Toeplitz operators on the planar Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$:

1. **Exponential-type `L²` embeddings and Parseval bounds**: every `U ∈ E_r^{(d)}` belongs
   to `L²(ℂ^d, μ_{α,d})` with `‖U‖_{F_α^2(ℂ^d)} ≤ exp (d * r^2 / (2 * α)) * q_r(U)`,
   specializing at `α = 1` and in dimension `d = 1`.
2. **Planar Bargmann–Fock orthogonal projection**: `bargmannFockProjection α` from
   `L²(ℂ, μ_α)` onto `BargmannFockSpace α` with adjointness, idempotence, and uniqueness
   by monomial inner products.
3. **Unbounded Fock Toeplitz operators and Gaussian invariant spaces**: the domain
   `InFockToeplitzDom φ h` (`fockToeplitzDom φ`), action `fockToeplitz φ h hh = P(φ h)`,
   the Gaussian growth spaces $\mathcal{D}_c$ (`MemFockGrowth c`), the symbol algebra
   $\mathrm{Sym}(\mathbb{C}) = \bigcap_{c > 0} \mathcal{D}_c$ (`IsFockSymbol`,
   `fockSymbolSubmodule`), and the dense invariant subspace
   $\mathcal{H}(\mathbb{C}) = (\bigcup_{0 < c < 1/2} \mathcal{D}_c) \cap \mathcal{O}(\mathbb{C})$
   (`MemFockInvariantSpace`, `fockInvariantSubmodule`), together with finite products
   `fockToeplitzProd` and their unique continuous zero-extension characterization
   `FockToeplitzProdEqZeroOnFock`.

## Main declarations

- `Complex.HasFiniteDerivTypeNorm.memLp_gaussianPiMeasure`,
  `Complex.HasFiniteDerivTypeNorm1.memLp_gaussianPlanarMeasure`,
  `Complex.IsExponentialType1.memLp_gaussianPlanarMeasure`,
  `Complex.MultiBargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm`,
  `Complex.MultiBargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm_one`,
  `Complex.BargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm1`
- `Complex.instHasOrthogonalProjectionBargmannFockSubmodule`, `Complex.bargmannFockProjection`,
  `Complex.inner_bargmannFockProjection_right`, `Complex.bargmannFockProjection_toLp`,
  `Complex.bargmannFockProjection_of_mem`,
  `Complex.bargmannFockProjection_eq_of_inner_monomial_eq`
- `Complex.InFockToeplitzDom`, `Complex.fockToeplitzDom`, `Complex.fockToeplitz`,
  `Complex.fockToeplitz_apply`, `Complex.fockToeplitz_of_entire`,
  `Complex.MemFockGrowth`, `Complex.IsFockSymbol`, `Complex.fockSymbolSubmodule`,
  `Complex.exp_mul_norm_le_exp_sq`, `Complex.IsExponentialType1.isFockSymbol`,
  `Complex.isFockSymbol_harmonic`, `Complex.not_isFockSymbol_exp_sq`,
  `Complex.MemFockInvariantSpace`, `Complex.fockInvariantSubmodule`,
  `Complex.topologicalClosure_fockInvariantSubmodule`,
  `Complex.not_memFockInvariantSpace_exp_half_sq`,
  `Complex.fockToeplitz_mem_fockInvariantSubmodule`, `Complex.fockToeplitzInvariantLM`,
  `Complex.fockToeplitzProd`, `Complex.FockToeplitzProdEqZeroOnFock`,
  `Complex.fockToeplitzProdEqZeroOnFock_iff`
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

private local instance instFactZeroLtOneLocal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. Bridge Between `ExponentialType` and Bargmann–Fock Spaces -/

section ExponentialTypeFockBridge

/-- Every function in $E_r^{(d)}$ (`HasFiniteDerivTypeNorm r U`) is entire. -/
theorem HasFiniteDerivTypeNorm.differentiable {d : ℕ} {r : ℝ} {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) : Differentiable ℂ U :=
  ((hasFiniteDerivTypeNorm_def r U).mp hU).1

/-- Every 1D function in $E_r^{(1)}$ (`HasFiniteDerivTypeNorm1 r h`) is entire. -/
theorem HasFiniteDerivTypeNorm1.differentiable {r : ℝ} {h : ℂ → ℂ}
    (hh : HasFiniteDerivTypeNorm1 r h) : Differentiable ℂ h :=
  ((hasFiniteDerivTypeNorm1_def r h).mp hh).1

private lemma factorial_mul_norm_holomorphicTaylorCoeff_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (β : Fin d → ℕ) :
    (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ≤
      derivTypeNorm r U * r ^ (∑ j, β j) := by
  have h := norm_multiPartialDeriv_zero_le hr hU β
  rw [multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hU.differentiable β, norm_mul,
    norm_prod] at h
  simpa only [Complex.norm_natCast] using h

/-- Every function in $E_r^{(d)}$ (`r > 0`) belongs to `L²(Fin d → ℂ, gaussianPiMeasure α d)`
for any `α > 0`. -/
theorem HasFiniteDerivTypeNorm.memLp_gaussianPiMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {d : ℕ} {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) :
    MemLp U 2 (gaussianPiMeasure α d) :=
  memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound hα hU.differentiable
    (factorial_mul_norm_holomorphicTaylorCoeff_le hr hU)

/-- Multivariate Bargmann–Fock Parseval bound in terms of `derivTypeNorm`:
for `α > 0`, `r > 0`, and `U ∈ E_r^{(d)}`,
`‖ofEntire hU.differentiable hm‖ ≤ exp (d * r^2 / (2 * α)) * derivTypeNorm r U`. -/
theorem MultiBargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm {α r : ℝ}
    [hα : Fact (0 < α)] (hr : 0 < r) {d : ℕ} {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U)
    (hm : MemLp U 2 (gaussianPiMeasure α d) := hU.memLp_gaussianPiMeasure hα.out hr) :
    ‖MultiBargmannFockSpace.ofEntire hU.differentiable hm‖ ≤
      Real.exp ((d : ℝ) * r ^ 2 / (2 * α)) * derivTypeNorm r U :=
  MultiBargmannFockSpace.norm_ofEntire_le_exp_of_holomorphicTaylorCoeff_bound hU.differentiable
    (derivTypeNorm_nonneg hr U) (factorial_mul_norm_holomorphicTaylorCoeff_le hr hU) hm

/-- Unit-scale multivariate Bargmann–Fock Parseval bound:
for `r > 0` and `U ∈ E_r^{(d)}`,
`‖ofEntire hU.differentiable hm‖ ≤ exp (d * r^2 / 2) * derivTypeNorm r U`. -/
theorem MultiBargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm_one {r : ℝ} (hr : 0 < r)
    {d : ℕ} {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U)
    (hm : MemLp U 2 (gaussianPiMeasure 1 d) := hU.memLp_gaussianPiMeasure zero_lt_one hr) :
    ‖MultiBargmannFockSpace.ofEntire hU.differentiable hm‖ ≤
      Real.exp ((d : ℝ) * r ^ 2 / 2) * derivTypeNorm r U := by
  simpa only [mul_one] using
    MultiBargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm (α := 1) hr hU hm

/-- Every 1D function in $E_r^{(1)}$ (`r > 0`) belongs to `L²(ℂ, gaussianPlanarMeasure α)`
for any `α > 0`. -/
theorem HasFiniteDerivTypeNorm1.memLp_gaussianPlanarMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {h : ℂ → ℂ} (hh : HasFiniteDerivTypeNorm1 r h) :
    MemLp h 2 (gaussianPlanarMeasure α) := by
  have : Fact (0 < α) := ⟨hα⟩
  have hpi : MemLp (fun z : Fin 1 → ℂ ↦ h (z 0)) 2 (gaussianPiMeasure α 1) :=
    ((hasFiniteDerivTypeNorm1_iff_comp r h).mp hh).memLp_gaussianPiMeasure hα hr
  have hint_pi : Integrable (fun z : Fin 1 → ℂ ↦ ‖h (z 0)‖ ^ 2) (gaussianPiMeasure α 1) :=
    (memLp_two_iff_integrable_sq_norm
      (hh.differentiable.continuous.comp (continuous_apply 0)).aestronglyMeasurable).mp hpi
  have hemb : MeasurableEmbedding (fun w : ℂ ↦ (fun _ : Fin 1 ↦ w)) :=
    (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding
  have hmp : MeasurePreserving (fun w : ℂ ↦ (fun _ : Fin 1 ↦ w))
      (gaussianPlanarMeasure α) (gaussianPiMeasure α 1) := by
    have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ)
        (gaussianPiMeasure α 1) (gaussianPlanarMeasure α) := by
      rw [gaussianPiMeasure_def]
      exact measurePreserving_eval (fun _ : Fin 1 ↦ gaussianPlanarMeasure α) 0
    exact h1.symm
  rw [memLp_two_iff_integrable_sq_norm hh.differentiable.continuous.aestronglyMeasurable]
  simpa only [Function.comp_def] using (hmp.integrable_comp_emb hemb).mpr hint_pi

/-- Every 1D entire function of exponential type belongs to `L²(ℂ, gaussianPlanarMeasure α)`
for any `α > 0`. -/
theorem IsExponentialType1.memLp_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) {h : ℂ → ℂ}
    (hh : IsExponentialType1 h) : MemLp h 2 (gaussianPlanarMeasure α) := by
  obtain ⟨r, hr, hfin⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 h).mp hh
  exact hfin.memLp_gaussianPlanarMeasure hα hr

/-- One-variable Bargmann–Fock Parseval bound in terms of `derivTypeNorm1`:
for `α > 0`, `r > 0`, and `h ∈ E_r^{(1)}`,
`‖ofEntire hh.differentiable hm‖ ≤ exp (r^2 / (2 * α)) * derivTypeNorm1 r h`. -/
theorem BargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm1_general {α r : ℝ}
    [hα : Fact (0 < α)] (hr : 0 < r) {h : ℂ → ℂ} (hh : HasFiniteDerivTypeNorm1 r h)
    (hm : MemLp h 2 (gaussianPlanarMeasure α) := hh.memLp_gaussianPlanarMeasure hα.out hr) :
    ‖BargmannFockSpace.ofEntire hh.differentiable hm‖ ≤
      Real.exp (r ^ 2 / (2 * α)) * derivTypeNorm1 r h := by
  have hpos : 0 < α := hα.out
  let f : BargmannFockSpace α := BargmannFockSpace.ofEntire hh.differentiable hm
  have hparseval := f.hasSum_taylor_norm_sq
  rw [BargmannFockSpace.coe_ofEntire] at hparseval
  have hq_nn : 0 ≤ derivTypeNorm1 r h := by
    rw [derivTypeNorm1_eq_derivTypeNorm r hh.differentiable]; exact derivTypeNorm_nonneg hr _
  have hmaj : HasSum (fun n : ℕ ↦ derivTypeNorm1 r h ^ 2 * ((r ^ 2 / α) ^ n / (n.factorial : ℝ)))
      (derivTypeNorm1 r h ^ 2 * Real.exp (r ^ 2 / α)) := by
    have hexp :
        HasSum (fun n : ℕ ↦ (r ^ 2 / α) ^ n / (n.factorial : ℝ)) (Real.exp (r ^ 2 / α)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r ^ 2 / α)
    exact hexp.mul_left _
  have hle : ∀ n : ℕ, ‖iteratedDeriv n h 0‖ ^ 2 / (α ^ n * (n.factorial : ℝ)) ≤
      derivTypeNorm1 r h ^ 2 * ((r ^ 2 / α) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsq : ‖iteratedDeriv n h 0‖ ^ 2 ≤ (derivTypeNorm1 r h * r ^ n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedDeriv_zero_le hr hh n) 2
    calc ‖iteratedDeriv n h 0‖ ^ 2 / (α ^ n * (n.factorial : ℝ))
        ≤ (derivTypeNorm1 r h * r ^ n) ^ 2 / (α ^ n * (n.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = derivTypeNorm1 r h ^ 2 * ((r ^ 2 / α) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, div_pow]
          field_simp [hpos.ne', hfac.ne']
  have hsq_le : ‖f‖ ^ 2 ≤ (Real.exp (r ^ 2 / (2 * α)) * derivTypeNorm1 r h) ^ 2 := by
    calc ‖f‖ ^ 2
        = ∑' n : ℕ, ‖iteratedDeriv n h 0‖ ^ 2 / (α ^ n * (n.factorial : ℝ)) :=
          hparseval.tsum_eq.symm
      _ ≤ ∑' n : ℕ, derivTypeNorm1 r h ^ 2 * ((r ^ 2 / α) ^ n / (n.factorial : ℝ)) :=
          hparseval.summable.tsum_le_tsum hle hmaj.summable
      _ = derivTypeNorm1 r h ^ 2 * Real.exp (r ^ 2 / α) := hmaj.tsum_eq
      _ = (Real.exp (r ^ 2 / (2 * α)) * derivTypeNorm1 r h) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_comm (derivTypeNorm1 r h ^ 2)]
          congr 2; field_simp [hpos.ne']
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Unit-scale one-variable Bargmann–Fock Parseval bound:
for `r > 0` and `h ∈ E_r^{(1)}`,
`‖ofEntire hh.differentiable hm‖ ≤ exp (r^2 / 2) * derivTypeNorm1 r h`. -/
theorem BargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm1 {r : ℝ} (hr : 0 < r)
    {h : ℂ → ℂ} (hh : HasFiniteDerivTypeNorm1 r h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one hr) :
    ‖BargmannFockSpace.ofEntire hh.differentiable hm‖ ≤
      Real.exp (r ^ 2 / 2) * derivTypeNorm1 r h := by
  simpa only [mul_one] using
    BargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm1_general (α := 1) hr hh hm

end ExponentialTypeFockBridge

/-! ### 2. Planar Bargmann–Fock Orthogonal Projection -/

section PlanarProjection

/-- `bargmannFockSubmodule α` admits an orthogonal projection when `α > 0`. -/
instance instHasOrthogonalProjectionBargmannFockSubmodule (α : ℝ) [hα : Fact (0 < α)] :
    (bargmannFockSubmodule α).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _
    (bargmannFockSubmodule α)
    (isClosed_bargmannFockSubmodule hα.out).completeSpace_coe

/-- The orthogonal projection `P_α : L²(ℂ, μ_α) →L[ℂ] BargmannFockSpace α`. -/
def bargmannFockProjection (α : ℝ) [Fact (0 < α)] :
    Lp ℂ 2 (gaussianPlanarMeasure α) →L[ℂ] BargmannFockSpace α :=
  (bargmannFockSubmodule α).orthogonalProjectionOnto

variable {α : ℝ} [Fact (0 < α)]

/-- Definitional equation for `Complex.bargmannFockProjection`. -/
theorem bargmannFockProjection_def :
    bargmannFockProjection α = (bargmannFockSubmodule α).orthogonalProjectionOnto := rfl

/-- Orthogonal projection adjointness on the right:
`⟪v, bargmannFockProjection α u⟫_ℂ = ⟪BargmannFockSpace.toLp α v, u⟫_ℂ`. -/
theorem inner_bargmannFockProjection_right (v : BargmannFockSpace α)
    (u : Lp ℂ 2 (gaussianPlanarMeasure α)) :
    ⟪v, bargmannFockProjection α u⟫_ℂ = ⟪BargmannFockSpace.toLp α v, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v u

/-- `bargmannFockProjection α` fixes every element in `bargmannFockSubmodule α`. -/
theorem bargmannFockProjection_of_mem {u : Lp ℂ 2 (gaussianPlanarMeasure α)}
    (hu : u ∈ bargmannFockSubmodule α) :
    bargmannFockProjection α u = (⟨u, hu⟩ : BargmannFockSpace α) :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩

/-- `bargmannFockProjection α` fixes `BargmannFockSpace.toLp α v` for every
`v : BargmannFockSpace α`. -/
@[simp] theorem bargmannFockProjection_toLp (v : BargmannFockSpace α) :
    bargmannFockProjection α (BargmannFockSpace.toLp α v) = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

/-- The orthogonal projection `bargmannFockProjection α` is contractive:
`‖bargmannFockProjection α u‖ ≤ ‖u‖`. -/
theorem norm_bargmannFockProjection_le (u : Lp ℂ 2 (gaussianPlanarMeasure α)) :
    ‖bargmannFockProjection α u‖ ≤ ‖u‖ := by
  have h := (bargmannFockSubmodule α).norm_starProjection_apply_le u
  rwa [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe] at h

/-- Uniqueness criterion for `bargmannFockProjection α`: if `u` and `v` have equal inner
products against every normalized monomial `fockMonomial α n`, then
`bargmannFockProjection α u = v`. -/
theorem bargmannFockProjection_eq_of_inner_monomial_eq {u : Lp ℂ 2 (gaussianPlanarMeasure α)}
    {v : BargmannFockSpace α}
    (h : ∀ n : ℕ, ⟪BargmannFockSpace.toLp α (fockMonomial α n), u⟫_ℂ = ⟪fockMonomial α n, v⟫_ℂ) :
    bargmannFockProjection α u = v := by
  have horth : bargmannFockProjection α u - v ∈
      (Submodule.span ℂ (Set.range (fockMonomial α)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    rintro _ ⟨n, rfl⟩
    rw [inner_sub_right, inner_bargmannFockProjection_right, h n, sub_self]
  rw [orthogonal_span_fockMonomial_eq_bot, Submodule.mem_bot, sub_eq_zero] at horth
  exact horth

/-- Monomials span a dense subspace of `BargmannFockSpace α`. -/
theorem topologicalClosure_span_fockMonomial :
    (Submodule.span ℂ (Set.range (fockMonomial α))).topologicalClosure = ⊤ := by
  rw [← coe_fockMonomialBasis (α := α)]
  exact (fockMonomialBasis α).dense_span

end PlanarProjection

/-! ### 3. Unbounded Fock Toeplitz Operators on `BargmannFockSpace 1` -/

section FockToeplitzOperator

/-- Domain predicate for the unbounded Fock Toeplitz operator $T_\varphi$ on
$\mathcal{F}^2(\mathbb{C})$: `φ * h ∈ L²(ℂ, μ₁)`. -/
def InFockToeplitzDom (φ : ℂ → ℂ) (h : BargmannFockSpace 1) : Prop :=
  MemLp (fun z ↦ φ z * h z) 2 (gaussianPlanarMeasure 1)

/-- Definitional characterization of `Complex.InFockToeplitzDom`. -/
theorem inFockToeplitzDom_def (φ : ℂ → ℂ) (h : BargmannFockSpace 1) :
    InFockToeplitzDom φ h ↔ MemLp (fun z ↦ φ z * h z) 2 (gaussianPlanarMeasure 1) := Iff.rfl

/-- Membership characterization of `Complex.InFockToeplitzDom`. -/
@[simp, grind =] theorem inFockToeplitzDom_iff (φ : ℂ → ℂ) (h : BargmannFockSpace 1) :
    InFockToeplitzDom φ h ↔ MemLp (fun z ↦ φ z * h z) 2 (gaussianPlanarMeasure 1) := Iff.rfl

/-- `0` lies in the domain of `fockToeplitz φ` for every symbol `φ`. -/
theorem inFockToeplitzDom_zero (φ : ℂ → ℂ) : InFockToeplitzDom φ 0 := by
  rw [inFockToeplitzDom_iff]
  simp

/-- Additivity of `InFockToeplitzDom φ` in the vector argument. -/
theorem InFockToeplitzDom.add {φ : ℂ → ℂ} {h₁ h₂ : BargmannFockSpace 1}
    (hh₁ : InFockToeplitzDom φ h₁) (hh₂ : InFockToeplitzDom φ h₂) :
    InFockToeplitzDom φ (h₁ + h₂) := by
  rw [inFockToeplitzDom_iff] at hh₁ hh₂ ⊢
  have heq : (fun z ↦ φ z * (h₁ + h₂) z) = (fun z ↦ φ z * h₁ z) + (fun z ↦ φ z * h₂ z) := by
    ext z; simp [mul_add]
  rw [heq]; exact hh₁.add hh₂

/-- Complex scalar-multiplication closure of `InFockToeplitzDom φ`. -/
theorem InFockToeplitzDom.smul {φ : ℂ → ℂ} (c : ℂ) {h : BargmannFockSpace 1}
    (hh : InFockToeplitzDom φ h) : InFockToeplitzDom φ (c • h) := by
  rw [inFockToeplitzDom_iff] at hh ⊢
  simpa [mul_left_comm] using hh.const_mul c

/-- Additivity of `InFockToeplitzDom` in the symbol argument. -/
theorem InFockToeplitzDom.add_symbol {φ ψ : ℂ → ℂ} {h : BargmannFockSpace 1}
    (hφ : InFockToeplitzDom φ h) (hψ : InFockToeplitzDom ψ h) :
    InFockToeplitzDom (fun z ↦ φ z + ψ z) h := by
  rw [inFockToeplitzDom_iff] at hφ hψ ⊢
  have heq : (fun z ↦ (φ z + ψ z) * h z) = (fun z ↦ φ z * h z) + (fun z ↦ ψ z * h z) := by
    ext z; simp [add_mul]
  rw [heq]; exact hφ.add hψ

/-- Complex scalar-multiplication closure of `InFockToeplitzDom` in the symbol argument. -/
theorem InFockToeplitzDom.smul_symbol (c : ℂ) {φ : ℂ → ℂ} {h : BargmannFockSpace 1}
    (hφ : InFockToeplitzDom φ h) : InFockToeplitzDom (fun z ↦ c * φ z) h := by
  rw [inFockToeplitzDom_iff] at hφ ⊢
  simpa [mul_assoc] using hφ.const_mul c

/-- The domain $\mathrm{Dom}(T_\varphi)$ as a complex submodule of `BargmannFockSpace 1`. -/
def fockToeplitzDom (φ : ℂ → ℂ) : Submodule ℂ (BargmannFockSpace 1) where
  carrier := {h | InFockToeplitzDom φ h}
  zero_mem' := inFockToeplitzDom_zero φ
  add_mem' := fun hh₁ hh₂ ↦ hh₁.add hh₂
  smul_mem' := fun c _ hh ↦ hh.smul c

/-- Membership characterization for `Complex.fockToeplitzDom`. -/
@[simp, grind =] theorem mem_fockToeplitzDom_iff (φ : ℂ → ℂ) (h : BargmannFockSpace 1) :
    h ∈ fockToeplitzDom φ ↔ InFockToeplitzDom φ h := Iff.rfl

/-- Action of the unbounded Fock Toeplitz operator $T_\varphi h = P(\varphi h)$ on an element
`h : BargmannFockSpace 1` satisfying `hh : InFockToeplitzDom φ h`. -/
def fockToeplitz (φ : ℂ → ℂ) (h : BargmannFockSpace 1) (hh : InFockToeplitzDom φ h) :
    BargmannFockSpace 1 :=
  bargmannFockProjection 1 (hh.toLp (fun z ↦ φ z * h z))

/-- Definitional equation for `Complex.fockToeplitz`. -/
theorem fockToeplitz_def (φ : ℂ → ℂ) (h : BargmannFockSpace 1) (hh : InFockToeplitzDom φ h) :
    fockToeplitz φ h hh = bargmannFockProjection 1 (hh.toLp (fun z ↦ φ z * h z)) := rfl

/-- Inner product against `fockToeplitz φ h hh` as a Gaussian integral:
`⟪v, fockToeplitz φ h hh⟫_ℂ = ∫ z, conj (v z) * (φ z * h z) ∂gaussianPlanarMeasure 1`. -/
theorem inner_fockToeplitz_right (φ : ℂ → ℂ) (v h : BargmannFockSpace 1)
    (hh : InFockToeplitzDom φ h) :
    ⟪v, fockToeplitz φ h hh⟫_ℂ =
      ∫ z : ℂ, conj (v z) * (φ z * h z) ∂gaussianPlanarMeasure 1 := by
  rw [fockToeplitz_def, inner_bargmannFockProjection_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [v.coeFn_ae_eq, hh.coeFn_toLp] with z hv hφh
  change ⟪(BargmannFockSpace.toLp 1 v : ℂ → ℂ) z, (hh.toLp _ : ℂ → ℂ) z⟫_ℂ =
    conj (v z) * (φ z * h z)
  rw [RCLike.inner_apply, hv, hφh, mul_comm]

/-- Reproducing-kernel integral formula for `fockToeplitz`:
`(fockToeplitz φ h hh) w = ∫ z, exp (w * conj z) * (φ z * h z) ∂gaussianPlanarMeasure 1`. -/
theorem fockToeplitz_apply (φ : ℂ → ℂ) (h : BargmannFockSpace 1) (hh : InFockToeplitzDom φ h)
    (w : ℂ) :
    fockToeplitz φ h hh w =
      ∫ z : ℂ, Complex.exp (w * conj z) * (φ z * h z) ∂gaussianPlanarMeasure 1 := by
  rw [← inner_fockKernel_left w (fockToeplitz φ h hh), inner_fockToeplitz_right]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [fockKernel_apply, Complex.ofReal_one, one_mul, ← Complex.exp_conj]
  simp only [map_mul, RCLike.conj_conj]

/-- Norm bound `‖fockToeplitz φ h hh‖ ≤ ‖hh.toLp (fun z ↦ φ z * h z)‖`. -/
theorem norm_fockToeplitz_le (φ : ℂ → ℂ) (h : BargmannFockSpace 1) (hh : InFockToeplitzDom φ h) :
    ‖fockToeplitz φ h hh‖ ≤ ‖hh.toLp (fun z ↦ φ z * h z)‖ :=
  norm_bargmannFockProjection_le _

/-- `fockToeplitz` depends only on the symbol a.e. and vector, independent of the domain proof. -/
theorem fockToeplitz_congr_symbol {φ ψ : ℂ → ℂ} (hEq : φ =ᵐ[gaussianPlanarMeasure 1] ψ)
    (h : BargmannFockSpace 1) (hφ : InFockToeplitzDom φ h) (hψ : InFockToeplitzDom ψ h) :
    fockToeplitz φ h hφ = fockToeplitz ψ h hψ := by
  rw [fockToeplitz_def, fockToeplitz_def]
  congr 1; exact MemLp.toLp_congr hφ hψ (hEq.mono fun z hz ↦ by dsimp only; rw [hz])

/-- Additivity of `fockToeplitz` in the vector argument. -/
theorem fockToeplitz_add (φ : ℂ → ℂ) {h₁ h₂ : BargmannFockSpace 1}
    (hh₁ : InFockToeplitzDom φ h₁) (hh₂ : InFockToeplitzDom φ h₂) :
    fockToeplitz φ (h₁ + h₂) (hh₁.add hh₂) = fockToeplitz φ h₁ hh₁ + fockToeplitz φ h₂ hh₂ := by
  rw [fockToeplitz_def, fockToeplitz_def, fockToeplitz_def, ← map_add]
  congr 1; ext1
  filter_upwards [(hh₁.add hh₂).coeFn_toLp, Lp.coeFn_add (hh₁.toLp _) (hh₂.toLp _),
    hh₁.coeFn_toLp, hh₂.coeFn_toLp] with z h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, RKHS.coe_add, Pi.add_apply, mul_add]

/-- Scalar-multiplication linearity of `fockToeplitz` in the vector argument. -/
theorem fockToeplitz_smul (φ : ℂ → ℂ) (c : ℂ) {h : BargmannFockSpace 1}
    (hh : InFockToeplitzDom φ h) :
    fockToeplitz φ (c • h) (hh.smul c) = c • fockToeplitz φ h hh := by
  rw [fockToeplitz_def, fockToeplitz_def, ← map_smul]
  congr 1; ext1
  filter_upwards [(hh.smul c).coeFn_toLp, Lp.coeFn_smul c (hh.toLp _), hh.coeFn_toLp]
    with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Additivity of `fockToeplitz` in the symbol argument. -/
theorem fockToeplitz_add_symbol {φ ψ : ℂ → ℂ} {h : BargmannFockSpace 1}
    (hφ : InFockToeplitzDom φ h) (hψ : InFockToeplitzDom ψ h) :
    fockToeplitz (fun z ↦ φ z + ψ z) h (hφ.add_symbol hψ) =
      fockToeplitz φ h hφ + fockToeplitz ψ h hψ := by
  rw [fockToeplitz_def, fockToeplitz_def, fockToeplitz_def, ← map_add]
  congr 1; ext1
  filter_upwards [(hφ.add_symbol hψ).coeFn_toLp, Lp.coeFn_add (hφ.toLp _) (hψ.toLp _),
    hφ.coeFn_toLp, hψ.coeFn_toLp] with z h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, add_mul]

/-- Scalar-multiplication linearity of `fockToeplitz` in the symbol argument. -/
theorem fockToeplitz_smul_symbol (c : ℂ) {φ : ℂ → ℂ} {h : BargmannFockSpace 1}
    (hφ : InFockToeplitzDom φ h) :
    fockToeplitz (fun z ↦ c * φ z) h (hφ.smul_symbol c) = c • fockToeplitz φ h hφ := by
  rw [fockToeplitz_def, fockToeplitz_def, ← map_smul]
  congr 1; ext1
  filter_upwards [(hφ.smul_symbol c).coeFn_toLp, Lp.coeFn_smul c (hφ.toLp _), hφ.coeFn_toLp]
    with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_assoc]

/-- The zero symbol induces the zero Toeplitz operator. -/
theorem fockToeplitz_zero_symbol (h : BargmannFockSpace 1)
    (hh : InFockToeplitzDom (fun _ ↦ 0) h := by
      rw [inFockToeplitzDom_iff]; simp) :
    fockToeplitz (fun _ ↦ 0) h hh = 0 := by
  rw [fockToeplitz_def]
  have hzero : hh.toLp (fun z ↦ (0 : ℂ) * h z) = 0 := by
    ext1; filter_upwards [hh.coeFn_toLp, Lp.coeFn_zero ℂ 2 (gaussianPlanarMeasure 1)] with z h1 h2
    rw [h1, h2, zero_mul, Pi.zero_apply]
  rw [hzero, map_zero]

/-- A constant symbol acts as scalar multiplication on `BargmannFockSpace 1`. -/
theorem fockToeplitz_const (c : ℂ) (h : BargmannFockSpace 1)
    (hh : InFockToeplitzDom (fun _ ↦ c) h := by
      rw [inFockToeplitzDom_iff]; exact h.memLp.const_mul c) :
    fockToeplitz (fun _ ↦ c) h hh = c • h := by
  rw [fockToeplitz_def]
  have heq : hh.toLp (fun z ↦ c * h z) = BargmannFockSpace.toLp 1 (c • h) := by
    ext1; filter_upwards [hh.coeFn_toLp, (c • h).coeFn_ae_eq] with z h1 h2
    rw [h1, h2, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq, bargmannFockProjection_toLp]

/-- Analytic Toeplitz operator: if `f` is entire and `f * h ∈ L²(μ₁)`, then
`fockToeplitz f h hh` equals `BargmannFockSpace.ofEntire` of `z ↦ f z * h z`. -/
theorem fockToeplitz_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : BargmannFockSpace 1)
    (hh : InFockToeplitzDom f h) :
    fockToeplitz f h hh =
      BargmannFockSpace.ofEntire (f := fun z ↦ f z * h z) (hf.mul h.differentiable)
        ((inFockToeplitzDom_iff f h).mp hh) := by
  rw [fockToeplitz_def]
  have hmem : hh.toLp (fun z ↦ f z * h z) ∈ bargmannFockSubmodule 1 :=
    ⟨fun z ↦ f z * h z, hf.mul h.differentiable, hh.coeFn_toLp⟩
  rw [bargmannFockProjection_of_mem hmem]; rfl

end FockToeplitzOperator

/-! ### 4. Gaussian Growth Spaces $\mathcal{D}_c$, $\mathrm{Sym}(\mathbb{C})$, and
$\mathcal{H}(\mathbb{C})$ -/

section GaussianInvariantSpaces

private lemma gaussianPlanarMeasure_ac_volume (α : ℝ) :
    gaussianPlanarMeasure α ≪ volume :=
  withDensity_absolutelyContinuous _ _

private lemma volume_ac_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) :
    (volume : Measure ℂ) ≪ gaussianPlanarMeasure α :=
  withDensity_absolutelyContinuous' (measurable_gaussianPlanarDensity α).aemeasurable
    (ae_of_all _ fun _ ↦ by
      simp only [gaussianPlanarDensity_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity)

private lemma gaussianPlanarMeasure_equiv_volume_ae {α : ℝ} (hα : 0 < α) {p : ℂ → Prop} :
    (∀ᵐ z ∂gaussianPlanarMeasure α, p z) ↔ ∀ᵐ z ∂(volume : Measure ℂ), p z :=
  ⟨fun h ↦ (volume_ac_gaussianPlanarMeasure hα).ae_le h,
   fun h ↦ (gaussianPlanarMeasure_ac_volume α).ae_le h⟩

private lemma aestronglyMeasurable_gaussianPlanarMeasure_iff {α : ℝ} (hα : 0 < α)
    {E : Type*} [TopologicalSpace E] {u : ℂ → E} :
    AEStronglyMeasurable u (gaussianPlanarMeasure α) ↔ AEStronglyMeasurable u volume :=
  ⟨fun h ↦ h.mono_ac (volume_ac_gaussianPlanarMeasure hα),
   fun h ↦ h.mono_ac (gaussianPlanarMeasure_ac_volume α)⟩

/-- The Gaussian growth space $\mathcal{D}_c$: measurable (a.e.-strongly measurable) functions
`u : ℂ → ℂ` with `u z * exp (-c * ‖z‖^2) ∈ L^∞(ℂ, volume)`. -/
def MemFockGrowth (c : ℝ) (u : ℂ → ℂ) : Prop :=
  AEStronglyMeasurable u volume ∧
    MemLp (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)) ∞ volume

/-- Definitional unfolding of `Complex.MemFockGrowth`. -/
theorem memFockGrowth_def (c : ℝ) (u : ℂ → ℂ) :
    MemFockGrowth c u ↔
      AEStronglyMeasurable u volume ∧
        MemLp (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)) ∞ volume := Iff.rfl

/-- Equivalent `L^∞` formulation of `MemFockGrowth c u` using `gaussianPlanarMeasure 1`. -/
theorem memFockGrowth_iff_gaussianPlanarMeasure (c : ℝ) (u : ℂ → ℂ) :
    MemFockGrowth c u ↔
      AEStronglyMeasurable u (gaussianPlanarMeasure 1) ∧
        MemLp (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)) ∞ (gaussianPlanarMeasure 1) := by
  have hac1 := gaussianPlanarMeasure_ac_volume 1
  have hac2 := volume_ac_gaussianPlanarMeasure zero_lt_one
  rw [memFockGrowth_def, aestronglyMeasurable_gaussianPlanarMeasure_iff zero_lt_one]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : eLpNormEssSup (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)) volume < ∞ := by
      simpa only [eLpNorm_exponent_top h.aestronglyMeasurable] using h.eLpNorm_lt_top
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
    exact memLp_top_of_bound (h.aestronglyMeasurable.mono_ac hac1) (C : ℝ) (hac1.ae_le hC)
  · have hlt : eLpNormEssSup (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ))
        (gaussianPlanarMeasure 1) < ∞ := by
      simpa only [eLpNorm_exponent_top h.aestronglyMeasurable] using h.eLpNorm_lt_top
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
    exact memLp_top_of_bound (h.aestronglyMeasurable.mono_ac hac2) (C : ℝ) (hac2.ae_le hC)

/-- Explicit almost-everywhere Gaussian-bound characterization of `MemFockGrowth c u`. -/
theorem memFockGrowth_iff_ae_bound (c : ℝ) (u : ℂ → ℂ) :
    MemFockGrowth c u ↔
      AEStronglyMeasurable u volume ∧
        ∃ M ≥ 0, ∀ᵐ z ∂(volume : Measure ℂ), ‖u z‖ ≤ M * Real.exp (c * ‖z‖ ^ 2) := by
  rw [memFockGrowth_def]
  refine and_congr_right fun hu ↦ ⟨fun h ↦ ?_, fun ⟨M, hM, hbound⟩ ↦ ?_⟩
  · have hlt : eLpNormEssSup (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)) volume < ∞ := by
      simpa only [eLpNorm_exponent_top h.aestronglyMeasurable] using h.eLpNorm_lt_top
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
    refine ⟨C, C.coe_nonneg, ?_⟩
    filter_upwards [hC] with z hz
    have hz' : ‖u z‖ * Real.exp (-c * ‖z‖ ^ 2) ≤ (C : ℝ) := by
      have h1 : ‖u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)‖ ≤ (C : ℝ) := hz
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    calc ‖u z‖ = ‖u z‖ * Real.exp (-c * ‖z‖ ^ 2) * Real.exp (c * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (C : ℝ) * Real.exp (c * ‖z‖ ^ 2) := by gcongr
  · have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ u z * (Real.exp (-c * ‖z‖ ^ 2) : ℂ)) volume :=
      hu.mul (by fun_prop)
    refine memLp_top_of_bound hmeas M ?_
    filter_upwards [hbound] with z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖u z‖ * Real.exp (-c * ‖z‖ ^ 2)
        ≤ M * Real.exp (c * ‖z‖ ^ 2) * Real.exp (-c * ‖z‖ ^ 2) := by gcongr
      _ = M := by rw [mul_assoc, ← Real.exp_add]; simp

/-- For continuous functions `u : ℂ → ℂ`, `MemFockGrowth c u` is equivalent to an everywhere
pointwise bound `‖u z‖ ≤ M * exp (c * ‖z‖ ^ 2)`. -/
theorem memFockGrowth_iff_forall_bound {c : ℝ} {u : ℂ → ℂ} (hu : Continuous u) :
    MemFockGrowth c u ↔ ∃ M ≥ 0, ∀ z : ℂ, ‖u z‖ ≤ M * Real.exp (c * ‖z‖ ^ 2) := by
  rw [memFockGrowth_iff_ae_bound]
  refine ⟨fun ⟨_, M, hM, hbound⟩ ↦ ⟨M, hM, fun z ↦ ?_⟩,
    fun ⟨M, hM, hbound⟩ ↦ ⟨hu.aestronglyMeasurable, M, hM, ae_of_all _ hbound⟩⟩
  let S : Set ℂ := {w : ℂ | ‖u w‖ ≤ M * Real.exp (c * ‖w‖ ^ 2)}
  have hcl : IsClosed S := isClosed_le hu.norm (by fun_prop)
  have hdense : Dense S := by
    rw [Metric.dense_iff]
    intro w r hr
    by_contra hne
    have hdisj : ball w r ∩ S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hsub : ball w r ⊆ Sᶜ := fun x hx hS ↦ by
      have : x ∈ ball w r ∩ S := ⟨hx, hS⟩
      rw [hdisj] at this; exact this
    have hzero : volume (ball w r) = 0 := measure_mono_null hsub (ae_iff.mp hbound)
    exact (measure_ball_pos volume w hr).ne' hzero
  have hzS : z ∈ S := by rw [← hcl.closure_eq]; exact hdense z
  exact hzS

/-- Monotonicity of `MemFockGrowth c` in `c`. -/
theorem MemFockGrowth.mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {u : ℂ → ℂ} (hu : MemFockGrowth c₁ u) :
    MemFockGrowth c₂ u := by
  rw [memFockGrowth_iff_ae_bound] at hu ⊢
  obtain ⟨hmeas, M, hM, hb⟩ := hu
  refine ⟨hmeas, M, hM, hb.mono fun z hz ↦ hz.trans ?_⟩
  gcongr

/-- Closure of `MemFockGrowth c` under addition. -/
theorem MemFockGrowth.add {c : ℝ} {u v : ℂ → ℂ} (hu : MemFockGrowth c u)
    (hv : MemFockGrowth c v) : MemFockGrowth c (u + v) := by
  rw [memFockGrowth_iff_ae_bound] at hu hv ⊢
  obtain ⟨hum, M₁, hM₁, hb₁⟩ := hu
  obtain ⟨hvm, M₂, hM₂, hb₂⟩ := hv
  refine ⟨hum.add hvm, M₁ + M₂, by positivity, ?_⟩
  filter_upwards [hb₁, hb₂] with z h1 h2
  calc ‖u z + v z‖ ≤ ‖u z‖ + ‖v z‖ := norm_add_le _ _
    _ ≤ M₁ * Real.exp (c * ‖z‖ ^ 2) + M₂ * Real.exp (c * ‖z‖ ^ 2) := add_le_add h1 h2
    _ = (M₁ + M₂) * Real.exp (c * ‖z‖ ^ 2) := by ring

/-- Closure of `MemFockGrowth c` under scalar multiplication. -/
theorem MemFockGrowth.smul {c : ℝ} (a : ℂ) {u : ℂ → ℂ} (hu : MemFockGrowth c u) :
    MemFockGrowth c (a • u) := by
  rw [memFockGrowth_iff_ae_bound] at hu ⊢
  obtain ⟨hum, M, hM, hb⟩ := hu
  refine ⟨hum.const_smul a, ‖a‖ * M, by positivity, hb.mono fun z hz ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg a)

/-- Closure of `MemFockGrowth` under pointwise multiplication with added exponents. -/
theorem MemFockGrowth.mul {c₁ c₂ : ℝ} {u v : ℂ → ℂ} (hu : MemFockGrowth c₁ u)
    (hv : MemFockGrowth c₂ v) : MemFockGrowth (c₁ + c₂) (fun z ↦ u z * v z) := by
  rw [memFockGrowth_iff_ae_bound] at hu hv ⊢
  obtain ⟨hum, M₁, hM₁, hb₁⟩ := hu
  obtain ⟨hvm, M₂, hM₂, hb₂⟩ := hv
  refine ⟨hum.mul hvm, M₁ * M₂, by positivity, ?_⟩
  filter_upwards [hb₁, hb₂] with z h1 h2
  rw [norm_mul, add_mul, Real.exp_add]
  calc ‖u z‖ * ‖v z‖ ≤ (M₁ * Real.exp (c₁ * ‖z‖ ^ 2)) * (M₂ * Real.exp (c₂ * ‖z‖ ^ 2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = M₁ * M₂ * (Real.exp (c₁ * ‖z‖ ^ 2) * Real.exp (c₂ * ‖z‖ ^ 2)) := by ring

/-- Closure of `MemFockGrowth c` under complex conjugation. -/
theorem MemFockGrowth.conj {c : ℝ} {u : ℂ → ℂ} (hu : MemFockGrowth c u) :
    MemFockGrowth c (fun z ↦ conj (u z)) := by
  rw [memFockGrowth_iff_ae_bound] at hu ⊢
  obtain ⟨hum, M, hM, hb⟩ := hu
  exact ⟨continuous_conj.comp_aestronglyMeasurable hum, M, hM,
    hb.mono fun z hz ↦ by simpa only [RingHomIsometric.norm_map] using hz⟩

/-- Every function in $\mathcal{D}_c$ with `c < 1 / 2` belongs to
`L²(ℂ, gaussianPlanarMeasure 1)`. -/
theorem MemFockGrowth.memLp_gaussianPlanarMeasure {c : ℝ} (hc : c < 1 / 2) {u : ℂ → ℂ}
    (hu : MemFockGrowth c u) : MemLp u 2 (gaussianPlanarMeasure 1) := by
  rw [memFockGrowth_iff_ae_bound] at hu
  obtain ⟨hum, M, hM, hb⟩ := hu
  have hmeas : AEStronglyMeasurable u (gaussianPlanarMeasure 1) :=
    (aestronglyMeasurable_gaussianPlanarMeasure_iff zero_lt_one).mpr hum
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_gaussianPlanarMeasure_iff zero_le_one]
  have hβ : 0 < 1 - 2 * c := by linarith
  have hbase : Integrable (fun z : ℂ ↦ ((1 - 2 * c) / π) * Real.exp (-(1 - 2 * c) * ‖z‖ ^ 2))
      volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hdens_meas : AEStronglyMeasurable (fun z : ℂ ↦ (1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) volume :=
    (by fun_prop : Continuous fun z : ℂ ↦ (1 / π) * Real.exp (-1 * ‖z‖ ^ 2)).aestronglyMeasurable
  refine (hbase.const_mul (M ^ 2 / (1 - 2 * c))).mono' (hdens_meas.smul (hum.norm.pow 2)) ?_
  filter_upwards [hb] with z hz
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have hsq : ‖u z‖ ^ 2 ≤ M ^ 2 * Real.exp (2 * c * ‖z‖ ^ 2) := by
    calc ‖u z‖ ^ 2 ≤ (M * Real.exp (c * ‖z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = M ^ 2 * Real.exp (2 * c * ‖z‖ ^ 2) := by
          rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]; ring_nf
  have hexp_mul : Real.exp (-1 * ‖z‖ ^ 2) * Real.exp (2 * c * ‖z‖ ^ 2) =
      Real.exp (-(1 - 2 * c) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 / π) * Real.exp (-1 * ‖z‖ ^ 2) * ‖u z‖ ^ 2
      ≤ (1 / π) * Real.exp (-1 * ‖z‖ ^ 2) * (M ^ 2 * Real.exp (2 * c * ‖z‖ ^ 2)) := by gcongr
    _ = (1 / π) * M ^ 2 * (Real.exp (-1 * ‖z‖ ^ 2) * Real.exp (2 * c * ‖z‖ ^ 2)) := by ring
    _ = M ^ 2 / (1 - 2 * c) * (((1 - 2 * c) / π) * Real.exp (-(1 - 2 * c) * ‖z‖ ^ 2)) := by
        rw [hexp_mul]; field_simp [hβ.ne', Real.pi_pos.ne']

/-- Completing-the-square inequality: for `c > 0`, `r : ℝ`, and `z : ℂ`,
`Real.exp (r * ‖z‖) ≤ Real.exp (r ^ 2 / (4 * c)) * Real.exp (c * ‖z‖ ^ 2)`. -/
theorem exp_mul_norm_le_exp_sq {c : ℝ} (hc : 0 < c) (r : ℝ) (z : ℂ) :
    Real.exp (r * ‖z‖) ≤ Real.exp (r ^ 2 / (4 * c)) * Real.exp (c * ‖z‖ ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hsq : 0 ≤ (2 * c * ‖z‖ - r) ^ 2 := sq_nonneg _
  have hmul : 4 * c * (r * ‖z‖) ≤ 4 * c * (r ^ 2 / (4 * c) + c * ‖z‖ ^ 2) := by
    have h4c : 4 * c ≠ 0 := by positivity
    calc 4 * c * (r * ‖z‖) ≤ 4 * c * (r * ‖z‖) + (2 * c * ‖z‖ - r) ^ 2 := by linarith
      _ = r ^ 2 + 4 * c ^ 2 * ‖z‖ ^ 2 := by ring
      _ = 4 * c * (r ^ 2 / (4 * c) + c * ‖z‖ ^ 2) := by field_simp [h4c]
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- The symbol class $\mathrm{Sym}(\mathbb{C}) = \bigcap_{c > 0} \mathcal{D}_c$. -/
def IsFockSymbol (φ : ℂ → ℂ) : Prop := ∀ c > 0, MemFockGrowth c φ

/-- Definitional characterization of `Complex.IsFockSymbol`. -/
theorem isFockSymbol_def (φ : ℂ → ℂ) : IsFockSymbol φ ↔ ∀ c > 0, MemFockGrowth c φ := Iff.rfl

/-- Characterization of `Complex.IsFockSymbol`. -/
@[simp, grind =] theorem isFockSymbol_iff (φ : ℂ → ℂ) :
    IsFockSymbol φ ↔ ∀ c > 0, MemFockGrowth c φ := Iff.rfl

/-- `0` is a Fock symbol. -/
theorem isFockSymbol_zero : IsFockSymbol (0 : ℂ → ℂ) := fun c _ ↦
  (memFockGrowth_iff_forall_bound continuous_const).mpr
    ⟨0, le_rfl, fun _ ↦ by change ‖(0 : ℂ)‖ ≤ _; simp⟩

/-- Constant functions are Fock symbols. -/
theorem isFockSymbol_const (a : ℂ) : IsFockSymbol (fun _ ↦ a) := fun c hc ↦
  (memFockGrowth_iff_forall_bound continuous_const).mpr
    ⟨‖a‖, norm_nonneg a, fun z ↦ by
      have h1 : (1 : ℝ) ≤ Real.exp (c * ‖z‖ ^ 2) := Real.one_le_exp (by positivity)
      simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg a)⟩

/-- Closure of `IsFockSymbol` under addition. -/
theorem IsFockSymbol.add {φ ψ : ℂ → ℂ} (hφ : IsFockSymbol φ) (hψ : IsFockSymbol ψ) :
    IsFockSymbol (φ + ψ) := fun c hc ↦ (hφ c hc).add (hψ c hc)

/-- Closure of `IsFockSymbol` under complex scalar multiplication. -/
theorem IsFockSymbol.smul (a : ℂ) {φ : ℂ → ℂ} (hφ : IsFockSymbol φ) :
    IsFockSymbol (a • φ) := fun c hc ↦ (hφ c hc).smul a

/-- Closure of `IsFockSymbol` under complex conjugation. -/
theorem IsFockSymbol.conj {φ : ℂ → ℂ} (hφ : IsFockSymbol φ) :
    IsFockSymbol (fun z ↦ conj (φ z)) := fun c hc ↦ (hφ c hc).conj

/-- Closure of `IsFockSymbol` under pointwise multiplication. -/
theorem IsFockSymbol.mul {φ ψ : ℂ → ℂ} (hφ : IsFockSymbol φ) (hψ : IsFockSymbol ψ) :
    IsFockSymbol (fun z ↦ φ z * ψ z) := fun c hc ↦ by
  simpa [add_halves] using (hφ (c / 2) (half_pos hc)).mul (hψ (c / 2) (half_pos hc))

/-- The symbol class $\mathrm{Sym}(\mathbb{C})$ as a complex submodule of `ℂ → ℂ`. -/
def fockSymbolSubmodule : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | IsFockSymbol φ}
  zero_mem' := isFockSymbol_zero
  add_mem' := fun hφ hψ ↦ hφ.add hψ
  smul_mem' := fun a _ hφ ↦ hφ.smul a

/-- Membership characterization for `Complex.fockSymbolSubmodule`. -/
@[simp, grind =] theorem mem_fockSymbolSubmodule_iff (φ : ℂ → ℂ) :
    φ ∈ fockSymbolSubmodule ↔ IsFockSymbol φ := Iff.rfl

/-- Every 1D entire function of exponential type belongs to $\mathrm{Sym}(\mathbb{C})$. -/
theorem IsExponentialType1.isFockSymbol {h : ℂ → ℂ} (hh : IsExponentialType1 h) :
    IsFockSymbol h := fun c hc ↦ by
  obtain ⟨hd, C, hC, a, _, hb⟩ := (isExponentialType1_def h).mp hh
  rw [memFockGrowth_iff_forall_bound hd.continuous]
  refine ⟨C * Real.exp (a ^ 2 / (4 * c)), by positivity, fun z ↦ ?_⟩
  calc ‖h z‖ ≤ C * Real.exp (a * ‖z‖) := hb z
    _ ≤ C * (Real.exp (a ^ 2 / (4 * c)) * Real.exp (c * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_mul_norm_le_exp_sq hc a z) hC.le
    _ = C * Real.exp (a ^ 2 / (4 * c)) * Real.exp (c * ‖z‖ ^ 2) := by ring

/-- Every harmonic function `f + conj g` with `f, g ∈ H(1)` belongs to
$\mathrm{Sym}(\mathbb{C})$. -/
theorem isFockSymbol_harmonic {f g : ℂ → ℂ} (hf : IsExponentialType1 f)
    (hg : IsExponentialType1 g) : IsFockSymbol (fun z ↦ f z + conj (g z)) :=
  hf.isFockSymbol.add hg.isFockSymbol.conj

/-- Negative witness: `z ↦ exp (z ^ 2)` does not belong to $\mathrm{Sym}(\mathbb{C})$. -/
theorem not_isFockSymbol_exp_sq : ¬ IsFockSymbol (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
  intro hsym
  obtain ⟨M, _, hbound⟩ := (memFockGrowth_iff_forall_bound (by fun_prop)).mp
    (hsym (1 / 2) (by norm_num))
  let t : ℝ := Real.sqrt (2 * (max 0 (Real.log (M + 1)) + 1))
  have ht_sq : t ^ 2 = 2 * (max 0 (Real.log (M + 1)) + 1) := Real.sq_sqrt (by positivity)
  have h1 := hbound (t : ℂ)
  have hre : ((t : ℂ) ^ 2).re = t ^ 2 := by
    rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have hlt : M * Real.exp (1 / 2 * t ^ 2) < (M + 1) * Real.exp (1 / 2 * t ^ 2) := by
    have hexp : 0 < Real.exp (1 / 2 * t ^ 2) := Real.exp_pos _
    nlinarith
  have hle : Real.exp (t ^ 2) ≤ Real.exp (Real.log (M + 1) + 1 / 2 * t ^ 2) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
    exact h1.trans hlt.le
  have hlin := Real.exp_le_exp.mp hle
  have hlog : Real.log (M + 1) ≤ max 0 (Real.log (M + 1)) := le_max_right _ _
  linarith

/-- The holomorphic Gaussian invariant space
$\mathcal{H}(\mathbb{C}) = (\bigcup_{0 < c < 1/2} \mathcal{D}_c) \cap \mathcal{O}(\mathbb{C})$. -/
def MemFockInvariantSpace (h : ℂ → ℂ) : Prop :=
  Differentiable ℂ h ∧ ∃ c, 0 < c ∧ c < 1 / 2 ∧ MemFockGrowth c h

/-- Definitional unfolding of `Complex.MemFockInvariantSpace`. -/
theorem memFockInvariantSpace_def (h : ℂ → ℂ) :
    MemFockInvariantSpace h ↔
      Differentiable ℂ h ∧ ∃ c, 0 < c ∧ c < 1 / 2 ∧ MemFockGrowth c h := Iff.rfl

/-- Every function in $\mathcal{H}(\mathbb{C})$ belongs to `L²(ℂ, gaussianPlanarMeasure 1)`. -/
theorem MemFockInvariantSpace.memLp_gaussianPlanarMeasure {h : ℂ → ℂ}
    (hh : MemFockInvariantSpace h) : MemLp h 2 (gaussianPlanarMeasure 1) := by
  obtain ⟨_, c, _, hc2, hgr⟩ := hh
  exact hgr.memLp_gaussianPlanarMeasure hc2

/-- Every 1D entire function of exponential type lies in $\mathcal{H}(\mathbb{C})$. -/
theorem IsExponentialType1.memFockInvariantSpace {h : ℂ → ℂ} (hh : IsExponentialType1 h) :
    MemFockInvariantSpace h :=
  ⟨hh.differentiable, 1 / 4, by norm_num, by norm_num, hh.isFockSymbol (1 / 4) (by norm_num)⟩

/-- Negative witness: `z ↦ exp (z ^ 2 / 2)` does not belong to $\mathcal{H}(\mathbb{C})$. -/
theorem not_memFockInvariantSpace_exp_half_sq :
    ¬ MemFockInvariantSpace (fun z : ℂ ↦ Complex.exp (z ^ 2 / 2)) := by
  rintro ⟨hd, c, _, hc2, hgr⟩
  obtain ⟨M, hM, hbound⟩ := (memFockGrowth_iff_forall_bound hd.continuous).mp hgr
  have hpos : 0 < 1 / 2 - c := by linarith
  let t : ℝ := Real.sqrt ((max 0 (Real.log (M + 1)) + 1) / (1 / 2 - c))
  have ht_sq : t ^ 2 = (max 0 (Real.log (M + 1)) + 1) / (1 / 2 - c) :=
    Real.sq_sqrt (by positivity)
  have h1 := hbound (t : ℂ)
  have hre : (((t : ℂ) ^ 2 / 2).re) = t ^ 2 / 2 := by
    rw [show (t : ℂ) ^ 2 / 2 = ((t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have hlt : M * Real.exp (c * t ^ 2) < (M + 1) * Real.exp (c * t ^ 2) := by
    have hexp : 0 < Real.exp (c * t ^ 2) := Real.exp_pos _
    nlinarith
  have hle : Real.exp (t ^ 2 / 2) ≤ Real.exp (Real.log (M + 1) + c * t ^ 2) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
    exact h1.trans hlt.le
  have hlin := Real.exp_le_exp.mp hle
  have hkey : (1 / 2 - c) * t ^ 2 = max 0 (Real.log (M + 1)) + 1 := by
    rw [ht_sq]; exact mul_div_cancel₀ _ hpos.ne'
  have hlog : Real.log (M + 1) ≤ max 0 (Real.log (M + 1)) := le_max_right _ _
  linarith

/-- The dense invariant subspace $\mathcal{H}(\mathbb{C})$ lifted as a complex submodule of
`BargmannFockSpace 1`. -/
def fockInvariantSubmodule : Submodule ℂ (BargmannFockSpace 1) where
  carrier := {h | ∃ c, 0 < c ∧ c < 1 / 2 ∧ MemFockGrowth c (h : ℂ → ℂ)}
  zero_mem' := ⟨1 / 4, by norm_num, by norm_num, by
    simpa using isFockSymbol_zero (1 / 4) (by norm_num)⟩
  add_mem' := fun {h₁ h₂} ⟨c₁, hc₁0, hc₁2, h1⟩ ⟨c₂, hc₂0, hc₂2, h2⟩ ↦ by
    refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁0 (le_max_left _ _), max_lt hc₁2 hc₂2, ?_⟩
    simpa [RKHS.coe_add] using (h1.mono (le_max_left c₁ c₂)).add (h2.mono (le_max_right c₁ c₂))
  smul_mem' := fun a {h} ⟨c, hc0, hc2, hh⟩ ↦
    ⟨c, hc0, hc2, by simpa [RKHS.coe_smul] using hh.smul a⟩

/-- Membership characterization for `Complex.fockInvariantSubmodule`. -/
@[simp, grind =] theorem mem_fockInvariantSubmodule_iff (h : BargmannFockSpace 1) :
    h ∈ fockInvariantSubmodule ↔ ∃ c, 0 < c ∧ c < 1 / 2 ∧ MemFockGrowth c (h : ℂ → ℂ) := Iff.rfl

/-- Equivalent characterization of `h ∈ fockInvariantSubmodule` via `MemFockInvariantSpace`. -/
theorem mem_fockInvariantSubmodule_iff_memFockInvariantSpace (h : BargmannFockSpace 1) :
    h ∈ fockInvariantSubmodule ↔ MemFockInvariantSpace (h : ℂ → ℂ) :=
  ⟨fun hh ↦ ⟨h.differentiable, hh⟩, fun hh ↦ hh.2⟩

/-- Every reproducing kernel `fockKernel 1 a` lies in `fockInvariantSubmodule`. -/
theorem fockKernel_mem_fockInvariantSubmodule (a : ℂ) :
    fockKernel 1 a ∈ fockInvariantSubmodule := by
  have hexp : IsExponentialType1 (fockKernel 1 a : ℂ → ℂ) :=
    (isExponentialType1_def _).mpr
      ⟨(fockKernel 1 a).differentiable, 1, zero_lt_one, ‖a‖ + 1, by positivity, fun z ↦ by
        rw [fockKernel_apply, Complex.ofReal_one, one_mul, one_mul, Complex.norm_exp,
          Real.exp_le_exp]
        calc (conj a * z).re ≤ ‖conj a * z‖ := Complex.re_le_norm _
          _ = ‖a‖ * ‖z‖ := by rw [norm_mul, RingHomIsometric.norm_map]
          _ ≤ (‖a‖ + 1) * ‖z‖ := by nlinarith [norm_nonneg z]⟩
  exact hexp.memFockInvariantSpace.2

/-- Every normalized monomial `fockMonomial 1 n` lies in `fockInvariantSubmodule`. -/
theorem fockMonomial_mem_fockInvariantSubmodule (n : ℕ) :
    fockMonomial 1 n ∈ fockInvariantSubmodule := by
  have hexp : IsExponentialType1 (fockMonomial 1 n : ℂ → ℂ) :=
    (isExponentialType1_def _).mpr
      ⟨(fockMonomial 1 n).differentiable,
        Real.sqrt (1 ^ n / (n.factorial : ℝ)) * (n.factorial : ℝ) + 1, by positivity,
        1, zero_lt_one, fun z ↦ by
          rw [fockMonomial_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            norm_pow, one_mul]
          have hpow : ‖z‖ ^ n / (n.factorial : ℝ) ≤ Real.exp ‖z‖ :=
            Real.pow_div_factorial_le_exp ‖z‖ (norm_nonneg z) n
          have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
          have hzn : ‖z‖ ^ n ≤ (n.factorial : ℝ) * Real.exp ‖z‖ := by
            have := (div_le_iff₀ hfac).mp hpow; linarith
          calc Real.sqrt (1 ^ n / (n.factorial : ℝ)) * ‖z‖ ^ n
              ≤ Real.sqrt (1 ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) * Real.exp ‖z‖) :=
                mul_le_mul_of_nonneg_left hzn (by positivity)
            _ = (Real.sqrt (1 ^ n / (n.factorial : ℝ)) * (n.factorial : ℝ)) * Real.exp ‖z‖ := by
                ring
            _ ≤ (Real.sqrt (1 ^ n / (n.factorial : ℝ)) * (n.factorial : ℝ) + 1) *
                  Real.exp ‖z‖ := by gcongr; linarith⟩
  exact hexp.memFockInvariantSpace.2

/-- Every 1D exponential-type function defines an element of `fockInvariantSubmodule`. -/
theorem ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 {h : ℂ → ℂ}
    (hh : IsExponentialType1 h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one) :
    BargmannFockSpace.ofEntire hh.differentiable hm ∈ fockInvariantSubmodule := by
  rw [mem_fockInvariantSubmodule_iff, BargmannFockSpace.coe_ofEntire]
  exact hh.memFockInvariantSpace.2

/-- `fockInvariantSubmodule` is nontrivial (positive witness: `fockKernel 1 0 ≠ 0`). -/
instance instNontrivialFockInvariantSubmodule : Nontrivial fockInvariantSubmodule :=
  ⟨⟨fockKernel 1 0, fockKernel_mem_fockInvariantSubmodule 0⟩, 0, fun h ↦
    fockKernel_ne_zero 0 (congrArg Subtype.val h)⟩

/-- Density of $\mathcal{H}(\mathbb{C})$ in $\mathcal{F}^2(\mathbb{C})$:
`fockInvariantSubmodule.topologicalClosure = ⊤`. -/
theorem topologicalClosure_fockInvariantSubmodule :
    fockInvariantSubmodule.topologicalClosure = ⊤ := by
  have hle : Submodule.span ℂ (Set.range (fockMonomial 1)) ≤ fockInvariantSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact fockMonomial_mem_fockInvariantSubmodule n
  rw [eq_top_iff, ← topologicalClosure_span_fockMonomial (α := 1)]
  exact Submodule.topologicalClosure_mono hle

/-- Every symbol `φ ∈ Sym(ℂ)` and vector `h ∈ ℋ(ℂ)` satisfy `InFockToeplitzDom φ h`. -/
theorem inFockToeplitzDom_of_isFockSymbol {φ : ℂ → ℂ} (hφ : IsFockSymbol φ)
    {h : BargmannFockSpace 1} (hh : h ∈ fockInvariantSubmodule) :
    InFockToeplitzDom φ h := by
  obtain ⟨c₀, _, hc₀2, hh_gr⟩ := hh
  let c₁ : ℝ := (c₀ + 1 / 2) / 2
  have hc₀1 : 0 < c₁ - c₀ := by dsimp [c₁]; linarith
  have hc₁2 : c₁ < 1 / 2 := by dsimp [c₁]; linarith
  have hmul : MemFockGrowth c₁ (fun z ↦ φ z * h z) := by
    simpa [sub_add_cancel] using (hφ (c₁ - c₀) hc₀1).mul hh_gr
  exact hmul.memLp_gaussianPlanarMeasure hc₁2

/-- Invariance of $\mathcal{H}(\mathbb{C})$ under $T_\varphi$ for every
$\varphi \in \mathrm{Sym}(\mathbb{C})$. -/
theorem fockToeplitz_mem_fockInvariantSubmodule {φ : ℂ → ℂ} (hφ : IsFockSymbol φ)
    {h : BargmannFockSpace 1} (hh : h ∈ fockInvariantSubmodule)
    (hdom : InFockToeplitzDom φ h := inFockToeplitzDom_of_isFockSymbol hφ hh) :
    fockToeplitz φ h hdom ∈ fockInvariantSubmodule := by
  obtain ⟨c₀, _, hc₀2, hh_gr⟩ := hh
  let c₁ : ℝ := (c₀ + 1 / 2) / 2
  have hc₀1 : 0 < c₁ - c₀ := by dsimp [c₁]; linarith
  have hc₁2 : c₁ < 1 / 2 := by dsimp [c₁]; linarith
  have hmul : MemFockGrowth c₁ (fun z ↦ φ z * h z) := by
    simpa [sub_add_cancel] using (hφ (c₁ - c₀) hc₀1).mul hh_gr
  obtain ⟨_, M, hM, hb⟩ := (memFockGrowth_iff_ae_bound c₁ _).mp hmul
  have hb_g : ∀ᵐ z ∂gaussianPlanarMeasure 1, ‖φ z * h z‖ ≤ M * Real.exp (c₁ * ‖z‖ ^ 2) :=
    (gaussianPlanarMeasure_equiv_volume_ae zero_lt_one).mpr hb
  let δ : ℝ := (1 / 2 + (1 - c₁)) / 2
  have hδ_gt : 1 / 2 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 - c₁ := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  have hβ : 0 < 1 - (c₁ + δ) := by linarith
  have hint_exp : Integrable (fun z : ℂ ↦ Real.exp ((c₁ + δ) * ‖z‖ ^ 2))
      (gaussianPlanarMeasure 1) := by
    rw [integrable_gaussianPlanarMeasure_iff zero_le_one]
    have hbase : Integrable (fun z : ℂ ↦
        ((1 - (c₁ + δ)) / π) * Real.exp (-(1 - (c₁ + δ)) * ‖z‖ ^ 2)) volume := by
      simpa using (integrable_gaussianPlanarMeasure_iff hβ.le).mp
        (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
    refine (hbase.const_mul (1 / (1 - (c₁ + δ)))).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_assoc (1 / π), ← Real.exp_add]
    have hexp : -1 * ‖z‖ ^ 2 + (c₁ + δ) * ‖z‖ ^ 2 = -(1 - (c₁ + δ)) * ‖z‖ ^ 2 := by ring
    rw [hexp]; field_simp [hβ.ne', Real.pi_pos.ne']
  refine ⟨1 / (4 * δ), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith, ?_⟩
  rw [memFockGrowth_iff_forall_bound (fockToeplitz φ h hdom).continuous]
  let I : ℝ := ∫ z : ℂ, Real.exp ((c₁ + δ) * ‖z‖ ^ 2) ∂gaussianPlanarMeasure 1
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨M * I, by positivity, fun w ↦ ?_⟩
  rw [fockToeplitz_apply]
  have hyoung : ∀ z : ℂ, ‖w‖ * ‖z‖ ≤ δ * ‖z‖ ^ 2 + ‖w‖ ^ 2 / (4 * δ) := fun z ↦ by
    have hsq : 0 ≤ (2 * δ * ‖z‖ - ‖w‖) ^ 2 := sq_nonneg _
    have hmul' : 4 * δ * (‖w‖ * ‖z‖) ≤ 4 * δ * (δ * ‖z‖ ^ 2 + ‖w‖ ^ 2 / (4 * δ)) := by
      have h4δ : 4 * δ ≠ 0 := by positivity
      calc 4 * δ * (‖w‖ * ‖z‖) ≤ 4 * δ * (‖w‖ * ‖z‖) + (2 * δ * ‖z‖ - ‖w‖) ^ 2 := by linarith
        _ = 4 * δ ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by ring
        _ = 4 * δ * (δ * ‖z‖ ^ 2 + ‖w‖ ^ 2 / (4 * δ)) := by field_simp [h4δ]
    exact le_of_mul_le_mul_left hmul' (by positivity)
  have hint_ker : Integrable (fun z : ℂ ↦ Complex.exp (w * conj z) * (φ z * h z))
      (gaussianPlanarMeasure 1) := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (BargmannFockSpace.toLp 1 (fockKernel 1 w))
      (hdom.toLp (fun z ↦ φ z * h z))
    refine h1.congr ?_
    filter_upwards [(fockKernel 1 w).coeFn_ae_eq, hdom.coeFn_toLp] with z hk hφh
    change ⟪(BargmannFockSpace.toLp 1 (fockKernel 1 w) : ℂ → ℂ) z, (hdom.toLp _ : ℂ → ℂ) z⟫_ℂ =
      Complex.exp (w * conj z) * (φ z * h z)
    rw [RCLike.inner_apply, hk, hφh, mul_comm, fockKernel_apply, Complex.ofReal_one, one_mul,
      ← Complex.exp_conj]
    simp only [map_mul, RCLike.conj_conj]
  calc ‖∫ z : ℂ, Complex.exp (w * conj z) * (φ z * h z) ∂gaussianPlanarMeasure 1‖
      ≤ ∫ z : ℂ, ‖Complex.exp (w * conj z) * (φ z * h z)‖ ∂gaussianPlanarMeasure 1 :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℂ, (M * Real.exp (1 / (4 * δ) * ‖w‖ ^ 2)) * Real.exp ((c₁ + δ) * ‖z‖ ^ 2)
          ∂gaussianPlanarMeasure 1 := by
        refine integral_mono_ae hint_ker.norm (hint_exp.const_mul _) ?_
        filter_upwards [hb_g] with z hz
        rw [norm_mul, Complex.norm_exp]
        have hre : (w * conj z).re ≤ δ * ‖z‖ ^ 2 + 1 / (4 * δ) * ‖w‖ ^ 2 := by
          calc (w * conj z).re ≤ ‖w * conj z‖ := Complex.re_le_norm _
            _ = ‖w‖ * ‖z‖ := by rw [norm_mul, RingHomIsometric.norm_map]
            _ ≤ δ * ‖z‖ ^ 2 + ‖w‖ ^ 2 / (4 * δ) := hyoung z
            _ = δ * ‖z‖ ^ 2 + 1 / (4 * δ) * ‖w‖ ^ 2 := by ring
        calc Real.exp (w * conj z).re * ‖φ z * h z‖
            ≤ Real.exp (δ * ‖z‖ ^ 2 + 1 / (4 * δ) * ‖w‖ ^ 2) * (M * Real.exp (c₁ * ‖z‖ ^ 2)) :=
              mul_le_mul (Real.exp_le_exp.mpr hre) hz (norm_nonneg _) (Real.exp_pos _).le
          _ = M * Real.exp (1 / (4 * δ) * ‖w‖ ^ 2) * Real.exp ((c₁ + δ) * ‖z‖ ^ 2) := by
              rw [Real.exp_add, add_mul, Real.exp_add]; ring
    _ = M * I * Real.exp (1 / (4 * δ) * ‖w‖ ^ 2) := by
        rw [integral_const_mul]; dsimp [I]; ring

/-- For `φ ∈ Sym(ℂ)`, the Toeplitz operator $T_\varphi$ bundled as a linear endomorphism
on the dense invariant subspace `fockInvariantSubmodule`. -/
def fockToeplitzInvariantLM (φ : ℂ → ℂ) (hφ : IsFockSymbol φ) :
    fockInvariantSubmodule →ₗ[ℂ] fockInvariantSubmodule where
  toFun h := ⟨fockToeplitz φ h.val (inFockToeplitzDom_of_isFockSymbol hφ h.property),
    fockToeplitz_mem_fockInvariantSubmodule hφ h.property⟩
  map_add' _ _ := Subtype.ext (fockToeplitz_add φ _ _)
  map_smul' c _ := Subtype.ext (fockToeplitz_smul φ c _)

/-- Evaluation of `fockToeplitzInvariantLM` in `BargmannFockSpace 1`. -/
@[simp, grind =] theorem coe_fockToeplitzInvariantLM (φ : ℂ → ℂ) (hφ : IsFockSymbol φ)
    (h : fockInvariantSubmodule) :
    (fockToeplitzInvariantLM φ hφ h : BargmannFockSpace 1) =
      fockToeplitz φ h.val (inFockToeplitzDom_of_isFockSymbol hφ h.property) := rfl

/-- Finite product $T_{\varphi_0} \circ \cdots \circ T_{\varphi_{N-1}}$ of Toeplitz operators
with symbols in $\mathrm{Sym}(\mathbb{C})$, acting as a linear endomorphism on
`fockInvariantSubmodule`. -/
def fockToeplitzProd {N : ℕ} (φ : Fin N → ℂ → ℂ) (hφ : ∀ j, IsFockSymbol (φ j)) :
    fockInvariantSubmodule →ₗ[ℂ] fockInvariantSubmodule :=
  (List.ofFn fun j : Fin N ↦ fockToeplitzInvariantLM (φ j) (hφ j)).foldr LinearMap.comp
    LinearMap.id

/-- Definitional unfolding of `Complex.fockToeplitzProd`. -/
theorem fockToeplitzProd_def {N : ℕ} (φ : Fin N → ℂ → ℂ) (hφ : ∀ j, IsFockSymbol (φ j)) :
    fockToeplitzProd φ hφ =
      (List.ofFn fun j : Fin N ↦ fockToeplitzInvariantLM (φ j) (hφ j)).foldr LinearMap.comp
        LinearMap.id := rfl

/-- Empty Toeplitz product is the identity on `fockInvariantSubmodule`. -/
@[simp] theorem fockToeplitzProd_zero (φ : Fin 0 → ℂ → ℂ) (hφ : ∀ j, IsFockSymbol (φ j)) :
    fockToeplitzProd φ hφ = LinearMap.id := rfl

/-- Successor recursion for `fockToeplitzProd`:
`T_{φ_0} ∘ (T_{φ_1} ∘ ⋯ ∘ T_{φ_N})`. -/
theorem fockToeplitzProd_succ {N : ℕ} (φ : Fin (N + 1) → ℂ → ℂ) (hφ : ∀ j, IsFockSymbol (φ j)) :
    fockToeplitzProd φ hφ =
      (fockToeplitzInvariantLM (φ 0) (hφ 0)).comp
        (fockToeplitzProd (fun j : Fin N ↦ φ j.succ) (fun j ↦ hφ j.succ)) := by
  rw [fockToeplitzProd_def, fockToeplitzProd_def, List.ofFn_succ, List.foldr_cons]

/-- Explicit evaluation of a single-factor Toeplitz product. -/
@[simp] theorem fockToeplitzProd_one (φ : Fin 1 → ℂ → ℂ) (hφ : ∀ j, IsFockSymbol (φ j))
    (h : fockInvariantSubmodule) :
    fockToeplitzProd φ hφ h = fockToeplitzInvariantLM (φ 0) (hφ 0) h := by
  rw [fockToeplitzProd_succ, fockToeplitzProd_zero]; rfl

/-- Explicit evaluation of a two-factor Toeplitz product `T_{φ 0} (T_{φ 1} h)`. -/
theorem fockToeplitzProd_two (φ : Fin 2 → ℂ → ℂ) (hφ : ∀ j, IsFockSymbol (φ j))
    (h : fockInvariantSubmodule) :
    fockToeplitzProd φ hφ h =
      fockToeplitzInvariantLM (φ 0) (hφ 0) (fockToeplitzInvariantLM (φ 1) (hφ 1) h) := by
  rw [fockToeplitzProd_succ, LinearMap.comp_apply, fockToeplitzProd_one]; rfl

/-- Uniqueness of continuous linear extensions from `fockInvariantSubmodule` to
`BargmannFockSpace 1`: two continuous linear operators agreeing on `fockInvariantSubmodule`
are equal. -/
theorem continuousLinearMap_eq_of_eq_on_fockInvariantSubmodule
    {L₁ L₂ : BargmannFockSpace 1 →L[ℂ] BargmannFockSpace 1}
    (h : ∀ v : fockInvariantSubmodule, L₁ v.val = L₂ v.val) : L₁ = L₂ := by
  have hdense : Dense (fockInvariantSubmodule : Set (BargmannFockSpace 1)) := by
    rw [dense_iff_closure_eq]
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
      congrArg (fun S : Submodule ℂ (BargmannFockSpace 1) ↦ (S : Set (BargmannFockSpace 1)))
        topologicalClosure_fockInvariantSubmodule
  apply ContinuousLinearMap.ext; intro x
  exact congrFun (L₁.continuous.ext_on hdense L₂.continuous fun v hv ↦ h ⟨v, hv⟩) x

/-- Continuous zero-extension theorem on `fockInvariantSubmodule`: a linear map
`L : fockInvariantSubmodule →ₗ[ℂ] BargmannFockSpace 1` vanishes identically if and only if
there exists a unique continuous linear extension `L_ext : BargmannFockSpace 1 →L[ℂ]
BargmannFockSpace 1` agreeing with `L` on `fockInvariantSubmodule` and equal to `0`. -/
theorem existsUnique_continuousLinearMap_extension_eq_zero_iff
    (L : fockInvariantSubmodule →ₗ[ℂ] BargmannFockSpace 1) :
    (∃! L_ext : BargmannFockSpace 1 →L[ℂ] BargmannFockSpace 1,
        (∀ h : fockInvariantSubmodule, L_ext h.val = L h) ∧ L_ext = 0) ↔ L = 0 := by
  constructor
  · rintro ⟨L_ext, ⟨hext, rfl⟩, _⟩
    apply LinearMap.ext; intro h; simpa using (hext h).symm
  · rintro rfl
    refine ⟨0, ⟨fun _ ↦ rfl, rfl⟩, fun L_ext ⟨_, h0⟩ ↦ h0⟩

/-- If `L : fockInvariantSubmodule →ₗ[ℂ] BargmannFockSpace 1` vanishes, then `0` is the unique
continuous linear extension of `L` to `BargmannFockSpace 1`. -/
theorem existsUnique_continuousLinearMap_extension_of_eq_zero
    {L : fockInvariantSubmodule →ₗ[ℂ] BargmannFockSpace 1} (hL : L = 0) :
    ∃! L_ext : BargmannFockSpace 1 →L[ℂ] BargmannFockSpace 1,
      ∀ h : fockInvariantSubmodule, L_ext h.val = L h := by
  refine ⟨0, fun h ↦ by simp [hL], fun L_ext hExt ↦
    continuousLinearMap_eq_of_eq_on_fockInvariantSubmodule fun h ↦ by simp [hExt h, hL]⟩

/-- Zero-product predicate on $\mathcal{F}^2(\mathbb{C})$ in the sense of continuous extension
from the dense invariant subspace $\mathcal{H}(\mathbb{C})$: there exists a continuous linear
extension of `fockToeplitzProd φ hφ` to `BargmannFockSpace 1` equal to `0`. -/
def FockToeplitzProdEqZeroOnFock {N : ℕ} (φ : Fin N → ℂ → ℂ)
    (hφ : ∀ j, IsFockSymbol (φ j)) : Prop :=
  ∃ L_ext : BargmannFockSpace 1 →L[ℂ] BargmannFockSpace 1,
    (∀ h : fockInvariantSubmodule,
      L_ext h.val = (fockToeplitzProd φ hφ h : BargmannFockSpace 1)) ∧ L_ext = 0

/-- Definitional unfolding of `Complex.FockToeplitzProdEqZeroOnFock`. -/
theorem fockToeplitzProdEqZeroOnFock_def {N : ℕ} (φ : Fin N → ℂ → ℂ)
    (hφ : ∀ j, IsFockSymbol (φ j)) :
    FockToeplitzProdEqZeroOnFock φ hφ ↔
      ∃ L_ext : BargmannFockSpace 1 →L[ℂ] BargmannFockSpace 1,
        (∀ h : fockInvariantSubmodule,
          L_ext h.val = (fockToeplitzProd φ hφ h : BargmannFockSpace 1)) ∧ L_ext = 0 := Iff.rfl

/-- Equivalence between `FockToeplitzProdEqZeroOnFock φ hφ` and vanishing of
`fockToeplitzProd φ hφ` on `fockInvariantSubmodule`. -/
@[simp, grind =] theorem fockToeplitzProdEqZeroOnFock_iff {N : ℕ} (φ : Fin N → ℂ → ℂ)
    (hφ : ∀ j, IsFockSymbol (φ j)) :
    FockToeplitzProdEqZeroOnFock φ hφ ↔ fockToeplitzProd φ hφ = 0 := by
  constructor
  · rintro ⟨L_ext, hext, rfl⟩
    apply LinearMap.ext; intro h; apply Subtype.ext; simpa using (hext h).symm
  · intro h0
    refine ⟨0, fun h ↦ by simp [h0], rfl⟩

/-- When `FockToeplitzProdEqZeroOnFock φ hφ` holds, `0` is the unique continuous linear extension
of `fockToeplitzProd φ hφ` to `BargmannFockSpace 1`. -/
theorem FockToeplitzProdEqZeroOnFock.existsUnique_extension {N : ℕ} {φ : Fin N → ℂ → ℂ}
    {hφ : ∀ j, IsFockSymbol (φ j)} (h : FockToeplitzProdEqZeroOnFock φ hφ) :
    ∃! L_ext : BargmannFockSpace 1 →L[ℂ] BargmannFockSpace 1,
      ∀ v : fockInvariantSubmodule,
        L_ext v.val = (fockToeplitzProd φ hφ v : BargmannFockSpace 1) := by
  have h0 : fockToeplitzProd φ hφ = 0 := (fockToeplitzProdEqZeroOnFock_iff φ hφ).mp h
  exact existsUnique_continuousLinearMap_extension_of_eq_zero
    (L := fockInvariantSubmodule.subtype.comp (fockToeplitzProd φ hφ)) (by simp [h0])

end GaussianInvariantSpaces

end Complex
