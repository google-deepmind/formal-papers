module

public import PaperLib.Analysis.Microlocal.EllipticRegularity

import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Variable-Coefficient Differential Operators and Non-Characteristic Microlocal Regularity

Variable-coefficient linear partial differential operators on `𝓓'(Ω, ℂ)` over open subsets `Ω` of
finite-dimensional real inner product spaces, spatially varying principal symbols and conic
characteristic sets, Hörmander's variable-coefficient non-characteristic microlocal regularity
theorem `WF(T) ⊆ WF(P(x, D) T) ∪ Char_m(P, Ω)` via parametric smooth cutoff families and uniform
dual-lattice Fourier decay, variable-coefficient elliptic regularity and hypoellipticity,
directional-derivative conormal specialization, and anisotropic elliptic and degenerate
characteristic-jump witnesses on `ℝ²`.

## Main declarations

* `PaperLib.Distribution.varDiffOp`, `PaperLib.Distribution.varDiffPrincipalSymbol`,
  `PaperLib.Distribution.varDiffCharSet`, `PaperLib.Distribution.IsVarDiffEllipticOn`:
  variable-coefficient linear partial differential operators, order-`m` principal symbols,
  characteristic sets, and ellipticity on open domains `Ω`.
* `PaperLib.Distribution.varDiffOp_const`, `PaperLib.Distribution.varDiffPrincipalSymbol_const`,
  `PaperLib.Distribution.varDiffCharSet_const`, `PaperLib.Distribution.varDiffPrincipalSymbol_smul`,
  `PaperLib.Distribution.continuousOn_varDiffPrincipalSymbol`,
  `PaperLib.Distribution.smul_mem_varDiffCharSet_iff`,
  `PaperLib.Distribution.isOpen_diff_varDiffCharSet`,
  `PaperLib.Distribution.waveFrontSet_varDiffOp_subset`,
  `PaperLib.Distribution.singularSupport_varDiffOp_subset`:
  constant-coefficient compatibility, fiber homogeneity, relative closedness of the characteristic
  set, microlocality, and pseudolocality.
* `PaperLib.Distribution.waveFrontSet_subset_varDiffOp_union_charSet`:
  Hörmander's variable-coefficient non-characteristic microlocal regularity theorem.
* `PaperLib.Distribution.waveFrontSet_varDiffOp_eq`,
  `PaperLib.Distribution.singularSupport_varDiffOp_eq`,
  `PaperLib.Distribution.exists_contDiffOn_apply_eq_integral_of_varDiffOp`,
  `PaperLib.Distribution.varDiffCharSet_lineDeriv`,
  `PaperLib.Distribution.waveFrontSet_subset_lineDerivOp_union_orthogonal`:
  variable-coefficient elliptic wavefront equality, hypoellipticity, and directional-derivative
  orthogonal propagation bound.
* `PaperLib.Distribution.varDiffPrincipalSymbol_anisotropicLaplacian`,
  `PaperLib.Distribution.isVarDiffEllipticOn_anisotropicLaplacian`,
  `PaperLib.Distribution.waveFrontSet_anisotropicLaplacian_delta`,
  `PaperLib.Distribution.varDiffCharSet_mulCoord_lineDeriv_e0`,
  `PaperLib.Distribution.not_isVarDiffEllipticOn_mulCoord_lineDeriv_e0`:
  non-constant elliptic and degenerate characteristic-jump witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted) line integral
  distributions*, arXiv:1507.06704 (2015) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set TopologicalSpace LineDeriv Distribution
open TestFunction hiding smulLeftOnCLM
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff
  CompactConvergenceCLM SchwartzMap

namespace PaperLib.Distribution

/-! ### Variable-Coefficient Differential Operators, Principal Symbols, and Characteristic Sets -/

section VarDiffDefs
section IteratedDerivLinearity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

private theorem iteratedLineDerivOp_zero_dist {r : ℕ} (w : Fin r → E) :
    ∂^{w} (0 : 𝓓'(Ω, ℂ)) = 0 := by
  induction r with
  | zero => simp [iteratedLineDerivOp_fin_zero]
  | succ _ ih => rw [iteratedLineDerivOp_succ_left, ih (Fin.tail w)]; ext φ; simp

private theorem iteratedLineDerivOp_add_dist {r : ℕ} (w : Fin r → E) (T S : 𝓓'(Ω, ℂ)) :
    ∂^{w} (T + S) = ∂^{w} T + ∂^{w} S := by
  induction r with
  | zero => simp [iteratedLineDerivOp_fin_zero]
  | succ _ ih =>
    rw [iteratedLineDerivOp_succ_left, ih (Fin.tail w), iteratedLineDerivOp_succ_left,
      iteratedLineDerivOp_succ_left]; ext φ; simp

private theorem iteratedLineDerivOp_smul_dist {r : ℕ} (w : Fin r → E) (a : ℂ) (T : 𝓓'(Ω, ℂ)) :
    ∂^{w} (a • T) = a • ∂^{w} T := by
  induction r with
  | zero => simp [iteratedLineDerivOp_fin_zero]
  | succ _ ih =>
    rw [iteratedLineDerivOp_succ_left, ih (Fin.tail w), iteratedLineDerivOp_succ_left]
    ext φ; simp [smul_eq_mul]
end IteratedDerivLinearity

section OperatorAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Variable-coefficient linear partial differential operator
`P(x, D) T = ∑ i ∈ s, c_i(x) ∂^{v_i} T` on `𝓓'(Ω, ℂ)`. -/
@[expose] def varDiffOp {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  ∑ i ∈ s.attach, smulLeftOnCLM (hc i.val i.property) (∂^{v i.val} T)

/-- Definitional equation for `PaperLib.Distribution.varDiffOp`. -/
theorem varDiffOp_def {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω) :
    varDiffOp s v hc =
      fun T ↦ ∑ i ∈ s.attach, smulLeftOnCLM (hc i.val i.property) (∂^{v i.val} T) := rfl

/-- Evaluation of `varDiffOp s v hc` on a distribution `T : 𝓓'(Ω, ℂ)`. -/
@[simp, grind =] theorem varDiffOp_apply {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (T : 𝓓'(Ω, ℂ)) :
    varDiffOp s v hc T =
      ∑ i ∈ s.attach, smulLeftOnCLM (hc i.val i.property) (∂^{v i.val} T) := rfl

private theorem smulLeftOnCLM_smul_dist {Ω : Opens E} {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (a : ℂ) (T : 𝓓'(Ω, ℂ)) :
    smulLeftOnCLM hg (a • T) = a • smulLeftOnCLM hg T := by
  ext φ; let ψ : 𝓓(Ω, ℂ) := TestFunction.smulLeftOnCLM hg (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  have hψ (x : E) : ψ x = g x * φ x := by simp [ψ]
  rw [smulLeftOnCLM_def hg (a • T) φ ψ hψ, complexPairing_smul,
    ← smulLeftOnCLM_def hg T φ ψ hψ]; rfl

/-- A variable-coefficient linear differential operator maps `0` to `0`. -/
theorem varDiffOp_zero {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω) :
    varDiffOp s v hc (0 : 𝓓'(Ω, ℂ)) = 0 := by
  rw [varDiffOp_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [iteratedLineDerivOp_zero_dist, map_zero]

/-- A variable-coefficient linear differential operator is additive in `T`. -/
theorem varDiffOp_add {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (T S : 𝓓'(Ω, ℂ)) : varDiffOp s v hc (T + S) = varDiffOp s v hc T + varDiffOp s v hc S := by
  simp only [varDiffOp_apply, iteratedLineDerivOp_add_dist, map_add, Finset.sum_add_distrib]

/-- A variable-coefficient linear differential operator is `ℂ`-linear in `T`. -/
theorem varDiffOp_smul {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (a : ℂ) (T : 𝓓'(Ω, ℂ)) : varDiffOp s v hc (a • T) = a • varDiffOp s v hc T := by
  simp only [varDiffOp_apply, iteratedLineDerivOp_smul_dist, smulLeftOnCLM_smul_dist,
    Finset.smul_sum]

/-- A variable-coefficient linear differential operator preserves subtraction in `T`. -/
theorem varDiffOp_sub {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (T S : 𝓓'(Ω, ℂ)) : varDiffOp s v hc (T - S) = varDiffOp s v hc T - varDiffOp s v hc S := by
  rw [sub_eq_add_neg, varDiffOp_add, ← neg_one_smul ℂ S, varDiffOp_smul s v hc (-1 : ℂ) S,
    neg_one_smul ℂ (varDiffOp s v hc S), ← sub_eq_add_neg]
end OperatorAPI

section SymbolAndCharSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When all coefficients are spatially constant `c i = fun _ ↦ c₀ i`, `varDiffOp` agrees with
`constDiffOp`. -/
theorem varDiffOp_const [FiniteDimensional ℝ E] {Ω : Opens E} {ι : Type*} {k : ι → ℕ}
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) (c₀ : ι → ℂ)
    (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (fun _ : E ↦ c₀ i) Ω) (T : 𝓓'(Ω, ℂ)) :
    varDiffOp s v hc T = constDiffOp s v c₀ T := by
  rw [varDiffOp_apply, constDiffOp_apply, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext φ; rw [smulLeftOnCLM_def (hc i.val i.property) (∂^{v i.val} T) φ
    (c₀ i.val • postcompCLM (𝕜 := ℝ) ofRealCLM φ) (fun _ ↦ rfl),
    map_smul, complexPairing_postcompCLM_ofRealCLM]; rfl

/-- The **principal symbol of formal order `m : ℕ`** of a variable-coefficient linear partial
differential operator, evaluated at `(x, ξ) : E × E`. -/
@[expose] def varDiffPrincipalSymbol {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (x ξ : E) : ℂ :=
  ∑ i ∈ s.filter (fun i ↦ k i = m),
    c i x * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, ξ⟫ : ℂ))

/-- Definitional equation for `PaperLib.Distribution.varDiffPrincipalSymbol`. -/
theorem varDiffPrincipalSymbol_def {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) :
    varDiffPrincipalSymbol m s v c = fun x ξ ↦ ∑ i ∈ s.filter (fun i ↦ k i = m),
      c i x * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, ξ⟫ : ℂ)) := rfl

/-- Evaluation of `varDiffPrincipalSymbol m s v c` at `(x, ξ) : E × E`. -/
@[simp, grind =] theorem varDiffPrincipalSymbol_apply {ι : Type*} {k : ι → ℕ} (m : ℕ)
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (x ξ : E) :
    varDiffPrincipalSymbol m s v c x ξ = ∑ i ∈ s.filter (fun i ↦ k i = m),
      c i x * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, ξ⟫ : ℂ)) := rfl

/-- For spatially constant coefficients `fun i _ ↦ c₀ i`, `varDiffPrincipalSymbol` agrees with
`constDiffPrincipalSymbol`. -/
theorem varDiffPrincipalSymbol_const {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c₀ : ι → ℂ) (x ξ : E) :
    varDiffPrincipalSymbol m s v (fun i _ ↦ c₀ i) x ξ = constDiffPrincipalSymbol m s v c₀ ξ := rfl

/-- The order-`m` variable-coefficient principal symbol is homogeneous of degree `m` in `ξ`. -/
theorem varDiffPrincipalSymbol_smul {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (t : ℝ) (x ξ : E) :
    varDiffPrincipalSymbol m s v c x (t • ξ) =
      (t : ℂ) ^ m * varDiffPrincipalSymbol m s v c x ξ := by
  simpa only [varDiffPrincipalSymbol_apply, constDiffPrincipalSymbol_apply] using
    constDiffPrincipalSymbol_smul m s v (fun i ↦ c i x) t ξ

/-- When all coefficients `c i` (`i ∈ s`) are continuous on `S ⊆ E`, the uncurried principal
symbol `p ↦ varDiffPrincipalSymbol m s v c p.1 p.2` is continuous on `S ×ˢ univ`. -/
theorem continuousOn_varDiffPrincipalSymbol {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} {S : Set E}
    (hc : ∀ i ∈ s, ContinuousOn (c i) S) :
    ContinuousOn (fun p : E × E ↦ varDiffPrincipalSymbol m s v c p.1 p.2) (S ×ˢ univ) := by
  have hsum : ∀ t : Finset ι, (∀ i ∈ t, ContinuousOn (c i) S) →
      ContinuousOn (fun p : E × E ↦ ∑ i ∈ t,
        c i p.1 * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, p.2⟫ : ℂ))) (S ×ˢ univ) := by
    intro t; classical
    induction t using Finset.induction_on with
    | empty => intro _; simpa using continuousOn_const
    | insert i t hi ih =>
      intro ht; simp only [Finset.sum_insert hi]
      refine (((ht i (Finset.mem_insert_self i t)).comp continuousOn_fst
        fun _ (hp : _ ∈ S ×ˢ univ) ↦ hp.1).mul (by fun_prop : Continuous fun p : E × E ↦
          ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, p.2⟫ : ℂ))).continuousOn).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  exact hsum _ fun i hi ↦ hc i (Finset.mem_filter.1 hi).1

/-- The **characteristic set** `Char_m(P, Ω) = {(x, ξ) ∈ Ω × (E \ {0}) | p_m(x, ξ) = 0}` of a
variable-coefficient linear partial differential operator of formal order `m` on `Ω`. -/
@[expose] def varDiffCharSet {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (Ω : Opens E) : Set (E × E) :=
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ varDiffPrincipalSymbol m s v c p.1 p.2 = 0}

/-- Definitional equation for `PaperLib.Distribution.varDiffCharSet`. -/
theorem varDiffCharSet_def {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (Ω : Opens E) :
    varDiffCharSet m s v c Ω =
      {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ varDiffPrincipalSymbol m s v c p.1 p.2 = 0} := rfl

/-- Membership characterization of `varDiffCharSet m s v c Ω`. -/
@[grind =] theorem mem_varDiffCharSet_iff {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ} {Ω : Opens E} {x ξ : E} :
    (x, ξ) ∈ varDiffCharSet m s v c Ω ↔
      x ∈ Ω ∧ ξ ≠ 0 ∧ varDiffPrincipalSymbol m s v c x ξ = 0 := Iff.rfl

/-- For spatially constant coefficients `fun i _ ↦ c₀ i`, `varDiffCharSet` agrees with
`constDiffCharSet`. -/
theorem varDiffCharSet_const {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c₀ : ι → ℂ) (Ω : Opens E) :
    varDiffCharSet m s v (fun i _ ↦ c₀ i) Ω = constDiffCharSet m s v c₀ Ω := rfl

/-- The characteristic set `varDiffCharSet m s v c Ω` is conic in the fiber variable under
nonzero real scaling. -/
theorem smul_mem_varDiffCharSet_iff {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ} {Ω : Opens E} {x ξ : E} {t : ℝ} (ht : t ≠ 0) :
    (x, t • ξ) ∈ varDiffCharSet m s v c Ω ↔ (x, ξ) ∈ varDiffCharSet m s v c Ω := by
  simp only [mem_varDiffCharSet_iff, varDiffPrincipalSymbol_smul, ne_eq, smul_eq_zero, ht,
    false_or, mul_eq_zero, pow_ne_zero m (Complex.ofReal_ne_zero.2 ht)]

/-- When all coefficients `c i` (`i ∈ s`) are continuous on `Ω`, the non-characteristic locus
`(Ω × (E \ {0})) \ Char_m(P, Ω)` is open in `E × E`, so `varDiffCharSet m s v c Ω` is relatively
closed in `Ω × (E \ {0})`. -/
theorem isOpen_diff_varDiffCharSet {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} {Ω : Opens E}
    (hc : ∀ i ∈ s, ContinuousOn (c i) Ω) :
    IsOpen (((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ varDiffCharSet m s v c Ω) := by
  have heq : ((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ varDiffCharSet m s v c Ω =
      ((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) ∩
        (fun p : E × E ↦ varDiffPrincipalSymbol m s v c p.1 p.2) ⁻¹' ({0}ᶜ : Set ℂ) := by
    ext ⟨x, ξ⟩
    simp only [Set.mem_sdiff, mem_prod, SetLike.mem_coe, mem_compl_iff, mem_singleton_iff,
      mem_varDiffCharSet_iff, mem_inter_iff, mem_preimage]; tauto
  rw [heq]
  exact ((continuousOn_varDiffPrincipalSymbol m s v hc).mono
    (Set.prod_mono_right (subset_univ _))).isOpen_inter_preimage
    (Ω.isOpen.prod isClosed_singleton.isOpen_compl) isClosed_singleton.isOpen_compl

/-- Exact order-`1` characteristic set of a directional derivative along `v : E`:
`Char_1(∂_{v}, Ω) = Ω × ((ℝ ∙ v)ᗮ \ {0})`. -/
theorem varDiffCharSet_lineDeriv (v : E) (Ω : Opens E) :
    varDiffCharSet (k := fun _ : Unit ↦ 1) 1 {()} (fun _ (_ : Fin 1) ↦ v)
      (fun _ _ ↦ 1) Ω = (Ω : Set E) ×ˢ (((ℝ ∙ v)ᗮ : Set E) \ {0}) := by
  ext ⟨x, ξ⟩
  rw [mem_varDiffCharSet_iff, varDiffPrincipalSymbol_apply,
    show (({()} : Finset Unit).filter fun _ : Unit ↦ (1 : ℕ) = 1) = {()} by simp,
    Finset.sum_singleton, Fin.prod_univ_one]
  have hp : (1 : ℂ) * (2 * Real.pi * Complex.I * (⟪v, ξ⟫ : ℂ)) = 0 ↔ ξ ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hp]; simp [and_comm]

/-- A variable-coefficient differential operator is **elliptic of formal order `m` on `Ω`** if
its principal symbol `varDiffPrincipalSymbol m s v c x ξ` vanishes nowhere on `Ω × (E \ {0})`. -/
@[expose] def IsVarDiffEllipticOn {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (Ω : Opens E) : Prop :=
  ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → varDiffPrincipalSymbol m s v c x ξ ≠ 0

/-- Definitional equation for `PaperLib.Distribution.IsVarDiffEllipticOn`. -/
theorem isVarDiffEllipticOn_def {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → E → ℂ) (Ω : Opens E) :
    IsVarDiffEllipticOn m s v c Ω =
      (∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → varDiffPrincipalSymbol m s v c x ξ ≠ 0) := rfl

/-- Characterization of `IsVarDiffEllipticOn m s v c Ω` by nonvanishing of the principal symbol on
`Ω × (E \ {0})`. -/
@[grind =] theorem isVarDiffEllipticOn_iff {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ} {Ω : Opens E} :
    IsVarDiffEllipticOn m s v c Ω ↔
      ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → varDiffPrincipalSymbol m s v c x ξ ≠ 0 := Iff.rfl

/-- An elliptic variable-coefficient differential operator on `Ω` has empty characteristic set. -/
theorem IsVarDiffEllipticOn.varDiffCharSet_eq_empty {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ} {Ω : Opens E}
    (hell : IsVarDiffEllipticOn m s v c Ω) : varDiffCharSet m s v c Ω = ∅ :=
  eq_empty_iff_forall_notMem.2 fun ⟨x, ξ⟩ ⟨hx, hξ, hp⟩ ↦ hell x hx ξ hξ hp

/-- Any elliptic constant-coefficient differential operator is elliptic as a variable-coefficient
operator on every open domain `Ω`. -/
theorem IsConstDiffElliptic.isVarDiffEllipticOn {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c₀ : ι → ℂ}
    (hell : IsConstDiffElliptic m s v c₀) (Ω : Opens E) :
    IsVarDiffEllipticOn m s v (fun i _ ↦ c₀ i) Ω := fun _ _ ξ hξ ↦ hell ξ hξ
end SymbolAndCharSet
end VarDiffDefs

/-! ### Parametric Cutoff Families and Variable-Coefficient Non-Characteristic Regularity -/

section VarDiffRegularity
section ParametricHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

private theorem norm_prod_inner_le_var {r : ℕ} (w : Fin r → E) (S : Finset (Fin r)) (η : E) :
    ‖∏ j ∈ S, (2 * Real.pi * Complex.I * (⟪w j, η⟫ : ℂ))‖ ≤
      (∏ j ∈ S, (2 * Real.pi * ‖w j‖)) * (1 + ‖η‖) ^ S.card := by
  rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  gcongr with j _
  rw [show ‖2 * (Real.pi : ℂ) * Complex.I * (⟪w j, η⟫ : ℂ)‖ = 2 * Real.pi * |⟪w j, η⟫| by
    simp [abs_of_pos Real.pi_pos]]
  calc 2 * Real.pi * |⟪w j, η⟫| ≤ 2 * Real.pi * (‖w j‖ * ‖η‖) := by
        gcongr; exact abs_real_inner_le_norm (w j) η
    _ ≤ (2 * Real.pi * ‖w j‖) * (1 + ‖η‖) := by
        have := Real.pi_pos; nlinarith [norm_nonneg (w j), norm_nonneg η]

private theorem localFourier_sum_dist {ι : Type*} (t : Finset ι) (S : ι → 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω, ℂ)) (η : E) :
    (∑ i ∈ t, S i).localFourier φ η = ∑ i ∈ t, (S i).localFourier φ η := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, localFourier_add, ih, Finset.sum_insert hi]

private def IsSmoothCutoffFamily (K₁ : Set E) (Φ : E × E → ℂ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ ∀ u, tsupport (fun x ↦ Φ (x, u)) ⊆ K₁

private def sliceTestFun {K₁ : Set E} (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω)
    {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ) (u : E) : 𝓓(Ω, ℂ) :=
  ⟨fun x ↦ Φ (x, u), hΦ.1.comp (contDiff_id.prodMk contDiff_const),
    hK₁.of_isClosed_subset (isClosed_tsupport _) (hΦ.2 u), (hΦ.2 u).trans hK₁Ω⟩

@[simp]
private theorem sliceTestFun_apply {K₁ : Set E} (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω)
    {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ) (u x : E) :
    sliceTestFun hK₁ hK₁Ω hΦ u x = Φ (x, u) := rfl

private theorem IsSmoothCutoffFamily.exists_localFourier_iteratedLineDerivOp {r : ℕ}
    (v : Fin r → E) {K₁ : Set E} (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω)
    {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ) :
    ∃ Ψ : Finset (Fin r) → E × E → ℂ, ∃ hΨ : ∀ J, IsSmoothCutoffFamily K₁ (Ψ J),
      ∀ (T : 𝓓'(Ω, ℂ)) (u η : E),
        (∂^{v} T).localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η =
          (∏ j : Fin r, (2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ))) *
              T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η +
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin r) ↦ J.Nonempty),
              (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ))) *
                T.localFourier (sliceTestFun hK₁ hK₁Ω (hΨ J) u) η := by
  have hgen : ∀ {r : ℕ} (v : Fin r → E) {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ),
      ∃ Ψ : Finset (Fin r) → E × E → ℂ, ∃ hΨ : ∀ J, IsSmoothCutoffFamily K₁ (Ψ J),
        Ψ ∅ = Φ ∧ ∀ (T : 𝓓'(Ω, ℂ)) (u η : E),
          (∂^{v} T).localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η =
            ∑ J : Finset (Fin r), (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ))) *
              T.localFourier (sliceTestFun hK₁ hK₁Ω (hΨ J) u) η := by
    intro r; induction r with
    | zero =>
      intro v Φ hΦ; refine ⟨fun _ ↦ Φ, fun _ ↦ hΦ, rfl, fun T u η ↦ ?_⟩
      rw [iteratedLineDerivOp_fin_zero, Finset.univ_unique, Finset.sum_singleton]
      simp [Subsingleton.elim (default : Finset (Fin 0)) ∅]
    | succ r ih =>
      intro v Φ hΦ
      let dΦ : E × E → ℂ := fun p ↦ fderiv ℝ Φ p (v 0, 0)
      have hderiv (u x : E) : ∂_{v 0} (sliceTestFun hK₁ hK₁Ω hΦ u) x = dΦ (x, u) := by
        rw [TestFunction.lineDerivOp_apply_eq_fderiv]
        have hcomp : HasFDerivAt (fun y : E ↦ Φ (y, u))
            ((fderiv ℝ Φ (x, u)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
          ((hΦ.1.differentiable (by simp) (x, u)).hasFDerivAt).comp x
            ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
        change fderiv ℝ (fun y : E ↦ Φ (y, u)) x (v 0) = fderiv ℝ Φ (x, u) (v 0, 0)
        rw [hcomp.fderiv]; rfl
      have hdΦ : IsSmoothCutoffFamily K₁ dΦ :=
        ⟨(hΦ.1.fderiv_right (le_refl ∞)).clm_apply contDiff_const, fun u ↦ by
          let ψ : 𝓓(Ω, ℂ) := ∂_{v 0} (sliceTestFun hK₁ hK₁Ω hΦ u)
          rw [funext fun x ↦ (hderiv u x).symm]
          exact (TestFunction.tsupport_lineDerivOp_subset _ (v 0)).trans (hΦ.2 u)⟩
      obtain ⟨Ψ₁, hΨ₁, hΨ₁0, heq₁⟩ := ih (Fin.tail v) hΦ
      obtain ⟨Ψ₂, hΨ₂, -, heq₂⟩ := ih (Fin.tail v) hdΦ
      let pr (J : Finset (Fin (r + 1))) : Finset (Fin r) := Finset.univ.filter (·.succ ∈ J)
      let Ψ (J : Finset (Fin (r + 1))) : E × E → ℂ :=
        if (0 : Fin (r + 1)) ∈ J then -Ψ₂ (pr J) else Ψ₁ (pr J)
      have hΨ (J : Finset (Fin (r + 1))) : IsSmoothCutoffFamily K₁ (Ψ J) := by
        dsimp only [Ψ]; split_ifs
        · exact ⟨(hΨ₂ (pr J)).1.neg, fun u ↦ by
            change tsupport (-(fun x ↦ Ψ₂ (pr J) (x, u))) ⊆ K₁
            rw [tsupport_neg]; exact (hΨ₂ (pr J)).2 u⟩
        · exact hΨ₁ (pr J)
      refine ⟨Ψ, hΨ, by simp [Ψ, pr, hΨ₁0], fun T u η ↦ ?_⟩
      have hd_slice : ∂_{v 0} (sliceTestFun hK₁ hK₁Ω hΦ u) = sliceTestFun hK₁ hK₁Ω hdΦ u := by
        ext x; exact hderiv u x
      rw [iteratedLineDerivOp_succ_left, localFourier_lineDerivOp, hd_slice, heq₁, heq₂]
      let μ (j : Fin (r + 1)) : ℂ := 2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ)
      let e : Finset (Fin r) ⊕ Finset (Fin r) ≃ Finset (Fin (r + 1)) :=
        { toFun := Sum.elim (·.map ⟨Fin.succ, Fin.succ_injective r⟩)
            (fun K ↦ insert 0 (K.map ⟨Fin.succ, Fin.succ_injective r⟩))
          invFun J := if (0 : Fin (r + 1)) ∈ J then .inr (pr J) else .inl (pr J)
          left_inv x := by rcases x with K | K <;> [simp [pr]; simp [pr, Fin.succ_ne_zero]]
          right_inv J := by
            by_cases h0 : (0 : Fin (r + 1)) ∈ J <;> simp only [h0, ↓reduceIte, Sum.elim_inr,
              Sum.elim_inl] <;> (ext y; rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩ <;>
              simp [pr, h0]) }
      symm; rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun K _ ↦ ?_
      · have hp : ∏ j ∈ (e (.inl K))ᶜ, μ j = μ 0 * ∏ k ∈ Kᶜ, μ k.succ := by
          rw [← Finset.mul_prod_erase _ _ (by simp [e] : (0 : Fin (r + 1)) ∈ (e (.inl K))ᶜ)]
          congr 1; rw [show (e (.inl K))ᶜ.erase 0 = Kᶜ.map ⟨Fin.succ, Fin.succ_injective r⟩ by
            ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
              simp [e, Fin.succ_ne_zero], Finset.prod_map]; rfl
        have hψK : sliceTestFun hK₁ hK₁Ω (hΨ (e (.inl K))) u =
            sliceTestFun hK₁ hK₁Ω (hΨ₁ K) u := by ext x; simp [Ψ, e, pr]
        change (∏ j ∈ (e (.inl K))ᶜ, μ j) * _ = μ 0 * ((∏ k ∈ Kᶜ, μ k.succ) * _)
        rw [hp, hψK]; ring
      · have hp : ∏ j ∈ (e (.inr K))ᶜ, μ j = ∏ k ∈ Kᶜ, μ k.succ := by
          rw [show (e (.inr K))ᶜ = Kᶜ.map ⟨Fin.succ, Fin.succ_injective r⟩ by
            ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
              simp [e, Fin.succ_ne_zero], Finset.prod_map]; rfl
        have hψK : sliceTestFun hK₁ hK₁Ω (hΨ (e (.inr K))) u =
            -sliceTestFun hK₁ hK₁Ω (hΨ₂ K) u := by ext x; simp [Ψ, e, pr, Fin.succ_ne_zero]
        have hneg : T.localFourier (-sliceTestFun hK₁ hK₁Ω (hΨ₂ K) u) η =
            -T.localFourier (sliceTestFun hK₁ hK₁Ω (hΨ₂ K) u) η := by
          simpa using localFourier_smul_cutoff T (-1) (sliceTestFun hK₁ hK₁Ω (hΨ₂ K) u) η
        change (∏ j ∈ (e (.inr K))ᶜ, μ j) * _ = -((∏ k ∈ Kᶜ, μ k.succ) * _)
        rw [hp, hψK, hneg]; ring
  obtain ⟨Ψ, hΨ, hΨ0, heq⟩ := hgen v hΦ
  refine ⟨Ψ, hΨ, fun T u η ↦ ?_⟩
  rw [heq T u η, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin r) ↦ J.Nonempty),
    show (Finset.univ.filter fun J : Finset (Fin r) ↦ ¬J.Nonempty) = {∅} by
      ext J; simp [Finset.not_nonempty_iff_eq_empty],
    Finset.sum_singleton, Finset.compl_empty, add_comm]
  have h0 : sliceTestFun hK₁ hK₁Ω (hΨ ∅) u = sliceTestFun hK₁ hK₁Ω hΦ u := by ext x; simp [hΨ0]
  rw [h0]

private theorem exists_uniform_seminorm_supportedIn_family {K : Compacts E} {K_u : Set E}
    (hK_u : IsCompact K_u) {Ψ : E × E → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : ∀ u, support (fun x ↦ Ψ (x, u)) ⊆ K) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ K_u,
      N[ℂ]_{K, n} (ContDiffMapSupportedIn.of_support_subset
        (hΨ.comp (contDiff_id.prodMk contDiff_const)) (hsupp u)) ≤ B := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (ι := Fin n)
    (F := ℂ) fun _ ↦ ContinuousLinearMap.inl ℝ E E
  have hD (u x : E) :
      iteratedFDeriv ℝ n (fun y ↦ Ψ (y, u)) x = L (iteratedFDeriv ℝ n Ψ (x, u)) := by
    have h : (fun y : E ↦ Ψ (y, u)) =
        (fun q : E × E ↦ Ψ (q + (0, u))) ∘ ContinuousLinearMap.inl ℝ E E := by funext y; simp
    have hf : ContDiff ℝ ∞ fun q : E × E ↦ Ψ (q + (0, u)) :=
      hΨ.comp (contDiff_id.add contDiff_const)
    rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf x (mod_cast le_top),
      iteratedFDeriv_comp_add_right]; simp [L]
  obtain ⟨B₀, hB₀⟩ := (K.isCompact.prod hK_u).exists_bound_of_continuousOn
    (L.continuous.comp (hΨ.continuous_iteratedFDeriv (mod_cast le_top))).continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
  rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (le_max_right _ _)]; intro x hx
  change ‖iteratedFDeriv ℝ n (fun y ↦ Ψ (y, u)) x‖ ≤ max B₀ 0
  rw [hD]; exact (hB₀ (x, u) ⟨hx, hu⟩).trans (le_max_left _ _)

private theorem exists_uniform_order_family_localFourier (T : 𝓓'(Ω, ℂ)) {K₁ K_u : Set E}
    (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω) (hK_u : IsCompact K_u) :
    ∃ M₀ : ℕ, ∀ {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K_u, ∀ η : E,
        ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η‖ ≤ C * (1 + ‖η‖) ^ M₀ := by
  let K : Compacts E := ⟨K₁, hK₁⟩
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L ofSupportedInCLM ℂ hK₁Ω
  obtain ⟨S, C₀, _, hC₀⟩ :=
    Seminorm.bound_of_continuous (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
      ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let M₀ := S.sup id; refine ⟨M₀, fun {Φ} hΦ ↦ ?_⟩
  have hsupp' (u : E) : support (fun x ↦ Φ (x, u)) ⊆ K := (subset_tsupport _).trans (hΦ.2 u)
  choose B hB0 hB using fun n : ℕ ↦
    exists_uniform_seminorm_supportedIn_family (K := K) hK_u hΦ.1 hsupp' n
  let B_sup : ℝ := ∑ n ∈ Finset.Iic M₀, B n
  have hB_sup0 : 0 ≤ B_sup := Finset.sum_nonneg fun n _ ↦ hB0 n
  refine ⟨(C₀ : ℝ) * B_sup * (2 * Real.pi) ^ M₀, by positivity, fun u hu η ↦ ?_⟩
  let ψK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset
    (hΦ.1.comp (contDiff_id.prodMk contDiff_const)) (hsupp' u)
  have hloc : T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η = Λ (ψK.modulate (-η)) := by
    rw [ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM]
    exact localFourier_eq_complexPairing_modulate T hK₁Ω
      (fun _ ↦ by simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset]) η
  rw [hloc]
  have hsup_le : ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K M₀ ψK ≤ B_sup :=
    Seminorm.finset_sup_apply_le hB_sup0 fun i hi ↦
      (hB i u hu).trans (Finset.single_le_sum (fun n _ ↦ hB0 n) hi)
  have h1 : 1 ≤ 1 + 2 * Real.pi * ‖η‖ := by have := Real.pi_pos; nlinarith [norm_nonneg η]
  have h2 : 1 + 2 * Real.pi * ‖η‖ ≤ 2 * Real.pi * (1 + ‖η‖) := by
    nlinarith [Real.two_le_pi, norm_nonneg η]
  have hS : (S.sup (ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)) (ψK.modulate (-η)) ≤
      B_sup * (1 + 2 * Real.pi * ‖η‖) ^ M₀ := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦ ?_
    have hiM : i ≤ M₀ := Finset.le_sup (f := id) hi
    refine (ψK.seminorm_modulate_le (-η) i).trans ?_; rw [norm_neg]
    exact mul_le_mul ((Finset.sup_mono (f := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)
      (Finset.Iic_subset_Iic.2 hiM) ψK).trans hsup_le)
      (pow_le_pow_right₀ h1 hiM) (by positivity) hB_sup0
  calc ‖Λ (ψK.modulate (-η))‖
      ≤ (C₀ : ℝ) * (S.sup (ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)) (ψK.modulate (-η)) := hC₀ _
    _ ≤ (C₀ : ℝ) * (B_sup * (2 * Real.pi * (1 + ‖η‖)) ^ M₀) := by
        gcongr; exact hS.trans (by gcongr)
    _ = (C₀ : ℝ) * B_sup * (2 * Real.pi) ^ M₀ * (1 + ‖η‖) ^ M₀ := by rw [mul_pow]; ring

private theorem exists_monomial_sum_family_bound {α : Type*} (A : Finset α)
    {r_a : α → ℕ} (w : ∀ a, Fin (r_a a) → E) (S : ∀ a, Finset (Fin (r_a a)))
    {m M₀ d : ℕ} (hcard : ∀ a ∈ A, (S a).card + 1 ≤ m)
    {T : 𝓓'(Ω, ℂ)} {K₁ Γ : Set E} (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω)
    {Φ_a : α → E × E → ℂ} (hΦ_a : ∀ a, IsSmoothCutoffFamily K₁ (Φ_a a))
    (ih : ∀ {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γ,
        (1 + ‖η‖) ^ d * ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η‖ ≤
          C * (1 + ‖η‖) ^ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γ,
      (1 + ‖η‖) ^ (d + 1) *
        ‖∑ a ∈ A, (∏ j ∈ S a, (2 * Real.pi * Complex.I * (⟪w a j, η⟫ : ℂ))) *
          T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_a a) (‖η‖⁻¹ • η)) η‖ ≤
        C * (1 + ‖η‖) ^ (M₀ + m) := by
  have h_each (a : α) (ha : a ∈ A) : ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ Γ,
      (1 + ‖η‖) ^ (d + 1) *
        ‖(∏ j ∈ S a, (2 * Real.pi * Complex.I * (⟪w a j, η⟫ : ℂ))) *
          T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_a a) (‖η‖⁻¹ • η)) η‖ ≤
        B * (1 + ‖η‖) ^ (M₀ + m) := by
    obtain ⟨C_ih, hC_ih0, hC_ih⟩ := ih (hΦ_a a)
    let P_a : ℝ := ∏ j ∈ S a, (2 * Real.pi * ‖w a j‖)
    have : 0 ≤ P_a := Finset.prod_nonneg fun _ _ ↦ by positivity
    refine ⟨P_a * C_ih, by positivity, fun η hη ↦ ?_⟩
    calc (1 + ‖η‖) ^ (d + 1) *
          ‖(∏ j ∈ S a, (2 * Real.pi * Complex.I * (⟪w a j, η⟫ : ℂ))) *
            T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_a a) (‖η‖⁻¹ • η)) η‖
        = ((1 + ‖η‖) * ‖∏ j ∈ S a, (2 * Real.pi * Complex.I * (⟪w a j, η⟫ : ℂ))‖) *
            ((1 + ‖η‖) ^ d * ‖T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_a a) (‖η‖⁻¹ • η)) η‖) := by
          rw [norm_mul, pow_succ]; ring
      _ ≤ ((1 + ‖η‖) * (P_a * (1 + ‖η‖) ^ (S a).card)) * (C_ih * (1 + ‖η‖) ^ M₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_prod_inner_le_var (w a) (S a) η)
            (by positivity)) (hC_ih η hη) (by positivity) (by positivity)
      _ = P_a * C_ih * ((1 + ‖η‖) ^ ((S a).card + 1) * (1 + ‖η‖) ^ M₀) := by rw [pow_succ]; ring
      _ ≤ P_a * C_ih * ((1 + ‖η‖) ^ m * (1 + ‖η‖) ^ M₀) := by
          have := hcard a ha; gcongr; linarith [norm_nonneg η]
      _ = P_a * C_ih * (1 + ‖η‖) ^ (M₀ + m) := by rw [← pow_add, add_comm m M₀]
  choose B hB0 hB using fun a : A ↦ h_each a.val a.property
  refine ⟨∑ a : A, B a, Finset.sum_nonneg fun a _ ↦ hB0 a, fun η hη ↦ ?_⟩
  rw [Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_attach A, Finset.univ_eq_attach]
  exact Finset.sum_le_sum fun a _ ↦ hB a η hη
end ParametricHelpers

section UniformFamilyEstimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

private theorem localFourier_smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω)
    (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (smulLeftOnCLM hg T).localFourier φ η = T.localFourier (TestFunction.smulLeftOnCLM hg φ) η := by
  have hpt (χ : 𝓓(Ω, ℂ)) (y : E) :
      (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) χ) y =
        χ y * 𝐞 (-⟪y, η⟫) := by
    simp [bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply]
  rw [localFourier_eq (smulLeftOnCLM hg T) φ (hpt φ),
    localFourier_eq T (TestFunction.smulLeftOnCLM hg φ) (hpt _)]
  refine complexPairing_smulLeftOnCLM hg T _ _ fun y ↦ ?_
  simp only [TestFunction.smulLeftOnCLM_apply, bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul]; ring

private theorem exists_uniform_fourier_supportedIn_family [MeasurableSpace E] [BorelSpace E]
    {K : Compacts E} {K_u : Set E} (hK_u : IsCompact K_u) {Ψ : E × E → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsupp : ∀ u, support (fun x ↦ Ψ (x, u)) ⊆ K) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ K_u, ∀ ξ : E,
      (1 + ‖ξ‖) ^ j *
        ‖𝓕 (ContDiffMapSupportedIn.of_support_subset
          (hΨ.comp (contDiff_id.prodMk contDiff_const)) (hsupp u) : E → ℂ) ξ‖ ≤ M := by
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0; have hR_nn : 0 ≤ R := le_max_right _ _
  choose B_sem hB_sem0 hB_sem using fun n : ℕ ↦
    exists_uniform_seminorm_supportedIn_family (K := K) hK_u hΨ hsupp n
  choose s_f c_f hc_f0 hc_f using fun k : ℕ ↦
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := E) (F := ℂ) k
  let M_k (k : ℕ) : ℝ := c_f k * ∑ i ∈ s_f k, R ^ i.1 * B_sem i.2
  have hM_k0 (k : ℕ) : 0 ≤ M_k k :=
    mul_nonneg (hc_f0 k) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hR_nn _) (hB_sem0 _))
  refine ⟨∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * M_k k,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hM_k0 k), fun u hu ξ ↦ ?_⟩
  let f : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset (hΨ.comp (contDiff_id.prodMk contDiff_const)) (hsupp u)
  let g : 𝓢(E, ℂ) := f.hasCompactSupport.toSchwartzMap f.contDiff
  have hg_coe : (g : E → ℂ) = f := rfl
  have hsem_g (p n : ℕ) : SchwartzMap.seminorm ℂ p n g ≤ R ^ p * B_sem n := by
    refine SchwartzMap.seminorm_le_bound ℂ p n g (mul_nonneg (pow_nonneg hR_nn _) (hB_sem0 _))
      fun x ↦ ?_
    change ‖x‖ ^ p * ‖iteratedFDeriv ℝ n f x‖ ≤ R ^ p * B_sem n
    by_cases hx : x ∈ (K : Set E)
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
        ((mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left _ _)) p)
        ((ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
          (hB_sem n u hu)) (norm_nonneg _) (pow_nonneg hR_nn _)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx
        (closure_minimal f.support_subset K.isCompact.isClosed
          (tsupport_iteratedFDeriv_subset n h)), norm_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hR_nn _) (hB_sem0 _)
  have hfg : 𝓕 (f : E → ℂ) ξ = 𝓕 g ξ := by rw [SchwartzMap.fourier_coe, hg_coe]
  rw [hfg, add_comm 1 ‖ξ‖, add_pow]; simp only [one_pow, mul_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [show ‖ξ‖ ^ k * (j.choose k : ℝ) * ‖𝓕 g ξ‖ = (j.choose k : ℝ) * (‖ξ‖ ^ k * ‖𝓕 g ξ‖) by ring]
  exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 g) k ξ).trans
    ((hc_f k g).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ hsem_g i.1 i.2) (hc_f0 k)))) (by positivity)

private theorem exists_uniform_rapidDecay_family_localFourier (S : 𝓓'(Ω, ℂ)) {χ₀ : 𝓓(Ω, ℂ)}
    {K₁ K_u Γ₀ Γ : Set E} (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω) (hK_u : IsCompact K_u)
    (hχ₀_one : EqOn χ₀ 1 K₁) {c_cone : ℝ} (hc_cone : 0 < c_cone)
    (hΓ_ball : ∀ η ∈ Γ, closedBall η (c_cone * ‖η‖) ⊆ Γ₀)
    (hS_decay : ∀ N : ℕ, ∃ C : ℝ, ∀ η ∈ Γ₀, (1 + ‖η‖) ^ N * ‖S.localFourier χ₀ η‖ ≤ C)
    {Ψ : E × E → ℂ} (hΨ : IsSmoothCutoffFamily K₁ Ψ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ K_u, ∀ η ∈ Γ,
      (1 + ‖η‖) ^ N * ‖S.localFourier (sliceTestFun hK₁ hK₁Ω hΨ u) η‖ ≤ B := by
  rcases K_u.eq_empty_or_nonempty with rfl | hK_u_ne
  · exact ⟨0, le_rfl, fun _ hu ↦ False.elim (notMem_empty _ hu)⟩
  borelize E
  obtain ⟨K₂, hK₂, hχ₀K₂, hK₂Ω⟩ :=
    exists_compact_between χ₀.hasCompactSupport Ω.isOpen χ₀.tsupport_subset
  obtain ⟨χ₂, hχ₂, -, hχ₂1, -, hχ₂s⟩ :=
    χ₀.hasCompactSupport.exists_contDiff_cutoff isOpen_interior hχ₀K₂
  let K : Compacts E := ⟨K₂, hK₂⟩
  have hK₁_χ₀ : K₁ ⊆ tsupport χ₀ := fun x hx ↦
    subset_tsupport _ (by change χ₀ x ≠ 0; rw [hχ₀_one hx]; exact one_ne_zero)
  have hχK : support (fun x ↦ (χ₂ x : ℂ)) ⊆ K₂ := fun _ hx ↦
    interior_subset (hχ₂s (subset_tsupport _ (by simpa using hx)))
  let χ : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset (ofRealCLM.contDiff.comp hχ₂) hχK
  have hχ_coe (x : E) : (χ : E → ℂ) x = (χ₂ x : ℂ) := rfl
  have hfK (u : E) : support (fun x ↦ Ψ (x, u)) ⊆ K :=
    (subset_tsupport _).trans ((hΨ.2 u).trans (hK₁_χ₀.trans (hχ₀K₂.trans interior_subset)))
  let f (u : E) : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset (hΨ.1.comp (contDiff_id.prodMk contDiff_const)) (hfK u)
  obtain ⟨L, _, _, hL⟩ := ZLattice.exists_forall_add_mem_eq_zero_of_isBounded hK₂.isBounded
  let Ldual := ZLattice.dual L
  let a (u : E) (m : Ldual) : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (f u : E → ℂ) m
  have hhasSum (u η : E) : HasSum (fun m : Ldual ↦ a u m * S.localFourier χ₀ (η - m))
      (S.localFourier (sliceTestFun hK₁ hK₁Ω hΨ u) η) := by
    have hexp := ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L (f u) χ
      (fun x hx ℓ h ↦ Subtype.ext (hL x hx ℓ ℓ.property h)) fun x hx ↦ by
        have hx_χ₀ := hK₁_χ₀ ((hΨ.2 u) (subset_tsupport _
          (by simpa [f, ContDiffMapSupportedIn.coe_of_support_subset] using hx)))
        change (χ : E → ℂ) x = 1; rw [hχ_coe, interior_subset (hχ₂1 hx_χ₀), ofReal_one]
    let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := S.complexPairing ∘L
      (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) χ₀.contDiff ∘L
        ofSupportedInCLM ℂ hK₂Ω ∘L ContDiffMapSupportedIn.modulateCLM (-η))
    have hΛ (h : 𝓓_{K}(E, ℂ)) : Λ h = S.complexPairing
        (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) χ₀.contDiff
          (ofSupportedIn hK₂Ω (h.modulate (-η)))) := by simp [Λ, coe_ofSupportedInCLM]
    have h1 : Λ (f u) = S.localFourier (sliceTestFun hK₁ hK₁Ω hΨ u) η := by
      rw [hΛ, localFourier_eq_complexPairing_mul_modulate S hK₂Ω (φ := χ₀) (f := f u) fun x ↦ ?_]
      by_cases hx : x ∈ K₁
      · simp [f, ContDiffMapSupportedIn.coe_of_support_subset, hχ₀_one hx]
      · simp [f, ContDiffMapSupportedIn.coe_of_support_subset,
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΨ.2 u h)]
    have h2 (m : Ldual) (z : ℂ) : Λ (z • χ.modulate m) = z * S.localFourier χ₀ (η - m) := by
      rw [map_smul, smul_eq_mul, hΛ, ContDiffMapSupportedIn.modulate_modulate,
        localFourier_eq_complexPairing_mul_modulate S hK₂Ω (φ := χ₀) (f := χ) fun x ↦ ?_,
        neg_sub, sub_eq_add_neg]
      by_cases hx : χ₀ x = 0
      · simp [hx]
      · rw [hχ_coe, interior_subset (hχ₂1 (subset_tsupport _ hx)), ofReal_one, mul_one]
    have hmap := hexp.map Λ Λ.continuous
    rw [h1] at hmap; convert hmap using 1; ext m; exact (h2 m _).symm
  choose M_four _ hM_four using exists_uniform_fourier_supportedIn_family (K := K) hK_u hΨ.1 hfK
  let b (m : Ldual) : ℝ := sSup ((fun u ↦ ‖a u m‖) '' K_u)
  have hb_bdd (m : Ldual) : BddAbove ((fun u ↦ ‖a u m‖) '' K_u) := by
    refine ⟨‖(ZLattice.covolume L : ℂ)⁻¹‖ * M_four 0, ?_⟩; rintro _ ⟨u, hu, rfl⟩
    dsimp only [a]; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hM_four 0 u hu m) (norm_nonneg _)
  have hab (u : E) (hu : u ∈ K_u) (m : Ldual) : ‖a u m‖ ≤ b m := le_csSup (hb_bdd m) ⟨u, hu, rfl⟩
  have hb_nn (m : Ldual) : 0 ≤ b m :=
    let ⟨u₁, hu₁⟩ := hK_u_ne; (norm_nonneg _).trans (hab u₁ hu₁ m)
  have hb_sum (j : ℕ) : Summable fun m : Ldual ↦ (1 + ‖(m : E)‖) ^ j * ‖b m‖ := by
    let r₀ := Module.finrank ℤ Ldual + 1
    refine ((ZLattice.summable_one_add_norm_pow_inv Ldual (r := r₀) (by omega)).mul_left
      (‖(ZLattice.covolume L : ℂ)⁻¹‖ * M_four (j + r₀))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    rw [Real.norm_of_nonneg (hb_nn m)]
    have hbm : b m ≤ ‖(ZLattice.covolume L : ℂ)⁻¹‖ * M_four (j + r₀) *
        ((1 + ‖(m : E)‖) ^ (j + r₀))⁻¹ := csSup_le (hK_u_ne.image _) <| by
      rintro _ ⟨u, hu, rfl⟩; rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      dsimp only [a]; rw [norm_mul, mul_assoc, mul_comm ‖𝓕 (f u : E → ℂ) m‖]
      exact mul_le_mul_of_nonneg_left (hM_four (j + r₀) u hu m) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hbm (by positivity)).trans_eq ?_
    have hp : (1 + ‖(m : E)‖) ^ j ≠ 0 := by positivity
    rw [pow_add, mul_inv]; field_simp [hp]
  obtain ⟨C₀, k_F, hF⟩ := exists_norm_localFourier_le S χ₀
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (by simpa using hF 0)
  have hF_norm (ζ : E) : ‖‖S.localFourier χ₀ ζ‖‖ ≤ C₀ * (1 + ‖ζ‖) ^ k_F := by simpa using hF ζ
  obtain ⟨C₁, hC₁⟩ := hS_decay N
  obtain ⟨D, hD_nn, hD⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_le_of_hasSum
    (𝕜 := ℝ) (G := ℝ) (fun m : Ldual ↦ (m : E)) hF_norm
    hc_cone hΓ_ball ⟨C₁, fun η hη ↦ by simpa using hC₁ η hη⟩
  let B_coeff : ℝ := D * ∑' m : Ldual, (1 + ‖(m : E)‖) ^ (N + 2 * k_F) * ‖b m‖
  refine ⟨B_coeff, mul_nonneg hD_nn (tsum_nonneg fun _ ↦ by positivity), fun u hu η hη ↦ ?_⟩
  have hsum_maj : Summable fun m : Ldual ↦ b m * ‖S.localFourier χ₀ (η - m)‖ := by
    refine ((hb_sum k_F).mul_left (C₀ * (1 + ‖η‖) ^ k_F)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (hb_nn m) (norm_nonneg _)) fun m ↦ ?_
    have hpeetre : 1 + ‖η - (m : E)‖ ≤ (1 + ‖η‖) * (1 + ‖(m : E)‖) := by
      nlinarith [norm_sub_le η (m : E), norm_nonneg η, norm_nonneg (m : E)]
    calc b m * ‖S.localFourier χ₀ (η - m)‖
        ≤ b m * (C₀ * ((1 + ‖η‖) * (1 + ‖(m : E)‖)) ^ k_F) :=
          mul_le_mul_of_nonneg_left ((hF (η - m)).trans (by gcongr)) (hb_nn m)
      _ = C₀ * (1 + ‖η‖) ^ k_F * ((1 + ‖(m : E)‖) ^ k_F * ‖b m‖) := by
          rw [mul_pow, Real.norm_of_nonneg (hb_nn m)]; ring
  have hnorm_le := (hhasSum u η).norm_le_of_bounded hsum_maj.hasSum fun m ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hab u hu m) (norm_nonneg _)
  have hsum_nn : 0 ≤ ∑' m : Ldual, b m * ‖S.localFourier χ₀ (η - m)‖ :=
    tsum_nonneg fun m ↦ mul_nonneg (hb_nn m) (norm_nonneg _)
  calc (1 + ‖η‖) ^ N * ‖S.localFourier (sliceTestFun hK₁ hK₁Ω hΨ u) η‖
      ≤ (1 + ‖η‖) ^ N * ‖∑' m : Ldual, b m • ‖S.localFourier χ₀ (η - m)‖‖ := by
        rw [show (fun m : Ldual ↦ b m • ‖S.localFourier χ₀ (η - m)‖) =
          fun m ↦ b m * ‖S.localFourier χ₀ (η - m)‖ from rfl, Real.norm_of_nonneg hsum_nn]
        exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ ≤ B_coeff := hD b (hb_sum (N + 2 * k_F)) η hη _ hsum_maj.hasSum

private theorem bootstrap_varDiffOp_localFourier {ι : Type*} {k : ι → ℕ} {m M₀ : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ}
    (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω) (hm : ∀ i ∈ s, k i ≤ m)
    {T : 𝓓'(Ω, ℂ)} {K₁ K_u Γ : Set E} (hK₁ : IsCompact K₁) (hK₁Ω : K₁ ⊆ Ω)
    (hΓ_ne : ∀ η ∈ Γ, η ≠ 0) (hΓ_u : ∀ η ∈ Γ, ‖η‖⁻¹ • η ∈ K_u)
    {ctil : ι → E → ℂ} (hctil : ∀ i, ContDiff ℝ ∞ (ctil i))
    (hctil_eq : ∀ i ∈ s, ∀ x ∈ K₁, ctil i x = c i x) {Q : E × E → ℂ} (hQ : ContDiff ℝ ∞ Q)
    (hQ_inv : ∀ x ∈ K₁, ∀ u ∈ K_u, varDiffPrincipalSymbol m s v c x u * Q (x, u) = 1)
    (hPT_unif : ∀ {Ψ : E × E → ℂ} (hΨ : IsSmoothCutoffFamily K₁ Ψ) (N : ℕ),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ K_u, ∀ η ∈ Γ,
        (1 + ‖η‖) ^ N * ‖(varDiffOp s v hc T).localFourier (sliceTestFun hK₁ hK₁Ω hΨ u) η‖ ≤ B)
    (hM₀ : ∀ {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K_u, ∀ η : E,
        ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η‖ ≤ C * (1 + ‖η‖) ^ M₀)
    (d : ℕ) {Φ : E × E → ℂ} (hΦ : IsSmoothCutoffFamily K₁ Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γ,
      (1 + ‖η‖) ^ d * ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η‖ ≤
        C * (1 + ‖η‖) ^ M₀ := by
  induction d generalizing Φ with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hM₀ hΦ
    exact ⟨C, hC0, fun η hη ↦ by simpa using hC (‖η‖⁻¹ • η) (hΓ_u η hη) η⟩
  | succ d ih =>
    have hΨ : IsSmoothCutoffFamily K₁ (fun p ↦ Q p * Φ p) :=
      ⟨hQ.mul hΦ.1, fun u ↦ tsupport_mul_subset_right.trans (hΦ.2 u)⟩
    have hΦ_mul (i : ι) : IsSmoothCutoffFamily K₁ (fun p ↦ ctil i p.1 * (Q p * Φ p)) :=
      ⟨((hctil i).comp contDiff_fst).mul hΨ.1, fun u ↦ tsupport_mul_subset_right.trans (hΨ.2 u)⟩
    choose Ψ_rem hΨ_rem hrem_eq using fun i : ι ↦
      (hΦ_mul i).exists_localFourier_iteratedLineDerivOp (v i) hK₁ hK₁Ω
    have hp_id {η : E} (hη : η ∈ Γ) :
        (‖η‖ : ℂ) ^ m * T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η =
          (varDiffOp s v hc T).localFourier (sliceTestFun hK₁ hK₁Ω hΨ (‖η‖⁻¹ • η)) η -
          ∑ i ∈ s.filter (fun i ↦ ¬(k i = m)),
            (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
              T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_mul i) (‖η‖⁻¹ • η)) η -
          ∑ i ∈ s, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k i)) ↦ J.Nonempty),
            (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
              T.localFourier (sliceTestFun hK₁ hK₁Ω (hΨ_rem i J) (‖η‖⁻¹ • η)) η := by
      set u := ‖η‖⁻¹ • η; have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 (hΓ_ne η hη)
      have hη_eq : η = ‖η‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul]
      have hsmul_slice (i : ι) (hi : i ∈ s) :
          TestFunction.smulLeftOnCLM (hc i hi) (sliceTestFun hK₁ hK₁Ω hΨ u) =
            sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u := by
        ext x; by_cases hx : x ∈ K₁
        · simp [hctil_eq i hi x hx]
        · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΨ.2 u h)]
      have hexp_PT : (varDiffOp s v hc T).localFourier (sliceTestFun hK₁ hK₁Ω hΨ u) η =
          ∑ i ∈ s, (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
              T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u) η +
            ∑ i ∈ s, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k i)) ↦ J.Nonempty),
              (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
                T.localFourier (sliceTestFun hK₁ hK₁Ω (hΨ_rem i J) u) η := by
        rw [varDiffOp_apply, localFourier_sum_dist, ← Finset.sum_add_distrib, ← Finset.sum_attach s]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [localFourier_smulLeftOnCLM, hsmul_slice i.val i.property, hrem_eq i.val T u η]
      have htop : ∑ i ∈ s.filter (fun i ↦ k i = m),
          (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
            T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u) η =
          (‖η‖ : ℂ) ^ m * T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η := by
        have hmon (i : ι) (hi : i ∈ s.filter (fun i ↦ k i = m)) :
            (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) =
              (‖η‖ : ℂ) ^ m * (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, u⟫ : ℂ))) := by
          conv_lhs => rw [hη_eq]
          have h1 (j : Fin (k i)) : 2 * Real.pi * Complex.I * (⟪v i j, ‖η‖ • u⟫ : ℂ) =
              (‖η‖ : ℂ) * (2 * Real.pi * Complex.I * (⟪v i j, u⟫ : ℂ)) := by
            rw [real_inner_smul_right, Complex.ofReal_mul]; ring
          simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, (Finset.mem_filter.1 hi).2]
        have hsum_cut : ∑ i ∈ s.filter (fun i ↦ k i = m),
            (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, u⟫ : ℂ))) •
              sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u = sliceTestFun hK₁ hK₁Ω hΦ u := by
          ext x
          have hsum_app : ∀ (t : Finset ι) (g : ι → 𝓓(Ω, ℂ)),
              (∑ i ∈ t, g i) x = ∑ i ∈ t, g i x := fun t g ↦ by
            classical
            induction t using Finset.induction_on with
            | empty => simp
            | insert i t hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]
          rw [hsum_app, sliceTestFun_apply]
          by_cases hx : x ∈ K₁
          · have hsym : ∑ i ∈ s.filter (fun i ↦ k i = m),
                ((∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, u⟫ : ℂ))) •
                  sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u) x =
                (varDiffPrincipalSymbol m s v c x u * Q (x, u)) * Φ (x, u) := by
              rw [varDiffPrincipalSymbol_apply, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [smul_apply, smul_eq_mul, sliceTestFun_apply,
                hctil_eq i (Finset.mem_filter.1 hi).1 x hx]; ring
            rw [hsym, hQ_inv x hx u (hΓ_u η hη), one_mul]
          · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ.2 u h)]
        calc ∑ i ∈ s.filter (fun i ↦ k i = m),
              (∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
                T.localFourier (sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u) η
            = ∑ i ∈ s.filter (fun i ↦ k i = m), (‖η‖ : ℂ) ^ m * T.localFourier
                ((∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, u⟫ : ℂ))) •
                  sliceTestFun hK₁ hK₁Ω (hΦ_mul i) u) η :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hmon i hi, localFourier_smul_cutoff, mul_assoc]
          _ = (‖η‖ : ℂ) ^ m * T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ u) η := by
              rw [← Finset.mul_sum, ← localFourier_sum_cutoff, hsum_cut]
      rw [hexp_PT, ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ k i = m), htop]; ring
    obtain ⟨C_low, hC_low0, hC_low⟩ := exists_monomial_sum_family_bound (r_a := k)
      (s.filter fun i ↦ ¬(k i = m)) v (fun _ ↦ Finset.univ) (m := m) (M₀ := M₀) (d := d)
      (fun i hi ↦ by obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi; have := hm i his; simp; omega)
      hK₁ hK₁Ω hΦ_mul ih
    have hrem_i (i : ι) (hi : i ∈ s) := exists_monomial_sum_family_bound
      (r_a := fun _ : Finset (Fin (k i)) ↦ k i)
      (Finset.univ.filter fun J : Finset (Fin (k i)) ↦ J.Nonempty) (fun _ ↦ v i) (fun J ↦ Jᶜ)
      (m := m) (M₀ := M₀) (d := d)
      (fun J hJ ↦ by
        have hJn := Finset.Nonempty.card_pos (Finset.mem_filter.1 hJ).2
        have : J.card + Jᶜ.card = k i := by simp
        have := hm i hi; omega) hK₁ hK₁Ω (hΨ_rem i) ih
    choose B_rem hB_rem0 hB_rem using fun i : s ↦ hrem_i i.val i.property
    let C_rem : ℝ := ∑ i : s, B_rem i
    have hC_rem0 : 0 ≤ C_rem := Finset.sum_nonneg fun i _ ↦ hB_rem0 i
    have hC_rem (η : E) (hη : η ∈ Γ) : (1 + ‖η‖) ^ (d + 1) *
        ‖∑ i ∈ s, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k i)) ↦ J.Nonempty),
          (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
            T.localFourier (sliceTestFun hK₁ hK₁Ω (hΨ_rem i J) (‖η‖⁻¹ • η)) η‖ ≤
        C_rem * (1 + ‖η‖) ^ (M₀ + m) := by
      dsimp only [C_rem]; rw [Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_attach s, Finset.univ_eq_attach]
      exact Finset.sum_le_sum fun i _ ↦ hB_rem i η hη
    obtain ⟨B_PT, hB_PT0, hB_PT⟩ := hPT_unif hΨ (d + 1)
    obtain ⟨C_base, hC_base0, hC_base⟩ := hM₀ hΦ
    let C_hi : ℝ := (2 : ℝ) ^ m * (B_PT + C_low + C_rem)
    let C_lo : ℝ := (2 : ℝ) ^ (d + 1) * C_base
    refine ⟨C_hi + C_lo, by positivity, fun η hη ↦ ?_⟩
    by_cases h1 : 1 ≤ ‖η‖
    · have hPT_b : (1 + ‖η‖) ^ (d + 1) *
          ‖(varDiffOp s v hc T).localFourier (sliceTestFun hK₁ hK₁Ω hΨ (‖η‖⁻¹ • η)) η‖ ≤
          B_PT * (1 + ‖η‖) ^ (M₀ + m) :=
        (hB_PT (‖η‖⁻¹ • η) (hΓ_u η hη) η hη).trans <| by
          simpa using mul_le_mul_of_nonneg_left
            (one_le_pow₀ (n := M₀ + m) (by linarith [norm_nonneg η])) hB_PT0
      have hpow_lower : (1 + ‖η‖) ^ m ≤ (2 : ℝ) ^ m * ‖(‖η‖ : ℂ) ^ m‖ := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg η), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) m
      have hmul : ((1 + ‖η‖) ^ (d + 1) *
          ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η‖) * (1 + ‖η‖) ^ m ≤
          (C_hi * (1 + ‖η‖) ^ M₀) * (1 + ‖η‖) ^ m := by
        calc ((1 + ‖η‖) ^ (d + 1) *
              ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η‖) * (1 + ‖η‖) ^ m
            ≤ (2 : ℝ) ^ m * ((1 + ‖η‖) ^ (d + 1) * ‖(‖η‖ : ℂ) ^ m *
                T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η‖) := by
              rw [norm_mul]
              nlinarith [mul_le_mul_of_nonneg_left hpow_lower
                (mul_nonneg (by positivity : 0 ≤ (1 + ‖η‖) ^ (d + 1))
                  (norm_nonneg (T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η)))]
          _ ≤ (2 : ℝ) ^ m * ((B_PT + C_low + C_rem) * (1 + ‖η‖) ^ (M₀ + m)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [hp_id hη]
              have hsub2 (a b c_val : ℂ) : ‖a - b - c_val‖ ≤ ‖a‖ + ‖b‖ + ‖c_val‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
              calc (1 + ‖η‖) ^ (d + 1) * ‖_ - _ - _‖
                  ≤ (1 + ‖η‖) ^ (d + 1) * (‖_‖ + ‖_‖ + ‖_‖) :=
                    mul_le_mul_of_nonneg_left (hsub2 _ _ _) (by positivity)
                _ ≤ (B_PT + C_low + C_rem) * (1 + ‖η‖) ^ (M₀ + m) := by
                    linarith [hPT_b, hC_low η hη, hC_rem η hη]
          _ = (C_hi * (1 + ‖η‖) ^ M₀) * (1 + ‖η‖) ^ m := by dsimp only [C_hi]; rw [pow_add]; ring
      have hhi := le_of_mul_le_mul_right hmul (by positivity)
      have hC_lo0 : 0 ≤ C_lo := by positivity
      nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖η‖) M₀]
    · push Not at h1; have hC_hi0 : 0 ≤ C_hi := by positivity
      calc (1 + ‖η‖) ^ (d + 1) * ‖T.localFourier (sliceTestFun hK₁ hK₁Ω hΦ (‖η‖⁻¹ • η)) η‖
          ≤ (2 : ℝ) ^ (d + 1) * (C_base * (1 + ‖η‖) ^ M₀) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
              (hC_base (‖η‖⁻¹ • η) (hΓ_u η hη) η) (norm_nonneg _) (by positivity)
        _ = C_lo * (1 + ‖η‖) ^ M₀ := by ring
        _ ≤ (C_hi + C_lo) * (1 + ‖η‖) ^ M₀ := by
            nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖η‖) M₀]
end UniformFamilyEstimates

section MainTheorems
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- Variable-coefficient linear partial differential operators are microlocal:
`WF(P(x, D) T) ⊆ WF(T)`. -/
theorem waveFrontSet_varDiffOp_subset {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (T : 𝓓'(Ω, ℂ)) : (varDiffOp s v hc T).waveFrontSet ⊆ T.waveFrontSet := by
  rw [varDiffOp_apply]
  exact (waveFrontSet_sum_subset s.attach _).trans <| iUnion₂_subset fun i _ ↦
    (waveFrontSet_smulLeftOnCLM_subset (∂^{v i.val} T) (hc i.val i.property)).trans <|
      inter_subset_left.trans (waveFrontSet_iteratedLineDerivOp_subset T (v i.val))

/-- **Hörmander's Variable-Coefficient Non-Characteristic Microlocal Regularity Theorem.**
For every variable-coefficient linear partial differential operator `P(x, D) = varDiffOp s v hc`
of formal order at most `m` (`∀ i ∈ s, k i ≤ m`) on `Ω`,
`WF(T) ⊆ WF(P(x, D) T) ∪ Char_m(P, Ω)`. -/
theorem waveFrontSet_subset_varDiffOp_union_charSet {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ}
    (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω) (hm : ∀ i ∈ s, k i ≤ m) (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet ⊆ (varDiffOp s v hc T).waveFrontSet ∪ varDiffCharSet m s v c Ω := by
  rintro ⟨x₀, ξ₀⟩ hp; obtain ⟨hx₀, hξ₀, hT_ns⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hnot
  simp only [mem_union, mem_waveFrontSet_iff, mem_varDiffCharSet_iff, not_or, not_and,
    not_not] at hnot
  obtain ⟨U_nhds, hU_nhds, Γ₀, hΓ₀_open, hξ₀_Γ₀, hΓ₀_cone, hPT_decay⟩ :=
    (hnot.1 hx₀ hξ₀).exists_nhds_cone
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := _root_.mem_nhds_iff.1
    (inter_mem hU_nhds (Ω.isOpen.mem_nhds hx₀))
  have hU₀_Ω : U₀ ⊆ Ω := hU₀_sub.trans inter_subset_right
  have hU₀_nhds : U₀ ⊆ U_nhds := hU₀_sub.trans inter_subset_left
  let u₀ : E := ‖ξ₀‖⁻¹ • ξ₀; have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀
  have hu₀_Γ₀ : u₀ ∈ Γ₀ := hΓ₀_cone ‖ξ₀‖⁻¹ (inv_pos.2 hξ₀_pos) ξ₀ hξ₀_Γ₀
  have hp_u₀ : varDiffPrincipalSymbol m s v c x₀ u₀ ≠ 0 := by
    rw [varDiffPrincipalSymbol_smul]
    exact mul_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.2 (inv_ne_zero hξ₀_pos.ne')))
      (hnot.2 hx₀ hξ₀)
  let P_sym : E × E → ℂ := fun p ↦ varDiffPrincipalSymbol m s v c p.1 p.2
  have hP_smooth : ContDiffOn ℝ ∞ P_sym ((Ω : Set E) ×ˢ univ) := by
    dsimp only [P_sym, varDiffPrincipalSymbol_apply]
    refine ContDiffOn.sum fun i hi ↦
      ((hc i (Finset.mem_filter.1 hi).1).comp contDiff_fst.contDiffOn
        fun _ (hp : _ ∈ (Ω : Set E) ×ˢ univ) ↦ hp.1).mul ?_
    have hprod : ∀ S : Finset (Fin (k i)), ContDiff ℝ ∞ fun p : E × E ↦
        ∏ j ∈ S, (2 * Real.pi * Complex.I * (⟪v i j, p.2⟫ : ℂ)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert j S hj ih =>
        simp only [Finset.prod_insert hj]
        exact (contDiff_const.mul
          (ofRealCLM.contDiff.comp ((innerSL ℝ (v i j)).contDiff.comp contDiff_snd))).mul ih
    exact (hprod Finset.univ).contDiffOn
  let W₀ : Set (E × E) := (U₀ ×ˢ Γ₀) ∩ P_sym ⁻¹' ({0}ᶜ : Set ℂ)
  have hW₀_open : IsOpen W₀ :=
    (hP_smooth.continuousOn.mono (Set.prod_mono hU₀_Ω (subset_univ _))).isOpen_inter_preimage
      (hU₀_open.prod hΓ₀_open) isClosed_singleton.isOpen_compl
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.1 hW₀_open (x₀, u₀)
    ⟨⟨hx₀_U₀, hu₀_Γ₀⟩, hp_u₀⟩
  let r : ℝ := r₀ / 2; have hr_pos : 0 < r := half_pos hr₀_pos
  let W_x : Set E := Metric.ball x₀ r₀; let W_u : Set E := Metric.ball u₀ r₀
  have hWxWu_sub : W_x ×ˢ W_u ⊆ W₀ := fun ⟨x, u⟩ ⟨hx, hu⟩ ↦
    hr₀_ball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hx hu)
  have hWx_U₀ : W_x ⊆ U₀ := fun x hx ↦ (@hWxWu_sub (x, u₀) ⟨hx, Metric.mem_ball_self hr₀_pos⟩).1.1
  have hWu_Γ₀ : W_u ⊆ Γ₀ := fun u hu ↦ (@hWxWu_sub (x₀, u) ⟨Metric.mem_ball_self hr₀_pos, hu⟩).1.2
  let K₁ : Set E := Metric.closedBall x₀ (r / 2); let K_u : Set E := Metric.closedBall u₀ r
  have hK₁ : IsCompact K₁ := isCompact_closedBall x₀ (r / 2)
  have hK_u : IsCompact K_u := isCompact_closedBall u₀ r
  have hK₁_Wx : K₁ ⊆ W_x := closedBall_subset_ball (by dsimp [r]; linarith)
  have hK_u_Wu : K_u ⊆ W_u := closedBall_subset_ball (by dsimp [r]; linarith)
  have hK₁Ω : K₁ ⊆ Ω := hK₁_Wx.trans (hWx_U₀.trans hU₀_Ω)
  obtain ⟨χ_x, hχ_x, -, hχ_x1, -, hχ_xs⟩ := hK₁.exists_contDiff_cutoff Metric.isOpen_ball hK₁_Wx
  obtain ⟨χ_u, hχ_u, -, hχ_u1, -, hχ_us⟩ := hK_u.exists_contDiff_cutoff Metric.isOpen_ball hK_u_Wu
  let χ_prod : E × E → ℝ := fun p ↦ χ_x p.1 * χ_u p.2
  have hχ_prod_supp : tsupport χ_prod ⊆ W_x ×ˢ W_u := by
    refine (closure_minimal ?_
      ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans (Set.prod_mono hχ_xs hχ_us)
    exact fun _ hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  let Q : E × E → ℂ := fun p ↦ χ_prod p • (P_sym p)⁻¹
  have hQ : ContDiff ℝ ∞ Q :=
    ((hP_smooth.mono (Set.prod_mono (hWx_U₀.trans hU₀_Ω) (subset_univ _))).inv
      fun _ hp ↦ (hWxWu_sub hp).2).contDiff_smul_of_tsupport_subset
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ((hχ_x.comp contDiff_fst).mul (hχ_u.comp contDiff_snd)).contDiffOn hχ_prod_supp
  have hQ_inv (x : E) (hx : x ∈ K₁) (u : E) (hu : u ∈ K_u) :
      varDiffPrincipalSymbol m s v c x u * Q (x, u) = 1 := by
    have hp_ne : varDiffPrincipalSymbol m s v c x u ≠ 0 :=
      (@hWxWu_sub (x, u) ⟨hK₁_Wx hx, hK_u_Wu hu⟩).2
    dsimp only [Q, χ_prod, P_sym]
    rw [interior_subset (hχ_x1 hx), interior_subset (hχ_u1 hu), one_mul, one_smul]
    exact mul_inv_cancel₀ hp_ne
  obtain ⟨χ₀_R, hχ₀_R, -, hχ₀_R1, hχ₀_Rc, hχ₀_Rs⟩ :=
    hK₁.exists_contDiff_cutoff hU₀_open (hK₁_Wx.trans hWx_U₀)
  let χ₀ : 𝓓(Ω, ℂ) :=
    ⟨fun x ↦ (χ₀_R x : ℂ), ofRealCLM.contDiff.comp hχ₀_R, hχ₀_Rc.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero χ₀_R).trans (hχ₀_Rs.trans hU₀_Ω)⟩
  have hχ₀_one : EqOn χ₀ 1 K₁ := fun x hx ↦ by
    change (χ₀_R x : ℂ) = 1; rw [interior_subset (hχ₀_R1 hx), ofReal_one]
  have hχ₀_U : tsupport χ₀ ⊆ U_nhds :=
    (tsupport_comp_subset Complex.ofReal_zero χ₀_R).trans (hχ₀_Rs.trans hU₀_nhds)
  classical
  let ctil : ι → E → ℂ := fun i x ↦ if i ∈ s then χ₀_R x • c i x else 0
  have hctil (i : ι) : ContDiff ℝ ∞ (ctil i) := by
    by_cases hi : i ∈ s
    · simpa only [ctil, hi, ↓reduceIte] using
        (hc i hi).contDiff_smul_of_tsupport_subset Ω.isOpen hχ₀_R.contDiffOn (hχ₀_Rs.trans hU₀_Ω)
    · simpa only [ctil, hi, ↓reduceIte] using contDiff_const
  have hctil_eq (i : ι) (hi : i ∈ s) (x : E) (hx : x ∈ K₁) : ctil i x = c i x := by
    dsimp only [ctil]; simp only [hi, ↓reduceIte]
    rw [show χ₀_R x = 1 from interior_subset (hχ₀_R1 hx), one_smul]
  let Γ₁ : Set E := ({0}ᶜ : Set E) ∩ (fun η : E ↦ ‖η‖⁻¹ • η) ⁻¹' Metric.ball u₀ r
  have hΓ₁_open : IsOpen Γ₁ :=
    ((continuous_norm.continuousOn.inv₀ fun _ (h : _ ∈ ({0}ᶜ : Set E)) ↦
      norm_ne_zero_iff.2 h).smul continuousOn_id).isOpen_inter_preimage
      isClosed_singleton.isOpen_compl Metric.isOpen_ball
  have hΓ₁_cone (t : ℝ) (ht : 0 < t) (η : E) (hη : η ∈ Γ₁) : t • η ∈ Γ₁ := by
    refine ⟨smul_ne_zero ht.ne' hη.1, ?_⟩
    have hunit : ‖t • η‖⁻¹ • (t • η) = ‖η‖⁻¹ • η := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]; congr 1; field_simp [ht.ne']
    simpa only [mem_preimage, hunit] using hη.2
  have hΓ₁_sub_Γ₀ : Γ₁ ⊆ Γ₀ := fun η hη ↦ by
    have hpos : 0 < ‖η‖ := norm_pos_iff.2 hη.1
    simpa [smul_smul, mul_inv_cancel₀ hpos.ne'] using
      hΓ₀_cone ‖η‖ hpos (‖η‖⁻¹ • η) (hWu_Γ₀ (hK_u_Wu (ball_subset_closedBall hη.2)))
  obtain ⟨Γ, hΓ_open, hξ₀_Γ, hΓ_cone, c_cone, hc_cone, hΓ_ball₁⟩ :=
    hΓ₁_open.exists_cone_closedBall_subset hΓ₁_cone ⟨hξ₀, Metric.mem_ball_self hr_pos⟩
  have hΓ_sub_Γ₁ : Γ ⊆ Γ₁ := fun η hη ↦ hΓ_ball₁ η hη (mem_closedBall_self (by positivity))
  obtain ⟨M₀, hM₀⟩ := exists_uniform_order_family_localFourier T hK₁ hK₁Ω hK_u
  have hPT_unif {Ψ : E × E → ℂ} (hΨ : IsSmoothCutoffFamily K₁ Ψ) (N : ℕ) :=
    exists_uniform_rapidDecay_family_localFourier (varDiffOp s v hc T) hK₁ hK₁Ω hK_u hχ₀_one
      hc_cone (fun η hη ↦ (hΓ_ball₁ η hη).trans hΓ₁_sub_Γ₀) (hPT_decay χ₀ hχ₀_U) hΨ N
  obtain ⟨φ, hφ_supp, hφx₀⟩ := TestFunction.exists_tsupport_subset_apply_eq (n := ⊤)
    (Metric.ball_mem_nhds x₀ (half_pos hr_pos)) hx₀ (1 : ℂ)
  have hΦ₀ : IsSmoothCutoffFamily K₁ (fun p : E × E ↦ φ p.1) :=
    ⟨φ.contDiff.comp contDiff_fst, fun _ ↦ hφ_supp.trans ball_subset_closedBall⟩
  have hslice_Φ₀ (u : E) : sliceTestFun hK₁ hK₁Ω hΦ₀ u = φ := by ext x; rfl
  refine hT_ns (isMicrolocallySmoothAt_iff.2
    ⟨φ, by simp [hφx₀], Γ, hΓ_open, hξ₀_Γ, hΓ_cone, fun N ↦ ?_⟩)
  obtain ⟨C, _, hC⟩ := bootstrap_varDiffOp_localFourier hc hm hK₁ hK₁Ω
    (fun η hη ↦ (hΓ_sub_Γ₁ hη).1) (fun η hη ↦ ball_subset_closedBall (hΓ_sub_Γ₁ hη).2)
    hctil hctil_eq hQ hQ_inv hPT_unif hM₀ (N + M₀) hΦ₀
  refine ⟨C, fun η hη ↦ ?_⟩
  have hbound := hC η hη; rw [hslice_Φ₀, pow_add, mul_right_comm] at hbound
  exact le_of_mul_le_mul_right hbound (by positivity)

/-- For an elliptic variable-coefficient differential operator `P(x, D)` of formal order `m` on `Ω`,
`WF(P(x, D) T) = WF(T)`. -/
theorem waveFrontSet_varDiffOp_eq {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (hm : ∀ i ∈ s, k i ≤ m) (hell : IsVarDiffEllipticOn m s v c Ω) (T : 𝓓'(Ω, ℂ)) :
    (varDiffOp s v hc T).waveFrontSet = T.waveFrontSet := by
  refine (waveFrontSet_varDiffOp_subset s v hc T).antisymm ?_
  have hsub := waveFrontSet_subset_varDiffOp_union_charSet (v := v) hc hm T
  rwa [hell.varDiffCharSet_eq_empty, union_empty] at hsub

/-- **Microlocal orthogonal bound for directional derivatives.** For every direction `v : E` and
distribution `T : 𝓓'(Ω, ℂ)`, `WF(T) ⊆ WF(∂_{v} T) ∪ (Ω × ((ℝ ∙ v)ᗮ \ {0}))`. -/
theorem waveFrontSet_subset_lineDerivOp_union_orthogonal (v : E) (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet ⊆
      (∂_{v} T).waveFrontSet ∪ ((Ω : Set E) ×ˢ (((ℝ ∙ v)ᗮ : Set E) \ {0})) := by
  let hc : ∀ _ ∈ ({()} : Finset Unit), ContDiffOn ℝ ∞ (fun _ : E ↦ (1 : ℂ)) Ω :=
    fun _ _ ↦ contDiffOn_const
  have hop : varDiffOp (k := fun _ : Unit ↦ 1) {()} (fun _ (_ : Fin 1) ↦ v) hc T = ∂_{v} T := by
    rw [varDiffOp_const, constDiffOp_apply, Finset.sum_singleton, one_smul,
      iteratedLineDerivOp_one]
  have hsub := waveFrontSet_subset_varDiffOp_union_charSet (k := fun _ : Unit ↦ 1) (m := 1)
    (s := {()}) (v := fun _ (_ : Fin 1) ↦ v) hc (fun _ _ ↦ le_rfl) T
  rwa [hop, varDiffCharSet_lineDeriv v Ω] at hsub

variable [MeasurableSpace E] [BorelSpace E]

/-- Variable-coefficient linear partial differential operators are pseudolocal:
`singsupp(P(x, D) T) ⊆ singsupp(T)`. -/
theorem singularSupport_varDiffOp_subset {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (T : 𝓓'(Ω, ℂ)) : (varDiffOp s v hc T).singularSupport ⊆ T.singularSupport := by
  rw [varDiffOp_apply]
  exact (singularSupport_sum_subset s.attach _).trans <| iUnion₂_subset fun i _ ↦
    (singularSupport_smulLeftOnCLM_subset (∂^{v i.val} T) (hc i.val i.property)).trans <|
      inter_subset_right.trans (singularSupport_iteratedLineDerivOp_subset T (v i.val))

/-- **Hypoellipticity of variable-coefficient elliptic differential operators:**
`singsupp(P(x, D) T) = singsupp(T)`. -/
theorem singularSupport_varDiffOp_eq {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ} (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω)
    (hm : ∀ i ∈ s, k i ≤ m) (hell : IsVarDiffEllipticOn m s v c Ω) (T : 𝓓'(Ω, ℂ)) :
    (varDiffOp s v hc T).singularSupport = T.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet, waveFrontSet_varDiffOp_eq hc hm hell T]

/-- If `P(x, D)` is elliptic of order `m` on `Ω` and `P(x, D) T` is represented by a `C^∞`
function `g` on an open subset `U ⊆ Ω`, then `T` is represented by a `C^∞` function `f` on `U`. -/
theorem exists_contDiffOn_apply_eq_integral_of_varDiffOp {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → E → ℂ}
    (hc : ∀ i ∈ s, ContDiffOn ℝ ∞ (c i) Ω) (hm : ∀ i ∈ s, k i ≤ m)
    (hell : IsVarDiffEllipticOn m s v c Ω) {T : 𝓓'(Ω, ℂ)} {U : Set E} (hUo : IsOpen U)
    (hUΩ : U ⊆ Ω) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hrep : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → varDiffOp s v hc T φ = ∫ y, φ y • g y) :
    ∃ f : E → ℂ, ContDiffOn ℝ ∞ f U ∧
      ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y := by
  have hU_sub : U ⊆ (Ω : Set E) \ T.singularSupport := fun x hx ↦ by
    refine ⟨hUΩ hx, ?_⟩
    rw [← singularSupport_varDiffOp_eq hc hm hell T, notMem_singularSupport_iff (hUΩ hx)]
    exact ⟨U, hUo, hx, g, hg, hrep⟩
  obtain ⟨f, hf, hT⟩ := exists_contDiffOn_apply_eq_integral T
  exact ⟨f, hf.mono hU_sub, fun φ hφ ↦ hT φ (hφ.trans hU_sub)⟩
end MainTheorems
end VarDiffRegularity

/-! ### Variable-Coefficient Elliptic and Degenerate Characteristic-Jump Witnesses on `ℝ²` -/

section Witnesses

/-- Order-`2` principal symbol of the variable-coefficient anisotropic elliptic operator
`(1 + x₀²) ∂_{e₀}² + (1 + x₁²) ∂_{e₁}²` on `EuclideanSpace ℝ (Fin 2)`:
`p_2(x, ξ) = -4π² ((1 + x₀²) ξ₀² + (1 + x₁²) ξ₁²)`. -/
theorem varDiffPrincipalSymbol_anisotropicLaplacian (x ξ : EuclideanSpace ℝ (Fin 2)) :
    varDiffPrincipalSymbol (k := fun _ : Fin 2 ↦ 2) 2 Finset.univ
        (fun i (_ : Fin 2) ↦ EuclideanSpace.single i (1 : ℝ))
        (fun i y ↦ ((1 + (y i) ^ 2 : ℝ) : ℂ)) x ξ =
      ((-4 * Real.pi ^ 2 *
        ((1 + (x 0) ^ 2) * (ξ 0) ^ 2 + (1 + (x 1) ^ 2) * (ξ 1) ^ 2) : ℝ) : ℂ) := by
  rw [varDiffPrincipalSymbol_apply,
    show (Finset.univ.filter fun _ : Fin 2 ↦ (2 : ℕ) = 2) = Finset.univ by simp,
    Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- The non-constant variable-coefficient operator `(1 + x₀²) ∂_{e₀}² + (1 + x₁²) ∂_{e₁}²` on
`EuclideanSpace ℝ (Fin 2)` is elliptic of order `2` on `⊤`. -/
theorem isVarDiffEllipticOn_anisotropicLaplacian :
    IsVarDiffEllipticOn (k := fun _ : Fin 2 ↦ 2) 2 Finset.univ
      (fun i (_ : Fin 2) ↦ EuclideanSpace.single i (1 : ℝ))
      (fun i y ↦ ((1 + (y i) ^ 2 : ℝ) : ℂ)) ⊤ := by
  intro x _ ξ hξ
  rw [varDiffPrincipalSymbol_anisotropicLaplacian x ξ, ne_eq, Complex.ofReal_eq_zero]
  have hsq_pos : 0 < (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    exact hξ (by ext j; fin_cases j <;> simp [h0, h1])
  have hdom : (ξ 0) ^ 2 + (ξ 1) ^ 2 ≤
      (1 + (x 0) ^ 2) * (ξ 0) ^ 2 + (1 + (x 1) ^ 2) * (ξ 1) ^ 2 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (ξ 0), sq_nonneg (x 1), sq_nonneg (ξ 1)]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Applying `(1 + x₀²) ∂_{e₀}² + (1 + x₁²) ∂_{e₁}²` to the Dirac point mass `δ_{x₀}` on
`EuclideanSpace ℝ (Fin 2)` preserves its full punctured cotangent fiber `{x₀} ×ˢ {0}ᶜ`. -/
theorem waveFrontSet_anisotropicLaplacian_delta (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (varDiffOp (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) (k := fun _ : Fin 2 ↦ 2)
      Finset.univ (fun i (_ : Fin 2) ↦ EuclideanSpace.single i (1 : ℝ))
      (c := fun i y ↦ ((1 + (y i) ^ 2 : ℝ) : ℂ))
      (fun i _ ↦ by
        change ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ((1 + (y i) ^ 2 : ℝ) : ℂ)) ⊤
        exact (ofRealCLM.contDiff.comp
          (contDiff_const.add ((EuclideanSpace.proj i).contDiff.pow 2))).contDiffOn)
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(⊤, ℝ)))).waveFrontSet = {x₀} ×ˢ {0}ᶜ := by
  rw [waveFrontSet_varDiffOp_eq _ (fun _ _ ↦ le_rfl) isVarDiffEllipticOn_anisotropicLaplacian,
    waveFrontSet_delta trivial]

/-- Exact characteristic set of the degenerate variable-coefficient operator `x₀ ∂_{e₀}` on
`EuclideanSpace ℝ (Fin 2)`: `Char_1(x₀ ∂_{e₀}, ℝ²) = {(x, ξ) | ξ ≠ 0 ∧ (x₀ = 0 ∨ ξ₀ = 0)}`,
whose fiber jumps from the punctured line `ξ₀ = 0` for `x₀ ≠ 0` to all of `{0}ᶜ` along `x₀ = 0`. -/
theorem varDiffCharSet_mulCoord_lineDeriv_e0 :
    varDiffCharSet (k := fun _ : Unit ↦ 1) 1 {()}
        (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ (x 0 : ℂ)) ⊤ =
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        p.2 ≠ 0 ∧ (p.1 0 = 0 ∨ p.2 0 = 0)} := by
  ext ⟨x, ξ⟩
  rw [mem_varDiffCharSet_iff, varDiffPrincipalSymbol_apply,
    show (({()} : Finset Unit).filter fun _ : Unit ↦ (1 : ℕ) = 1) = {()} by simp,
    Finset.sum_singleton, Fin.prod_univ_one]
  simp [EuclideanSpace.inner_single_left, Real.pi_ne_zero, Complex.I_ne_zero]

/-- Along the degeneracy line `x₀ = 0`, the covector `e₀` lies in `Char_1(x₀ ∂_{e₀}, ℝ²)`. -/
theorem mem_varDiffCharSet_mulCoord_lineDeriv_e0_zero :
    ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      varDiffCharSet (k := fun _ : Unit ↦ 1) 1 {()}
        (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ (x 0 : ℂ)) ⊤ := by
  rw [varDiffCharSet_mulCoord_lineDeriv_e0]
  refine ⟨fun h0 ↦ ?_, Or.inl (by simp)⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at this

/-- Away from `x₀ = 0`, the covector `e₀` does not lie in `Char_1(x₀ ∂_{e₀}, ℝ²)`. -/
theorem notMem_varDiffCharSet_mulCoord_lineDeriv_e0_single :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∉
      varDiffCharSet (k := fun _ : Unit ↦ 1) 1 {()}
        (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ (x 0 : ℂ)) ⊤ := by
  rw [varDiffCharSet_mulCoord_lineDeriv_e0]; simp

/-- Consequently, the degenerate operator `x₀ ∂_{e₀}` is not elliptic of order `1` on `ℝ²`. -/
theorem not_isVarDiffEllipticOn_mulCoord_lineDeriv_e0 :
    ¬IsVarDiffEllipticOn (k := fun _ : Unit ↦ 1) 1 {()}
      (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ (x 0 : ℂ)) ⊤ := fun hell ↦ by
  have hmem := mem_varDiffCharSet_mulCoord_lineDeriv_e0_zero
  rw [hell.varDiffCharSet_eq_empty] at hmem; exact notMem_empty _ hmem

end Witnesses

end PaperLib.Distribution
