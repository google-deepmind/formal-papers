module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Data.EReal.Operations

/-!
# The Fenchel–Young Gap, Polarization $\Gamma_0$ Calculus, and Quadratic–Polyhedral Conjugates

Variational analysis of the Fenchel–Young gap, extended-real indicator-sum cost objectives,
polarization identities and $\Gamma_0$ calculus on Hilbert product spaces `WithLp 2 (H₁ × H₂)`,
and explicit Legendre–Fenchel conjugate and affine-hull KKT duality for convex quadratic programs
subject to mixed linear inequality and equality constraints:

1. **Fenchel–Young gap & optimality equivalence**: `fenchelYoungGap`, nonnegativity and
   finiteness (`fenchelYoungGap_ne_bot`, `fenchelYoungGap_nonneg`,
   `fenchelYoungGap_eq_top_of_eq_top`), subdifferential and conjugate equality characterizations
   (`fenchelYoungGap_eq_zero_iff_add_fenchelConjugate_eq`,
   `fenchelYoungGap_eq_zero_iff_mem_subdifferential`), variational optimality equivalences
   (`fenchelYoungConjugate_neg_eq_neg_iInf`, `isMinOn_add_pairing_iff_neg_mem_subdifferential`,
   `isMinOn_add_pairing_iff_fenchelYoungGap_eq_zero`, `tfae_isMinOn_add_pairing`), and the
   indicator-sum bridge (`extendedIndicatorCost`, `isMinOn_extendedIndicatorCost_add_pairing_iff`,
   `inGamma0_coe_of_convexOn`, `inGamma0_coe_of_convexOn_finiteDimensional`,
   `inGamma0_extendedIndicatorCost`).
2. **Polarization, product & affine pullback $\Gamma_0$ calculus**: `inner_eq_quarter_norm_sq_sub`,
   `fenchelYoungGap_innerₗ_neg_eq_sub`, `InGamma0.comp_neg`, `InGamma0.comp_affine`,
   `inGamma0_fst_add_snd_prodL2`, `inGamma0_quarter_norm_sq_add_prodL2`, and the exact product
   gradient `hasGradientAt_quarter_norm_sq_sub_prodL2`.
3. **Quadratic–polyhedral conjugate & affine-hull KKT theory**: `IsQPAffineFeasible`,
   `qpAffineFeasibleSet`, `qpAffineInequalityMatrix`, `qpAffineInequalityRhs`,
   `isQPAffineFeasible_iff_isQPFeasible`, `isConvexPolyhedron_qpAffineFeasibleSet`,
   `isClosed_qpAffineFeasibleSet`, `convex_qpAffineFeasibleSet`, `qpExtendedObj`,
   `inGamma0_qpExtendedObj`, `eq_of_isMinOn_qpObj_of_posDef_direction`, `IsQPAffineKKT`,
   `isQPPrimalOpt_iff_exists_isQPAffineKKT`, `qpConjugateDualObj`, `le_qpConjugateDualObj`,
   `fenchelConjugate_qpExtendedObj_eq_attained`, and `convexOn_qpConjugateDualObj`.
4. **Concrete `Fin 2` witnesses**: coupled strictly convex mixed-constraint positive witness
   (`exists_qpExtendedObj_fenchelYoungGap_zero_witness_fin2`) and feasible non-optimal /
   infeasible negative witness (`exists_qpExtendedObj_fenchelYoungGap_pos_and_top_witness_fin2`).

## Main declarations

- `VariationalAnalysis.fenchelYoungGap`, `VariationalAnalysis.fenchelYoungGap_nonneg`,
  `VariationalAnalysis.fenchelYoungGap_eq_zero_iff_mem_subdifferential`,
  `VariationalAnalysis.tfae_isMinOn_add_pairing`,
  `VariationalAnalysis.extendedIndicatorCost`,
  `VariationalAnalysis.inGamma0_extendedIndicatorCost`.
- `VariationalAnalysis.inner_eq_quarter_norm_sq_sub`,
  `VariationalAnalysis.fenchelYoungGap_innerₗ_neg_eq_sub`, `VariationalAnalysis.InGamma0.comp_neg`,
  `VariationalAnalysis.InGamma0.comp_affine`, `VariationalAnalysis.inGamma0_fst_add_snd_prodL2`,
  `VariationalAnalysis.inGamma0_quarter_norm_sq_add_prodL2`,
  `VariationalAnalysis.hasGradientAt_quarter_norm_sq_sub_prodL2`.
- `VariationalAnalysis.IsQPAffineFeasible`, `VariationalAnalysis.qpAffineFeasibleSet`,
  `VariationalAnalysis.qpExtendedObj`, `VariationalAnalysis.inGamma0_qpExtendedObj`,
  `VariationalAnalysis.eq_of_isMinOn_qpObj_of_posDef_direction`,
  `VariationalAnalysis.IsQPAffineKKT`,
  `VariationalAnalysis.isQPPrimalOpt_iff_exists_isQPAffineKKT`,
  `VariationalAnalysis.qpConjugateDualObj`, `VariationalAnalysis.le_qpConjugateDualObj`,
  `VariationalAnalysis.fenchelConjugate_qpExtendedObj_eq_attained`,
  `VariationalAnalysis.convexOn_qpConjugateDualObj`.
- `VariationalAnalysis.exists_qpExtendedObj_fenchelYoungGap_zero_witness_fin2`,
  `VariationalAnalysis.exists_qpExtendedObj_fenchelYoungGap_pos_and_top_witness_fin2`.

## References

* Reza Rahimi Baghbadorani, Ali Nikseresht, Jehum Cho, Yashar Ghiassi-Farrokhfal, *Dynamic
  Congestion Pricing in Distribution Networks via a Convex-Analytic Bilevel Reformulation*,
  arXiv:2607.03359 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Set Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped BigOperators ComplexOrder InnerProductSpace

namespace VariationalAnalysis

/-! ### Private `EReal` and matrix helpers -/

private lemma ereal_sub_coe_ne_bot {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    a - (r : EReal) ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | top => simp
  | coe s => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _

private lemma ereal_sub_coe_nonneg_iff {a : EReal} {r : ℝ} :
    0 ≤ a - (r : EReal) ↔ (r : EReal) ≤ a := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, sub_nonneg]

private lemma ereal_neg_iInf {α : Sort*} (g : α → EReal) :
    -(⨅ z, g z) = ⨆ z, -(g z) := by
  refine le_antisymm ?_ (iSup_le fun z ↦ EReal.neg_le_neg_iff.mpr (iInf_le g z))
  rw [EReal.neg_le]
  exact le_iInf fun z ↦ EReal.neg_le.mp (le_iSup (fun w ↦ -(g w)) z)

private lemma ereal_neg_add_coe (a : EReal) (r : ℝ) :
    -(a + (r : EReal)) = ((-r : ℝ) : EReal) - a := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma ereal_sub_sub_coe_eq_add_sub (a : EReal) (r s : ℝ) :
    a - ((s - r : ℝ) : EReal) = (a + (r : EReal)) - (s : EReal) := by
  induction a with
  | bot => simp
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.top_sub_coe]
  | coe t => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isSymm_of_posSemidef {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hQ.isHermitian.eq i) j

private lemma dotProduct_mulVec_comm_of_isSymm {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (u v : ι → ℝ) : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  calc u ⬝ᵥ (Q *ᵥ v) = (u ᵥ* Q) ⬝ᵥ v := dotProduct_mulVec u Q v
    _ = (Qᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = (Q *ᵥ u) ⬝ᵥ v := by rw [hQ.eq]
    _ = v ⬝ᵥ (Q *ᵥ u) := dotProduct_comm _ _

/-! ### Fenchel–Young gap, optimality equivalences, and indicator-sum bridge -/

section FenchelYoungGap

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The Fenchel–Young gap $G_B(\varphi; x, y) := \varphi(x) + \varphi^\star(y) - B(x, y)$
measuring the slack in the Fenchel–Young inequality over a real dual pair `(E, F, B)`. -/
noncomputable def fenchelYoungGap (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E) (y : F) :
    EReal :=
  φ x + fenchelConjugate B φ y - (B x y : EReal)

/-- Definitional unfolding of `VariationalAnalysis.fenchelYoungGap`. -/
theorem fenchelYoungGap_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E) (y : F) :
    fenchelYoungGap B φ x y = φ x + fenchelConjugate B φ y - (B x y : EReal) := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.fenchelYoungGap`. -/
@[grind =] theorem fenchelYoungGap_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E)
    (y : F) : fenchelYoungGap B φ x y = φ x + fenchelConjugate B φ y - (B x y : EReal) := rfl

/-- For a proper potential $\varphi$, the Fenchel–Young gap never takes the value $-\infty$. -/
theorem fenchelYoungGap_ne_bot (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) (x : E) (y : F) : fenchelYoungGap B φ x y ≠ ⊥ := by
  rw [fenchelYoungGap_apply]
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  exact ereal_sub_coe_ne_bot
    (EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot x, TauCeti.fenchelConjugate_ne_bot B hz₀ y⟩) (B x y)

/-- **Fenchel–Young gap nonnegativity**: for every proper potential $\varphi$,
$0 \le \varphi(x) + \varphi^\star(y) - B(x, y)$. -/
theorem fenchelYoungGap_nonneg (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) (x : E) (y : F) : 0 ≤ fenchelYoungGap B φ x y := by
  rw [fenchelYoungGap_apply, ereal_sub_coe_nonneg_iff]
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  exact TauCeti.le_add_fenchelConjugate B (hφ.ne_bot x)
    (TauCeti.fenchelConjugate_ne_bot B hz₀ y)

/-- Whenever $\varphi$ is proper and $\varphi(x) = +\infty$, the Fenchel–Young gap at $(x, y)$
equals $+\infty$. -/
theorem fenchelYoungGap_eq_top_of_eq_top (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) {x : E} (hx : φ x = ⊤) (y : F) :
    fenchelYoungGap B φ x y = ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  rw [fenchelYoungGap_apply, hx, EReal.top_add_of_ne_bot (TauCeti.fenchelConjugate_ne_bot B hz₀ y),
    EReal.top_sub_coe]

/-- Vanishing of the Fenchel–Young gap characterizes equality in the Fenchel–Young inequality:
$\varphi(x) + \varphi^\star(y) - B(x, y) = 0 \iff \varphi(x) + \varphi^\star(y) = B(x, y)$. -/
theorem fenchelYoungGap_eq_zero_iff_add_fenchelConjugate_eq (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (φ : E → EReal) (x : E) (y : F) :
    fenchelYoungGap B φ x y = 0 ↔ φ x + fenchelConjugate B φ y = (B x y : EReal) := by
  rw [fenchelYoungGap_apply, EReal.sub_coe_eq_iff_eq_add_coe, zero_add]

end FenchelYoungGap

section FenchelYoungOptimality

/-- Vanishing of the Fenchel–Young gap characterizes subgradient membership:
$\varphi(x) + \varphi^\star(y) - B(x, y) = 0 \iff y \in \partial_B \varphi(x)$. -/
theorem fenchelYoungGap_eq_zero_iff_mem_subdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E) (y : F) :
    fenchelYoungGap B φ x y = 0 ↔ y ∈ subdifferential B φ x :=
  (fenchelYoungGap_eq_zero_iff_add_fenchelConjugate_eq B φ x y).trans
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq B).symm

/-- Conjugation at $-y$ equals the negated global infimum of the tilted functional:
$\varphi^\star(-y) = -\inf_{z \in E} \bigl(\varphi(z) + B(z, y)\bigr)$. -/
theorem fenchelYoungConjugate_neg_eq_neg_iInf {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (y : F) :
    fenchelConjugate B φ (-y) = -⨅ z : E, (φ z + (B z y : EReal)) := by
  rw [TauCeti.fenchelConjugate_apply, ereal_neg_iInf]
  refine iSup_congr fun z ↦ ?_
  rw [ereal_neg_add_coe, map_neg, EReal.coe_neg]

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Global minimization of the linearly tilted functional $z \mapsto \varphi(z) + B(z, y)$ at $x$
is equivalent to $-y \in \partial_B \varphi(x)$ whenever $\varphi$ is proper. -/
theorem isMinOn_add_pairing_iff_neg_mem_subdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) (x : E) (y : F) :
    IsMinOn (fun z ↦ φ z + (B z y : EReal)) Set.univ x ↔ -y ∈ subdifferential B φ x := by
  let ψ : E → EReal := fun z ↦ φ z + (B z y : EReal)
  have hψ : IsProperPotential ψ :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot z, EReal.coe_ne_bot _⟩,
      let ⟨z₀, hz₀⟩ := hφ.exists_ne_top; ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩⟩
  rw [← zero_mem_subdifferential_iff_isMinOn B hψ]
  have h := TauCeti.mem_subdifferential_add_affine_iff B (f := φ) (x := x) (y := 0) y 0
  simp only [add_zero, zero_sub] at h
  exact h

/-- Global minimization of $z \mapsto \varphi(z) + B(z, y)$ at $x$ is equivalent to vanishing of
the Fenchel–Young gap at $(x, -y)$ whenever $\varphi$ is proper. -/
theorem isMinOn_add_pairing_iff_fenchelYoungGap_eq_zero (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) (x : E) (y : F) :
    IsMinOn (fun z ↦ φ z + (B z y : EReal)) Set.univ x ↔ fenchelYoungGap B φ x (-y) = 0 :=
  (isMinOn_add_pairing_iff_neg_mem_subdifferential B hφ x y).trans
    (fenchelYoungGap_eq_zero_iff_mem_subdifferential B φ x (-y)).symm

/-- **Three-way Fenchel–Young optimality equivalence** for a proper potential $\varphi$: global
minimization of $\varphi(\cdot) + B(\cdot, y)$ at $x$, $-y \in \partial_B \varphi(x)$, and
vanishing of the Fenchel–Young gap at $(x, -y)$. -/
theorem tfae_isMinOn_add_pairing (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) (x : E) (y : F) :
    List.TFAE [IsMinOn (fun z ↦ φ z + (B z y : EReal)) Set.univ x,
      -y ∈ subdifferential B φ x,
      fenchelYoungGap B φ x (-y) = 0] := by
  refine List.tfae_of_forall (b := -y ∈ subdifferential B φ x) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isMinOn_add_pairing_iff_neg_mem_subdifferential B hφ x y
  · exact Iff.rfl
  · exact fenchelYoungGap_eq_zero_iff_mem_subdifferential B φ x (-y)

end FenchelYoungOptimality

section ExtendedIndicatorCost

variable {E : Type*}

/-- The extended-real cost function $(\psi + \delta_X)(z) := \psi(z) + \delta_X(z)$ equal to
$\psi(z)$ on $X$ and $+\infty$ outside $X$. -/
noncomputable def extendedIndicatorCost (ψ : E → ℝ) (X : Set E) (z : E) : EReal :=
  (ψ z : EReal) + charIndicator X z

/-- Definitional unfolding of `VariationalAnalysis.extendedIndicatorCost`. -/
theorem extendedIndicatorCost_def (ψ : E → ℝ) (X : Set E) (z : E) :
    extendedIndicatorCost ψ X z = (ψ z : EReal) + charIndicator X z := rfl

/-- On $X$, `extendedIndicatorCost ψ X` coincides with the real coercion of $\psi$. -/
@[simp, grind =] theorem extendedIndicatorCost_of_mem {ψ : E → ℝ} {X : Set E} {z : E}
    (hz : z ∈ X) : extendedIndicatorCost ψ X z = (ψ z : EReal) := by
  rw [extendedIndicatorCost_def, charIndicator_of_mem hz, add_zero]

/-- Outside $X$, `extendedIndicatorCost ψ X` takes the value $+\infty$. -/
@[simp, grind =] theorem extendedIndicatorCost_of_notMem {ψ : E → ℝ} {X : Set E} {z : E}
    (hz : z ∉ X) : extendedIndicatorCost ψ X z = ⊤ := by
  rw [extendedIndicatorCost_def, charIndicator_of_notMem hz, EReal.coe_add_top]

/-- `extendedIndicatorCost ψ X` never takes the value $-\infty$. -/
@[simp, grind .] theorem extendedIndicatorCost_ne_bot (ψ : E → ℝ) (X : Set E) (z : E) :
    extendedIndicatorCost ψ X z ≠ ⊥ := by
  rw [extendedIndicatorCost_def]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot (ψ z), charIndicator_ne_bot X z⟩

/-- The effective domain of `extendedIndicatorCost ψ X` equals $X$. -/
@[simp, grind =] theorem extendedIndicatorCost_ne_top_iff {ψ : E → ℝ} {X : Set E} {z : E} :
    extendedIndicatorCost ψ X z ≠ ⊤ ↔ z ∈ X := by
  by_cases hz : z ∈ X
  · simp [hz]
  · simp [hz]

/-- Constrained minimization equivalence for `extendedIndicatorCost ψ X` on a nonempty set $X$:
$x$ minimizes $(\psi + \delta_X)(\cdot) + B(\cdot, y)$ globally iff $x \in X$ and $x$ minimizes
$\psi(\cdot) + B(\cdot, y)$ on $X$. -/
theorem isMinOn_extendedIndicatorCost_add_pairing_iff {F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ψ : E → ℝ) {X : Set E}
    (hX : X.Nonempty) (x : E) (y : F) :
    IsMinOn (fun z ↦ extendedIndicatorCost ψ X z + (B z y : EReal)) Set.univ x ↔
      x ∈ X ∧ IsMinOn (fun z ↦ ψ z + B z y) X x := by
  classical
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hx, hmin⟩ z ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hX
    have hx_top : extendedIndicatorCost ψ X x ≠ ⊤ := by
      have h0 := hmin z₀
      rw [extendedIndicatorCost_of_mem hz₀, ← EReal.coe_add] at h0
      intro hxt
      rw [hxt, EReal.top_add_coe] at h0
      exact EReal.coe_ne_top _ (top_le_iff.1 h0)
    have hx : x ∈ X := extendedIndicatorCost_ne_top_iff.1 hx_top
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hzx := hmin z
    rwa [extendedIndicatorCost_of_mem hx, extendedIndicatorCost_of_mem hz, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hzx
  · by_cases hz : z ∈ X
    · rw [extendedIndicatorCost_of_mem hx, extendedIndicatorCost_of_mem hz, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hmin hz
    · rw [extendedIndicatorCost_of_notMem hz, EReal.top_add_coe]; exact le_top

/-- Every globally convex, continuous real-valued function coerces into
`VariationalAnalysis.InGamma0`. -/
theorem inGamma0_coe_of_convexOn [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] {ψ : E → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hcont : Continuous ψ) : InGamma0 (fun x ↦ (ψ x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases p with ⟨x₁, t₁⟩
  rcases q with ⟨x₂, t₂⟩
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    at hp hq ⊢
  calc ψ (a • x₁ + b • x₂) ≤ a * ψ x₁ + b * ψ x₂ := by
        simpa [smul_eq_mul] using hψ.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    _ ≤ a * t₁ + b * t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- On a finite-dimensional real normed space, every globally convex real-valued function coerces
into `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_coe_of_convexOn_finiteDimensional {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ψ : V → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    InGamma0 (fun x ↦ (ψ x : EReal)) :=
  inGamma0_coe_of_convexOn hψ (continuousOn_univ.1 (hψ.continuousOn isOpen_univ))

/-- An indicator-sum cost `extendedIndicatorCost ψ X` belongs to `InGamma0` whenever $X$ is
nonempty and closed, $\psi$ is convex on $X$, and $\psi$ is continuous on $X$. -/
theorem inGamma0_extendedIndicatorCost [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {ψ : E → ℝ} {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X)
    (hψ_conv : ConvexOn ℝ X ψ) (hψ_cont : ContinuousOn ψ X) :
    InGamma0 (extendedIndicatorCost ψ X) := by
  refine ⟨⟨extendedIndicatorCost_ne_bot ψ X,
      let ⟨x₀, hx₀⟩ := hX_ne; ⟨x₀, extendedIndicatorCost_ne_top_iff.2 hx₀⟩⟩, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top => convert isClosed_univ using 1; ext z; simp
    | bot =>
      convert isClosed_empty using 1
      ext z
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact bot_lt_iff_ne_bot.2 (extendedIndicatorCost_ne_bot ψ X z)
    | coe r =>
      have hpre : (extendedIndicatorCost ψ X ⁻¹' Iic (r : EReal)) = X ∩ ψ ⁻¹' Iic r := by
        ext z
        by_cases hz : z ∈ X
        · simp [hz, EReal.coe_le_coe_iff]
        · simp [hz, EReal.coe_ne_top]
      rw [hpre]
      exact hψ_cont.preimage_isClosed_of_isClosed hX_cl isClosed_Iic
  · intro p hp q hq a b ha hb hab
    rcases p with ⟨x₁, t₁⟩
    rcases q with ⟨x₂, t₂⟩
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
    have hpX : x₁ ∈ X := by
      by_contra hnot
      rw [extendedIndicatorCost_of_notMem hnot, top_le_iff] at hp
      exact EReal.coe_ne_top t₁ hp
    have hqX : x₂ ∈ X := by
      by_contra hnot
      rw [extendedIndicatorCost_of_notMem hnot, top_le_iff] at hq
      exact EReal.coe_ne_top t₂ hq
    rw [extendedIndicatorCost_of_mem hpX, EReal.coe_le_coe_iff] at hp
    rw [extendedIndicatorCost_of_mem hqX, EReal.coe_le_coe_iff] at hq
    rw [extendedIndicatorCost_of_mem (hψ_conv.1 hpX hqX ha hb hab), EReal.coe_le_coe_iff]
    calc ψ (a • x₁ + b • x₂) ≤ a * ψ x₁ + b * ψ x₂ := by
          simpa [smul_eq_mul] using hψ_conv.2 hpX hqX ha hb hab
      _ ≤ a * t₁ + b * t₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

end ExtendedIndicatorCost

/-! ### Polarization, product $\Gamma_0$ calculus, and affine pullbacks -/

section PolarizationAndProdL2

/-- Real inner product polarization identity:
$\langle x, y \rangle = \frac{1}{4}\|x + y\|^2 - \frac{1}{4}\|x - y\|^2$. -/
theorem inner_eq_quarter_norm_sq_sub {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    ⟪x, y⟫_ℝ = (1 / 4 : ℝ) * ‖x + y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

/-- DC polarization splitting of the Fenchel–Young gap at $(x, -y)$ in a real inner product
space:
$G(\varphi; x, -y) = \bigl(\varphi(x) + \varphi^\star(-y) + \frac{1}{4}\|x + y\|^2\bigr) -
\frac{1}{4}\|x - y\|^2$. -/
theorem fenchelYoungGap_innerₗ_neg_eq_sub {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → EReal) (x y : H) :
    fenchelYoungGap (innerₗ H) φ x (-y) =
      (φ x + fenchelConjugate (innerₗ H) φ (-y) + (((1 / 4 : ℝ) * ‖x + y‖ ^ 2 : ℝ) : EReal)) -
        (((1 / 4 : ℝ) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rw [fenchelYoungGap_apply, innerₗ_apply_apply, inner_neg_right,
    inner_eq_quarter_norm_sq_sub x y, neg_sub]
  exact ereal_sub_sub_coe_eq_add_sub _ _ _

/-- Reflection $x \mapsto f(-x)$ preserves $\Gamma_0(E)$. -/
theorem InGamma0.comp_neg {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f : E → EReal} (hf : InGamma0 f) :
    InGamma0 (fun x ↦ f (-x)) := by
  refine ⟨⟨fun x ↦ hf.ne_bot (-x),
      let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ⟨-x₀, by simpa using hx₀⟩⟩,
    hf.lowerSemicontinuous.comp continuous_neg, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases p with ⟨x₁, t₁⟩
  rcases q with ⟨x₂, t₂⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
  have hc := hf.convex_epigraph (x := (-x₁, t₁)) (y := (-x₂, t₂)) hp hq ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show -(a • x₁ + b • x₂) = a • (-x₁) + b • (-x₂) by rw [smul_neg, smul_neg, neg_add]]

/-- Precomposition $x \mapsto f(T x + b)$ with a continuous linear map $T$ and shift $b$
preserves $\Gamma_0$ whenever $b \in \mathrm{dom}\, f - \mathrm{im}\, T$. -/
theorem InGamma0.comp_affine {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] {f : F → EReal}
    (hf : InGamma0 f) (T : E →L[ℝ] F) (b : F) (hdom : ∃ x₀ : E, f (T x₀ + b) ≠ ⊤) :
    InGamma0 (fun x ↦ f (T x + b)) := by
  refine ⟨⟨fun x ↦ hf.ne_bot (T x + b), hdom⟩,
    hf.lowerSemicontinuous.comp (T.continuous.add continuous_const),
    fun p hp q hq a c ha hc hac ↦ ?_⟩
  rcases p with ⟨x₁, t₁⟩
  rcases q with ⟨x₂, t₂⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
  have hlin : T (a • x₁ + c • x₂) + b = a • (T x₁ + b) + c • (T x₂ + b) := by
    calc T (a • x₁ + c • x₂) + b
        = a • T x₁ + c • T x₂ + (a + c) • b := by rw [map_add, map_smul, map_smul, hac, one_smul]
      _ = (a • T x₁ + a • b) + (c • T x₂ + c • b) := by rw [add_smul]; abel
      _ = a • (T x₁ + b) + c • (T x₂ + b) := by rw [smul_add, smul_add]
  have hc := hf.convex_epigraph (x := (T x₁ + b, t₁)) (y := (T x₂ + b, t₂)) hp hq ha hc hac
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [hlin]

/-- Separable sum $(x, y) \mapsto f_1(x) + f_2(y)$ on the $L^2$-product `WithLp 2 (H₁ × H₂)`
belongs to $\Gamma_0$. -/
theorem inGamma0_fst_add_snd_prodL2 {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂] {f₁ : H₁ → EReal}
    {f₂ : H₂ → EReal} (hf₁ : InGamma0 f₁) (hf₂ : InGamma0 f₂) :
    InGamma0 (fun p : WithLp 2 (H₁ × H₂) ↦ f₁ p.fst + f₂ p.snd) := by
  obtain ⟨x₀, hx₀⟩ := hf₁.exists_ne_top
  obtain ⟨y₀, hy₀⟩ := hf₂.exists_ne_top
  have hf₁' : InGamma0 (fun p : WithLp 2 (H₁ × H₂) ↦ f₁ p.fst) := by
    simpa using hf₁.comp_affine (WithLp.fstL 2 ℝ H₁ H₂) 0
      ⟨WithLp.toLp 2 (x₀, 0), by simpa using hx₀⟩
  have hf₂' : InGamma0 (fun p : WithLp 2 (H₁ × H₂) ↦ f₂ p.snd) := by
    simpa using hf₂.comp_affine (WithLp.sndL 2 ℝ H₁ H₂) 0
      ⟨WithLp.toLp 2 (0, y₀), by simpa using hy₀⟩
  exact hf₁'.add_of_exists_ne_top hf₂' ⟨WithLp.toLp 2 (x₀, y₀), hx₀, hy₀⟩

/-- The quadratic sum coupling $(x, y) \mapsto \frac{1}{4}\|x + y\|^2$ on `WithLp 2 (H × H)`
belongs to $\Gamma_0$. -/
theorem inGamma0_quarter_norm_sq_add_prodL2 {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] :
    InGamma0 (fun p : WithLp 2 (H × H) ↦ (((1 / 4 : ℝ) * ‖p.fst + p.snd‖ ^ 2 : ℝ) : EReal)) := by
  have hscaled : InGamma0 (fun z : H ↦ ((1 / 2 : ℝ) : EReal) * halfNormSq z) :=
    inGamma0_halfNormSq.smul_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hpull := hscaled.comp_affine (WithLp.fstL 2 ℝ H H + WithLp.sndL 2 ℝ H H) 0
    ⟨0, by simp [halfNormSq_apply]⟩
  convert hpull using 1
  ext p
  simp only [add_apply, WithLp.fstL_apply, WithLp.sndL_apply, add_zero,
    halfNormSq_apply, ← EReal.coe_mul]
  ring_nf

/-- Exact gradient of $(x, y) \mapsto \frac{1}{4}\|x - y\|^2$ on the Hilbert product
`WithLp 2 (H × H)`. -/
theorem hasGradientAt_quarter_norm_sq_sub_prodL2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (p : WithLp 2 (H × H)) :
    HasGradientAt (fun q : WithLp 2 (H × H) ↦ (1 / 4 : ℝ) * ‖q.fst - q.snd‖ ^ 2)
      (WithLp.toLp 2 ((1 / 2 : ℝ) • (p.fst - p.snd), -(1 / 2 : ℝ) • (p.fst - p.snd))) p := by
  let L : WithLp 2 (H × H) →L[ℝ] H := WithLp.fstL 2 ℝ H H - WithLp.sndL 2 ℝ H H
  have hfd : HasFDerivAt (fun q : WithLp 2 (H × H) ↦ (1 / 4 : ℝ) * ‖q.fst - q.snd‖ ^ 2)
      ((1 / 4 : ℝ) • (2 • (innerSL ℝ (p.fst - p.snd)).comp L)) p :=
    (L.hasFDerivAt.norm_sq).const_mul (1 / 4 : ℝ)
  have hfg : HasFDerivAt (fun q : WithLp 2 (H × H) ↦ (1 / 4 : ℝ) * ‖q.fst - q.snd‖ ^ 2)
      (InnerProductSpace.toDual ℝ (WithLp 2 (H × H))
        (WithLp.toLp 2 ((1 / 2 : ℝ) • (p.fst - p.snd),
          -(1 / 2 : ℝ) • (p.fst - p.snd)))) p := by
    refine hfd.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, real_inner_smul_left,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, sub_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst, WithLp.snd, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, inner_sub_right, L]
    ring
  exact hasGradientAt_iff_hasFDerivAt.mpr hfg

end PolarizationAndProdL2

/-! ### Quadratic–polyhedral conjugates and affine-hull KKT theory -/

section QuadraticPolyhedralDual

section StackDefs

variable {ι κ₁ κ₂ : Type*}

/-- Stacked inequality matrix representing $A z \le b$, $E z \le d$, and $-E z \le -d$. -/
def qpAffineInequalityMatrix (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ) :
    Matrix (κ₁ ⊕ (κ₂ ⊕ κ₂)) ι ℝ :=
  Matrix.of (Sum.elim A (Sum.elim E (-E)))

/-- Definitional unfolding of `VariationalAnalysis.qpAffineInequalityMatrix`. -/
theorem qpAffineInequalityMatrix_def (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ) :
    qpAffineInequalityMatrix A E = Matrix.of (Sum.elim A (Sum.elim E (-E))) := rfl

/-- Entrywise formula for `VariationalAnalysis.qpAffineInequalityMatrix`. -/
@[grind =] theorem qpAffineInequalityMatrix_apply (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ)
    (s : κ₁ ⊕ (κ₂ ⊕ κ₂)) (j : ι) :
    qpAffineInequalityMatrix A E s j = Sum.elim A (Sum.elim E (-E)) s j := rfl

/-- Inequality row evaluation of `VariationalAnalysis.qpAffineInequalityMatrix`. -/
@[simp] theorem qpAffineInequalityMatrix_inl (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ)
    (i : κ₁) (j : ι) : qpAffineInequalityMatrix A E (Sum.inl i) j = A i j := rfl

/-- Positive equality row evaluation of `VariationalAnalysis.qpAffineInequalityMatrix`. -/
@[simp] theorem qpAffineInequalityMatrix_inr_inl (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ)
    (i : κ₂) (j : ι) : qpAffineInequalityMatrix A E (Sum.inr (Sum.inl i)) j = E i j := rfl

/-- Negated equality row evaluation of `VariationalAnalysis.qpAffineInequalityMatrix`. -/
@[simp] theorem qpAffineInequalityMatrix_inr_inr (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ)
    (i : κ₂) (j : ι) : qpAffineInequalityMatrix A E (Sum.inr (Sum.inr i)) j = -E i j := rfl

/-- Stacked inequality right-hand side `(b, d, -d)` matching `qpAffineInequalityMatrix`. -/
def qpAffineInequalityRhs (b : κ₁ → ℝ) (d : κ₂ → ℝ) : κ₁ ⊕ (κ₂ ⊕ κ₂) → ℝ :=
  Sum.elim b (Sum.elim d (-d))

/-- Definitional unfolding of `VariationalAnalysis.qpAffineInequalityRhs`. -/
theorem qpAffineInequalityRhs_def (b : κ₁ → ℝ) (d : κ₂ → ℝ) :
    qpAffineInequalityRhs b d = Sum.elim b (Sum.elim d (-d)) := rfl

/-- Entrywise formula for `VariationalAnalysis.qpAffineInequalityRhs`. -/
@[grind =] theorem qpAffineInequalityRhs_apply (b : κ₁ → ℝ) (d : κ₂ → ℝ)
    (s : κ₁ ⊕ (κ₂ ⊕ κ₂)) : qpAffineInequalityRhs b d s = Sum.elim b (Sum.elim d (-d)) s := rfl

/-- Inequality component of `VariationalAnalysis.qpAffineInequalityRhs`. -/
@[simp] theorem qpAffineInequalityRhs_inl (b : κ₁ → ℝ) (d : κ₂ → ℝ) (i : κ₁) :
    qpAffineInequalityRhs b d (Sum.inl i) = b i := rfl

/-- Positive equality component of `VariationalAnalysis.qpAffineInequalityRhs`. -/
@[simp] theorem qpAffineInequalityRhs_inr_inl (b : κ₁ → ℝ) (d : κ₂ → ℝ) (i : κ₂) :
    qpAffineInequalityRhs b d (Sum.inr (Sum.inl i)) = d i := rfl

/-- Negated equality component of `VariationalAnalysis.qpAffineInequalityRhs`. -/
@[simp] theorem qpAffineInequalityRhs_inr_inr (b : κ₁ → ℝ) (d : κ₂ → ℝ) (i : κ₂) :
    qpAffineInequalityRhs b d (Sum.inr (Sum.inr i)) = -d i := rfl

end StackDefs

section FeasibleAndExtended

variable {ι κ₁ κ₂ : Type*} [Fintype ι]

/-- Feasibility for a quadratic program with mixed linear inequality constraints $A z \le b$ and
linear equality constraints $E z = d$. -/
def IsQPAffineFeasible (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ)
    (z : ι → ℝ) : Prop :=
  (∀ i, (A *ᵥ z) i ≤ b i) ∧ E *ᵥ z = d

/-- Definitional unfolding of `VariationalAnalysis.IsQPAffineFeasible`. -/
theorem isQPAffineFeasible_def (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ)
    (z : ι → ℝ) :
    IsQPAffineFeasible A b E d z = ((∀ i, (A *ᵥ z) i ≤ b i) ∧ E *ᵥ z = d) := rfl

/-- Logical equivalence characterizing `VariationalAnalysis.IsQPAffineFeasible`. -/
@[simp, grind =] theorem isQPAffineFeasible_iff {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ}
    {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {z : ι → ℝ} :
    IsQPAffineFeasible A b E d z ↔ (∀ i, (A *ᵥ z) i ≤ b i) ∧ E *ᵥ z = d := Iff.rfl

/-- Inequality feasibility projection from `VariationalAnalysis.IsQPAffineFeasible`. -/
theorem IsQPAffineFeasible.ineq {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ}
    {z : ι → ℝ} (hz : IsQPAffineFeasible A b E d z) (i : κ₁) : (A *ᵥ z) i ≤ b i := hz.1 i

/-- Equality feasibility projection from `VariationalAnalysis.IsQPAffineFeasible`. -/
theorem IsQPAffineFeasible.eq {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ}
    {z : ι → ℝ} (hz : IsQPAffineFeasible A b E d z) : E *ᵥ z = d := hz.2

/-- The mixed inequality–equality polyhedron $\{z \in \mathbb{R}^\iota \mid A z \le b,\ E z = d\}$
in `EuclideanSpace ℝ ι`. -/
def qpAffineFeasibleSet (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {z | IsQPAffineFeasible A b E d z.ofLp}

/-- Definitional unfolding of `VariationalAnalysis.qpAffineFeasibleSet`. -/
theorem qpAffineFeasibleSet_def (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ)
    (d : κ₂ → ℝ) : qpAffineFeasibleSet A b E d = {z | IsQPAffineFeasible A b E d z.ofLp} := rfl

/-- Membership characterization for `VariationalAnalysis.qpAffineFeasibleSet`. -/
@[simp, grind =] theorem mem_qpAffineFeasibleSet_iff {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ}
    {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {z : EuclideanSpace ℝ ι} :
    z ∈ qpAffineFeasibleSet A b E d ↔ IsQPAffineFeasible A b E d z.ofLp := Iff.rfl

/-- Equivalence between mixed inequality–equality feasibility `IsQPAffineFeasible` and pure
inequality feasibility `Optimization.IsQPFeasible` for the stacked matrix system. -/
theorem isQPAffineFeasible_iff_isQPFeasible (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (z : ι → ℝ) :
    IsQPAffineFeasible A b E d z ↔
      Optimization.IsQPFeasible (qpAffineInequalityMatrix A E) (qpAffineInequalityRhs b d) z := by
  rw [isQPAffineFeasible_iff, Optimization.isQPFeasible_iff, Sum.forall, Sum.forall]
  have hmul : ∀ (j : κ₂),
      (qpAffineInequalityMatrix A E *ᵥ z) (Sum.inr (Sum.inl j)) = (E *ᵥ z) j ∧
      (qpAffineInequalityMatrix A E *ᵥ z) (Sum.inr (Sum.inr j)) = -(E *ᵥ z) j := by
    intro j
    refine ⟨by simp [mulVec, dotProduct], ?_⟩
    simp [mulVec, dotProduct, Finset.sum_neg_distrib]
  have hinl (i : κ₁) : (qpAffineInequalityMatrix A E *ᵥ z) (Sum.inl i) = (A *ᵥ z) i := by
    simp [mulVec, dotProduct]
  refine ⟨fun ⟨hA, hE⟩ ↦ ⟨fun i ↦ by rw [hinl]; exact hA i,
      fun j ↦ by rw [(hmul j).1, hE]; simp,
      fun j ↦ by rw [(hmul j).2, hE]; simp⟩,
    fun ⟨hA, hE₁, hE₂⟩ ↦ ⟨fun i ↦ by simpa [hinl] using hA i, funext fun j ↦ ?_⟩⟩
  have h1 : (E *ᵥ z) j ≤ d j := by simpa [(hmul j).1] using hE₁ j
  have h2 : d j ≤ (E *ᵥ z) j := by
    have := hE₂ j
    rw [(hmul j).2, qpAffineInequalityRhs_inr_inr, neg_le_neg_iff] at this
    exact this
  exact le_antisymm h1 h2

/-- When `κ₁` and `κ₂` are finite, `qpAffineFeasibleSet A b E d` is a `TauCeti.IsConvexPolyhedron`.
-/
theorem isConvexPolyhedron_qpAffineFeasibleSet [Finite κ₁] [Finite κ₂] (A : Matrix κ₁ ι ℝ)
    (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) :
    TauCeti.IsConvexPolyhedron (qpAffineFeasibleSet A b E d) := by
  let L : EuclideanSpace ℝ ι →ᴬ[ℝ] (ι → ℝ) :=
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.toContinuousAffineMap
  have hpre : qpAffineFeasibleSet A b E d =
      L ⁻¹' Optimization.qpFeasibleSet (qpAffineInequalityMatrix A E)
        (qpAffineInequalityRhs b d) := by
    ext z
    simp only [mem_qpAffineFeasibleSet_iff, isQPAffineFeasible_iff_isQPFeasible, mem_preimage,
      Optimization.mem_qpFeasibleSet_iff]
    rfl
  rw [hpre]
  exact (Optimization.isConvexPolyhedron_qpFeasibleSet _ _).preimage L

/-- The feasible set `qpAffineFeasibleSet A b E d` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_qpAffineFeasibleSet (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ)
    (d : κ₂ → ℝ) : IsClosed (qpAffineFeasibleSet A b E d) := by
  have hpre : qpAffineFeasibleSet A b E d =
      (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) ⁻¹'
        Optimization.qpFeasibleSet (qpAffineInequalityMatrix A E)
          (qpAffineInequalityRhs b d) := by
    ext z
    simp only [mem_qpAffineFeasibleSet_iff, isQPAffineFeasible_iff_isQPFeasible, mem_preimage,
      Optimization.mem_qpFeasibleSet_iff]
  rw [hpre]
  exact (Optimization.isClosed_qpFeasibleSet _ _).preimage
    (EuclideanSpace.equiv ι ℝ).continuous

/-- The feasible set `qpAffineFeasibleSet A b E d` is convex in `EuclideanSpace ℝ ι`. -/
theorem convex_qpAffineFeasibleSet (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ)
    (d : κ₂ → ℝ) : Convex ℝ (qpAffineFeasibleSet A b E d) := by
  have hpre : qpAffineFeasibleSet A b E d =
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹'
        Optimization.qpFeasibleSet (qpAffineInequalityMatrix A E)
          (qpAffineInequalityRhs b d) := by
    ext z
    simp only [mem_qpAffineFeasibleSet_iff, isQPAffineFeasible_iff_isQPFeasible, mem_preimage,
      Optimization.mem_qpFeasibleSet_iff]
    rfl
  rw [hpre]
  exact (Optimization.convex_qpFeasibleSet _ _).linear_preimage _

/-- Extended-real objective $\varphi(z) := q^\top z + \frac{1}{2} z^\top Q z +
\delta_{\mathrm{qpAffineFeasibleSet}}(z)$ on `EuclideanSpace ℝ ι`. -/
noncomputable def qpExtendedObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) : EuclideanSpace ℝ ι → EReal :=
  extendedIndicatorCost (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp)
    (qpAffineFeasibleSet A b E d)

/-- Definitional unfolding of `VariationalAnalysis.qpExtendedObj`. -/
theorem qpExtendedObj_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) :
    qpExtendedObj Q q A b E d =
      extendedIndicatorCost (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp)
        (qpAffineFeasibleSet A b E d) := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.qpExtendedObj`. -/
theorem qpExtendedObj_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (z : EuclideanSpace ℝ ι) :
    qpExtendedObj Q q A b E d z =
      extendedIndicatorCost (fun w : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q w.ofLp)
        (qpAffineFeasibleSet A b E d) z := rfl

/-- On the feasible set, `qpExtendedObj` equals the real coercion of `Optimization.qpObj`. -/
@[simp, grind =] theorem qpExtendedObj_of_mem {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ₁ ι ℝ}
    {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ qpAffineFeasibleSet A b E d) :
    qpExtendedObj Q q A b E d z = (Optimization.qpObj Q q z.ofLp : EReal) :=
  extendedIndicatorCost_of_mem hz

/-- Outside the feasible set, `qpExtendedObj` equals $+\infty$. -/
@[simp, grind =] theorem qpExtendedObj_of_notMem {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ₁ ι ℝ}
    {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∉ qpAffineFeasibleSet A b E d) : qpExtendedObj Q q A b E d z = ⊤ :=
  extendedIndicatorCost_of_notMem hz

/-- `qpExtendedObj` never takes the value $-\infty$. -/
@[simp, grind .] theorem qpExtendedObj_ne_bot (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ)
    (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (z : EuclideanSpace ℝ ι) :
    qpExtendedObj Q q A b E d z ≠ ⊥ :=
  extendedIndicatorCost_ne_bot _ _ z

/-- The effective domain of `qpExtendedObj` equals `qpAffineFeasibleSet A b E d`. -/
@[simp, grind =] theorem qpExtendedObj_ne_top_iff {Q : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {z : EuclideanSpace ℝ ι} :
    qpExtendedObj Q q A b E d z ≠ ⊤ ↔ z ∈ qpAffineFeasibleSet A b E d :=
  extendedIndicatorCost_ne_top_iff

/-- When `Q` is positive semidefinite and the feasible set is nonempty, `qpExtendedObj` belongs
to $\Gamma_0(\mathbb{R}^\iota)$. -/
theorem inGamma0_qpExtendedObj {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (q : ι → ℝ)
    (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ)
    (hne : (qpAffineFeasibleSet A b E d).Nonempty) :
    InGamma0 (qpExtendedObj Q q A b E d) := by
  have hconv : ConvexOn ℝ (qpAffineFeasibleSet A b E d)
      (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp) := by
    refine ⟨convex_qpAffineFeasibleSet A b E d, fun x _ y _ a c ha hc hac ↦ ?_⟩
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using
      (Optimization.convexOn_qpObj_of_posSemidef hQ q).2 (Set.mem_univ x.ofLp)
        (Set.mem_univ y.ofLp) ha hc hac
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp)
      (qpAffineFeasibleSet A b E d) :=
    ((Optimization.continuous_qpObj Q q).comp (EuclideanSpace.equiv ι ℝ).continuous).continuousOn
  rw [qpExtendedObj_def]
  exact inGamma0_extendedIndicatorCost hne (isClosed_qpAffineFeasibleSet A b E d) hconv hcont

/-- Uniqueness of minimizers of `Optimization.qpObj Q g` on a convex set `X` whenever `Q` is
symmetric and strictly positive definite along the direction subspace of `affineSpan ℝ X`. -/
theorem eq_of_isMinOn_qpObj_of_posDef_direction {Q : Matrix ι ι ℝ} {g : ι → ℝ}
    {X : Set (EuclideanSpace ℝ ι)} (hX : Convex ℝ X) (hQ_symm : Q.IsSymm)
    (hQ_dir : ∀ v ∈ (affineSpan ℝ X).direction, v ≠ 0 → 0 < v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp))
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q g z.ofLp) X x₁)
    (hmin₂ : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q g z.ofLp) X x₂) :
    x₁ = x₂ := by
  by_contra hne
  let m : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm : m ∈ X := hX hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hdir : x₁ - x₂ ∈ (affineSpan ℝ X).direction := by
    simpa only [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hx₁) (subset_affineSpan ℝ X hx₂)
  have hpos : 0 < (x₁.ofLp - x₂.ofLp) ⬝ᵥ (Q *ᵥ (x₁.ofLp - x₂.ofLp)) :=
    hQ_dir (x₁ - x₂) hdir (sub_ne_zero.2 hne)
  have hcombo : Optimization.qpObj Q g m.ofLp =
      (1 / 2 : ℝ) * Optimization.qpObj Q g x₁.ofLp +
        (1 / 2 : ℝ) * Optimization.qpObj Q g x₂.ofLp -
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) *
          ((x₁.ofLp - x₂.ofLp) ⬝ᵥ (Q *ᵥ (x₁.ofLp - x₂.ofLp))) := by
    simpa only [m, WithLp.ofLp_add, WithLp.ofLp_smul] using
      Optimization.qpObj_combo_eq hQ_symm g x₁.ofLp x₂.ofLp (by norm_num)
  have hle₁ : Optimization.qpObj Q g x₁.ofLp ≤ Optimization.qpObj Q g x₂.ofLp := hmin₁ hx₂
  have hle₂ : Optimization.qpObj Q g x₂.ofLp ≤ Optimization.qpObj Q g x₁.ofLp := hmin₂ hx₁
  have hlem : Optimization.qpObj Q g x₁.ofLp ≤ Optimization.qpObj Q g m.ofLp := hmin₁ hm
  linarith

end FeasibleAndExtended

private lemma transpose_qpAffineInequalityMatrix_mulVec {ι κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ)
    (μ : κ₁ → ℝ) (ν₁ ν₂ : κ₂ → ℝ) :
    (qpAffineInequalityMatrix A E)ᵀ *ᵥ Sum.elim μ (Sum.elim ν₁ ν₂) =
      Aᵀ *ᵥ μ + Eᵀ *ᵥ (ν₁ - ν₂) := by
  ext k
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, qpAffineInequalityMatrix_inl, qpAffineInequalityMatrix_inr_inl,
    qpAffineInequalityMatrix_inr_inr, neg_mul, Finset.sum_neg_distrib, Pi.add_apply,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← sub_eq_add_neg]

section AffineKKTAndConjugate

variable {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]

/-- First-order Karush–Kuhn–Tucker optimality conditions for a quadratic program with mixed
linear inequality constraints $A x \le b$ and equality constraints $E x = d$. -/
def IsQPAffineKKT (Q : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (x : ι → ℝ) (μ : κ₁ → ℝ) (ν : κ₂ → ℝ) : Prop :=
  IsQPAffineFeasible A b E d x ∧ (∀ i, 0 ≤ μ i) ∧
    (∀ i, μ i * ((A *ᵥ x) i - b i) = 0) ∧ Q *ᵥ x + g + Aᵀ *ᵥ μ + Eᵀ *ᵥ ν = 0

/-- Definitional unfolding of `VariationalAnalysis.IsQPAffineKKT`. -/
theorem isQPAffineKKT_def (Q : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (x : ι → ℝ) (μ : κ₁ → ℝ) (ν : κ₂ → ℝ) :
    IsQPAffineKKT Q g A b E d x μ ν =
      (IsQPAffineFeasible A b E d x ∧ (∀ i, 0 ≤ μ i) ∧
        (∀ i, μ i * ((A *ᵥ x) i - b i) = 0) ∧ Q *ᵥ x + g + Aᵀ *ᵥ μ + Eᵀ *ᵥ ν = 0) := rfl

/-- Logical equivalence characterizing `VariationalAnalysis.IsQPAffineKKT`. -/
@[simp, grind =] theorem isQPAffineKKT_iff {Q : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ₁ ι ℝ}
    {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {x : ι → ℝ} {μ : κ₁ → ℝ} {ν : κ₂ → ℝ} :
    IsQPAffineKKT Q g A b E d x μ ν ↔
      IsQPAffineFeasible A b E d x ∧ (∀ i, 0 ≤ μ i) ∧
        (∀ i, μ i * ((A *ᵥ x) i - b i) = 0) ∧ Q *ᵥ x + g + Aᵀ *ᵥ μ + Eᵀ *ᵥ ν = 0 := Iff.rfl

/-- Primal feasibility projection from `VariationalAnalysis.IsQPAffineKKT`. -/
theorem IsQPAffineKKT.feasible {Q : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ}
    {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {x : ι → ℝ} {μ : κ₁ → ℝ} {ν : κ₂ → ℝ}
    (h : IsQPAffineKKT Q g A b E d x μ ν) : IsQPAffineFeasible A b E d x := h.1

/-- Nonnegativity of inequality multipliers from `VariationalAnalysis.IsQPAffineKKT`. -/
theorem IsQPAffineKKT.ineq_nonneg {Q : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ}
    {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {x : ι → ℝ} {μ : κ₁ → ℝ} {ν : κ₂ → ℝ}
    (h : IsQPAffineKKT Q g A b E d x μ ν) (i : κ₁) : 0 ≤ μ i := h.2.1 i

/-- Complementary slackness projection from `VariationalAnalysis.IsQPAffineKKT`. -/
theorem IsQPAffineKKT.comp_slack {Q : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ}
    {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {x : ι → ℝ} {μ : κ₁ → ℝ} {ν : κ₂ → ℝ}
    (h : IsQPAffineKKT Q g A b E d x μ ν) (i : κ₁) : μ i * ((A *ᵥ x) i - b i) = 0 := h.2.2.1 i

/-- Stationarity equation projection from `VariationalAnalysis.IsQPAffineKKT`. -/
theorem IsQPAffineKKT.stationarity {Q : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ}
    {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {x : ι → ℝ} {μ : κ₁ → ℝ} {ν : κ₂ → ℝ}
    (h : IsQPAffineKKT Q g A b E d x μ ν) : Q *ᵥ x + g + Aᵀ *ᵥ μ + Eᵀ *ᵥ ν = 0 := h.2.2.2

/-- Exact KKT characterization of global primal optimality for convex quadratic programs with
mixed linear inequality and equality constraints (`Q.PosSemidef`). -/
theorem isQPPrimalOpt_iff_exists_isQPAffineKKT {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (g : ι → ℝ)
    (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (x : ι → ℝ) :
    Optimization.IsQPPrimalOpt Q g (qpAffineInequalityMatrix A E) (qpAffineInequalityRhs b d) x ↔
      ∃ (μ : κ₁ → ℝ) (ν : κ₂ → ℝ), IsQPAffineKKT Q g A b E d x μ ν := by
  rw [Optimization.isQPPrimalOpt_iff_exists_isQPKKT hQ g _ _ x]
  constructor
  · rintro ⟨lam, hkkt⟩
    let μ : κ₁ → ℝ := fun i ↦ lam (Sum.inl i)
    let ν₁ : κ₂ → ℝ := fun j ↦ lam (Sum.inr (Sum.inl j))
    let ν₂ : κ₂ → ℝ := fun j ↦ lam (Sum.inr (Sum.inr j))
    have hlam : lam = Sum.elim μ (Sum.elim ν₁ ν₂) := by
      ext s; rcases s with i | (j | j) <;> rfl
    refine ⟨μ, ν₁ - ν₂, (isQPAffineFeasible_iff_isQPFeasible A b E d x).2 hkkt.feasible,
      fun i ↦ hkkt.lam_nonneg (Sum.inl i), fun i ↦ ?_, ?_⟩
    · have hrow : (qpAffineInequalityMatrix A E *ᵥ x) (Sum.inl i) = (A *ᵥ x) i := by
        simp [mulVec, dotProduct]
      have hcs := hkkt.comp_slack (Sum.inl i)
      rw [hrow, qpAffineInequalityRhs_inl] at hcs
      exact hcs
    · have hstat := hkkt.stationarity
      rw [hlam, transpose_qpAffineInequalityMatrix_mulVec] at hstat
      simpa only [add_comm, add_left_comm, add_assoc] using hstat
  · rintro ⟨μ, ν, hkkt⟩
    let ν₁ : κ₂ → ℝ := fun j ↦ max (ν j) 0
    let ν₂ : κ₂ → ℝ := fun j ↦ max (-ν j) 0
    have hν : ν₁ - ν₂ = ν := by
      ext j
      simp only [Pi.sub_apply, ν₁, ν₂]
      cases le_total (ν j) 0 <;> simp [*]
    refine ⟨Sum.elim μ (Sum.elim ν₁ ν₂),
      (isQPAffineFeasible_iff_isQPFeasible A b E d x).1 hkkt.feasible, ?_, ?_, ?_⟩
    · rintro (i | (j | j))
      · exact hkkt.ineq_nonneg i
      · exact le_max_right (ν j) 0
      · exact le_max_right (-ν j) 0
    · rintro (i | (j | j))
      · exact hkkt.comp_slack i
      · have heq : (qpAffineInequalityMatrix A E *ᵥ x) (Sum.inr (Sum.inl j)) = d j := by
          rw [← hkkt.feasible.eq]
          simp [mulVec, dotProduct]
        simp [heq]
      · have heq : (qpAffineInequalityMatrix A E *ᵥ x) (Sum.inr (Sum.inr j)) = -d j := by
          rw [← hkkt.feasible.eq]
          simp [mulVec, dotProduct, Finset.sum_neg_distrib]
        simp [heq]
    · rw [transpose_qpAffineInequalityMatrix_mulVec, hν]
      have hstat := hkkt.stationarity
      simpa only [add_comm, add_left_comm, add_assoc] using hstat

/-- Constrained minimization characterization of `qpAffineFeasibleSet A b E d` via mixed
inequality–equality KKT multipliers. -/
theorem isMinOn_qpObj_qpAffineFeasibleSet_iff_exists_isQPAffineKKT {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (g : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ)
    (d : κ₂ → ℝ) (x : EuclideanSpace ℝ ι) :
    (x ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q g z.ofLp)
          (qpAffineFeasibleSet A b E d) x) ↔
      ∃ (μ : κ₁ → ℝ) (ν : κ₂ → ℝ), IsQPAffineKKT Q g A b E d x.ofLp μ ν := by
  rw [← isQPPrimalOpt_iff_exists_isQPAffineKKT hQ g A b E d x.ofLp,
    Optimization.isQPPrimalOpt_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨(isQPAffineFeasible_iff_isQPFeasible A b E d x.ofLp).1 hx,
      fun w hw ↦ hmin ((isQPAffineFeasible_iff_isQPFeasible A b E d w).2 hw)⟩,
    fun ⟨hx, hmin⟩ ↦ ⟨(isQPAffineFeasible_iff_isQPFeasible A b E d x.ofLp).2 hx,
      fun w hw ↦ hmin w.ofLp ((isQPAffineFeasible_iff_isQPFeasible A b E d w.ofLp).1 hw)⟩⟩

section ConjugateDual

variable [DecidableEq ι]

/-- Dual objective for the Legendre–Fenchel conjugate of a convex quadratic–polyhedral objective:
$\frac{1}{2} v^\top Q^{-1} v + b^\top \mu + d^\top \nu$, where
$v := y - q - A^\top \mu - E^\top \nu$. -/
noncomputable def qpConjugateDualObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ)
    (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (y : ι → ℝ) (μ : κ₁ → ℝ) (ν : κ₂ → ℝ) :
    ℝ :=
  let v : ι → ℝ := y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν
  (1 / 2 : ℝ) * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) + b ⬝ᵥ μ + d ⬝ᵥ ν

/-- Definitional unfolding of `VariationalAnalysis.qpConjugateDualObj`. -/
theorem qpConjugateDualObj_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (y : ι → ℝ) (μ : κ₁ → ℝ) (ν : κ₂ → ℝ) :
    qpConjugateDualObj Q q A b E d y μ ν =
      (1 / 2 : ℝ) * ((y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν) ⬝ᵥ
        (Q⁻¹ *ᵥ (y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν))) + b ⬝ᵥ μ + d ⬝ᵥ ν := rfl

/-- Evaluation formula for `VariationalAnalysis.qpConjugateDualObj`. -/
theorem qpConjugateDualObj_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ)
    (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) (y : ι → ℝ) (μ : κ₁ → ℝ) (ν : κ₂ → ℝ) :
    qpConjugateDualObj Q q A b E d y μ ν =
      (1 / 2 : ℝ) * ((y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν) ⬝ᵥ
        (Q⁻¹ *ᵥ (y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν))) + b ⬝ᵥ μ + d ⬝ᵥ ν := rfl

private lemma qpConjugateDualObj_sub_primal_eq {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ} {z : ι → ℝ}
    (hz : IsQPAffineFeasible A b E d z) (y : ι → ℝ) (μ : κ₁ → ℝ) (ν : κ₂ → ℝ) :
    let v : ι → ℝ := y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν
    let u : ι → ℝ := Q⁻¹ *ᵥ v
    qpConjugateDualObj Q q A b E d y μ ν - (y ⬝ᵥ z - Optimization.qpObj Q q z) =
      (1 / 2 : ℝ) * ((u - z) ⬝ᵥ (Q *ᵥ (u - z))) + μ ⬝ᵥ (b - A *ᵥ z) := by
  intro v u
  have hQinv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit)
  have hQu : Q *ᵥ u = v := by simp only [u, mulVec_mulVec, hQinv, one_mulVec]
  have hQsymm : Q.IsSymm := isSymm_of_posSemidef hQ.posSemidef
  have huv : u ⬝ᵥ (Q *ᵥ u) = v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
    rw [hQu, dotProduct_comm]
  have huz : u ⬝ᵥ (Q *ᵥ z) = v ⬝ᵥ z := by
    rw [dotProduct_mulVec_comm_of_isSymm hQsymm u z, hQu, dotProduct_comm]
  have hzu : z ⬝ᵥ (Q *ᵥ u) = v ⬝ᵥ z := by
    rw [hQu, dotProduct_comm]
  have hquad : (u - z) ⬝ᵥ (Q *ᵥ (u - z)) =
      v ⬝ᵥ (Q⁻¹ *ᵥ v) - 2 * (v ⬝ᵥ z) + z ⬝ᵥ (Q *ᵥ z) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, huv, huz, hzu]; ring
  have hvz : v ⬝ᵥ z = y ⬝ᵥ z - q ⬝ᵥ z - μ ⬝ᵥ (A *ᵥ z) - d ⬝ᵥ ν := by
    simp only [v, sub_dotProduct]
    rw [transpose_mulVec_dotProduct A μ z, transpose_mulVec_dotProduct E ν z, hz.eq,
      dotProduct_comm ν d]
  have hbm : μ ⬝ᵥ (b - A *ᵥ z) = b ⬝ᵥ μ - μ ⬝ᵥ (A *ᵥ z) := by
    rw [dotProduct_sub, dotProduct_comm μ b]
  rw [qpConjugateDualObj_def, Optimization.qpObj_def]
  change (1 / 2 : ℝ) * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) + b ⬝ᵥ μ + d ⬝ᵥ ν -
      (y ⬝ᵥ z - (q ⬝ᵥ z + (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)))) = _
  linarith

/-- **Weak quadratic–polyhedral duality**: for `Q.PosDef`, every feasible point
`z ∈ qpAffineFeasibleSet A b E d`, and every dual pair `(μ, ν)` with `0 ≤ μ`,
$\langle z, y \rangle - q(z) \le \text{qpConjugateDualObj}(y, \mu, \nu)$. -/
theorem le_qpConjugateDualObj {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ}
    {z : EuclideanSpace ℝ ι} (hz : z ∈ qpAffineFeasibleSet A b E d) (y : EuclideanSpace ℝ ι)
    {μ : κ₁ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (ν : κ₂ → ℝ) :
    ⟪z, y⟫_ℝ - Optimization.qpObj Q q z.ofLp ≤
      qpConjugateDualObj Q q A b E d y.ofLp μ ν := by
  have hdiff := qpConjugateDualObj_sub_primal_eq hQ q
    (mem_qpAffineFeasibleSet_iff.1 hz) y.ofLp μ ν
  have hq_nn : 0 ≤ (Q⁻¹ *ᵥ (y.ofLp - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν) - z.ofLp) ⬝ᵥ
      (Q *ᵥ (Q⁻¹ *ᵥ (y.ofLp - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν) - z.ofLp)) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg
      (Q⁻¹ *ᵥ (y.ofLp - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν) - z.ofLp)
  have hslack_nn : 0 ≤ μ ⬝ᵥ (b - A *ᵥ z.ofLp) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i)
      (sub_nonneg.2 ((mem_qpAffineFeasibleSet_iff.1 hz).ineq i))
  rw [euclidean_inner_eq_dotProduct, dotProduct_comm z.ofLp y.ofLp]
  linarith

/-- Weak duality upper bound on the Fenchel conjugate of `qpExtendedObj`. -/
theorem fenchelConjugate_qpExtendedObj_le_qpConjugateDualObj {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ)
    (y : EuclideanSpace ℝ ι) {μ : κ₁ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (ν : κ₂ → ℝ) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (qpExtendedObj Q q A b E d) y ≤
      (qpConjugateDualObj Q q A b E d y.ofLp μ ν : EReal) := by
  refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ ι)) fun z ↦ ?_
  by_cases hz : z ∈ qpAffineFeasibleSet A b E d
  · rw [qpExtendedObj_of_mem hz, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact le_qpConjugateDualObj hQ q hz y hμ ν
  · rw [qpExtendedObj_of_notMem hz, EReal.sub_top]; exact bot_le

/-- **Strong duality and dual attainment for the Fenchel conjugate of `qpExtendedObj`**:
when `Q.PosDef` and the feasible set is nonempty, the conjugate at `y` is attained by a dual
minimizer `(μStar, νStar)` over `{μ | ∀ i, 0 ≤ μ i} ×ˢ Set.univ`. -/
theorem fenchelConjugate_qpExtendedObj_eq_attained {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ}
    (hne : (qpAffineFeasibleSet A b E d).Nonempty) (y : EuclideanSpace ℝ ι) :
    ∃ (μStar : κ₁ → ℝ) (νStar : κ₂ → ℝ),
      (∀ i, 0 ≤ μStar i) ∧
      fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (qpExtendedObj Q q A b E d) y =
        (qpConjugateDualObj Q q A b E d y.ofLp μStar νStar : EReal) ∧
      IsMinOn (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
          qpConjugateDualObj Q q A b E d y.ofLp p.1 p.2)
        ({μ | ∀ i, 0 ≤ μ i} ×ˢ Set.univ) (μStar, νStar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hfeas : ∃ p₀ : ι → ℝ,
      Optimization.IsQPFeasible (qpAffineInequalityMatrix A E)
        (qpAffineInequalityRhs b d) p₀ :=
    ⟨z₀.ofLp, (isQPAffineFeasible_iff_isQPFeasible A b E d z₀.ofLp).1 hz₀⟩
  obtain ⟨xStar, lamStar, hkkt_lam, _⟩ :=
    Optimization.exists_isQPKKT_of_posDef hQ (q - y.ofLp)
      (qpAffineInequalityMatrix A E) (qpAffineInequalityRhs b d) hfeas
  have hopt : Optimization.IsQPPrimalOpt Q (q - y.ofLp)
      (qpAffineInequalityMatrix A E) (qpAffineInequalityRhs b d) xStar :=
    Optimization.isQPPrimalOpt_of_isQPKKT hQ.posSemidef hkkt_lam
  obtain ⟨μStar, νStar, hkkt⟩ :=
    (isQPPrimalOpt_iff_exists_isQPAffineKKT hQ.posSemidef (q - y.ofLp) A b E d xStar).1 hopt
  have hxStar_mem : WithLp.toLp 2 xStar ∈ qpAffineFeasibleSet A b E d := hkkt.feasible
  have hv_eq : y.ofLp - q - Aᵀ *ᵥ μStar - Eᵀ *ᵥ νStar = Q *ᵥ xStar := by
    have hstat := hkkt.stationarity
    ext i
    have hi := congr_fun hstat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hu_eq : Q⁻¹ *ᵥ (y.ofLp - q - Aᵀ *ᵥ μStar - Eᵀ *ᵥ νStar) = xStar := by
    rw [hv_eq, mulVec_mulVec,
      Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit), one_mulVec]
  have hcomp_sum : μStar ⬝ᵥ (b - A *ᵥ xStar) = 0 := by
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hkkt.comp_slack i
    linarith
  have hstrong : y.ofLp ⬝ᵥ xStar - Optimization.qpObj Q q xStar =
      qpConjugateDualObj Q q A b E d y.ofLp μStar νStar := by
    have hdiff := qpConjugateDualObj_sub_primal_eq hQ q hkkt.feasible y.ofLp μStar νStar
    dsimp only at hdiff
    rw [hu_eq, sub_self, mulVec_zero, dotProduct_zero, mul_zero, zero_add, hcomp_sum] at hdiff
    linarith
  have heq_conj : fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (qpExtendedObj Q q A b E d) y =
      (qpConjugateDualObj Q q A b E d y.ofLp μStar νStar : EReal) := by
    refine le_antisymm
      (fenchelConjugate_qpExtendedObj_le_qpConjugateDualObj hQ q A b E d y hkkt.ineq_nonneg νStar)
      ?_
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (qpExtendedObj Q q A b E d) (WithLp.toLp 2 xStar) y
    rwa [qpExtendedObj_of_mem hxStar_mem, innerₗ_apply_apply, euclidean_inner_eq_dotProduct,
      dotProduct_comm, WithLp.ofLp_toLp, ← EReal.coe_sub, hstrong] at hsub
  refine ⟨μStar, νStar, hkkt.ineq_nonneg, heq_conj, fun ⟨μ, ν⟩ ⟨hμ, _⟩ ↦ ?_⟩
  have hweak := le_qpConjugateDualObj hQ q hxStar_mem y hμ ν
  rw [euclidean_inner_eq_dotProduct, dotProduct_comm, WithLp.ofLp_toLp, hstrong] at hweak
  exact hweak

/-- **Joint convexity of the quadratic–polyhedral dual objective** in $(y, \mu, \nu)$ whenever `Q`
is positive semidefinite. -/
theorem convexOn_qpConjugateDualObj {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (q : ι → ℝ)
    (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) :
    ConvexOn ℝ Set.univ (fun p : (ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ) ↦
      qpConjugateDualObj Q q A b E d p.1 p.2.1 p.2.2) := by
  let L : ((ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ)) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun p ↦ p.1 - Aᵀ *ᵥ p.2.1 - Eᵀ *ᵥ p.2.2
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, mulVec_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, RingHom.id_apply]
        module }
  let T : ((ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ)) →ᵃ[ℝ] (ι → ℝ) :=
    L.toAffineMap - AffineMap.const ℝ ((ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ)) q
  let ℓ : ((ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ b ⬝ᵥ p.2.1 + d ⬝ᵥ p.2.2
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hquad : ConvexOn ℝ Set.univ
      (fun p : (ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ) ↦ (1 / 2 : ℝ) * (T p ⬝ᵥ (Q⁻¹ *ᵥ T p))) := by
    have hq0 : ConvexOn ℝ Set.univ (Optimization.qpObj Q⁻¹ 0) :=
      Optimization.convexOn_qpObj_of_posSemidef hQ.inv 0
    have hq_eq : Optimization.qpObj Q⁻¹ (0 : ι → ℝ) =
        fun v : ι → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) := by
      ext v; simp [Optimization.qpObj_def]
    rw [hq_eq] at hq0
    simpa [Function.comp_def] using hq0.comp_affineMap T
  have hlin : ConvexOn ℝ Set.univ ℓ := ℓ.convexOn convex_univ
  have hsum := hquad.add hlin
  convert hsum using 1
  ext ⟨y, μ, ν⟩
  dsimp only [qpConjugateDualObj_def, T, L, ℓ]
  simp only [Pi.add_apply, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    LinearMap.coe_mk, AddHom.coe_mk, AffineMap.coe_const, Function.const_apply]
  have hvec : y - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν - q = y - q - Aᵀ *ᵥ μ - Eᵀ *ᵥ ν := by abel
  rw [hvec]; ring

end ConjugateDual

end AffineKKTAndConjugate

end QuadraticPolyhedralDual

/-! ### Concrete `Fin 2` quadratic–polyhedral Fenchel–Young witnesses -/

section Witnesses

private def coupledQFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def witnessAMatFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0

private def witnessEMatFin12 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

private lemma coupledQFin2_posDef : coupledQFin2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coupledQFin2, Matrix.conjTranspose]
  · have hquad : star x ⬝ᵥ (coupledQFin2 *ᵥ x) =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [coupledQFin2, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Positive `Fin 2` quadratic–polyhedral witness with coupled positive definite Hessian
`[[2, 1], [1, 2]]`, active inequality $x_0 \le 1$, inactive inequality $-x_0 \le 0$, equality
constraint $x_0 + x_1 = 2$, unique primal optimizer $x^* = (1, 1)$ at tilt $y = (1, 0)$, dual
multipliers $\mu^* = (5, 0)$ and $\nu^* = (-1)$, exact conjugate attainment `fenchelConjugate = 6`,
and zero Fenchel–Young gap `fenchelYoungGap = 0`. -/
theorem exists_qpExtendedObj_fenchelYoungGap_zero_witness_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ) (E : Matrix (Fin 1) (Fin 2) ℝ) (d : Fin 1 → ℝ)
      (xStar y : EuclideanSpace ℝ (Fin 2)) (μStar : Fin 2 → ℝ) (νStar : Fin 1 → ℝ),
      Q.PosDef ∧ IsQPAffineKKT Q (q - y.ofLp) A b E d xStar.ofLp μStar νStar ∧
      0 < μStar 0 ∧ μStar 1 = 0 ∧ νStar ≠ 0 ∧
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d) y =
        (qpConjugateDualObj Q q A b E d y.ofLp μStar νStar : EReal) ∧
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d) xStar y = 0 ∧
      y ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d) xStar ∧
      IsMinOn (fun z ↦ qpExtendedObj Q q A b E d z +
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) z (-y) : ℝ) : EReal)) Set.univ xStar := by
  let Q := coupledQFin2
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then -6 else -2
  let A := witnessAMatFin2
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let E := witnessEMatFin12
  let d : Fin 1 → ℝ := fun _ ↦ 2
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 0)
  let μStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 0
  let νStar : Fin 1 → ℝ := fun _ ↦ -1
  have hQ : Q.PosDef := coupledQFin2_posDef
  have hfeas : IsQPAffineFeasible A b E d xStar.ofLp := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [A, witnessAMatFin2, b, xStar, mulVec, dotProduct]
    · ext j; fin_cases j; simp [E, witnessEMatFin12, d, xStar, mulVec, dotProduct]
  have hkkt : IsQPAffineKKT Q (q - y.ofLp) A b E d xStar.ofLp μStar νStar := by
    refine ⟨hfeas, fun i ↦ by fin_cases i <;> norm_num [μStar], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [A, witnessAMatFin2, b, xStar, μStar, mulVec, dotProduct]
    · ext i; fin_cases i <;>
        simp [Q, coupledQFin2, q, y, A, witnessAMatFin2, E, witnessEMatFin12, xStar, μStar,
          νStar, mulVec, dotProduct]; norm_num
  have hν_ne : νStar ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp [νStar] at h
  have hconj_le : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) y ≤
      (qpConjugateDualObj Q q A b E d y.ofLp μStar νStar : EReal) :=
    fenchelConjugate_qpExtendedObj_le_qpConjugateDualObj hQ q A b E d y hkkt.ineq_nonneg νStar
  have hv : y.ofLp - q - Aᵀ *ᵥ μStar - Eᵀ *ᵥ νStar = Q *ᵥ xStar.ofLp := by
    ext i
    have hi := congr_fun hkkt.stationarity i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hu : Q⁻¹ *ᵥ (y.ofLp - q - Aᵀ *ᵥ μStar - Eᵀ *ᵥ νStar) = xStar.ofLp := by
    rw [hv, mulVec_mulVec, Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit),
      one_mulVec]
  have hdual_val : qpConjugateDualObj Q q A b E d y.ofLp μStar νStar = 6 := by
    rw [qpConjugateDualObj_def]; dsimp only
    rw [hu, hv]
    simp only [xStar, b, μStar, d, νStar, dotProduct, mulVec, Q,
      coupledQFin2, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  have hprimal_val : Optimization.qpObj Q q xStar.ofLp = -5 := by
    simp [Optimization.qpObj_def, Q, coupledQFin2, q, xStar, mulVec, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hinner_val : innerₗ (EuclideanSpace ℝ (Fin 2)) xStar y = 1 := by
    rw [innerₗ_apply_apply, euclidean_inner_eq_dotProduct]
    simp [xStar, y, dotProduct]
  have hsub_le : (6 : EReal) ≤
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d) y := by
    have hs := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) xStar y
    rwa [qpExtendedObj_of_mem hfeas, hprimal_val, hinner_val, ← EReal.coe_sub,
      show (1 - (-5 : ℝ) : ℝ) = 6 by norm_num] at hs
  have hconj_eq : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) y =
      (qpConjugateDualObj Q q A b E d y.ofLp μStar νStar : EReal) :=
    le_antisymm hconj_le (hdual_val.symm ▸ hsub_le)
  have hgap : fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) xStar y = 0 := by
    rw [fenchelYoungGap_apply, hconj_eq, hdual_val, qpExtendedObj_of_mem hfeas, hprimal_val,
      hinner_val, ← EReal.coe_add, ← EReal.coe_sub]
    norm_num
  have hsubdiff : y ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) xStar :=
    (fenchelYoungGap_eq_zero_iff_mem_subdifferential _ _ _ _).1 hgap
  have hmin : IsMinOn (fun z ↦ qpExtendedObj Q q A b E d z +
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) z (-y) : ℝ) : EReal)) Set.univ xStar := by
    have hprop := (inGamma0_qpExtendedObj hQ.posSemidef q A b E d ⟨xStar, hfeas⟩).isProperPotential
    rw [isMinOn_add_pairing_iff_neg_mem_subdifferential _ hprop xStar (-y), neg_neg]
    exact hsubdiff
  exact ⟨Q, q, A, b, E, d, xStar, y, μStar, νStar, hQ, hkkt, by simp [μStar], by simp [μStar],
    hν_ne, hconj_eq, hgap, hsubdiff, hmin⟩

/-- Negative `Fin 2` witness on the same coupled quadratic–polyhedral program: a feasible
non-optimal point $x_{\mathrm{feas}} = (0, 2)$ has strictly positive finite Fenchel–Young gap so
$y \notin \partial \varphi(x_{\mathrm{feas}})$, while an infeasible point
$x_{\mathrm{infeas}} = (0, 0)$ yields `fenchelYoungGap = ⊤`. -/
theorem exists_qpExtendedObj_fenchelYoungGap_pos_and_top_witness_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ) (E : Matrix (Fin 1) (Fin 2) ℝ) (d : Fin 1 → ℝ)
      (xFeas xInfeas y : EuclideanSpace ℝ (Fin 2)),
      Q.PosDef ∧ xFeas ∈ qpAffineFeasibleSet A b E d ∧ xInfeas ∉ qpAffineFeasibleSet A b E d ∧
      0 < fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d)
        xFeas y ∧
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d)
        xFeas y ≠ ⊤ ∧
      y ∉ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d) xFeas ∧
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d)
        xInfeas y = ⊤ := by
  let Q := coupledQFin2
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then -6 else -2
  let A := witnessAMatFin2
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let E := witnessEMatFin12
  let d : Fin 1 → ℝ := fun _ ↦ 2
  let xFeas : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 0 else 2)
  let xInfeas : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 0)
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  have hQ : Q.PosDef := coupledQFin2_posDef
  have hfeas_star : xStar ∈ qpAffineFeasibleSet A b E d := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [A, witnessAMatFin2, b, xStar, mulVec, dotProduct]
    · ext j; fin_cases j; simp [E, witnessEMatFin12, d, xStar, mulVec, dotProduct]
  have hfeas : xFeas ∈ qpAffineFeasibleSet A b E d := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [A, witnessAMatFin2, b, xFeas, mulVec, dotProduct]
    · ext j; fin_cases j; simp [E, witnessEMatFin12, d, xFeas, mulVec, dotProduct]
  have hinfeas : xInfeas ∉ qpAffineFeasibleSet A b E d := fun h ↦ by
    have h0 := congr_fun h.eq 0
    simp [E, witnessEMatFin12, d, xInfeas, mulVec, dotProduct] at h0
  have hobj_feas : Optimization.qpObj Q q xFeas.ofLp = 0 := by
    simp [Optimization.qpObj_def, Q, coupledQFin2, q, xFeas, mulVec, dotProduct, Fin.sum_univ_two]
  have hinner_feas : innerₗ (EuclideanSpace ℝ (Fin 2)) xFeas y = 0 := by
    rw [innerₗ_apply_apply, euclidean_inner_eq_dotProduct]
    simp [xFeas, y, dotProduct]
  have hconj_ge : (6 : EReal) ≤
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (qpExtendedObj Q q A b E d) y := by
    have hs := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) xStar y
    have hobj_s : Optimization.qpObj Q q xStar.ofLp = -5 := by
      simp [Optimization.qpObj_def, Q, coupledQFin2, q, xStar, mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
    have hinner_s : innerₗ (EuclideanSpace ℝ (Fin 2)) xStar y = 1 := by
      rw [innerₗ_apply_apply, euclidean_inner_eq_dotProduct]
      simp [xStar, y, dotProduct]
    rwa [qpExtendedObj_of_mem hfeas_star, hobj_s, hinner_s, ← EReal.coe_sub,
      show (1 - (-5 : ℝ) : ℝ) = 6 by norm_num] at hs
  have hconj_le : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) y ≤ (6 : EReal) := by
    let μStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 0
    let νStar : Fin 1 → ℝ := fun _ ↦ -1
    have hle := fenchelConjugate_qpExtendedObj_le_qpConjugateDualObj hQ q A b E d y
      (μ := μStar) (fun i ↦ by fin_cases i <;> norm_num [μStar]) νStar
    have hv : y.ofLp - q - Aᵀ *ᵥ μStar - Eᵀ *ᵥ νStar = Q *ᵥ xStar.ofLp := by
      ext i; fin_cases i <;>
        simp [Q, coupledQFin2, q, y, A, witnessAMatFin2, E, witnessEMatFin12, xStar, μStar,
          νStar, mulVec, dotProduct] <;> norm_num
    have hu : Q⁻¹ *ᵥ (y.ofLp - q - Aᵀ *ᵥ μStar - Eᵀ *ᵥ νStar) = xStar.ofLp := by
      rw [hv, mulVec_mulVec, Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit),
        one_mulVec]
    have hdual : qpConjugateDualObj Q q A b E d y.ofLp μStar νStar = 6 := by
      rw [qpConjugateDualObj_def]; dsimp only
      rw [hu, hv]
      simp only [xStar, b, μStar, d, νStar, dotProduct, mulVec, Q,
        coupledQFin2, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
    rwa [hdual] at hle
  have hconj_eq : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) y = 6 := le_antisymm hconj_le hconj_ge
  have hgap_feas : fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) xFeas y = 6 := by
    rw [fenchelYoungGap_apply, qpExtendedObj_of_mem hfeas, hobj_feas, hinner_feas, hconj_eq]
    norm_num
  have hprop : IsProperPotential (qpExtendedObj Q q A b E d) :=
    (inGamma0_qpExtendedObj hQ.posSemidef q A b E d ⟨xFeas, hfeas⟩).isProperPotential
  have hgap_infeas : fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (qpExtendedObj Q q A b E d) xInfeas y = ⊤ :=
    fenchelYoungGap_eq_top_of_eq_top _ hprop (qpExtendedObj_of_notMem hinfeas) y
  exact ⟨Q, q, A, b, E, d, xFeas, xInfeas, y, hQ, hfeas, hinfeas,
    by rw [hgap_feas]; exact EReal.coe_pos.2 (by norm_num),
    by rw [hgap_feas]; exact EReal.coe_ne_top 6,
    fun hmem ↦ by
      have h0 := (fenchelYoungGap_eq_zero_iff_mem_subdifferential _ _ _ _).2 hmem
      rw [hgap_feas] at h0
      exact EReal.coe_ne_zero.2 (by norm_num) h0,
    hgap_infeas⟩

end Witnesses

end VariationalAnalysis
