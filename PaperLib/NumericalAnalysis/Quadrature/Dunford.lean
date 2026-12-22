module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

/-!
# Rational Dunford Resolvent Quadrature and Hermitian Matrix Error Bounds

Let $a$ be an element of a complex Banach algebra $A$, and let $f$ be holomorphic on an open
neighbourhood $U \subseteq \mathbb{C}$ of $\sigma(a)$. Approximating the Cauchy jump across a
contour pair $(\Gamma_{\mathrm{in}}, \Gamma_{\mathrm{out}})$ by a simple-pole rational function
$r(s) = C_0 + \sum_{k=0}^{n-1} w_k / (s - z_k)$ converts the Dunford functional calculus integral
into the finite shifted-resolvent sum
$Q_n(a; f) = \sum_{k=0}^{n-1} w_k f(z_k)\,(z_k \cdot 1 - a)^{-1}$, with an exact two-contour
remainder weighted by $r(s) + 1$ on $\Gamma_{\mathrm{in}}$ and $r(s)$ on $\Gamma_{\mathrm{out}}$.
For $A \in \mathbb{C}^{d \times d}$, evaluating $Q_n(A; f) b$ reduces to $n$ shifted linear systems
$(z_k I - A) x_k = b$, and for Hermitian matrices with eigenvalues in $[m, M]$ the $\ell^2$-operator
norm of $(z I - A)^{-1}$ is bounded by the reciprocal distance from $z$ to $[m, M]$.

## Main declarations

* `Quadrature.dunfordSimplePoleApprox`: simple-pole rational Dunford resolvent quadrature sum,
  linearity in $f$, `Commute.dunfordSimplePoleApprox_right`, and
  `Quadrature.map_dunfordSimplePoleApprox`.
* `Quadrature.cycleLength`: total multiplicity-weighted arc length of a `TauCeti.Contour.Cycle`.
* `Quadrature.inv_two_pi_I_smul_cycleIntegral_simplePole_eq_sum`,
  `Quadrature.isIn_sub_sdiff_spectrum`, `Quadrature.isNullHomologous_sub_sdiff_spectrum`:
  Banach-valued simple-pole cycle residue identity and two-cycle null-homology in
  $U \setminus \sigma(a)$.
* `Quadrature.holomorphicCalculus_sub_dunfordSimplePoleApprox_eq`,
  `Quadrature.norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le`,
  `Quadrature.norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le_uniform`: exact two-cycle
  error representation and operator-norm bounds for `TauCeti.holomorphicCalculus`.
* `Quadrature.dunfordSimplePoleApprox_mulVec`, `Quadrature.sub_mulVec_resolvent_mulVec`,
  `Quadrature.sub_mulVec_eq_iff_eq_resolvent_mulVec`,
  `Quadrature.dunfordSimplePoleApprox_mulVec_eq_sum_of_sub_mulVec`,
  `Quadrature.norm_euclidean_holomorphicCalculus_sub_dunfordSimplePoleApprox_mulVec_le`: matrix
  shifted linear-system action and Euclidean `PiLp 2` vector error bound.
* `Quadrature.spectrum_subset_image_Icc_of_isHermitian`,
  `Quadrature.mem_resolventSet_of_isHermitian_Icc`,
  `Quadrature.norm_resolvent_le_of_isHermitian_Icc`: Hermitian spectral enclosure and
  $\ell^2$-resolvent bound $\|(z I - A)^{-1}\|_2 \le \delta^{-1}$.
* `Quadrature.witnessMatrix`, `Quadrature.posDef_witnessMatrix`,
  `Quadrature.spectrum_witnessMatrix`, `Quadrature.norm_resolvent_witnessMatrix_neg_one`,
  `Quadrature.dunfordSimplePoleApprox_witnessMatrix_twoPole`,
  `Quadrature.holomorphicCalculus_id_sub_dunfordSimplePoleApprox_witnessMatrix`: concrete
  $2 \times 2$ positive-definite Hermitian matrix witness $\mathrm{diag}(1/8, 1)$.

## References

* Andrew Horning, Lloyd N. Trefethen, *Quadrature formulas from rational approximations*,
  arXiv:2507.14971 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set TauCeti TauCeti.Contour Unitary
open scoped BigOperators ComplexOrder Interval Matrix Real

namespace Quadrature

/-! ### 1. Rational Dunford resolvent quadrature operator -/

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Finite simple-pole rational Dunford resolvent quadrature operator
$\sum_{k=0}^{n-1} (w_k f(z_k)) \cdot (z_k \cdot 1 - a)^{-1}$ approximating $f(a)$ at poles
`poles : Fin n → ℂ` with residues/weights `res : Fin n → ℂ`. -/
def dunfordSimplePoleApprox {n : ℕ} (a : A) (f : ℂ → ℂ) (poles res : Fin n → ℂ) : A :=
  ∑ k : Fin n, (res k * f (poles k)) • resolvent a (poles k)

/-- Explicit sum expansion of `Quadrature.dunfordSimplePoleApprox`. -/
theorem dunfordSimplePoleApprox_def {n : ℕ} (a : A) (f : ℂ → ℂ) (poles res : Fin n → ℂ) :
    dunfordSimplePoleApprox a f poles res =
      ∑ k : Fin n, (res k * f (poles k)) • resolvent a (poles k) := rfl

@[simp, grind =]
theorem dunfordSimplePoleApprox_zero {n : ℕ} (a : A) (poles res : Fin n → ℂ) :
    dunfordSimplePoleApprox a 0 poles res = 0 := by simp [dunfordSimplePoleApprox]

@[simp, grind =]
theorem dunfordSimplePoleApprox_fin_zero (a : A) (f : ℂ → ℂ) (poles res : Fin 0 → ℂ) :
    dunfordSimplePoleApprox a f poles res = 0 := by simp [dunfordSimplePoleApprox]

@[simp, grind =]
theorem dunfordSimplePoleApprox_res_zero {n : ℕ} (a : A) (f : ℂ → ℂ) (poles : Fin n → ℂ) :
    dunfordSimplePoleApprox a f poles 0 = 0 := by simp [dunfordSimplePoleApprox]

@[simp, grind =]
theorem dunfordSimplePoleApprox_fin_one (a : A) (f : ℂ → ℂ) (poles res : Fin 1 → ℂ) :
    dunfordSimplePoleApprox a f poles res = (res 0 * f (poles 0)) • resolvent a (poles 0) := by
  simp [dunfordSimplePoleApprox]

/-- `Quadrature.dunfordSimplePoleApprox` depends on `f` only through its values at `poles`. -/
theorem dunfordSimplePoleApprox_congr {n : ℕ} (a : A) {f g : ℂ → ℂ} {poles res : Fin n → ℂ}
    (hfg : ∀ k : Fin n, f (poles k) = g (poles k)) :
    dunfordSimplePoleApprox a f poles res = dunfordSimplePoleApprox a g poles res :=
  Finset.sum_congr rfl fun k _ ↦ by rw [hfg k]

/-- Additivity of `Quadrature.dunfordSimplePoleApprox` in the scalar function `f`. -/
theorem dunfordSimplePoleApprox_add {n : ℕ} (a : A) (f g : ℂ → ℂ) (poles res : Fin n → ℂ) :
    dunfordSimplePoleApprox a (f + g) poles res =
      dunfordSimplePoleApprox a f poles res + dunfordSimplePoleApprox a g poles res := by
  simp only [dunfordSimplePoleApprox, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

/-- Subtraction linearity of `Quadrature.dunfordSimplePoleApprox` in the scalar function `f`. -/
theorem dunfordSimplePoleApprox_sub {n : ℕ} (a : A) (f g : ℂ → ℂ) (poles res : Fin n → ℂ) :
    dunfordSimplePoleApprox a (f - g) poles res =
      dunfordSimplePoleApprox a f poles res - dunfordSimplePoleApprox a g poles res := by
  simp only [dunfordSimplePoleApprox, Pi.sub_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem dunfordSimplePoleApprox_neg {n : ℕ} (a : A) (f : ℂ → ℂ) (poles res : Fin n → ℂ) :
    dunfordSimplePoleApprox a (-f) poles res = -dunfordSimplePoleApprox a f poles res := by
  simp [dunfordSimplePoleApprox]

/-- Complex scalar homogeneity of `Quadrature.dunfordSimplePoleApprox` in `f`. -/
theorem dunfordSimplePoleApprox_smul {n : ℕ} (a : A) (c : ℂ) (f : ℂ → ℂ)
    (poles res : Fin n → ℂ) :
    dunfordSimplePoleApprox a (c • f) poles res = c • dunfordSimplePoleApprox a f poles res := by
  rw [dunfordSimplePoleApprox, dunfordSimplePoleApprox, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_left_comm]

end Algebra

end Quadrature

/-- Any element `b` commuting with `a` commutes with every simple-pole Dunford resolvent
approximation `Quadrature.dunfordSimplePoleApprox a f poles res`. -/
theorem Commute.dunfordSimplePoleApprox_right {A : Type*} [Ring A] [Algebra ℂ A] {a b : A}
    (hb : Commute b a) {n : ℕ} (f : ℂ → ℂ) (poles res : Fin n → ℂ) :
    Commute b (Quadrature.dunfordSimplePoleApprox a f poles res) := by
  rw [Quadrature.dunfordSimplePoleApprox_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    refine Commute.add_right ?_ ih
    rw [Algebra.smul_def]
    exact (Algebra.commute_algebraMap_right (res k * f (poles k)) b).mul_right
      (hb.resolvent_right (poles k))

namespace Quadrature

section NormedAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Every continuous `ℂ`-linear map distributes through `Quadrature.dunfordSimplePoleApprox`. -/
theorem map_dunfordSimplePoleApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : A →L[ℂ] E) {n : ℕ} (a : A) (f : ℂ → ℂ) (poles res : Fin n → ℂ) :
    L (dunfordSimplePoleApprox a f poles res) =
      ∑ k : Fin n, (res k * f (poles k)) • L (resolvent a (poles k)) := by
  simp [dunfordSimplePoleApprox]

/-- Triangle-inequality norm bound for `Quadrature.dunfordSimplePoleApprox`. -/
theorem norm_dunfordSimplePoleApprox_le {n : ℕ} (a : A) (f : ℂ → ℂ) (poles res : Fin n → ℂ) :
    ‖dunfordSimplePoleApprox a f poles res‖ ≤
      ∑ k : Fin n, ‖res k‖ * ‖f (poles k)‖ * ‖resolvent a (poles k)‖ := by
  rw [dunfordSimplePoleApprox]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_smul, norm_mul, mul_assoc])

end NormedAlgebra

/-! ### 2. Banach-space simple-pole cycle residue identity and two-cycle null-homology -/

/-- Total multiplicity-weighted arc length of a contour cycle `Γ : TauCeti.Contour.Cycle`. -/
def cycleLength (Γ : Cycle) : ℝ :=
  ∑ γ ∈ FreeAddCommGroup.support Γ,
    |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

/-- Explicit support-sum formula for `Quadrature.cycleLength`. -/
theorem cycleLength_def (Γ : Cycle) :
    cycleLength Γ = ∑ γ ∈ FreeAddCommGroup.support Γ,
      |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖ := rfl

@[simp, grind =]
theorem cycleLength_zero : cycleLength (0 : Cycle) = 0 := by simp [cycleLength]

@[simp, grind =]
theorem cycleLength_neg (Γ : Cycle) : cycleLength (-Γ) = cycleLength Γ := by simp [cycleLength]

/-- The total arc length of any contour cycle is nonnegative. -/
theorem cycleLength_nonneg (Γ : Cycle) : 0 ≤ cycleLength Γ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Norm bound for a cycle integral in terms of `Quadrature.cycleLength`. -/
theorem norm_cycleIntegral_le_cycleLength_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {Γ : Cycle} {M : ℝ} (hM : ∀ z ∈ Cycle.trace Γ, ‖f z‖ ≤ M) :
    ‖Cycle.integral f Γ‖ ≤ cycleLength Γ * M :=
  Cycle.norm_integral_le_of_norm_le_const hM

private theorem norm_cycleIntegral_product_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → ℂ} {F : ℂ → E} {Γ : Cycle} {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ, ‖g s‖ ≤ ε) (hM : ∀ s ∈ Cycle.trace Γ, ‖F s‖ ≤ M) :
    ‖Cycle.integral (fun s ↦ g s • F s) Γ‖ ≤ ε * cycleLength Γ * M := by
  by_cases hΓ : Γ = 0
  · subst hΓ; simp
  · refine (norm_cycleIntegral_le_cycleLength_mul (M := ε * M) fun s hs ↦ ?_).trans_eq (by ring)
    rw [norm_smul]
    exact mul_le_mul (hε s hs) (hM s hs) (norm_nonneg _) ((norm_nonneg _).trans (hε s hs))

private theorem continuousOn_finset_sum' {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (S : Finset ι) {f : ι → α → β} {s : Set α}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem cycleIntegral_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset ι) (g : ι → ℂ → E) {Γ : Cycle}
    (hg : ∀ i ∈ S, ContinuousOn (g i) (Cycle.trace Γ)) :
    Cycle.integral (fun s ↦ ∑ i ∈ S, g i s) Γ = ∑ i ∈ S, Cycle.integral (g i) Γ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Cycle.integral_smul (0 : ℂ) (fun _ ↦ (0 : E)) Γ
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Cycle.integral_add (hg i (Finset.mem_insert_self i S))
        (continuousOn_finset_sum' S fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))]

private theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem norm_inv_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

section BanachResidue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Banach-valued simple-pole cycle residue identity (general winding numbers).** Let `F` be
holomorphic on an open set `V` with values in a complex Banach space `E`, let `Γ` be a cycle in `V`
that is null-homologous in `V`, and let `r` agree on `Cycle.trace Γ` with a simple-pole rational
function `C₀ + ∑ k, res k / (s - poles k)` whose poles avoid `Cycle.trace Γ`. Then the contour
integral of `s ↦ r s • F s` over `Γ` equals the winding-weighted sum of residues. -/
theorem cycleIntegral_simplePole_smul_windingNumber {n : ℕ} {V : Set ℂ} (hV : IsOpen V)
    {F : ℂ → E} (hF : DifferentiableOn ℂ F V) {Γ : Cycle} (hΓV : Γ.IsIn V)
    (hnull : Γ.IsNullHomologous V) {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ, r s = C₀ + ∑ k : Fin n, res k / (s - poles k)) :
    Cycle.integral (fun s ↦ r s • F s) Γ =
      ∑ k : Fin n,
        (2 * (Real.pi : ℂ) * Complex.I * Cycle.windingNumber (poles k) Γ * res k) •
          F (poles k) := by
  have hF_cont : ContinuousOn F (Cycle.trace Γ) :=
    hF.continuousOn.mono (Cycle.isIn_iff.mp hΓV)
  have hterm_cont : ∀ k : Fin n,
      ContinuousOn (fun s ↦ res k • ((s - poles k)⁻¹ • F s)) (Cycle.trace Γ) := fun k ↦
    continuousOn_const.smul (((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      sub_ne_zero.mpr fun h : s = poles k ↦ hpoles k (h ▸ hs)).smul hF_cont)
  have hcongr : EqOn (fun s ↦ r s • F s)
      (fun s ↦ C₀ • F s + ∑ k : Fin n, res k • ((s - poles k)⁻¹ • F s)) (Cycle.trace Γ) := by
    intro s hs; dsimp only
    rw [hr s hs, add_smul, Finset.sum_smul]
    exact congrArg (C₀ • F s + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, mul_smul])
  rw [Cycle.integral_congr hcongr,
    Cycle.integral_add (f := fun s ↦ C₀ • F s)
      (g := fun s ↦ ∑ k : Fin n, res k • ((s - poles k)⁻¹ • F s))
      (continuousOn_const.smul hF_cont)
      (continuousOn_finset_sum' Finset.univ fun k _ ↦ hterm_cont k),
    Cycle.integral_smul, Cycle.homologyCauchyTheorem hV hΓV hF hnull, smul_zero, zero_add,
    cycleIntegral_finset_sum Finset.univ _ (fun k _ ↦ hterm_cont k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Cycle.integral_smul,
    Cycle.cauchyIntegralFormula_smul_nullHomologous hV hF hΓV hnull (hpoles k), smul_smul,
    mul_comm (res k)]

/-- **Banach-valued simple-pole cycle residue theorem.** When `Γ` is null-homologous in the open
domain `V` of a holomorphic Banach-valued map `F : ℂ → E` and winds once around every pole `poles k`
of `r(s) = C₀ + ∑ k, res k / (s - poles k)`, the normalized cycle integral
`(2πi)⁻¹ • ∫_Γ r(s) • F(s) ds` equals `∑ k, res k • F (poles k)`. -/
theorem inv_two_pi_I_smul_cycleIntegral_simplePole_eq_sum {n : ℕ} {V : Set ℂ} (hV : IsOpen V)
    {F : ℂ → E} (hF : DifferentiableOn ℂ F V) {Γ : Cycle} (hΓV : Γ.IsIn V)
    (hnull : Γ.IsNullHomologous V) {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ, r s = C₀ + ∑ k : Fin n, res k / (s - poles k)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun s ↦ r s • F s) Γ =
      ∑ k : Fin n, res k • F (poles k) := by
  rw [cycleIntegral_simplePole_smul_windingNumber hV hF hΓV hnull hpoles hr, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hwind k, mul_one, smul_smul, inv_mul_cancel_left₀ two_pi_I_ne_zero]

end BanachResidue

section TwoCyclePunctured

private theorem isIn_sub_sdiff {U K : Set ℂ} {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn (U \ K))
    (h_out : Γ_out.IsIn (U \ K)) : (Γ_out - Γ_in).IsIn (U \ K) := by
  rw [sub_eq_add_neg]; exact h_out.add (Cycle.isIn_neg_iff.mpr h_in)

private theorem isNullHomologous_sub_sdiff {U K : Set ℂ} {Γ_in Γ_out : Cycle}
    (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw : ∀ z ∈ K, Cycle.windingNumber z Γ_in = Cycle.windingNumber z Γ_out) :
    (Γ_out - Γ_in).IsNullHomologous (U \ K) := by
  rw [Cycle.isNullHomologous_iff]; intro z hz; rw [map_sub, sub_eq_zero]
  by_cases hzU : z ∈ U
  · exact (hw z (not_not.mp fun hzK ↦ hz ⟨hzU, hzK⟩)).symm
  · rw [Cycle.isNullHomologous_iff.mp hn_out z hzU, Cycle.isNullHomologous_iff.mp hn_in z hzU]

/-- If `Γ_in` and `Γ_out` lie in `U \ spectrum ℂ a`, then `Γ_out - Γ_in` lies in
`U \ spectrum ℂ a`. -/
theorem isIn_sub_sdiff_spectrum {A : Type*} [Ring A] [Algebra ℂ A] (a : A) {U : Set ℂ}
    {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn (U \ spectrum ℂ a))
    (h_out : Γ_out.IsIn (U \ spectrum ℂ a)) : (Γ_out - Γ_in).IsIn (U \ spectrum ℂ a) :=
  isIn_sub_sdiff h_in h_out

/-- If `Γ_in` and `Γ_out` are null-homologous in `U` and have equal winding numbers around every
point of `spectrum ℂ a`, then `Γ_out - Γ_in` is null-homologous in `U \ spectrum ℂ a`. -/
theorem isNullHomologous_sub_sdiff_spectrum {A : Type*} [Ring A] [Algebra ℂ A] (a : A) {U : Set ℂ}
    {Γ_in Γ_out : Cycle} (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = Cycle.windingNumber z Γ_out) :
    (Γ_out - Γ_in).IsNullHomologous (U \ spectrum ℂ a) :=
  isNullHomologous_sub_sdiff hn_in hn_out hw

end TwoCyclePunctured

/-! ### 3. Holomorphic functional calculus rational jump error identity and norm bounds -/

section HolomorphicCalculusError

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem trace_sub_subset_union (Γ_in Γ_out : Cycle) :
    Cycle.trace (Γ_out - Γ_in) ⊆ Cycle.trace Γ_in ∪ Cycle.trace Γ_out := by
  rw [sub_eq_add_neg]
  exact (Cycle.trace_add_subset Γ_out (-Γ_in)).trans (by rw [Cycle.trace_neg, Set.union_comm])

private theorem continuousOn_simplePole {n : ℕ} {S : Set ℂ} {poles res : Fin n → ℂ}
    (hp : ∀ k : Fin n, poles k ∉ S) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ S, r s = C₀ + ∑ k : Fin n, res k / (s - poles k)) : ContinuousOn r S :=
  (continuousOn_const.add (continuousOn_finset_sum' Finset.univ fun k _ ↦
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs ↦
      sub_ne_zero.mpr fun h : s = poles k ↦ hp k (h ▸ hs))).congr fun s hs ↦ hr s hs

/-- Evaluating the resolvent integrand `(f s * r s) • resolvent a s` over the difference cycle
`Γ_out - Γ_in` recovers `Quadrature.dunfordSimplePoleApprox a f poles res`. -/
theorem dunfordSimplePoleApprox_eq_cycleIntegral_sub (a : A) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn (U \ spectrum ℂ a)) (h_out : Γ_out.IsIn (U \ spectrum ℂ a))
    (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = Cycle.windingNumber z Γ_out)
    {n : ℕ} {poles res : Fin n → ℂ} (hp : ∀ k : Fin n, poles k ∉ Cycle.trace (Γ_out - Γ_in))
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace (Γ_out - Γ_in), r s = C₀ + ∑ k : Fin n, res k / (s - poles k)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun s ↦ (f s * r s) • resolvent a s) (Γ_out - Γ_in) =
      dunfordSimplePoleApprox a f poles res := by
  have hV : IsOpen (U \ spectrum ℂ a) := hU.sdiff (spectrum.isClosed ℂ a)
  have hF : DifferentiableOn ℂ (fun s ↦ f s • resolvent a s) (U \ spectrum ℂ a) :=
    (hf.mono sdiff_subset).smul
      ((spectrum.differentiableOn_resolvent a).mono fun _ hz ↦ spectrum.notMem_iff.mp hz.2)
  have hcongr : EqOn (fun s ↦ (f s * r s) • resolvent a s)
      (fun s ↦ r s • (f s • resolvent a s)) (Cycle.trace (Γ_out - Γ_in)) := fun s _ ↦ by
    dsimp only; rw [mul_comm (f s) (r s), mul_smul]
  rw [Cycle.integral_congr hcongr,
    inv_two_pi_I_smul_cycleIntegral_simplePole_eq_sum hV hF
      (isIn_sub_sdiff_spectrum a h_in h_out)
      (isNullHomologous_sub_sdiff_spectrum a hn_in hn_out hw) hp hwp hr,
    dunfordSimplePoleApprox_def]
  exact Finset.sum_congr rfl fun k _ ↦ (mul_smul (res k) (f (poles k)) _).symm

/-- **Exact two-contour rational jump quadrature error representation for
`TauCeti.holomorphicCalculus`.** For `f` holomorphic on an open neighbourhood `U` of `spectrum ℂ a`,
admissible inner and outer cycles `Γ_in, Γ_out` in `U \ spectrum ℂ a` winding once around
`spectrum ℂ a`, and a simple-pole rational function `r(s) = C₀ + ∑ k, res k / (s - poles k)` whose
poles avoid `Γ_in` and `Γ_out` and satisfy `windingNumber (poles k) (Γ_out - Γ_in) = 1`, the
quadrature error decomposes into an inner contour integral weighted by `r s + 1` minus an outer
contour integral weighted by `r s`. -/
theorem holomorphicCalculus_sub_dunfordSimplePoleApprox_eq (a : A) {U : Set ℂ} (hU : IsOpen U)
    (ha : spectrum ℂ a ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn (U \ spectrum ℂ a)) (h_out : Γ_out.IsIn (U \ spectrum ℂ a))
    (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw_in : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = 1)
    (hw_out : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ} (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ_in ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k)) :
    holomorphicCalculus a (holomorphicGerms.ofFun f ((hf.analyticOnNhd hU).mono ha)) -
        dunfordSimplePoleApprox a f poles res =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (Cycle.integral (fun s ↦ (f s * (r s + 1)) • resolvent a s) Γ_in -
          Cycle.integral (fun s ↦ (f s * r s) • resolvent a s) Γ_out) := by
  have hw_eq : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = Cycle.windingNumber z Γ_out :=
    fun z hz ↦ (hw_in z hz).trans (hw_out z hz).symm
  have hp_sub : ∀ k : Fin n, poles k ∉ Cycle.trace (Γ_out - Γ_in) := fun k hk ↦
    (trace_sub_subset_union Γ_in Γ_out hk).elim (hp_in k) (hp_out k)
  have hr_sub : ∀ s ∈ Cycle.trace (Γ_out - Γ_in), r s = C₀ + ∑ k : Fin n, res k / (s - poles k) :=
    fun s hs ↦ hr s (trace_sub_subset_union Γ_in Γ_out hs)
  rw [holomorphicCalculus_ofFun_eq_integral a hU ha f hf Γ_in h_in hn_in hw_in,
    ← dunfordSimplePoleApprox_eq_cycleIntegral_sub a hU hf h_in h_out hn_in hn_out hw_eq hp_sub
      hwp hr_sub, ← smul_sub]
  congr 1; rw [map_sub, sub_sub_eq_add_sub]; congr 1
  have hf_in : ContinuousOn f (Cycle.trace Γ_in) :=
    hf.continuousOn.mono fun s hs ↦ (Cycle.isIn_iff.mp h_in hs).1
  have hres_in : ContinuousOn (resolvent a) (Cycle.trace Γ_in) :=
    Cycle.continuousOn_resolvent
      (Cycle.isIn_iff.mpr fun s hs ↦ spectrum.notMem_iff.mp (Cycle.isIn_iff.mp h_in hs).2)
  have hr_in : ContinuousOn r (Cycle.trace Γ_in) :=
    continuousOn_simplePole hp_in fun s hs ↦ hr s (Set.mem_union_left _ hs)
  rw [← Cycle.integral_add (f := fun s ↦ f s • resolvent a s)
    (g := fun s ↦ (f s * r s) • resolvent a s) (hf_in.smul hres_in)
    ((hf_in.mul hr_in).smul hres_in)]
  exact Cycle.integral_congr fun s _ ↦ by rw [← add_smul, mul_add, mul_one, add_comm (f s * r s)]

/-- **Quantitative operator-norm error bound for rational Dunford quadrature.** If
`‖r s + 1‖ ≤ ε_in` and `‖f s • resolvent a s‖ ≤ M_in` on `Cycle.trace Γ_in`, and `‖r s‖ ≤ ε_out`
and `‖f s • resolvent a s‖ ≤ M_out` on `Cycle.trace Γ_out`, then the functional calculus
approximation error is bounded by `(2π)⁻¹ * (ε_in * L_in * M_in + ε_out * L_out * M_out)`. -/
theorem norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le (a : A) {U : Set ℂ} (hU : IsOpen U)
    (ha : spectrum ℂ a ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn (U \ spectrum ℂ a)) (h_out : Γ_out.IsIn (U \ spectrum ℂ a))
    (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw_in : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = 1)
    (hw_out : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ} (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ_in ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k))
    {ε_in M_in ε_out M_out : ℝ} (hε_in : ∀ s ∈ Cycle.trace Γ_in, ‖r s + 1‖ ≤ ε_in)
    (hM_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s • resolvent a s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖r s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s • resolvent a s‖ ≤ M_out) :
    ‖holomorphicCalculus a (holomorphicGerms.ofFun f ((hf.analyticOnNhd hU).mono ha)) -
        dunfordSimplePoleApprox a f poles res‖ ≤
      (2 * Real.pi)⁻¹ * (ε_in * cycleLength Γ_in * M_in + ε_out * cycleLength Γ_out * M_out) := by
  rw [holomorphicCalculus_sub_dunfordSimplePoleApprox_eq a hU ha hf h_in h_out hn_in hn_out hw_in
    hw_out hp_in hp_out hwp hr, norm_smul, norm_inv_two_pi_I]
  have h1 : Cycle.integral (fun s ↦ (f s * (r s + 1)) • resolvent a s) Γ_in =
      Cycle.integral (fun s ↦ (r s + 1) • (f s • resolvent a s)) Γ_in :=
    Cycle.integral_congr fun s _ ↦ by rw [mul_comm (f s) (r s + 1), mul_smul]
  have h2 : Cycle.integral (fun s ↦ (f s * r s) • resolvent a s) Γ_out =
      Cycle.integral (fun s ↦ r s • (f s • resolvent a s)) Γ_out :=
    Cycle.integral_congr fun s _ ↦ by rw [mul_comm (f s) (r s), mul_smul]
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_cycleIntegral_product_le hε_in hM_in)
    (norm_cycleIntegral_product_le hε_out hM_out))) (by positivity)

/-- **Uniform-tolerance operator-norm error bound for rational Dunford quadrature.** When a single
tolerance `ε` bounds both `‖r s + 1‖` on `Cycle.trace Γ_in` and `‖r s‖` on `Cycle.trace Γ_out`, the
error is at most `(ε / (2π)) * (L_in * M_in + L_out * M_out)`. -/
theorem norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le_uniform (a : A) {U : Set ℂ}
    (hU : IsOpen U) (ha : spectrum ℂ a ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn (U \ spectrum ℂ a))
    (h_out : Γ_out.IsIn (U \ spectrum ℂ a)) (hn_in : Γ_in.IsNullHomologous U)
    (hn_out : Γ_out.IsNullHomologous U)
    (hw_in : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = 1)
    (hw_out : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ} (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ_in ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k))
    {ε M_in M_out : ℝ} (hε_in : ∀ s ∈ Cycle.trace Γ_in, ‖r s + 1‖ ≤ ε)
    (hM_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s • resolvent a s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖r s‖ ≤ ε)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s • resolvent a s‖ ≤ M_out) :
    ‖holomorphicCalculus a (holomorphicGerms.ofFun f ((hf.analyticOnNhd hU).mono ha)) -
        dunfordSimplePoleApprox a f poles res‖ ≤
      (ε / (2 * Real.pi)) * (cycleLength Γ_in * M_in + cycleLength Γ_out * M_out) :=
  (norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le a hU ha hf h_in h_out hn_in hn_out hw_in
    hw_out hp_in hp_out hwp hr hε_in hM_in hε_out hM_out).trans_eq (by ring)

/-- Operator-norm error bound with factored function and resolvent bounds on `Γ_in` and `Γ_out`. -/
theorem norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le_of_resolvent_le (a : A) {U : Set ℂ}
    (hU : IsOpen U) (ha : spectrum ℂ a ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn (U \ spectrum ℂ a))
    (h_out : Γ_out.IsIn (U \ spectrum ℂ a)) (hn_in : Γ_in.IsNullHomologous U)
    (hn_out : Γ_out.IsNullHomologous U)
    (hw_in : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_in = 1)
    (hw_out : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ} (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ_in ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k))
    {ε_in F_in R_in ε_out F_out R_out : ℝ}
    (hε_in : ∀ s ∈ Cycle.trace Γ_in, ‖r s + 1‖ ≤ ε_in)
    (hF_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ F_in)
    (hR_in : ∀ s ∈ Cycle.trace Γ_in, ‖resolvent a s‖ ≤ R_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖r s‖ ≤ ε_out)
    (hF_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s‖ ≤ F_out)
    (hR_out : ∀ s ∈ Cycle.trace Γ_out, ‖resolvent a s‖ ≤ R_out) :
    ‖holomorphicCalculus a (holomorphicGerms.ofFun f ((hf.analyticOnNhd hU).mono ha)) -
        dunfordSimplePoleApprox a f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength Γ_in * (F_in * R_in) + ε_out * cycleLength Γ_out * (F_out * R_out)) :=
  norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le a hU ha hf h_in h_out hn_in hn_out hw_in
    hw_out hp_in hp_out hwp hr hε_in
    (fun s hs ↦ by
      rw [norm_smul]
      exact mul_le_mul (hF_in s hs) (hR_in s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hF_in s hs)))
    hε_out
    (fun s hs ↦ by
      rw [norm_smul]
      exact mul_le_mul (hF_out s hs) (hR_out s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hF_out s hs)))

end HolomorphicCalculusError

/-! ### 4. Matrix shifted linear-solve action and Hermitian spectral-interval resolvent bound -/

section MatrixLinearSolve

variable {d : Type*} [Fintype d] [DecidableEq d]

@[simp, grind =]
theorem dunfordSimplePoleApprox_mulVec {n : ℕ} (A : Matrix d d ℂ) (f : ℂ → ℂ)
    (poles res : Fin n → ℂ) (b : d → ℂ) :
    (dunfordSimplePoleApprox A f poles res).mulVec b =
      ∑ k : Fin n, (res k * f (poles k)) • (resolvent A (poles k)).mulVec b := by
  rw [dunfordSimplePoleApprox_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

/-- For `z ∉ spectrum ℂ A`, the vector `x = (resolvent A z).mulVec b` solves the shifted linear
system `(z • 1 - A) x = b`. -/
theorem sub_mulVec_resolvent_mulVec {A : Matrix d d ℂ} {z : ℂ} (hz : z ∉ spectrum ℂ A)
    (b : d → ℂ) :
    (z • (1 : Matrix d d ℂ) - A).mulVec ((resolvent A z).mulVec b) = b := by
  have hunit : IsUnit (algebraMap ℂ (Matrix d d ℂ) z - A) :=
    spectrum.mem_resolventSet_iff.mp (spectrum.notMem_iff.mp hz)
  rw [Matrix.mulVec_mulVec, ← Algebra.algebraMap_eq_smul_one, resolvent,
    Ring.mul_inverse_cancel _ hunit, Matrix.one_mulVec]

/-- Left inverse action of `(resolvent A z).mulVec` on `(z • 1 - A).mulVec x` for
`z ∉ spectrum ℂ A`. -/
theorem resolvent_mulVec_sub_mulVec {A : Matrix d d ℂ} {z : ℂ} (hz : z ∉ spectrum ℂ A)
    (x : d → ℂ) :
    (resolvent A z).mulVec ((z • (1 : Matrix d d ℂ) - A).mulVec x) = x := by
  have hunit : IsUnit (algebraMap ℂ (Matrix d d ℂ) z - A) :=
    spectrum.mem_resolventSet_iff.mp (spectrum.notMem_iff.mp hz)
  rw [Matrix.mulVec_mulVec, ← Algebra.algebraMap_eq_smul_one, resolvent,
    Ring.inverse_mul_cancel _ hunit, Matrix.one_mulVec]

/-- Unique characterization of `(resolvent A z).mulVec b` as the solution of the shifted linear
system `(z • 1 - A) x = b` whenever `z ∉ spectrum ℂ A`. -/
theorem sub_mulVec_eq_iff_eq_resolvent_mulVec {A : Matrix d d ℂ} {z : ℂ} (hz : z ∉ spectrum ℂ A)
    (x b : d → ℂ) :
    (z • (1 : Matrix d d ℂ) - A).mulVec x = b ↔ x = (resolvent A z).mulVec b :=
  ⟨fun h ↦ by rw [← h, resolvent_mulVec_sub_mulVec hz],
    fun h ↦ by rw [h, sub_mulVec_resolvent_mulVec hz]⟩

/-- **Reduction of `dunfordSimplePoleApprox A f poles res *ᵥ b` to `n` shifted linear solves.**
If `poles k ∉ spectrum ℂ A` and `x k` solves `(poles k • 1 - A) (x k) = b` for each `k`, then
`(dunfordSimplePoleApprox A f poles res).mulVec b = ∑ k, (res k * f (poles k)) • x k`. -/
theorem dunfordSimplePoleApprox_mulVec_eq_sum_of_sub_mulVec {n : ℕ} {A : Matrix d d ℂ}
    (f : ℂ → ℂ) {poles res : Fin n → ℂ} (hpoles : ∀ k : Fin n, poles k ∉ spectrum ℂ A)
    {b : d → ℂ} {x : Fin n → d → ℂ}
    (hx : ∀ k : Fin n, (poles k • (1 : Matrix d d ℂ) - A).mulVec (x k) = b) :
    (dunfordSimplePoleApprox A f poles res).mulVec b =
      ∑ k : Fin n, (res k * f (poles k)) • x k := by
  rw [dunfordSimplePoleApprox_mulVec]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← (sub_mulVec_eq_iff_eq_resolvent_mulVec (hpoles k) (x k) b).mp (hx k)]

end MatrixLinearSolve

section MatrixHermitianL2

open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

@[simp, grind =]
theorem toEuclideanCLM_dunfordSimplePoleApprox_apply {n : ℕ} (A : Matrix d d ℂ) (f : ℂ → ℂ)
    (poles res : Fin n → ℂ) (b : EuclideanSpace ℂ d) :
    Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (dunfordSimplePoleApprox A f poles res) b =
      ∑ k : Fin n, (res k * f (poles k)) •
        Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (resolvent A (poles k)) b := by
  simp [dunfordSimplePoleApprox]

/-- **Euclidean `PiLp 2` vector error bound for matrix rational Dunford quadrature.** Under the
two-cycle rational jump hypotheses on `A : Matrix d d ℂ`, the Euclidean norm of the matrix-vector
approximation error `(f(A) - Q_n(A; f)) b` is bounded by the operator-norm error bound times
`‖b‖`. -/
theorem norm_euclidean_holomorphicCalculus_sub_dunfordSimplePoleApprox_mulVec_le
    (A : Matrix d d ℂ) {U : Set ℂ} (hU : IsOpen U) (hA_spec : spectrum ℂ A ⊆ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn (U \ spectrum ℂ A)) (h_out : Γ_out.IsIn (U \ spectrum ℂ A))
    (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw_in : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ_in = 1)
    (hw_out : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ} (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ_in ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k))
    {ε_in M_in ε_out M_out : ℝ} (hε_in : ∀ s ∈ Cycle.trace Γ_in, ‖r s + 1‖ ≤ ε_in)
    (hM_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s • resolvent A s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖r s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s • resolvent A s‖ ≤ M_out)
    (b : EuclideanSpace ℂ d) :
    ‖(EuclideanSpace.equiv d ℂ).symm ((holomorphicCalculus A
        (holomorphicGerms.ofFun f ((hf.analyticOnNhd hU).mono hA_spec)) -
          dunfordSimplePoleApprox A f poles res).mulVec b)‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength Γ_in * M_in + ε_out * cycleLength Γ_out * M_out) * ‖b‖ :=
  ((holomorphicCalculus A (holomorphicGerms.ofFun f ((hf.analyticOnNhd hU).mono hA_spec)) -
    dunfordSimplePoleApprox A f poles res).l2_opNorm_mulVec b).trans
    (mul_le_mul_of_nonneg_right
      (norm_holomorphicCalculus_sub_dunfordSimplePoleApprox_le A hU hA_spec hf h_in h_out
        hn_in hn_out hw_in hw_out hp_in hp_out hwp hr hε_in hM_in hε_out hM_out)
      (norm_nonneg b))

private theorem l2_opNorm_unitary_le_one (U : Matrix.unitaryGroup d ℂ) :
    ‖(U : Matrix d d ℂ)‖ ≤ 1 := by
  have hstar : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := Unitary.coe_star_mul_self U
  refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hstar, mul_one]
  exact Matrix.l2_opNorm_one_le

private theorem l2_opNorm_conjStarAlgAut_le (U : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    ‖conjStarAlgAut ℂ (Matrix d d ℂ) U M‖ ≤ ‖M‖ := by
  rw [conjStarAlgAut_apply]
  have hU : ‖(U : Matrix d d ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one U
  have hUstar : ‖(star U : Matrix d d ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (star U)
  calc
    ‖(U : Matrix d d ℂ) * M * (star U : Matrix d d ℂ)‖
        ≤ (‖(U : Matrix d d ℂ)‖ * ‖M‖) * ‖(star U : Matrix d d ℂ)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖M‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hU (norm_nonneg _)) hUstar
        (norm_nonneg _) (by positivity)
    _ = ‖M‖ := by ring

private theorem algEquiv_resolvent {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    (φ : B ≃ₐ[ℂ] C) (b : B) (z : ℂ) :
    resolvent (φ b) z = φ (resolvent b z) := by
  rw [resolvent, resolvent, ← AlgEquiv.commutes φ z, ← map_sub]
  by_cases hu : IsUnit (algebraMap ℂ B z - b)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu, Ring.inverse_unit]
    exact Ring.inverse_unit (Units.map φ.toRingEquiv.toMulEquiv.toMonoidHom u)
  · have hφnu : ¬IsUnit (φ (algebraMap ℂ B z - b)) := fun ⟨v, hv⟩ ↦
      hu ⟨Units.map φ.symm.toRingEquiv.toMulEquiv.toMonoidHom v,
        by simpa using congrArg φ.symm hv⟩
    rw [Ring.inverse_non_unit _ hφnu, Ring.inverse_non_unit _ hu, map_zero]

private def diagonalSubUnit (v : d → ℂ) (z : ℂ) (hv : ∀ i : d, z - v i ≠ 0) :
    (Matrix d d ℂ)ˣ where
  val := Matrix.diagonal (fun i ↦ z - v i)
  inv := Matrix.diagonal (fun i ↦ (z - v i)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := d) (α := ℂ) using 2; ext i; exact mul_inv_cancel₀ (hv i)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := d) (α := ℂ) using 2; ext i; exact inv_mul_cancel₀ (hv i)

private theorem resolvent_diagonal_eq (v : d → ℂ) (z : ℂ) (hv : ∀ i : d, z - v i ≠ 0) :
    resolvent (Matrix.diagonal v) z = Matrix.diagonal (fun i ↦ (z - v i)⁻¹) := by
  rw [resolvent]
  have hsub : algebraMap ℂ (Matrix d d ℂ) z - Matrix.diagonal v =
      (diagonalSubUnit v z hv : Matrix d d ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [diagonalSubUnit, Algebra.algebraMap_eq_smul_one,
      Matrix.diagonal, hij]
  rw [hsub]
  exact Ring.inverse_unit (diagonalSubUnit v z hv)

/-- **Spectral enclosure for a Hermitian matrix.** If all eigenvalues of `hA : A.IsHermitian` lie
in `Set.Icc m M`, then `spectrum ℂ A` is contained in the image of `[m, M]` in `ℂ`. -/
theorem spectrum_subset_image_Icc_of_isHermitian {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {m M : ℝ} (heig : ∀ i : d, hA.eigenvalues i ∈ Set.Icc m M) :
    spectrum ℂ A ⊆ ((↑) : ℝ → ℂ) '' Set.Icc m M := by
  rw [hA.spectrum_eq_image_range]; exact Set.image_mono (by rintro _ ⟨i, rfl⟩; exact heig i)

/-- If `0 < δ` and every eigenvalue of `hA : A.IsHermitian` has distance at least `δ` from `z`,
then `z ∈ resolventSet ℂ A`. -/
theorem mem_resolventSet_of_isHermitian_dist_eigenvalues {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ i : d, δ ≤ ‖z - (hA.eigenvalues i : ℂ)‖) :
    z ∈ resolventSet ℂ A := by
  apply spectrum.notMem_iff.mp; rw [hA.spectrum_eq_image_range]
  rintro ⟨_, ⟨i, rfl⟩, hzi⟩; exact hδ.not_ge (by simpa [← hzi] using hdist i)

/-- **Hermitian $\ell^2$-resolvent bound in terms of eigenvalue distances.** If `0 < δ` and
`δ ≤ ‖z - hA.eigenvalues i‖` for every `i : d`, then `‖resolvent A z‖ ≤ δ⁻¹` in the $\ell^2$
operator norm. -/
theorem norm_resolvent_le_of_isHermitian_dist_eigenvalues {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ i : d, δ ≤ ‖z - (hA.eigenvalues i : ℂ)‖) :
    ‖resolvent A z‖ ≤ δ⁻¹ := by
  have hne : ∀ i : d, z - (hA.eigenvalues i : ℂ) ≠ 0 := fun i h0 ↦
    hδ.not_ge (by simpa [h0] using hdist i)
  let φ := (conjStarAlgAut ℂ (Matrix d d ℂ) hA.eigenvectorUnitary).toAlgEquiv
  have hspec : A = φ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
  calc
    ‖resolvent A z‖ = ‖φ (resolvent (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) z)‖ := by
      rw [← algEquiv_resolvent, ← hspec]
    _ ≤ ‖resolvent (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) z‖ :=
      l2_opNorm_conjStarAlgAut_le hA.eigenvectorUnitary _
    _ = ‖fun i : d ↦ (z - (hA.eigenvalues i : ℂ))⁻¹‖ := by
      rw [resolvent_diagonal_eq (RCLike.ofReal ∘ hA.eigenvalues) z (fun i ↦ hne i)]
      exact Matrix.l2_opNorm_diagonal _
    _ ≤ δ⁻¹ := (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).mpr fun i ↦ by
      rw [norm_inv]; exact inv_anti₀ hδ (hdist i)

/-- If every eigenvalue of `hA : A.IsHermitian` lies in `[m, M]` and `z` is at distance at least
`δ > 0` from `[m, M]`, then `z ∈ resolventSet ℂ A`. -/
theorem mem_resolventSet_of_isHermitian_Icc {A : Matrix d d ℂ} (hA : A.IsHermitian) {m M : ℝ}
    (heig : ∀ i : d, hA.eigenvalues i ∈ Set.Icc m M) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ Set.Icc m M, δ ≤ ‖z - (x : ℂ)‖) : z ∈ resolventSet ℂ A :=
  mem_resolventSet_of_isHermitian_dist_eigenvalues hA hδ fun i ↦ hdist _ (heig i)

/-- **Hermitian spectral-interval $\ell^2$-resolvent bound.** If every eigenvalue of
`hA : A.IsHermitian` lies in `Set.Icc m M` and `0 < δ ≤ ‖z - x‖` for all `x ∈ Set.Icc m M`, then
`‖resolvent A z‖ ≤ δ⁻¹` in the $\ell^2$ operator norm. -/
theorem norm_resolvent_le_of_isHermitian_Icc {A : Matrix d d ℂ} (hA : A.IsHermitian) {m M : ℝ}
    (heig : ∀ i : d, hA.eigenvalues i ∈ Set.Icc m M) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ Set.Icc m M, δ ≤ ‖z - (x : ℂ)‖) : ‖resolvent A z‖ ≤ δ⁻¹ :=
  norm_resolvent_le_of_isHermitian_dist_eigenvalues hA hδ fun i ↦ hdist _ (heig i)

/-- Combined resolvent-set membership and $\ell^2$-operator norm bound `‖resolvent A z‖ ≤ δ⁻¹` for
a Hermitian matrix with eigenvalues in `Set.Icc m M`. -/
theorem mem_resolventSet_and_norm_resolvent_le_of_isHermitian_Icc {A : Matrix d d ℂ}
    (hA : A.IsHermitian) {m M : ℝ} (heig : ∀ i : d, hA.eigenvalues i ∈ Set.Icc m M) {z : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ x ∈ Set.Icc m M, δ ≤ ‖z - (x : ℂ)‖) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ δ⁻¹ :=
  ⟨mem_resolventSet_of_isHermitian_Icc hA heig hδ hdist,
    norm_resolvent_le_of_isHermitian_Icc hA heig hδ hdist⟩

end MatrixHermitianL2

/-! ### 5. Concrete $2 \times 2$ positive-definite Hermitian matrix witness -/

section Witness

open scoped Matrix.Norms.L2Operator

/-- Concrete $2 \times 2$ Hermitian positive-definite test matrix
$\mathrm{diag}(1/8, 1) \in \mathbb{C}^{2 \times 2}$ with spectral interval $[1/8, 1]$. -/
def witnessMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 8 : ℂ), 1]

/-- Explicit definition of `Quadrature.witnessMatrix`. -/
theorem witnessMatrix_def : witnessMatrix = Matrix.diagonal ![(1 / 8 : ℂ), 1] := rfl

@[simp, grind =]
theorem witnessMatrix_apply (i j : Fin 2) :
    witnessMatrix i j = Matrix.diagonal ![(1 / 8 : ℂ), 1] i j := rfl

/-- `Quadrature.witnessMatrix` is positive definite. -/
theorem posDef_witnessMatrix : witnessMatrix.PosDef := by
  rw [witnessMatrix_def]
  exact Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> dsimp <;> exact RCLike.pos_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `Quadrature.witnessMatrix` is Hermitian. -/
theorem isHermitian_witnessMatrix : witnessMatrix.IsHermitian := posDef_witnessMatrix.isHermitian

/-- The complex spectrum of `Quadrature.witnessMatrix` is `{(1 / 8 : ℂ), 1}`. -/
theorem spectrum_witnessMatrix : spectrum ℂ witnessMatrix = {(1 / 8 : ℂ), 1} := by
  ext z; rw [witnessMatrix_def]
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hnu; by_contra hz; push Not at hz
    have hv : ∀ i : Fin 2, z - ![(1 / 8 : ℂ), 1] i ≠ 0 := fun i ↦ by
      fin_cases i <;> dsimp
      · exact sub_ne_zero.mpr hz.1
      · exact sub_ne_zero.mpr hz.2
    refine hnu ⟨diagonalSubUnit ![(1 / 8 : ℂ), 1] z hv, ?_⟩
    ext i j; by_cases hij : i = j <;> simp [diagonalSubUnit, Matrix.diagonal, hij]
  · rintro (rfl | rfl) ⟨u, hu⟩
    · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) u.mul_inv
      rw [hu] at h0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h0
    · have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) u.mul_inv
      rw [hu] at h1; simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- Every eigenvalue of `Quadrature.witnessMatrix` lies in `Set.Icc (1 / 8) 1`. -/
theorem eigenvalues_witnessMatrix_mem_Icc (i : Fin 2) :
    isHermitian_witnessMatrix.eigenvalues i ∈ Set.Icc (1 / 8 : ℝ) 1 := by
  have hmem : ((isHermitian_witnessMatrix.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ witnessMatrix := by
    rw [isHermitian_witnessMatrix.spectrum_eq_image_range]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [spectrum_witnessMatrix, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h <;>
    { have hi := congrArg Complex.re h; simp only [ofReal_re] at hi; rw [hi]; norm_num }

/-- The spectrum of `Quadrature.witnessMatrix` lies in the image of `Set.Icc (1 / 8) 1` in `ℂ`. -/
theorem spectrum_witnessMatrix_subset_Icc :
    spectrum ℂ witnessMatrix ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (1 / 8 : ℝ) 1 :=
  spectrum_subset_image_Icc_of_isHermitian isHermitian_witnessMatrix
    eigenvalues_witnessMatrix_mem_Icc

/-- Exact evaluation of `resolvent witnessMatrix (-1 : ℂ)` as `diag(-8/9, -1/2)`. -/
theorem resolvent_witnessMatrix_neg_one :
    resolvent witnessMatrix (-1 : ℂ) = Matrix.diagonal ![(-8 / 9 : ℂ), -1 / 2] := by
  rw [witnessMatrix_def, resolvent_diagonal_eq ![(1 / 8 : ℂ), 1] (-1 : ℂ)
    (fun i ↦ by fin_cases i <;> dsimp <;> norm_num)]
  congr 1; ext i; fin_cases i <;> dsimp <;> norm_num

/-- Exact $\ell^2$-operator norm `‖resolvent witnessMatrix (-1 : ℂ)‖ = 8 / 9`, saturating the
Hermitian spectral-interval bound `‖resolvent witnessMatrix (-1 : ℂ)‖ ≤ (9 / 8)⁻¹` on `[1/8, 1]`. -/
theorem norm_resolvent_witnessMatrix_neg_one :
    ‖resolvent witnessMatrix (-1 : ℂ)‖ = 8 / 9 := by
  have hle : ‖resolvent witnessMatrix (-1 : ℂ)‖ ≤ (9 / 8 : ℝ)⁻¹ := by
    refine norm_resolvent_le_of_isHermitian_Icc isHermitian_witnessMatrix
      eigenvalues_witnessMatrix_mem_Icc (by norm_num) fun x hx ↦ ?_
    have hre : 9 / 8 ≤ -((-1 : ℂ) - (x : ℂ)).re := by
      simp only [sub_re, neg_re, one_re, ofReal_re]; linarith [hx.1]
    exact hre.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm ((-1 : ℂ) - (x : ℂ))))
  refine le_antisymm (hle.trans_eq (by norm_num)) ?_
  have hentry := Matrix.norm_apply_le_l2_opNorm (resolvent witnessMatrix (-1 : ℂ)) 0 0
  have h00 : ‖resolvent witnessMatrix (-1 : ℂ) 0 0‖ = 8 / 9 := by
    rw [resolvent_witnessMatrix_neg_one, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; norm_num
  exact h00 ▸ hentry

/-- Nontrivial two-pole rational Dunford resolvent evaluation on `Quadrature.witnessMatrix` for
$f(z) = z^2$ at poles $z = (-1, -2)$ with residues $(1, -1)$. -/
theorem dunfordSimplePoleApprox_witnessMatrix_twoPole :
    dunfordSimplePoleApprox witnessMatrix (fun z ↦ z ^ 2) ![-1, -2] ![1, -1] =
      Matrix.diagonal ![(152 / 153 : ℂ), 5 / 6] := by
  have hr2 : resolvent witnessMatrix (-2 : ℂ) = Matrix.diagonal ![(-8 / 17 : ℂ), -1 / 3] := by
    rw [witnessMatrix_def, resolvent_diagonal_eq ![(1 / 8 : ℂ), 1] (-2 : ℂ)
      (fun i ↦ by fin_cases i <;> dsimp <;> norm_num)]
    congr 1; ext i; fin_cases i <;> dsimp <;> norm_num
  rw [dunfordSimplePoleApprox_def, Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [resolvent_witnessMatrix_neg_one, hr2]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp [Matrix.diagonal] <;> norm_num

/-- Concrete joint non-vacuity witness for the two-cycle holomorphic calculus error identity on
`Quadrature.witnessMatrix`, using `Γ_in = circleCycle 0 2`, `Γ_out = circleCycle 0 4`, and simple
pole `z₀ = 3` in the annulus `2 < |z| < 4`. -/
theorem holomorphicCalculus_id_sub_dunfordSimplePoleApprox_witnessMatrix :
    holomorphicCalculus witnessMatrix (holomorphicGerms.ofFun id analyticOnNhd_id) -
        dunfordSimplePoleApprox witnessMatrix id ![3] ![1] =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (Cycle.integral
            (fun s ↦ (s * ((s - 3)⁻¹ + 1)) • resolvent witnessMatrix s) (circleCycle 0 2) -
          Cycle.integral
            (fun s ↦ (s * (s - 3)⁻¹) • resolvent witnessMatrix s) (circleCycle 0 4)) := by
  have hdist_spec : ∀ z ∈ spectrum ℂ witnessMatrix, dist z 0 < 2 := fun z hz ↦ by
    rw [spectrum_witnessMatrix, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> norm_num [Complex.dist_eq]
  have h_rad : ∀ {R : ℝ}, 2 ≤ R → (circleCycle 0 R).IsIn (Set.univ \ spectrum ℂ witnessMatrix) :=
    fun {R} hR ↦ by
      rw [Cycle.isIn_iff, Cycle.trace_circleCycle]
      refine fun z hz ↦ ⟨trivial, fun hzσ ↦ ?_⟩
      have hlt : dist z 0 < R := (hdist_spec z hzσ).trans_le hR
      rw [mem_sphere_iff_norm, sub_zero] at hz
      rw [dist_zero_right, hz, abs_of_nonneg (by linarith)] at hlt
      exact lt_irrefl _ hlt
  have hw_in : ∀ z ∈ spectrum ℂ witnessMatrix, Cycle.windingNumber z (circleCycle 0 2) = 1 :=
    fun z hz ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hdist_spec z hz)
  have hw_out : ∀ z ∈ spectrum ℂ witnessMatrix, Cycle.windingNumber z (circleCycle 0 4) = 1 :=
    fun z hz ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      ((hdist_spec z hz).trans (by norm_num))
  have hp_in : ∀ k : Fin 1, (![(3 : ℂ)] k) ∉ Cycle.trace (circleCycle 0 2) := fun k ↦ by
    fin_cases k; dsimp; rw [Cycle.trace_circleCycle, mem_sphere_iff_norm]; norm_num
  have hp_out : ∀ k : Fin 1, (![(3 : ℂ)] k) ∉ Cycle.trace (circleCycle 0 4) := fun k ↦ by
    fin_cases k; dsimp; rw [Cycle.trace_circleCycle, mem_sphere_iff_norm]; norm_num
  have hwp : ∀ k : Fin 1,
      Cycle.windingNumber (![(3 : ℂ)] k) (circleCycle 0 4 - circleCycle 0 2) = 1 := fun k ↦ by
    fin_cases k; dsimp
    rw [map_sub,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num [Complex.dist_eq]),
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num)
        (by norm_num [Complex.dist_eq]), sub_zero]
  exact holomorphicCalculus_sub_dunfordSimplePoleApprox_eq witnessMatrix isOpen_univ
    (subset_univ _) differentiableOn_id (h_rad le_rfl) (h_rad (by norm_num))
    (Cycle.isNullHomologous_univ _) (Cycle.isNullHomologous_univ _) hw_in hw_out
    (poles := ![(3 : ℂ)]) (res := ![(1 : ℂ)]) hp_in hp_out hwp (r := fun s ↦ (s - 3)⁻¹) (C₀ := 0)
    (fun s _ ↦ by simp)

end Witness

end Quadrature

end
