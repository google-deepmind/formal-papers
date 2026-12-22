module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.Spectral.DiagonalFredholm

import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Weighted Hilbert Spaces and Exact Operator Norms of Spectral Block Operators

Isometric weighted Hilbert-space theory via `HilbertBasis.HilbertScale`, product-space firm
nonexpansiveness preservation, exact quadratic-form maximum eigenvalue identities, and exact
operator-norm formulas for $2 \times 2$ upper-triangular and $1 \times 2$ block operators whose
blocks are diagonal in an orthonormal Hilbert basis.

## Main declarations

- **Product firm nonexpansiveness**: `IsFirmlyNonexpansive.prodMap`,
  `IsFirmlyNonexpansive.prodSndId`.
- **Exact $2 \times 2$ positive-semidefinite block maximum eigenvalue**: `Real.diagQuadMaxEig`,
  `Real.diagQuadMaxEig_def`, `Real.diagQuadMaxEig_nonneg`, `Real.left_le_diagQuadMaxEig`,
  `Real.add_le_diagQuadMaxEig`, `Real.diagQuadMaxEig_zero_right`,
  `Real.diagQuadForm_le_diagQuadMaxEig`, `Real.exists_unit_diagQuadForm_eq_diagQuadMaxEig`.
- **Weighted Hilbert spaces & bounded equivalence**: `HilbertBasis.WeightedScale`,
  `HilbertBasis.memWeightedScale_of_bdd`, `HilbertBasis.weightedEquiv`,
  `HilbertBasis.weightedEquiv_apply`, `HilbertBasis.weightedEquiv_symm_val`,
  `HilbertBasis.weightedToLpEquiv`, `HilbertBasis.norm_sq_weightedScale_eq`,
  `HilbertBasis.inner_weightedScale_eq`, `HilbertBasis.norm_weightedEquiv_le`,
  `HilbertBasis.norm_weightedEquiv_symm_le`, `HilbertBasis.weightedBasisElem`.
- **Exact operator norms of weighted diagonal block operators**:
  `HilbertBasis.opNorm_sq_blockOp_weighted_eq`,
  `HilbertBasis.opNorm_sq_fstL_comp_blockOp_weighted_eq`,
  `HilbertBasis.opNorm_sq_blockColOp_weighted_eq`,
  `HilbertBasis.opNorm_sq_diagonalCLM_comp_weightedEquiv_eq`.
- **Concrete nontrivial witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$**:
  `HilbertBasis.weightedDiagonalBlock_stdL2_witness`,
  `HilbertBasis.weightedBlockOp_stdL2_nonisometric_witness`.

## References

* Emilie Chouzenoux, Cecile Della Valle, Jean-Christophe Pesquet, *Stability Bounds for the
  Unfolded Forward-Backward Algorithm*, arXiv:2412.17888 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace lp

section ProdFirmlyNonexpansive

/-- The Cartesian product map `WithLp.toLp 2 (R₁ z.fst, R₂ z.snd)` of two firmly nonexpansive
operators on seminormed additive commutative groups is firmly nonexpansive on `WithLp 2 (H₁ × H₂)`.
-/
theorem IsFirmlyNonexpansive.prodMap {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] {R₁ : H₁ → H₁} {R₂ : H₂ → H₂}
    (h₁ : IsFirmlyNonexpansive R₁) (h₂ : IsFirmlyNonexpansive R₂) :
    IsFirmlyNonexpansive (fun z : WithLp 2 (H₁ × H₂) ↦ WithLp.toLp 2 (R₁ z.fst, R₂ z.snd)) := by
  intro z w
  have hf := h₁ z.fst w.fst
  have hs := h₂ z.snd w.snd
  have h1 : ‖WithLp.toLp 2 (R₁ z.fst, R₂ z.snd) - WithLp.toLp 2 (R₁ w.fst, R₂ w.snd)‖ ^ 2 =
      ‖R₁ z.fst - R₁ w.fst‖ ^ 2 + ‖R₂ z.snd - R₂ w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h2 : ‖(z - WithLp.toLp 2 (R₁ z.fst, R₂ z.snd)) -
        (w - WithLp.toLp 2 (R₁ w.fst, R₂ w.snd))‖ ^ 2 =
      ‖(z.fst - R₁ z.fst) - (w.fst - R₁ w.fst)‖ ^ 2 +
        ‖(z.snd - R₂ z.snd) - (w.snd - R₂ w.snd)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h3 : ‖z - w‖ ^ 2 = ‖z.fst - w.fst‖ ^ 2 + ‖z.snd - w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [h1, h2, h3]
  linarith

/-- Pairing a firmly nonexpansive map `R : H₁ → H₁` with the identity on the second coordinate
gives a firmly nonexpansive operator on `WithLp 2 (H₁ × H₂)`. -/
theorem IsFirmlyNonexpansive.prodSndId {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] {R : H₁ → H₁} (hR : IsFirmlyNonexpansive R) :
    IsFirmlyNonexpansive (fun z : WithLp 2 (H₁ × H₂) ↦ WithLp.toLp 2 (R z.fst, z.snd)) := by
  intro z w
  have hf := hR z.fst w.fst
  have h1 : ‖WithLp.toLp 2 (R z.fst, z.snd) - WithLp.toLp 2 (R w.fst, w.snd)‖ ^ 2 =
      ‖R z.fst - R w.fst‖ ^ 2 + ‖z.snd - w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h2 : ‖(z - WithLp.toLp 2 (R z.fst, z.snd)) -
        (w - WithLp.toLp 2 (R w.fst, w.snd))‖ ^ 2 =
      ‖(z.fst - R z.fst) - (w.fst - R w.fst)‖ ^ 2 + ‖(z.snd - z.snd) - (w.snd - w.snd)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h3 : ‖z - w‖ ^ 2 = ‖z.fst - w.fst‖ ^ 2 + ‖z.snd - w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [h1, h2, h3]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  linarith

end ProdFirmlyNonexpansive

namespace Real

/-- Largest eigenvalue of the $2 \times 2$ symmetric positive semidefinite matrix
$\begin{pmatrix} a & \sqrt{ac} \\ \sqrt{ac} & c + d \end{pmatrix}$ for $a, c, d \ge 0$, given by
$\frac{1}{2}\bigl(a + c + d + \sqrt{(a + c + d)^2 - 4ad}\bigr)$. -/
noncomputable def diagQuadMaxEig (a c d : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a + c + d + Real.sqrt ((a + c + d) ^ 2 - 4 * a * d))

/-- Definitional unfolding of `Real.diagQuadMaxEig`. -/
theorem diagQuadMaxEig_def (a c d : ℝ) :
    diagQuadMaxEig a c d =
      (1 / 2 : ℝ) * (a + c + d + Real.sqrt ((a + c + d) ^ 2 - 4 * a * d)) := rfl

private lemma discr_diagQuadMaxEig_eq (a c d : ℝ) :
    (a + c + d) ^ 2 - 4 * a * d = (a - c - d) ^ 2 + 4 * a * c := by ring

/-- Alternate discriminant form of `Real.diagQuadMaxEig`. -/
theorem diagQuadMaxEig_eq_alt (a c d : ℝ) :
    diagQuadMaxEig a c d = (1 / 2 : ℝ) * (a + c + d + Real.sqrt ((a - c - d) ^ 2 + 4 * a * c)) := by
  rw [diagQuadMaxEig_def, discr_diagQuadMaxEig_eq]

/-- Nonnegativity of `diagQuadMaxEig a c d` for $a, c, d \ge 0$. -/
theorem diagQuadMaxEig_nonneg {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ diagQuadMaxEig a c d := by
  rw [diagQuadMaxEig_def]
  have h1 : 0 ≤ a + c + d := by linarith
  have h2 : 0 ≤ Real.sqrt ((a + c + d) ^ 2 - 4 * a * d) := Real.sqrt_nonneg _
  linarith

/-- Left diagonal lower bound $a \le \mathrm{diagQuadMaxEig}(a, c, d)$ for $a, c \ge 0$. -/
theorem left_le_diagQuadMaxEig {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a ≤ diagQuadMaxEig a c d := by
  rw [diagQuadMaxEig_eq_alt]
  have hsq : |a - c - d| ≤ Real.sqrt ((a - c - d) ^ 2 + 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hle : a - c - d ≤ Real.sqrt ((a - c - d) ^ 2 + 4 * a * c) := (le_abs_self _).trans hsq
  linarith

/-- Right diagonal lower bound $c + d \le \mathrm{diagQuadMaxEig}(a, c, d)$ for $a, c \ge 0$. -/
theorem add_le_diagQuadMaxEig {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    c + d ≤ diagQuadMaxEig a c d := by
  rw [diagQuadMaxEig_eq_alt]
  have hsq : |a - c - d| ≤ Real.sqrt ((a - c - d) ^ 2 + 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hle : -(a - c - d) ≤ Real.sqrt ((a - c - d) ^ 2 + 4 * a * c) := (neg_le_abs _).trans hsq
  linarith

/-- At $d = 0$, $\mathrm{diagQuadMaxEig}(a, c, 0) = a + c$ whenever $a + c \ge 0$. -/
@[simp]
theorem diagQuadMaxEig_zero_right {a c : ℝ} (hac : 0 ≤ a + c) :
    diagQuadMaxEig a c 0 = a + c := by
  rw [diagQuadMaxEig_def]
  simp only [add_zero, mul_zero, sub_zero, Real.sqrt_sq hac]
  ring

private lemma diagQuadMaxEig_charpoly {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (diagQuadMaxEig a c d - a) * (diagQuadMaxEig a c d - (c + d)) = a * c := by
  set S : ℝ := (a - c - d) ^ 2 + 4 * a * c
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  rw [diagQuadMaxEig_eq_alt]
  have hcalc : ((1 / 2 : ℝ) * (a + c + d + Real.sqrt S) - a) *
      ((1 / 2 : ℝ) * (a + c + d + Real.sqrt S) - (c + d)) =
      (Real.sqrt S ^ 2 - (a - c - d) ^ 2) / 4 := by ring
  rw [hcalc, hsq]
  dsimp [S]
  ring

/-- Sharp quadratic form upper bound: for any $\alpha_1, \beta, \eta, x, y \in \mathbb{R}$ and
$w \ge 0$,
$$(\alpha_1 x + \sqrt{w}\beta y)^2 + \eta^2 y^2 \le
\mathrm{diagQuadMaxEig}(\alpha_1^2, w\beta^2, \eta^2) (x^2 + y^2).$$ -/
theorem diagQuadForm_le_diagQuadMaxEig (α₁ β η : ℝ) {w : ℝ} (hw : 0 ≤ w) (x y : ℝ) :
    (α₁ * x + Real.sqrt w * β * y) ^ 2 + η ^ 2 * y ^ 2 ≤
      diagQuadMaxEig (α₁ ^ 2) (w * β ^ 2) (η ^ 2) * (x ^ 2 + y ^ 2) := by
  set a : ℝ := α₁ ^ 2
  set c : ℝ := w * β ^ 2
  set d : ℝ := η ^ 2
  set lam : ℝ := diagQuadMaxEig a c d
  have ha : 0 ≤ a := sq_nonneg α₁
  have hc : 0 ≤ c := by positivity
  have hlama : a ≤ lam := left_le_diagQuadMaxEig ha hc
  have hlamcd : c + d ≤ lam := add_le_diagQuadMaxEig ha hc
  have hchar : (lam - a) * (lam - (c + d)) = a * c := diagQuadMaxEig_charpoly ha hc
  have hcross_sq : (α₁ * (Real.sqrt w * β)) ^ 2 = a * c := by
    dsimp [a, c]; rw [mul_pow, mul_pow, Real.sq_sqrt hw]
  have hform : lam * (x ^ 2 + y ^ 2) - ((α₁ * x + Real.sqrt w * β * y) ^ 2 + η ^ 2 * y ^ 2) =
      (lam - a) * x ^ 2 - 2 * (α₁ * (Real.sqrt w * β)) * x * y + (lam - (c + d)) * y ^ 2 := by
    dsimp [a, c, d]
    simp only [add_sq, mul_pow, Real.sq_sqrt hw]
    ring
  rw [← sub_nonneg, hform]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hlama) with h0 | hpos
  · have hac0 : a * c = 0 := by rw [← hchar, ← h0, zero_mul]
    have hcross0 : α₁ * (Real.sqrt w * β) = 0 := sq_eq_zero_iff.mp (hcross_sq.trans hac0)
    rw [← h0, hcross0]
    have hcd0 : 0 ≤ lam - (c + d) := sub_nonneg.mpr hlamcd
    nlinarith [sq_nonneg y]
  · refine nonneg_of_mul_nonneg_right ?_ hpos
    have hsq : ((lam - a) * x - (α₁ * (Real.sqrt w * β)) * y) ^ 2 =
        ((lam - a) * x ^ 2 - 2 * (α₁ * (Real.sqrt w * β)) * x * y + (lam - (c + d)) * y ^ 2) *
          (lam - a) := by
      have hid : (lam - (c + d)) * (lam - a) = (α₁ * (Real.sqrt w * β)) ^ 2 := by
        rw [mul_comm, hchar, hcross_sq]
      linear_combination -y ^ 2 * hid
    nlinarith [sq_nonneg ((lam - a) * x - (α₁ * (Real.sqrt w * β)) * y)]

/-- Unit eigenvector attainment of `Real.diagQuadMaxEig`: for any $\alpha_1, \beta, \eta \in
\mathbb{R}$ and $w \ge 0$, there exist $x, y \in \mathbb{R}$ with $x^2 + y^2 = 1$ attaining
$$(\alpha_1 x + \sqrt{w}\beta y)^2 + \eta^2 y^2 =
\mathrm{diagQuadMaxEig}(\alpha_1^2, w\beta^2, \eta^2).$$ -/
theorem exists_unit_diagQuadForm_eq_diagQuadMaxEig (α₁ β η : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      (α₁ * x + Real.sqrt w * β * y) ^ 2 + η ^ 2 * y ^ 2 =
        diagQuadMaxEig (α₁ ^ 2) (w * β ^ 2) (η ^ 2) := by
  set a : ℝ := α₁ ^ 2
  set c : ℝ := w * β ^ 2
  set d : ℝ := η ^ 2
  set lam : ℝ := diagQuadMaxEig a c d
  have ha : 0 ≤ a := sq_nonneg α₁
  have hc : 0 ≤ c := by positivity
  have hlama : a ≤ lam := left_le_diagQuadMaxEig ha hc
  have hchar : (lam - a) * (lam - (c + d)) = a * c := diagQuadMaxEig_charpoly ha hc
  have hcross_sq : (α₁ * (Real.sqrt w * β)) ^ 2 = a * c := by
    dsimp [a, c]; rw [mul_pow, mul_pow, Real.sq_sqrt hw]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hlama) with h0 | hpos
  · refine ⟨1, 0, by norm_num, ?_⟩
    have hlam_eq : lam = a := by linarith
    simp only [mul_one, mul_zero, add_zero, zero_pow two_ne_zero]
    exact hlam_eq.symm
  · set x₀ : ℝ := α₁ * (Real.sqrt w * β)
    set y₀ : ℝ := lam - a
    set r : ℝ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
    have hr_sq : x₀ ^ 2 + y₀ ^ 2 > 0 := by positivity
    have hr : 0 < r := Real.sqrt_pos.2 hr_sq
    refine ⟨x₀ / r, y₀ / r, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hr_sq.le, div_self hr_sq.ne']
    · have hzero : lam * (x₀ ^ 2 + y₀ ^ 2) -
          ((α₁ * x₀ + Real.sqrt w * β * y₀) ^ 2 + η ^ 2 * y₀ ^ 2) = 0 := by
        have hrel : (lam - a) * x₀ ^ 2 - 2 * x₀ * x₀ * y₀ + (lam - (c + d)) * y₀ ^ 2 = 0 := by
          have hid : (lam - (c + d)) * y₀ = x₀ ^ 2 := by
            dsimp [x₀, y₀]; rw [mul_comm, hchar, hcross_sq]
          linear_combination y₀ * hid
        have hform : lam * (x₀ ^ 2 + y₀ ^ 2) -
              ((α₁ * x₀ + Real.sqrt w * β * y₀) ^ 2 + η ^ 2 * y₀ ^ 2) =
            (lam - a) * x₀ ^ 2 - 2 * x₀ * x₀ * y₀ + (lam - (c + d)) * y₀ ^ 2 := by
          dsimp [a, c, d, x₀]
          simp only [add_sq, mul_pow, Real.sq_sqrt hw]
          ring
        linarith
      have hnum : (α₁ * x₀ + Real.sqrt w * β * y₀) ^ 2 + η ^ 2 * y₀ ^ 2 = lam * (x₀ ^ 2 + y₀ ^ 2) :=
        by linarith
      calc (α₁ * (x₀ / r) + Real.sqrt w * β * (y₀ / r)) ^ 2 + η ^ 2 * (y₀ / r) ^ 2
          = ((α₁ * x₀ + Real.sqrt w * β * y₀) ^ 2 + η ^ 2 * y₀ ^ 2) / r ^ 2 := by ring
        _ = (lam * (x₀ ^ 2 + y₀ ^ 2)) / (x₀ ^ 2 + y₀ ^ 2) := by rw [hnum, Real.sq_sqrt hr_sq.le]
        _ = lam := mul_div_cancel_right₀ lam hr_sq.ne'

end Real

namespace HilbertBasis

section WeightedSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weight-induced Hilbert space `(H, ‖·‖_ϖ)` whose squared norm is
$\|u\|_\varpi^2 = \sum_i \varpi_i^{-1} |\langle b_i, u\rangle|^2$, realized canonically as the
order-$1$ fractional Hilbert scale with weights $\lambda_i = \varpi_i^{-1/2}$. -/
noncomputable abbrev WeightedScale (b : HilbertBasis ι ℝ H) (ϖ : ι → ℝ)
    (hpos : ∀ i, 0 < ϖ i) : Type _ :=
  b.HilbertScale (fun i ↦ (Real.sqrt (ϖ i))⁻¹)
    (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))) 1

private lemma inv_sqrt_sq_eq {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x)⁻¹) ^ (2 * (1 : ℝ)) = x⁻¹ := by
  rw [mul_one, Real.rpow_two, inv_pow, Real.sq_sqrt hx.le]

/-- Squared norm on `b.WeightedScale ϖ hpos` equals $\sum_i \varpi_i^{-1} (b.\mathrm{repr}\,u_i)^2$.
-/
theorem norm_sq_weightedScale_eq (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    (u : b.WeightedScale ϖ hpos) :
    ‖u‖ ^ 2 = ∑' i, (ϖ i)⁻¹ * (b.repr u.val i) ^ 2 := by
  rw [HilbertScale.norm_eq_hilbertScaleNorm,
    b.hilbertScaleNorm_sq (fun i ↦ (inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))).le) 1 u.val]
  exact tsum_congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]

/-- Inner product on `b.WeightedScale ϖ hpos` equals
$\sum_i \varpi_i^{-1} (b.\mathrm{repr}\,u_i)(b.\mathrm{repr}\,v_i)$. -/
theorem inner_weightedScale_eq (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    (u v : b.WeightedScale ϖ hpos) :
    ⟪u, v⟫ = ∑' i, (ϖ i)⁻¹ * b.repr u.val i * b.repr v.val i := by
  rw [HilbertScale.inner_def]
  exact tsum_congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]

/-- Uniformly bounded positive weights $0 < w_{\min} \le \varpi_i$ guarantee that
every vector $v \in H$ lies in the weighted Hilbert scale. -/
theorem memWeightedScale_of_bdd (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} {wMin : ℝ}
    (hwMin : 0 < wMin) (hlow : ∀ i, wMin ≤ ϖ i) (v : H) :
    b.MemHilbertScale (fun i ↦ (Real.sqrt (ϖ i))⁻¹) 1 v := by
  rw [b.memHilbertScale_def]
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
    ((b.summable_norm_inner_sq v).mul_left wMin⁻¹)
  have hpos : 0 < ϖ i := hwMin.trans_le (hlow i)
  simp only [inv_sqrt_sq_eq hpos, b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hwMin (hlow i)) (sq_nonneg _)

/-- Canonical `LinearIsometryEquiv` identifying `b.WeightedScale ϖ hpos` with `lp (fun _ ↦ ℝ) 2`
via $u \mapsto (\varpi_i^{-1/2} \langle b_i, u \rangle)_i$ whenever $\varpi_i \le w_{\max}$. -/
noncomputable def weightedToLpEquiv (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) :
    b.WeightedScale ϖ hpos ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  HilbertScale.toLpEquiv b (fun i ↦ (Real.sqrt (ϖ i))⁻¹)
    (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))) (inv_pos.mpr (Real.sqrt_pos.mpr hwMax))
    (fun i ↦ inv_anti₀ (Real.sqrt_pos.mpr (hpos i)) (Real.sqrt_le_sqrt (hup i))) zero_le_one

/-- Coordinate formula for `b.weightedToLpEquiv`. -/
@[simp, grind =]
theorem weightedToLpEquiv_apply (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax)
    (u : b.WeightedScale ϖ hpos) (i : ι) :
    b.weightedToLpEquiv hpos hwMax hup u i = (Real.sqrt (ϖ i))⁻¹ * b.repr u.val i := by
  simp [weightedToLpEquiv]

/-- Inverse coordinate formula for `b.weightedToLpEquiv`. -/
@[simp, grind =]
theorem repr_weightedToLpEquiv_symm (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax)
    (f : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    b.repr ((b.weightedToLpEquiv hpos hwMax hup).symm f).val i = Real.sqrt (ϖ i) * f i := by
  rw [weightedToLpEquiv, HilbertScale.repr_toLpEquiv_symm, Real.rpow_neg_one, inv_inv]

/-- Completeness of `b.WeightedScale ϖ hpos` under a uniform upper weight bound $\varpi_i \le
w_{\max}$. -/
theorem completeSpace_weightedScale (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) :
    CompleteSpace (b.WeightedScale ϖ hpos) :=
  HilbertScale.completeSpace b (fun i ↦ (Real.sqrt (ϖ i))⁻¹)
    (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))) (inv_pos.mpr (Real.sqrt_pos.mpr hwMax))
    (fun i ↦ inv_anti₀ (Real.sqrt_pos.mpr (hpos i)) (Real.sqrt_le_sqrt (hup i))) zero_le_one

/-- Norm bound $\|u\| \le \sqrt{w_{\max}} \|u\|_\varpi$ for any $u \in \mathcal{H}_\varpi$ when
$\varpi_i \le w_{\max}$. -/
theorem norm_val_le_sqrt_mul_norm_weightedScale (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ}
    (hpos : ∀ i, 0 < ϖ i) {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax)
    (u : b.WeightedScale ϖ hpos) :
    ‖u.val‖ ≤ Real.sqrt wMax * ‖u‖ := by
  rw [HilbertScale.norm_eq_hilbertScaleNorm]
  simpa [Real.rpow_neg_one, inv_inv] using
    b.norm_le_mul_hilbertScaleNorm (inv_pos.mpr (Real.sqrt_pos.mpr hwMax))
      (fun i ↦ inv_anti₀ (Real.sqrt_pos.mpr (hpos i)) (Real.sqrt_le_sqrt (hup i)))
      zero_le_one u.mem

/-- Canonical continuous linear equivalence identifying `b.WeightedScale ϖ hpos` with `H` when
$0 < w_{\min} \le \varpi_i \le w_{\max}$. -/
noncomputable def weightedEquiv (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMin wMax : ℝ} (hwMin : 0 < wMin) (hlow : ∀ i, wMin ≤ ϖ i)
    (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) :
    b.WeightedScale ϖ hpos ≃L[ℝ] H where
  toFun u := u.val
  invFun v := ⟨v, b.memWeightedScale_of_bdd hwMin hlow v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun u : b.WeightedScale ϖ hpos ↦ u.val
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : b.WeightedScale ϖ hpos →ₗ[ℝ] H)
      (Real.sqrt wMax) (b.norm_val_le_sqrt_mul_norm_weightedScale hpos hwMax hup)
  continuous_invFun := by
    have hbd : ∀ v : H, ‖(⟨v, b.memWeightedScale_of_bdd hwMin hlow v⟩ : b.WeightedScale ϖ hpos)‖ ≤
        (Real.sqrt wMin)⁻¹ * ‖v‖ := fun v ↦ by
      have hsq : ‖(⟨v, b.memWeightedScale_of_bdd hwMin hlow v⟩ : b.WeightedScale ϖ hpos)‖ ^ 2 ≤
          ((Real.sqrt wMin)⁻¹ * ‖v‖) ^ 2 := by
        rw [b.norm_sq_weightedScale_eq hpos, mul_pow, inv_pow, Real.sq_sqrt hwMin.le,
          ← b.tsum_norm_inner_sq v, ← tsum_mul_left]
        refine (b.memWeightedScale_of_bdd hwMin hlow v |>.congr fun i ↦ by
          rw [inv_sqrt_sq_eq (hpos i)]).tsum_le_tsum (fun i ↦ ?_)
            ((b.summable_norm_inner_sq v).mul_left wMin⁻¹)
        simp only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hwMin (hlow i)) (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg wMin)) (norm_nonneg v)) hsq
    exact AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun v : H ↦ (⟨v, b.memWeightedScale_of_bdd hwMin hlow v⟩ :
           b.WeightedScale ϖ hpos)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : H →ₗ[ℝ] b.WeightedScale ϖ hpos)
      (Real.sqrt wMin)⁻¹ hbd

/-- Underlying vector of `b.weightedEquiv ... u` is `u.val`. -/
@[simp, grind =]
theorem weightedEquiv_apply (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMin wMax : ℝ} (hwMin : 0 < wMin) (hlow : ∀ i, wMin ≤ ϖ i)
    (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (u : b.WeightedScale ϖ hpos) :
    b.weightedEquiv hpos hwMin hlow hwMax hup u = u.val := rfl

/-- Underlying vector of `(b.weightedEquiv ...).symm v` is `v`. -/
@[simp, grind =]
theorem weightedEquiv_symm_val (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMin wMax : ℝ} (hwMin : 0 < wMin) (hlow : ∀ i, wMin ≤ ϖ i)
    (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (v : H) :
    ((b.weightedEquiv hpos hwMin hlow hwMax hup).symm v).val = v := rfl

/-- Forward norm bound $\|\Phi_\varpi u\| \le \sqrt{w_{\max}} \|u\|_\varpi$ for
`HilbertBasis.weightedEquiv`. -/
theorem norm_weightedEquiv_le (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMin wMax : ℝ} (hwMin : 0 < wMin) (hlow : ∀ i, wMin ≤ ϖ i)
    (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (u : b.WeightedScale ϖ hpos) :
    ‖b.weightedEquiv hpos hwMin hlow hwMax hup u‖ ≤ Real.sqrt wMax * ‖u‖ :=
  b.norm_val_le_sqrt_mul_norm_weightedScale hpos hwMax hup u

/-- Inverse norm bound $\|\Phi_\varpi^{-1} v\|_\varpi \le w_{\min}^{-1/2} \|v\|$ for
`HilbertBasis.weightedEquiv`. -/
theorem norm_weightedEquiv_symm_le (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMin wMax : ℝ} (hwMin : 0 < wMin) (hlow : ∀ i, wMin ≤ ϖ i)
    (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (v : H) :
    ‖(b.weightedEquiv hpos hwMin hlow hwMax hup).symm v‖ ≤ (Real.sqrt wMin)⁻¹ * ‖v‖ := by
  have hsq : ‖(b.weightedEquiv hpos hwMin hlow hwMax hup).symm v‖ ^ 2 ≤
      ((Real.sqrt wMin)⁻¹ * ‖v‖) ^ 2 := by
    rw [b.norm_sq_weightedScale_eq hpos, weightedEquiv_symm_val, mul_pow, inv_pow,
      Real.sq_sqrt hwMin.le, ← b.tsum_norm_inner_sq v, ← tsum_mul_left]
    refine (b.memWeightedScale_of_bdd hwMin hlow v |>.congr fun i ↦ by
      rw [inv_sqrt_sq_eq (hpos i)]).tsum_le_tsum (fun i ↦ ?_)
        ((b.summable_norm_inner_sq v).mul_left wMin⁻¹)
    simp only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hwMin (hlow i)) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg wMin)) (norm_nonneg v)) hsq

/-- Basis vector `b i` viewed as an element of `b.WeightedScale ϖ hpos`. -/
noncomputable def weightedBasisElem (b : HilbertBasis ι ℝ H) (ϖ : ι → ℝ) (hpos : ∀ i, 0 < ϖ i)
    (i : ι) : b.WeightedScale ϖ hpos :=
  ⟨b i, b.memHilbertScale_basis (fun k ↦ (Real.sqrt (ϖ k))⁻¹) 1 i⟩

/-- Underlying vector of `b.weightedBasisElem ϖ hpos i` is `b i`. -/
@[simp, grind =]
theorem val_weightedBasisElem (b : HilbertBasis ι ℝ H) (ϖ : ι → ℝ) (hpos : ∀ i, 0 < ϖ i) (i : ι) :
    (b.weightedBasisElem ϖ hpos i).val = b i := rfl

/-- Squared norm of `b.weightedBasisElem ϖ hpos i` in `b.WeightedScale ϖ hpos` is $\varpi_i^{-1}$.
-/
@[simp, grind =]
theorem norm_sq_weightedBasisElem (b : HilbertBasis ι ℝ H) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    (i : ι) : ‖b.weightedBasisElem ϖ hpos i‖ ^ 2 = (ϖ i)⁻¹ := by
  rw [HilbertScale.norm_eq_hilbertScaleNorm, val_weightedBasisElem,
    b.hilbertScaleNorm_basis (inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))).le 1, Real.rpow_one,
    inv_pow, Real.sq_sqrt (hpos i).le]

end WeightedSpace

section WeightedBlockNorms

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma summable_blockOp_weighted_terms (b : HilbertBasis ι ℝ H)
    {β₁₁ β₁₂ : ι → ℝ} (h₁₁ : BddAbove (Set.range fun i ↦ |β₁₁ i|))
    (h₁₂ : BddAbove (Set.range fun i ↦ |β₁₂ i|)) {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i)
    {wMax : ℝ} (hup : ∀ i, ϖ i ≤ wMax) (η : ℝ) (x : H)
    (u : b.WeightedScale ϖ hpos) :
    Summable fun i ↦ (β₁₁ i * b.repr x i + β₁₂ i * b.repr u.val i) ^ 2 +
      η ^ 2 * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by
  obtain ⟨C₁, hC₁⟩ := h₁₁
  obtain ⟨C₂, hC₂⟩ := h₁₂
  have h1 := (b.summable_norm_inner_sq x).mul_left (2 * max C₁ 0 ^ 2)
  have h2 := u.mem.congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]
  have h2' := h2.mul_left (2 * wMax * max C₂ 0 ^ 2 + η ^ 2)
  refine Summable.of_nonneg_of_le (fun i ↦ by have := hpos i; positivity) (fun i ↦ ?_)
    (h1.add h2')
  have hβ₁ : |β₁₁ i| ≤ max C₁ 0 := (hC₁ ⟨i, rfl⟩).trans (le_max_left _ _)
  have hβ₂ : |β₁₂ i| ≤ max C₂ 0 := (hC₂ ⟨i, rfl⟩).trans (le_max_left _ _)
  have hsq₁ : (β₁₁ i * b.repr x i) ^ 2 ≤ max C₁ 0 ^ 2 * (b.repr x i) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rwa [abs_of_nonneg (le_max_right C₁ 0)])) (sq_nonneg _)
  have hsq₂ : (β₁₂ i * b.repr u.val i) ^ 2 ≤ wMax * max C₂ 0 ^ 2 *
      ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by
    have hw : 1 ≤ wMax * (ϖ i)⁻¹ := by
      rw [← mul_inv_cancel₀ (hpos i).ne']; exact mul_le_mul_of_nonneg_right (hup i)
        (inv_nonneg.2 (hpos i).le)
    have hβ₂sq : β₁₂ i ^ 2 ≤ max C₂ 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hβ₂ 2
    calc (β₁₂ i * b.repr u.val i) ^ 2
        = 1 * (β₁₂ i ^ 2 * (b.repr u.val i) ^ 2) := by ring
      _ ≤ (wMax * (ϖ i)⁻¹) * (max C₂ 0 ^ 2 * (b.repr u.val i) ^ 2) :=
          mul_le_mul hw (mul_le_mul_of_nonneg_right hβ₂sq (sq_nonneg _))
            (by have := hpos i; positivity) (by have := hpos i; positivity)
      _ = wMax * max C₂ 0 ^ 2 * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by ring
  have hcross : (β₁₁ i * b.repr x i + β₁₂ i * b.repr u.val i) ^ 2 ≤
      2 * (β₁₁ i * b.repr x i) ^ 2 + 2 * (β₁₂ i * b.repr u.val i) ^ 2 := by
    nlinarith [sq_nonneg (β₁₁ i * b.repr x i - β₁₂ i * b.repr u.val i)]
  simp only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  linarith

/-- **Exact squared operator norm of a weighted $2 \times 2$ upper-triangular diagonal block
operator** on $H \times_\varpi H$:
$$\left\|\begin{bmatrix} \mathrm{diag}(\beta_{11}) & \mathrm{diag}(\beta_{12}) \circ \Phi_\varpi \\
0 & \eta \mathrm{id} \end{bmatrix}\right\|^2 =
\frac{1}{2} \sup_p \Bigl(\beta_{11,p}^2 + \varpi_p \beta_{12,p}^2 + \eta^2 +
\sqrt{(\beta_{11,p}^2 + \varpi_p \beta_{12,p}^2 + \eta^2)^2 - 4 \beta_{11,p}^2 \eta^2}\Bigr).$$ -/
theorem opNorm_sq_blockOp_weighted_eq (b : HilbertBasis ι ℝ H)
    {β₁₁ β₁₂ : ι → ℝ} (h₁₁ : BddAbove (Set.range fun i ↦ |β₁₁ i|))
    (h₁₂ : BddAbove (Set.range fun i ↦ |β₁₂ i|))
    {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ i, wMin ≤ ϖ i) (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (η : ℝ) :
    let E := b.WeightedScale ϖ hpos
    let e := b.weightedEquiv hpos hwMin hlow hwMax hup
    let M : WithLp 2 (H × E) →L[ℝ] WithLp 2 (H × E) :=
      ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
        ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
        (η • ContinuousLinearMap.id ℝ E)
    ‖M‖ ^ 2 = ⨆ i : ι, Real.diagQuadMaxEig (β₁₁ i ^ 2) (ϖ i * β₁₂ i ^ 2) (η ^ 2) := by
  intro E e M
  set f : ι → ℝ := fun i ↦ Real.diagQuadMaxEig (β₁₁ i ^ 2) (ϖ i * β₁₂ i ^ 2) (η ^ 2)
  have hf_nonneg (i : ι) : 0 ≤ f i := by
    have := hpos i
    exact Real.diagQuadMaxEig_nonneg (sq_nonneg _) (by positivity) (sq_nonneg _)
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨C₁, hC₁⟩ := h₁₁
    obtain ⟨C₂, hC₂⟩ := h₁₂
    refine ⟨max C₁ 0 ^ 2 + wMax * max C₂ 0 ^ 2 + η ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hβ₁ : β₁₁ i ^ 2 ≤ max C₁ 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC₁ ⟨i, rfl⟩).trans (le_max_left _ _)) 2
    have hβ₂ : ϖ i * β₁₂ i ^ 2 ≤ wMax * max C₂ 0 ^ 2 := by
      have hs : β₁₂ i ^ 2 ≤ max C₂ 0 ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          ((hC₂ ⟨i, rfl⟩).trans (le_max_left _ _)) 2
      exact mul_le_mul (hup i) hs (sq_nonneg _) hwMax.le
    calc f i ≤ (β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2 + η ^ 2) := by
          have := hpos i
          have hdiscr : (β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2 + η ^ 2) ^ 2 - 4 * β₁₁ i ^ 2 * η ^ 2 ≤
              (β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2 + η ^ 2) ^ 2 :=
            sub_le_self _ (by positivity)
          have hsqrt := (Real.sqrt_le_sqrt hdiscr).trans_eq (Real.sqrt_sq (by positivity))
          dsimp [f, Real.diagQuadMaxEig]
          linarith
      _ ≤ max C₁ 0 ^ 2 + wMax * max C₂ 0 ^ 2 + η ^ 2 := by linarith
  have hsup_nonneg : 0 ≤ ⨆ i : ι, f i := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      exact (hf_nonneg i₀).trans (le_ciSup hbdd i₀)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  have hnorm_formula : ∀ z : WithLp 2 (H × E),
      ‖M z‖ ^ 2 = ∑' i : ι, ((β₁₁ i * b.repr z.fst i +
          Real.sqrt (ϖ i) * β₁₂ i * ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i)) ^ 2 +
        η ^ 2 * ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) ^ 2) := fun z ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ‖(M z).fst‖ ^ 2 =
        ∑' i, (β₁₁ i * b.repr z.fst i + β₁₂ i * b.repr z.snd.val i) ^ 2 := by
      have hrep : (M z).fst = b.diagonalCLM β₁₁ h₁₁ z.fst + b.diagonalCLM β₁₂ h₁₂ z.snd.val :=
        ContinuousLinearMap.fst_blockOp_apply _ _ _ _ z
      rw [hrep, ← b.tsum_norm_inner_sq]
      refine tsum_congr fun i ↦ ?_
      rw [← b.repr_apply_apply, map_add, FunLike.coe_add, Pi.add_apply,
        repr_diagonalCLM_apply, repr_diagonalCLM_apply, Real.norm_eq_abs, sq_abs]
    have hsnd : ‖(M z).snd‖ ^ 2 = ∑' i, η ^ 2 * ((ϖ i)⁻¹ * (b.repr z.snd.val i) ^ 2) := by
      have hrep : (M z).snd = η • z.snd := by simp [M]
      rw [hrep, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        b.norm_sq_weightedScale_eq hpos z.snd, ← tsum_mul_left]
    have hs₁ : Summable fun i ↦ (β₁₁ i * b.repr z.fst i + β₁₂ i * b.repr z.snd.val i) ^ 2 := by
      refine (b.summable_norm_inner_sq (b.diagonalCLM β₁₁ h₁₁ z.fst +
        b.diagonalCLM β₁₂ h₁₂ z.snd.val)).congr fun i ↦ ?_
      rw [← b.repr_apply_apply, map_add, FunLike.coe_add, Pi.add_apply,
        repr_diagonalCLM_apply, repr_diagonalCLM_apply, Real.norm_eq_abs, sq_abs]
    have hs₂ : Summable fun i ↦ η ^ 2 * ((ϖ i)⁻¹ * (b.repr z.snd.val i) ^ 2) :=
      (z.snd.mem.congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]).mul_left (η ^ 2)
    rw [hfst, hsnd, ← hs₁.tsum_add hs₂]
    refine tsum_congr fun i ↦ ?_
    have hsqrt_ne : Real.sqrt (ϖ i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
    have hsq_inv : ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) ^ 2 =
        (ϖ i)⁻¹ * (b.repr z.snd.val i) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (hpos i).le]
    rw [hsq_inv, show Real.sqrt (ϖ i) * β₁₂ i * ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) =
      β₁₂ i * b.repr z.snd.val i by field_simp [hsqrt_ne]]
  have hnorm_z : ∀ z : WithLp 2 (H × E),
      ‖z‖ ^ 2 = ∑' i : ι, (b.repr z.fst i ^ 2 + ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) ^ 2) :=
    fun z ↦ by
      have hfst_sum : ‖z.fst‖ ^ 2 = ∑' i : ι, b.repr z.fst i ^ 2 := by
        rw [← b.tsum_norm_inner_sq z.fst]
        exact tsum_congr fun i ↦ by rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      have hs₁' : Summable fun i ↦ b.repr z.fst i ^ 2 :=
        (b.summable_norm_inner_sq z.fst).congr fun i ↦ by
          rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      have hs₂ := z.snd.mem.congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]
      rw [WithLp.prod_norm_sq_eq_of_L2, hfst_sum, b.norm_sq_weightedScale_eq hpos z.snd,
        ← hs₁'.tsum_add hs₂]
      refine tsum_congr fun i ↦ ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (hpos i).le]
  apply le_antisymm
  · have hM_le : ‖M‖ ≤ Real.sqrt (⨆ i : ι, f i) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
      have hsq_le : ‖M z‖ ^ 2 ≤ (Real.sqrt (⨆ i : ι, f i) * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsup_nonneg, hnorm_formula z, hnorm_z z, ← tsum_mul_left]
        have hsR : Summable fun i ↦ (⨆ j : ι, f j) *
            (b.repr z.fst i ^ 2 + ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) ^ 2) := by
          have hs₁ : Summable fun i ↦ b.repr z.fst i ^ 2 := by
            simpa [← b.repr_apply_apply] using b.summable_norm_inner_sq z.fst
          have hs₂ : Summable fun i ↦ ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) ^ 2 := by
            simpa [mul_pow, inv_pow, Real.sq_sqrt (hpos _).le] using
              (z.snd.mem.congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)])
          exact (hs₁.add hs₂).mul_left _
        have hsL : Summable fun i ↦ (β₁₁ i * b.repr z.fst i +
              Real.sqrt (ϖ i) * β₁₂ i * ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i)) ^ 2 +
            η ^ 2 * ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) ^ 2 := by
          refine (b.summable_blockOp_weighted_terms h₁₁ h₁₂ hpos hup η z.fst z.snd).congr
            fun i ↦ ?_
          have hsqrt_ne : Real.sqrt (ϖ i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
          rw [mul_pow, inv_pow, Real.sq_sqrt (hpos i).le,
            show Real.sqrt (ϖ i) * β₁₂ i * ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i) =
              β₁₂ i * b.repr z.snd.val i by field_simp [hsqrt_ne]]
        refine hsL.tsum_le_tsum (fun i ↦ ?_) hsR
        have := hpos i
        have hq := Real.diagQuadForm_le_diagQuadMaxEig (β₁₁ i) (β₁₂ i) η (hpos i).le
          (b.repr z.fst i) ((Real.sqrt (ϖ i))⁻¹ * b.repr z.snd.val i)
        have hfi : f i ≤ ⨆ j : ι, f j := le_ciSup hbdd i
        exact hq.trans (mul_le_mul_of_nonneg_right hfi (by positivity))
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))
        hsq_le
    calc ‖M‖ ^ 2 ≤ Real.sqrt (⨆ i : ι, f i) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg M) hM_le 2
      _ = ⨆ i : ι, f i := Real.sq_sqrt hsup_nonneg
  · by_cases hne : Nonempty ι
    · refine ciSup_le fun i ↦ ?_
      classical
      obtain ⟨x₀, y₀, hxy, heq⟩ :=
        Real.exists_unit_diagQuadForm_eq_diagQuadMaxEig (β₁₁ i) (β₁₂ i) η (hpos i).le
      let z : WithLp 2 (H × E) :=
        WithLp.toLp 2 (x₀ • b i, (Real.sqrt (ϖ i) * y₀) • b.weightedBasisElem ϖ hpos i)
      have hz_fst (j : ι) : b.repr z.fst j = x₀ * if j = i then 1 else 0 := by
        change b.repr (x₀ • b i) j = _
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self,
          lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
      have hz_snd (j : ι) : (Real.sqrt (ϖ j))⁻¹ * b.repr z.snd.val j =
          y₀ * if j = i then 1 else 0 := by
        change (Real.sqrt (ϖ j))⁻¹ * b.repr ((Real.sqrt (ϖ i) * y₀) • b i) j = _
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self,
          lp.single_apply, Pi.single_apply]
        split_ifs with hj
        · subst hj
          have hsqrt_ne : Real.sqrt (ϖ j) ≠ 0 := (Real.sqrt_pos.2 (hpos j)).ne'
          field_simp [hsqrt_ne]
        · simp
      have hz_norm : ‖z‖ ^ 2 = 1 := by
        rw [hnorm_z z]
        have hterm : (fun j : ι ↦ b.repr z.fst j ^ 2 +
              ((Real.sqrt (ϖ j))⁻¹ * b.repr z.snd.val j) ^ 2) =
            fun j : ι ↦ if j = i then 1 else 0 := by
          ext j
          rw [hz_fst j, hz_snd j]
          split_ifs
          · simpa only [mul_one] using hxy
          · simp
        rw [hterm, tsum_ite_eq]
      have hMz_norm : ‖M z‖ ^ 2 = f i := by
        rw [hnorm_formula z]
        have hterm : (fun j : ι ↦ (β₁₁ j * b.repr z.fst j +
                Real.sqrt (ϖ j) * β₁₂ j * ((Real.sqrt (ϖ j))⁻¹ * b.repr z.snd.val j)) ^ 2 +
              η ^ 2 * ((Real.sqrt (ϖ j))⁻¹ * b.repr z.snd.val j) ^ 2) =
            fun j : ι ↦ if j = i then f i else 0 := by
          ext j
          rw [hz_fst j, hz_snd j]
          split_ifs with hj
          · subst hj
            simp only [mul_one]
            exact heq
          · simp
        rw [hterm, tsum_ite_eq]
      have hle := M.le_opNorm z
      have hsq : ‖M z‖ ^ 2 ≤ (‖M‖ * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [mul_pow, hz_norm, mul_one, hMz_norm] at hsq
      exact hsq
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp

/-- **Exact squared operator norm of the projected row block operator**
$\bigl[\mathrm{diag}(\beta_{11}) \;\; \mathrm{diag}(\beta_{12}) \circ \Phi_\varpi\bigr] :
H \times_\varpi H \to H$, equal to $\sup_p (\beta_{11,p}^2 + \varpi_p \beta_{12,p}^2)$ and bounded
above by the full block norm squared. -/
theorem opNorm_sq_fstL_comp_blockOp_weighted_eq (b : HilbertBasis ι ℝ H)
    {β₁₁ β₁₂ : ι → ℝ} (h₁₁ : BddAbove (Set.range fun i ↦ |β₁₁ i|))
    (h₁₂ : BddAbove (Set.range fun i ↦ |β₁₂ i|))
    {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ i, wMin ≤ ϖ i) (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (η : ℝ) :
    let E := b.WeightedScale ϖ hpos
    let e := b.weightedEquiv hpos hwMin hlow hwMax hup
    let M : WithLp 2 (H × E) →L[ℝ] WithLp 2 (H × E) :=
      ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
        ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
        (η • ContinuousLinearMap.id ℝ E)
    ‖(WithLp.fstL 2 ℝ H E).comp M‖ ^ 2 = ⨆ i : ι, (β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2) ∧
      (⨆ i : ι, (β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2)) ≤ ‖M‖ ^ 2 := by
  intro E e M
  have hcomp_eq : (WithLp.fstL 2 ℝ H E).comp M =
      (WithLp.fstL 2 ℝ H E).comp (ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
        ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
        ((0 : ℝ) • ContinuousLinearMap.id ℝ E)) := by
    ext z; rfl
  have hη0 : ‖ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
      ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
      ((0 : ℝ) • ContinuousLinearMap.id ℝ E)‖ =
      ‖(WithLp.fstL 2 ℝ H E).comp M‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      have h0 : ‖ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
          ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
          ((0 : ℝ) • ContinuousLinearMap.id ℝ E) z‖ = ‖(WithLp.fstL 2 ℝ H E).comp M z‖ := by
        have hsq : ‖ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
            ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
            ((0 : ℝ) • ContinuousLinearMap.id ℝ E) z‖ ^ 2 =
            ‖(WithLp.fstL 2 ℝ H E).comp M z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [M]
        nlinarith [norm_nonneg (ContinuousLinearMap.blockOp (b.diagonalCLM β₁₁ h₁₁)
          ((b.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
          ((0 : ℝ) • ContinuousLinearMap.id ℝ E) z),
          norm_nonneg ((WithLp.fstL 2 ℝ H E).comp M z)]
      rw [h0]
      exact ContinuousLinearMap.le_opNorm _ _
    · rw [hcomp_eq]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_of_le_one_left (norm_nonneg _) (WithLp.norm_fstL_le_one 2 ℝ H E)
  have hmain := b.opNorm_sq_blockOp_weighted_eq h₁₁ h₁₂ hpos hwMin hlow hwMax hup 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hmain
  have hdiag : ∀ i : ι, Real.diagQuadMaxEig (β₁₁ i ^ 2) (ϖ i * β₁₂ i ^ 2) 0 =
      β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2 := fun i ↦ by
    have := hpos i
    exact Real.diagQuadMaxEig_zero_right (by positivity)
  have hproj_eq : ‖(WithLp.fstL 2 ℝ H E).comp M‖ ^ 2 = ⨆ i : ι, (β₁₁ i ^ 2 + ϖ i * β₁₂ i ^ 2) := by
    rw [← hη0, hmain]
    congr 1; ext i; exact hdiag i
  refine ⟨hproj_eq, ?_⟩
  rw [← hproj_eq]
  have hnorm_le : ‖(WithLp.fstL 2 ℝ H E).comp M‖ ≤ ‖M‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg M) (WithLp.norm_fstL_le_one 2 ℝ H E))
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- **Exact squared operator norm of a weighted $2 \times 1$ SISO column block operator**
$\begin{bmatrix} \mathrm{diag}(\psi) \circ \Phi_\varpi \\ \eta \mathrm{id} \end{bmatrix} :
H_\varpi \to H \times_\varpi H$:
equal to $\sup_p (\varpi_p \psi_p^2 + \eta^2)$ in general, and $(\sup_p \varpi_p \psi_p^2) +
\eta^2$ whenever $\iota$ is nonempty. -/
theorem opNorm_sq_blockColOp_weighted_eq (b : HilbertBasis ι ℝ H)
    {ψ : ι → ℝ} (hψ : BddAbove (Set.range fun i ↦ |ψ i|))
    {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ i, wMin ≤ ϖ i) (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (η : ℝ) :
    let E := b.WeightedScale ϖ hpos
    let e := b.weightedEquiv hpos hwMin hlow hwMax hup
    let M : E →L[ℝ] WithLp 2 (H × E) :=
      (WithLp.inlL 2 ℝ H E).comp ((b.diagonalCLM ψ hψ).comp e.toContinuousLinearMap) +
        (WithLp.inrL 2 ℝ H E).comp (η • ContinuousLinearMap.id ℝ E)
    ‖M‖ ^ 2 = ⨆ i : ι, (ϖ i * ψ i ^ 2 + η ^ 2) := by
  intro E e M
  set f : ι → ℝ := fun i ↦ ϖ i * ψ i ^ 2 + η ^ 2
  have hf_nonneg (i : ι) : 0 ≤ f i := by have := hpos i; dsimp [f]; positivity
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨C, hC⟩ := hψ
    refine ⟨wMax * max C 0 ^ 2 + η ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hψsq : ψ i ^ 2 ≤ max C 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC ⟨i, rfl⟩).trans (le_max_left _ _)) 2
    exact add_le_add (mul_le_mul (hup i) hψsq (sq_nonneg _) hwMax.le) le_rfl
  have hsup_nonneg : 0 ≤ ⨆ i : ι, f i := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne; exact (hf_nonneg i₀).trans (le_ciSup hbdd i₀)
    · have : IsEmpty ι := not_nonempty_iff.mp hne; simp
  have hMz_sq : ∀ u : E, ‖M u‖ ^ 2 = ∑' i : ι, f i * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := fun u ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ‖(M u).fst‖ ^ 2 = ∑' i, (ϖ i * ψ i ^ 2) * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by
      have h1 : (M u).fst = b.diagonalCLM ψ hψ u.val := by
        simp [M, WithLp.inlL_apply, WithLp.inrL_apply]
        rfl
      rw [h1, b.norm_sq_diagonalCLM_apply ψ hψ u.val]
      refine tsum_congr fun i ↦ ?_
      have hne : ϖ i ≠ 0 := (hpos i).ne'
      field_simp [hne]
    have hsnd : ‖(M u).snd‖ ^ 2 = ∑' i, η ^ 2 * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by
      have h2 : (M u).snd = η • u := by
        simp [M, WithLp.inlL_apply, WithLp.inrL_apply]
      rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, b.norm_sq_weightedScale_eq hpos u,
        ← tsum_mul_left]
    have hu_summ : Summable fun i ↦ (ϖ i)⁻¹ * (b.repr u.val i) ^ 2 :=
      u.mem.congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]
    have hs1 : Summable fun i ↦ (ϖ i * ψ i ^ 2) * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by
      obtain ⟨C, hC⟩ := hψ
      refine Summable.of_nonneg_of_le (fun i ↦ by have := hpos i; positivity) (fun i ↦ ?_)
        (hu_summ.mul_left (wMax * max C 0 ^ 2))
      have hψsq : ψ i ^ 2 ≤ max C 0 ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          ((hC ⟨i, rfl⟩).trans (le_max_left _ _)) 2
      have := hpos i
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hup i) hψsq (sq_nonneg _) hwMax.le) (by positivity)
    have hs2 : Summable fun i ↦ η ^ 2 * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) :=
      hu_summ.mul_left (η ^ 2)
    rw [hfst, hsnd, ← hs1.tsum_add hs2]
    exact tsum_congr fun i ↦ by dsimp [f]; ring
  apply le_antisymm
  · have hM_le : ‖M‖ ≤ Real.sqrt (⨆ i : ι, f i) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
      have hsq : ‖M u‖ ^ 2 ≤ (Real.sqrt (⨆ i : ι, f i) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsup_nonneg, hMz_sq u, b.norm_sq_weightedScale_eq hpos u,
          ← tsum_mul_left]
        have hu_summ : Summable fun i ↦ (ϖ i)⁻¹ * (b.repr u.val i) ^ 2 :=
          u.mem.congr fun i ↦ by rw [inv_sqrt_sq_eq (hpos i)]
        have hsL : Summable fun i ↦ f i * ((ϖ i)⁻¹ * (b.repr u.val i) ^ 2) := by
          refine Summable.of_nonneg_of_le (fun i ↦ by have := hpos i; positivity) (fun i ↦ ?_)
            (hu_summ.mul_left (⨆ j : ι, f j))
          have := hpos i
          exact mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (by positivity)
        exact hsL.tsum_le_tsum (fun i ↦ by
          have := hpos i; exact mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (by positivity))
          (hu_summ.mul_left _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
        hsq
    calc ‖M‖ ^ 2 ≤ Real.sqrt (⨆ i : ι, f i) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg M) hM_le 2
      _ = ⨆ i : ι, f i := Real.sq_sqrt hsup_nonneg
  · by_cases hne : Nonempty ι
    · refine ciSup_le fun i ↦ ?_
      classical
      set v : E := b.weightedBasisElem ϖ hpos i
      have hv_pos : 0 < ‖v‖ ^ 2 := by
        rw [b.norm_sq_weightedBasisElem]; exact inv_pos.2 (hpos i)
      have hMv : ‖M v‖ ^ 2 = f i * ‖v‖ ^ 2 := by
        rw [hMz_sq v, b.norm_sq_weightedBasisElem]
        have hterm : (fun j : ι ↦ f j * ((ϖ j)⁻¹ * (b.repr v.val j) ^ 2)) =
            fun j : ι ↦ if j = i then f i * (ϖ i)⁻¹ else 0 := by
          ext j
          change f j * ((ϖ j)⁻¹ * (b.repr (b i) j) ^ 2) = _
          simp only [b.repr_self, lp.single_apply, Pi.single_apply]
          split_ifs with hj
          · subst hj; simp
          · simp
        rw [hterm, tsum_ite_eq]
      have hle := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm v) 2
      rw [mul_pow, hMv] at hle
      exact le_of_mul_le_mul_right hle hv_pos
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp

/-- Nonempty-index form of `opNorm_sq_blockColOp_weighted_eq`:
$\|M\|^2 = (\sup_p \varpi_p \psi_p^2) + \eta^2$. -/
theorem opNorm_sq_blockColOp_weighted_eq_add [Nonempty ι] (b : HilbertBasis ι ℝ H)
    {ψ : ι → ℝ} (hψ : BddAbove (Set.range fun i ↦ |ψ i|))
    {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ i, wMin ≤ ϖ i) (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) (η : ℝ) :
    let E := b.WeightedScale ϖ hpos
    let e := b.weightedEquiv hpos hwMin hlow hwMax hup
    let M : E →L[ℝ] WithLp 2 (H × E) :=
      (WithLp.inlL 2 ℝ H E).comp ((b.diagonalCLM ψ hψ).comp e.toContinuousLinearMap) +
        (WithLp.inrL 2 ℝ H E).comp (η • ContinuousLinearMap.id ℝ E)
    ‖M‖ ^ 2 = (⨆ i : ι, ϖ i * ψ i ^ 2) + η ^ 2 := by
  intro E e M
  rw [b.opNorm_sq_blockColOp_weighted_eq hψ hpos hwMin hlow hwMax hup η]
  obtain ⟨C, hC⟩ := hψ
  have hbdd : BddAbove (Set.range fun i : ι ↦ ϖ i * ψ i ^ 2) := by
    refine ⟨wMax * max C 0 ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hψsq : ψ i ^ 2 ≤ max C 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC ⟨i, rfl⟩).trans (le_max_left _ _)) 2
    exact mul_le_mul (hup i) hψsq (sq_nonneg _) hwMax.le
  have hbdd' : BddAbove (Set.range fun i : ι ↦ ϖ i * ψ i ^ 2 + η ^ 2) := by
    refine ⟨wMax * max C 0 ^ 2 + η ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hψsq : ψ i ^ 2 ≤ max C 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC ⟨i, rfl⟩).trans (le_max_left _ _)) 2
    exact add_le_add (mul_le_mul (hup i) hψsq (sq_nonneg _) hwMax.le) le_rfl
  exact le_antisymm
    (ciSup_le fun i ↦ add_le_add (le_ciSup hbdd i) le_rfl)
    (le_sub_iff_add_le.mp (ciSup_le fun i ↦
      le_sub_iff_add_le.mpr (le_ciSup hbdd' i)))

/-- **Exact squared operator norm of a weighted SISO diagonal operator**
$\mathrm{diag}(\psi) \circ \Phi_\varpi : H_\varpi \to H$, equal to $\sup_p \varpi_p \psi_p^2$. -/
theorem opNorm_sq_diagonalCLM_comp_weightedEquiv_eq (b : HilbertBasis ι ℝ H)
    {ψ : ι → ℝ} (hψ : BddAbove (Set.range fun i ↦ |ψ i|))
    {ϖ : ι → ℝ} (hpos : ∀ i, 0 < ϖ i) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ i, wMin ≤ ϖ i) (hwMax : 0 < wMax) (hup : ∀ i, ϖ i ≤ wMax) :
    let e := b.weightedEquiv hpos hwMin hlow hwMax hup
    ‖(b.diagonalCLM ψ hψ).comp e.toContinuousLinearMap‖ ^ 2 = ⨆ i : ι, ϖ i * ψ i ^ 2 := by
  intro e
  set L := (b.diagonalCLM ψ hψ).comp e.toContinuousLinearMap
  have hcol := b.opNorm_sq_blockColOp_weighted_eq hψ hpos hwMin hlow hwMax hup 0
  set E := b.WeightedScale ϖ hpos
  set M := (WithLp.inlL 2 ℝ H E).comp L +
    (WithLp.inrL 2 ℝ H E).comp ((0 : ℝ) • ContinuousLinearMap.id ℝ E)
  have hnorm_eq : ∀ u : E, ‖M u‖ = ‖L u‖ := fun u ↦ by
    have hsq : ‖M u‖ ^ 2 = ‖L u‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [M, L, WithLp.inlL_apply]
    nlinarith [norm_nonneg (M u), norm_nonneg (L u)]
  have hML : ‖M‖ = ‖L‖ := by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun u ↦ (hnorm_eq u).le.trans
        (L.le_opNorm u))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ (hnorm_eq u).symm.le.trans
        (M.le_opNorm u))
  have hcol' : ‖M‖ ^ 2 = ⨆ i : ι, ϖ i * ψ i ^ 2 := by
    simpa [M, L] using hcol
  rwa [hML] at hcol'

end WeightedBlockNorms

section Witnesses

/-- Concrete nontrivial witness on `lp (fun _ : ℕ ↦ ℝ) 2` (`stdL2Basis`) with weights
$\varpi_n = 1 + 1/(n+1)$ ($1 \le \varpi_n \le 2$): exact formulas for
`opNorm_sq_blockOp_weighted_eq`, `opNorm_sq_fstL_comp_blockOp_weighted_eq`, and
`opNorm_sq_diagonalCLM_comp_weightedEquiv_eq` evaluated on concrete bounded sequences. -/
theorem weightedDiagonalBlock_stdL2_witness :
    let ϖ : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    let hpos : ∀ n, 0 < ϖ n := fun n ↦ by positivity
    let hlow : ∀ n, (1 : ℝ) ≤ ϖ n := fun n ↦ by
      dsimp [ϖ]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    let hup : ∀ n, ϖ n ≤ 2 := fun n ↦ by
      dsimp [ϖ]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith
    let β₁₁ : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 2 else 0
    let β₁₂ : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 2 else 0
    let h₁₁ : BddAbove (Set.range fun n ↦ |β₁₁ n|) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; dsimp [β₁₁]; split_ifs <;> norm_num⟩
    let h₁₂ : BddAbove (Set.range fun n ↦ |β₁₂ n|) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; dsimp [β₁₂]; split_ifs <;> norm_num⟩
    let e := stdL2Basis.weightedEquiv hpos zero_lt_one hlow zero_lt_two hup
    let M := ContinuousLinearMap.blockOp (stdL2Basis.diagonalCLM β₁₁ h₁₁)
      ((stdL2Basis.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap) 0
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (stdL2Basis.WeightedScale ϖ hpos))
    ‖M‖ ^ 2 = (2 + Real.sqrt 3) / 4 ∧
      ‖(WithLp.fstL 2 ℝ _ _).comp M‖ ^ 2 = 3 / 4 ∧
      ‖(stdL2Basis.diagonalCLM β₁₂ h₁₂).comp e.toContinuousLinearMap‖ ^ 2 = 1 / 2 := by
  intro ϖ hpos hlow hup β₁₁ β₁₂ h₁₁ h₁₂ e M
  have h1 := stdL2Basis.opNorm_sq_blockOp_weighted_eq h₁₁ h₁₂ hpos zero_lt_one hlow zero_lt_two hup
    (1 / 2)
  have h2 := (stdL2Basis.opNorm_sq_fstL_comp_blockOp_weighted_eq h₁₁ h₁₂ hpos zero_lt_one hlow
    zero_lt_two hup (1 / 2)).1
  have h3 := stdL2Basis.opNorm_sq_diagonalCLM_comp_weightedEquiv_eq h₁₂ hpos zero_lt_one hlow
    zero_lt_two hup
  have hval0 : Real.diagQuadMaxEig (β₁₁ 0 ^ 2) (ϖ 0 * β₁₂ 0 ^ 2) ((1 / 2 : ℝ) ^ 2) =
      (2 + Real.sqrt 3) / 4 := by
    rw [Real.diagQuadMaxEig_def]
    simp only [β₁₁, β₁₂, ϖ, ↓reduceIte, Nat.cast_zero, zero_add, div_one]
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    have hsqrt : Real.sqrt (((1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) ^ 2 + (1 / 2) ^ 2) ^ 2 -
        4 * (1 / 2) ^ 2 * (1 / 2) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (((1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) ^ 2 + (1 / 2) ^ 2) ^ 2 -
          4 * (1 / 2) ^ 2 * (1 / 2) ^ 2 : ℝ) = 3 / 4 by norm_num,
        Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  have hvaln : ∀ n : ℕ, n ≠ 0 →
      Real.diagQuadMaxEig (β₁₁ n ^ 2) (ϖ n * β₁₂ n ^ 2) ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
    intro n hn
    rw [Real.diagQuadMaxEig_def]
    simp only [β₁₁, β₁₂, hn, ↓reduceIte]
    rw [show ((0 ^ 2 + ϖ n * 0 ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2 -
        4 * 0 ^ 2 * (1 / 2) ^ 2 : ℝ) = (1 / 4) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hbdd1 : BddAbove (Set.range fun n : ℕ ↦
      Real.diagQuadMaxEig (β₁₁ n ^ 2) (ϖ n * β₁₂ n ^ 2) ((1 / 2 : ℝ) ^ 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    by_cases hn : n = 0
    · subst hn; rw [hval0]
      have hle2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    · rw [hvaln n hn]; norm_num
  have hsup1 : (⨆ n : ℕ, Real.diagQuadMaxEig (β₁₁ n ^ 2) (ϖ n * β₁₂ n ^ 2) ((1 / 2 : ℝ) ^ 2)) =
      (2 + Real.sqrt 3) / 4 := by
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · by_cases hn : n = 0
      · subst hn; exact hval0.le
      · rw [hvaln n hn]
        have hpos_s : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
        linarith
    · rw [← hval0]
      exact le_ciSup hbdd1 0
  have hsup2 : (⨆ n : ℕ, β₁₁ n ^ 2 + ϖ n * β₁₂ n ^ 2) = 3 / 4 := by
    have hbdd2 : BddAbove (Set.range fun n : ℕ ↦ β₁₁ n ^ 2 + ϖ n * β₁₂ n ^ 2) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : n = 0
      · subst hn; simp [β₁₁, β₁₂, ϖ]; norm_num
      · simp [β₁₁, β₁₂, hn]
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp [β₁₁, β₁₂, ϖ]; norm_num
      · simp [β₁₁, β₁₂, hn]; norm_num
    · have h0 : β₁₁ 0 ^ 2 + ϖ 0 * β₁₂ 0 ^ 2 = 3 / 4 := by simp [β₁₁, β₁₂, ϖ]; norm_num
      rw [← h0]
      exact le_ciSup hbdd2 0
  have hsup3 : (⨆ n : ℕ, ϖ n * β₁₂ n ^ 2) = 1 / 2 := by
    have hbdd3 : BddAbove (Set.range fun n : ℕ ↦ ϖ n * β₁₂ n ^ 2) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : n = 0
      · subst hn; simp [β₁₂, ϖ]; norm_num
      · simp [β₁₂, hn]
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp [β₁₂, ϖ]; norm_num
      · simp [β₁₂, hn]
    · have h0 : ϖ 0 * β₁₂ 0 ^ 2 = 1 / 2 := by simp [β₁₂, ϖ]; norm_num
      rw [← h0]
      exact le_ciSup hbdd3 0
  exact ⟨h1.trans hsup1, h2.trans hsup2, h3.trans hsup3⟩

/-- Weight sensitivity witness: changing the weight $\varpi$ strictly changes the weighted block
operator norm (from $1/2$ at $\varpi \equiv 1$ to $1$ at $\varpi \equiv 4$ for
$\beta_{11} = 0, \beta_{12} = 1/2, \eta = 0$). -/
theorem weightedBlockOp_stdL2_nonisometric_witness :
    let β₁₁ : ℕ → ℝ := fun _ ↦ 0
    let β₁₂ : ℕ → ℝ := fun _ ↦ 1 / 2
    let h₁₁ : BddAbove (Set.range fun n ↦ |β₁₁ n|) := ⟨0, by rintro _ ⟨n, rfl⟩; simp [β₁₁]⟩
    let h₁₂ : BddAbove (Set.range fun n ↦ |β₁₂ n|) := ⟨1, by rintro _ ⟨n, rfl⟩; norm_num [β₁₂]⟩
    let e₁ := stdL2Basis.weightedEquiv (ϖ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      zero_lt_one (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl)
    let e₄ := stdL2Basis.weightedEquiv (ϖ := fun _ ↦ (4 : ℝ)) (fun _ ↦ by norm_num)
      zero_lt_one (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ le_rfl)
    let M₁ := ContinuousLinearMap.blockOp (stdL2Basis.diagonalCLM β₁₁ h₁₁)
      ((stdL2Basis.diagonalCLM β₁₂ h₁₂).comp e₁.toContinuousLinearMap) 0
      ((0 : ℝ) • ContinuousLinearMap.id ℝ (stdL2Basis.WeightedScale (fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one)))
    let M₄ := ContinuousLinearMap.blockOp (stdL2Basis.diagonalCLM β₁₁ h₁₁)
      ((stdL2Basis.diagonalCLM β₁₂ h₁₂).comp e₄.toContinuousLinearMap) 0
      ((0 : ℝ) • ContinuousLinearMap.id ℝ (stdL2Basis.WeightedScale (fun _ ↦ (4 : ℝ))
        (fun _ ↦ by norm_num)))
    ‖M₁‖ ^ 2 = 1 / 4 ∧ ‖M₄‖ ^ 2 = 1 := by
  intro β₁₁ β₁₂ h₁₁ h₁₂ e₁ e₄ M₁ M₄
  have h1 := stdL2Basis.opNorm_sq_blockOp_weighted_eq h₁₁ h₁₂ (ϖ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) zero_lt_one (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl) 0
  have h4 := stdL2Basis.opNorm_sq_blockOp_weighted_eq h₁₁ h₁₂ (ϖ := fun _ ↦ (4 : ℝ))
    (fun _ ↦ by norm_num) zero_lt_one (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ le_rfl) 0
  have hsup1 : (⨆ i : ℕ, Real.diagQuadMaxEig (β₁₁ i ^ 2) (1 * β₁₂ i ^ 2) ((0 : ℝ) ^ 2)) =
      1 / 4 := by
    have hconst : (fun i : ℕ ↦ Real.diagQuadMaxEig (β₁₁ i ^ 2) (1 * β₁₂ i ^ 2) ((0 : ℝ) ^ 2)) =
        fun _ ↦ (1 / 4 : ℝ) := by
      ext i
      simp only [β₁₁, β₁₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_mul,
        Real.diagQuadMaxEig_zero_right (show (0 : ℝ) ≤ 0 + (1 / 2 : ℝ) ^ 2 by positivity)]
      norm_num
    rw [hconst, ciSup_const]
  have hsup4 : (⨆ i : ℕ, Real.diagQuadMaxEig (β₁₁ i ^ 2) (4 * β₁₂ i ^ 2) ((0 : ℝ) ^ 2)) =
      1 := by
    have hconst : (fun i : ℕ ↦ Real.diagQuadMaxEig (β₁₁ i ^ 2) (4 * β₁₂ i ^ 2) ((0 : ℝ) ^ 2)) =
        fun _ ↦ (1 : ℝ) := by
      ext i
      simp only [β₁₁, β₁₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Real.diagQuadMaxEig_zero_right (show (0 : ℝ) ≤ 0 + 4 * (1 / 2 : ℝ) ^ 2 by positivity)]
      norm_num
    rw [hconst, ciSup_const]
  exact ⟨h1.trans hsup1, h4.trans hsup4⟩

end Witnesses

end HilbertBasis

end
