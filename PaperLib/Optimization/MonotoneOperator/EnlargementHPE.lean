module

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

/-!
# $\varepsilon$-Enlargements, Transportation Formula, and Large-Step Under-Relaxed HPE

Burachik–Iusem–Svaiter $\varepsilon$-enlargements of set-valued operators, the Burachik–Svaiter
transportation formula for ergodic averages, and quantitative pointwise and ergodic iteration
complexity bounds for the large-step under-relaxed Hybrid Proximal Extragradient (HPE) framework on
real inner product spaces:

- **Burachik–Iusem–Svaiter $\varepsilon$-enlargements**: `enlargement` $T^\varepsilon(x)$,
  monotonicity in $\varepsilon$, graph inclusion $T(x) \subseteq T^\varepsilon(x)$ for monotone $T$
  and $\varepsilon \ge 0$, zero-tolerance agreement $T^0(x) = T(x)$ for maximally monotone $T$,
  closedness and convexity of $T^\varepsilon(x)$, and antitonicity with respect to graph inclusion.
- **Burachik–Svaiter transportation formula**: finite weighted ergodic primal points
  (`ergodicPoint`), dual averages (`ergodicDual`), and transportation tolerances (`ergodicError`),
  proving $v_a \in T^{\varepsilon_a}(y_a)$ unconditionally for arbitrary set-valued $T$,
  nonnegativity $\varepsilon_a \ge 0$ when $T$ is monotone and $(y_i, v_i) \in \mathrm{gra}(T)$
  with $\varepsilon_i \ge 0$, and convex-set membership for `ergodicPoint`.
- **Large-step under-relaxed HPE framework**: single-step predicate `IsRelaxedHPEStep` and
  $N$-step large-step execution predicate `IsLargeStepRelaxedHPE`, establishing the exact three-term
  norm-square identity, Fejér descent, boundedness of auxiliary iterates $\|y_i - z\| \le
  \|x_{\mathrm{prev}} - z\| / \sqrt{1 - \sigma^2}$, $\ell^2$ summability of proximal displacements,
  positivity of initial distance to $\mathrm{zer}(T)$ for $N \ge 1$, the $O(1 / k)$ pointwise best
  residual bound, the $\Omega(k^{3/2})$ cumulative stepsize lower bound via Hölder's inequality
  with exponents $(3/2, 3)$, and the $O(k^{-3/2})$ ergodic residual and enlargement-error bounds
  with respect to both individual zeros $z \in \mathrm{zer}(T)$ and `Metric.infDist (x 0)
  (zeroSet T)`.
- **Nontrivial witnesses**: strict enlargement witness $v \in (\mathrm{Id})^\varepsilon(0) \setminus
  \mathrm{Id}(0)$ for $\varepsilon > 0$ and a concrete nontrivial `IsLargeStepRelaxedHPE` trajectory
  on any nontrivial real inner product space.

## Main declarations

- Enlargement: `MonotoneOperator.enlargement`, `MonotoneOperator.enlargement_def`,
  `MonotoneOperator.mem_enlargement_iff`, `MonotoneOperator.enlargement_mono`,
  `MonotoneOperator.subset_enlargement_of_isSetMonotone`,
  `MonotoneOperator.enlargement_zero_eq_of_isMaximalMonotone`,
  `MonotoneOperator.isClosed_enlargement`, `MonotoneOperator.convex_enlargement`,
  `MonotoneOperator.enlargement_antitone_op`.
- Transportation formula: `MonotoneOperator.ergodicPoint`, `MonotoneOperator.ergodicPoint_def`,
  `MonotoneOperator.ergodicDual`, `MonotoneOperator.ergodicDual_def`,
  `MonotoneOperator.ergodicError`, `MonotoneOperator.ergodicError_def`,
  `MonotoneOperator.sum_smul_sub_ergodicPoint`, `MonotoneOperator.ergodicError_eq_sum_inner`,
  `MonotoneOperator.ergodicDual_mem_enlargement`, `MonotoneOperator.ergodicError_nonneg_of_mem`,
  `MonotoneOperator.ergodicPoint_mem_of_convex`.
- Large-step relaxed HPE: `MonotoneOperator.IsRelaxedHPEStep`,
  `MonotoneOperator.isRelaxedHPEStep_def`, `MonotoneOperator.isRelaxedHPEStep_iff`,
  `MonotoneOperator.IsLargeStepRelaxedHPE`, `MonotoneOperator.isLargeStepRelaxedHPE_def`,
  `MonotoneOperator.isLargeStepRelaxedHPE_iff`, `MonotoneOperator.relaxedHPEStep_norm_sq_sub`,
  `MonotoneOperator.relaxedHPEStep_descent`, `MonotoneOperator.relaxedHPEStep_norm_le`,
  `MonotoneOperator.relaxedHPEStep_norm_y_sub_le`, `MonotoneOperator.largeStepRelaxedHPE_norm_le`,
  `MonotoneOperator.largeStepRelaxedHPE_sum_norm_sq_le`,
  `MonotoneOperator.largeStepRelaxedHPE_norm_pos`,
  `MonotoneOperator.largeStepRelaxedHPE_infDist_pos`,
  `MonotoneOperator.largeStepRelaxedHPE_exists_norm_le`,
  `MonotoneOperator.largeStepRelaxedHPE_sum_lam_ge`,
  `MonotoneOperator.largeStepRelaxedHPE_ergodic`,
  `MonotoneOperator.largeStepRelaxedHPE_exists_norm_le_infDist`,
  `MonotoneOperator.largeStepRelaxedHPE_ergodic_infDist`.
- Witnesses: `MonotoneOperator.exists_nontrivial_mem_enlargement_not_mem`,
  `MonotoneOperator.exists_nontrivial_largeStepRelaxedHPE`.

## References

* M. Marques Alves, João M. Pereira, Benar F. Svaiter, *A search-free $O(1/k^{3/2})$ homotopy
  inexact proximal-Newton extragradient algorithm for monotone variational inequalities*,
  arXiv:2308.05887 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### 1. Burachik–Iusem–Svaiter $\varepsilon$-Enlargement -/

section Enlargement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Burachik–Iusem–Svaiter $\varepsilon$-enlargement $T^\varepsilon(x)$ of a set-valued
operator $T : H \to \mathcal{P}(H)$, consisting of all $v \in H$ such that
$\langle x - y, v - w \rangle \ge -\varepsilon$ for all $(y, w) \in \mathrm{gra}(T)$. -/
def enlargement (ε : ℝ) (T : H → Set H) (x : H) : Set H :=
  {v | ∀ ⦃y w : H⦄, w ∈ T y → -ε ≤ ⟪x - y, v - w⟫_ℝ}

/-- Definitional unfolding of `MonotoneOperator.enlargement`. -/
theorem enlargement_def (ε : ℝ) (T : H → Set H) (x : H) :
    enlargement ε T x = {v | ∀ ⦃y w : H⦄, w ∈ T y → -ε ≤ ⟪x - y, v - w⟫_ℝ} := rfl

/-- Membership characterization for `MonotoneOperator.enlargement`. -/
@[simp, grind =]
theorem mem_enlargement_iff {ε : ℝ} {T : H → Set H} {x v : H} :
    v ∈ enlargement ε T x ↔ ∀ ⦃y w : H⦄, w ∈ T y → -ε ≤ ⟪x - y, v - w⟫_ℝ := Iff.rfl

/-- The $\varepsilon$-enlargement is monotone with respect to the tolerance $\varepsilon$. -/
theorem enlargement_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {T : H → Set H} {x : H} :
    enlargement ε₁ T x ⊆ enlargement ε₂ T x :=
  fun _ hv _ _ hw ↦ (neg_le_neg hε).trans (hv hw)

/-- For a monotone operator $T$ and $\varepsilon \ge 0$, $T(x) \subseteq T^\varepsilon(x)$. -/
theorem subset_enlargement_of_isSetMonotone {T : H → Set H} (hT : IsSetMonotone T)
    {ε : ℝ} (hε : 0 ≤ ε) {x : H} : T x ⊆ enlargement ε T x :=
  fun _ hv _ _ hw ↦ (neg_nonpos.mpr hε).trans (hT hv hw)

/-- For a maximally monotone operator $T$, the $0$-enlargement $T^0(x)$ equals $T(x)$. -/
theorem enlargement_zero_eq_of_isMaximalMonotone {T : H → Set H} (hT : IsMaximalMonotone T)
    (x : H) : enlargement 0 T x = T x := by
  refine Subset.antisymm (fun v hv ↦ hT.mem_of_monotone fun y w hw ↦ ?_)
    (subset_enlargement_of_isSetMonotone hT.isSetMonotone le_rfl)
  simpa using hv hw

/-- For every $\varepsilon \in \mathbb{R}$, operator $T$, and $x \in H$, $T^\varepsilon(x)$ is
closed in norm. -/
theorem isClosed_enlargement (ε : ℝ) (T : H → Set H) (x : H) :
    IsClosed (enlargement ε T x) := by
  have heq : enlargement ε T x =
      ⋂ y : H, ⋂ w : H, ⋂ (_ : w ∈ T y), {v : H | -ε ≤ ⟪x - y, v - w⟫_ℝ} := by
    ext v; simp [mem_enlargement_iff]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))

/-- For every $\varepsilon \in \mathbb{R}$, operator $T$, and $x \in H$, $T^\varepsilon(x)$ is
convex. -/
theorem convex_enlargement (ε : ℝ) (T : H → Set H) (x : H) :
    Convex ℝ (enlargement ε T x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab y w hw
  have hcomb : (a • v₁ + b • v₂) - w = a • (v₁ - w) + b • (v₂ - w) := by
    have hw' : w = (a + b) • w := by rw [hab, one_smul]
    calc a • v₁ + b • v₂ - w = a • v₁ + b • v₂ - (a + b) • w := by rw [← hw']
      _ = a • (v₁ - w) + b • (v₂ - w) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc -ε = a * (-ε) + b * (-ε) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪x - y, v₁ - w⟫_ℝ + b * ⟪x - y, v₂ - w⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left (hv₁ hw) ha)
          (mul_le_mul_of_nonneg_left (hv₂ hw) hb)

/-- The $\varepsilon$-enlargement is antitone with respect to pointwise graph inclusion. -/
theorem enlargement_antitone_op {S T : H → Set H} (hST : ∀ y, S y ⊆ T y) {ε : ℝ} {x : H} :
    enlargement ε T x ⊆ enlargement ε S x :=
  fun _ hv y _ hw ↦ hv (hST y hw)

end Enlargement

/-! ### 2. Burachik–Svaiter Transportation Formula -/

section TransportationFormula

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighted finite ergodic primal average $y_a = \bigl(\sum_{i \in s} w_i\bigr)^{-1}
\sum_{i \in s} w_i y_i$. -/
noncomputable def ergodicPoint (s : Finset ι) (w : ι → ℝ) (y : ι → H) : H :=
  (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • y i

/-- Definitional unfolding of `MonotoneOperator.ergodicPoint`. -/
theorem ergodicPoint_def (s : Finset ι) (w : ι → ℝ) (y : ι → H) :
    ergodicPoint s w y = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • y i := rfl

/-- Weighted finite ergodic dual average $v_a = \bigl(\sum_{i \in s} w_i\bigr)^{-1}
\sum_{i \in s} w_i v_i$. -/
noncomputable def ergodicDual (s : Finset ι) (w : ι → ℝ) (v : ι → H) : H :=
  (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • v i

/-- Definitional unfolding of `MonotoneOperator.ergodicDual`. -/
theorem ergodicDual_def (s : Finset ι) (w : ι → ℝ) (v : ι → H) :
    ergodicDual s w v = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • v i := rfl

/-- Weighted finite transportation tolerance
$\varepsilon_a = \bigl(\sum_{i \in s} w_i\bigr)^{-1} \sum_{i \in s} w_i \bigl(\varepsilon_i +
\langle y_i - y_a, v_i - v_a \rangle\bigr)$. -/
noncomputable def ergodicError (s : Finset ι) (w : ι → ℝ) (y v : ι → H) (ε : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i)⁻¹ *
    ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i - ergodicDual s w v⟫_ℝ)

/-- Definitional unfolding of `MonotoneOperator.ergodicError`. -/
theorem ergodicError_def (s : Finset ι) (w : ι → ℝ) (y v : ι → H) (ε : ι → ℝ) :
    ergodicError s w y v ε =
      (∑ i ∈ s, w i)⁻¹ *
        ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i - ergodicDual s w v⟫_ℝ) := rfl

/-- Centering identity $\sum_{i \in s} w_i (y_i - y_a) = 0$ whenever $\sum_{i \in s} w_i \ne 0$. -/
theorem sum_smul_sub_ergodicPoint {s : Finset ι} {w : ι → ℝ} (y : ι → H)
    (hw : ∑ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i • (y i - ergodicPoint s w y) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ergodicPoint_def,
    smul_inv_smul₀ hw, sub_self]

/-- Equivalent centered-primal form of `ergodicError`: the dual offset `ergodicDual s w v` drops out
of the inner product whenever $\sum_{i \in s} w_i \ne 0$. -/
theorem ergodicError_eq_sum_inner {s : Finset ι} {w : ι → ℝ} (y v : ι → H) (ε : ι → ℝ)
    (hw : ∑ i ∈ s, w i ≠ 0) :
    ergodicError s w y v ε =
      (∑ i ∈ s, w i)⁻¹ * ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i⟫_ℝ) := by
  rw [ergodicError_def]; congr 1
  have hzero : ∑ i ∈ s, w i * ⟪y i - ergodicPoint s w y, ergodicDual s w v⟫_ℝ = 0 := by
    have heq : ∑ i ∈ s, w i * ⟪y i - ergodicPoint s w y, ergodicDual s w v⟫_ℝ =
        ⟪∑ i ∈ s, w i • (y i - ergodicPoint s w y), ergodicDual s w v⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    rw [heq, sum_smul_sub_ergodicPoint y hw, inner_zero_left]
  calc ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i - ergodicDual s w v⟫_ℝ)
      = ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i⟫_ℝ) -
          ∑ i ∈ s, w i * ⟪y i - ergodicPoint s w y, ergodicDual s w v⟫_ℝ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sub_right]; ring
    _ = ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i⟫_ℝ) := by rw [hzero, sub_zero]

/-- **Burachik–Svaiter transportation formula**: for any operator $T : H \to \mathcal{P}(H)$,
nonnegative weights $w_i \ge 0$ with $\sum_{i \in s} w_i > 0$, and inclusions
$v_i \in T^{\varepsilon_i}(y_i)$, the ergodic pair $(y_a, v_a)$ satisfies
$v_a \in T^{\varepsilon_a}(y_a)$. -/
theorem ergodicDual_mem_enlargement {s : Finset ι} {w : ι → ℝ} {y v : ι → H} {ε : ι → ℝ}
    {T : H → Set H} (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_pos : 0 < ∑ i ∈ s, w i)
    (hmem : ∀ i ∈ s, v i ∈ enlargement (ε i) T (y i)) :
    ergodicDual s w v ∈ enlargement (ergodicError s w y v ε) T (ergodicPoint s w y) := by
  intro z u hu
  have hw_ne : ∑ i ∈ s, w i ≠ 0 := hw_pos.ne'
  set ya := ergodicPoint s w y
  set va := ergodicDual s w v
  have hsum_y : ∑ i ∈ s, w i • (y i - ya) = 0 := sum_smul_sub_ergodicPoint y hw_ne
  have hsum_v : ∑ i ∈ s, w i • (v i - va) = 0 := sum_smul_sub_ergodicPoint v hw_ne
  have hdrop1 : ∑ i ∈ s, w i * ⟪y i - ya, va - u⟫_ℝ = 0 := by
    have heq : ∑ i ∈ s, w i * ⟪y i - ya, va - u⟫_ℝ =
        ⟪∑ i ∈ s, w i • (y i - ya), va - u⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    rw [heq, hsum_y, inner_zero_left]
  have hdrop2 : ∑ i ∈ s, w i * ⟪ya - z, v i - va⟫_ℝ = 0 := by
    have heq : ∑ i ∈ s, w i * ⟪ya - z, v i - va⟫_ℝ =
        ⟪ya - z, ∑ i ∈ s, w i • (v i - va)⟫_ℝ := by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
    rw [heq, hsum_v, inner_zero_right]
  have hident : ergodicError s w y v ε + ⟪ya - z, va - u⟫_ℝ =
      (∑ i ∈ s, w i)⁻¹ * ∑ i ∈ s, w i * (ε i + ⟪y i - z, v i - u⟫_ℝ) := by
    have hconst : ⟪ya - z, va - u⟫_ℝ =
        (∑ i ∈ s, w i)⁻¹ * ∑ i ∈ s, w i * ⟪ya - z, va - u⟫_ℝ := by
      rw [← Finset.sum_mul, inv_mul_cancel_left₀ hw_ne]
    rw [ergodicError_def, hconst, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have h4 : ∀ i : ι, ⟪y i - z, v i - u⟫_ℝ =
        ⟪y i - ya, v i - va⟫_ℝ + ⟪y i - ya, va - u⟫_ℝ +
          ⟪ya - z, v i - va⟫_ℝ + ⟪ya - z, va - u⟫_ℝ := fun i ↦ by
      rw [show y i - z = (y i - ya) + (ya - z) by abel,
        show v i - u = (v i - va) + (va - u) by abel,
        inner_add_left, inner_add_right, inner_add_right]
      ring
    calc ∑ i ∈ s, (w i * (ε i + ⟪y i - ya, v i - va⟫_ℝ) + w i * ⟪ya - z, va - u⟫_ℝ)
        = (∑ i ∈ s, (w i * (ε i + ⟪y i - ya, v i - va⟫_ℝ) + w i * ⟪ya - z, va - u⟫_ℝ)) +
            ∑ i ∈ s, w i * ⟪y i - ya, va - u⟫_ℝ + ∑ i ∈ s, w i * ⟪ya - z, v i - va⟫_ℝ := by
          rw [hdrop1, hdrop2, add_zero, add_zero]
      _ = ∑ i ∈ s, w i * (ε i + ⟪y i - z, v i - u⟫_ℝ) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h4 i]; ring
  have hnn : 0 ≤ (∑ i ∈ s, w i)⁻¹ * ∑ i ∈ s, w i * (ε i + ⟪y i - z, v i - u⟫_ℝ) :=
    mul_nonneg (inv_nonneg.mpr hw_pos.le) <| Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hw_nn i hi) (by linarith [hmem i hi hu])
  linarith

/-- If $T$ is monotone, $w_i \ge 0$, $\sum_{i \in s} w_i > 0$, $\varepsilon_i \ge 0$, and
$v_i \in T(y_i)$ for all $i \in s$, then `ergodicError s w y v ε ≥ 0`. -/
theorem ergodicError_nonneg_of_mem {s : Finset ι} {w : ι → ℝ} {y v : ι → H} {ε : ι → ℝ}
    {T : H → Set H} (hT : IsSetMonotone T) (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hw_pos : 0 < ∑ i ∈ s, w i) (hε_nn : ∀ i ∈ s, 0 ≤ ε i)
    (hmem : ∀ i ∈ s, v i ∈ T (y i)) :
    0 ≤ ergodicError s w y v ε := by
  have hw_ne : ∑ i ∈ s, w i ≠ 0 := hw_pos.ne'
  rw [ergodicError_eq_sum_inner y v ε hw_ne]
  refine mul_nonneg (inv_nonneg.mpr hw_pos.le) ?_
  have hsplit : ∑ i ∈ s, w i * (ε i + ⟪y i - ergodicPoint s w y, v i⟫_ℝ) =
      (∑ i ∈ s, w i * ε i) + ∑ i ∈ s, w i * ⟪y i - ergodicPoint s w y, v i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
  rw [hsplit]
  refine add_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hε_nn i hi)) ?_
  set W : ℝ := ∑ i ∈ s, w i
  have hexp : ∀ i ∈ s, y i - ergodicPoint s w y = W⁻¹ • ∑ j ∈ s, w j • (y i - y j) :=
    fun i _ ↦ by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ergodicPoint_def]
      rw [show ∑ x ∈ s, w x = W from rfl, inv_smul_smul₀ hw_ne]
  have hsum_dbl : ∑ i ∈ s, w i * ⟪y i - ergodicPoint s w y, v i⟫_ℝ =
      W⁻¹ * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hexp i hi, real_inner_smul_left, sum_inner]
    calc w i * (W⁻¹ * ∑ j ∈ s, ⟪w j • (y i - y j), v i⟫_ℝ)
        = W⁻¹ * (w i * ∑ j ∈ s, w j * ⟪y i - y j, v i⟫_ℝ) := by
          rw [mul_left_comm]; congr 2
          exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
      _ = W⁻¹ * ∑ j ∈ s, w i * w j * ⟪y i - y j, v i⟫_ℝ := by
          rw [Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  have hswap : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y j - y i, v j⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdbl : 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i - v j⟫_ℝ := by
    calc 2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i⟫_ℝ
        = (∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i⟫_ℝ) +
            ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y j - y i, v j⟫_ℝ := by rw [← hswap]; ring
      _ = ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i - v j⟫_ℝ := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show y j - y i = -(y i - y j) by abel, inner_neg_left, inner_sub_right]; ring
  have hquad_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪y i - y j, v i - v j⟫_ℝ :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hw_nn i hi) (hw_nn j hj)) (hT (hmem i hi) (hmem j hj))
  rw [hsum_dbl]
  exact mul_nonneg (inv_nonneg.mpr hw_pos.le) (by linarith)

/-- Weighted finite ergodic averages preserve convex sets under nonnegative weights with positive
sum. -/
theorem ergodicPoint_mem_of_convex {C : Set H} (hC : Convex ℝ C) {s : Finset ι} {w : ι → ℝ}
    {y : ι → H} (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_pos : 0 < ∑ i ∈ s, w i)
    (hy : ∀ i ∈ s, y i ∈ C) :
    ergodicPoint s w y ∈ C :=
  hC.centerMass_mem hw_nn hw_pos hy

end TransportationFormula

/-! ### 3. Large-Step Under-Relaxed HPE Framework -/

section LargeStepRelaxedHPE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single iteration of the under-relaxed Hybrid Proximal Extragradient (HPE) framework with
relative-error parameter $\sigma$ and relaxation factor $\tau$: $\lambda > 0$, $w \in T(y)$,
$\|\lambda w + y - x_{\mathrm{prev}}\| \le \sigma \|y - x_{\mathrm{prev}}\|$, and
$x_{\mathrm{next}} = x_{\mathrm{prev}} - \tau \lambda w$. -/
def IsRelaxedHPEStep (T : H → Set H) (σ τ : ℝ) (x_prev x_next y w : H) (lam : ℝ) : Prop :=
  0 < lam ∧ w ∈ T y ∧ ‖lam • w + y - x_prev‖ ≤ σ * ‖y - x_prev‖ ∧
    x_next = x_prev - (τ * lam) • w

/-- Definitional unfolding of `MonotoneOperator.IsRelaxedHPEStep`. -/
theorem isRelaxedHPEStep_def (T : H → Set H) (σ τ : ℝ) (x_prev x_next y w : H) (lam : ℝ) :
    IsRelaxedHPEStep T σ τ x_prev x_next y w lam ↔
      0 < lam ∧ w ∈ T y ∧ ‖lam • w + y - x_prev‖ ≤ σ * ‖y - x_prev‖ ∧
        x_next = x_prev - (τ * lam) • w := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsRelaxedHPEStep`. -/
@[simp, grind =]
theorem isRelaxedHPEStep_iff {T : H → Set H} {σ τ : ℝ} {x_prev x_next y w : H} {lam : ℝ} :
    IsRelaxedHPEStep T σ τ x_prev x_next y w lam ↔
      0 < lam ∧ w ∈ T y ∧ ‖lam • w + y - x_prev‖ ≤ σ * ‖y - x_prev‖ ∧
        x_next = x_prev - (τ * lam) • w := Iff.rfl

/-- $N$-step large-step under-relaxed HPE execution with relative error $\sigma$, relaxation $\tau$,
and large-step constant $\eta$: for each $i < N$, step $i$ satisfies `IsRelaxedHPEStep` together
with the large-step condition $\eta \le \lambda_i \|y_i - x_i\|$. -/
def IsLargeStepRelaxedHPE (T : H → Set H) (σ τ η : ℝ) (x y w : ℕ → H) (lam : ℕ → ℝ) (N : ℕ) :
    Prop :=
  ∀ i < N, IsRelaxedHPEStep T σ τ (x i) (x (i + 1)) (y i) (w i) (lam i) ∧
    η ≤ lam i * ‖y i - x i‖

/-- Definitional unfolding of `MonotoneOperator.IsLargeStepRelaxedHPE`. -/
theorem isLargeStepRelaxedHPE_def (T : H → Set H) (σ τ η : ℝ) (x y w : ℕ → H) (lam : ℕ → ℝ)
    (N : ℕ) :
    IsLargeStepRelaxedHPE T σ τ η x y w lam N ↔
      ∀ i < N, IsRelaxedHPEStep T σ τ (x i) (x (i + 1)) (y i) (w i) (lam i) ∧
        η ≤ lam i * ‖y i - x i‖ := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsLargeStepRelaxedHPE`. -/
@[simp, grind =]
theorem isLargeStepRelaxedHPE_iff {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H} {lam : ℕ → ℝ}
    {N : ℕ} :
    IsLargeStepRelaxedHPE T σ τ η x y w lam N ↔
      ∀ i < N, IsRelaxedHPEStep T σ τ (x i) (x (i + 1)) (y i) (w i) (lam i) ∧
        η ≤ lam i * ‖y i - x i‖ := Iff.rfl

/-- Exact three-term norm-square identity for a single under-relaxed HPE step with respect to any
anchor $z \in H$. -/
theorem relaxedHPEStep_norm_sq_sub {T : H → Set H} {σ τ : ℝ} {x_prev x_next y w : H} {lam : ℝ}
    (hstep : IsRelaxedHPEStep T σ τ x_prev x_next y w lam) (z : H) :
    ‖x_prev - z‖ ^ 2 - ‖x_next - z‖ ^ 2 =
      2 * τ * lam * ⟪y - z, w⟫_ℝ + τ * (‖y - x_prev‖ ^ 2 - ‖lam • w + y - x_prev‖ ^ 2) +
        τ * (1 - τ) * ‖lam • w‖ ^ 2 := by
  obtain ⟨_, _, _, rfl⟩ := hstep
  have hsub1 : x_prev - (τ * lam) • w - z = (x_prev - z) - τ • (lam • w) := by
    rw [mul_smul]; abel
  have h1 : ‖(x_prev - z) - τ • (lam • w)‖ ^ 2 =
      ‖x_prev - z‖ ^ 2 - 2 * τ * ⟪x_prev - z, lam • w⟫_ℝ + τ ^ 2 * ‖lam • w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsplit : ⟪x_prev - z, lam • w⟫_ℝ =
      lam * ⟪y - z, w⟫_ℝ + ⟪x_prev - y, lam • w⟫_ℝ := by
    rw [show x_prev - z = (y - z) + (x_prev - y) by abel, inner_add_left, real_inner_smul_right]
  have h2 : ‖lam • w + y - x_prev‖ ^ 2 =
      ‖lam • w‖ ^ 2 - 2 * ⟪x_prev - y, lam • w⟫_ℝ + ‖y - x_prev‖ ^ 2 := by
    have hr : lam • w + y - x_prev = lam • w - (x_prev - y) := by abel
    rw [hr, norm_sub_sq_real, norm_sub_rev x_prev y, real_inner_comm]
  rw [hsub1, h1, hsplit, h2]
  ring

/-- Single-step Fejér descent toward any zero $z \in \mathrm{zer}(T)$:
$\tau (1 - \sigma^2) \|y - x_{\mathrm{prev}}\|^2 \le \|x_{\mathrm{prev}} - z\|^2 -
\|x_{\mathrm{next}} - z\|^2$. -/
theorem relaxedHPEStep_descent {T : H → Set H} {σ τ : ℝ} {x_prev x_next y w z : H} {lam : ℝ}
    (hT : IsSetMonotone T) (hz : z ∈ zeroSet T) (hσ : 0 ≤ σ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hstep : IsRelaxedHPEStep T σ τ x_prev x_next y w lam) :
    τ * (1 - σ ^ 2) * ‖y - x_prev‖ ^ 2 ≤ ‖x_prev - z‖ ^ 2 - ‖x_next - z‖ ^ 2 := by
  have hid := relaxedHPEStep_norm_sq_sub hstep z
  obtain ⟨hlam, hw, herr, _⟩ := hstep
  have hmono : 0 ≤ ⟪y - z, w⟫_ℝ := by simpa using hT hw hz
  have herr_sq : ‖lam • w + y - x_prev‖ ^ 2 ≤ σ ^ 2 * ‖y - x_prev‖ ^ 2 := by
    have hmul := mul_le_mul herr herr (norm_nonneg _) (mul_nonneg hσ (norm_nonneg _))
    nlinarith
  have hterm1 : 0 ≤ 2 * τ * lam * ⟪y - z, w⟫_ℝ := by positivity
  have hterm2 : τ * (1 - σ ^ 2) * ‖y - x_prev‖ ^ 2 ≤
      τ * (‖y - x_prev‖ ^ 2 - ‖lam • w + y - x_prev‖ ^ 2) := by
    nlinarith [hτ₀.le]
  have hterm3 : 0 ≤ τ * (1 - τ) * ‖lam • w‖ ^ 2 :=
    mul_nonneg (mul_nonneg hτ₀.le (sub_nonneg.mpr hτ₁)) (sq_nonneg _)
  linarith

/-- Single-step anchor nonexpansiveness $\|x_{\mathrm{next}} - z\| \le \|x_{\mathrm{prev}} - z\|$
toward $z \in \mathrm{zer}(T)$ when $0 \le \sigma \le 1$ and $0 < \tau \le 1$. -/
theorem relaxedHPEStep_norm_le {T : H → Set H} {σ τ : ℝ} {x_prev x_next y w z : H} {lam : ℝ}
    (hT : IsSetMonotone T) (hz : z ∈ zeroSet T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hstep : IsRelaxedHPEStep T σ τ x_prev x_next y w lam) :
    ‖x_next - z‖ ≤ ‖x_prev - z‖ := by
  have hdesc := relaxedHPEStep_descent hT hz hσ₀ hτ₀ hτ₁ hstep
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hnn : 0 ≤ τ * (1 - σ ^ 2) * ‖y - x_prev‖ ^ 2 := by positivity
  have hsq : ‖x_next - z‖ ^ 2 ≤ ‖x_prev - z‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x_next - z), norm_nonneg (x_prev - z)]

/-- Auxiliary-point distance bound: for a single HPE step with $\sigma \in [0, 1)$,
$\|y - z\| \le \|x_{\mathrm{prev}} - z\| / \sqrt{1 - \sigma^2}$ for any $z \in \mathrm{zer}(T)$. -/
theorem relaxedHPEStep_norm_y_sub_le {T : H → Set H} {σ τ : ℝ} {x_prev x_next y w z : H}
    {lam : ℝ} (hT : IsSetMonotone T) (hz : z ∈ zeroSet T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hstep : IsRelaxedHPEStep T σ τ x_prev x_next y w lam) :
    ‖y - z‖ ≤ ‖x_prev - z‖ / Real.sqrt (1 - σ ^ 2) := by
  obtain ⟨hlam, hw, herr, _⟩ := hstep
  have hmono : 0 ≤ ⟪y - z, lam • w⟫_ℝ := by
    rw [real_inner_smul_right]
    exact mul_nonneg hlam.le (by simpa using hT hw hz)
  set r : H := lam • w + y - x_prev
  have hlw : lam • w = (x_prev - y) + r := by simp only [r]; abel
  have h3pt : 2 * ⟪y - z, x_prev - y⟫_ℝ =
      ‖x_prev - z‖ ^ 2 - ‖y - z‖ ^ 2 - ‖y - x_prev‖ ^ 2 := by
    have hxz : x_prev - z = (y - z) + (x_prev - y) := by abel
    rw [hxz, norm_add_sq_real, norm_sub_rev x_prev y]
    ring
  have hcs : 2 * ⟪y - z, r⟫_ℝ ≤ σ ^ 2 * ‖y - z‖ ^ 2 + ‖y - x_prev‖ ^ 2 := by
    have h1 : ⟪y - z, r⟫_ℝ ≤ ‖y - z‖ * (σ * ‖y - x_prev‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
    have h2 : 0 ≤ (σ * ‖y - z‖ - ‖y - x_prev‖) ^ 2 := sq_nonneg _
    nlinarith
  have hsq : (1 - σ ^ 2) * ‖y - z‖ ^ 2 ≤ ‖x_prev - z‖ ^ 2 := by
    rw [hlw, inner_add_right] at hmono
    linarith
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - σ ^ 2) := Real.sqrt_pos.mpr h1σ
  rw [le_div_iff₀ hsqrt_pos]
  have hmul_sq : (‖y - z‖ * Real.sqrt (1 - σ ^ 2)) ^ 2 ≤ ‖x_prev - z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1σ.le, mul_comm]
    exact hsq
  nlinarith [mul_nonneg (norm_nonneg (y - z)) hsqrt_pos.le, norm_nonneg (x_prev - z)]

/-- Trajectory anchor monotonicity: along an $N$-step large-step relaxed HPE execution,
$\|x_j - z\| \le \|x_0 - z\|$ for all $j \le N$ and $z \in \mathrm{zer}(T)$. -/
theorem largeStepRelaxedHPE_norm_le {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H} {lam : ℕ → ℝ}
    {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) {z : H} (hz : z ∈ zeroSet T)
    {j : ℕ} (hj : j ≤ N) :
    ‖x j - z‖ ≤ ‖x 0 - z‖ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hj_lt : j < N := Nat.lt_of_succ_le hj
    exact (relaxedHPEStep_norm_le hT hz hσ₀ hσ₁ hτ₀ hτ₁ (hhpe j hj_lt).1).trans (ih hj_lt.le)

/-- Telescoping $\ell^2$ displacement bound: along an $N$-step large-step relaxed HPE execution,
$\sum_{i < k} \|y_i - x_i\|^2 \le \|x_0 - z\|^2 / (\tau (1 - \sigma^2))$ for all $k \le N$. -/
theorem largeStepRelaxedHPE_sum_norm_sq_le {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H}
    {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) {z : H}
    (hz : z ∈ zeroSet T) {k : ℕ} (hk : k ≤ N) :
    ∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2 / (τ * (1 - σ ^ 2)) := by
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hdenom : 0 < τ * (1 - σ ^ 2) := mul_pos hτ₀ h1σ
  rw [le_div_iff₀ hdenom, mul_comm, Finset.mul_sum]
  have htel : ∑ i ∈ Finset.range k, (‖x i - z‖ ^ 2 - ‖x (i + 1) - z‖ ^ 2) =
      ‖x 0 - z‖ ^ 2 - ‖x k - z‖ ^ 2 := by
    simpa using Finset.sum_range_sub' (fun i ↦ ‖x i - z‖ ^ 2) k
  calc ∑ i ∈ Finset.range k, τ * (1 - σ ^ 2) * ‖y i - x i‖ ^ 2
      ≤ ∑ i ∈ Finset.range k, (‖x i - z‖ ^ 2 - ‖x (i + 1) - z‖ ^ 2) :=
        Finset.sum_le_sum fun i hi ↦
          relaxedHPEStep_descent hT hz hσ₀ hτ₀ hτ₁
            (hhpe i ((Finset.mem_range.mp hi).trans_le hk)).1
    _ = ‖x 0 - z‖ ^ 2 - ‖x k - z‖ ^ 2 := htel
    _ ≤ ‖x 0 - z‖ ^ 2 := sub_le_self _ (sq_nonneg _)

/-- Positivity of initial distance to any zero $z \in \mathrm{zer}(T)$ when $N \ge 1$ and the
large-step constant satisfies $\eta > 0$. -/
theorem largeStepRelaxedHPE_norm_pos {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H} {lam : ℕ → ℝ}
    {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hη : 0 < η) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) (hN : 1 ≤ N) {z : H}
    (hz : z ∈ zeroSet T) :
    0 < ‖x 0 - z‖ := by
  have hsum := largeStepRelaxedHPE_sum_norm_sq_le hT hσ₀ hσ₁ hτ₀ hτ₁ hhpe hz hN
  rw [Finset.sum_range_one] at hsum
  obtain ⟨⟨hlam₀, _, _, _⟩, hlarge₀⟩ := hhpe 0 (Nat.zero_lt_of_lt hN)
  have hyx_pos : 0 < ‖y 0 - x 0‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖y 0 - x 0‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hlarge₀
    linarith
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hpos_sq : 0 < ‖x 0 - z‖ ^ 2 / (τ * (1 - σ ^ 2)) :=
    lt_of_lt_of_le (sq_pos_of_pos hyx_pos) hsum
  have hsq_pos : 0 < ‖x 0 - z‖ ^ 2 := (div_pos_iff_of_pos_right (mul_pos hτ₀ h1σ)).mp hpos_sq
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by rw [← h0] at hsq_pos; norm_num at hsq_pos

/-- Positivity of `Metric.infDist (x 0) (zeroSet T)` when $N \ge 1$, $\eta > 0$, and
$\mathrm{zer}(T)$ is nonempty. -/
theorem largeStepRelaxedHPE_infDist_pos {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H}
    {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hη : 0 < η) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) (hN : 1 ≤ N)
    (hzer : (zeroSet T).Nonempty) :
    0 < Metric.infDist (x 0) (zeroSet T) := by
  obtain ⟨⟨hlam₀, _, _, _⟩, hlarge₀⟩ := hhpe 0 (Nat.zero_lt_of_lt hN)
  have hyx_pos : 0 < ‖y 0 - x 0‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖y 0 - x 0‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hlarge₀
    linarith
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (τ * (1 - σ ^ 2)) * ‖y 0 - x 0‖ := by positivity
  refine lt_of_lt_of_le hr_pos ((Metric.le_infDist hzer).mpr fun z hz ↦ ?_)
  rw [dist_eq_norm]
  have hsum := largeStepRelaxedHPE_sum_norm_sq_le hT hσ₀ hσ₁ hτ₀ hτ₁ hhpe hz hN
  rw [Finset.sum_range_one, le_div_iff₀ (mul_pos hτ₀ h1σ)] at hsum
  have hmul_sq : (Real.sqrt (τ * (1 - σ ^ 2)) * ‖y 0 - x 0‖) ^ 2 ≤ ‖x 0 - z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hτ₀ h1σ).le, mul_comm]
    exact hsum
  nlinarith [norm_nonneg (x 0 - z)]

/-- Pointwise $O(1 / k)$ residual complexity bound: for $1 \le k \le N$, there exists an iterate
$i < k$ with $\|w_i\| \le \|x_0 - z\|^2 / (\tau \eta (1 - \sigma) k)$. -/
theorem largeStepRelaxedHPE_exists_norm_le {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H}
    {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hη : 0 < η) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) {z : H}
    (hz : z ∈ zeroSet T) {k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N) :
    ∃ i < k, ‖w i‖ ≤ ‖x 0 - z‖ ^ 2 / (τ * η * (1 - σ) * k) := by
  have hterm_le : ∀ i < k, ‖w i‖ ≤ ((1 + σ) / η) * ‖y i - x i‖ ^ 2 := fun i hi ↦ by
    obtain ⟨⟨hlam, _, herr, _⟩, hlarge⟩ := hhpe i (hi.trans_le hkN)
    have htri : ‖lam i • w i‖ ≤ (1 + σ) * ‖y i - x i‖ := by
      have hdecomp : lam i • w i = (lam i • w i + y i - x i) + (x i - y i) := by abel
      have hn1 : ‖lam i • w i‖ ≤ ‖lam i • w i + y i - x i‖ + ‖x i - y i‖ := by
        calc ‖lam i • w i‖ = ‖(lam i • w i + y i - x i) + (x i - y i)‖ := by rw [← hdecomp]
          _ ≤ ‖lam i • w i + y i - x i‖ + ‖x i - y i‖ := norm_add_le _ _
      rw [norm_sub_rev (x i) (y i)] at hn1
      linarith
    rw [norm_smul, Real.norm_of_nonneg hlam.le] at htri
    have hmul1 : η * ‖w i‖ ≤ lam i * ‖y i - x i‖ * ‖w i‖ :=
      mul_le_mul_of_nonneg_right hlarge (norm_nonneg _)
    have hmul2 : lam i * ‖w i‖ * ‖y i - x i‖ ≤ (1 + σ) * ‖y i - x i‖ * ‖y i - x i‖ :=
      mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    nlinarith
  have hsum_w : ∑ i ∈ Finset.range k, ‖w i‖ ≤
      ‖x 0 - z‖ ^ 2 / (τ * η * (1 - σ)) := by
    have hsum_sq := largeStepRelaxedHPE_sum_norm_sq_le hT hσ₀ hσ₁ hτ₀ hτ₁ hhpe hz hkN
    have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ₁
    have h1σ2_pos : 0 < 1 - σ ^ 2 := by nlinarith
    calc ∑ i ∈ Finset.range k, ‖w i‖
        ≤ ∑ i ∈ Finset.range k, ((1 + σ) / η) * ‖y i - x i‖ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ hterm_le i (Finset.mem_range.mp hi)
      _ = ((1 + σ) / η) * ∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 + σ) / η) * (‖x 0 - z‖ ^ 2 / (τ * (1 - σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = ‖x 0 - z‖ ^ 2 / (τ * η * (1 - σ)) := by
          have hfac : 1 - σ ^ 2 = (1 - σ) * (1 + σ) := by ring
          have h1s_ne : (1 + σ : ℝ) ≠ 0 := by linarith
          rw [hfac]; field_simp [hτ₀.ne', hη.ne', h1σ_pos.ne', h1s_ne]
  by_contra hnone; push Not at hnone
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have hsum_gt : (k : ℝ) * (‖x 0 - z‖ ^ 2 / (τ * η * (1 - σ) * k)) <
      ∑ i ∈ Finset.range k, ‖w i‖ := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ hnone i (Finset.mem_range.mp hi)
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have heq_rhs : (k : ℝ) * (‖x 0 - z‖ ^ 2 / (τ * η * (1 - σ) * k)) =
      ‖x 0 - z‖ ^ 2 / (τ * η * (1 - σ)) := by
    have h1σ_ne : (1 - σ : ℝ) ≠ 0 := (sub_pos.mpr hσ₁).ne'
    field_simp [hτ₀.ne', hη.ne', h1σ_ne, hk_pos.ne']
  linarith

/-- Cumulative stepsize lower bound $\sum_{i < k} \lambda_i \ge
\sqrt{\tau (1 - \sigma^2)} \eta k^{3/2} / \|x_0 - z\|$ via reverse Hölder / Hölder with conjugate
exponents $(3/2, 3)$. -/
theorem largeStepRelaxedHPE_sum_lam_ge {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H}
    {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hη : 0 < η) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) {z : H}
    (hz : z ∈ zeroSet T) {k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N) :
    (Real.sqrt (τ * (1 - σ ^ 2)) * η * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖ ≤
      ∑ i ∈ Finset.range k, lam i := by
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hd_pos : 0 < ‖x 0 - z‖ :=
    largeStepRelaxedHPE_norm_pos hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe (hk₁.trans hkN) hz
  have hconj : Real.HolderConjugate ((3 : ℝ) / 2) 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  let f : ℕ → ℝ := fun i ↦ lam i ^ ((2 : ℝ) / 3)
  let g : ℕ → ℝ := fun i ↦ ‖y i - x i‖ ^ ((2 : ℝ) / 3)
  have hf_nn : ∀ i ∈ Finset.range k, 0 ≤ f i := fun i hi ↦
    Real.rpow_nonneg (hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1.1.le _
  have hg_nn : ∀ i ∈ Finset.range k, 0 ≤ g i := fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range k) hconj hf_nn hg_nn
  have hlhs : (k : ℝ) * η ^ ((2 : ℝ) / 3) ≤ ∑ i ∈ Finset.range k, f i * g i := by
    calc (k : ℝ) * η ^ ((2 : ℝ) / 3)
        = ∑ _i ∈ Finset.range k, η ^ ((2 : ℝ) / 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, f i * g i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨⟨hlam, _, _, _⟩, hlarge⟩ := hhpe i ((Finset.mem_range.mp hi).trans_le hkN)
          dsimp only [f, g]
          rw [← Real.mul_rpow hlam.le (norm_nonneg _)]
          exact Real.rpow_le_rpow hη.le hlarge (by norm_num)
  have hf_sum : ∑ i ∈ Finset.range k, f i ^ ((3 : ℝ) / 2) = ∑ i ∈ Finset.range k, lam i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlam := (hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1.1.le
    dsimp only [f]
    rw [← Real.rpow_mul hlam, show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  have hg_sum : ∑ i ∈ Finset.range k, g i ^ (3 : ℝ) =
      ∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [← Real.rpow_mul (norm_nonneg _), show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num,
      Real.rpow_two]
  rw [hf_sum, hg_sum, show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num] at hholder
  have hsum_lam_nn : 0 ≤ ∑ i ∈ Finset.range k, lam i :=
    Finset.sum_nonneg fun i hi ↦ (hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1.1.le
  have hsum_sq := largeStepRelaxedHPE_sum_norm_sq_le hT hσ₀ hσ₁ hτ₀ hτ₁ hhpe hz hkN
  have hsum_sq_nn : 0 ≤ ∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcube : ((k : ℝ) * η ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) ≤
      ((∑ i ∈ Finset.range k, lam i) ^ ((2 : ℝ) / 3) *
        (∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (hlhs.trans hholder) (by norm_num)
  have hlhs3 : ((k : ℝ) * η ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) = (k : ℝ) ^ (3 : ℝ) * η ^ 2 := by
    rw [Real.mul_rpow (Nat.cast_nonneg k) (Real.rpow_nonneg hη.le _),
      ← Real.rpow_mul hη.le, show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num, Real.rpow_two]
  have hrhs3 : ((∑ i ∈ Finset.range k, lam i) ^ ((2 : ℝ) / 3) *
      (∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) =
      (∑ i ∈ Finset.range k, lam i) ^ 2 * ∑ i ∈ Finset.range k, ‖y i - x i‖ ^ 2 := by
    rw [Real.mul_rpow (Real.rpow_nonneg hsum_lam_nn _) (Real.rpow_nonneg hsum_sq_nn _),
      ← Real.rpow_mul hsum_lam_nn, ← Real.rpow_mul hsum_sq_nn,
      show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num,
      show ((1 : ℝ) / 3) * 3 = (1 : ℝ) by norm_num, Real.rpow_two, Real.rpow_one]
  rw [hlhs3, hrhs3] at hcube
  have hprod : (k : ℝ) ^ (3 : ℝ) * η ^ 2 ≤
      (∑ i ∈ Finset.range k, lam i) ^ 2 * (‖x 0 - z‖ ^ 2 / (τ * (1 - σ ^ 2))) :=
    hcube.trans (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _))
  have hk_sq : ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (k : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg k),
      show ((3 : ℝ) / 2) * 2 = 3 by norm_num]
  have htarget_sq :
      ((Real.sqrt (τ * (1 - σ ^ 2)) * η * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖) ^ 2 ≤
        (∑ i ∈ Finset.range k, lam i) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hτ₀ h1σ).le, hk_sq,
      div_le_iff₀ (sq_pos_of_pos hd_pos)]
    have hdenom : 0 < τ * (1 - σ ^ 2) := mul_pos hτ₀ h1σ
    have hmul := mul_le_mul_of_nonneg_left hprod hdenom.le
    have hsimp : τ * (1 - σ ^ 2) *
        ((∑ i ∈ Finset.range k, lam i) ^ 2 * (‖x 0 - z‖ ^ 2 / (τ * (1 - σ ^ 2)))) =
        (∑ i ∈ Finset.range k, lam i) ^ 2 * ‖x 0 - z‖ ^ 2 := by
      field_simp [hdenom.ne']
    linarith
  nlinarith [show 0 ≤ (Real.sqrt (τ * (1 - σ ^ 2)) * η * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖ by
    positivity]

private lemma norm_sq_ergodic_sub_le {x₀ xk ya z : H} {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hxk_le : ‖xk - z‖ ≤ ‖x₀ - z‖) (hq_norm : ‖ya - z‖ ≤ ‖x₀ - z‖ / c) :
    ‖x₀ - ya‖ ^ 2 - ‖xk - ya‖ ^ 2 ≤ 4 * ‖x₀ - z‖ ^ 2 / c := by
  let u : H := x₀ - z; let v : H := xk - z; let q : H := ya - z
  have huq : x₀ - ya = u - q := by dsimp only [u, q]; abel
  have hvq : xk - ya = v - q := by dsimp only [v, q]; abel
  have hexp : ‖u - q‖ ^ 2 - ‖v - q‖ ^ 2 = ‖u‖ ^ 2 - ‖v‖ ^ 2 + 2 * ⟪v - u, q⟫_ℝ := by
    rw [norm_sub_sq_real u q, norm_sub_sq_real v q, inner_sub_left v u q]; ring
  have hcs : ⟪v - u, q⟫_ℝ ≤ (‖u‖ + ‖v‖) * (‖u‖ / c) :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul (norm_sub_le v u) hq_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hd_ge_dc : ‖u‖ ≤ ‖u‖ / c := (le_div_iff₀ hc_pos).mpr (by nlinarith [norm_nonneg u])
  have halg : ‖u‖ ^ 2 - ‖v‖ ^ 2 + 2 * ((‖u‖ + ‖v‖) * (‖u‖ / c)) =
      4 * ‖u‖ ^ 2 / c - (‖u‖ - ‖v‖) * (2 * (‖u‖ / c) - ‖u‖ - ‖v‖) := by
    field_simp [hc_pos.ne']; ring
  have hprod_nn : 0 ≤ (‖u‖ - ‖v‖) * (2 * (‖u‖ / c) - ‖u‖ - ‖v‖) :=
    mul_nonneg (sub_nonneg.mpr hxk_le) (by linarith)
  rw [huq, hvq, hexp]; linarith

/-- **Ergodic $O(k^{-3/2})$ complexity of large-step under-relaxed HPE**: for $1 \le k \le N$ and
$z \in \mathrm{zer}(T)$, the $\lambda$-weighted ergodic triplet
$(y_a, v_a, \varepsilon_a)$ satisfies $\varepsilon_a \ge 0$, $v_a \in T^{\varepsilon_a}(y_a)$,
$\|v_a\| \le \frac{2 \|x_0 - z\|^2}{\tau^{3/2} \eta \sqrt{1 - \sigma^2} k^{3/2}}$, and
$\varepsilon_a \le \frac{2 \|x_0 - z\|^3}{\tau^{3/2} \eta (1 - \sigma^2) k^{3/2}}$. -/
theorem largeStepRelaxedHPE_ergodic {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H}
    {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hη : 0 < η) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) {z : H}
    (hz : z ∈ zeroSet T) {k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N) :
    let ya := ergodicPoint (Finset.range k) lam y
    let va := ergodicDual (Finset.range k) lam w
    let εa := ergodicError (Finset.range k) lam y w 0
    0 ≤ εa ∧ va ∈ enlargement εa T ya ∧
      ‖va‖ ≤ 2 * ‖x 0 - z‖ ^ 2 /
        (τ ^ ((3 : ℝ) / 2) * η * Real.sqrt (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)) ∧
      εa ≤ 2 * ‖x 0 - z‖ ^ 3 /
        (τ ^ ((3 : ℝ) / 2) * η * (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
  dsimp only
  set s := Finset.range k
  set ya := ergodicPoint s lam y; set va := ergodicDual s lam w
  set εa := ergodicError s lam y w 0; set Λ := ∑ i ∈ s, lam i
  have hlam_nn : ∀ i ∈ s, 0 ≤ lam i := fun i hi ↦
    (hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1.1.le
  have hΛ_ge := largeStepRelaxedHPE_sum_lam_ge hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe hz hk₁ hkN
  have hd_pos : 0 < ‖x 0 - z‖ :=
    largeStepRelaxedHPE_norm_pos hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe (hk₁.trans hkN) hz
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le
    (show 0 < (Real.sqrt (τ * (1 - σ ^ 2)) * η * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖ by positivity)
    hΛ_ge
  have hw_mem : ∀ i ∈ s, w i ∈ T (y i) := fun i hi ↦
    (hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1.2.1
  have hεa_nn : 0 ≤ εa := ergodicError_nonneg_of_mem hT hlam_nn hΛ_pos (fun _ _ ↦ le_rfl) hw_mem
  have hva_mem : va ∈ enlargement εa T ya :=
    ergodicDual_mem_enlargement hlam_nn hΛ_pos fun i hi ↦
      subset_enlargement_of_isSetMonotone hT le_rfl (hw_mem i hi)
  have hxk_le : ‖x k - z‖ ≤ ‖x 0 - z‖ :=
    largeStepRelaxedHPE_norm_le hT hσ₀ hσ₁.le hτ₀ hτ₁ hhpe hz hkN
  have htel_vec : x 0 - x k = τ • ∑ i ∈ s, lam i • w i := by
    rw [← show ∑ i ∈ s, (x i - x (i + 1)) = x 0 - x k by simpa using Finset.sum_range_sub' x k,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1.2.2.2, sub_sub_self, mul_smul]
  have hva_eq : va = (τ * Λ)⁻¹ • (x 0 - x k) := by
    rw [htel_vec, mul_inv, mul_comm τ⁻¹ Λ⁻¹, mul_smul, inv_smul_smul₀ hτ₀.ne']; rfl
  have hnorm_x0_xk : ‖x 0 - x k‖ ≤ 2 * ‖x 0 - z‖ := by
    calc ‖x 0 - x k‖ = ‖(x 0 - z) - (x k - z)‖ := by congr 1; abel
      _ ≤ ‖x 0 - z‖ + ‖x k - z‖ := norm_sub_le _ _
      _ ≤ 2 * ‖x 0 - z‖ := by linarith
  set c : ℝ := Real.sqrt (1 - σ ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1σ
  have hτ_rpow : τ * Real.sqrt (τ * (1 - σ ^ 2)) = τ ^ ((3 : ℝ) / 2) * c := by
    rw [Real.sqrt_mul hτ₀.le, ← mul_assoc, Real.sqrt_eq_rpow]
    congr 1; rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hτ₀, Real.rpow_one]
  have hτΛ : (τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖ ≤ τ * Λ := by
    have hrew : τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2) =
        τ * (Real.sqrt (τ * (1 - σ ^ 2)) * η * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
      calc τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)
          = (τ ^ ((3 : ℝ) / 2) * c) * η * (k : ℝ) ^ ((3 : ℝ) / 2) := by ring
        _ = τ * (Real.sqrt (τ * (1 - σ ^ 2)) * η * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
            rw [← hτ_rpow]; ring
    rw [hrew, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hΛ_ge hτ₀.le
  have hden_pos : 0 < τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hva_bound : ‖va‖ ≤ 2 * ‖x 0 - z‖ ^ 2 /
      (τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hva : ‖va‖ ≤ 2 * ‖x 0 - z‖ / (τ * Λ) := by
      rw [hva_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hτ₀ hΛ_pos).le),
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hnorm_x0_xk (mul_pos hτ₀ hΛ_pos).le
    refine hva.trans ?_
    calc 2 * ‖x 0 - z‖ / (τ * Λ)
        ≤ 2 * ‖x 0 - z‖ / ((τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos hden_pos hd_pos) hτΛ
      _ = 2 * ‖x 0 - z‖ ^ 2 / (τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [div_div_eq_mul_div, mul_assoc, ← sq]
  have hεa_tel : 2 * τ * Λ * εa ≤ ‖x 0 - ya‖ ^ 2 - ‖x k - ya‖ ^ 2 := by
    have hmul : 2 * τ * Λ * εa = ∑ i ∈ s, 2 * τ * lam i * ⟪y i - ya, w i⟫_ℝ := by
      change 2 * τ * Λ * ergodicError s lam y w 0 = _
      rw [ergodicError_eq_sum_inner y w 0 hΛ_pos.ne', show ∑ x ∈ s, lam x = Λ from rfl]
      simp only [Pi.zero_apply, zero_add]
      rw [mul_assoc (2 * τ) Λ, mul_inv_cancel_left₀ hΛ_pos.ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htel : ∑ i ∈ s, (‖x i - ya‖ ^ 2 - ‖x (i + 1) - ya‖ ^ 2) =
        ‖x 0 - ya‖ ^ 2 - ‖x k - ya‖ ^ 2 := by
      simpa [s] using Finset.sum_range_sub' (fun i ↦ ‖x i - ya‖ ^ 2) k
    rw [hmul, ← htel]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hstep := (hhpe i ((Finset.mem_range.mp hi).trans_le hkN)).1
    have hid := relaxedHPEStep_norm_sq_sub hstep ya
    have herr_sq : ‖lam i • w i + y i - x i‖ ^ 2 ≤ ‖y i - x i‖ ^ 2 := by
      have h1 : ‖lam i • w i + y i - x i‖ ≤ 1 * ‖y i - x i‖ :=
        hstep.2.2.1.trans (mul_le_mul_of_nonneg_right hσ₁.le (norm_nonneg _))
      rw [one_mul] at h1; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hnn1 : 0 ≤ τ * (‖y i - x i‖ ^ 2 - ‖lam i • w i + y i - x i‖ ^ 2) :=
      mul_nonneg hτ₀.le (sub_nonneg.mpr herr_sq)
    have hnn2 : 0 ≤ τ * (1 - τ) * ‖lam i • w i‖ ^ 2 :=
      mul_nonneg (mul_nonneg hτ₀.le (sub_nonneg.mpr hτ₁)) (sq_nonneg _)
    linarith
  have hya_ball : ya ∈ Metric.closedBall z (‖x 0 - z‖ / c) := by
    refine ergodicPoint_mem_of_convex (convex_closedBall z (‖x 0 - z‖ / c)) hlam_nn hΛ_pos
      fun i hi ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hi_lt : i < N := (Finset.mem_range.mp hi).trans_le hkN
    exact (relaxedHPEStep_norm_y_sub_le hT hz hσ₀ hσ₁ (hhpe i hi_lt).1).trans
      (div_le_div_of_nonneg_right
        (largeStepRelaxedHPE_norm_le hT hσ₀ hσ₁.le hτ₀ hτ₁ hhpe hz hi_lt.le) hc_pos.le)
  have hdiff_sq : ‖x 0 - ya‖ ^ 2 - ‖x k - ya‖ ^ 2 ≤ 4 * ‖x 0 - z‖ ^ 2 / c :=
    norm_sq_ergodic_sub_le hc_pos (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith))
      hxk_le (by rwa [Metric.mem_closedBall, dist_eq_norm] at hya_ball)
  have hεa_bound : εa ≤ 2 * ‖x 0 - z‖ ^ 3 /
      (τ ^ ((3 : ℝ) / 2) * η * (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h1 : εa ≤ (4 * ‖x 0 - z‖ ^ 2 / c) / (2 * τ * Λ) :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hεa_tel.trans hdiff_sq)
    refine h1.trans ?_
    have hden_lb : 2 * ((τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖) ≤
        2 * (τ * Λ) := mul_le_mul_of_nonneg_left hτΛ zero_le_two
    rw [← mul_assoc] at hden_lb
    calc (4 * ‖x 0 - z‖ ^ 2 / c) / (2 * τ * Λ)
        ≤ (4 * ‖x 0 - z‖ ^ 2 / c) /
            (2 * ((τ ^ ((3 : ℝ) / 2) * η * c * (k : ℝ) ^ ((3 : ℝ) / 2)) / ‖x 0 - z‖)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
      _ = 2 * ‖x 0 - z‖ ^ 3 /
            (τ ^ ((3 : ℝ) / 2) * η * (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [← Real.sq_sqrt h1σ.le]
          have hτ32_ne : (τ ^ ((3 : ℝ) / 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ₀ _).ne'
          have hk32_ne : ((k : ℝ) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
          field_simp [hc_pos.ne', hτ32_ne, hη.ne', hk32_ne, hd_pos.ne']; ring
  exact ⟨hεa_nn, hva_mem, hva_bound, hεa_bound⟩

/-- Pointwise $O(1 / k)$ residual bound in terms of $d_0 = \mathrm{dist}(x_0, \mathrm{zer}(T))$
whenever $\mathrm{zer}(T)$ is nonempty. -/
theorem largeStepRelaxedHPE_exists_norm_le_infDist {T : H → Set H} {σ τ η : ℝ}
    {x y w : ℕ → H} {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hη : 0 < η)
    (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N) (hzer : (zeroSet T).Nonempty)
    {k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N) :
    ∃ i < k, ‖w i‖ ≤
      Metric.infDist (x 0) (zeroSet T) ^ 2 / (τ * η * (1 - σ) * k) := by
  set d₀ := Metric.infDist (x 0) (zeroSet T)
  set C := τ * η * (1 - σ) * k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hC_pos : 0 < C := by positivity
  by_contra hnone; push Not at hnone
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let m : ℝ := (Finset.range k).inf' hne fun i ↦ ‖w i‖
  have hm_gt : d₀ ^ 2 / C < m :=
    (Finset.lt_inf'_iff hne).mpr fun i hi ↦ hnone i (Finset.mem_range.mp hi)
  have hm_le : ∀ z ∈ zeroSet T, m ≤ ‖x 0 - z‖ ^ 2 / C := fun z hz ↦ by
    obtain ⟨i, hi, hwi⟩ :=
      largeStepRelaxedHPE_exists_norm_le hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe hz hk₁ hkN
    exact (Finset.inf'_le (fun j ↦ ‖w j‖) (Finset.mem_range.mpr hi)).trans hwi
  have hd₀_nn : 0 ≤ d₀ := Metric.infDist_nonneg
  have hmC_pos : 0 < m * C :=
    lt_of_le_of_lt (by positivity) ((div_lt_iff₀ hC_pos).mp hm_gt)
  have hr_gt : d₀ < Real.sqrt (m * C) := by
    have hsq_lt : d₀ ^ 2 < m * C := (div_lt_iff₀ hC_pos).mp hm_gt
    rw [← Real.sqrt_sq hd₀_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  obtain ⟨z, hz, hdist⟩ := (Metric.infDist_lt_iff hzer).mp hr_gt
  rw [dist_eq_norm] at hdist
  have hsq_lt : ‖x 0 - z‖ ^ 2 < m * C := by
    have h1 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hmC_pos.le] at h1
  linarith [(le_div_iff₀ hC_pos).mp (hm_le z hz)]

/-- **Ergodic $O(k^{-3/2})$ complexity in terms of $d_0 = \mathrm{dist}(x_0, \mathrm{zer}(T))$**:
for $1 \le k \le N$ and nonempty $\mathrm{zer}(T)$, the ergodic triplet $(y_a, v_a, \varepsilon_a)$
satisfies $\varepsilon_a \ge 0$, $v_a \in T^{\varepsilon_a}(y_a)$,
$\|v_a\| \le \frac{2 d_0^2}{\tau^{3/2} \eta \sqrt{1 - \sigma^2} k^{3/2}}$, and
$\varepsilon_a \le \frac{2 d_0^3}{\tau^{3/2} \eta (1 - \sigma^2) k^{3/2}}$. -/
theorem largeStepRelaxedHPE_ergodic_infDist {T : H → Set H} {σ τ η : ℝ} {x y w : ℕ → H}
    {lam : ℕ → ℝ} {N : ℕ} (hT : IsSetMonotone T) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hη : 0 < η) (hhpe : IsLargeStepRelaxedHPE T σ τ η x y w lam N)
    (hzer : (zeroSet T).Nonempty) {k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N) :
    let d₀ := Metric.infDist (x 0) (zeroSet T)
    let ya := ergodicPoint (Finset.range k) lam y
    let va := ergodicDual (Finset.range k) lam w
    let εa := ergodicError (Finset.range k) lam y w 0
    0 ≤ εa ∧ va ∈ enlargement εa T ya ∧
      ‖va‖ ≤ 2 * d₀ ^ 2 /
        (τ ^ ((3 : ℝ) / 2) * η * Real.sqrt (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)) ∧
      εa ≤ 2 * d₀ ^ 3 /
        (τ ^ ((3 : ℝ) / 2) * η * (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hzer
  obtain ⟨hεa_nn, hva_mem, _, _⟩ :=
    largeStepRelaxedHPE_ergodic hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe hz₀ hk₁ hkN
  set d₀ := Metric.infDist (x 0) (zeroSet T)
  have hd₀_nn : 0 ≤ d₀ := Metric.infDist_nonneg
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  set D₁ := τ ^ ((3 : ℝ) / 2) * η * Real.sqrt (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)
  set D₂ := τ ^ ((3 : ℝ) / 2) * η * (1 - σ ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 2)
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have hsup_bd : ∀ (f : ℝ → ℝ) (val : ℝ), Continuous f →
      (∀ z ∈ zeroSet T, val ≤ f ‖x 0 - z‖) → val ≤ f d₀ := fun f val hf hval ↦ by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨δ', hδ'_pos, hδ'_close⟩ := Metric.continuousAt_iff.mp hf.continuousAt δ hδ
    obtain ⟨z, hz, hdist⟩ := (Metric.infDist_lt_iff ⟨z₀, hz₀⟩).mp (lt_add_of_pos_right d₀ hδ'_pos)
    have hd_le : d₀ ≤ dist (x 0) z := Metric.infDist_le_dist_of_mem hz
    have hdist_r : dist (dist (x 0) z) d₀ < δ' := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hd_le)]; linarith
    have hclose : |f ‖x 0 - z‖ - f d₀| < δ := by
      rw [← dist_eq_norm]; simpa [Real.dist_eq] using hδ'_close hdist_r
    linarith [hval z hz, (abs_lt.mp hclose).2]
  refine ⟨hεa_nn, hva_mem,
    hsup_bd (fun r ↦ 2 * r ^ 2 / D₁) _ (by fun_prop) fun z hz ↦
      (largeStepRelaxedHPE_ergodic hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe hz hk₁ hkN).2.2.1,
    hsup_bd (fun r ↦ 2 * r ^ 3 / D₂) _ (by fun_prop) fun z hz ↦
      (largeStepRelaxedHPE_ergodic hT hσ₀ hσ₁ hτ₀ hτ₁ hη hhpe hz hk₁ hkN).2.2.2⟩

end LargeStepRelaxedHPE

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- For every $\varepsilon > 0$ on a nontrivial real inner product space $H$, the
$\varepsilon$-enlargement $(\mathrm{Id})^\varepsilon(0)$ strictly contains $\mathrm{Id}(0) =
\{0\}$. -/
theorem exists_nontrivial_mem_enlargement_not_mem {ε : ℝ} (hε : 0 < ε) :
    ∃ v : H, v ∈ enlargement ε (ofFun id) 0 ∧ v ∉ ofFun id 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : H := (Real.sqrt ε / ‖u‖) • u
  have hv_norm : ‖v‖ = Real.sqrt ε := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hu_pos.ne'
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, norm_zero] at hv_norm; linarith [Real.sqrt_pos.mpr hε]
  refine ⟨v, fun y w hw ↦ ?_, by simpa [mem_ofFun_iff] using hv_ne⟩
  rw [mem_ofFun_iff] at hw
  rw [hw, id_eq, zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪y, v⟫_ℝ ≤ ‖y‖ * Real.sqrt ε :=
    (real_inner_le_norm y v).trans_eq (by rw [hv_norm])
  nlinarith [sq_nonneg (‖y‖ - Real.sqrt ε / 2), Real.sq_sqrt hε.le]

/-- On any nontrivial real inner product space $H$, there exists a concrete nontrivial trajectory
satisfying `IsLargeStepRelaxedHPE (ofFun id)` with $x_0 \ne 0$. -/
theorem exists_nontrivial_largeStepRelaxedHPE :
    ∃ (σ τ η : ℝ) (x y w : ℕ → H) (lam : ℕ → ℝ) (N : ℕ),
      0 ≤ σ ∧ σ < 1 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 < η ∧ 1 ≤ N ∧ x 0 ≠ 0 ∧
      IsLargeStepRelaxedHPE (ofFun id) σ τ η x y w lam N := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let x : ℕ → H := fun i ↦ ((3 / 4 : ℝ) ^ i) • u
  let y : ℕ → H := fun i ↦ (1 / 2 : ℝ) • x i
  let lam : ℕ → ℝ := fun _ ↦ 1
  refine ⟨0, 1 / 2, (1 / 2) * (3 / 4) ^ 2 * ‖u‖, x, y, y, lam, 2,
    le_rfl, zero_lt_one, by norm_num, by norm_num, by positivity, by omega,
    by simpa [x] using hu, fun i hi ↦ ⟨⟨zero_lt_one, rfl, ?_, ?_⟩, ?_⟩⟩
  · have hzero : lam i • y i + y i - x i = 0 := by
      dsimp only [lam, y]
      rw [one_smul, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul, sub_self]
    rw [hzero, norm_zero, zero_mul]
  · dsimp only [x, y, lam]
    rw [mul_one, pow_succ, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  · have hyx : y i - x i = (-((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ i)) • u := by
      dsimp only [y, x]; rw [smul_smul, ← sub_smul]; congr 1; ring
    dsimp only [lam]
    rw [hyx, one_mul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hpow : (3 / 4 : ℝ) ^ 2 ≤ (3 / 4 : ℝ) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith

end Witnesses

end MonotoneOperator
