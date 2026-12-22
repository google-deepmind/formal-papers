module

public import PaperLib.NumericalAnalysis.BoundaryElement.BoundarySobolev

/-!
# Calderón Boundary Integral Forms and Trace Identities

Abstract Hilbert- and Banach-space theory of the multitrace Calderón boundary integral forms
associated with the single-layer operator $V : H^{-1/2}(\Gamma) \to H^{1/2}(\Gamma)$, double-layer
operator $K : H^{1/2}(\Gamma) \to H^{1/2}(\Gamma)$, adjoint double-layer operator
$K' : H^{-1/2}(\Gamma) \to H^{-1/2}(\Gamma)$, and hypersingular operator
$D : H^{1/2}(\Gamma) \to H^{-1/2}(\Gamma)$ under a continuous bilinear duality pairing
$\langle \cdot, \cdot \rangle_\Gamma : H^{-1/2}(\Gamma) \times H^{1/2}(\Gamma) \to \mathbb{R}$.

## Main declarations

* `BoundaryElement.traceProductNorm`: product trace norm
  $\lvert\!\lvert\!\lvert (\lambda, w) \rvert\!\rvert\!\rvert =
  \|\lambda\|_{H^{-1/2}} + \|w\|_{H^{1/2}}$.
* `BoundaryElement.skewCalderonForm`: skew-symmetric multitrace Calderón bilinear form
  $\tilde{\mathcal{C}}[(\lambda, w), (\mu, v)]$.
* `BoundaryElement.fullCalderonForm`: full multitrace Calderón bilinear form
  $\mathcal{C}[(\lambda, w), (\mu, v)]$.
* `BoundaryElement.skewCalderonForm_eq_half_pairing` and
  `BoundaryElement.fullCalderonForm_eq_pairing`: trace identities for exact Cauchy data
  $(\lambda, w)$ satisfying the interior Calderón relations.
* `BoundaryElement.skewCalderonForm_self`: diagonal cancellation of off-diagonal double-layer
  terms by adjointness $\langle K'\mu, v \rangle = \langle \mu, Kv \rangle$.
* `BoundaryElement.abs_skewCalderonForm_le` and `BoundaryElement.abs_fullCalderonForm_le`:
  uniform continuity estimates in `BoundaryElement.traceProductNorm`.
* `BoundaryElement.skewCalderonForm_coercive_on_zeroMean`: coercivity of $\tilde{\mathcal{C}}$ on
  $H^{-1/2}(\Gamma) \times H_*^{1/2}(\Gamma)$ from ellipticity of $V$ and mean-zero ellipticity of
  $D$.
* `BoundaryElement.exists_coercive_skewCalderonForm_witness`: non-vacuity witness on
  $\mathbb{R} \times \mathbb{R}$.

## References

* Erik Burman, Peter Hansbo, Mats G. Larson, *Boundary Value Correction for the Boundary Element
  Method*, arXiv:2609.31555 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BoundaryElement

section TraceNorm

variable {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedAddCommGroup Hhalf]

/-- Product trace norm $\lvert\!\lvert\!\lvert (\lambda, w) \rvert\!\rvert\!\rvert =
\|\lambda\|_{H^{-1/2}} + \|w\|_{H^{1/2}}$ on $H^{-1/2}(\Gamma) \times H^{1/2}(\Gamma)$. -/
def traceProductNorm (p : HminusHalf × Hhalf) : ℝ :=
  ‖p.1‖ + ‖p.2‖

/-- Definitional unfolding of `BoundaryElement.traceProductNorm`. -/
theorem traceProductNorm_def (p : HminusHalf × Hhalf) :
    traceProductNorm p = ‖p.1‖ + ‖p.2‖ := by
  rw [traceProductNorm]

/-- Evaluation lemma for `BoundaryElement.traceProductNorm`. -/
@[simp, grind =]
theorem traceProductNorm_apply (lam : HminusHalf) (w : Hhalf) :
    traceProductNorm (lam, w) = ‖lam‖ + ‖w‖ := by
  rw [traceProductNorm]

/-- Nonnegativity of `BoundaryElement.traceProductNorm`. -/
theorem traceProductNorm_nonneg (p : HminusHalf × Hhalf) :
    0 ≤ traceProductNorm p := by
  rw [traceProductNorm_def]
  exact add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)

/-- First component norm bound by `BoundaryElement.traceProductNorm`. -/
theorem norm_fst_le_traceProductNorm (p : HminusHalf × Hhalf) :
    ‖p.1‖ ≤ traceProductNorm p := by
  rw [traceProductNorm_def]
  exact le_add_of_nonneg_right (norm_nonneg p.2)

/-- Second component norm bound by `BoundaryElement.traceProductNorm`. -/
theorem norm_snd_le_traceProductNorm (p : HminusHalf × Hhalf) :
    ‖p.2‖ ≤ traceProductNorm p := by
  rw [traceProductNorm_def]
  exact le_add_of_nonneg_left (norm_nonneg p.1)

/-- Triangle inequality for `BoundaryElement.traceProductNorm`. -/
theorem traceProductNorm_add_le (p q : HminusHalf × Hhalf) :
    traceProductNorm (p + q) ≤ traceProductNorm p + traceProductNorm q := by
  simp only [traceProductNorm_def, Prod.fst_add, Prod.snd_add]
  linarith [norm_add_le p.1 q.1, norm_add_le p.2 q.2]

/-- Definiteness of `BoundaryElement.traceProductNorm`. -/
theorem traceProductNorm_eq_zero_iff (p : HminusHalf × Hhalf) :
    traceProductNorm p = 0 ↔ p = 0 := by
  rw [traceProductNorm_def, add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),
    norm_eq_zero, norm_eq_zero, Prod.ext_iff]
  rfl

/-- Cauchy–Schwarz square bound `‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (traceProductNorm p) ^ 2`. -/
theorem norm_sq_add_norm_sq_le_traceProductNorm_sq (p : HminusHalf × Hhalf) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ traceProductNorm p ^ 2 := by
  rw [traceProductNorm_def]
  have h1 := norm_nonneg p.1
  have h2 := norm_nonneg p.2
  nlinarith

/-- Reverse Cauchy–Schwarz square bound `(traceProductNorm p) ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)`. -/
theorem traceProductNorm_sq_le_two_mul (p : HminusHalf × Hhalf) :
    traceProductNorm p ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  rw [traceProductNorm_def]
  nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]

end TraceNorm

section CalderonForms

variable {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedSpace ℝ HminusHalf]
  [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]

/-- Homogeneity of `BoundaryElement.traceProductNorm` under scalar multiplication. -/
theorem traceProductNorm_smul (c : ℝ) (p : HminusHalf × Hhalf) :
    traceProductNorm (c • p) = |c| * traceProductNorm p := by
  simp only [traceProductNorm_def, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs]
  ring

/-- Skew-symmetric multitrace Calderón bilinear form
$\tilde{\mathcal{C}}[(\lambda, w), (\mu, v)] =
-\langle Kw, \mu \rangle + \langle V\lambda, \mu \rangle +
\langle K'\lambda, v \rangle + \langle Dw, v \rangle$. -/
def skewCalderonForm
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (p q : HminusHalf × Hhalf) : ℝ :=
  -duality q.1 (K p.2) + duality q.1 (V p.1) +
    duality (K' p.1) q.2 + duality (D p.2) q.2

/-- Definitional unfolding of `BoundaryElement.skewCalderonForm`. -/
theorem skewCalderonForm_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (p q : HminusHalf × Hhalf) :
    skewCalderonForm duality V K K' D p q =
      -duality q.1 (K p.2) + duality q.1 (V p.1) +
        duality (K' p.1) q.2 + duality (D p.2) q.2 := by
  rw [skewCalderonForm]

/-- Evaluation lemma for `BoundaryElement.skewCalderonForm`. -/
@[simp, grind =]
theorem skewCalderonForm_apply
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (lam mu : HminusHalf) (w v : Hhalf) :
    skewCalderonForm duality V K K' D (lam, w) (mu, v) =
      -duality mu (K w) + duality mu (V lam) +
        duality (K' lam) v + duality (D w) v := by
  rw [skewCalderonForm]

/-- Full multitrace Calderón bilinear form
$\mathcal{C}[(\lambda, w), (\mu, v)] =
\langle (\tfrac{1}{2}I - K)w, \mu \rangle + \langle V\lambda, \mu \rangle +
\langle (\tfrac{1}{2}I + K')\lambda, v \rangle + \langle Dw, v \rangle$. -/
noncomputable def fullCalderonForm
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (p q : HminusHalf × Hhalf) : ℝ :=
  (1 / 2 : ℝ) * duality q.1 p.2 - duality q.1 (K p.2) + duality q.1 (V p.1) +
    (1 / 2 : ℝ) * duality p.1 q.2 + duality (K' p.1) q.2 + duality (D p.2) q.2

/-- Definitional unfolding of `BoundaryElement.fullCalderonForm`. -/
theorem fullCalderonForm_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (p q : HminusHalf × Hhalf) :
    fullCalderonForm duality V K K' D p q =
      (1 / 2 : ℝ) * duality q.1 p.2 - duality q.1 (K p.2) + duality q.1 (V p.1) +
        (1 / 2 : ℝ) * duality p.1 q.2 + duality (K' p.1) q.2 + duality (D p.2) q.2 := by
  rw [fullCalderonForm]

/-- Relation between `fullCalderonForm` and `skewCalderonForm`. -/
theorem fullCalderonForm_eq_skewCalderonForm_add
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (p q : HminusHalf × Hhalf) :
    fullCalderonForm duality V K K' D p q =
      skewCalderonForm duality V K K' D p q +
        (1 / 2 : ℝ) * duality q.1 p.2 + (1 / 2 : ℝ) * duality p.1 q.2 := by
  rw [fullCalderonForm_def, skewCalderonForm_def]
  ring

/-- **Calderón trace identity for the skew-symmetric multitrace form**: if `(lam, w)` satisfies the
two interior Calderón relations, then
$\tilde{\mathcal{C}}[(\lambda, w), (\mu, v)] =
\tfrac{1}{2}\langle w, \mu \rangle + \tfrac{1}{2}\langle \lambda, v \rangle$. -/
theorem skewCalderonForm_eq_half_pairing
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    {lam : HminusHalf} {w : Hhalf}
    (hCald1 : ∀ mu : HminusHalf,
      duality mu w = (1 / 2 : ℝ) * duality mu w - duality mu (K w) + duality mu (V lam))
    (hCald2 : ∀ v : Hhalf,
      duality lam v = (1 / 2 : ℝ) * duality lam v + duality (K' lam) v + duality (D w) v)
    (mu : HminusHalf) (v : Hhalf) :
    skewCalderonForm duality V K K' D (lam, w) (mu, v) =
      (1 / 2 : ℝ) * duality mu w + (1 / 2 : ℝ) * duality lam v := by
  have h1 := hCald1 mu
  have h2 := hCald2 v
  rw [skewCalderonForm_apply]
  linarith

/-- **Calderón trace identity for the full multitrace form**: if `(lam, w)` satisfies the two
interior Calderón relations, then
$\mathcal{C}[(\lambda, w), (\mu, v)] = \langle w, \mu \rangle + \langle \lambda, v \rangle$. -/
theorem fullCalderonForm_eq_pairing
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    {lam : HminusHalf} {w : Hhalf}
    (hCald1 : ∀ mu : HminusHalf,
      duality mu w = (1 / 2 : ℝ) * duality mu w - duality mu (K w) + duality mu (V lam))
    (hCald2 : ∀ v : Hhalf,
      duality lam v = (1 / 2 : ℝ) * duality lam v + duality (K' lam) v + duality (D w) v)
    (mu : HminusHalf) (v : Hhalf) :
    fullCalderonForm duality V K K' D (lam, w) (mu, v) =
      duality mu w + duality lam v := by
  rw [fullCalderonForm_eq_skewCalderonForm_add,
    skewCalderonForm_eq_half_pairing duality V K K' D hCald1 hCald2 mu v]
  ring

/-- **Diagonal adjoint cancellation**: when $K'$ is the adjoint of $K$ under `duality`, the
off-diagonal terms of $\tilde{\mathcal{C}}$ cancel on the diagonal, leaving
$\tilde{\mathcal{C}}[(\mu, v), (\mu, v)] = \langle V\mu, \mu \rangle + \langle Dv, v \rangle$. -/
theorem skewCalderonForm_self
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (hAdj : ∀ (lam : HminusHalf) (v : Hhalf), duality (K' lam) v = duality lam (K v))
    (mu : HminusHalf) (v : Hhalf) :
    skewCalderonForm duality V K K' D (mu, v) (mu, v) =
      duality mu (V mu) + duality (D v) v := by
  rw [skewCalderonForm_apply, hAdj mu v]
  ring

/-- Continuity bound for `skewCalderonForm` in `traceProductNorm` given upper bounds on the four
boundary integral operators and the duality pairing. -/
theorem abs_skewCalderonForm_le
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    {C_pair C_V C_K C_K' C_D : ℝ}
    (hC_pair : 0 ≤ C_pair)
    (hpair : ∀ (lam : HminusHalf) (v : Hhalf), |duality lam v| ≤ C_pair * ‖lam‖ * ‖v‖)
    (hV : ∀ lam : HminusHalf, ‖V lam‖ ≤ C_V * ‖lam‖)
    (hK : ∀ w : Hhalf, ‖K w‖ ≤ C_K * ‖w‖)
    (hK' : ∀ lam : HminusHalf, ‖K' lam‖ ≤ C_K' * ‖lam‖)
    (hD : ∀ w : Hhalf, ‖D w‖ ≤ C_D * ‖w‖)
    (p q : HminusHalf × Hhalf) :
    |skewCalderonForm duality V K K' D p q| ≤
      C_pair * (max C_V (max C_K (max C_K' C_D))) *
        traceProductNorm p * traceProductNorm q := by
  set M_op : ℝ := max C_V (max C_K (max C_K' C_D))
  have hCV_le : C_V ≤ M_op := le_max_left _ _
  have hCK_le : C_K ≤ M_op := (le_max_left _ _).trans (le_max_right _ _)
  have hCK'_le : C_K' ≤ M_op :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCD_le : C_D ≤ M_op :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1 : |duality q.1 (K p.2)| ≤ C_pair * M_op * ‖q.1‖ * ‖p.2‖ := by
    calc |duality q.1 (K p.2)|
      _ ≤ C_pair * ‖q.1‖ * ‖K p.2‖ := hpair q.1 (K p.2)
      _ ≤ C_pair * ‖q.1‖ * (C_K * ‖p.2‖) :=
          mul_le_mul_of_nonneg_left (hK p.2) (mul_nonneg hC_pair (norm_nonneg q.1))
      _ ≤ C_pair * ‖q.1‖ * (M_op * ‖p.2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCK_le (norm_nonneg p.2))
            (mul_nonneg hC_pair (norm_nonneg q.1))
      _ = C_pair * M_op * ‖q.1‖ * ‖p.2‖ := by ring
  have h2 : |duality q.1 (V p.1)| ≤ C_pair * M_op * ‖q.1‖ * ‖p.1‖ := by
    calc |duality q.1 (V p.1)|
      _ ≤ C_pair * ‖q.1‖ * ‖V p.1‖ := hpair q.1 (V p.1)
      _ ≤ C_pair * ‖q.1‖ * (C_V * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (hV p.1) (mul_nonneg hC_pair (norm_nonneg q.1))
      _ ≤ C_pair * ‖q.1‖ * (M_op * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCV_le (norm_nonneg p.1))
            (mul_nonneg hC_pair (norm_nonneg q.1))
      _ = C_pair * M_op * ‖q.1‖ * ‖p.1‖ := by ring
  have h3 : |duality (K' p.1) q.2| ≤ C_pair * M_op * ‖p.1‖ * ‖q.2‖ := by
    calc |duality (K' p.1) q.2|
      _ ≤ C_pair * ‖K' p.1‖ * ‖q.2‖ := hpair (K' p.1) q.2
      _ ≤ C_pair * (C_K' * ‖p.1‖) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hK' p.1) hC_pair) (norm_nonneg q.2)
      _ ≤ C_pair * (M_op * ‖p.1‖) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hCK'_le (norm_nonneg p.1)) hC_pair)
            (norm_nonneg q.2)
      _ = C_pair * M_op * ‖p.1‖ * ‖q.2‖ := by ring
  have h4 : |duality (D p.2) q.2| ≤ C_pair * M_op * ‖p.2‖ * ‖q.2‖ := by
    calc |duality (D p.2) q.2|
      _ ≤ C_pair * ‖D p.2‖ * ‖q.2‖ := hpair (D p.2) q.2
      _ ≤ C_pair * (C_D * ‖p.2‖) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hD p.2) hC_pair) (norm_nonneg q.2)
      _ ≤ C_pair * (M_op * ‖p.2‖) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hCD_le (norm_nonneg p.2)) hC_pair)
            (norm_nonneg q.2)
      _ = C_pair * M_op * ‖p.2‖ * ‖q.2‖ := by ring
  have htri : |skewCalderonForm duality V K K' D p q| ≤
      |duality q.1 (K p.2)| + |duality q.1 (V p.1)| +
        |duality (K' p.1) q.2| + |duality (D p.2) q.2| := by
    rw [skewCalderonForm_def]
    have ha1 := abs_add_le
      (-duality q.1 (K p.2) + duality q.1 (V p.1) + duality (K' p.1) q.2)
      (duality (D p.2) q.2)
    have ha2 := abs_add_le
      (-duality q.1 (K p.2) + duality q.1 (V p.1)) (duality (K' p.1) q.2)
    have ha3 := abs_add_le (-duality q.1 (K p.2)) (duality q.1 (V p.1))
    rw [abs_neg] at ha3
    linarith
  have hexpand : C_pair * M_op * traceProductNorm p * traceProductNorm q =
      C_pair * M_op * ‖q.1‖ * ‖p.2‖ + C_pair * M_op * ‖q.1‖ * ‖p.1‖ +
        C_pair * M_op * ‖p.1‖ * ‖q.2‖ + C_pair * M_op * ‖p.2‖ * ‖q.2‖ := by
    simp only [traceProductNorm_def]
    ring
  linarith

/-- Continuity bound for `fullCalderonForm` in `traceProductNorm`. -/
theorem abs_fullCalderonForm_le
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    {C_pair C_V C_K C_K' C_D : ℝ}
    (hC_pair : 0 ≤ C_pair)
    (hpair : ∀ (lam : HminusHalf) (v : Hhalf), |duality lam v| ≤ C_pair * ‖lam‖ * ‖v‖)
    (hV : ∀ lam : HminusHalf, ‖V lam‖ ≤ C_V * ‖lam‖)
    (hK : ∀ w : Hhalf, ‖K w‖ ≤ C_K * ‖w‖)
    (hK' : ∀ lam : HminusHalf, ‖K' lam‖ ≤ C_K' * ‖lam‖)
    (hD : ∀ w : Hhalf, ‖D w‖ ≤ C_D * ‖w‖)
    (p q : HminusHalf × Hhalf) :
    |fullCalderonForm duality V K K' D p q| ≤
      C_pair * (max C_V (max C_K (max C_K' C_D)) + 1 / 2) *
        traceProductNorm p * traceProductNorm q := by
  rw [fullCalderonForm_eq_skewCalderonForm_add]
  have hskew := abs_skewCalderonForm_le duality V K K' D hC_pair hpair hV hK hK' hD p q
  have hp1 : |(1 / 2 : ℝ) * duality q.1 p.2| ≤ (1 / 2 : ℝ) * C_pair * ‖q.1‖ * ‖p.2‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [hpair q.1 p.2]
  have hp2 : |(1 / 2 : ℝ) * duality p.1 q.2| ≤ (1 / 2 : ℝ) * C_pair * ‖p.1‖ * ‖q.2‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [hpair p.1 q.2]
  have htri : |skewCalderonForm duality V K K' D p q +
      (1 / 2 : ℝ) * duality q.1 p.2 + (1 / 2 : ℝ) * duality p.1 q.2| ≤
      |skewCalderonForm duality V K K' D p q| +
        |(1 / 2 : ℝ) * duality q.1 p.2| + |(1 / 2 : ℝ) * duality p.1 q.2| := by
    have ha1 := abs_add_le
      (skewCalderonForm duality V K K' D p q + (1 / 2 : ℝ) * duality q.1 p.2)
      ((1 / 2 : ℝ) * duality p.1 q.2)
    have ha2 := abs_add_le
      (skewCalderonForm duality V K K' D p q) ((1 / 2 : ℝ) * duality q.1 p.2)
    linarith
  have hextra : (1 / 2 : ℝ) * C_pair * ‖q.1‖ * ‖p.2‖ + (1 / 2 : ℝ) * C_pair * ‖p.1‖ * ‖q.2‖ ≤
      C_pair * (1 / 2 : ℝ) * traceProductNorm p * traceProductNorm q := by
    simp only [traceProductNorm_def]
    have hnn : 0 ≤ C_pair * (‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖) :=
      mul_nonneg hC_pair (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    nlinarith
  have hcollect : C_pair * (max C_V (max C_K (max C_K' C_D)) + 1 / 2) *
      traceProductNorm p * traceProductNorm q =
      C_pair * max C_V (max C_K (max C_K' C_D)) * traceProductNorm p * traceProductNorm q +
        C_pair * (1 / 2 : ℝ) * traceProductNorm p * traceProductNorm q := by ring
  linarith

/-- **Coercivity of $\tilde{\mathcal{C}}$ on $H^{-1/2}(\Gamma) \times H_*^{1/2}(\Gamma)$**:
from ellipticity of $V$ on $H^{-1/2}(\Gamma)$ and mean-zero ellipticity of $D$ on
`zeroMeanBoundarySubspace mean`, $\tilde{\mathcal{C}}[(\lambda, w), (\lambda, w)] \ge
\tfrac{1}{2}\min(c_V, c_D) \lvert\!\lvert\!\lvert (\lambda, w) \rvert\!\rvert\!\rvert^2$
whenever `w ∈ zeroMeanBoundarySubspace mean`. -/
theorem skewCalderonForm_coercive_on_zeroMean
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (mean : Hhalf →ₗ[ℝ] ℝ)
    {c_V c_D : ℝ} (hc_V : 0 < c_V) (hc_D : 0 < c_D)
    (hAdj : ∀ (lam : HminusHalf) (v : Hhalf), duality (K' lam) v = duality lam (K v))
    (hV_coerc : ∀ lam : HminusHalf, c_V * ‖lam‖ ^ 2 ≤ duality lam (V lam))
    (hD_coerc : ∀ w ∈ zeroMeanBoundarySubspace mean, c_D * ‖w‖ ^ 2 ≤ duality (D w) w)
    {lam : HminusHalf} {w : Hhalf} (hw : w ∈ zeroMeanBoundarySubspace mean) :
    ((1 / 2 : ℝ) * min c_V c_D) * traceProductNorm (lam, w) ^ 2 ≤
      skewCalderonForm duality V K K' D (lam, w) (lam, w) := by
  rw [skewCalderonForm_self duality V K K' D hAdj lam w]
  set m : ℝ := min c_V c_D
  have hm_pos : 0 < m := lt_min hc_V hc_D
  have hmV : m * ‖lam‖ ^ 2 ≤ duality lam (V lam) :=
    (mul_le_mul_of_nonneg_right (min_le_left c_V c_D) (sq_nonneg _)).trans (hV_coerc lam)
  have hmD : m * ‖w‖ ^ 2 ≤ duality (D w) w :=
    (mul_le_mul_of_nonneg_right (min_le_right c_V c_D) (sq_nonneg _)).trans (hD_coerc w hw)
  have hsq : traceProductNorm (lam, w) ^ 2 ≤ 2 * (‖lam‖ ^ 2 + ‖w‖ ^ 2) :=
    traceProductNorm_sq_le_two_mul (lam, w)
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * m)
  have hrhs : (1 / 2 : ℝ) * m * (2 * (‖lam‖ ^ 2 + ‖w‖ ^ 2)) = m * ‖lam‖ ^ 2 + m * ‖w‖ ^ 2 := by ring
  linarith

/-- Non-vacuity witness on $\mathbb{R} \times \mathbb{R}$: with $V = I$, $D = I$, $K = 0$, $K' = 0$,
and scalar multiplication duality, `skewCalderonForm` is coercive with constant $1 / 2$. -/
theorem exists_coercive_skewCalderonForm_witness :
    ∃ (duality : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (V : ℝ →L[ℝ] ℝ) (K : ℝ →L[ℝ] ℝ) (K' : ℝ →L[ℝ] ℝ) (D : ℝ →L[ℝ] ℝ)
      (mean : ℝ →ₗ[ℝ] ℝ),
      ∀ (lam w : ℝ), w ∈ zeroMeanBoundarySubspace mean →
        (1 / 2 : ℝ) * traceProductNorm (lam, w) ^ 2 ≤
          skewCalderonForm duality V K K' D (lam, w) (lam, w) := by
  refine ⟨ContinuousLinearMap.mul ℝ ℝ, ContinuousLinearMap.id ℝ ℝ, 0, 0,
    ContinuousLinearMap.id ℝ ℝ, 0, fun lam w _ ↦ ?_⟩
  have h := skewCalderonForm_coercive_on_zeroMean
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 0
    (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ) zero_lt_one zero_lt_one
    (fun _ _ ↦ by simp)
    (fun x ↦ by simp [Real.norm_eq_abs, sq])
    (fun y _ ↦ by simp [Real.norm_eq_abs, sq])
    (lam := lam) (w := w) ((mem_zeroMeanBoundarySubspace (0 : ℝ →ₗ[ℝ] ℝ) w).mpr rfl)
  simpa [min_self] using h

end CalderonForms

end BoundaryElement
