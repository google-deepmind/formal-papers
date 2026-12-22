module

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Hyperbolic Triangle Jacobian Positivity and Circle-Packing Admissibility

Strict positive definiteness (`Matrix.PosDef`) of the unified hyperbolic single-triangle Jacobian
`DiscreteConformal.hyperTriJacobian` across all eight vertex-weight configurations
$\varepsilon \in \{0, 1\}^3$, together with Thurston hyperbolic circle-packing
($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$) radius reparameterization, edge-length
comparability, polynomial expansion of the hyperbolic Gram determinant, and unconditional
admissibility for $u < 0$.

## Main declarations

- `DiscreteConformal.hyperTriJacobian_posDef`: strict positive definiteness of
  `hyperTriJacobian ε η u` for every admissible conformal factor `u` under `HyperTriStructCond ε η`.
- `DiscreteConformal.hyperRadiusOfU`, `DiscreteConformal.hyperUOfRadius`,
  `DiscreteConformal.strictMonoOn_hyperRadiusOfU`, `DiscreteConformal.strictMonoOn_hyperUOfRadius`:
  monotone diffeomorphism between $u_i \in (-\infty, 0)$ and $r_i \in (0, +\infty)$ via
  $u_i = \log \tanh(r_i / 2)$.
- `DiscreteConformal.hyperCoshEdgeLen_one_ge_mul_add`,
  `DiscreteConformal.hyperCoshEdgeLen_one_le_add`,
  `DiscreteConformal.hyperCoshEdgeLen_one_le_one_add_abs_mul`,
  `DiscreteConformal.hyperCoshEdgeLen_one_sub_one_ge`,
  `DiscreteConformal.hyperCoshEdgeLen_one_sub_one_ge_of_radius_ge`: single-edge comparability and
  uniform $\cosh l_k - 1$ lower bounds.
- `DiscreteConformal.hyperGramDet_eq_vertexCoords`,
  `DiscreteConformal.hyperGramDet_one_ge_of_thurston`,
  `DiscreteConformal.hyperGramDet_one_le_of_thurston`,
  `DiscreteConformal.isHyperTriAdmissible_of_thurston`,
  `DiscreteConformal.isHyperTriAdmissible_of_circlePacking`: exact Gram polynomial expansion,
  quantitative lower/upper bounds, and unconditional Thurston admissibility.

## References

* Xu Xu, *Deformation of discrete conformal structures on surfaces*, arXiv:2312.02484 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace DiscreteConformal

/-! ### Strict positive definiteness of `hyperTriJacobian` -/

private lemma sylvester_3x3_pos {a b c d e f x0 x1 x2 : ℝ}
    (ha : 0 < a) (hD : 0 < a * b - d ^ 2)
    (hΔ : 0 < a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2)
    (hx : 0 < x0 ^ 2 + x1 ^ 2 + x2 ^ 2) :
    0 < x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2) := by
  have hid : a * (a * b - d ^ 2) *
      (x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2)) =
      (a * b - d ^ 2) * (a * x0 + d * x1 + e * x2) ^ 2 +
      ((a * b - d ^ 2) * x1 + (a * f - d * e) * x2) ^ 2 +
      a * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) * x2 ^ 2 := by ring
  have ht1 : 0 ≤ (a * b - d ^ 2) * (a * x0 + d * x1 + e * x2) ^ 2 := by positivity
  have ht2 : 0 ≤ ((a * b - d ^ 2) * x1 + (a * f - d * e) * x2) ^ 2 := sq_nonneg _
  have ht3 : 0 ≤ a * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) * x2 ^ 2 := by
    positivity
  by_contra! hle
  have hprod : a * (a * b - d ^ 2) *
      (x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have hz2 : x2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show a *
      (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) * x2 ^ 2 = 0 by linarith))
      |>.resolve_left (mul_pos ha hΔ).ne')
  have hz1 : x1 = 0 := by
    have hlin := sq_eq_zero_iff.mp (show ((a * b - d ^ 2) * x1 + (a * f - d * e) * x2) ^ 2 = 0 by
      linarith)
    rw [hz2, mul_zero, add_zero] at hlin; exact (mul_eq_zero.mp hlin).resolve_left hD.ne'
  have hz0 : x0 = 0 := by
    have hlin := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show (a * b - d ^ 2) *
      (a * x0 + d * x1 + e * x2) ^ 2 = 0 by linarith)).resolve_left hD.ne')
    rw [hz1, hz2, mul_zero, mul_zero, add_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left ha.ne'
  subst hz0 hz1 hz2; norm_num at hx

private lemma sq_add_sq_add_two_mul_pos {x0 x1 n2 : ℝ} (hx0 : 0 < x0) (hx1 : 0 < x1)
    (hn2 : 0 < 1 + n2) : 0 < x0 ^ 2 + x1 ^ 2 + 2 * n2 * x0 * x1 := by
  have hid : x0 ^ 2 + x1 ^ 2 + 2 * n2 * x0 * x1 =
      (x0 - x1) ^ 2 + 2 * (1 + n2) * x0 * x1 := by ring
  rw [hid]; positivity

private lemma lengthJacBracket_pos {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {r0 r1 r2 : ℝ} (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    0 < (ε 0 * r0 + η 2 * r1) * (ε 1 * r1 + η 0 * r2) * (ε 2 * r2 + η 1 * r0) +
        (ε 0 * r0 + η 1 * r2) * (ε 2 * r2 + η 0 * r1) * (ε 1 * r1 + η 2 * r0) := by
  have he0 := (h.2 0).2.2.1; have he1 := (h.2 1).2.2.1; have he2 := (h.2 2).2.2.1
  have hf0 := (h.2 0).2.2.2; have hf1 := (h.2 1).2.2.2; have hf2 := (h.2 2).2.2.2
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two,
    triPrev_two] at he0 he1 he2 hf0 hf1 hf2
  have hexp1 : ∀ e0 e1 e2 n0 n1 n2 : ℝ,
      (e0 * r0 + n2 * r1) * (e1 * r1 + n0 * r2) * (e2 * r2 + n1 * r0) +
        (e0 * r0 + n1 * r2) * (e2 * r2 + n0 * r1) * (e1 * r1 + n2 * r0) =
      2 * (e0 * e1 * e2 + n0 * n1 * n2) * r0 * r1 * r2 +
        (e0 * n0 + n1 * n2) * r0 * (e1 * r1 ^ 2 + e2 * r2 ^ 2) +
        (e1 * n1 + n2 * n0) * r1 * (e0 * r0 ^ 2 + e2 * r2 ^ 2) +
        (e2 * n2 + n0 * n1) * r2 * (e0 * r0 ^ 2 + e1 * r1 ^ 2) := fun _ _ _ _ _ _ ↦ by ring
  have htwo1 : ∀ (n0 n1 n2 x0 x1 x2 : ℝ), 0 < x0 → 0 < x1 → 0 < x2 →
      0 < n0 → 0 < n1 → 0 < 1 + n2 → 0 ≤ n0 + n1 * n2 → 0 ≤ n1 + n2 * n0 →
      0 < (x0 + n2 * x1) * (x1 + n0 * x2) * (n1 * x0) +
          (x0 + n1 * x2) * (n0 * x1) * (x1 + n2 * x0) := by
    intro n0 n1 n2 x0 x1 x2 hx0 hx1 hx2 hn0 hn1 hn2 hfa hfb
    have hs := sq_add_sq_add_two_mul_pos hx0 hx1 hn2
    rw [show (x0 + n2 * x1) * (x1 + n0 * x2) * (n1 * x0) +
        (x0 + n1 * x2) * (n0 * x1) * (x1 + n2 * x0) =
        n0 * n1 * x2 * (x0 ^ 2 + x1 ^ 2 + 2 * n2 * x0 * x1) +
        (n0 + n1 * n2) * x0 * x1 ^ 2 + (n1 + n2 * n0) * x1 * x0 ^ 2 by ring]; positivity
  have hall1 : ∀ (n0 n1 n2 x0 x1 x2 : ℝ), 0 < x0 → 0 < x1 → 0 < x2 →
      0 < 1 + n2 → n2 < 0 → 0 ≤ n0 + n1 * n2 → 0 ≤ n1 + n2 * n0 → 0 ≤ n2 + n0 * n1 →
      0 < (x0 + n2 * x1) * (x1 + n0 * x2) * (x2 + n1 * x0) +
          (x0 + n1 * x2) * (x2 + n0 * x1) * (x1 + n2 * x0) := by
    intro n0 n1 n2 x0 x1 x2 hx0 hx1 hx2 hn2 hneg hfa hfb hfc
    have hs := sq_add_sq_add_two_mul_pos hx0 hx1 hn2
    have hsq : 0 < 1 - n2 ^ 2 := by nlinarith
    rw [show (x0 + n2 * x1) * (x1 + n0 * x2) * (x2 + n1 * x0) +
        (x0 + n1 * x2) * (x2 + n0 * x1) * (x1 + n2 * x0) =
        (n2 + n0 * n1) * x2 * (x0 ^ 2 + x1 ^ 2 + 2 * n2 * x0 * x1) +
        2 * (1 - n2 ^ 2) * x0 * x1 * x2 + (n0 + n1 * n2) * x0 * (x1 ^ 2 + x2 ^ 2) +
        (n1 + n2 * n0) * x1 * (x0 ^ 2 + x2 ^ 2) by ring]; positivity
  rcases h.1 0 with h0 | h0 <;> rcases h.1 1 with h1 | h1 <;> rcases h.1 2 with h2 | h2 <;>
    simp only [h0, h1, h2, zero_mul, mul_zero, zero_add, one_mul, mul_one]
      at he0 he1 he2 hf0 hf1 hf2 ⊢
  · positivity
  · positivity
  · positivity
  · linarith [htwo1 (η 1) (η 2) (η 0) r1 r2 r0 hr1 hr2 hr0 he1 he2 he0 (by linarith) (by linarith)]
  · positivity
  · linarith [htwo1 (η 2) (η 0) (η 1) r2 r0 r1 hr2 hr0 hr1 he2 he0 he1 (by linarith) (by linarith)]
  · exact htwo1 (η 0) (η 1) (η 2) r0 r1 r2 hr0 hr1 hr2 he0 he1 he2 (by linarith) (by linarith)
  · by_cases hn2 : η 2 < 0
    · exact hall1 (η 0) (η 1) (η 2) r0 r1 r2 hr0 hr1 hr2 he2 hn2
        (by linarith) (by linarith) (by linarith)
    · by_cases hn1 : η 1 < 0
      · linarith [hall1 (η 2) (η 0) (η 1) r2 r0 r1 hr2 hr0 hr1 he1 hn1
          (by linarith) (by linarith) (by linarith)]
      · by_cases hn0 : η 0 < 0
        · linarith [hall1 (η 1) (η 2) (η 0) r1 r2 r0 hr1 hr2 hr0 he0 hn0
            (by linarith) (by linarith) (by linarith)]
        · push Not at hn0 hn1 hn2
          have hex := hexp1 1 1 1 (η 0) (η 1) (η 2)
          simp only [one_mul, mul_one] at hex; rw [hex]; positivity

private lemma minor01_id (c0 c1 c2 C0 C1 C2 : ℝ) :
    let d0 := c0 ^ 2 - 1; let d1 := c1 ^ 2 - 1; let d2 := c2 ^ 2 - 1
    let N0 := C1 * (c0 * c1 - c2) + C2 * (c0 * c2 - c1) + C0 * (1 - c0 ^ 2)
    let N1 := C2 * (c1 * c2 - c0) + C0 * (c1 * c0 - c2) + C1 * (1 - c1 ^ 2)
    let N2 := C0 * (c2 * c0 - c1) + C1 * (c2 * c1 - c0) + C2 * (1 - c2 ^ 2)
    let M0 := c2 * d1 * N2 + c1 * d2 * N1
    let M1 := c2 * d0 * N2 + c0 * d2 * N0
    let G := 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2
    C2 * (M0 * M1 - d1 * d0 * N2 ^ 2) =
      d2 * G * (c1 * c0 * ((c2 * C0 - C1) * (c0 * C1 - C2) * (c1 * C2 - C0) +
        (c2 * C1 - C0) * (c0 * C2 - C1) * (c1 * C0 - C2)) +
        (c1 * C0 - C2) * (c0 * C1 - C2) * N2) := by
  dsimp only; ring

private lemma diag0_pos_of_minor {c0 c1 c2 C0 C1 C2 M0 M1 N2 d0 d1 d2 G : ℝ}
    (hc0 : 1 < c0) (hc1 : 1 < c1) (hc2 : 1 < c2) (hG : 0 < G)
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hj0 : 0 < c0 * C1 - C2) (hj1 : 0 < c1 * C0 - C2)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hN2 : 0 < N2)
    (hD01 : 0 < M0 * M1 - d1 * d0 * N2 ^ 2)
    (hsum_id : c0 * M0 + c1 * M1 =
      c1 * c0 * G * (c2 - 1) * (C0 + C1) + (c1 + c0) * (c1 * c0 - c2) * N2)
    (hlin1 : (c2 * c1 - c0) * M0 + d1 * (c2 * c0 - c1) * N2 = c1 * d2 * G * (c1 * C0 - C2))
    (hlin2 : (c2 * c0 - c1) * M1 + d0 * (c2 * c1 - c0) * N2 = c0 * d2 * G * (c0 * C1 - C2)) :
    0 < M0 := by
  rcases le_or_gt 0 (c1 * c0 - c2) with hK2 | hK2
  · have hc2' : 0 < c2 - 1 := by linarith
    have hpos : 0 < c0 * M0 + c1 * M1 := hsum_id ▸ by positivity
    have hsq_nonneg : 0 ≤ d1 * d0 * N2 ^ 2 := by positivity
    have hMM : 0 < M0 * M1 := by linarith
    by_contra! hle
    have hc0M0 : c0 * M0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    have hM1_pos : 0 < M1 := pos_of_mul_pos_right (by linarith : 0 < c1 * M1) (by linarith)
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hM1_pos.le]
  · have hK0 : 0 < c2 * c1 - c0 := by nlinarith
    have hK1 : 0 < c2 * c0 - c1 := by nlinarith
    have h1 : 0 < (c2 * c1 - c0) * M0 + d1 * (c2 * c0 - c1) * N2 := hlin1 ▸ by positivity
    have h2 : 0 < (c2 * c0 - c1) * M1 + d0 * (c2 * c1 - c0) * N2 := hlin2 ▸ by positivity
    by_contra! hle
    have hid : d0 * (c2 * c1 - c0) * N2 *
          ((c2 * c1 - c0) * M0 + d1 * (c2 * c0 - c1) * N2) +
        (-(c2 * c1 - c0) * M0) *
          ((c2 * c0 - c1) * M1 + d0 * (c2 * c1 - c0) * N2) +
        (c2 * c1 - c0) * (c2 * c0 - c1) * (M0 * M1 - d1 * d0 * N2 ^ 2) = 0 := by ring
    have ht1 : 0 < d0 * (c2 * c1 - c0) * N2 *
        ((c2 * c1 - c0) * M0 + d1 * (c2 * c0 - c1) * N2) := by positivity
    have ht2 : 0 ≤ (-(c2 * c1 - c0) * M0) *
        ((c2 * c0 - c1) * M1 + d0 * (c2 * c1 - c0) * N2) :=
      mul_nonneg (by nlinarith) h2.le
    have ht3 : 0 < (c2 * c1 - c0) * (c2 * c0 - c1) * (M0 * M1 - d1 * d0 * N2 ^ 2) := by
      positivity
    linarith

private lemma det3_scaled_id {c0 c1 c2 C0 C1 C2 d0 d1 d2 N0 N1 N2 M0 M1 M2 G : ℝ}
    (hd0 : d0 = c0 ^ 2 - 1) (hd1 : d1 = c1 ^ 2 - 1) (hd2 : d2 = c2 ^ 2 - 1)
    (hN0 : N0 = C1 * (c0 * c1 - c2) + C2 * (c0 * c2 - c1) + C0 * (1 - c0 ^ 2))
    (hN1 : N1 = C2 * (c1 * c2 - c0) + C0 * (c1 * c0 - c2) + C1 * (1 - c1 ^ 2))
    (hN2 : N2 = C0 * (c2 * c0 - c1) + C1 * (c2 * c1 - c0) + C2 * (1 - c2 ^ 2))
    (hM0 : M0 = c2 * d1 * N2 + c1 * d2 * N1)
    (hM1 : M1 = c2 * d0 * N2 + c0 * d2 * N0)
    (hM2 : M2 = c1 * d0 * N1 + c0 * d1 * N0)
    (hG : G = 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) :
    (M0 * d0) * (M1 * d1) * (M2 * d2) +
        2 * (-d1 * d0 * N2) * (-d2 * d0 * N1) * (-d2 * d1 * N0) -
        (M0 * d0) * (-d2 * d1 * N0) ^ 2 - (M1 * d1) * (-d2 * d0 * N1) ^ 2 -
        (M2 * d2) * (-d1 * d0 * N2) ^ 2 =
      G ^ 2 * ((d0 * d1 * d2) ^ 2 * ((c2 * C0 - C1) * (c0 * C1 - C2) * (c1 * C2 - C0) +
        (c2 * C1 - C0) * (c0 * C2 - C1) * (c1 * C0 - C2))) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -d0 | 0, 1 => c1 * c0 - c2 | 0, 2 => c2 * c0 - c1
    | 1, 0 => c1 * c0 - c2 | 1, 1 => -d1 | 1, 2 => c2 * c1 - c0
    | 2, 0 => c2 * c0 - c1 | 2, 1 => c2 * c1 - c0 | 2, 2 => -d2
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => c0 * C1 - C2 | 0, 2 => c0 * C2 - C1
    | 1, 0 => c1 * C0 - C2 | 1, 1 => 0 | 1, 2 => c1 * C2 - C0
    | 2, 0 => c2 * C0 - C1 | 2, 1 => c2 * C1 - C0 | 2, 2 => 0
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![d1 * d2, d0 * d2, d0 * d1]
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => M0 * d0 | 0, 1 => -d1 * d0 * N2 | 0, 2 => -d2 * d0 * N1
    | 1, 0 => -d1 * d0 * N2 | 1, 1 => M1 * d1 | 1, 2 => -d2 * d1 * N0
    | 2, 0 => -d2 * d0 * N1 | 2, 1 => -d2 * d1 * N0 | 2, 2 => M2 * d2
  have hAB : A * (P * B) = T := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.of_apply,
        A, B, P, T, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        one_ne_zero, zero_ne_one, (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hM0, hM1, hM2, hN0, hN1, hN2, hd0, hd1, hd2] <;> ring
  have hdetT : T.det = A.det * (P.det * B.det) := by rw [← Matrix.det_mul, ← Matrix.det_mul, hAB]
  have hA : A.det = G ^ 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, A, Fin.isValue]
    rw [hd0, hd1, hd2, hG]; ring
  have hB : B.det = (c2 * C0 - C1) * (c0 * C1 - C2) * (c1 * C2 - C0) +
      (c2 * C1 - C0) * (c0 * C2 - C1) * (c1 * C0 - C2) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, B, Fin.isValue]; ring
  have hP : P.det = (d0 * d1 * d2) ^ 2 := by
    simp only [Matrix.det_diagonal, Fin.prod_univ_three, P, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  have hT : T.det = (M0 * d0) * (M1 * d1) * (M2 * d2) +
      2 * (-d1 * d0 * N2) * (-d2 * d0 * N1) * (-d2 * d1 * N0) -
      (M0 * d0) * (-d2 * d1 * N0) ^ 2 - (M1 * d1) * (-d2 * d0 * N1) ^ 2 -
      (M2 * d2) * (-d1 * d0 * N2) ^ 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, T, Fin.isValue]; ring
  rw [← hT, hdetT, hA, hP, hB]

private lemma quadForm_algebraic_pos {c0 c1 c2 C0 C1 C2 sG x0 x1 x2 N0 N1 N2 : ℝ}
    (hc0 : 1 < c0) (hc1 : 1 < c1) (hc2 : 1 < c2)
    (hG : 0 < 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2)
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hC2 : 0 < C2) (hsG : 0 < sG)
    (hj0 : 0 < c0 * C1 - C2) (hj1 : 0 < c1 * C0 - C2)
    (hJ : 0 < (c2 * C0 - C1) * (c0 * C1 - C2) * (c1 * C2 - C0) +
      (c2 * C1 - C0) * (c0 * C2 - C1) * (c1 * C0 - C2))
    (hN0_def : N0 = C1 * (c0 * c1 - c2) + C2 * (c0 * c2 - c1) + C0 * (1 - c0 ^ 2))
    (hN1_def : N1 = C2 * (c1 * c2 - c0) + C0 * (c1 * c0 - c2) + C1 * (1 - c1 ^ 2))
    (hN2_def : N2 = C0 * (c2 * c0 - c1) + C1 * (c2 * c1 - c0) + C2 * (1 - c2 ^ 2))
    (hN2 : 0 < N2) (hx : 0 < x0 ^ 2 + x1 ^ 2 + x2 ^ 2) :
    let w0 := N0 / ((c0 ^ 2 - 1) * sG)
    let w1 := N1 / ((c1 ^ 2 - 1) * sG)
    let w2 := N2 / ((c2 ^ 2 - 1) * sG)
    0 < x0 * ((c1 * w1 + c2 * w2) * x0 - w2 * x1 - w1 * x2) +
        x1 * (-w2 * x0 + (c2 * w2 + c0 * w0) * x1 - w0 * x2) +
        x2 * (-w1 * x0 - w0 * x1 + (c0 * w0 + c1 * w1) * x2) := by
  intro w0 w1 w2
  set d0 := c0 ^ 2 - 1; set d1 := c1 ^ 2 - 1; set d2 := c2 ^ 2 - 1
  have hd0 : 0 < d0 := by nlinarith
  have hd1 : 0 < d1 := by nlinarith
  have hd2 : 0 < d2 := by nlinarith
  set M0 := c2 * d1 * N2 + c1 * d2 * N1
  set M1 := c2 * d0 * N2 + c0 * d2 * N0
  set M2 := c1 * d0 * N1 + c0 * d1 * N0
  set G := 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2
  have hD01 : 0 < M0 * M1 - d1 * d0 * N2 ^ 2 := by
    have hmin := minor01_id c0 c1 c2 C0 C1 C2
    dsimp only at hmin
    rw [← hN0_def, ← hN1_def, ← hN2_def,
      ← show d0 = c0 ^ 2 - 1 from rfl, ← show d1 = c1 ^ 2 - 1 from rfl,
      ← show d2 = c2 ^ 2 - 1 from rfl, ← show M0 = c2 * d1 * N2 + c1 * d2 * N1 from rfl,
      ← show M1 = c2 * d0 * N2 + c0 * d2 * N0 from rfl,
      ← show G = 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2 from rfl] at hmin
    exact pos_of_mul_pos_right (hmin ▸ by positivity) hC2.le
  have hM0 : 0 < M0 := diag0_pos_of_minor hc0 hc1 hc2 hG hC0 hC1 hj0 hj1 hd0 hd1 hd2 hN2 hD01
    (by dsimp only [M0, M1, G, d0, d1, d2]; rw [hN0_def, hN1_def, hN2_def]; ring)
    (by dsimp only [M0, G, d1, d2]; rw [hN1_def, hN2_def]; ring)
    (by dsimp only [M1, G, d0, d2]; rw [hN0_def, hN2_def]; ring)
  have hdet : 0 < (M0 * d0) * (M1 * d1) * (M2 * d2) +
      2 * (-d1 * d0 * N2) * (-d2 * d0 * N1) * (-d2 * d1 * N0) -
      (M0 * d0) * (-d2 * d1 * N0) ^ 2 - (M1 * d1) * (-d2 * d0 * N1) ^ 2 -
      (M2 * d2) * (-d1 * d0 * N2) ^ 2 := by
    rw [det3_scaled_id rfl rfl rfl hN0_def hN1_def hN2_def rfl rfl rfl rfl]; positivity
  have hsylv := sylvester_3x3_pos
    (a := M0 * d0) (b := M1 * d1) (c := M2 * d2)
    (d := -d1 * d0 * N2) (e := -d2 * d0 * N1) (f := -d2 * d1 * N0) (mul_pos hM0 hd0)
    (by
      rw [show (M0 * d0) * (M1 * d1) - (-d1 * d0 * N2) ^ 2 =
        d1 * d0 * (M0 * M1 - d1 * d0 * N2 ^ 2) by ring]
      positivity) hdet hx
  have hD_pos : 0 < d2 * d1 * d0 * sG := by positivity
  have hclear : d2 * d1 * d0 * sG *
      (x0 * ((c1 * w1 + c2 * w2) * x0 - w2 * x1 - w1 * x2) +
       x1 * (-w2 * x0 + (c2 * w2 + c0 * w0) * x1 - w0 * x2) +
       x2 * (-w1 * x0 - w0 * x1 + (c0 * w0 + c1 * w1) * x2)) =
      x0 * (M0 * d0 * x0 + (-d1 * d0 * N2) * x1 + (-d2 * d0 * N1) * x2) +
      x1 * ((-d1 * d0 * N2) * x0 + M1 * d1 * x1 + (-d2 * d1 * N0) * x2) +
      x2 * ((-d2 * d0 * N1) * x0 + (-d2 * d1 * N0) * x1 + M2 * d2 * x2) := by
    have hd0' : d0 ≠ 0 := hd0.ne'; have hd1' : d1 ≠ 0 := hd1.ne'
    have hd2' : d2 ≠ 0 := hd2.ne'; have hsG' : sG ≠ 0 := hsG.ne'
    dsimp only [w0, w1, w2, M0, M1, M2]
    rw [← show d0 = c0 ^ 2 - 1 from rfl, ← show d1 = c1 ^ 2 - 1 from rfl,
      ← show d2 = c2 ^ 2 - 1 from rfl]
    field_simp; ring
  exact pos_of_mul_pos_right (hclear ▸ hsylv) hD_pos.le

private lemma coshEdge_deriv_eq_sub' {εi ηk Ci Cj Si Sj : ℝ}
    (hi : Ci ^ 2 - εi * Si ^ 2 = 1) :
    Si * (εi * Si * Cj + ηk * Ci * Sj) = (Ci * Cj + ηk * Si * Sj) * Ci - Cj := by
  linear_combination -Cj * hi

private lemma hyperTriJacobian_quadForm_pos_of_pos2 {ε η u x : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : IsHyperTriAdmissible ε η u)
    (hη0 : 0 ≤ η 0) (hη1 : 0 ≤ η 1) (hN2 : 0 < hyperEdgeWeightNum ε η u 2)
    (hx : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :
    0 < dotProduct x ((hyperTriJacobian ε η u).mulVec x) := by
  set c0 := hyperCoshEdgeLen ε η u 0; set c1 := hyperCoshEdgeLen ε η u 1
  set c2 := hyperCoshEdgeLen ε η u 2; set C0 := hyperVertexCosh (ε 0) (u 0)
  set C1 := hyperVertexCosh (ε 1) (u 1); set C2 := hyperVertexCosh (ε 2) (u 2)
  set S0 := hyperVertexSinh (ε 0) (u 0); set S1 := hyperVertexSinh (ε 1) (u 1)
  set S2 := hyperVertexSinh (ε 2) (u 2)
  have hC0 := hyperVertexCosh_pos (h.1 0) (hu.1 0); have hC1 := hyperVertexCosh_pos (h.1 1) (hu.1 1)
  have hC2 := hyperVertexCosh_pos (h.1 2) (hu.1 2); have hS0 := hyperVertexSinh_pos (h.1 0) (hu.1 0)
  have hS1 := hyperVertexSinh_pos (h.1 1) (hu.1 1); have hS2 := hyperVertexSinh_pos (h.1 2) (hu.1 2)
  have hsq0 := hyperVertexCosh_sq_sub_mul_sinh_sq (h.1 0)
    (one_sub_mul_exp_two_pos (h.1 0) (hu.1 0)).ne'
  have hsq1 := hyperVertexCosh_sq_sub_mul_sinh_sq (h.1 1)
    (one_sub_mul_exp_two_pos (h.1 1) (hu.1 1)).ne'
  have hsq2 := hyperVertexCosh_sq_sub_mul_sinh_sq (h.1 2)
    (one_sub_mul_exp_two_pos (h.1 2) (hu.1 2)).ne'
  have hJ : 0 < (c2 * C0 - C1) * (c0 * C1 - C2) * (c1 * C2 - C0) +
      (c2 * C1 - C0) * (c0 * C2 - C1) * (c1 * C0 - C2) := by
    let r0 := S0 * C1 * C2; let r1 := C0 * S1 * C2; let r2 := C0 * C1 * S2
    have hB := lengthJacBracket_pos h (r0 := r0) (r1 := r1) (r2 := r2)
      (by positivity) (by positivity) (by positivity)
    have ha0 : c2 * C0 - C1 = S0 * (ε 0 * S0 * C1 + η 2 * C0 * S1) :=
      (coshEdge_deriv_eq_sub' (ηk := η 2) (Cj := C1) (Sj := S1) hsq0).symm
    have ha1 : c2 * C1 - C0 = S1 * (ε 1 * S1 * C0 + η 2 * C1 * S0) := by
      have hid := coshEdge_deriv_eq_sub' (ηk := η 2) (Cj := C0) (Sj := S0) hsq1
      change (C0 * C1 + η 2 * S0 * S1) * C1 - C0 = _; linear_combination -hid
    have ha2 : c0 * C1 - C2 = S1 * (ε 1 * S1 * C2 + η 0 * C1 * S2) :=
      (coshEdge_deriv_eq_sub' (ηk := η 0) (Cj := C2) (Sj := S2) hsq1).symm
    have ha3 : c0 * C2 - C1 = S2 * (ε 2 * S2 * C1 + η 0 * C2 * S1) := by
      have hid := coshEdge_deriv_eq_sub' (ηk := η 0) (Cj := C1) (Sj := S1) hsq2
      change (C1 * C2 + η 0 * S1 * S2) * C2 - C1 = _; linear_combination -hid
    have ha4 : c1 * C2 - C0 = S2 * (ε 2 * S2 * C0 + η 1 * C2 * S0) :=
      (coshEdge_deriv_eq_sub' (ηk := η 1) (Cj := C0) (Sj := S0) hsq2).symm
    have ha5 : c1 * C0 - C2 = S0 * (ε 0 * S0 * C2 + η 1 * C0 * S2) := by
      have hid := coshEdge_deriv_eq_sub' (ηk := η 1) (Cj := C2) (Sj := S2) hsq0
      change (C2 * C0 + η 1 * S2 * S0) * C0 - C2 = _; linear_combination -hid
    have hmul : C0 ^ 3 * C1 ^ 3 * C2 ^ 3 *
        ((c2 * C0 - C1) * (c0 * C1 - C2) * (c1 * C2 - C0) +
         (c2 * C1 - C0) * (c0 * C2 - C1) * (c1 * C0 - C2)) =
        r0 * r1 * r2 * ((ε 0 * r0 + η 2 * r1) * (ε 1 * r1 + η 0 * r2) * (ε 2 * r2 + η 1 * r0) +
          (ε 0 * r0 + η 1 * r2) * (ε 2 * r2 + η 0 * r1) * (ε 1 * r1 + η 2 * r0)) := by
      rw [ha0, ha1, ha2, ha3, ha4, ha5]; dsimp only [r0, r1, r2]; ring
    have hrhs : 0 < r0 * r1 * r2 *
        ((ε 0 * r0 + η 2 * r1) * (ε 1 * r1 + η 0 * r2) * (ε 2 * r2 + η 1 * r0) +
         (ε 0 * r0 + η 1 * r2) * (ε 2 * r2 + η 0 * r1) * (ε 1 * r1 + η 2 * r0)) := by positivity
    exact pos_of_mul_pos_right (hmul.symm ▸ hrhs) (by positivity)
  have hj1 : 0 < c1 * C0 - C2 := by
    have hid := coshEdge_deriv_eq_sub' (ηk := η 1) (Cj := C2) (Sj := S2) hsq0
    rw [show c1 = C0 * C2 + η 1 * S0 * S2 by change C2 * C0 + η 1 * S2 * S0 = _; ring, ← hid]
    rcases h.1 0 with h0 | h0
    · have he1 := (h.2 1).2.2.1
      simp only [triNext_one, triPrev_one, h0, mul_zero, zero_add] at he1
      have hterm : ε 0 * S0 * C2 + η 1 * C0 * S2 = η 1 * C0 * S2 := by rw [h0]; ring
      rw [hterm]; positivity
    · have hterm : ε 0 * S0 * C2 + η 1 * C0 * S2 = S0 * C2 + η 1 * C0 * S2 := by rw [h0]; ring
      rw [hterm]; positivity
  have hj0 : 0 < c0 * C1 - C2 := by
    have hid := coshEdge_deriv_eq_sub' (ηk := η 0) (Cj := C2) (Sj := S2) hsq1
    rw [show c0 = C1 * C2 + η 0 * S1 * S2 from rfl, ← hid]
    rcases h.1 1 with h1 | h1
    · have he0 := (h.2 0).2.2.1
      simp only [triNext_zero, triPrev_zero, h1, zero_mul, zero_add] at he0
      have hterm : ε 1 * S1 * C2 + η 0 * C1 * S2 = η 0 * C1 * S2 := by rw [h1]; ring
      rw [hterm]; positivity
    · have hterm : ε 1 * S1 * C2 + η 0 * C1 * S2 = S1 * C2 + η 0 * C1 * S2 := by rw [h1]; ring
      rw [hterm]; positivity
  have hN0_eq := hyperEdgeWeightNum_eq_cosLaw (η := η) h.1 hu.1 0
  have hN1_eq := hyperEdgeWeightNum_eq_cosLaw (η := η) h.1 hu.1 1
  have hN2_eq := hyperEdgeWeightNum_eq_cosLaw (η := η) h.1 hu.1 2
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two,
    triPrev_two] at hN0_eq hN1_eq hN2_eq
  have hpos := quadForm_algebraic_pos (hu.2.1 0) (hu.2.1 1) (hu.2.1 2) hu.hyperGramDet_pos
    hC0 hC1 hC2 (Real.sqrt_pos.mpr hu.hyperGramDet_pos) hj0 hj1 hJ hN0_eq hN1_eq hN2_eq hN2 hx
  convert hpos using 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hyperTriJacobian_apply, ↓reduceIte,
    Fin.isValue, (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
    triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two,
    show triOther 0 1 = 2 from rfl, show triOther 1 0 = 2 from rfl,
    show triOther 0 2 = 1 from rfl, show triOther 2 0 = 1 from rfl,
    show triOther 1 2 = 0 from rfl, show triOther 2 1 = 0 from rfl,
    hyperEdgeWeight_def]; ring

/-- Under `HyperTriStructCond ε η` and `IsHyperTriAdmissible ε η u`, the single-triangle hyperbolic
Jacobian matrix `hyperTriJacobian ε η u` is strictly positive definite (`Matrix.PosDef`) for all
eight vertex-weight configurations $\varepsilon \in \{0, 1\}^3$. -/
theorem hyperTriJacobian_posDef {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : IsHyperTriAdmissible ε η u) :
    (hyperTriJacobian ε η u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hyperTriJacobian_isSymm ε η u, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hx_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra! hle
    exact hx (funext fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  have hx_perm : ∀ σ : Equiv.Perm (Fin 3), 0 < (x ∘ σ) 0 ^ 2 + (x ∘ σ) 1 ^ 2 + (x ∘ σ) 2 ^ 2 := by
    intro σ
    have hsum : (x ∘ σ) 0 ^ 2 + (x ∘ σ) 1 ^ 2 + (x ∘ σ) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa only [Fin.sum_univ_three, Function.comp_apply] using Equiv.sum_comp σ fun i ↦ x i ^ 2
    linarith
  have hperm : ∀ σ : Equiv.Perm (Fin 3),
      dotProduct (x ∘ σ) ((hyperTriJacobian (ε ∘ σ) (η ∘ σ) (u ∘ σ)).mulVec (x ∘ σ)) =
        dotProduct x ((hyperTriJacobian ε η u).mulVec x) := by
    intro σ
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, hyperTriJacobian_perm]
    calc ∑ i, x (σ i) * ∑ j, hyperTriJacobian ε η u (σ i) (σ j) * x (σ j)
        = ∑ i, x (σ i) * ∑ j, hyperTriJacobian ε η u (σ i) j * x j :=
          Finset.sum_congr rfl fun i _ ↦ congrArg _
            (Equiv.sum_comp σ fun j ↦ hyperTriJacobian ε η u (σ i) j * x j)
      _ = ∑ i, x i * ∑ j, hyperTriJacobian ε η u i j * x j :=
          Equiv.sum_comp σ fun i ↦ x i * ∑ j, hyperTriJacobian ε η u i j * x j
  have hneg_case : ∀ {ε' η' u' x' : Fin 3 → ℝ}, HyperTriStructCond ε' η' →
      IsHyperTriAdmissible ε' η' u' → η' 2 < 0 → 0 < x' 0 ^ 2 + x' 1 ^ 2 + x' 2 ^ 2 →
      0 < dotProduct x' ((hyperTriJacobian ε' η' u').mulVec x') := by
    intro ε' η' u' x' h' hu' hn2 hx'
    have he2 := (h'.2 2).2.2.1; simp only [triNext_two, triPrev_two] at he2
    have hε0 : ε' 0 = 1 := (h'.1 0).resolve_left fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at he2; linarith
    have hε1 : ε' 1 = 1 := (h'.1 1).resolve_left fun h1 ↦ by
      rw [h1, mul_zero, zero_add] at he2; linarith
    have hsq : 0 < 1 - η' 2 ^ 2 := by rw [hε0, hε1] at he2; nlinarith
    have hf0 := (h'.2 0).2.2.2; have hf1 := (h'.2 1).2.2.2
    simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, hε0, hε1, one_mul] at hf0 hf1
    have hη01 : 0 ≤ η' 0 ∧ 0 ≤ η' 1 := by
      rcases h'.1 2 with h2 | h2
      · have he0 := (h'.2 0).2.2.1; have he1 := (h'.2 1).2.2.1
        simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, h2, mul_zero, zero_mul,
          zero_add] at he0 he1
        exact ⟨he0.le, he1.le⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    have hN2 : 0 < hyperEdgeWeightNum ε' η' u' 2 := by
      have hC0 := hyperVertexCosh_pos (h'.1 0) (hu'.1 0)
      have hC1 := hyperVertexCosh_pos (h'.1 1) (hu'.1 1)
      have hC2 := hyperVertexCosh_pos (h'.1 2) (hu'.1 2)
      have hS0 := hyperVertexSinh_pos (h'.1 0) (hu'.1 0)
      have hS1 := hyperVertexSinh_pos (h'.1 1) (hu'.1 1)
      have hS2 := hyperVertexSinh_pos (h'.1 2) (hu'.1 2)
      have h01 : 0 ≤ η' 0 + η' 2 * η' 1 := by linarith
      have h10 : 0 ≤ η' 1 + η' 2 * η' 0 := by linarith
      rw [hyperEdgeWeightNum_def]
      dsimp only; rw [triNext_two, triPrev_two]
      set C0 := hyperVertexCosh (ε' 0) (u' 0); set C1 := hyperVertexCosh (ε' 1) (u' 1)
      set C2 := hyperVertexCosh (ε' 2) (u' 2); set S0 := hyperVertexSinh (ε' 0) (u' 0)
      set S1 := hyperVertexSinh (ε' 1) (u' 1); set S2 := hyperVertexSinh (ε' 2) (u' 2)
      have hterm : C2 * S0 ^ 2 * S1 ^ 2 * (ε' 0 * ε' 1 - η' 2 ^ 2) +
            C0 * S0 * S1 ^ 2 * S2 * (ε' 1 * η' 1 + η' 2 * η' 0) +
            C1 * S0 ^ 2 * S1 * S2 * (ε' 0 * η' 0 + η' 2 * η' 1) =
          C2 * S0 ^ 2 * S1 ^ 2 * (1 - η' 2 ^ 2) +
            C0 * S0 * S1 ^ 2 * S2 * (η' 1 + η' 2 * η' 0) +
            C1 * S0 ^ 2 * S1 * S2 * (η' 0 + η' 2 * η' 1) := by
        rw [hε0, hε1]; ring
      rw [hterm]; positivity
    exact hyperTriJacobian_quadForm_pos_of_pos2 h' hu' hη01.1 hη01.2 hN2 hx'
  by_cases hn2 : η 2 < 0
  · exact hneg_case h hu hn2 hx_pos
  · by_cases hn1 : η 1 < 0
    · let σ := Equiv.swap (1 : Fin 3) 2; rw [← hperm σ]
      exact hneg_case ((hyperTriStructCond_perm σ).mpr h) ((isHyperTriAdmissible_perm σ).mpr hu)
        (by simpa [σ] using hn1) (hx_perm σ)
    · by_cases hn0 : η 0 < 0
      · let σ := Equiv.swap (0 : Fin 3) 2; rw [← hperm σ]
        exact hneg_case ((hyperTriStructCond_perm σ).mpr h) ((isHyperTriAdmissible_perm σ).mpr hu)
          (by simpa [σ] using hn0) (hx_perm σ)
      · push Not at hn0 hn1 hn2
        by_cases hN2 : 0 < hyperEdgeWeightNum ε η u 2
        · exact hyperTriJacobian_quadForm_pos_of_pos2 h hu hn0 hn1 hN2 hx_pos
        · by_cases hN1 : 0 < hyperEdgeWeightNum ε η u 1
          · let σ := Equiv.swap (1 : Fin 3) 2; rw [← hperm σ]
            have h0 : σ 0 = 0 := by decide
            exact hyperTriJacobian_quadForm_pos_of_pos2 ((hyperTriStructCond_perm σ).mpr h)
              ((isHyperTriAdmissible_perm σ).mpr hu) (by simpa [h0] using hn0)
              (by simpa [σ] using hn2) (by simpa [σ] using hN1) (hx_perm σ)
          · push Not at hN2 hN1
            have hN0 : 0 < hyperEdgeWeightNum ε η u 0 := by
              have hsum : hyperEdgeWeightNum ε η u 2 +
                  hyperCoshEdgeLen ε η u 0 * hyperEdgeWeightNum ε η u 1 +
                  hyperCoshEdgeLen ε η u 1 * hyperEdgeWeightNum ε η u 0 =
                  hyperGramDet ε η u * hyperVertexCosh (ε 2) (u 2) := by
                rw [hyperEdgeWeightNum_eq_cosLaw h.1 hu.1 0,
                  hyperEdgeWeightNum_eq_cosLaw h.1 hu.1 1,
                  hyperEdgeWeightNum_eq_cosLaw h.1 hu.1 2, hyperGramDet_def]
                simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one,
                  triNext_two, triPrev_two]; ring
              nlinarith [mul_pos hu.hyperGramDet_pos (hyperVertexCosh_pos (h.1 2) (hu.1 2)),
                hu.2.1 0, hu.2.1 1]
            let σ := Equiv.swap (0 : Fin 3) 2; rw [← hperm σ]
            have h1 : σ 1 = 1 := by decide
            exact hyperTriJacobian_quadForm_pos_of_pos2 ((hyperTriStructCond_perm σ).mpr h)
              ((isHyperTriAdmissible_perm σ).mpr hu) (by simpa [σ] using hn2)
              (by simpa [h1] using hn1) (by simpa [σ] using hN0) (hx_perm σ)

/-! ### Thurston hyperbolic circle-packing radius parameterization and edge comparability -/

/-- Map from a conformal factor $t \in (-\infty, 0)$ to the Thurston hyperbolic circle-packing
radius $r = \mathrm{arsinh}\!\left(\frac{2 e^t}{1 - e^{2t}}\right) \in (0, +\infty)$. -/
noncomputable def hyperRadiusOfU (t : ℝ) : ℝ :=
  Real.arsinh (hyperVertexSinh 1 t)

lemma hyperRadiusOfU_def (t : ℝ) :
    hyperRadiusOfU t = Real.arsinh (hyperVertexSinh 1 t) := rfl

/-- Map from a Thurston hyperbolic circle-packing radius $r \in (0, +\infty)$ to the conformal
factor $u = \log \tanh(r / 2) \in (-\infty, 0)$. -/
noncomputable def hyperUOfRadius (r : ℝ) : ℝ :=
  Real.log (Real.tanh (r / 2))

lemma hyperUOfRadius_def (r : ℝ) :
    hyperUOfRadius r = Real.log (Real.tanh (r / 2)) := rfl

private lemma tanh_half_eq_sinh_div_cosh_add_one (r : ℝ) :
    Real.tanh (r / 2) = Real.sinh r / (Real.cosh r + 1) := by
  have hr : r = 2 * (r / 2) := by ring
  rw [Real.tanh_eq_sinh_div_cosh]
  conv_rhs => rw [hr, Real.sinh_two_mul, Real.cosh_two_mul]
  have hpos : 0 < Real.cosh (r / 2) := Real.cosh_pos (r / 2)
  rw [show Real.cosh (r / 2) ^ 2 + Real.sinh (r / 2) ^ 2 + 1 = 2 * Real.cosh (r / 2) ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]]
  field_simp

private lemma tanh_half_sq (r : ℝ) :
    Real.tanh (r / 2) ^ 2 = (Real.cosh r - 1) / (Real.cosh r + 1) := by
  rw [tanh_half_eq_sinh_div_cosh_add_one, div_pow]
  have hpos : Real.cosh r + 1 ≠ 0 := by linarith [Real.cosh_pos r]
  rw [show Real.sinh r ^ 2 = (Real.cosh r - 1) * (Real.cosh r + 1) by
    linarith [Real.cosh_sq_sub_sinh_sq r], sq, mul_div_mul_right _ _ hpos]

private lemma tanh_half_mem_Ioo {r : ℝ} (hr : 0 < r) :
    Real.tanh (r / 2) ∈ Ioo 0 1 := by
  rw [mem_Ioo, tanh_half_eq_sinh_div_cosh_add_one]
  have hcosh : 0 < Real.cosh r + 1 := by linarith [Real.cosh_pos r]
  refine ⟨div_pos (Real.sinh_pos_iff.mpr hr) hcosh, (div_lt_one hcosh).mpr ?_⟩
  linarith [Real.sinh_lt_cosh r]

/-- Logarithmic representation $u_i = \frac{1}{2}\log\frac{\cosh r_i - 1}{\cosh r_i + 1}$ for
$r_i > 0$. -/
lemma hyperUOfRadius_eq_half_log {r : ℝ} (hr : 0 < r) :
    hyperUOfRadius r = Real.log ((Real.cosh r - 1) / (Real.cosh r + 1)) / 2 := by
  have ht : (Real.tanh (r / 2)) ≠ 0 := (tanh_half_mem_Ioo hr).1.ne'
  rw [hyperUOfRadius_def, ← tanh_half_sq, sq, Real.log_mul ht ht]; ring

lemma hyperUOfRadius_neg {r : ℝ} (hr : 0 < r) : hyperUOfRadius r < 0 := by
  have ht := tanh_half_mem_Ioo hr
  exact Real.log_neg ht.1 ht.2

lemma hyperRadiusOfU_pos {t : ℝ} (ht : t < 0) : 0 < hyperRadiusOfU t := by
  rw [hyperRadiusOfU_def, Real.arsinh_pos_iff]
  exact hyperVertexSinh_pos (Or.inr rfl) fun _ ↦ ht

@[simp, grind =] lemma sinh_hyperRadiusOfU (t : ℝ) :
    Real.sinh (hyperRadiusOfU t) = hyperVertexSinh 1 t :=
  Real.sinh_arsinh _

lemma cosh_hyperRadiusOfU {t : ℝ} (ht : t < 0) :
    Real.cosh (hyperRadiusOfU t) = hyperVertexCosh 1 t := by
  rw [hyperRadiusOfU_def, Real.cosh_arsinh]
  have hd := one_sub_mul_exp_two_pos (Or.inr rfl) (fun _ ↦ ht)
  have hpos := hyperVertexCosh_pos (Or.inr rfl) (fun _ ↦ ht)
  have hsq : 1 + hyperVertexSinh 1 t ^ 2 = hyperVertexCosh 1 t ^ 2 := by
    linarith [hyperVertexCosh_sq_sub_mul_sinh_sq (Or.inr rfl) hd.ne']
  rw [hsq, Real.sqrt_sq hpos.le]

lemma hyperVertexSinh_one_hyperUOfRadius {r : ℝ} (hr : 0 < r) :
    hyperVertexSinh 1 (hyperUOfRadius r) = Real.sinh r := by
  have hexp2 : Real.exp (2 * hyperUOfRadius r) = Real.exp (hyperUOfRadius r) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hyperVertexSinh_one, hexp2, hyperUOfRadius_def, Real.exp_log (tanh_half_mem_Ioo hr).1,
    tanh_half_sq, tanh_half_eq_sinh_div_cosh_add_one]
  have hcosh : Real.cosh r + 1 ≠ 0 := by linarith [Real.cosh_pos r]
  field_simp; ring

lemma hyperVertexCosh_one_hyperUOfRadius {r : ℝ} (hr : 0 < r) :
    hyperVertexCosh 1 (hyperUOfRadius r) = Real.cosh r := by
  have hexp2 : Real.exp (2 * hyperUOfRadius r) = Real.exp (hyperUOfRadius r) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hyperVertexCosh_one, hexp2, hyperUOfRadius_def, Real.exp_log (tanh_half_mem_Ioo hr).1,
    tanh_half_sq]
  have hcosh : Real.cosh r + 1 ≠ 0 := by linarith [Real.cosh_pos r]
  field_simp; ring

@[simp, grind =] lemma hyperRadiusOfU_hyperUOfRadius {r : ℝ} (hr : 0 < r) :
    hyperRadiusOfU (hyperUOfRadius r) = r := by
  rw [hyperRadiusOfU_def, hyperVertexSinh_one_hyperUOfRadius hr, Real.arsinh_sinh]

@[simp, grind =] lemma hyperUOfRadius_hyperRadiusOfU {t : ℝ} (ht : t < 0) :
    hyperUOfRadius (hyperRadiusOfU t) = t := by
  have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hd : 1 - Real.exp t ^ 2 ≠ 0 := by
    rw [← hexp2]; exact (by simpa using one_sub_mul_exp_two_pos (Or.inr rfl) (fun _ ↦ ht) :
      0 < 1 - Real.exp (2 * t)).ne'
  rw [hyperUOfRadius_def, tanh_half_eq_sinh_div_cosh_add_one, sinh_hyperRadiusOfU,
    cosh_hyperRadiusOfU ht, hyperVertexSinh_one, hyperVertexCosh_one, hexp2,
    show 2 * Real.exp t / (1 - Real.exp t ^ 2) /
      ((1 + Real.exp t ^ 2) / (1 - Real.exp t ^ 2) + 1) = Real.exp t by field_simp; ring,
    Real.log_exp]

/-- `hyperRadiusOfU` is strictly monotone on $(-\infty, 0)$. -/
theorem strictMonoOn_hyperRadiusOfU : StrictMonoOn hyperRadiusOfU (Iio 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hr₁ := hyperRadiusOfU_pos ht₁; have hr₂ := hyperRadiusOfU_pos ht₂
  rw [← abs_of_pos hr₁, ← abs_of_pos hr₂, ← Real.cosh_lt_cosh,
    cosh_hyperRadiusOfU ht₁, cosh_hyperRadiusOfU ht₂, hyperVertexCosh_one, hyperVertexCosh_one]
  have hd₁ : 0 < 1 - Real.exp (2 * t₁) := by
    simpa using one_sub_mul_exp_two_pos (Or.inr rfl) (fun _ ↦ ht₁)
  have hd₂ : 0 < 1 - Real.exp (2 * t₂) := by
    simpa using one_sub_mul_exp_two_pos (Or.inr rfl) (fun _ ↦ ht₂)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hexp : Real.exp (2 * t₁) < Real.exp (2 * t₂) :=
    Real.exp_lt_exp.mpr (by linarith [mem_Iio.mp ht₁, mem_Iio.mp ht₂])
  linarith

/-- `hyperUOfRadius` is strictly monotone on $(0, +\infty)$. -/
theorem strictMonoOn_hyperUOfRadius : StrictMonoOn hyperUOfRadius (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt'
  · have h := congrArg hyperRadiusOfU heq
    rw [hyperRadiusOfU_hyperUOfRadius hr₁, hyperRadiusOfU_hyperUOfRadius hr₂] at h
    exact hlt.ne h.symm
  · have h := strictMonoOn_hyperRadiusOfU (hyperUOfRadius_neg hr₂) (hyperUOfRadius_neg hr₁) hlt'
    rw [hyperRadiusOfU_hyperUOfRadius hr₁, hyperRadiusOfU_hyperUOfRadius hr₂] at h
    exact hlt.not_gt h

/-- In Thurston hyperbolic circle-packing coordinates ($\varepsilon \equiv 1$, $u_a < 0$),
$\cosh l_k = \cosh r_i \cosh r_j + \eta_k \sinh r_i \sinh r_j$ with
$r_a = \mathrm{hyperRadiusOfU}(u_a)$. -/
lemma hyperCoshEdgeLen_one_eq_radius {η u : Fin 3 → ℝ} (hu : ∀ a, u a < 0) (k : Fin 3) :
    let i := triNext k; let j := triPrev k
    hyperCoshEdgeLen (fun _ ↦ 1) η u k =
      Real.cosh (hyperRadiusOfU (u i)) * Real.cosh (hyperRadiusOfU (u j)) +
        η k * Real.sinh (hyperRadiusOfU (u i)) * Real.sinh (hyperRadiusOfU (u j)) := by
  dsimp only
  rw [hyperCoshEdgeLen_def, cosh_hyperRadiusOfU (hu _), cosh_hyperRadiusOfU (hu _),
    sinh_hyperRadiusOfU, sinh_hyperRadiusOfU]

/-- Evaluating `hyperCoshEdgeLen (fun _ ↦ 1) η (hyperUOfRadius ∘ r) k` for positive radii
$r_a > 0$ gives $\cosh r_i \cosh r_j + \eta_k \sinh r_i \sinh r_j$. -/
lemma hyperCoshEdgeLen_one_hyperUOfRadius {η r : Fin 3 → ℝ} (hr : ∀ a, 0 < r a) (k : Fin 3) :
    let i := triNext k; let j := triPrev k
    hyperCoshEdgeLen (fun _ ↦ 1) η (hyperUOfRadius ∘ r) k =
      Real.cosh (r i) * Real.cosh (r j) + η k * Real.sinh (r i) * Real.sinh (r j) := by
  dsimp only
  rw [hyperCoshEdgeLen_def, Function.comp_apply, Function.comp_apply,
    hyperVertexCosh_one_hyperUOfRadius (hr _), hyperVertexCosh_one_hyperUOfRadius (hr _),
    hyperVertexSinh_one_hyperUOfRadius (hr _), hyperVertexSinh_one_hyperUOfRadius (hr _)]

/-- Lower comparability bound for Thurston hyperbolic circle packings ($\eta_k \le 1$, $u_a < 0$):
$\min(1, \frac{1 + \eta_k}{2}) (\cosh r_i \cosh r_j + \sinh r_i \sinh r_j) \le \cosh l_k$, where
$\min(1, \frac{1 + \eta_k}{2}) = \frac{1 + \eta_k}{2} > 0$ when $\eta_k \in (-1, 1]$. -/
theorem hyperCoshEdgeLen_one_ge_mul_add {η u : Fin 3 → ℝ} {k : Fin 3}
    (hη_le : η k ≤ 1) (hu : ∀ a, u a < 0) :
    let i := triNext k; let j := triPrev k
    min 1 ((1 + η k) / 2) *
        (Real.cosh (hyperRadiusOfU (u i)) * Real.cosh (hyperRadiusOfU (u j)) +
          Real.sinh (hyperRadiusOfU (u i)) * Real.sinh (hyperRadiusOfU (u j))) ≤
      hyperCoshEdgeLen (fun _ ↦ 1) η u k := by
  dsimp only; rw [hyperCoshEdgeLen_one_eq_radius hu k]
  set ri := hyperRadiusOfU (u (triNext k)); set rj := hyperRadiusOfU (u (triPrev k))
  rw [min_eq_right (by linarith : (1 + η k) / 2 ≤ 1)]
  have hsub : Real.cosh ri * Real.cosh rj - Real.sinh ri * Real.sinh rj = Real.cosh (ri - rj) :=
    (Real.cosh_sub ri rj).symm
  have hpos : 0 < Real.cosh (ri - rj) := Real.cosh_pos (ri - rj)
  have hdiff : Real.cosh ri * Real.cosh rj + η k * Real.sinh ri * Real.sinh rj -
      (1 + η k) / 2 * (Real.cosh ri * Real.cosh rj + Real.sinh ri * Real.sinh rj) =
      (1 - η k) / 2 * (Real.cosh ri * Real.cosh rj - Real.sinh ri * Real.sinh rj) := by ring
  nlinarith

/-- Sharp upper comparability bound $\cosh l_k \le \cosh r_i \cosh r_j + \sinh r_i \sinh r_j$
for Thurston hyperbolic circle packings ($\eta_k \le 1$, $u_a < 0$). -/
theorem hyperCoshEdgeLen_one_le_add {η u : Fin 3 → ℝ} {k : Fin 3}
    (hη_le : η k ≤ 1) (hu : ∀ a, u a < 0) :
    let i := triNext k; let j := triPrev k
    hyperCoshEdgeLen (fun _ ↦ 1) η u k ≤
      Real.cosh (hyperRadiusOfU (u i)) * Real.cosh (hyperRadiusOfU (u j)) +
        Real.sinh (hyperRadiusOfU (u i)) * Real.sinh (hyperRadiusOfU (u j)) := by
  dsimp only; rw [hyperCoshEdgeLen_one_eq_radius hu k]
  have hSi : 0 ≤ Real.sinh (hyperRadiusOfU (u (triNext k))) :=
    Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu _)).le
  have hSj : 0 ≤ Real.sinh (hyperRadiusOfU (u (triPrev k))) :=
    Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu _)).le
  nlinarith [mul_nonneg hSi hSj]

/-- General upper comparability bound $\cosh l_k \le (1 + |\eta_k|)(\cosh r_i \cosh r_j +
\sinh r_i \sinh r_j)$ for any $\eta_k \in \mathbb{R}$ and $u_a < 0$. -/
theorem hyperCoshEdgeLen_one_le_one_add_abs_mul {η u : Fin 3 → ℝ} (hu : ∀ a, u a < 0)
    (k : Fin 3) :
    let i := triNext k; let j := triPrev k
    hyperCoshEdgeLen (fun _ ↦ 1) η u k ≤
      (1 + |η k|) *
        (Real.cosh (hyperRadiusOfU (u i)) * Real.cosh (hyperRadiusOfU (u j)) +
          Real.sinh (hyperRadiusOfU (u i)) * Real.sinh (hyperRadiusOfU (u j))) := by
  dsimp only; rw [hyperCoshEdgeLen_one_eq_radius hu k]
  set ri := hyperRadiusOfU (u (triNext k)); set rj := hyperRadiusOfU (u (triPrev k))
  have hSi : 0 ≤ Real.sinh ri := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu _)).le
  have hSj : 0 ≤ Real.sinh rj := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu _)).le
  have hCi : 0 < Real.cosh ri := Real.cosh_pos ri
  have hCj : 0 < Real.cosh rj := Real.cosh_pos rj
  have habs : η k * (Real.sinh ri * Real.sinh rj) ≤ |η k| * (Real.sinh ri * Real.sinh rj) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hSi hSj)
  nlinarith [abs_nonneg (η k), mul_pos hCi hCj, mul_nonneg hSi hSj]

/-- Pointwise lower bound $\cosh l_k - 1 \ge (1 + \eta_k) \sinh r_i \sinh r_j$ for Thurston
hyperbolic circle packings ($u_a < 0$). -/
theorem hyperCoshEdgeLen_one_sub_one_ge {η u : Fin 3 → ℝ} (hu : ∀ a, u a < 0) (k : Fin 3) :
    let i := triNext k; let j := triPrev k
    (1 + η k) * Real.sinh (hyperRadiusOfU (u i)) * Real.sinh (hyperRadiusOfU (u j)) ≤
      hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1 := by
  dsimp only; rw [hyperCoshEdgeLen_one_eq_radius hu k]
  set ri := hyperRadiusOfU (u (triNext k)); set rj := hyperRadiusOfU (u (triPrev k))
  have hsub : Real.cosh ri * Real.cosh rj - Real.sinh ri * Real.sinh rj = Real.cosh (ri - rj) :=
    (Real.cosh_sub ri rj).symm
  linarith [Real.one_le_cosh (ri - rj)]

/-- Uniform lower bound $\cosh l_k - 1 \ge (1 + \eta_k) \sinh^2 R > 0$ when $\eta_k > -1$,
$R > 0$, and $r_a = \mathrm{hyperRadiusOfU}(u_a) \ge R$ for all vertices. -/
theorem hyperCoshEdgeLen_one_sub_one_ge_of_radius_ge {η u : Fin 3 → ℝ} {R : ℝ} {k : Fin 3}
    (hη : -1 < η k) (hR : 0 < R) (hu : ∀ a, u a < 0)
    (hr : ∀ a, R ≤ hyperRadiusOfU (u a)) :
    (1 + η k) * Real.sinh R ^ 2 ≤ hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1 := by
  have hSR : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hSi : Real.sinh R ≤ Real.sinh (hyperRadiusOfU (u (triNext k))) :=
    Real.sinh_le_sinh.mpr (hr _)
  have hSj : Real.sinh R ≤ Real.sinh (hyperRadiusOfU (u (triPrev k))) :=
    Real.sinh_le_sinh.mpr (hr _)
  have hmul : Real.sinh R ^ 2 ≤
      Real.sinh (hyperRadiusOfU (u (triNext k))) * Real.sinh (hyperRadiusOfU (u (triPrev k))) := by
    rw [sq]; exact mul_le_mul hSi hSj hSR.le (hSR.le.trans hSi)
  have h1 : 0 < 1 + η k := by linarith
  calc (1 + η k) * Real.sinh R ^ 2
      ≤ (1 + η k) * (Real.sinh (hyperRadiusOfU (u (triNext k))) *
          Real.sinh (hyperRadiusOfU (u (triPrev k)))) := mul_le_mul_of_nonneg_left hmul h1.le
    _ = (1 + η k) * Real.sinh (hyperRadiusOfU (u (triNext k))) *
          Real.sinh (hyperRadiusOfU (u (triPrev k))) := by ring
    _ ≤ hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1 := hyperCoshEdgeLen_one_sub_one_ge hu k

/-! ### Polynomial expansion of `hyperGramDet` and unconditional Thurston admissibility -/

/-- Exact polynomial expansion of `hyperGramDet` in terms of the unified vertex coordinates
$(C_a, S_a) = (\mathrm{hyperVertexCosh}(\varepsilon_a, u_a),
\mathrm{hyperVertexSinh}(\varepsilon_a, u_a))$ for $\varepsilon \in \{0, 1\}^3$ and
`HyperParamValid ε u`. -/
theorem hyperGramDet_eq_vertexCoords {ε η u : Fin 3 → ℝ}
    (hε : ∀ a, ε a = 0 ∨ ε a = 1) (hu : HyperParamValid ε u) :
    let C := fun a ↦ hyperVertexCosh (ε a) (u a)
    let S := fun a ↦ hyperVertexSinh (ε a) (u a)
    hyperGramDet ε η u =
      2 * (ε 0 * ε 1 * ε 2 + η 0 * η 1 * η 2) * S 0 ^ 2 * S 1 ^ 2 * S 2 ^ 2 +
        (ε 1 * ε 2 - η 0 ^ 2) * S 1 ^ 2 * S 2 ^ 2 +
        (ε 2 * ε 0 - η 1 ^ 2) * S 2 ^ 2 * S 0 ^ 2 +
        (ε 0 * ε 1 - η 2 ^ 2) * S 0 ^ 2 * S 1 ^ 2 +
        2 * C 1 * C 2 * S 0 ^ 2 * S 1 * S 2 * (ε 0 * η 0 + η 1 * η 2) +
        2 * C 2 * C 0 * S 1 ^ 2 * S 2 * S 0 * (ε 1 * η 1 + η 2 * η 0) +
        2 * C 0 * C 1 * S 2 ^ 2 * S 0 * S 1 * (ε 2 * η 2 + η 0 * η 1) := by
  dsimp only
  have h0 := hyperVertexCosh_sq_sub_mul_sinh_sq (hε 0) (one_sub_mul_exp_two_pos (hε 0) (hu 0)).ne'
  have h1 := hyperVertexCosh_sq_sub_mul_sinh_sq (hε 1) (one_sub_mul_exp_two_pos (hε 1) (hu 1)).ne'
  have h2 := hyperVertexCosh_sq_sub_mul_sinh_sq (hε 2) (one_sub_mul_exp_two_pos (hε 2) (hu 2)).ne'
  rw [hyperGramDet_def, hyperCoshEdgeLen_def, hyperCoshEdgeLen_def, hyperCoshEdgeLen_def]
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
  set C0 := hyperVertexCosh (ε 0) (u 0); set C1 := hyperVertexCosh (ε 1) (u 1)
  set C2 := hyperVertexCosh (ε 2) (u 2); set S0 := hyperVertexSinh (ε 0) (u 0)
  set S1 := hyperVertexSinh (ε 1) (u 1); set S2 := hyperVertexSinh (ε 2) (u 2)
  linear_combination
    (2 * C1 ^ 2 * C2 ^ 2 - C1 ^ 2 - C2 ^ 2 + 2 * η 0 * C1 * C2 * S1 * S2) * h0 +
      ((1 + ε 0 * S0 ^ 2) * (2 * C2 ^ 2 - 1) - C2 ^ 2 + 2 * η 1 * C0 * C2 * S0 * S2) * h1 +
      (2 * (1 + ε 0 * S0 ^ 2) * (1 + ε 1 * S1 ^ 2) - (1 + ε 0 * S0 ^ 2) - (1 + ε 1 * S1 ^ 2) +
        2 * η 2 * C0 * C1 * S0 * S1) * h2

/-- Quantitative Gram determinant lower bound for Thurston hyperbolic circle packings
($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$, `HyperTriStructCond (fun _ ↦ 1) η`, $u_a < 0$):
$2(1 + \eta_0)(1 + \eta_1)(1 + \eta_2) S_0^2 S_1^2 S_2^2 \le G(u)$. -/
theorem hyperGramDet_one_ge_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) :
    2 * (1 + η 0) * (1 + η 1) * (1 + η 2) *
        hyperVertexSinh 1 (u 0) ^ 2 * hyperVertexSinh 1 (u 1) ^ 2 *
        hyperVertexSinh 1 (u 2) ^ 2 ≤
      hyperGramDet (fun _ ↦ 1) η u := by
  have hval : HyperParamValid (fun _ ↦ 1) u := fun a _ ↦ hu a
  rw [hyperGramDet_eq_vertexCoords (fun _ ↦ Or.inr rfl) hval]
  set C0 := hyperVertexCosh 1 (u 0); set C1 := hyperVertexCosh 1 (u 1)
  set C2 := hyperVertexCosh 1 (u 2); set S0 := hyperVertexSinh 1 (u 0)
  set S1 := hyperVertexSinh 1 (u 1); set S2 := hyperVertexSinh 1 (u 2)
  have hS0 := hyperVertexSinh_pos (Or.inr rfl) (hval 0)
  have hS1 := hyperVertexSinh_pos (Or.inr rfl) (hval 1)
  have hS2 := hyperVertexSinh_pos (Or.inr rfl) (hval 2)
  have hC0 := hyperVertexCosh_pos (Or.inr rfl) (hval 0)
  have hC1 := hyperVertexCosh_pos (Or.inr rfl) (hval 1)
  have hC2 := hyperVertexCosh_pos (Or.inr rfl) (hval 2)
  have hSC0 : S0 ≤ C0 := by
    have := hyperVertexCosh_sq_sub_mul_sinh_sq (Or.inr rfl)
      (one_sub_mul_exp_two_pos (Or.inr rfl) (hval 0)).ne'
    nlinarith [sq_nonneg (C0 - S0)]
  have hSC1 : S1 ≤ C1 := by
    have := hyperVertexCosh_sq_sub_mul_sinh_sq (Or.inr rfl)
      (one_sub_mul_exp_two_pos (Or.inr rfl) (hval 1)).ne'
    nlinarith [sq_nonneg (C1 - S1)]
  have hSC2 : S2 ≤ C2 := by
    have := hyperVertexCosh_sq_sub_mul_sinh_sq (Or.inr rfl)
      (one_sub_mul_exp_two_pos (Or.inr rfl) (hval 2)).ne'
    nlinarith [sq_nonneg (C2 - S2)]
  have hf0 : 0 ≤ 1 * η 0 + η 1 * η 2 := by simpa [triNext_zero, triPrev_zero] using (h.2 0).2.2.2
  have hf1 : 0 ≤ 1 * η 1 + η 2 * η 0 := by simpa [triNext_one, triPrev_one] using (h.2 1).2.2.2
  have hf2 : 0 ≤ 1 * η 2 + η 0 * η 1 := by simpa [triNext_two, triPrev_two] using (h.2 2).2.2.2
  have he0 : 0 ≤ (1 * 1 - η 0 ^ 2) * S1 ^ 2 * S2 ^ 2 :=
    mul_nonneg (mul_nonneg (by nlinarith [(hη 0).1, (hη 0).2]) (sq_nonneg _)) (sq_nonneg _)
  have he1 : 0 ≤ (1 * 1 - η 1 ^ 2) * S2 ^ 2 * S0 ^ 2 :=
    mul_nonneg (mul_nonneg (by nlinarith [(hη 1).1, (hη 1).2]) (sq_nonneg _)) (sq_nonneg _)
  have he2 : 0 ≤ (1 * 1 - η 2 ^ 2) * S0 ^ 2 * S1 ^ 2 :=
    mul_nonneg (mul_nonneg (by nlinarith [(hη 2).1, (hη 2).2]) (sq_nonneg _)) (sq_nonneg _)
  have hp0 : 2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 * (1 * η 0 + η 1 * η 2) ≤
      2 * C1 * C2 * S0 ^ 2 * S1 * S2 * (1 * η 0 + η 1 * η 2) := by
    refine mul_le_mul_of_nonneg_right ?_ hf0
    calc 2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 = (S1 * S2) * (2 * S0 ^ 2 * S1 * S2) := by ring
      _ ≤ (C1 * C2) * (2 * S0 ^ 2 * S1 * S2) :=
          mul_le_mul (mul_le_mul hSC1 hSC2 hS2.le hC1.le) le_rfl (by positivity) (by positivity)
      _ = 2 * C1 * C2 * S0 ^ 2 * S1 * S2 := by ring
  have hp1 : 2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 * (1 * η 1 + η 2 * η 0) ≤
      2 * C2 * C0 * S1 ^ 2 * S2 * S0 * (1 * η 1 + η 2 * η 0) := by
    refine mul_le_mul_of_nonneg_right ?_ hf1
    calc 2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 = (S2 * S0) * (2 * S1 ^ 2 * S2 * S0) := by ring
      _ ≤ (C2 * C0) * (2 * S1 ^ 2 * S2 * S0) :=
          mul_le_mul (mul_le_mul hSC2 hSC0 hS0.le hC2.le) le_rfl (by positivity) (by positivity)
      _ = 2 * C2 * C0 * S1 ^ 2 * S2 * S0 := by ring
  have hp2 : 2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 * (1 * η 2 + η 0 * η 1) ≤
      2 * C0 * C1 * S2 ^ 2 * S0 * S1 * (1 * η 2 + η 0 * η 1) := by
    refine mul_le_mul_of_nonneg_right ?_ hf2
    calc 2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 = (S0 * S1) * (2 * S2 ^ 2 * S0 * S1) := by ring
      _ ≤ (C0 * C1) * (2 * S2 ^ 2 * S0 * S1) :=
          mul_le_mul (mul_le_mul hSC0 hSC1 hS1.le hC0.le) le_rfl (by positivity) (by positivity)
      _ = 2 * C0 * C1 * S2 ^ 2 * S0 * S1 := by ring
  have hcomb : 2 * (1 + η 0) * (1 + η 1) * (1 + η 2) * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 =
      2 * (1 * 1 * 1 + η 0 * η 1 * η 2) * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 +
        2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 * (1 * η 0 + η 1 * η 2) +
        2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 * (1 * η 1 + η 2 * η 0) +
        2 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 * (1 * η 2 + η 0 * η 1) := by ring
  linarith

/-- Upper bound $G(u) \le 16 \cosh^2 r_0 \cosh^2 r_1 \cosh^2 r_2$ for Thurston hyperbolic circle
packings ($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$, $u_a < 0$). -/
theorem hyperGramDet_one_le_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (hu : ∀ a, u a < 0) :
    hyperGramDet (fun _ ↦ 1) η u ≤
      16 * Real.cosh (hyperRadiusOfU (u 0)) ^ 2 *
        Real.cosh (hyperRadiusOfU (u 1)) ^ 2 *
        Real.cosh (hyperRadiusOfU (u 2)) ^ 2 := by
  have hc_ge1 : ∀ k : Fin 3, 1 ≤ hyperCoshEdgeLen (fun _ ↦ 1) η u k := fun k ↦ by
    have hge := hyperCoshEdgeLen_one_sub_one_ge (η := η) hu k
    have hSi : 0 < Real.sinh (hyperRadiusOfU (u (triNext k))) :=
      Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu _))
    have hSj : 0 < Real.sinh (hyperRadiusOfU (u (triPrev k))) :=
      Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu _))
    have h1 : 0 < 1 + η k := by linarith [(hη k).1]
    linarith [show 0 < (1 + η k) * Real.sinh (hyperRadiusOfU (u (triNext k))) *
      Real.sinh (hyperRadiusOfU (u (triPrev k))) by positivity]
  have hc_le : ∀ k : Fin 3, hyperCoshEdgeLen (fun _ ↦ 1) η u k ≤
      2 * Real.cosh (hyperRadiusOfU (u (triNext k))) *
        Real.cosh (hyperRadiusOfU (u (triPrev k))) := fun k ↦ by
    have hle := hyperCoshEdgeLen_one_le_add (hη k).2 hu
    set ri := hyperRadiusOfU (u (triNext k)); set rj := hyperRadiusOfU (u (triPrev k))
    have hSi : 0 ≤ Real.sinh ri := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu _)).le
    have hSj : 0 ≤ Real.sinh rj := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu _)).le
    have hmul : Real.sinh ri * Real.sinh rj ≤ Real.cosh ri * Real.cosh rj :=
      mul_le_mul (Real.sinh_lt_cosh ri).le (Real.sinh_lt_cosh rj).le hSj (Real.cosh_pos ri).le
    linarith
  have hc0 := hc_ge1 0; have hc1 := hc_ge1 1; have hc2 := hc_ge1 2
  have hu0 := hc_le 0; have hu1 := hc_le 1; have hu2 := hc_le 2
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two,
    triPrev_two] at hu0 hu1 hu2
  have hG_le : hyperGramDet (fun _ ↦ 1) η u ≤
      2 * hyperCoshEdgeLen (fun _ ↦ 1) η u 0 *
        hyperCoshEdgeLen (fun _ ↦ 1) η u 1 *
        hyperCoshEdgeLen (fun _ ↦ 1) η u 2 := by
    rw [hyperGramDet_def]
    nlinarith [sq_nonneg (hyperCoshEdgeLen (fun _ ↦ 1) η u 0 - 1),
      sq_nonneg (hyperCoshEdgeLen (fun _ ↦ 1) η u 1),
      sq_nonneg (hyperCoshEdgeLen (fun _ ↦ 1) η u 2)]
  calc hyperGramDet (fun _ ↦ 1) η u
      ≤ 2 * hyperCoshEdgeLen (fun _ ↦ 1) η u 0 *
          hyperCoshEdgeLen (fun _ ↦ 1) η u 1 *
          hyperCoshEdgeLen (fun _ ↦ 1) η u 2 := hG_le
    _ ≤ 2 * (2 * Real.cosh (hyperRadiusOfU (u 1)) * Real.cosh (hyperRadiusOfU (u 2))) *
          (2 * Real.cosh (hyperRadiusOfU (u 2)) * Real.cosh (hyperRadiusOfU (u 0))) *
          (2 * Real.cosh (hyperRadiusOfU (u 0)) * Real.cosh (hyperRadiusOfU (u 1))) := by
        have h0p : 0 ≤ hyperCoshEdgeLen (fun _ ↦ 1) η u 0 := by linarith
        have h1p : 0 ≤ hyperCoshEdgeLen (fun _ ↦ 1) η u 1 := by linarith
        have h2p : 0 ≤ hyperCoshEdgeLen (fun _ ↦ 1) η u 2 := by linarith
        gcongr
    _ = 16 * Real.cosh (hyperRadiusOfU (u 0)) ^ 2 *
          Real.cosh (hyperRadiusOfU (u 1)) ^ 2 *
          Real.cosh (hyperRadiusOfU (u 2)) ^ 2 := by ring

/-- Unconditional single-triangle admissibility for generalized Thurston hyperbolic circle packings
($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$, `HyperTriStructCond (fun _ ↦ 1) η`): every negative
conformal factor $u : \mathrm{Fin}\, 3 \to (-\infty, 0)$ satisfies `IsHyperTriAdmissible`. -/
theorem isHyperTriAdmissible_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ i, u i < 0) :
    IsHyperTriAdmissible (fun _ ↦ 1) η u := by
  have hval : HyperParamValid (fun _ ↦ 1) u := fun i _ ↦ hu i
  rw [isHyperTriAdmissible_iff_hyperGramDet_pos]
  refine ⟨hval, fun k ↦ h.one_lt_hyperCoshEdgeLen hval k, ?_⟩
  have hge := hyperGramDet_one_ge_of_thurston hη h hu
  have hS0 := hyperVertexSinh_pos (Or.inr rfl) (hval 0)
  have hS1 := hyperVertexSinh_pos (Or.inr rfl) (hval 1)
  have hS2 := hyperVertexSinh_pos (Or.inr rfl) (hval 2)
  have hp0 : 0 < 1 + η 0 := by linarith [(hη 0).1]
  have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
  have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
  exact lt_of_lt_of_le (by positivity) hge

/-- Classical hyperbolic circle-packing weights ($\varepsilon \equiv 1$, $\eta_k \ge 0$) satisfy
`HyperTriStructCond`. -/
lemma hyperTriStructCond_of_circlePacking {η : Fin 3 → ℝ} (hη : ∀ k, 0 ≤ η k) :
    HyperTriStructCond (fun _ ↦ 1) η := by
  refine HyperTriStructCond.of_mul_pos_and_face_nonneg
    (fun _ ↦ Or.inr rfl) (fun k ↦ ?_) fun k ↦ ?_
  · linarith [hη k]
  · have := hη k; have := hη (triNext k); have := hη (triPrev k); positivity

/-- Classical Thurston hyperbolic circle-packing admissibility ($\varepsilon \equiv 1$,
$\eta_k \in [0, 1]$): every $u < 0$ is admissible. -/
theorem isHyperTriAdmissible_of_circlePacking {η u : Fin 3 → ℝ}
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (hu : ∀ i, u i < 0) :
    IsHyperTriAdmissible (fun _ ↦ 1) η u :=
  isHyperTriAdmissible_of_thurston
    (fun k ↦ ⟨by linarith [(hη k).1], (hη k).2⟩)
    (hyperTriStructCond_of_circlePacking fun k ↦ (hη k).1) hu

/-! ### Concrete `[Nontrivial]` and sharpness witnesses -/

/-- Positive witness: tangential Thurston hyperbolic circle packing ($\varepsilon \equiv 1$,
$\eta \equiv 1$, $u \equiv -1$) satisfies `IsHyperTriAdmissible` and has strictly positive definite
Jacobian. -/
lemma hyperTriJacobian_posDef_tangential_witness :
    (hyperTriJacobian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ -1)).PosDef :=
  hyperTriJacobian_posDef
    (hyperTriStructCond_of_circlePacking fun _ ↦ zero_le_one)
    (isHyperTriAdmissible_of_circlePacking (fun _ ↦ ⟨zero_le_one, le_rfl⟩) fun _ ↦ by norm_num)

/-- Sharpness witness for the upper bound $\eta_k \le 1$ in `isHyperTriAdmissible_of_thurston`:
when $\varepsilon \equiv 1$ and $\eta = (10, 0, 0)$, `HyperTriStructCond` holds and $u_a =
\mathrm{hyperUOfRadius}(\mathrm{arsinh}\, 1) < 0$, yet `IsHyperTriAdmissible` fails because the
Gram determinant is negative. -/
lemma not_isHyperTriAdmissible_thurston_eta_gt_one :
    ¬ IsHyperTriAdmissible (fun _ ↦ 1) ![10, 0, 0]
        (fun _ ↦ hyperUOfRadius (Real.arsinh 1)) := by
  rw [isHyperTriAdmissible_iff_hyperGramDet_pos]
  rintro ⟨_, _, hG⟩
  set r0 := Real.arsinh (1 : ℝ)
  have hr0 : 0 < r0 := Real.arsinh_pos_iff.mpr zero_lt_one
  have hS : Real.sinh r0 = 1 := Real.sinh_arsinh 1
  have hC_sq : Real.cosh r0 * Real.cosh r0 = 2 := by
    have := Real.cosh_sq_sub_sinh_sq r0; rw [hS] at this; nlinarith
  have hc0 : hyperCoshEdgeLen (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ hyperUOfRadius r0) 0 = 12 := by
    have h := hyperCoshEdgeLen_one_hyperUOfRadius (η := ![10, 0, 0]) (r := fun _ ↦ r0)
      (fun _ ↦ hr0) 0
    dsimp only [Function.comp_def] at h; rw [h, hS, hC_sq]; norm_num
  have hc1 : hyperCoshEdgeLen (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ hyperUOfRadius r0) 1 = 2 := by
    have h := hyperCoshEdgeLen_one_hyperUOfRadius (η := ![10, 0, 0]) (r := fun _ ↦ r0)
      (fun _ ↦ hr0) 1
    dsimp only [Function.comp_def] at h; rw [h, hS, hC_sq]; norm_num
  have hc2 : hyperCoshEdgeLen (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ hyperUOfRadius r0) 2 = 2 := by
    have h := hyperCoshEdgeLen_one_hyperUOfRadius (η := ![10, 0, 0]) (r := fun _ ↦ r0)
      (fun _ ↦ hr0) 2
    dsimp only [Function.comp_def] at h; rw [h, hS, hC_sq]; norm_num
  rw [hyperGramDet_def, hc0, hc1, hc2] at hG; norm_num at hG

end DiscreteConformal
