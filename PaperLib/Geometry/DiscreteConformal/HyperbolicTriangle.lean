module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyperbolic Single-Triangle Discrete Conformal Geometry

Unified single-triangle hyperbolic discrete conformal geometry covering all eight vertex-weight
configurations $\varepsilon \in \{0, 1\}^3$ (vertex scaling $\varepsilon \equiv 0$, Thurston
hyperbolic circle packings $\varepsilon \equiv 1$, and mixed configurations) with edge weights
$\eta : \mathrm{Fin}\, 3 \to \mathbb{R}$.

## Main declarations

- `DiscreteConformal.triNext`, `DiscreteConformal.triPrev`, `DiscreteConformal.triOther`: cyclic
  vertex and opposite-edge indexing on `Fin 3`.
- `DiscreteConformal.HyperParamValid`, `DiscreteConformal.hyperVertexCosh`,
  `DiscreteConformal.hyperVertexSinh`: unified vertex coordinates $(C(\varepsilon_i, u_i),
  S(\varepsilon_i, u_i))$ with $C^2 - \varepsilon S^2 = 1$, $S' = SC$, and $C' = \varepsilon S^2$.
- `DiscreteConformal.hyperCoshEdgeLen`, `DiscreteConformal.hyperEdgeLen`,
  `DiscreteConformal.HyperTriStructCond`, `DiscreteConformal.hyperGramDet`,
  `DiscreteConformal.IsHyperTriAdmissible`: hyperbolic edge cosines/lengths, structural weights,
  Gram determinant, and strict triangle inequality characterization
  (`DiscreteConformal.isHyperTriAdmissible_iff_hyperGramDet_pos`,
  `DiscreteConformal.isOpen_hyperTriAdmissible`).
- `DiscreteConformal.hyperCosAngle`, `DiscreteConformal.hyperAngle`, `DiscreteConformal.hyperArea`:
  interior angles, Gauss–Bonnet area defect, and positivity (`DiscreteConformal.hyperArea_pos`).
- `DiscreteConformal.hyperEdgeWeightNum`, `DiscreteConformal.hyperEdgeWeight`,
  `DiscreteConformal.hyperTriJacobian`, `DiscreteConformal.hyperAngleFDeriv`: symmetric edge weights
  and single-triangle negative angle-variation Jacobian $L_{\triangle}^H(u)$.
- `DiscreteConformal.hasFDerivAt_hyperAngle`, `DiscreteConformal.contDiffOn_hyperAngle`,
  `DiscreteConformal.contDiffOn_hyperTriJacobian`: Fréchet differentiability and $C^1$ regularity
  on `{u | IsHyperTriAdmissible ε η u}`.
- `DiscreteConformal.hasFDerivAt_hyperArea`, `DiscreteConformal.fderiv_hyperArea_apply`:
  Glickenstein–Thomas hyperbolic area variation formula.
- `DiscreteConformal.hyperTriJacobian_isSymm`: symmetry of `hyperTriJacobian`.
  (Strict positive definiteness, radius coordinates, and Thurston circle-packing estimates live in
  `PaperLib.Geometry.DiscreteConformal.HyperbolicJacobian` and
  `PaperLib.Geometry.DiscreteConformal.HyperbolicCirclePacking`.)

## References

* Xu Xu, *Deformation of discrete conformal structures on surfaces*, arXiv:2312.02484 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.Elementwise

namespace DiscreteConformal

/-! ### Cyclic vertex indexing on `Fin 3` -/

/-- Next vertex of `k : Fin 3` in cyclic order `0 ↦ 1 ↦ 2 ↦ 0`. -/
def triNext : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0

/-- Previous vertex of `k : Fin 3` in cyclic order `0 ↦ 2 ↦ 1 ↦ 0`. -/
def triPrev : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1

lemma triNext_def (k : Fin 3) : triNext k = match k with | 0 => 1 | 1 => 2 | 2 => 0 := rfl

lemma triPrev_def (k : Fin 3) : triPrev k = match k with | 0 => 2 | 1 => 0 | 2 => 1 := rfl

@[simp, grind =] lemma triNext_zero : triNext 0 = 1 := rfl

@[simp, grind =] lemma triNext_one : triNext 1 = 2 := rfl

@[simp, grind =] lemma triNext_two : triNext 2 = 0 := rfl

@[simp, grind =] lemma triPrev_zero : triPrev 0 = 2 := rfl

@[simp, grind =] lemma triPrev_one : triPrev 1 = 0 := rfl

@[simp, grind =] lemma triPrev_two : triPrev 2 = 1 := rfl

@[simp, grind =] lemma triPrev_triNext (k : Fin 3) : triPrev (triNext k) = k := by
  fin_cases k <;> rfl

@[simp, grind =] lemma triNext_triPrev (k : Fin 3) : triNext (triPrev k) = k := by
  fin_cases k <;> rfl

@[simp, grind =] lemma triNext_triNext (k : Fin 3) : triNext (triNext k) = triPrev k := by
  fin_cases k <;> rfl

@[simp, grind =] lemma triPrev_triPrev (k : Fin 3) : triPrev (triPrev k) = triNext k := by
  fin_cases k <;> rfl

lemma triNext_ne_self (k : Fin 3) : triNext k ≠ k := by fin_cases k <;> decide

lemma triPrev_ne_self (k : Fin 3) : triPrev k ≠ k := by fin_cases k <;> decide

lemma triNext_ne_triPrev (k : Fin 3) : triNext k ≠ triPrev k := by fin_cases k <;> decide

/-- The unique third vertex of `Fin 3` opposite the distinct pair `{i, j}` (defaulting to `-2i`
when `i = j`). -/
def triOther (i j : Fin 3) : Fin 3 := -(i + j)

lemma triOther_def (i j : Fin 3) : triOther i j = -(i + j) := rfl

lemma triOther_comm (i j : Fin 3) : triOther i j = triOther j i := by
  rw [triOther_def, triOther_def, add_comm]

@[simp, grind =] lemma triOther_triNext_triPrev (k : Fin 3) :
    triOther (triNext k) (triPrev k) = k := by fin_cases k <;> rfl

@[simp, grind =] lemma triOther_triPrev_triNext (k : Fin 3) :
    triOther (triPrev k) (triNext k) = k := by fin_cases k <;> rfl

private lemma triOther_ne_left {i j : Fin 3} (hij : i ≠ j) : triOther i j ≠ i := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

private lemma triOther_ne_right {i j : Fin 3} (hij : i ≠ j) : triOther i j ≠ j := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

lemma triOther_perm (σ : Equiv.Perm (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    triOther (σ i) (σ j) = σ (triOther i j) := by
  have h1 := σ.injective.ne hij
  have h2 := σ.injective.ne (triOther_ne_left hij)
  have h3 := σ.injective.ne (triOther_ne_right hij)
  revert h1 h2 h3; generalize σ i = a, σ j = b, σ (triOther i j) = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma unordered_triNext_triPrev_perm (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (triNext (σ k) = σ (triNext k) ∧ triPrev (σ k) = σ (triPrev k)) ∨
      (triNext (σ k) = σ (triPrev k) ∧ triPrev (σ k) = σ (triNext k)) := by
  have h1 := σ.injective.ne (triNext_ne_self k)
  have h2 := σ.injective.ne (triPrev_ne_self k)
  have h3 := σ.injective.ne (triNext_ne_triPrev k)
  revert h1 h2 h3; generalize σ k = a, σ (triNext k) = b, σ (triPrev k) = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-! ### Unified hyperbolic vertex coordinates and domain condition -/

/-- Domain condition for hyperbolic conformal factors `u : Fin 3 → ℝ` with vertex weights
`ε : Fin 3 → ℝ`: whenever `ε i = 1`, `u i < 0`. -/
def HyperParamValid (ε u : Fin 3 → ℝ) : Prop := ∀ i, ε i = 1 → u i < 0

lemma hyperParamValid_def (ε u : Fin 3 → ℝ) : HyperParamValid ε u = (∀ i, ε i = 1 → u i < 0) := rfl

@[simp, grind =] lemma hyperParamValid_iff {ε u : Fin 3 → ℝ} :
    HyperParamValid ε u ↔ ∀ i, ε i = 1 → u i < 0 := Iff.rfl

@[grind =] lemma hyperParamValid_perm (σ : Equiv.Perm (Fin 3)) {ε u : Fin 3 → ℝ} :
    HyperParamValid (ε ∘ σ) (u ∘ σ) ↔ HyperParamValid ε u :=
  ⟨fun h i hi ↦ by simpa using h (σ.symm i) (by simpa using hi), fun h i hi ↦ h (σ i) hi⟩

/-- Unified hyperbolic vertex coordinate $C(\varepsilon, t) = \frac{1 + \varepsilon e^{2t}}
{1 - \varepsilon e^{2t}}$, evaluating to $1$ at $\varepsilon = 0$ and $\cosh r$ at
$\varepsilon = 1, t = \log\tanh(r/2) < 0$. -/
noncomputable def hyperVertexCosh (ε t : ℝ) : ℝ :=
  (1 + ε * Real.exp (2 * t)) / (1 - ε * Real.exp (2 * t))

/-- Unified hyperbolic vertex coordinate $S(\varepsilon, t) = \frac{(1 + \varepsilon) e^t}
{1 - \varepsilon e^{2t}}$, evaluating to $e^t$ at $\varepsilon = 0$ and $\sinh r$ at
$\varepsilon = 1, t = \log\tanh(r/2) < 0$. -/
noncomputable def hyperVertexSinh (ε t : ℝ) : ℝ :=
  (1 + ε) * Real.exp t / (1 - ε * Real.exp (2 * t))

lemma hyperVertexCosh_def (ε t : ℝ) :
    hyperVertexCosh ε t = (1 + ε * Real.exp (2 * t)) / (1 - ε * Real.exp (2 * t)) := rfl

lemma hyperVertexSinh_def (ε t : ℝ) :
    hyperVertexSinh ε t = (1 + ε) * Real.exp t / (1 - ε * Real.exp (2 * t)) := rfl

@[simp, grind =] lemma hyperVertexCosh_zero (t : ℝ) : hyperVertexCosh 0 t = 1 := by
  simp [hyperVertexCosh]

@[simp, grind =] lemma hyperVertexSinh_zero (t : ℝ) : hyperVertexSinh 0 t = Real.exp t := by
  simp [hyperVertexSinh]

lemma hyperVertexCosh_one (t : ℝ) :
    hyperVertexCosh 1 t = (1 + Real.exp (2 * t)) / (1 - Real.exp (2 * t)) := by
  simp [hyperVertexCosh]

lemma hyperVertexSinh_one (t : ℝ) :
    hyperVertexSinh 1 t = 2 * Real.exp t / (1 - Real.exp (2 * t)) := by
  rw [hyperVertexSinh_def]; ring

lemma one_sub_mul_exp_two_pos {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (ht : ε = 1 → t < 0) :
    0 < 1 - ε * Real.exp (2 * t) := by
  rcases hε with rfl | rfl
  · simp
  · linarith [Real.exp_lt_one_iff.mpr (show 2 * t < 0 by linarith [ht rfl])]

lemma hyperVertexSinh_pos {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (ht : ε = 1 → t < 0) :
    0 < hyperVertexSinh ε t := by
  have hd := one_sub_mul_exp_two_pos hε ht
  rw [hyperVertexSinh_def]; rcases hε with rfl | rfl <;> positivity

lemma one_le_hyperVertexCosh {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (ht : ε = 1 → t < 0) :
    1 ≤ hyperVertexCosh ε t := by
  have hd := one_sub_mul_exp_two_pos hε ht
  rw [hyperVertexCosh_def, le_div_iff₀ hd]
  rcases hε with rfl | rfl
  · simp
  · linarith [Real.exp_pos (2 * t)]

lemma hyperVertexCosh_pos {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (ht : ε = 1 → t < 0) :
    0 < hyperVertexCosh ε t := lt_of_lt_of_le zero_lt_one (one_le_hyperVertexCosh hε ht)

lemma hyperVertexCosh_sq_sub_mul_sinh_sq {ε t : ℝ} (hε : ε = 0 ∨ ε = 1)
    (hd : 1 - ε * Real.exp (2 * t) ≠ 0) :
    hyperVertexCosh ε t ^ 2 - ε * hyperVertexSinh ε t ^ 2 = 1 := by
  rw [hyperVertexCosh_def, hyperVertexSinh_def]
  have hexp : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rcases hε with rfl | rfl
  · simp
  · rw [one_mul, hexp] at hd ⊢; field_simp; ring

lemma hasDerivAt_hyperVertexSinh {ε t : ℝ} (hd : 1 - ε * Real.exp (2 * t) ≠ 0) :
    HasDerivAt (hyperVertexSinh ε) (hyperVertexSinh ε t * hyperVertexCosh ε t) t := by
  unfold hyperVertexSinh; rw [hyperVertexCosh_def]
  have hexp2 : HasDerivAt (fun x ↦ ε * Real.exp (2 * x)) (ε * (Real.exp (2 * t) * (2 * 1))) t :=
    (((hasDerivAt_id' t).const_mul 2).exp).const_mul ε
  convert ((Real.hasDerivAt_exp t).const_mul (1 + ε)).div
    ((hasDerivAt_const t (1 : ℝ)).sub hexp2) hd using 1
  dsimp only [Pi.sub_apply]; field_simp; ring

lemma hasDerivAt_hyperVertexCosh {ε t : ℝ} (hε : ε = 0 ∨ ε = 1)
    (hd : 1 - ε * Real.exp (2 * t) ≠ 0) :
    HasDerivAt (hyperVertexCosh ε) (ε * hyperVertexSinh ε t ^ 2) t := by
  unfold hyperVertexCosh; rw [hyperVertexSinh_def]
  have hexp2 : HasDerivAt (fun x ↦ ε * Real.exp (2 * x)) (ε * (Real.exp (2 * t) * (2 * 1))) t :=
    (((hasDerivAt_id' t).const_mul 2).exp).const_mul ε
  convert ((hasDerivAt_const t (1 : ℝ)).add hexp2).div
    ((hasDerivAt_const t (1 : ℝ)).sub hexp2) hd using 1
  have hexp : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rcases hε with rfl | rfl
  · simp
  · rw [one_mul, hexp] at hd ⊢; field_simp; ring

/-! ### Hyperbolic edge lengths, structural weights, Gram determinant, and admissibility -/

/-- Hyperbolic cosine $\cosh l_k$ of the edge $k$ opposite vertex $k$ (connecting `triNext k` and
`triPrev k`), defined via unified coordinates `(hyperVertexCosh, hyperVertexSinh)`. -/
noncomputable def hyperCoshEdgeLen (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  let i := triNext k; let j := triPrev k
  hyperVertexCosh (ε i) (u i) * hyperVertexCosh (ε j) (u j) +
    η k * hyperVertexSinh (ε i) (u i) * hyperVertexSinh (ε j) (u j)

lemma hyperCoshEdgeLen_def (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    hyperCoshEdgeLen ε η u k =
      hyperVertexCosh (ε (triNext k)) (u (triNext k)) *
          hyperVertexCosh (ε (triPrev k)) (u (triPrev k)) +
        η k * hyperVertexSinh (ε (triNext k)) (u (triNext k)) *
          hyperVertexSinh (ε (triPrev k)) (u (triPrev k)) := rfl

lemma hyperCoshEdgeLen_eq_of_other {ε η u : Fin 3 → ℝ} {i j : Fin 3} (hij : i ≠ j) :
    hyperCoshEdgeLen ε η u (triOther i j) =
      hyperVertexCosh (ε i) (u i) * hyperVertexCosh (ε j) (u j) +
        η (triOther i j) * hyperVertexSinh (ε i) (u i) * hyperVertexSinh (ε j) (u j) := by
  have hcases : (triNext (triOther i j) = i ∧ triPrev (triOther i j) = j) ∨
      (triNext (triOther i j) = j ∧ triPrev (triOther i j) = i) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rw [hyperCoshEdgeLen_def]
  rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring

@[simp, grind =] lemma hyperCoshEdgeLen_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (k : Fin 3) :
    hyperCoshEdgeLen (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = hyperCoshEdgeLen ε η u (σ k) := by
  simp only [hyperCoshEdgeLen_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring

/-- Hyperbolic discrete conformal edge length $l_k = \mathrm{arcosh}(\cosh l_k)$ opposite vertex
$k \in \mathrm{Fin}\, 3$. -/
noncomputable def hyperEdgeLen (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  Real.arcosh (hyperCoshEdgeLen ε η u k)

lemma hyperEdgeLen_def (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    hyperEdgeLen ε η u k = Real.arcosh (hyperCoshEdgeLen ε η u k) := rfl

@[simp, grind =] lemma hyperEdgeLen_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    hyperEdgeLen (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = hyperEdgeLen ε η u (σ k) := by
  rw [hyperEdgeLen_def, hyperEdgeLen_def, hyperCoshEdgeLen_perm]

/-- Single-triangle discrete conformal structure condition: vertex weights lie in `{0, 1}`, and
for every edge `k` with endpoints `(i, j) = (triNext k, triPrev k)`, `0 ≤ ε i + η k`,
`0 ≤ ε j + η k`, `0 < ε i * ε j + η k`, and `0 ≤ ε k * η k + η i * η j`. -/
def HyperTriStructCond (ε η : Fin 3 → ℝ) : Prop :=
  (∀ i, ε i = 0 ∨ ε i = 1) ∧
    ∀ k, 0 ≤ ε (triNext k) + η k ∧ 0 ≤ ε (triPrev k) + η k ∧
      0 < ε (triNext k) * ε (triPrev k) + η k ∧ 0 ≤ ε k * η k + η (triNext k) * η (triPrev k)

lemma hyperTriStructCond_def (ε η : Fin 3 → ℝ) :
    HyperTriStructCond ε η = ((∀ i, ε i = 0 ∨ ε i = 1) ∧
      ∀ k, 0 ≤ ε (triNext k) + η k ∧ 0 ≤ ε (triPrev k) + η k ∧
        0 < ε (triNext k) * ε (triPrev k) + η k ∧
        0 ≤ ε k * η k + η (triNext k) * η (triPrev k)) := rfl

@[simp, grind =] lemma hyperTriStructCond_iff {ε η : Fin 3 → ℝ} :
    HyperTriStructCond ε η ↔ (∀ i, ε i = 0 ∨ ε i = 1) ∧
      ∀ k, 0 ≤ ε (triNext k) + η k ∧ 0 ≤ ε (triPrev k) + η k ∧
        0 < ε (triNext k) * ε (triPrev k) + η k ∧
        0 ≤ ε k * η k + η (triNext k) * η (triPrev k) := Iff.rfl

/-- Constructor for `HyperTriStructCond` from `ε i ∈ {0, 1}`, `0 < ε i * ε j + η k`, and
`0 ≤ ε k * η k + η i * η j` (since `0 ≤ ε a + η k` follows automatically for `ε ∈ {0, 1}³`). -/
lemma HyperTriStructCond.of_mul_pos_and_face_nonneg {ε η : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 0 ∨ ε i = 1)
    (hedge : ∀ k, 0 < ε (triNext k) * ε (triPrev k) + η k)
    (hface : ∀ k, 0 ≤ ε k * η k + η (triNext k) * η (triPrev k)) :
    HyperTriStructCond ε η := by
  refine ⟨hε, fun k ↦ ⟨?_, ?_, hedge k, hface k⟩⟩ <;>
    (have hk := hedge k;
      rcases hε (triNext k) with h1 | h1 <;> rcases hε (triPrev k) with h2 | h2 <;> nlinarith)

@[grind =] lemma hyperTriStructCond_perm (σ : Equiv.Perm (Fin 3)) {ε η : Fin 3 → ℝ} :
    HyperTriStructCond (ε ∘ σ) (η ∘ σ) ↔ HyperTriStructCond ε η := by
  suffices ∀ (τ : Equiv.Perm (Fin 3)) {ε' η' : Fin 3 → ℝ},
      HyperTriStructCond ε' η' → HyperTriStructCond (ε' ∘ τ) (η' ∘ τ) from
    ⟨fun h ↦ by simpa [Function.comp_def] using this σ.symm h, this σ⟩
  intro τ ε' η' ⟨hε, hcond⟩; refine ⟨fun i ↦ hε (τ i), fun k ↦ ?_⟩
  simp only [Function.comp_apply]; have hk := hcond (τ k)
  rcases unordered_triNext_triPrev_perm τ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [← hn, ← hp]; exact hk
  · rw [← hn, ← hp]; exact ⟨hk.2.1, hk.1, by linarith [hk.2.2.1], by linarith [hk.2.2.2]⟩

/-- Hyperbolic Gram determinant polynomial
$G(c_0, c_1, c_2) = 1 + 2 c_0 c_1 c_2 - c_0^2 - c_1^2 - c_2^2$ evaluated on
`hyperCoshEdgeLen ε η u`. -/
noncomputable def hyperGramDet (ε η u : Fin 3 → ℝ) : ℝ :=
  let c := hyperCoshEdgeLen ε η u; 1 + 2 * c 0 * c 1 * c 2 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2

lemma hyperGramDet_def (ε η u : Fin 3 → ℝ) :
    hyperGramDet ε η u =
      1 + 2 * hyperCoshEdgeLen ε η u 0 * hyperCoshEdgeLen ε η u 1 * hyperCoshEdgeLen ε η u 2 -
        hyperCoshEdgeLen ε η u 0 ^ 2 - hyperCoshEdgeLen ε η u 1 ^ 2 -
        hyperCoshEdgeLen ε η u 2 ^ 2 := rfl

lemma hyperGramDet_eq_of_vertex (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    let c := hyperCoshEdgeLen ε η u
    (c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1) -
      (c (triNext k) * c (triPrev k) - c k) ^ 2 = hyperGramDet ε η u := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext, triPrev, hyperGramDet_def] <;>
    ring

@[simp, grind =] lemma hyperGramDet_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ) :
    hyperGramDet (ε ∘ σ) (η ∘ σ) (u ∘ σ) = hyperGramDet ε η u := by
  simp only [hyperGramDet_def, hyperCoshEdgeLen_perm]
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  revert h01 h02 h12; generalize σ 0 = a, σ 1 = b, σ 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> intros <;>
    (try contradiction) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma two_mul_sinh_half_add_mul_sinh_half_sub (a b : ℝ) :
    2 * Real.sinh ((a + b) / 2) * Real.sinh ((a - b) / 2) = Real.cosh a - Real.cosh b := by
  have h1 := Real.cosh_add ((a + b) / 2) ((a - b) / 2)
  have h2 := Real.cosh_sub ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at h1
  rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at h2; linarith

/-- Four-factor $\sinh$ half-perimeter factorization of the hyperbolic Gram polynomial on
$(\cosh l_0, \cosh l_1, \cosh l_2)$. -/
lemma hyperGram_cosh_eq_sinh_prod (l : Fin 3 → ℝ) :
    1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
        Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2 =
      4 * Real.sinh ((l 0 + l 1 + l 2) / 2) * Real.sinh ((l 0 + l 1 - l 2) / 2) *
        Real.sinh ((l 0 - l 1 + l 2) / 2) * Real.sinh ((-l 0 + l 1 + l 2) / 2) := by
  have h1 := two_mul_sinh_half_add_mul_sinh_half_sub (l 0 + l 1) (l 2)
  have h2 := two_mul_sinh_half_add_mul_sinh_half_sub (l 2) (l 0 - l 1)
  rw [show (l 2 + (l 0 - l 1)) / 2 = (l 0 - l 1 + l 2) / 2 by ring,
      show (l 2 - (l 0 - l 1)) / 2 = (-l 0 + l 1 + l 2) / 2 by ring] at h2
  rw [show 4 * Real.sinh ((l 0 + l 1 + l 2) / 2) * Real.sinh ((l 0 + l 1 - l 2) / 2) *
        Real.sinh ((l 0 - l 1 + l 2) / 2) * Real.sinh ((-l 0 + l 1 + l 2) / 2) =
      (2 * Real.sinh ((l 0 + l 1 + l 2) / 2) * Real.sinh ((l 0 + l 1 - l 2) / 2)) *
        (2 * Real.sinh ((l 0 - l 1 + l 2) / 2) * Real.sinh ((-l 0 + l 1 + l 2) / 2)) by ring,
      h1, h2, Real.cosh_add, Real.cosh_sub]
  linear_combination (Real.cosh (l 1) ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq (l 0) +
    Real.sinh (l 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (l 1)

/-- For positive side lengths `l : Fin 3 → ℝ`, the strict triangle inequalities
`∀ k, l k < l (triNext k) + l (triPrev k)` are equivalent to positivity of the hyperbolic Gram
determinant `1 + 2 cosh l₀ cosh l₁ cosh l₂ - cosh² l₀ - cosh² l₁ - cosh² l₂ > 0`. -/
theorem strictTriangleIneq_iff_hyperGram_cosh_pos {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k) :
    (∀ k, l k < l (triNext k) + l (triPrev k)) ↔
      0 < 1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
        Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2 := by
  rw [hyperGram_cosh_eq_sinh_prod]
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
  have hs0 : 0 < Real.sinh ((l 0 + l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  constructor
  · intro htri
    have ht0 := htri 0; have ht1 := htri 1; have ht2 := htri 2
    simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two,
      triPrev_two] at ht0 ht1 ht2
    have hs1 : 0 < Real.sinh ((l 0 + l 1 - l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hs2 : 0 < Real.sinh ((l 0 - l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hs3 : 0 < Real.sinh ((-l 0 + l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    positivity
  · intro hpos k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext, triPrev] <;> by_contra! hc
    · have : 0 < Real.sinh ((l 0 + l 1 - l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have : 0 < Real.sinh ((l 0 - l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have h3 : Real.sinh ((-l 0 + l 1 + l 2) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * Real.sinh ((l 0 + l 1 + l 2) / 2) *
        Real.sinh ((l 0 + l 1 - l 2) / 2) * Real.sinh ((l 0 - l 1 + l 2) / 2) by positivity) h3]
    · have : 0 < Real.sinh ((l 0 + l 1 - l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have h2' : Real.sinh ((l 0 - l 1 + l 2) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have h3 : 0 < Real.sinh ((-l 0 + l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 4 * Real.sinh ((l 0 + l 1 + l 2) / 2) * Real.sinh ((l 0 + l 1 - l 2) / 2) by
          positivity) h2') h3.le]
    · have h1' : Real.sinh ((l 0 + l 1 - l 2) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have h2' : 0 < Real.sinh ((l 0 - l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have h3 : 0 < Real.sinh ((-l 0 + l 1 + l 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * Real.sinh ((l 0 + l 1 + l 2) / 2) by
          positivity) h1') h2'.le) h3.le]

/-- Single-triangle hyperbolic admissibility: `HyperParamValid ε u`, all three hyperbolic edge
cosines exceed `1`, and the strict triangle inequalities hold on all three edges. -/
def IsHyperTriAdmissible (ε η u : Fin 3 → ℝ) : Prop :=
  HyperParamValid ε u ∧ (∀ k, 1 < hyperCoshEdgeLen ε η u k) ∧
    ∀ k, hyperEdgeLen ε η u k < hyperEdgeLen ε η u (triNext k) + hyperEdgeLen ε η u (triPrev k)

lemma isHyperTriAdmissible_def (ε η u : Fin 3 → ℝ) :
    IsHyperTriAdmissible ε η u = (HyperParamValid ε u ∧ (∀ k, 1 < hyperCoshEdgeLen ε η u k) ∧
      ∀ k, hyperEdgeLen ε η u k <
        hyperEdgeLen ε η u (triNext k) + hyperEdgeLen ε η u (triPrev k)) := rfl

@[simp, grind =] lemma isHyperTriAdmissible_iff {ε η u : Fin 3 → ℝ} :
    IsHyperTriAdmissible ε η u ↔ HyperParamValid ε u ∧ (∀ k, 1 < hyperCoshEdgeLen ε η u k) ∧
      ∀ k, hyperEdgeLen ε η u k <
        hyperEdgeLen ε η u (triNext k) + hyperEdgeLen ε η u (triPrev k) := Iff.rfl

/-- Algebraic characterization of `IsHyperTriAdmissible` via positivity of `hyperGramDet`. -/
theorem isHyperTriAdmissible_iff_hyperGramDet_pos {ε η u : Fin 3 → ℝ} :
    IsHyperTriAdmissible ε η u ↔
      HyperParamValid ε u ∧ (∀ k, 1 < hyperCoshEdgeLen ε η u k) ∧ 0 < hyperGramDet ε η u := by
  rw [isHyperTriAdmissible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hc ↦ ?_
  rw [strictTriangleIneq_iff_hyperGram_cosh_pos
      (l := hyperEdgeLen ε η u) (fun k ↦ Real.arcosh_pos (hc k)),
    hyperGramDet_def, hyperEdgeLen_def, hyperEdgeLen_def, hyperEdgeLen_def,
    Real.cosh_arcosh (hc 0).le, Real.cosh_arcosh (hc 1).le, Real.cosh_arcosh (hc 2).le]

lemma IsHyperTriAdmissible.hyperGramDet_pos {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) : 0 < hyperGramDet ε η u :=
  (isHyperTriAdmissible_iff_hyperGramDet_pos.mp hu).2.2

lemma IsHyperTriAdmissible.hyperEdgeLen_pos {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (k : Fin 3) : 0 < hyperEdgeLen ε η u k :=
  Real.arcosh_pos (hu.2.1 k)

@[grind =] lemma isHyperTriAdmissible_perm (σ : Equiv.Perm (Fin 3)) {ε η u : Fin 3 → ℝ} :
    IsHyperTriAdmissible (ε ∘ σ) (η ∘ σ) (u ∘ σ) ↔ IsHyperTriAdmissible ε η u := by
  simp only [isHyperTriAdmissible_iff_hyperGramDet_pos, hyperParamValid_perm,
    hyperCoshEdgeLen_perm, hyperGramDet_perm]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

private lemma one_le_cosh_mul_sub {ε₁ ε₂ C₁ C₂ S₁ S₂ : ℝ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hS₂ : 0 ≤ S₂)
    (h₁ : C₁ ^ 2 - ε₁ * S₁ ^ 2 = 1) (h₂ : C₂ ^ 2 - ε₂ * S₂ ^ 2 = 1) :
    1 ≤ C₁ * C₂ - ε₁ * ε₂ * S₁ * S₂ := by
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · nlinarith
  · nlinarith
  · nlinarith
  · have hSC₁ : S₁ ≤ C₁ := by nlinarith [sq_nonneg (C₁ - S₁)]
    have hSC₂ : S₂ ≤ C₂ := by nlinarith [sq_nonneg (C₂ - S₂)]
    have hsq : (C₁ * C₂ - S₁ * S₂) ^ 2 = 1 + (S₁ * C₂ - C₁ * S₂) ^ 2 := by
      linear_combination (C₂ ^ 2 - S₂ ^ 2) * h₁ + h₂
    have hnonneg : 0 ≤ C₁ * C₂ - S₁ * S₂ := by
      linarith [mul_le_mul hSC₁ hSC₂ hS₂ (by linarith)]
    nlinarith [sq_nonneg (C₁ * C₂ - S₁ * S₂ - 1), sq_nonneg (S₁ * C₂ - C₁ * S₂)]

/-- Under `HyperTriStructCond ε η` and `HyperParamValid ε u`, every edge automatically satisfies
`1 < hyperCoshEdgeLen ε η u k`. -/
lemma HyperTriStructCond.one_lt_hyperCoshEdgeLen {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : HyperParamValid ε u) (k : Fin 3) :
    1 < hyperCoshEdgeLen ε η u k := by
  set i := triNext k; set j := triPrev k
  have hSi := hyperVertexSinh_pos (h.1 i) (hu i); have hSj := hyperVertexSinh_pos (h.1 j) (hu j)
  have hge := one_le_cosh_mul_sub (h.1 i) (h.1 j) (one_le_hyperVertexCosh (h.1 i) (hu i))
    (one_le_hyperVertexCosh (h.1 j) (hu j)) hSj.le
    (hyperVertexCosh_sq_sub_mul_sinh_sq (h.1 i) (one_sub_mul_exp_two_pos (h.1 i) (hu i)).ne')
    (hyperVertexCosh_sq_sub_mul_sinh_sq (h.1 j) (one_sub_mul_exp_two_pos (h.1 j) (hu j)).ne')
  have hedge := (h.2 k).2.2.1
  rw [hyperCoshEdgeLen_def]
  linarith [show 0 < (ε i * ε j + η k) * hyperVertexSinh (ε i) (u i) *
    hyperVertexSinh (ε j) (u j) by positivity]

/-! ### Hyperbolic interior angles, Gauss–Bonnet area, openness, and permutation symmetry -/

/-- Cosine of the hyperbolic interior angle at vertex `i : Fin 3` via the hyperbolic law of cosines
$\frac{\cosh l_{\mathrm{next}} \cosh l_{\mathrm{prev}} - \cosh l_i}
{\sinh l_{\mathrm{next}} \sinh l_{\mathrm{prev}}}$. -/
noncomputable def hyperCosAngle (ε η u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let l := hyperEdgeLen ε η u
  (Real.cosh (l (triNext i)) * Real.cosh (l (triPrev i)) - Real.cosh (l i)) /
    (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i)))

lemma hyperCosAngle_def (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperCosAngle ε η u i =
      (Real.cosh (hyperEdgeLen ε η u (triNext i)) *
          Real.cosh (hyperEdgeLen ε η u (triPrev i)) -
          Real.cosh (hyperEdgeLen ε η u i)) /
        (Real.sinh (hyperEdgeLen ε η u (triNext i)) *
          Real.sinh (hyperEdgeLen ε η u (triPrev i))) := rfl

/-- Hyperbolic interior angle $\theta_i \in [0, \pi]$ at vertex `i : Fin 3`, defined via the
hyperbolic law of cosines as `Real.arccos (hyperCosAngle ε η u i)`. -/
noncomputable def hyperAngle (ε η u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.arccos (hyperCosAngle ε η u i)

lemma hyperAngle_def (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperAngle ε η u i = Real.arccos (hyperCosAngle ε η u i) := rfl

/-- Hyperbolic triangle area (Gauss–Bonnet angular defect)
$\mathrm{Area}(u) = \pi - \sum_{i : \mathrm{Fin}\, 3} \theta_i(u)$. -/
noncomputable def hyperArea (ε η u : Fin 3 → ℝ) : ℝ := Real.pi - ∑ i : Fin 3, hyperAngle ε η u i

lemma hyperArea_def (ε η u : Fin 3 → ℝ) :
    hyperArea ε η u = Real.pi - ∑ i : Fin 3, hyperAngle ε η u i := rfl

@[simp, grind =] lemma hyperCosAngle_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (i : Fin 3) :
    hyperCosAngle (ε ∘ σ) (η ∘ σ) (u ∘ σ) i = hyperCosAngle ε η u (σ i) := by
  simp only [hyperCosAngle_def, hyperEdgeLen_perm]
  rcases unordered_triNext_triPrev_perm σ i with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring

@[simp, grind =] lemma hyperAngle_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperAngle (ε ∘ σ) (η ∘ σ) (u ∘ σ) i = hyperAngle ε η u (σ i) := by
  rw [hyperAngle_def, hyperAngle_def, hyperCosAngle_perm]

@[simp, grind =] lemma hyperArea_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ) :
    hyperArea (ε ∘ σ) (η ∘ σ) (u ∘ σ) = hyperArea ε η u := by
  rw [hyperArea_def, hyperArea_def]; congr 1
  simp_rw [hyperAngle_perm]; exact Equiv.sum_comp σ (fun i ↦ hyperAngle ε η u i)

/-- At an admissible `u`, `hyperCosAngle` simplifies in terms of `hyperCoshEdgeLen`. -/
lemma IsHyperTriAdmissible.hyperCosAngle_eq_coshEdge {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    let c := hyperCoshEdgeLen ε η u
    hyperCosAngle ε η u i = (c (triNext i) * c (triPrev i) - c i) /
      (Real.sqrt (c (triNext i) ^ 2 - 1) * Real.sqrt (c (triPrev i) ^ 2 - 1)) := by
  dsimp only
  rw [hyperCosAngle_def, hyperEdgeLen_def, hyperEdgeLen_def, hyperEdgeLen_def,
    Real.cosh_arcosh (hu.2.1 (triNext i)).le, Real.cosh_arcosh (hu.2.1 (triPrev i)).le,
    Real.cosh_arcosh (hu.2.1 i).le,
    Real.sinh_arcosh (hu.2.1 (triNext i)).le, Real.sinh_arcosh (hu.2.1 (triPrev i)).le]

lemma IsHyperTriAdmissible.one_sub_hyperCosAngle_sq {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    1 - hyperCosAngle ε η u i ^ 2 = hyperGramDet ε η u /
      ((hyperCoshEdgeLen ε η u (triNext i) ^ 2 - 1) *
        (hyperCoshEdgeLen ε η u (triPrev i) ^ 2 - 1)) := by
  rw [hu.hyperCosAngle_eq_coshEdge i]
  have h1 : 0 < hyperCoshEdgeLen ε η u (triNext i) ^ 2 - 1 := by nlinarith [hu.2.1 (triNext i)]
  have h2 : 0 < hyperCoshEdgeLen ε η u (triPrev i) ^ 2 - 1 := by nlinarith [hu.2.1 (triPrev i)]
  rw [div_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le,
    one_sub_div (mul_ne_zero h1.ne' h2.ne'), hyperGramDet_eq_of_vertex ε η u i]

lemma IsHyperTriAdmissible.abs_hyperCosAngle_lt_one {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) : |hyperCosAngle ε η u i| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  have h1 : 0 < hyperCoshEdgeLen ε η u (triNext i) ^ 2 - 1 := by nlinarith [hu.2.1 (triNext i)]
  have h2 : 0 < hyperCoshEdgeLen ε η u (triPrev i) ^ 2 - 1 := by nlinarith [hu.2.1 (triPrev i)]
  have hG := hu.hyperGramDet_pos
  have hp : 0 < 1 - hyperCosAngle ε η u i ^ 2 := by rw [hu.one_sub_hyperCosAngle_sq i]; positivity
  linarith

/-- Every interior angle of an admissible hyperbolic triangle is strictly positive. -/
theorem hyperAngle_pos {ε η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    0 < hyperAngle ε η u i := Real.arccos_pos.mpr (abs_lt.mp (hu.abs_hyperCosAngle_lt_one i)).2

/-- Every interior angle of an admissible hyperbolic triangle is strictly less than $\pi$. -/
theorem hyperAngle_lt_pi {ε η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    hyperAngle ε η u i < Real.pi :=
  Real.arccos_lt_pi.mpr (abs_lt.mp (hu.abs_hyperCosAngle_lt_one i)).1

lemma IsHyperTriAdmissible.cos_hyperAngle {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    Real.cos (hyperAngle ε η u i) = hyperCosAngle ε η u i :=
  have habs := abs_lt.mp (hu.abs_hyperCosAngle_lt_one i); Real.cos_arccos habs.1.le habs.2.le

lemma IsHyperTriAdmissible.sin_hyperAngle {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    Real.sin (hyperAngle ε η u i) = Real.sqrt (hyperGramDet ε η u) /
      (Real.sqrt (hyperCoshEdgeLen ε η u (triNext i) ^ 2 - 1) *
        Real.sqrt (hyperCoshEdgeLen ε η u (triPrev i) ^ 2 - 1)) := by
  have h1 : 0 < hyperCoshEdgeLen ε η u (triNext i) ^ 2 - 1 := by nlinarith [hu.2.1 (triNext i)]
  have h2 : 0 < hyperCoshEdgeLen ε η u (triPrev i) ^ 2 - 1 := by nlinarith [hu.2.1 (triPrev i)]
  rw [hyperAngle_def, Real.sin_arccos, hu.one_sub_hyperCosAngle_sq i,
    Real.sqrt_div hu.hyperGramDet_pos.le, Real.sqrt_mul h1.le]

/-- Gauss–Bonnet positivity: every admissible hyperbolic triangle has strictly positive area
$\pi - \sum_i \theta_i > 0$. -/
theorem hyperArea_pos {ε η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u) :
    0 < hyperArea ε η u := by
  set c0 := hyperCoshEdgeLen ε η u 0; set c1 := hyperCoshEdgeLen ε η u 1
  set c2 := hyperCoshEdgeLen ε η u 2
  have hc0 : 1 < c0 := hu.2.1 0; have hc1 : 1 < c1 := hu.2.1 1; have hc2 : 1 < c2 := hu.2.1 2
  have hd0 : 0 < c0 ^ 2 - 1 := by nlinarith
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith
  set s0 := Real.sqrt (c0 ^ 2 - 1); set s1 := Real.sqrt (c1 ^ 2 - 1)
  set s2 := Real.sqrt (c2 ^ 2 - 1)
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr hd0; have hs1 : 0 < s1 := Real.sqrt_pos.mpr hd1
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr hd2
  have hG := hu.hyperGramDet_pos; have hsqrtG : 0 < Real.sqrt (hyperGramDet ε η u) := by positivity
  have hθ0_pos := hyperAngle_pos hu 0; have hθ0_lt := hyperAngle_lt_pi hu 0
  have hθ1_pos := hyperAngle_pos hu 1; have hθ1_lt := hyperAngle_lt_pi hu 1
  have hθ2_pos := hyperAngle_pos hu 2; have hθ2_lt := hyperAngle_lt_pi hu 2
  have hcos0 : Real.cos (hyperAngle ε η u 0) = (c1 * c2 - c0) / (s1 * s2) := by
    rw [hu.cos_hyperAngle 0, hu.hyperCosAngle_eq_coshEdge 0]; rfl
  have hcos1 : Real.cos (hyperAngle ε η u 1) = (c2 * c0 - c1) / (s2 * s0) := by
    rw [hu.cos_hyperAngle 1, hu.hyperCosAngle_eq_coshEdge 1]; rfl
  have hcos2 : Real.cos (hyperAngle ε η u 2) = (c0 * c1 - c2) / (s0 * s1) := by
    rw [hu.cos_hyperAngle 2, hu.hyperCosAngle_eq_coshEdge 2]; rfl
  have hsin0 : Real.sin (hyperAngle ε η u 0) = Real.sqrt (hyperGramDet ε η u) / (s1 * s2) := by
    rw [hu.sin_hyperAngle 0]; rfl
  have hsin1 : Real.sin (hyperAngle ε η u 1) = Real.sqrt (hyperGramDet ε η u) / (s2 * s0) := by
    rw [hu.sin_hyperAngle 1]; rfl
  have hsin_pos : 0 < Real.sin (hyperAngle ε η u 0 + hyperAngle ε η u 1) := by
    rw [Real.sin_add, hsin0, hcos1, hcos0, hsin1,
      show Real.sqrt (hyperGramDet ε η u) / (s1 * s2) * ((c2 * c0 - c1) / (s2 * s0)) +
          (c1 * c2 - c0) / (s1 * s2) * (Real.sqrt (hyperGramDet ε η u) / (s2 * s0)) =
        Real.sqrt (hyperGramDet ε η u) * (c2 - 1) * (c0 + c1) / (s2 ^ 2 * s0 * s1) by
        field_simp; ring]
    have : 0 < c2 - 1 := by linarith
    positivity
  have hsum_le_pi : hyperAngle ε η u 0 + hyperAngle ε η u 1 ≤ Real.pi := by
    by_contra! hgt
    have hsub := Real.sin_nonneg_of_nonneg_of_le_pi
      (x := hyperAngle ε η u 0 + hyperAngle ε η u 1 - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hsub; linarith
  have hcos_pos : 0 < Real.cos (hyperAngle ε η u 0 + hyperAngle ε η u 1) +
      Real.cos (hyperAngle ε η u 2) := by
    have hcos_eq : Real.cos (hyperAngle ε η u 0 + hyperAngle ε η u 1) +
        Real.cos (hyperAngle ε η u 2) = (c2 - 1) * hyperGramDet ε η u / (s2 ^ 2 * s0 * s1) := by
      rw [Real.cos_add, hcos0, hcos1, hcos2, hsin0, hsin1]
      field_simp
      rw [Real.sq_sqrt hG.le, Real.sq_sqrt hd2.le, hyperGramDet_def]
      change (c1 * c2 - c0) * (c2 * c0 - c1) - (1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) +
          (c2 ^ 2 - 1) * (c1 * c0 - c2) =
        (c2 - 1) * (1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2)
      ring
    rw [hcos_eq]
    have hc2_sub : 0 < c2 - 1 := by linarith
    positivity
  have hlt : hyperAngle ε η u 0 + hyperAngle ε η u 1 < Real.pi - hyperAngle ε η u 2 := by
    by_contra! hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, hsum_le_pi⟩ hle
    rw [Real.cos_pi_sub] at hanti; linarith
  rw [hyperArea_def, Fin.sum_univ_three]; linarith

/-- The parameter domain `{u | HyperParamValid ε u}` is open in `Fin 3 → ℝ`. -/
lemma isOpen_hyperParamValid (ε : Fin 3 → ℝ) :
    IsOpen {u : Fin 3 → ℝ | HyperParamValid ε u} := by
  rw [show {u : Fin 3 → ℝ | HyperParamValid ε u} =
      ⋂ i : Fin 3, {u : Fin 3 → ℝ | ε i = 1 → u i < 0} by ext u; simp [HyperParamValid]]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  by_cases hi : ε i = 1
  · simp only [hi, forall_const]; exact isOpen_lt (continuous_apply i) continuous_const
  · rw [show {u : Fin 3 → ℝ | ε i = 1 → u i < 0} = Set.univ by ext u; simp [hi]]; exact isOpen_univ

private lemma contDiffOn_hyperVertexCosh (ε : Fin 3 → ℝ) (i : Fin 3) {n : WithTop ℕ∞}
    (hε : ε i = 0 ∨ ε i = 1) :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperVertexCosh (ε i) (u i))
      {u | HyperParamValid ε u} := by
  intro u hu
  have hcoord : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ v i) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt
  have hexp2 : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ ε i * Real.exp (2 * v i)) u :=
    contDiffAt_const.mul ((contDiffAt_const.mul hcoord).exp)
  exact ((contDiffAt_const.add hexp2).div (contDiffAt_const.sub hexp2)
    (one_sub_mul_exp_two_pos hε (hu i)).ne').contDiffWithinAt

private lemma contDiffOn_hyperVertexSinh (ε : Fin 3 → ℝ) (i : Fin 3) {n : WithTop ℕ∞}
    (hε : ε i = 0 ∨ ε i = 1) :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperVertexSinh (ε i) (u i))
      {u | HyperParamValid ε u} := by
  intro u hu
  have hcoord : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ v i) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt
  have hexp2 : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ ε i * Real.exp (2 * v i)) u :=
    contDiffAt_const.mul ((contDiffAt_const.mul hcoord).exp)
  exact ((contDiffAt_const.mul hcoord.exp).div (contDiffAt_const.sub hexp2)
    (one_sub_mul_exp_two_pos hε (hu i)).ne').contDiffWithinAt

private lemma contDiffOn_hyperCoshEdgeLen {ε η : Fin 3 → ℝ} {n : WithTop ℕ∞}
    (hε : ∀ i, ε i = 0 ∨ ε i = 1) (k : Fin 3) :
    ContDiffOn ℝ n (fun u ↦ hyperCoshEdgeLen ε η u k) {u | HyperParamValid ε u} := by
  simp only [hyperCoshEdgeLen_def]
  exact ((contDiffOn_hyperVertexCosh ε (triNext k) (hε _)).mul
      (contDiffOn_hyperVertexCosh ε (triPrev k) (hε _))).add
    ((contDiffOn_const.mul (contDiffOn_hyperVertexSinh ε (triNext k) (hε _))).mul
      (contDiffOn_hyperVertexSinh ε (triPrev k) (hε _)))

private lemma contDiffOn_hyperGramDet {ε η : Fin 3 → ℝ} {n : WithTop ℕ∞}
    (hε : ∀ i, ε i = 0 ∨ ε i = 1) :
    ContDiffOn ℝ n (fun u ↦ hyperGramDet ε η u) {u | HyperParamValid ε u} := by
  simp only [hyperGramDet_def]
  have hc0 := contDiffOn_hyperCoshEdgeLen (η := η) (n := n) hε 0
  have hc1 := contDiffOn_hyperCoshEdgeLen (η := η) (n := n) hε 1
  have hc2 := contDiffOn_hyperCoshEdgeLen (η := η) (n := n) hε 2
  exact ((((contDiffOn_const.add (((contDiffOn_const.mul hc0).mul hc1).mul hc2)).sub
    (hc0.pow 2)).sub (hc1.pow 2)).sub (hc2.pow 2))

/-- Under valid vertex weights `∀ i, ε i = 0 ∨ ε i = 1`, the set `{u | IsHyperTriAdmissible ε η u}`
is open in `Fin 3 → ℝ`. -/
theorem isOpen_hyperTriAdmissible {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 0 ∨ ε i = 1)
    (η : Fin 3 → ℝ) :
    IsOpen {u : Fin 3 → ℝ | IsHyperTriAdmissible ε η u} := by
  have hopen_param := isOpen_hyperParamValid ε
  rw [isOpen_iff_mem_nhds]; intro u hu
  have hc_mem : ∀ k : Fin 3, {v | 1 < hyperCoshEdgeLen ε η v k} ∈ nhds u := fun k ↦
    ((contDiffOn_hyperCoshEdgeLen (η := η) (n := 1) hε k).continuousOn.continuousAt
      (hopen_param.mem_nhds hu.1)).eventually (isOpen_Ioi.mem_nhds (hu.2.1 k))
  have hG_mem : {v | 0 < hyperGramDet ε η v} ∈ nhds u :=
    ((contDiffOn_hyperGramDet (η := η) (n := 1) hε).continuousOn.continuousAt
      (hopen_param.mem_nhds hu.1)).eventually (isOpen_Ioi.mem_nhds hu.hyperGramDet_pos)
  filter_upwards [hopen_param.mem_nhds hu.1, hc_mem 0, hc_mem 1, hc_mem 2, hG_mem] with
    v hv_param hc0 hc1 hc2 hvG
  exact isHyperTriAdmissible_iff_hyperGramDet_pos.mpr
    ⟨hv_param, fun k ↦ by fin_cases k <;> assumption, hvG⟩

/-! ### Single-triangle hyperbolic Jacobian, Fréchet derivatives, and $C^1$ regularity -/

/-- Numerator of the symmetric hyperbolic edge derivative weight on edge `k` opposite vertex `k`
(connecting `i = triNext k` and `j = triPrev k`):
$C_k S_i^2 S_j^2 (\varepsilon_i \varepsilon_j - \eta_k^2)
+ C_i S_i S_j^2 S_k (\varepsilon_j \eta_j + \eta_k \eta_i)
+ C_j S_i^2 S_j S_k (\varepsilon_i \eta_i + \eta_k \eta_j)$. -/
noncomputable def hyperEdgeWeightNum (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  let i := triNext k; let j := triPrev k
  let Ci := hyperVertexCosh (ε i) (u i); let Cj := hyperVertexCosh (ε j) (u j)
  let Ck := hyperVertexCosh (ε k) (u k); let Si := hyperVertexSinh (ε i) (u i)
  let Sj := hyperVertexSinh (ε j) (u j); let Sk := hyperVertexSinh (ε k) (u k)
  Ck * Si ^ 2 * Sj ^ 2 * (ε i * ε j - η k ^ 2) +
    Ci * Si * Sj ^ 2 * Sk * (ε j * η j + η k * η i) +
    Cj * Si ^ 2 * Sj * Sk * (ε i * η i + η k * η j)

lemma hyperEdgeWeightNum_def (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    hyperEdgeWeightNum ε η u k =
      let i := triNext k; let j := triPrev k
      hyperVertexCosh (ε k) (u k) * hyperVertexSinh (ε i) (u i) ^ 2 *
          hyperVertexSinh (ε j) (u j) ^ 2 * (ε i * ε j - η k ^ 2) +
        hyperVertexCosh (ε i) (u i) * hyperVertexSinh (ε i) (u i) *
          hyperVertexSinh (ε j) (u j) ^ 2 * hyperVertexSinh (ε k) (u k) *
          (ε j * η j + η k * η i) +
        hyperVertexCosh (ε j) (u j) * hyperVertexSinh (ε i) (u i) ^ 2 *
          hyperVertexSinh (ε j) (u j) * hyperVertexSinh (ε k) (u k) *
          (ε i * η i + η k * η j) := rfl

@[simp, grind =] lemma hyperEdgeWeightNum_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (k : Fin 3) :
    hyperEdgeWeightNum (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = hyperEdgeWeightNum ε η u (σ k) := by
  simp only [hyperEdgeWeightNum_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring

/-- Symmetric hyperbolic edge weight $w_k^H = \frac{N_k^H}{(\cosh^2 l_k - 1)\sqrt{G}}$ on edge `k`
opposite vertex `k`. -/
noncomputable def hyperEdgeWeight (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  hyperEdgeWeightNum ε η u k /
    ((hyperCoshEdgeLen ε η u k ^ 2 - 1) * Real.sqrt (hyperGramDet ε η u))

lemma hyperEdgeWeight_def (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    hyperEdgeWeight ε η u k =
      hyperEdgeWeightNum ε η u k /
        ((hyperCoshEdgeLen ε η u k ^ 2 - 1) * Real.sqrt (hyperGramDet ε η u)) := rfl

@[simp, grind =] lemma hyperEdgeWeight_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (k : Fin 3) :
    hyperEdgeWeight (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = hyperEdgeWeight ε η u (σ k) := by
  simp only [hyperEdgeWeight_def, hyperEdgeWeightNum_perm, hyperCoshEdgeLen_perm,
    hyperGramDet_perm]

/-- Explicit $3 \times 3$ negative angle-variation Jacobian matrix
$M_{ij} = -\frac{\partial \theta_i}{\partial u_j}$ of a hyperbolic discrete conformal triangle:
diagonal entries $c_{\mathrm{next}} w_{\mathrm{next}} + c_{\mathrm{prev}} w_{\mathrm{prev}}$ and
off-diagonal entries $-w_{\mathrm{other}(i, j)}$. -/
noncomputable def hyperTriJacobian (ε η u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then
      hyperCoshEdgeLen ε η u (triNext i) * hyperEdgeWeight ε η u (triNext i) +
        hyperCoshEdgeLen ε η u (triPrev i) * hyperEdgeWeight ε η u (triPrev i)
    else -hyperEdgeWeight ε η u (triOther i j)

lemma hyperTriJacobian_def (ε η u : Fin 3 → ℝ) :
    hyperTriJacobian ε η u = Matrix.of fun i j ↦ if i = j then
        hyperCoshEdgeLen ε η u (triNext i) * hyperEdgeWeight ε η u (triNext i) +
          hyperCoshEdgeLen ε η u (triPrev i) * hyperEdgeWeight ε η u (triPrev i)
      else -hyperEdgeWeight ε η u (triOther i j) := rfl

lemma hyperTriJacobian_apply (ε η u : Fin 3 → ℝ) (i j : Fin 3) :
    hyperTriJacobian ε η u i j = if i = j then
        hyperCoshEdgeLen ε η u (triNext i) * hyperEdgeWeight ε η u (triNext i) +
          hyperCoshEdgeLen ε η u (triPrev i) * hyperEdgeWeight ε η u (triPrev i)
      else -hyperEdgeWeight ε η u (triOther i j) := rfl

@[simp, grind =] lemma hyperTriJacobian_diag (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperTriJacobian ε η u i i =
      hyperCoshEdgeLen ε η u (triNext i) * hyperEdgeWeight ε η u (triNext i) +
        hyperCoshEdgeLen ε η u (triPrev i) * hyperEdgeWeight ε η u (triPrev i) := by
  simp [hyperTriJacobian_apply]

lemma hyperTriJacobian_offDiag (ε η u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    hyperTriJacobian ε η u i j = -hyperEdgeWeight ε η u (triOther i j) := by
  simp [hyperTriJacobian_apply, hij]

/-- The single-triangle hyperbolic Jacobian matrix `hyperTriJacobian ε η u` is symmetric. -/
theorem hyperTriJacobian_isSymm (ε η u : Fin 3 → ℝ) : (hyperTriJacobian ε η u).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, hyperTriJacobian_apply, hyperTriJacobian_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, triOther_comm]

@[simp, grind =] lemma hyperTriJacobian_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (i j : Fin 3) :
    hyperTriJacobian (ε ∘ σ) (η ∘ σ) (u ∘ σ) i j = hyperTriJacobian ε η u (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij; simp only [hyperTriJacobian_diag, hyperCoshEdgeLen_perm, hyperEdgeWeight_perm]
    rcases unordered_triNext_triPrev_perm σ i with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [hn, hp]
    · rw [hn, hp]; ring
  · rw [hyperTriJacobian_offDiag _ _ _ hij, hyperTriJacobian_offDiag _ _ _ (σ.injective.ne hij),
      hyperEdgeWeight_perm, triOther_perm σ hij]

/-- Glickenstein–Thomas row-sum identity: the $i$-th row sum of `hyperTriJacobian` equals
$(c_{\mathrm{next}} - 1) w_{\mathrm{next}} + (c_{\mathrm{prev}} - 1) w_{\mathrm{prev}}$. -/
lemma hyperTriJacobian_rowSum_eq (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j : Fin 3, hyperTriJacobian ε η u i j =
      (hyperCoshEdgeLen ε η u (triNext i) - 1) * hyperEdgeWeight ε η u (triNext i) +
        (hyperCoshEdgeLen ε η u (triPrev i) - 1) * hyperEdgeWeight ε η u (triPrev i) := by
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      hyperTriJacobian_apply, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one,
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
      triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
  · change _ + -hyperEdgeWeight ε η u 2 + -hyperEdgeWeight ε η u 1 = _; ring
  · change -hyperEdgeWeight ε η u 2 + _ + -hyperEdgeWeight ε η u 0 = _; ring
  · change -hyperEdgeWeight ε η u 1 + -hyperEdgeWeight ε η u 0 + _ = _; ring

lemma hyperTriJacobian_colSum_eq (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j : Fin 3, hyperTriJacobian ε η u j i = ∑ j : Fin 3, hyperTriJacobian ε η u i j :=
  Finset.sum_congr rfl fun j _ ↦ (hyperTriJacobian_isSymm ε η u).apply i j

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `hyperTriJacobian` on the admissible
open region `{u | IsHyperTriAdmissible ε η u}` under `∀ i, ε i = 0 ∨ ε i = 1`. -/
theorem contDiffOn_hyperTriJacobian {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 0 ∨ ε i = 1)
    (η : Fin 3 → ℝ) :
    ContDiffOn ℝ 1 (fun u ↦ hyperTriJacobian ε η u) {u | IsHyperTriAdmissible ε η u} := by
  have hsub : {u | IsHyperTriAdmissible ε η u} ⊆ {u | HyperParamValid ε u} := fun _ hu ↦ hu.1
  have hweight : ∀ k : Fin 3,
      ContDiffOn ℝ 1 (fun u ↦ hyperEdgeWeight ε η u k) {u | IsHyperTriAdmissible ε η u} := by
    intro k; set i := triNext k; set j := triPrev k
    have hCi := (contDiffOn_hyperVertexCosh ε i (n := 1) (hε i)).mono hsub
    have hCj := (contDiffOn_hyperVertexCosh ε j (n := 1) (hε j)).mono hsub
    have hCk := (contDiffOn_hyperVertexCosh ε k (n := 1) (hε k)).mono hsub
    have hSi := (contDiffOn_hyperVertexSinh ε i (n := 1) (hε i)).mono hsub
    have hSj := (contDiffOn_hyperVertexSinh ε j (n := 1) (hε j)).mono hsub
    have hSk := (contDiffOn_hyperVertexSinh ε k (n := 1) (hε k)).mono hsub
    have hnum : ContDiffOn ℝ 1 (fun u ↦ hyperEdgeWeightNum ε η u k)
        {u | IsHyperTriAdmissible ε η u} := by
      simp only [hyperEdgeWeightNum_def]
      exact ((((hCk.mul (hSi.pow 2)).mul (hSj.pow 2)).mul contDiffOn_const).add
        ((((hCi.mul hSi).mul (hSj.pow 2)).mul hSk).mul contDiffOn_const)).add
        ((((hCj.mul (hSi.pow 2)).mul hSj).mul hSk).mul contDiffOn_const)
    have hck := (contDiffOn_hyperCoshEdgeLen (η := η) (n := 1) hε k).mono hsub
    have hsqrtG := ContDiffOn.sqrt ((contDiffOn_hyperGramDet (η := η) (n := 1) hε).mono hsub)
      fun _ hu ↦ hu.hyperGramDet_pos.ne'
    exact hnum.div (((hck.pow 2).sub (contDiffOn_const (c := (1 : ℝ)))).mul hsqrtG) fun u hu ↦
      mul_ne_zero (by nlinarith [hu.2.1 k]) (Real.sqrt_pos.mpr hu.hyperGramDet_pos).ne'
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  simp only [hyperTriJacobian_apply]; split_ifs with hij
  · exact (((contDiffOn_hyperCoshEdgeLen (η := η) (n := 1) hε (triNext i)).mono hsub).mul
        (hweight (triNext i))).add
      (((contDiffOn_hyperCoshEdgeLen (η := η) (n := 1) hε (triPrev i)).mono hsub).mul
        (hweight (triPrev i)))
  · exact (hweight (triOther i j)).neg

private lemma hasFDerivAt_hyperVertexCosh {ε : Fin 3 → ℝ} {u : Fin 3 → ℝ} (i : Fin 3)
    (hε : ε i = 0 ∨ ε i = 1) (hd : 1 - ε i * Real.exp (2 * u i) ≠ 0) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ hyperVertexCosh (ε i) (v i))
      ((ε i * hyperVertexSinh (ε i) (u i) ^ 2) • ContinuousLinearMap.proj (R := ℝ) i) u := by
  convert (hasDerivAt_hyperVertexCosh hε hd).comp_hasFDerivAt u
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt using 1
  ext h; simp

private lemma hasFDerivAt_hyperVertexSinh {ε : Fin 3 → ℝ} {u : Fin 3 → ℝ} (i : Fin 3)
    (hd : 1 - ε i * Real.exp (2 * u i) ≠ 0) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ hyperVertexSinh (ε i) (v i))
      ((hyperVertexSinh (ε i) (u i) * hyperVertexCosh (ε i) (u i)) •
        ContinuousLinearMap.proj (R := ℝ) i) u := by
  convert (hasDerivAt_hyperVertexSinh hd).comp_hasFDerivAt u
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt using 1
  ext h; simp

private lemma coshEdge_deriv_eq_sub {εi ηk Ci Cj Si Sj : ℝ} (hi : Ci ^ 2 - εi * Si ^ 2 = 1) :
    Si * (εi * Si * Cj + ηk * Ci * Sj) = (Ci * Cj + ηk * Si * Sj) * Ci - Cj := by
  linear_combination -Cj * hi

private lemma hasFDerivAt_hyperCoshEdgeLen {ε : Fin 3 → ℝ} (η : Fin 3 → ℝ) {u : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 0 ∨ ε i = 1) (hu : HyperParamValid ε u) (k : Fin 3) :
    let i := triNext k; let j := triPrev k; let ck := hyperCoshEdgeLen ε η u k
    let Ci := hyperVertexCosh (ε i) (u i); let Cj := hyperVertexCosh (ε j) (u j)
    HasFDerivAt (fun v ↦ hyperCoshEdgeLen ε η v k)
      ((ck * Ci - Cj) • ContinuousLinearMap.proj (R := ℝ) i +
        (ck * Cj - Ci) • ContinuousLinearMap.proj (R := ℝ) j) u := by
  intro i j ck Ci Cj
  have hdi := (one_sub_mul_exp_two_pos (hε i) (hu i)).ne'
  have hdj := (one_sub_mul_exp_two_pos (hε j) (hu j)).ne'
  have hsum := ((hasFDerivAt_hyperVertexCosh i (hε i) hdi).mul
      (hasFDerivAt_hyperVertexCosh j (hε j) hdj)).add
    (((hasFDerivAt_hyperVertexSinh i hdi).const_mul (η k)).mul
      (hasFDerivAt_hyperVertexSinh j hdj))
  change HasFDerivAt (fun v ↦ hyperCoshEdgeLen ε η v k) _ u at hsum
  convert hsum using 1; ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hid_i := coshEdge_deriv_eq_sub (ηk := η k) (Cj := Cj) (Sj := hyperVertexSinh (ε j) (u j))
    (hyperVertexCosh_sq_sub_mul_sinh_sq (hε i) hdi)
  have hid_j := coshEdge_deriv_eq_sub (ηk := η k) (Cj := Ci) (Sj := hyperVertexSinh (ε i) (u i))
    (hyperVertexCosh_sq_sub_mul_sinh_sq (hε j) hdj)
  have hck : ck = Ci * Cj + η k * hyperVertexSinh (ε i) (u i) * hyperVertexSinh (ε j) (u j) := rfl
  rw [show Cj * Ci + η k * hyperVertexSinh (ε j) (u j) * hyperVertexSinh (ε i) (u i) = ck by
    rw [hck]; ring] at hid_j
  rw [← hck] at hid_i
  linear_combination -(h i) * hid_i - (h j) * hid_j

private lemma hyperEdgeWeightNum_two_eq_cosLaw {ε η u : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 0 ∨ ε i = 1) (hu : HyperParamValid ε u) :
    let c := hyperCoshEdgeLen ε η u; let C := fun a ↦ hyperVertexCosh (ε a) (u a)
    hyperEdgeWeightNum ε η u 2 =
      C 0 * (c 2 * c 0 - c 1) + C 1 * (c 2 * c 1 - c 0) + C 2 * (1 - c 2 ^ 2) := by
  dsimp only
  have h0 := hyperVertexCosh_sq_sub_mul_sinh_sq (hε 0) (one_sub_mul_exp_two_pos (hε 0) (hu 0)).ne'
  have h1 := hyperVertexCosh_sq_sub_mul_sinh_sq (hε 1) (one_sub_mul_exp_two_pos (hε 1) (hu 1)).ne'
  rw [hyperEdgeWeightNum_def, hyperCoshEdgeLen_def, hyperCoshEdgeLen_def, hyperCoshEdgeLen_def]
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
  set C0 := hyperVertexCosh (ε 0) (u 0); set C1 := hyperVertexCosh (ε 1) (u 1)
  set C2 := hyperVertexCosh (ε 2) (u 2); set S0 := hyperVertexSinh (ε 0) (u 0)
  set S1 := hyperVertexSinh (ε 1) (u 1); set S2 := hyperVertexSinh (ε 2) (u 2)
  linear_combination -(C2 * (C1 ^ 2 - 1) + η 0 * C1 * S1 * S2) * h0 -
    (C2 * ε 0 * S0 ^ 2 + η 1 * C0 * S0 * S2) * h1

/-- Hyperbolic law-of-cosines identity for `hyperEdgeWeightNum`. -/
lemma hyperEdgeWeightNum_eq_cosLaw {ε η u : Fin 3 → ℝ}
    (hε : ∀ i, ε i = 0 ∨ ε i = 1) (hu : HyperParamValid ε u) (k : Fin 3) :
    let i := triNext k; let j := triPrev k
    let c := hyperCoshEdgeLen ε η u; let C := fun a ↦ hyperVertexCosh (ε a) (u a)
    hyperEdgeWeightNum ε η u k =
      C i * (c k * c i - c j) + C j * (c k * c j - c i) + C k * (1 - c k ^ 2) := by
  let σ : Equiv.Perm (Fin 3) := match k with
    | 0 => Equiv.swap 0 2 * Equiv.swap 0 1 | 1 => Equiv.swap 0 1 * Equiv.swap 0 2 | 2 => 1
  have h := hyperEdgeWeightNum_two_eq_cosLaw (ε := ε ∘ σ) (η := η ∘ σ) (u := u ∘ σ)
    (fun a ↦ hε (σ a)) ((hyperParamValid_perm σ).mpr hu)
  simp only [hyperEdgeWeightNum_perm, hyperCoshEdgeLen_perm, Function.comp_apply] at h
  fin_cases k
  · simpa [show σ 0 = 1 by decide, show σ 1 = 2 by decide, show σ 2 = 0 by decide] using h
  · simpa [show σ 0 = 2 by decide, show σ 1 = 0 by decide, show σ 2 = 1 by decide] using h
  · simpa [σ, Fin.reduceFinMk] using h

/-- Linear functional $h \mapsto -((L_{\triangle}^H u)_i \cdot h)$ giving the Fréchet derivative
of `hyperAngle ε η · i` at `u`. -/
noncomputable def hyperAngleFDeriv (ε η u : Fin 3 → ℝ) (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  -∑ j : Fin 3, hyperTriJacobian ε η u i j • ContinuousLinearMap.proj (R := ℝ) j

@[simp, grind =] lemma hyperAngleFDeriv_apply (ε η u h : Fin 3 → ℝ) (i : Fin 3) :
    hyperAngleFDeriv ε η u i h = -dotProduct (hyperTriJacobian ε η u i) h := by
  simp [hyperAngleFDeriv, dotProduct]

/-- Fréchet derivative of `u ↦ hyperAngle ε η u i` at any admissible conformal factor `u` under
valid vertex weights `∀ a, ε a = 0 ∨ ε a = 1`: for every perturbation `h : Fin 3 → ℝ`,
$(D\theta_i(u))(h) = -(L_{\triangle}^H(u)_i \cdot h)$. -/
theorem hasFDerivAt_hyperAngle {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    {η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    HasFDerivAt (fun v ↦ hyperAngle ε η v i) (hyperAngleFDeriv ε η u i) u := by
  suffices h0 : ∀ {ε' η' u' : Fin 3 → ℝ}, (∀ a, ε' a = 0 ∨ ε' a = 1) →
      IsHyperTriAdmissible ε' η' u' →
      HasFDerivAt (fun v ↦ hyperAngle ε' η' v 0) (hyperAngleFDeriv ε' η' u' 0) u' by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
    let Lσ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (R := ℝ) (σ a)
    have hcomp := (h0 (ε' := ε ∘ σ) (η' := η ∘ σ) (u' := u ∘ σ)
      (fun a ↦ hε (σ a)) ((isHyperTriAdmissible_perm σ).mpr hu)).comp u Lσ.hasFDerivAt
    have hfun : ((fun v ↦ hyperAngle (ε ∘ σ) (η ∘ σ) v 0) ∘ Lσ) =
        (fun v ↦ hyperAngle ε η v i) := by
      ext v; change hyperAngle (ε ∘ σ) (η ∘ σ) (v ∘ σ) 0 = _; rw [hyperAngle_perm, hσ0]
    rw [hfun] at hcomp; convert hcomp using 1; ext h
    simp only [hyperAngleFDeriv_apply, ContinuousLinearMap.comp_apply, dotProduct]
    have hLh : ∀ a, Lσ h a = h (σ a) := fun _ ↦ rfl
    simp_rw [hyperTriJacobian_perm, hσ0, hLh]; rw [neg_inj]
    exact (Equiv.sum_comp σ fun j ↦ hyperTriJacobian ε η u i j * h j).symm
  intro ε' η' u' hε' hu'
  have hc0 := hu'.2.1 0; have hc1 := hu'.2.1 1; have hc2 := hu'.2.1 2
  set c0 := hyperCoshEdgeLen ε' η' u' 0; set c1 := hyperCoshEdgeLen ε' η' u' 1
  set c2 := hyperCoshEdgeLen ε' η' u' 2
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith
  have hG := hu'.hyperGramDet_pos
  have hsqrtG : 0 < Real.sqrt (hyperGramDet ε' η' u') := Real.sqrt_pos.mpr hG
  have hdc0 := hasFDerivAt_hyperCoshEdgeLen η' hε' hu'.1 0
  have hdc1 := hasFDerivAt_hyperCoshEdgeLen η' hε' hu'.1 1
  have hdc2 := hasFDerivAt_hyperCoshEdgeLen η' hε' hu'.1 2
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun a ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
  have hds1 : HasFDerivAt (fun v ↦ Real.sqrt (hyperCoshEdgeLen ε' η' v 1 ^ 2 - 1))
      ((c1 / Real.sqrt (c1 ^ 2 - 1)) •
        ((c1 * hyperVertexCosh (ε' 2) (u' 2) - hyperVertexCosh (ε' 0) (u' 0)) • proj 2 +
        (c1 * hyperVertexCosh (ε' 0) (u' 0) - hyperVertexCosh (ε' 2) (u' 2)) • proj 0)) u' := by
    refine ((Real.hasDerivAt_sqrt hd1.ne').comp_hasFDerivAt u'
      ((hdc1.pow 2).fun_sub (hasFDerivAt_const (1 : ℝ) u'))).congr_fderiv ?_
    ext h; simp only [proj, smul_apply, add_apply, sub_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, triNext_one, triPrev_one]; field_simp; ring
  have hds2 : HasFDerivAt (fun v ↦ Real.sqrt (hyperCoshEdgeLen ε' η' v 2 ^ 2 - 1))
      ((c2 / Real.sqrt (c2 ^ 2 - 1)) •
        ((c2 * hyperVertexCosh (ε' 0) (u' 0) - hyperVertexCosh (ε' 1) (u' 1)) • proj 0 +
        (c2 * hyperVertexCosh (ε' 1) (u' 1) - hyperVertexCosh (ε' 0) (u' 0)) • proj 1)) u' := by
    refine ((Real.hasDerivAt_sqrt hd2.ne').comp_hasFDerivAt u'
      ((hdc2.pow 2).fun_sub (hasFDerivAt_const (1 : ℝ) u'))).congr_fderiv ?_
    ext h; simp only [proj, smul_apply, add_apply, sub_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, triNext_two, triPrev_two]; field_simp; ring
  set s1 := Real.sqrt (c1 ^ 2 - 1); set s2 := Real.sqrt (c2 ^ 2 - 1)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hd1; have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hd2
  have hd_cos := (((hdc1.fun_mul hdc2).fun_sub hdc0).fun_mul
    ((hasDerivAt_inv (mul_ne_zero hs1_pos.ne' hs2_pos.ne')).comp_hasFDerivAt u'
      (hds1.fun_mul hds2))).congr_of_eventuallyEq (by
    filter_upwards [(isOpen_hyperTriAdmissible hε' η').mem_nhds hu'] with v hv
    simpa [div_eq_mul_inv] using hv.hyperCosAngle_eq_coshEdge 0)
  have habs := abs_lt.mp (hu'.abs_hyperCosAngle_lt_one 0)
  have harccos := (Real.hasDerivAt_arccos habs.1.ne' habs.2.ne).comp_hasFDerivAt u' hd_cos
  change HasFDerivAt (fun v ↦ hyperAngle ε' η' v 0) _ u' at harccos
  refine harccos.congr_fderiv ?_; ext h
  rw [hyperAngleFDeriv_apply, dotProduct, Fin.sum_univ_three]
  simp only [proj, smul_apply, sub_apply, add_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul,
    triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
  rw [hu'.one_sub_hyperCosAngle_sq 0, triNext_zero, triPrev_zero,
    Real.sqrt_div hG.le, Real.sqrt_mul hd1.le, hyperTriJacobian_diag,
    hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 2), triNext_zero, triPrev_zero,
    show triOther 0 1 = 2 from rfl, show triOther 0 2 = 1 from rfl,
    hyperEdgeWeight_def, hyperEdgeWeight_def,
    hyperEdgeWeightNum_eq_cosLaw hε' hu'.1 1, hyperEdgeWeightNum_eq_cosLaw hε' hu'.1 2,
    triNext_one, triPrev_one, triNext_two, triPrev_two]
  dsimp only
  set C0 := hyperVertexCosh (ε' 0) (u' 0); set C1 := hyperVertexCosh (ε' 1) (u' 1)
  set C2 := hyperVertexCosh (ε' 2) (u' 2); set sG := Real.sqrt (hyperGramDet ε' η' u')
  have hs1_ne : s1 ≠ 0 := hs1_pos.ne'; have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
  have hd1_ne : c1 ^ 2 - 1 ≠ 0 := hd1.ne'; have hd2_ne : c2 ^ 2 - 1 ≠ 0 := hd2.ne'
  have hsqrtG_ne : sG ≠ 0 := hsqrtG.ne'
  have hs1_sq : s1 ^ 2 = c1 ^ 2 - 1 := Real.sq_sqrt hd1.le
  have hs2_sq : s2 ^ 2 = c2 ^ 2 - 1 := Real.sq_sqrt hd2.le
  change -(1 / (sG / (s1 * s2))) *
      ((c1 * c2 - c0) * (-((s1 * s2) ^ 2)⁻¹ *
          (s1 * (c2 / s2 * ((c2 * C0 - C1) * h 0 + (c2 * C1 - C0) * h 1)) +
          s2 * (c1 / s1 * ((c1 * C2 - C0) * h 2 + (c1 * C0 - C2) * h 0)))) +
        (s1 * s2)⁻¹ * (c1 * ((c2 * C0 - C1) * h 0 + (c2 * C1 - C0) * h 1) +
          c2 * ((c1 * C2 - C0) * h 2 + (c1 * C0 - C2) * h 0) -
          ((c0 * C1 - C2) * h 1 + (c0 * C2 - C1) * h 2))) =
    -((c1 * ((C2 * (c1 * c2 - c0) + C0 * (c1 * c0 - c2) + C1 * (1 - c1 ^ 2)) /
          ((c1 ^ 2 - 1) * sG)) +
        c2 * ((C0 * (c2 * c0 - c1) + C1 * (c2 * c1 - c0) + C2 * (1 - c2 ^ 2)) /
          ((c2 ^ 2 - 1) * sG))) * h 0 +
      -((C0 * (c2 * c0 - c1) + C1 * (c2 * c1 - c0) + C2 * (1 - c2 ^ 2)) /
          ((c2 ^ 2 - 1) * sG)) * h 1 +
      -((C2 * (c1 * c2 - c0) + C0 * (c1 * c0 - c2) + C1 * (1 - c1 ^ 2)) /
          ((c1 ^ 2 - 1) * sG)) * h 2)
  field_simp; rw [hs1_sq, hs2_sq]; ring

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `hyperAngle ε η · i` on the open admissible
region `{u | IsHyperTriAdmissible ε η u}` under `∀ a, ε a = 0 ∨ ε a = 1`. -/
theorem contDiffOn_hyperAngle {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (η : Fin 3 → ℝ) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun u ↦ hyperAngle ε η u i) {u | IsHyperTriAdmissible ε η u} := by
  have hopen := isOpen_hyperTriAdmissible hε η
  have hsub : {u | IsHyperTriAdmissible ε η u} ⊆ {u | HyperParamValid ε u} := fun _ hu ↦ hu.1
  intro u hu
  have hc_at : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun v ↦ hyperCoshEdgeLen ε η v k) u := fun k ↦
    ((contDiffOn_hyperCoshEdgeLen (η := η) (n := 1) hε k).mono hsub).contDiffAt (hopen.mem_nhds hu)
  have h1 : 0 < hyperCoshEdgeLen ε η u (triNext i) ^ 2 - 1 := by nlinarith [hu.2.1 (triNext i)]
  have h2 : 0 < hyperCoshEdgeLen ε η u (triPrev i) ^ 2 - 1 := by nlinarith [hu.2.1 (triPrev i)]
  have hcos : ContDiffAt ℝ 1 (fun v ↦ hyperCosAngle ε η v i) u :=
    ((((hc_at (triNext i)).mul (hc_at (triPrev i))).sub (hc_at i)).div
      ((((hc_at (triNext i)).pow 2 |>.sub contDiffAt_const).sqrt h1.ne').mul
        (((hc_at (triPrev i)).pow 2 |>.sub contDiffAt_const).sqrt h2.ne')) (by positivity)
    ).congr_of_eventuallyEq (by
      filter_upwards [hopen.mem_nhds hu] with v hv; exact hv.hyperCosAngle_eq_coshEdge i)
  have habs := abs_lt.mp (hu.abs_hyperCosAngle_lt_one i)
  exact ((Real.contDiffAt_arccos habs.1.ne' habs.2.ne).comp u hcos).contDiffWithinAt

/-- Glickenstein–Thomas area variation formula: at every admissible `u`, `hyperArea ε η` has
Fréchet derivative $h \mapsto \sum_i (\sum_j (L_{\triangle}^H(u))_{ij}) h_i
= \sum_i \bigl((c_{\mathrm{next}} - 1) w_{\mathrm{next}}
+ (c_{\mathrm{prev}} - 1) w_{\mathrm{prev}}\bigr) h_i$. -/
theorem hasFDerivAt_hyperArea {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    {η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u) :
    HasFDerivAt (fun v ↦ hyperArea ε η v)
      (∑ i : Fin 3, (∑ j : Fin 3, hyperTriJacobian ε η u i j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
  have hsub := (hasFDerivAt_const Real.pi u).fun_sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasFDerivAt_hyperAngle hε hu i)
  change HasFDerivAt (fun v ↦ hyperArea ε η v) _ u at hsub
  refine hsub.congr_fderiv ?_; ext h
  simp only [zero_sub, neg_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hyperAngleFDeriv_apply,
    dotProduct, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hyperTriJacobian_colSum_eq]

/-- Glickenstein–Thomas area variation formula evaluated on a tangent vector `h : Fin 3 → ℝ`,
expressing $D\,\mathrm{Area}(u)(h)$ in terms of edge weights and $\cosh l_k - 1$. -/
lemma fderiv_hyperArea_apply {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    {η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun v ↦ hyperArea ε η v) u h =
      ∑ i : Fin 3,
        ((hyperCoshEdgeLen ε η u (triNext i) - 1) * hyperEdgeWeight ε η u (triNext i) +
          (hyperCoshEdgeLen ε η u (triPrev i) - 1) * hyperEdgeWeight ε η u (triPrev i)) * h i := by
  rw [(hasFDerivAt_hyperArea hε hu).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hyperTriJacobian_rowSum_eq]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: the standard hyperbolic vertex-scaling equilateral triangle
($\varepsilon \equiv 0$, $\eta \equiv 1$) satisfies `HyperTriStructCond`. -/
lemma hyperTriStructCond_equilateral_zero : HyperTriStructCond (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ Or.inl rfl, fun k ↦ ?_⟩; norm_num

/-- Positive witness: $u \equiv 0$ is hyperbolic-admissible for
$(\varepsilon \equiv 0, \eta \equiv 1)$, with $\cosh l_k = 2$ and Gram determinant $G = 5 > 0$. -/
lemma isHyperTriAdmissible_equilateral_zero :
    IsHyperTriAdmissible (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) := by
  rw [isHyperTriAdmissible_iff_hyperGramDet_pos]
  refine ⟨fun _ h ↦ absurd h (by norm_num), fun k ↦ ?_, ?_⟩
  · simp [hyperCoshEdgeLen_def]
  · simp [hyperGramDet_def, hyperCoshEdgeLen_def]; norm_num

/-- Negative witness: $\varepsilon \equiv 0$, $\eta \equiv 0$ violates `HyperTriStructCond`
(since $\varepsilon_i \varepsilon_j + \eta_k = 0 \not> 0$). -/
lemma not_hyperTriStructCond_zero_zero : ¬ HyperTriStructCond (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h; have := (h.2 0).2.2.1; norm_num at this

/-- Negative witness: $u \equiv 0$ violates `HyperParamValid` (hence `IsHyperTriAdmissible`)
when $\varepsilon \equiv 1$. -/
lemma not_isHyperTriAdmissible_one_zero :
    ¬ IsHyperTriAdmissible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro h; have := h.1 0 rfl; norm_num at this

end DiscreteConformal
