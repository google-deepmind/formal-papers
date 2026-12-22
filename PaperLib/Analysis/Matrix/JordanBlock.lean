module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Jordan Blocks, Block-Diagonal Jordan Resolvents, and Circle-Integral Annihilation

Upper-triangular $k \times k$ Jordan blocks $J_k(\lambda)$, explicit upper-triangular resolvents
$R_k(\lambda, \xi) = (\xi I_k - J_k(\lambda))^{-1}$, reindexed block-diagonal Jordan matrices
$J(\mu, s, e) \in M_m(\mathbb{C})$ and their explicit resolvents $R(\mu, s, e; \xi)$, and Cauchy
circle-integral annihilation of $(\xi - \rho)^{-1} (\xi I_m - J(\mu, s, e))^{-1}$ over positively
oriented circles $C(c, R)$ enclosing $\rho$ and the eigenvalues $\mu_b$ ($\rho \notin
\mathrm{range}(\mu)$).

## Main declarations

- **Jordan blocks, block-diagonal Jordan matrices, and resolvents**:
  `Matrix.jordanBlock`, `Matrix.jordanBlockResolvent`,
  `Matrix.sub_jordanBlock_mul_jordanBlockResolvent`,
  `Matrix.jordanBlockResolvent_mul_sub_jordanBlock`, `Matrix.inv_sub_jordanBlock`,
  `Matrix.jordanMatrix`, `Matrix.jordanMatrixResolvent`,
  `Matrix.sub_jordanMatrix_mul_jordanMatrixResolvent`,
  `Matrix.jordanMatrixResolvent_mul_sub_jordanMatrix`, `Matrix.inv_sub_jordanMatrix`,
  `Matrix.mul_jordanMatrixResolvent_mul_conjTranspose_apply`.
- **Contour integral annihilation**:
  `Matrix.circleIntegral_inv_sub_smul_jordanMatrix_resolvent_apply_eq_zero`,
  `Matrix.circleIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero`.
- **Explicit `2 × 2` witnesses**:
  `Matrix.inv_sub_jordanBlock_fin_two_apply_zero_one`,
  `Matrix.circleIntegral_inv_sub_smul_jordanBlock_fin_two_eq_zero`.

## References

* Daniel Kressner, Yuqi Liu, Jose E. Roman, Meiyue Shao, Nian Shao, *Linear convergence of
  iterative contour integral-based eigensolvers for nonlinear eigenvalue problems*,
  arXiv:2606.13357 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Metric Topology

namespace Matrix

/-! ### Jordan blocks, block-diagonal Jordan matrices, and their resolvents -/

section JordanBlocks

/-- The $k \times k$ upper-triangular Jordan block $J_k(\lambda)$ with eigenvalue $\lambda \in
\mathbb{C}$ on the diagonal and $1$ on the first superdiagonal. -/
def jordanBlock (lam : ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if i = j then lam else if i.val + 1 = j.val then 1 else 0

/-- Definitional unfolding of `jordanBlock`. -/
theorem jordanBlock_def (lam : ℂ) (k : ℕ) : jordanBlock lam k =
    Matrix.of fun i j ↦ if i = j then lam else if i.val + 1 = j.val then 1 else 0 := rfl

@[simp, grind =] theorem jordanBlock_apply (lam : ℂ) (k : ℕ) (i j : Fin k) :
    jordanBlock lam k i j = if i = j then lam else if i.val + 1 = j.val then 1 else 0 := rfl

/-- Diagonal entries of `jordanBlock lam k` equal `lam`. -/
theorem jordanBlock_apply_diag (lam : ℂ) (k : ℕ) (i : Fin k) :
    jordanBlock lam k i i = lam := by simp

/-- Superdiagonal entries of `jordanBlock lam k` equal `1`. -/
theorem jordanBlock_apply_superdiag (lam : ℂ) (k : ℕ) {i j : Fin k} (h : i.val + 1 = j.val) :
    jordanBlock lam k i j = 1 := by simp [show i ≠ j from fun heq ↦ by subst heq; omega, h]

/-- Entries of `jordanBlock lam k` outside the diagonal and superdiagonal vanish. -/
theorem jordanBlock_apply_of_ne (lam : ℂ) (k : ℕ) {i j : Fin k}
    (h1 : i ≠ j) (h2 : i.val + 1 ≠ j.val) : jordanBlock lam k i j = 0 := by simp [h1, h2]

@[simp] theorem jordanBlock_one (lam : ℂ) : jordanBlock lam 1 = Matrix.diagonal (fun _ ↦ lam) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- The explicit upper-triangular resolvent $(\xi I_k - J_k(\lambda))^{-1}$ of a $k \times k$
Jordan block, with $(i, j)$-entry $(\xi - \lambda)^{-(j - i + 1)}$ for $i \le j$ and $0$ for
$i > j$. -/
def jordanBlockResolvent (lam ξ : ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if i.val ≤ j.val then ((ξ - lam) ^ (j.val - i.val + 1))⁻¹ else 0

/-- Definitional unfolding of `jordanBlockResolvent`. -/
theorem jordanBlockResolvent_def (lam ξ : ℂ) (k : ℕ) : jordanBlockResolvent lam ξ k =
    Matrix.of fun i j ↦ if i.val ≤ j.val then ((ξ - lam) ^ (j.val - i.val + 1))⁻¹ else 0 := rfl

@[simp, grind =] theorem jordanBlockResolvent_apply (lam ξ : ℂ) (k : ℕ) (i j : Fin k) :
    jordanBlockResolvent lam ξ k i j =
      if i.val ≤ j.val then ((ξ - lam) ^ (j.val - i.val + 1))⁻¹ else 0 := rfl

/-- For $\xi \neq \lambda$, $(\xi I_k - J_k(\lambda)) \cdot R_k(\lambda, \xi) = I_k$. -/
theorem sub_jordanBlock_mul_jordanBlockResolvent {lam ξ : ℂ} (hξ : ξ ≠ lam) (k : ℕ) :
    (ξ • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock lam k) *
      jordanBlockResolvent lam ξ k = 1 := by
  have hsub : ξ - lam ≠ 0 := sub_ne_zero.mpr hξ
  ext i j; rw [Matrix.mul_apply]
  have hA (l : Fin k) : (ξ • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock lam k) i l =
      if i = l then ξ - lam else if i.val + 1 = l.val then -1 else 0 := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, jordanBlock_apply]; split_ifs <;> ring
  simp_rw [hA]
  by_cases hij : j.val < i.val
  · rw [Matrix.one_apply_ne (fun h ↦ by subst h; omega)]
    exact Finset.sum_eq_zero fun l _ ↦ by
      split_ifs with h1 h2
      · subst h1; simp [show ¬ i.val ≤ j.val by omega]
      · simp [show ¬ l.val ≤ j.val by omega]
      · simp
  · by_cases heq : i = j
    · subst heq; rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · simp [hsub]
      · intro l _ hli; simp only [hli.symm, ↓reduceIte]
        split_ifs with h2 <;> [simp [show ¬ l.val ≤ i.val by omega]; simp]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    · have hlt : i.val < j.val := lt_of_le_of_ne (Nat.not_lt.mp hij) (fun h ↦ heq (Fin.ext h))
      let i1 : Fin k := ⟨i.val + 1, by omega⟩
      have hi1_ne : i1 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this
      rw [Matrix.one_apply_ne heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi1_ne, Finset.mem_univ i1⟩),
        Finset.sum_eq_zero fun l hl ↦ by
          have hl1 := (Finset.mem_erase.mp hl).1
          have hl0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [hl0.symm, show i.val + 1 ≠ l.val from fun h ↦ hl1 (Fin.ext h.symm)], add_zero]
      simp only [↓reduceIte, hi1_ne.symm, jordanBlockResolvent_apply, le_of_lt hlt,
        Nat.succ_le_of_lt hlt, i1]
      rw [show j.val - i.val + 1 =
        (j.val - (i.val + 1) + 1) + 1 by omega, pow_succ', mul_inv, neg_one_mul]
      field_simp [hsub, pow_ne_zero (j.val - (i.val + 1) + 1) hsub]; ring

/-- For $\xi \neq \lambda$, $R_k(\lambda, \xi) \cdot (\xi I_k - J_k(\lambda)) = I_k$. -/
theorem jordanBlockResolvent_mul_sub_jordanBlock {lam ξ : ℂ} (hξ : ξ ≠ lam) (k : ℕ) :
    jordanBlockResolvent lam ξ k * (ξ • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock lam k) = 1 :=
  (mul_eq_one_comm).mp (sub_jordanBlock_mul_jordanBlockResolvent hξ k)

/-- For $\xi \neq \lambda$, $(\xi I_k - J_k(\lambda))^{-1} = R_k(\lambda, \xi)$. -/
theorem inv_sub_jordanBlock {lam ξ : ℂ} (hξ : ξ ≠ lam) (k : ℕ) :
    (ξ • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock lam k)⁻¹ = jordanBlockResolvent lam ξ k :=
  Matrix.inv_eq_right_inv (sub_jordanBlock_mul_jordanBlockResolvent hξ k)

/-- Block-diagonal Jordan matrix with $r$ blocks of sizes $s(b)$ and eigenvalues $\mu(b)$,
reindexed onto `Fin m` via $e : (\Sigma b : \mathrm{Fin}\, r,\, \mathrm{Fin}(s\, b)) \simeq
\mathrm{Fin}\, m$. -/
def jordanMatrix {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if h : (e.symm i).1 = (e.symm j).1 then
    jordanBlock (μ (e.symm i).1) (s (e.symm i).1) (e.symm i).2
      (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0

/-- Definitional unfolding of `jordanMatrix`. -/
theorem jordanMatrix_def {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) : jordanMatrix μ s e =
    Matrix.of fun i j ↦ if h : (e.symm i).1 = (e.symm j).1 then
      jordanBlock (μ (e.symm i).1) (s (e.symm i).1) (e.symm i).2
        (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0 := rfl

@[simp, grind =] theorem jordanMatrix_apply {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (i j : Fin m) :
    jordanMatrix μ s e i j = if h : (e.symm i).1 = (e.symm j).1 then
      jordanBlock (μ (e.symm i).1) (s (e.symm i).1) (e.symm i).2
        (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0 := rfl

/-- Diagonal-block entries of `jordanMatrix μ s e` in block coordinates equal the entries of the
corresponding `jordanBlock`. -/
theorem jordanMatrix_apply_equiv {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (b : Fin r) (p q : Fin (s b)) :
    jordanMatrix μ s e (e ⟨b, p⟩) (e ⟨b, q⟩) = jordanBlock (μ b) (s b) p q := by
  have hval (x : Fin (s b)) : (e.symm (e ⟨b, x⟩)).2.val = x.val :=
    congrArg (fun y : Σ b : Fin r, Fin (s b) ↦ y.2.val) (e.symm_apply_apply _)
  rw [jordanMatrix_apply]; split_ifs with h
  · simp only [jordanBlock_apply, Fin.ext_iff, Fin.val_cast, hval, e.symm_apply_apply]
  · simp [e.symm_apply_apply] at h

/-- Off-diagonal-block entries of `jordanMatrix μ s e` between distinct Jordan blocks vanish. -/
theorem jordanMatrix_apply_equiv_of_ne {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) {b₁ b₂ : Fin r} (h : b₁ ≠ b₂)
    (p : Fin (s b₁)) (q : Fin (s b₂)) : jordanMatrix μ s e (e ⟨b₁, p⟩) (e ⟨b₂, q⟩) = 0 := by
  simp [h]

/-- Explicit block-diagonal resolvent $(\xi I_m - J)^{-1}$ of `jordanMatrix μ s e`. -/
def jordanMatrixResolvent {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (ξ : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if h : (e.symm i).1 = (e.symm j).1 then
    jordanBlockResolvent (μ (e.symm i).1) ξ (s (e.symm i).1) (e.symm i).2
      (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0

/-- Definitional unfolding of `jordanMatrixResolvent`. -/
theorem jordanMatrixResolvent_def {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (ξ : ℂ) : jordanMatrixResolvent μ s e ξ =
    Matrix.of fun i j ↦ if h : (e.symm i).1 = (e.symm j).1 then
      jordanBlockResolvent (μ (e.symm i).1) ξ (s (e.symm i).1) (e.symm i).2
        (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0 := rfl

@[simp, grind =] theorem jordanMatrixResolvent_apply {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (ξ : ℂ) (i j : Fin m) :
    jordanMatrixResolvent μ s e ξ i j = if h : (e.symm i).1 = (e.symm j).1 then
      jordanBlockResolvent (μ (e.symm i).1) ξ (s (e.symm i).1) (e.symm i).2
        (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0 := rfl

/-- Diagonal-block entries of `jordanMatrixResolvent μ s e ξ` in block coordinates equal the
entries of the corresponding `jordanBlockResolvent`. -/
theorem jordanMatrixResolvent_apply_equiv {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (ξ : ℂ) (b : Fin r) (p q : Fin (s b)) :
    jordanMatrixResolvent μ s e ξ (e ⟨b, p⟩) (e ⟨b, q⟩) =
      jordanBlockResolvent (μ b) ξ (s b) p q := by
  have hval (x : Fin (s b)) : (e.symm (e ⟨b, x⟩)).2.val = x.val :=
    congrArg (fun y : Σ b : Fin r, Fin (s b) ↦ y.2.val) (e.symm_apply_apply _)
  rw [jordanMatrixResolvent_apply]; split_ifs with h
  · simp only [jordanBlockResolvent_apply, Fin.val_cast, hval, e.symm_apply_apply]
  · simp [e.symm_apply_apply] at h

/-- For $\xi \notin \mathrm{range}(\mu)$, $(\xi I_m - J) \cdot R(\xi) = I_m$. -/
theorem sub_jordanMatrix_mul_jordanMatrixResolvent {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) {ξ : ℂ} (hξ : ξ ∉ Set.range μ) :
    (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e) *
      jordanMatrixResolvent μ s e ξ = 1 := by
  ext i j; obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e.surjective i; obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e.surjective j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
  have hne_e : ∀ {b b' : Fin r} {p : Fin (s b)} {q : Fin (s b')},
      b ≠ b' → e ⟨b, p⟩ ≠ e ⟨b', q⟩ := fun h heq ↦ h (congrArg Sigma.fst (e.injective heq))
  by_cases hb : b₁ = b₂
  · subst hb; rw [Finset.sum_eq_single b₁]
    · have hblk := congrFun (congrFun
        (sub_jordanBlock_mul_jordanBlockResolvent (fun h ↦ hξ ⟨b₁, h.symm⟩) (s b₁)) p₁) p₂
      rw [Matrix.mul_apply] at hblk
      rw [show (1 : Matrix (Fin m) (Fin m) ℂ) (e ⟨b₁, p₁⟩) (e ⟨b₁, p₂⟩) =
        (1 : Matrix (Fin (s b₁)) (Fin (s b₁)) ℂ) p₁ p₂ by simp [Matrix.one_apply], ← hblk]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
          jordanMatrix_apply_equiv, jordanMatrixResolvent_apply_equiv]; simp [Matrix.one_apply]
    · exact fun b _ hbb ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (hne_e hbb.symm),
          jordanMatrix_apply_equiv_of_ne μ s e hbb.symm]; simp
    · exact fun hb₁ ↦ (hb₁ (Finset.mem_univ b₁)).elim
  · rw [Matrix.one_apply_ne (hne_e hb)]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases h1 : b₁ = b
    · subst h1; rw [jordanMatrixResolvent_apply]; simp [hb]
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (hne_e h1),
        jordanMatrix_apply_equiv_of_ne μ s e h1]; simp

/-- For $\xi \notin \mathrm{range}(\mu)$, $R(\xi) \cdot (\xi I_m - J) = I_m$. -/
theorem jordanMatrixResolvent_mul_sub_jordanMatrix {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) {ξ : ℂ} (hξ : ξ ∉ Set.range μ) :
    jordanMatrixResolvent μ s e ξ *
      (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e) = 1 :=
  (mul_eq_one_comm).mp (sub_jordanMatrix_mul_jordanMatrixResolvent μ s e hξ)

/-- For $\xi \notin \mathrm{range}(\mu)$, $(\xi I_m - J)^{-1} = R(\xi)$. -/
theorem inv_sub_jordanMatrix {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) {ξ : ℂ} (hξ : ξ ∉ Set.range μ) :
    (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹ =
      jordanMatrixResolvent μ s e ξ :=
  Matrix.inv_eq_right_inv (sub_jordanMatrix_mul_jordanMatrixResolvent μ s e hξ)

/-- Entrywise expansion of the Jordan-resolvent sandwich $U R(\mu, s, e; \xi) W^*$ over blocks. -/
theorem mul_jordanMatrixResolvent_mul_conjTranspose_apply {n r m : ℕ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    (U W : Matrix (Fin n) (Fin m) ℂ) (ξ : ℂ) (a c : Fin n) :
    (U * jordanMatrixResolvent μ s e ξ * Wᴴ) a c =
      ∑ b : Fin r, ∑ p : Fin (s b), ∑ q : Fin (s b),
        U a (e ⟨b, p⟩) * jordanBlockResolvent (μ b) ξ (s b) p q * star (W c (e ⟨b, q⟩)) := by
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun blk _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single blk
    (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
    (fun hblk ↦ (hblk (Finset.mem_univ blk)).elim)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [jordanMatrixResolvent_apply_equiv, Matrix.conjTranspose_apply]

end JordanBlocks

/-! ### Contour integral annihilation for Jordan resolvents -/

section ContourAnnihilation

private theorem sub_ne_zero_of_mem_ball_of_mem_sphere {c a ξ : ℂ} {R : ℝ}
    (ha : a ∈ ball c R) (hξ : ξ ∈ sphere c R) : ξ - a ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by subst h; exact (ne_of_lt (mem_ball.mp ha)) (mem_sphere.mp hξ)

private theorem circleIntegral_inv_sub_mul_inv_sub_pow_eq_zero {c ρ lam : ℂ} {R : ℝ}
    (hρ : ρ ∈ ball c R) (hlam : lam ∈ ball c R) (hne : ρ ≠ lam) (k : ℕ) :
    (∮ ξ in C(c, R), (ξ - ρ)⁻¹ * ((ξ - lam) ^ (k + 1))⁻¹) = 0 := by
  have hR := (pos_of_mem_ball hρ).le; have hρlam : ρ - lam ≠ 0 := sub_ne_zero.mpr hne
  have hρ_sp : ∀ ξ ∈ sphere c R, ξ - ρ ≠ 0 := fun _ ↦ sub_ne_zero_of_mem_ball_of_mem_sphere hρ
  have hlam_sp : ∀ ξ ∈ sphere c R, ξ - lam ≠ 0 := fun _ ↦ sub_ne_zero_of_mem_ball_of_mem_sphere hlam
  have hc_inv (a : ℂ) (ha : ∀ ξ ∈ sphere c R, ξ - a ≠ 0) (m : ℕ) :
      ContinuousOn (fun ξ : ℂ ↦ ((ξ - a) ^ m)⁻¹) (sphere c R) :=
    ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow m) fun ξ hξ ↦
      pow_ne_zero m (ha ξ hξ)
  have hc_inv1 (a : ℂ) (ha : ∀ ξ ∈ sphere c R, ξ - a ≠ 0) :
      ContinuousOn (fun ξ : ℂ ↦ (ξ - a)⁻¹) (sphere c R) := by simpa using hc_inv a ha 1
  induction k with
  | zero =>
    have heq : Set.EqOn (fun ξ ↦ (ξ - ρ)⁻¹ * ((ξ - lam) ^ (0 + 1))⁻¹)
        (fun ξ ↦ (ρ - lam)⁻¹ • ((ξ - ρ)⁻¹ - (ξ - lam)⁻¹)) (sphere c R) := fun ξ hξ ↦ by
      dsimp only; rw [zero_add, pow_one, smul_eq_mul]
      field_simp [hρ_sp ξ hξ, hlam_sp ξ hξ, hρlam]; ring
    rw [circleIntegral.integral_congr hR heq, circleIntegral.integral_smul,
      circleIntegral.integral_sub ((hc_inv1 ρ hρ_sp).circleIntegrable hR)
        ((hc_inv1 lam hlam_sp).circleIntegrable hR),
      circleIntegral.integral_sub_inv_of_mem_ball hρ,
      circleIntegral.integral_sub_inv_of_mem_ball hlam, sub_self, smul_zero]
  | succ k ih =>
    have heq : Set.EqOn (fun ξ ↦ (ξ - ρ)⁻¹ * ((ξ - lam) ^ (k + 1 + 1))⁻¹)
        (fun ξ ↦ (ρ - lam)⁻¹ •
          ((ξ - ρ)⁻¹ * ((ξ - lam) ^ (k + 1))⁻¹ - ((ξ - lam) ^ (k + 1 + 1))⁻¹)) (sphere c R) :=
      fun ξ hξ ↦ by
        dsimp only; rw [pow_succ', smul_eq_mul]
        field_simp [hρ_sp ξ hξ, hlam_sp ξ hξ, pow_ne_zero _ (hlam_sp ξ hξ), hρlam]; ring
    have hpow : (∮ ξ in C(c, R), ((ξ - lam) ^ (k + 1 + 1))⁻¹) = 0 := by
      rw [show (fun ξ ↦ ((ξ - lam) ^ (k + 1 + 1))⁻¹) =
        fun ξ ↦ (ξ - lam) ^ (-((k + 1 + 1 : ℕ) : ℤ)) from
          funext fun _ ↦ by rw [_root_.zpow_neg, zpow_natCast]]
      exact circleIntegral.integral_sub_zpow_of_ne (by omega) c lam R
    have hmul_cont : ContinuousOn (fun ξ ↦ (ξ - ρ)⁻¹ * ((ξ - lam) ^ (k + 1))⁻¹) (sphere c R) := by
      simpa [Pi.mul_def] using (hc_inv1 ρ hρ_sp).mul (hc_inv lam hlam_sp (k + 1))
    rw [circleIntegral.integral_congr hR heq, circleIntegral.integral_smul,
      circleIntegral.integral_sub (hmul_cont.circleIntegrable hR)
        ((hc_inv lam hlam_sp (k + 1 + 1)).circleIntegrable hR), ih, hpow, sub_self, smul_zero]

/-- Entrywise contour integral annihilation for Jordan resolvents (norm-independent):
if $\rho$ and every $\mu(b)$ lie in $B(c, R)$ ($R > 0$) with $\rho \notin \mathrm{range}(\mu)$,
then every $(i, j)$ entry of $(\xi - \rho)^{-1} (\xi I_m - J)^{-1}$ has vanishing circle integral
over $C(c, R)$. -/
theorem circleIntegral_inv_sub_smul_jordanMatrix_resolvent_apply_eq_zero {r m : ℕ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    {c ρ : ℂ} {R : ℝ} (hR : 0 < R) (hρ : ρ ∈ ball c R) (hμ : ∀ b, μ b ∈ ball c R)
    (hρ_notMem : ρ ∉ Set.range μ) (i j : Fin m) :
    (∮ ξ in C(c, R),
      (ξ - ρ)⁻¹ * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹ i j) = 0 := by
  have hsp : Set.EqOn
      (fun ξ ↦ (ξ - ρ)⁻¹ * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹ i j)
      (fun ξ ↦ (ξ - ρ)⁻¹ * jordanMatrixResolvent μ s e ξ i j) (sphere c R) := fun ξ hξ ↦ by
    dsimp only; rw [inv_sub_jordanMatrix μ s e fun ⟨b, hb⟩ ↦
      sub_ne_zero_of_mem_ball_of_mem_sphere (hμ b) hξ (sub_eq_zero.mpr hb.symm)]
  rw [circleIntegral.integral_congr hR.le hsp]; simp only [jordanMatrixResolvent_apply]
  split_ifs
  · simp only [jordanBlockResolvent_apply, Fin.val_cast]; split_ifs
    · exact circleIntegral_inv_sub_mul_inv_sub_pow_eq_zero hρ (hμ (e.symm i).1)
        (fun h ↦ hρ_notMem ⟨(e.symm i).1, h.symm⟩) ((e.symm j).2.val - (e.symm i).2.val)
    · simp [circleIntegral]
  · simp [circleIntegral]

open scoped Matrix.Norms.L2Operator in
/-- **Contour integral annihilation for Jordan resolvents.** Under `Matrix.Norms.L2Operator`, if
$\rho$ and every eigenvalue $\mu(b)$ lie inside $B(c, R)$ ($R > 0$) with
$\rho \notin \mathrm{range}(\mu)$, then
$$\oint_{C(c, R)} (\xi - \rho)^{-1} (\xi I_m - J)^{-1}\, d\xi = 0.$$ -/
theorem circleIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero {r m : ℕ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    {c ρ : ℂ} {R : ℝ} (hR : 0 < R) (hρ : ρ ∈ ball c R) (hμ : ∀ b, μ b ∈ ball c R)
    (hρ_notMem : ρ ∉ Set.range μ) :
    (∮ ξ in C(c, R), (ξ - ρ)⁻¹ • (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹) =
      0 := by
  have hnot_sp (ξ : ℂ) (hξ : ξ ∈ sphere c R) : ξ ∉ Set.range μ := fun ⟨b, hb⟩ ↦
    sub_ne_zero_of_mem_ball_of_mem_sphere (hμ b) hξ (sub_eq_zero.mpr hb.symm)
  have hsp : Set.EqOn
      (fun ξ ↦ (ξ - ρ)⁻¹ • (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹)
      (fun ξ ↦ (ξ - ρ)⁻¹ • jordanMatrixResolvent μ s e ξ) (sphere c R) := fun ξ hξ ↦ by
    dsimp only; rw [inv_sub_jordanMatrix μ s e (hnot_sp ξ hξ)]
  rw [circleIntegral.integral_congr hR.le hsp]
  have hcont : ContinuousOn (fun ξ ↦ (ξ - ρ)⁻¹ • jordanMatrixResolvent μ s e ξ) (sphere c R) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, jordanMatrixResolvent_apply]
      split_ifs
      · simp only [jordanBlockResolvent_apply]; split_ifs
        · exact (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
            fun _ ↦ sub_ne_zero_of_mem_ball_of_mem_sphere hρ).mul
            (ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow _)
              fun _ hξ ↦ pow_ne_zero _ (sub_ne_zero_of_mem_ball_of_mem_sphere (hμ _) hξ))
        · simpa only [mul_zero] using continuousOn_const
      · simpa only [mul_zero] using continuousOn_const
  have hint_θ : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap c R) θ •
      ((circleMap c R θ - ρ)⁻¹ • jordanMatrixResolvent μ s e (circleMap c R θ)))
      MeasureTheory.volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).smul
      (hcont.comp_continuous (continuous_circleMap c R) fun θ ↦ circleMap_mem_sphere c hR.le θ))
    0 (2 * Real.pi)
  ext i j
  let evalIJ : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
    ⟨⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (continuous_apply j).comp (continuous_apply i)⟩
  change evalIJ (∮ ξ in C(c, R), (ξ - ρ)⁻¹ • jordanMatrixResolvent μ s e ξ) = 0
  rw [circleIntegral, ← evalIJ.intervalIntegral_comp_comm hint_θ]; simp_rw [map_smul]
  have hsp_ij : Set.EqOn (fun ξ ↦ (ξ - ρ)⁻¹ * jordanMatrixResolvent μ s e ξ i j)
      (fun ξ ↦ (ξ - ρ)⁻¹ * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹ i j)
      (sphere c R) := fun ξ hξ ↦ by dsimp only; rw [inv_sub_jordanMatrix μ s e (hnot_sp ξ hξ)]
  change (∮ ξ in C(c, R), (ξ - ρ)⁻¹ * jordanMatrixResolvent μ s e ξ i j) = 0
  rw [circleIntegral.integral_congr hR.le hsp_ij]
  exact circleIntegral_inv_sub_smul_jordanMatrix_resolvent_apply_eq_zero μ s e hR hρ hμ
    hρ_notMem i j

/-! ### Explicit `2 × 2` Jordan-block witnesses -/

/-- Nontrivial $2 \times 2$ superdiagonal pole witness: for $\xi \neq \lambda$, the $(0, 1)$-entry
of $(\xi I_2 - J_2(\lambda))^{-1}$ equals $(\xi - \lambda)^{-2} \neq 0$ while the $(1, 0)$-entry
vanishes. -/
theorem inv_sub_jordanBlock_fin_two_apply_zero_one {lam ξ : ℂ} (hξ : ξ ≠ lam) :
    (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlock lam 2)⁻¹ 0 1 = ((ξ - lam) ^ 2)⁻¹ ∧
      (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlock lam 2)⁻¹ 0 1 ≠ 0 ∧
      (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlock lam 2)⁻¹ 1 0 = 0 := by
  rw [inv_sub_jordanBlock hξ 2]
  exact ⟨by simp [jordanBlockResolvent_apply],
    by simp [jordanBlockResolvent_apply, pow_ne_zero 2 (sub_ne_zero.mpr hξ)],
    by simp [jordanBlockResolvent_apply]⟩

open scoped Matrix.Norms.L2Operator in
/-- Nontrivial $2 \times 2$ circle-integral annihilation witness on $C(0, 2)$ for $\rho = 1$ and
$J_2(0)$. -/
theorem circleIntegral_inv_sub_smul_jordanBlock_fin_two_eq_zero :
    (∮ ξ in C((0 : ℂ), 2),
      (ξ - 1)⁻¹ • (ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlock 0 2)⁻¹) = 0 := by
  let e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 :=
    { toFun := fun x ↦ x.2, invFun := fun i ↦ ⟨0, i⟩,
      left_inv := fun ⟨b, _⟩ ↦ by fin_cases b; rfl, right_inv := fun _ ↦ rfl }
  have hJ : jordanMatrix (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ 2) e = jordanBlock 0 2 := by
    ext i j; simp [e]
  rw [← hJ]
  exact circleIntegral_inv_sub_smul_jordanMatrix_resolvent_eq_zero _ _ e two_pos
    (by simp [mem_ball]) (fun _ ↦ by simp [mem_ball]) (by simp)

end ContourAnnihilation

end Matrix
