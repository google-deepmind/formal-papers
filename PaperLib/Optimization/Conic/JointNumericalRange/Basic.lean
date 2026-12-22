module

public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Joint Numerical Range of Inhomogeneous Quadratics: Affine API and Planar Reduction

For finite-dimensional real symmetric matrices `P, Q : Matrix n n ℝ` (`[Fintype n]`), vectors
`p, q : n → ℝ`, and scalars `p₀, q₀ : ℝ`, this module defines the joint numerical range of two
real inhomogeneous quadratic forms `(inhomogQuad P p p₀, inhomogQuad Q q q₀)` and develops its
affine invariance theory and planar dimension reduction:

1. **Joint numerical range definitions and Euclidean identification**: `Matrix.jointQuadRange` in
   `ℝ × ℝ`, `Matrix.jointQuadRangeEuclidean` in `EuclideanSpace ℝ (Fin 2)`, `@[simp, grind =]`
   membership lemmas, image identification `Matrix.jointQuadRangeEuclidean_eq_image`, and convexity
   equivalence `Matrix.convex_jointQuadRangeEuclidean_iff`.
2. **Pullback and invariance API**: homogeneous specialization `Matrix.jointQuadRange_homog`,
   linear and affine pullbacks `Matrix.inhomogQuad_mulVec` and `Matrix.inhomogQuad_add_mulVec`,
   constant translation `Matrix.jointQuadRange_add_const`, coordinate swap
   `Matrix.jointQuadRange_swap`, domain affine congruence `Matrix.jointQuadRange_affine_congr`,
   and invertible `2 × 2` output linear equivalence `Matrix.jointQuadRange_output_equiv`.
3. **Planar dimension reduction**: `Matrix.convex_jointQuadRange_of_fin_two`, reducing convexity of
   `Matrix.jointQuadRange P p p₀ Q q q₀` for arbitrary finite index types `n` to the `Fin 2` case.

## Main declarations

- `Matrix.jointQuadRange`, `Matrix.jointQuadRange_def`, `Matrix.mem_jointQuadRange_iff`,
  `Matrix.jointQuadRangeEuclidean`, `Matrix.jointQuadRangeEuclidean_def`,
  `Matrix.mem_jointQuadRangeEuclidean_iff`, `Matrix.jointQuadRangeEuclidean_eq_image`,
  `Matrix.convex_jointQuadRangeEuclidean_iff`.
- `Matrix.jointQuadRange_homog`, `Matrix.inhomogQuad_mulVec`, `Matrix.inhomogQuad_add_mulVec`,
  `Matrix.jointQuadRange_add_const`, `Matrix.convex_jointQuadRange_add_const_iff`,
  `Matrix.jointQuadRange_swap`, `Matrix.convex_jointQuadRange_swap_iff`,
  `Matrix.jointQuadRange_affine_congr`, `Matrix.convex_jointQuadRange_affine_congr_iff`,
  `Matrix.jointQuadRange_output_equiv`, `Matrix.convex_jointQuadRange_output_equiv_iff`.
- `Matrix.convex_jointQuadRange_congr_step`, `Matrix.convex_jointQuadRange_output_step`,
  `Matrix.convex_jointQuadRange_translate`, `Matrix.IsSymm.congr_mul`,
  `Matrix.linearIndependent_congr`, `Matrix.linearIndependent_output_equiv`,
  `Matrix.convex_jointQuadRange_of_fin_two`.

## References

* Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia, *Solving a new type of quadratic optimization
  problem having a joint numerical range constraint*, arXiv:2012.10327 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Matrix

namespace Matrix

/-! ### Joint Numerical Range Definitions and Affine Transformation API -/

section JointRangeAPI

variable {n m : Type*}

/-- The joint numerical range `{(inhomogQuad P p p₀ x, inhomogQuad Q q q₀ x) | x : n → ℝ}` of two
real inhomogeneous quadratic forms in `ℝ × ℝ`. -/
def jointQuadRange [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) : Set (ℝ × ℝ) :=
  Set.range fun x : n → ℝ ↦ (inhomogQuad P p p₀ x, inhomogQuad Q q q₀ x)

/-- Definitional expansion of `Matrix.jointQuadRange`. -/
lemma jointQuadRange_def [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    jointQuadRange P p p₀ Q q q₀ =
      Set.range fun x : n → ℝ ↦ (inhomogQuad P p p₀ x, inhomogQuad Q q q₀ x) := rfl

/-- Membership characterization for `Matrix.jointQuadRange`. -/
@[simp, grind =]
lemma mem_jointQuadRange_iff [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (z : ℝ × ℝ) :
    z ∈ jointQuadRange P p p₀ Q q q₀ ↔
      ∃ x : n → ℝ, inhomogQuad P p p₀ x = z.1 ∧ inhomogQuad Q q q₀ x = z.2 := by
  simp [jointQuadRange_def, Prod.ext_iff]

/-- The Euclidean joint numerical range of two real inhomogeneous quadratic forms in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def jointQuadRangeEuclidean [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun x : n → ℝ ↦ WithLp.toLp 2 ![inhomogQuad P p p₀ x, inhomogQuad Q q q₀ x]

/-- Definitional expansion of `Matrix.jointQuadRangeEuclidean`. -/
lemma jointQuadRangeEuclidean_def [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    jointQuadRangeEuclidean P p p₀ Q q q₀ =
      Set.range fun x : n → ℝ ↦ WithLp.toLp 2 ![inhomogQuad P p p₀ x, inhomogQuad Q q q₀ x] := rfl

/-- Membership characterization for `Matrix.jointQuadRangeEuclidean`. -/
@[simp, grind =]
lemma mem_jointQuadRangeEuclidean_iff [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ jointQuadRangeEuclidean P p p₀ Q q q₀ ↔
      ∃ x : n → ℝ, inhomogQuad P p p₀ x = z 0 ∧ inhomogQuad Q q q₀ x = z 1 := by
  simp only [jointQuadRangeEuclidean_def, Set.mem_range]
  refine exists_congr fun x ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩ <;>
    [simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h;
     simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h;
     (ext i; fin_cases i <;> [exact h0; exact h1])]

private noncomputable def prodToEuclideanTwo : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.1, z.2]
  invFun v := (v 0, v 1)
  left_inv z := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z₁ z₂ := by ext i; fin_cases i <;> rfl
  map_smul' c z := by ext i; fin_cases i <;> rfl

/-- `Matrix.jointQuadRangeEuclidean` is the image of `Matrix.jointQuadRange` under the canonical
coordinate embedding into `EuclideanSpace ℝ (Fin 2)`. -/
theorem jointQuadRangeEuclidean_eq_image [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    jointQuadRangeEuclidean P p p₀ Q q q₀ =
      (fun z : ℝ × ℝ ↦ WithLp.toLp 2 ![z.1, z.2]) '' jointQuadRange P p p₀ Q q q₀ := by
  ext z
  simp only [mem_jointQuadRangeEuclidean_iff, Set.mem_image, mem_jointQuadRange_iff, Prod.exists]
  constructor
  · rintro ⟨x, hx0, hx1⟩
    exact ⟨_, _, ⟨x, rfl, rfl⟩, by ext i; fin_cases i <;> [exact hx0; exact hx1]⟩
  · rintro ⟨_, _, ⟨x, rfl, rfl⟩, rfl⟩; exact ⟨x, rfl, rfl⟩

private lemma convex_linearEquiv_image_iff {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) :
    Convex ℝ (e '' s) ↔ Convex ℝ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.linear_image e.toLinearMap⟩
  rw [← show e.symm '' (e '' s) = s by ext x; simp]; exact h.linear_image e.symm.toLinearMap

/-- Convexity of `Matrix.jointQuadRangeEuclidean` is equivalent to convexity of
`Matrix.jointQuadRange`. -/
theorem convex_jointQuadRangeEuclidean_iff [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    Convex ℝ (jointQuadRangeEuclidean P p p₀ Q q q₀) ↔
      Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  rw [show jointQuadRangeEuclidean P p p₀ Q q q₀ =
    prodToEuclideanTwo '' jointQuadRange P p p₀ Q q q₀ from
      jointQuadRangeEuclidean_eq_image P p p₀ Q q q₀]
  exact convex_linearEquiv_image_iff prodToEuclideanTwo _

/-- When the linear and constant parts vanish, `Matrix.jointQuadRange` reduces to the homogeneous
joint quadratic range. -/
theorem jointQuadRange_homog [Fintype n] (P Q : Matrix n n ℝ) :
    jointQuadRange P 0 0 Q 0 0 =
      Set.range fun x : n → ℝ ↦ (x ⬝ᵥ P *ᵥ x, x ⬝ᵥ Q *ᵥ x) := by
  simp [jointQuadRange_def]

private lemma dotProduct_mulVec_left [Fintype n] [Fintype m] (M : Matrix n m ℝ)
    (w : m → ℝ) (y : n → ℝ) : (M *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Linear pullback identity for `Matrix.inhomogQuad` along `w ↦ M *ᵥ w`. -/
theorem inhomogQuad_mulVec [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ)
    (M : Matrix n m ℝ) (w : m → ℝ) :
    inhomogQuad Q b c (M *ᵥ w) = inhomogQuad (Mᵀ * Q * M) (Mᵀ *ᵥ b) c w := by
  simp only [inhomogQuad_apply]
  rw [dotProduct_mulVec_left M w (Q *ᵥ (M *ᵥ w)), dotProduct_comm b (M *ᵥ w),
    dotProduct_mulVec_left M w b, mulVec_mulVec, mulVec_mulVec, dotProduct_comm w (Mᵀ *ᵥ b)]

/-- Affine pullback identity for `Matrix.inhomogQuad` along `w ↦ x₀ + M *ᵥ w` when `Q` is
symmetric. -/
theorem inhomogQuad_add_mulVec [Fintype n] [Fintype m] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (b : n → ℝ) (c : ℝ) (M : Matrix n m ℝ) (x₀ : n → ℝ) (w : m → ℝ) :
    inhomogQuad Q b c (x₀ + M *ᵥ w) =
      inhomogQuad (Mᵀ * Q * M) (Mᵀ *ᵥ (Q *ᵥ x₀ + b)) (inhomogQuad Q b c x₀) w := by
  rw [show x₀ + M *ᵥ w = x₀ + (1 : ℝ) • (M *ᵥ w) by rw [one_smul],
    inhomogQuad_add_smul hQ b c x₀ (M *ᵥ w) 1, one_pow, mul_one, mul_one,
    dotProduct_mulVec_left M w (Q *ᵥ (M *ᵥ w)), mulVec_mulVec, mulVec_mulVec,
    dotProduct_comm b (M *ᵥ w), ← dotProduct_add, dotProduct_mulVec_left M w (Q *ᵥ x₀ + b),
    dotProduct_comm w (Mᵀ *ᵥ (Q *ᵥ x₀ + b)), inhomogQuad_apply, inhomogQuad_apply]

/-- Shifting the constant terms translates `Matrix.jointQuadRange`. -/
theorem jointQuadRange_add_const [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ c₁ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ c₂ : ℝ) :
    jointQuadRange P p (p₀ + c₁) Q q (q₀ + c₂) =
      (fun z : ℝ × ℝ ↦ (z.1 + c₁, z.2 + c₂)) '' jointQuadRange P p p₀ Q q q₀ := by
  ext ⟨u, v⟩
  simp only [mem_jointQuadRange_iff, inhomogQuad_apply, Set.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    exact ⟨u - c₁, v - c₂, ⟨x, by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨_, _, ⟨x, hx1, hx2⟩, rfl, rfl⟩; exact ⟨x, by linarith, by linarith⟩

/-- Shifting the constant terms preserves convexity of `Matrix.jointQuadRange`. -/
theorem convex_jointQuadRange_add_const_iff [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ)
    (p₀ c₁ : ℝ) (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ c₂ : ℝ) :
    Convex ℝ (jointQuadRange P p (p₀ + c₁) Q q (q₀ + c₂)) ↔
      Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  let T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ (z.1 + c₁, z.2 + c₂)
      invFun := fun z ↦ (z.1 - c₁, z.2 - c₂)
      left_inv := fun z ↦ by ext <;> dsimp <;> ring
      right_inv := fun z ↦ by ext <;> dsimp <;> ring
      linear := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_vadd' := fun z v ↦ by ext <;> simp <;> ring }
  rw [jointQuadRange_add_const]
  refine ⟨fun h ↦ ?_, fun h ↦ h.affine_image T.toAffineMap⟩
  rw [← show T.symm '' (T '' jointQuadRange P p p₀ Q q q₀) = jointQuadRange P p p₀ Q q q₀ by
    ext z; simp]
  exact h.affine_image T.symm.toAffineMap

/-- Swapping the two quadratic forms swaps the coordinates of `Matrix.jointQuadRange`. -/
theorem jointQuadRange_swap [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    jointQuadRange Q q q₀ P p p₀ = Prod.swap '' jointQuadRange P p p₀ Q q q₀ := by
  ext ⟨u, v⟩; simp [and_comm]

/-- Swapping the two quadratic forms preserves convexity of `Matrix.jointQuadRange`. -/
theorem convex_jointQuadRange_swap_iff [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    Convex ℝ (jointQuadRange Q q q₀ P p p₀) ↔ Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  rw [jointQuadRange_swap]; exact convex_linearEquiv_image_iff (LinearEquiv.prodComm ℝ ℝ ℝ) _

/-- Invariance of `Matrix.jointQuadRange` under an invertible affine change of variables
`x = x₀ + M *ᵥ w`. -/
theorem jointQuadRange_affine_congr [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (p q : m → ℝ) (p₀ q₀ : ℝ) {M : Matrix m m ℝ} (hM : M.det ≠ 0) (x₀ : m → ℝ) :
    jointQuadRange P p p₀ Q q q₀ =
      jointQuadRange (Mᵀ * P * M) (Mᵀ *ᵥ (P *ᵥ x₀ + p)) (inhomogQuad P p p₀ x₀)
        (Mᵀ * Q * M) (Mᵀ *ᵥ (Q *ᵥ x₀ + q)) (inhomogQuad Q q q₀ x₀) := by
  ext ⟨u, v⟩; simp only [mem_jointQuadRange_iff]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨M⁻¹ *ᵥ (x - x₀), ?_, ?_⟩
    · rw [← inhomogQuad_add_mulVec hP p p₀ M x₀ (M⁻¹ *ᵥ (x - x₀)), mulVec_mulVec,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), one_mulVec, add_sub_cancel, hx1]
    · rw [← inhomogQuad_add_mulVec hQ q q₀ M x₀ (M⁻¹ *ᵥ (x - x₀)), mulVec_mulVec,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), one_mulVec, add_sub_cancel, hx2]
  · rintro ⟨w, hw1, hw2⟩
    refine ⟨x₀ + M *ᵥ w, ?_, ?_⟩ <;> [rw [inhomogQuad_add_mulVec hP p p₀ M x₀ w, hw1];
      rw [inhomogQuad_add_mulVec hQ q q₀ M x₀ w, hw2]]

/-- Convexity of `Matrix.jointQuadRange` is invariant under an invertible affine change of variables
`x = x₀ + M *ᵥ w`. -/
theorem convex_jointQuadRange_affine_congr_iff [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (p q : m → ℝ) (p₀ q₀ : ℝ) {M : Matrix m m ℝ} (hM : M.det ≠ 0) (x₀ : m → ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) ↔
      Convex ℝ (jointQuadRange (Mᵀ * P * M) (Mᵀ *ᵥ (P *ᵥ x₀ + p)) (inhomogQuad P p p₀ x₀)
        (Mᵀ * Q * M) (Mᵀ *ᵥ (Q *ᵥ x₀ + q)) (inhomogQuad Q q q₀ x₀)) :=
  jointQuadRange_affine_congr hP hQ p q p₀ q₀ hM x₀ ▸ Iff.rfl

private noncomputable def outputLinearEquiv (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (a₁₁ * z.1 + a₁₂ * z.2, a₂₁ * z.1 + a₂₂ * z.2)
  invFun w := ((a₂₂ * w.1 - a₁₂ * w.2) / (a₁₁ * a₂₂ - a₁₂ * a₂₁),
    (-a₂₁ * w.1 + a₁₁ * w.2) / (a₁₁ * a₂₂ - a₁₂ * a₂₁))
  left_inv z := by ext <;> dsimp <;> rw [div_eq_iff hdet] <;> ring
  right_inv w := by
    ext <;> dsimp <;> rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet] <;> ring
  map_add' z₁ z₂ := by ext <;> dsimp <;> ring
  map_smul' c z := by ext <;> dsimp <;> ring

/-- Applying a `2 × 2` linear transformation to the pair of quadratic forms transforms
`Matrix.jointQuadRange` by the corresponding linear map on `ℝ × ℝ`. -/
theorem jointQuadRange_output_equiv [Fintype n]
    (P Q : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ : ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    jointQuadRange
      (a₁₁ • P + a₁₂ • Q) (a₁₁ • p + a₁₂ • q) (a₁₁ * p₀ + a₁₂ * q₀)
      (a₂₁ • P + a₂₂ • Q) (a₂₁ • p + a₂₂ • q) (a₂₁ * p₀ + a₂₂ * q₀) =
      (fun z : ℝ × ℝ ↦ (a₁₁ * z.1 + a₁₂ * z.2, a₂₁ * z.1 + a₂₂ * z.2)) ''
        jointQuadRange P p p₀ Q q q₀ := by
  ext ⟨u, v⟩
  simp only [mem_jointQuadRange_iff, inhomogQuad_add, inhomogQuad_smul, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    exact ⟨inhomogQuad P p p₀ x, inhomogQuad Q q q₀ x, ⟨x, rfl, rfl⟩, Prod.ext hx1 hx2⟩
  · rintro ⟨u', v', ⟨x, rfl, rfl⟩, huv⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj huv; exact ⟨x, h1, h2⟩

/-- Convexity of `Matrix.jointQuadRange` is invariant under an invertible `2 × 2` linear
transformation of the pair of quadratic forms. -/
theorem convex_jointQuadRange_output_equiv_iff [Fintype n]
    (P Q : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ : ℝ)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    Convex ℝ (jointQuadRange
      (a₁₁ • P + a₁₂ • Q) (a₁₁ • p + a₁₂ • q) (a₁₁ * p₀ + a₁₂ * q₀)
      (a₂₁ • P + a₂₂ • Q) (a₂₁ • p + a₂₂ • q) (a₂₁ * p₀ + a₂₂ * q₀)) ↔
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  rw [jointQuadRange_output_equiv P Q p q p₀ q₀]
  exact convex_linearEquiv_image_iff (outputLinearEquiv a₁₁ a₁₂ a₂₁ a₂₂ hdet) _

/-- Congruence reduction step for proving convexity of `Matrix.jointQuadRange` across all linear and
constant terms via an invertible matrix `M`. -/
theorem convex_jointQuadRange_congr_step [Fintype m] [DecidableEq m]
    {P Q P' Q' : Matrix m m ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    {M : Matrix m m ℝ} (hM : M.det ≠ 0)
    (hMP : Mᵀ * P * M = P') (hMQ : Mᵀ * Q * M = Q')
    (hconv : ∀ p' q' p'₀ q'₀, Convex ℝ (jointQuadRange P' p' p'₀ Q' q' q'₀))
    (p q : m → ℝ) (p₀ q₀ : ℝ) : Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  rw [convex_jointQuadRange_affine_congr_iff hP hQ p q p₀ q₀ hM 0, hMP, hMQ]; exact hconv _ _ _ _

/-- Output linear-transformation reduction step for proving convexity of `Matrix.jointQuadRange`
across all linear and constant terms. -/
theorem convex_jointQuadRange_output_step [Fintype m]
    {P Q P' Q' : Matrix m m ℝ}
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    (hP' : a₁₁ • P + a₁₂ • Q = P') (hQ' : a₂₁ • P + a₂₂ • Q = Q')
    (hconv : ∀ p' q' p'₀ q'₀, Convex ℝ (jointQuadRange P' p' p'₀ Q' q' q'₀))
    (p q : m → ℝ) (p₀ q₀ : ℝ) : Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  rw [← convex_jointQuadRange_output_equiv_iff P Q p q p₀ q₀ hdet, hP', hQ']; exact hconv _ _ _ _

/-- Translation reduction step shifting the origin by `x₀` and dropping constant terms for
`Matrix.jointQuadRange`. -/
theorem convex_jointQuadRange_translate [Fintype m]
    {P Q : Matrix m m ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (x₀ p q : m → ℝ) (p₀ q₀ : ℝ)
    (h : Convex ℝ (jointQuadRange P (P *ᵥ x₀ + p) 0 Q (Q *ᵥ x₀ + q) 0)) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  classical
  rw [convex_jointQuadRange_affine_congr_iff hP hQ p q p₀ q₀
    (by simp : (1 : Matrix m m ℝ).det ≠ 0) x₀,
    show jointQuadRange ((1 : Matrix m m ℝ)ᵀ * P * 1)
      ((1 : Matrix m m ℝ)ᵀ *ᵥ (P *ᵥ x₀ + p)) (inhomogQuad P p p₀ x₀)
      ((1 : Matrix m m ℝ)ᵀ * Q * 1)
      ((1 : Matrix m m ℝ)ᵀ *ᵥ (Q *ᵥ x₀ + q)) (inhomogQuad Q q q₀ x₀) =
    jointQuadRange P (P *ᵥ x₀ + p) (0 + inhomogQuad P p p₀ x₀)
      Q (Q *ᵥ x₀ + q) (0 + inhomogQuad Q q q₀ x₀) by simp,
    convex_jointQuadRange_add_const_iff]
  exact h

end JointRangeAPI

/-! ### Symmetry, Linear Independence, and Dimension Reduction to `Fin 2` -/

section DimensionReduction

variable {n m : Type*}

/-- Matrix congruence `Mᵀ * A * M` preserves symmetry. -/
theorem IsSymm.congr_mul [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (M : Matrix n m ℝ) : (Mᵀ * A * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- Invertible matrix congruence preserves linear independence of a pair of matrices. -/
theorem linearIndependent_congr [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℝ} (hIndep : LinearIndependent ℝ ![P, Q])
    {M : Matrix m m ℝ} (hM : M.det ≠ 0) :
    LinearIndependent ℝ ![Mᵀ * P * M, Mᵀ * Q * M] := by
  rw [Fintype.linearIndependent_iff] at hIndep ⊢; intro c hc
  have hcomb : Mᵀ * (c 0 • P + c 1 • Q) * M = 0 := by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Fin.sum_univ_two]
      using hc
  have hMT : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM
  have hinner : c 0 • P + c 1 • Q = 0 := by
    calc c 0 • P + c 1 • Q = (Mᵀ)⁻¹ * Mᵀ * (c 0 • P + c 1 • Q) * (M * M⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hMT, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.mul_one]
      _ = (Mᵀ)⁻¹ * (Mᵀ * (c 0 • P + c 1 • Q) * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hcomb, Matrix.mul_zero, Matrix.zero_mul]
  exact hIndep c (by simpa [Fin.sum_univ_two] using hinner)

/-- Invertible `2 × 2` linear combinations preserve linear independence of a pair of vectors. -/
theorem linearIndependent_output_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : V} (hIndep : LinearIndependent ℝ ![P, Q])
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    LinearIndependent ℝ ![a₁₁ • P + a₁₂ • Q, a₂₁ • P + a₂₂ • Q] := by
  rw [Fintype.linearIndependent_iff] at hIndep ⊢; intro c hc
  have hcomb : (c 0 * a₁₁ + c 1 * a₂₁) • P + (c 0 * a₁₂ + c 1 * a₂₂) • Q = 0 := by
    rw [show (c 0 * a₁₁ + c 1 * a₂₁) • P + (c 0 * a₁₂ + c 1 * a₂₂) • Q =
      c 0 • (a₁₁ • P + a₁₂ • Q) + c 1 • (a₂₁ • P + a₂₂ • Q) by
      simp only [smul_add, add_smul, mul_smul]; abel]
    simpa [Fin.sum_univ_two] using hc
  have hd0 := hIndep ![c 0 * a₁₁ + c 1 * a₂₁, c 0 * a₁₂ + c 1 * a₂₂]
    (by simpa [Fin.sum_univ_two] using hcomb)
  have h0 : c 0 * a₁₁ + c 1 * a₂₁ = 0 := hd0 0; have h1 : c 0 * a₁₂ + c 1 * a₂₂ = 0 := hd0 1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination a₂₂ * h0 - a₂₁ * h1)).resolve_right
    hdet
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination a₁₁ * h1 - a₁₂ * h0)).resolve_right
    hdet
  intro i; fin_cases i <;> [exact hc0; exact hc1]

private lemma exists_dotProduct_mulVec_ne_zero_of_isSymm_ne_zero [Fintype n]
    {R : Matrix n n ℝ} (hR : R.IsSymm) (hRne : R ≠ 0) :
    ∃ v : n → ℝ, v ⬝ᵥ R *ᵥ v ≠ 0 := by
  classical
  by_contra! hzero; apply hRne; ext i j
  have hii := hzero (Pi.single i 1); have hjj := hzero (Pi.single j 1)
  have hij := hzero (Pi.single i 1 + Pi.single j 1)
  have hsingle : ∀ a b : n, (Pi.single a (1 : ℝ)) ⬝ᵥ R *ᵥ (Pi.single b (1 : ℝ)) = R a b :=
    fun a b ↦ by simp [dotProduct, mulVec, Pi.single_apply]
  rw [hsingle i i] at hii; rw [hsingle j j] at hjj
  simp only [mulVec_add, dotProduct_add, add_dotProduct, hsingle, hii, hjj, hR.apply j i] at hij
  have hji : R j i = 0 := by linarith
  simp only [Matrix.zero_apply]; rw [hR.apply j i, hji]

/-- **Planar dimension reduction for `Matrix.jointQuadRange`**: if every linearly independent
pair of real symmetric `2 × 2` matrices has convex joint numerical range for all linear and constant
terms, then the same holds for every finite index type `n`. -/
theorem convex_jointQuadRange_of_fin_two
    (hFin2 : ∀ {P₂ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}, P₂.IsSymm → Q₂.IsSymm →
      LinearIndependent ℝ ![P₂, Q₂] → ∀ (p₂ q₂ : Fin 2 → ℝ) (p₂₀ q₂₀ : ℝ),
        Convex ℝ (jointQuadRange P₂ p₂ p₂₀ Q₂ q₂ q₂₀))
    [Fintype n] {P Q : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q]) (p q : n → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  classical
  suffices hmain : ∀ {P' Q' : Matrix n n ℝ}, P'.IsSymm → Q'.IsSymm →
      LinearIndependent ℝ ![P', Q'] → ∀ (p' q' : n → ℝ) (p'₀ q'₀ : ℝ)
        (x y : n → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (y - x) ⬝ᵥ P' *ᵥ (y - x) ≠ 0 →
        a • (inhomogQuad P' p' p'₀ x, inhomogQuad Q' q' q'₀ x) +
          b • (inhomogQuad P' p' p'₀ y, inhomogQuad Q' q' q'₀ y) ∈
            jointQuadRange P' p' p'₀ Q' q' q'₀ by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    let d : n → ℝ := y - x
    by_cases hdP : d ⬝ᵥ P *ᵥ d = 0
    · by_cases hdQ : d ⬝ᵥ Q *ᵥ d = 0
      · have hlin : ∀ {A : Matrix n n ℝ} (hA : A.IsSymm) (v : n → ℝ) (v₀ : ℝ),
            d ⬝ᵥ A *ᵥ d = 0 →
            inhomogQuad A v v₀ (x + b • d) =
              a * inhomogQuad A v v₀ x + b * inhomogQuad A v v₀ y := by
          intro A hA v v₀ hdA
          rw [inhomogQuad_add_smul hA v v₀ x d b, hdA, zero_mul, zero_add]
          conv_rhs => rw [show y = x + (1 : ℝ) • d by simp [d],
            inhomogQuad_add_smul hA v v₀ x d 1, hdA, zero_mul, zero_add, mul_one,
            (by linarith : a = 1 - b)]
          ring
        refine ⟨x + b • d, Prod.ext ?_ ?_⟩
        · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact hlin hP p p₀ hdP
        · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hlin hQ q q₀ hdQ
      · have hIndep' : LinearIndependent ℝ ![Q, P] := by
          simpa using linearIndependent_output_equiv hIndep
            (a₁₁ := 0) (a₁₂ := 1) (a₂₁ := 1) (a₂₂ := 0) (by norm_num)
        have hswap := hmain hQ hP hIndep' q p q₀ p₀ x y a b ha hb hab hdQ
        rw [jointQuadRange_swap] at hswap
        rcases hswap with ⟨z, hz1, hz2⟩
        obtain ⟨w, hw1, hw2⟩ := (mem_jointQuadRange_iff _ _ _ _ _ _ _).mp hz1
        refine ⟨w, Prod.ext ?_ ?_⟩
        · dsimp only; rw [hw1]; exact congrArg Prod.snd hz2
        · dsimp only; rw [hw2]; exact congrArg Prod.fst hz2
    · exact hmain hP hQ hIndep p q p₀ q₀ x y a b ha hb hab hdP
  intro P' Q' hP' hQ' hIndep' p' q' p'₀ q'₀ x y a b ha hb hab hdP
  let d : n → ℝ := y - x
  let c : ℝ := (d ⬝ᵥ Q' *ᵥ d) / (d ⬝ᵥ P' *ᵥ d)
  let R : Matrix n n ℝ := Q' - c • P'
  have hR_ne : R ≠ 0 := fun h0 ↦
    one_ne_zero ((Fintype.linearIndependent_iff.mp hIndep') ![(-c), 1]
      (by simpa [Fin.sum_univ_two, R, sub_eq_neg_add] using h0) 1)
  obtain ⟨v, hv⟩ := exists_dotProduct_mulVec_ne_zero_of_isSymm_ne_zero (hQ'.sub (hP'.smul c)) hR_ne
  let M : Matrix n (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then d i else v i
  have hMd : M *ᵥ ![1, 0] = d := by ext i; simp [M, mulVec, dotProduct, Fin.sum_univ_two]
  have hMv : M *ᵥ ![0, 1] = v := by ext i; simp [M, mulVec, dotProduct, Fin.sum_univ_two]
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * P' * M
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * Q' * M
  have hquad0 : ∀ A : Matrix n n ℝ, (Mᵀ * A * M) 0 0 = d ⬝ᵥ A *ᵥ d := fun A ↦ by
    have h := inhomogQuad_mulVec A 0 0 M ![1, 0]; rw [hMd] at h
    simpa [inhomogQuad_apply, dotProduct, mulVec, Fin.sum_univ_two] using h.symm
  have hquad1 : ∀ A : Matrix n n ℝ, (Mᵀ * A * M) 1 1 = v ⬝ᵥ A *ᵥ v := fun A ↦ by
    have h := inhomogQuad_mulVec A 0 0 M ![0, 1]; rw [hMv] at h
    simpa [inhomogQuad_apply, dotProduct, mulVec, Fin.sum_univ_two] using h.symm
  have hIndep₂ : LinearIndependent ℝ ![P₂, Q₂] := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    have hsum : α 0 • P₂ + α 1 • Q₂ = 0 := by simpa [Fin.sum_univ_two] using hα
    have h00 : α 0 * (d ⬝ᵥ P' *ᵥ d) + α 1 * (d ⬝ᵥ Q' *ᵥ d) = 0 := by
      simpa [P₂, Q₂, hquad0] using congrFun (congrFun hsum 0) 0
    have h11 : α 0 * (v ⬝ᵥ P' *ᵥ v) + α 1 * (v ⬝ᵥ Q' *ᵥ v) = 0 := by
      simpa [P₂, Q₂, hquad1] using congrFun (congrFun hsum 1) 1
    have hdQ : d ⬝ᵥ Q' *ᵥ d = c * (d ⬝ᵥ P' *ᵥ d) := (div_mul_cancel₀ _ hdP).symm
    have hα0 : α 0 = -α 1 * c := by
      have hfac : (α 0 + α 1 * c) * (d ⬝ᵥ P' *ᵥ d) = 0 := by
        rw [add_mul, mul_assoc, ← hdQ, h00]
      linarith [(mul_eq_zero.mp hfac).resolve_right hdP]
    have hRvv : v ⬝ᵥ R *ᵥ v = v ⬝ᵥ Q' *ᵥ v - c * (v ⬝ᵥ P' *ᵥ v) := by
      simp [R, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hα1 : α 1 = 0 := by
      have hfac : α 1 * (v ⬝ᵥ R *ᵥ v) = 0 := by
        have h : α 1 * (v ⬝ᵥ R *ᵥ v) =
            (-α 1 * c) * (v ⬝ᵥ P' *ᵥ v) + α 1 * (v ⬝ᵥ Q' *ᵥ v) := by rw [hRvv]; ring
        rw [h, ← hα0, h11]
      exact (mul_eq_zero.mp hfac).resolve_right hv
    intro i; fin_cases i <;> [simp [hα0, hα1]; exact hα1]
  let p₂ : Fin 2 → ℝ := Mᵀ *ᵥ (P' *ᵥ x + p'); let q₂ : Fin 2 → ℝ := Mᵀ *ᵥ (Q' *ᵥ x + q')
  let p₂₀ : ℝ := inhomogQuad P' p' p'₀ x; let q₂₀ : ℝ := inhomogQuad Q' q' q'₀ x
  have hconv₂ := hFin2 (hP'.congr_mul M) (hQ'.congr_mul M) hIndep₂ p₂ q₂ p₂₀ q₂₀
  have hx_mem : (inhomogQuad P' p' p'₀ x, inhomogQuad Q' q' q'₀ x) ∈
      jointQuadRange P₂ p₂ p₂₀ Q₂ q₂ q₂₀ :=
    (mem_jointQuadRange_iff _ _ _ _ _ _ _).mpr
      ⟨0, by simp [P₂, p₂, p₂₀], by simp [Q₂, q₂, q₂₀]⟩
  have hy_mem : (inhomogQuad P' p' p'₀ y, inhomogQuad Q' q' q'₀ y) ∈
      jointQuadRange P₂ p₂ p₂₀ Q₂ q₂ q₂₀ := by
    refine ⟨![1, 0], Prod.ext ?_ ?_⟩
    · have h := inhomogQuad_add_mulVec hP' p' p'₀ M x ![1, 0]
      rw [hMd, add_sub_cancel] at h; simpa [P₂, p₂, p₂₀] using h.symm
    · have h := inhomogQuad_add_mulVec hQ' q' q'₀ M x ![1, 0]
      rw [hMd, add_sub_cancel] at h; simpa [Q₂, q₂, q₂₀] using h.symm
  obtain ⟨w, hw1, hw2⟩ := (mem_jointQuadRange_iff _ _ _ _ _ _ _).mp
    (hconv₂ hx_mem hy_mem ha hb hab)
  exact ⟨x + M *ᵥ w, Prod.ext
    (by dsimp only; rw [inhomogQuad_add_mulVec hP' p' p'₀ M x w]; exact hw1)
    (by dsimp only; rw [inhomogQuad_add_mulVec hQ' q' q'₀ M x w]; exact hw2)⟩

end DimensionReduction

end Matrix
