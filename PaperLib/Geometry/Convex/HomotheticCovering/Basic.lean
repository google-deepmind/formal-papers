module

public import PaperLib.Geometry.Convex.DifferenceBody

/-!
# Homothetic Covering Functionals, Affine Invariance, and Dimension Lower Bounds

Homothetic translates $\lambda K + u$, finite homothetic $m$-covers, the homothetic covering
functional $\gamma_m(K)$, elementary bounds, monotonicity in $m$, convexity upward closure, exact
one-dimensional unit-interval evaluations, affine invariance, compactness minimum attainment and
strict positivity on convex bodies, and the Gohberg--Markus / Klee dimension lower bound
$\gamma_m(K) = 1$ for $1 \le m \le \dim E$.

## Main declarations

- **Homothetic translates, covers & functional**: `Convex.homotheticTranslate`,
  `Convex.IsHomotheticCover`, `Convex.exists_isHomotheticCover_iff_exists_fin`,
  `Convex.coveringFunctional`, `Convex.coveringFunctional_le_one`,
  `Convex.coveringFunctional_anti`, `Convex.coveringFunctional_Icc_zero_one_one`,
  `Convex.coveringFunctional_Icc_zero_one_two`,
  `Convex.not_isHomotheticCover_Icc_zero_one_one_half`.
- **Affine invariance**: `Convex.affineTranslateEquiv`,
  `Convex.image_homotheticTranslate_affineEquiv`,
  `Convex.isHomotheticCover_image_affineEquiv_iff`, `Convex.coveringFunctional_image_affineEquiv`.
- **Minimum attainment & dimension lower bound**: `Convex.coveringFunctional_pos`,
  `Convex.exists_isHomotheticCover_coveringFunctional`, `Convex.isLeast_setOf_isHomotheticCover`,
  `Convex.one_le_of_isHomotheticCover_of_le_finrank`,
  `Convex.coveringFunctional_eq_one_of_le_finrank`.

## References

* Antal Joós, *Covering the Crosspolytope with Crosspolytopes*, arXiv:2305.00569 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Pointwise Topology

namespace Convex

/-! ### 1. Homothetic translates, finite homothetic covers, and covering functionals -/

section HomotheticCover
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The homothetic translate `u +ᵥ (lam • K)` of `K ⊆ E` with ratio `lam : ℝ` and center `u : E`. -/
def homotheticTranslate (K : Set E) (lam : ℝ) (u : E) : Set E := u +ᵥ (lam • K)

theorem homotheticTranslate_def (K : Set E) (lam : ℝ) (u : E) :
    homotheticTranslate K lam u = u +ᵥ (lam • K) := rfl

@[simp, grind =] theorem mem_homotheticTranslate_iff {K : Set E} {lam : ℝ} {u y : E} :
    y ∈ homotheticTranslate K lam u ↔ ∃ x ∈ K, u + lam • x = y := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨lam • x, ⟨x, hx, rfl⟩, rfl⟩

/-- The `1`-homothetic translate of `K` by `0` is `K` itself. -/
@[simp] theorem homotheticTranslate_one_zero (K : Set E) : homotheticTranslate K 1 0 = K := by
  ext y; simp

/-- `Convex.homotheticTranslate` is monotone in `K`. -/
theorem homotheticTranslate_mono {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) (lam : ℝ) (u : E) :
    homotheticTranslate K₁ lam u ⊆ homotheticTranslate K₂ lam u := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_homotheticTranslate_iff.mp hy
  exact mem_homotheticTranslate_iff.mpr ⟨x, h hx, rfl⟩

/-- Every homothetic translate of a convex set is convex. -/
theorem convex_homotheticTranslate {K : Set E} (hK : Convex ℝ K) (lam : ℝ) (u : E) :
    Convex ℝ (homotheticTranslate K lam u) := (hK.smul lam).vadd u

/-- Nonzero homothetic translates preserve full-dimensional convex bodies. -/
theorem IsConvexBody.homotheticTranslate [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsConvexBody K) {lam : ℝ} (hlam : lam ≠ 0) (u : E) :
    IsConvexBody (Convex.homotheticTranslate K lam u) := (hK.smul hlam).vadd u

/-- `X : Finset E` is an `(m, lam)`-**homothetic cover** of `K` if `0 < lam`, `X.card ≤ m`, and
`K ⊆ ⋃ u ∈ X, homotheticTranslate K lam u`. -/
def IsHomotheticCover (K : Set E) (m : ℕ) (lam : ℝ) (X : Finset E) : Prop :=
  0 < lam ∧ X.card ≤ m ∧ K ⊆ ⋃ u ∈ X, homotheticTranslate K lam u

theorem isHomotheticCover_def (K : Set E) (m : ℕ) (lam : ℝ) (X : Finset E) :
    IsHomotheticCover K m lam X =
      (0 < lam ∧ X.card ≤ m ∧ K ⊆ ⋃ u ∈ X, homotheticTranslate K lam u) := rfl

@[simp, grind =] theorem isHomotheticCover_iff {K : Set E} {m : ℕ} {lam : ℝ} {X : Finset E} :
    IsHomotheticCover K m lam X ↔
      0 < lam ∧ X.card ≤ m ∧ K ⊆ ⋃ u ∈ X, homotheticTranslate K lam u := Iff.rfl

/-- Positivity of the homothety factor in a homothetic cover. -/
theorem IsHomotheticCover.lam_pos {K : Set E} {m : ℕ} {lam : ℝ} {X : Finset E}
    (h : IsHomotheticCover K m lam X) : 0 < lam := h.1

/-- Cardinality bound on the translation centers in a homothetic cover. -/
theorem IsHomotheticCover.card_le {K : Set E} {m : ℕ} {lam : ℝ} {X : Finset E}
    (h : IsHomotheticCover K m lam X) : X.card ≤ m := h.2.1

/-- Covering inclusion of a homothetic cover. -/
theorem IsHomotheticCover.subset_biUnion {K : Set E} {m : ℕ} {lam : ℝ} {X : Finset E}
    (h : IsHomotheticCover K m lam X) : K ⊆ ⋃ u ∈ X, homotheticTranslate K lam u := h.2.2

/-- Monotonicity of `Convex.IsHomotheticCover` in the cardinality budget `m`. -/
theorem IsHomotheticCover.mono_num {K : Set E} {m₁ m₂ : ℕ} {lam : ℝ} {X : Finset E}
    (h : IsHomotheticCover K m₁ lam X) (hm : m₁ ≤ m₂) : IsHomotheticCover K m₂ lam X :=
  ⟨h.1, h.2.1.trans hm, h.2.2⟩

/-- Every subset `K` admits `{0}` as an `(m, 1)`-homothetic cover whenever `1 ≤ m`. -/
theorem isHomotheticCover_one_self (K : Set E) {m : ℕ} (hm : 1 ≤ m) :
    IsHomotheticCover K m 1 ({0} : Finset E) :=
  ⟨zero_lt_one, by simpa using hm, fun _ hy ↦ mem_iUnion₂.mpr ⟨0, by simp, by simpa using hy⟩⟩

/-- No nonempty set `K` admits a homothetic cover of cardinality budget `0`. -/
theorem not_isHomotheticCover_zero {K : Set E} (hK : K.Nonempty) (lam : ℝ) (X : Finset E) :
    ¬ IsHomotheticCover K 0 lam X := fun ⟨_, hcard, hcov⟩ ↦ by
  obtain rfl : X = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  obtain ⟨x, hx⟩ := hK; simpa using hcov hx

/-- Existence of an `(m, lam)`-homothetic cover by a `Finset` is equivalent to `0 < lam` together
with an `m`-tuple `u : Fin m → E` of translation vectors covering `K`. -/
theorem exists_isHomotheticCover_iff_exists_fin (K : Set E) (m : ℕ) (lam : ℝ) :
    (∃ X : Finset E, IsHomotheticCover K m lam X) ↔
      0 < lam ∧ ∃ u : Fin m → E, K ⊆ ⋃ i : Fin m, homotheticTranslate K lam (u i) := by
  classical
  refine ⟨fun ⟨X, hlam, hcard, hcov⟩ ↦ ⟨hlam, ?_⟩, fun ⟨hlam, u, hcov⟩ ↦ ?_⟩
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ ↦ 0, fun y hy ↦ by simpa using hcov hy⟩
    · let e : Fin X.card ≃ X := X.equivFin.symm
      let u : Fin m → E := fun i ↦ if hi : i.val < X.card then (e ⟨i.val, hi⟩ : E) else x₀
      refine ⟨u, fun y hy ↦ ?_⟩; obtain ⟨x, hxX, hyx⟩ := mem_iUnion₂.mp (hcov hy)
      let j : Fin X.card := e.symm ⟨x, hxX⟩; let i : Fin m := ⟨j.val, j.isLt.trans_le hcard⟩
      have hui : u i = x := by
        simp only [u, i, j.isLt, ↓reduceDIte, Fin.eta]
        exact congr_arg Subtype.val (e.apply_symm_apply ⟨x, hxX⟩)
      exact mem_iUnion.mpr ⟨i, hui ▸ hyx⟩
  · refine ⟨Finset.univ.image u, hlam, Finset.card_image_le.trans (by simp), fun y hy ↦ ?_⟩
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hyi⟩

/-- The **homothetic covering functional** `coveringFunctional K m` ($\gamma_m(K)$): infimum of
all positive ratios `lam > 0` for which `K` is covered by at most `m` translates of `lam • K`.
Guard callers with `1 ≤ m` so the defining set is nonempty. -/
noncomputable def coveringFunctional (K : Set E) (m : ℕ) : ℝ :=
  sInf {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X}

theorem coveringFunctional_def (K : Set E) (m : ℕ) :
    coveringFunctional K m = sInf {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X} := rfl

/-- The set of valid homothety ratios for `Convex.IsHomotheticCover` is bounded below by `0`. -/
theorem bddBelow_setOf_isHomotheticCover (K : Set E) (m : ℕ) :
    BddBelow {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X} :=
  ⟨0, fun _ ⟨_, hX⟩ ↦ hX.lam_pos.le⟩

/-- For `1 ≤ m`, the set of valid homothety ratios for `Convex.IsHomotheticCover` is nonempty. -/
theorem nonempty_setOf_isHomotheticCover (K : Set E) {m : ℕ} (hm : 1 ≤ m) :
    {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X}.Nonempty :=
  ⟨1, {0}, isHomotheticCover_one_self K hm⟩

/-- `Convex.coveringFunctional` is always nonnegative. -/
theorem coveringFunctional_nonneg (K : Set E) (m : ℕ) : 0 ≤ coveringFunctional K m :=
  Real.sInf_nonneg fun _ ⟨_, hX⟩ ↦ hX.lam_pos.le

/-- Any `(m, lam)`-homothetic cover yields `coveringFunctional K m ≤ lam`. -/
theorem coveringFunctional_le_of_isHomotheticCover {K : Set E} {m : ℕ} {lam : ℝ} {X : Finset E}
    (h : IsHomotheticCover K m lam X) : coveringFunctional K m ≤ lam :=
  csInf_le (bddBelow_setOf_isHomotheticCover K m) ⟨X, h⟩

/-- For `1 ≤ m`, a uniform lower bound across all covers bounds `coveringFunctional K m` below. -/
theorem le_coveringFunctional_of_forall_isHomotheticCover {K : Set E} {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (h : ∀ lam : ℝ, ∀ X : Finset E, IsHomotheticCover K m lam X → c ≤ lam) :
    c ≤ coveringFunctional K m :=
  le_csInf (nonempty_setOf_isHomotheticCover K hm) fun lam ⟨X, hX⟩ ↦ h lam X hX

/-- Exact characterization of `coveringFunctional K m = lam` via an attaining cover. -/
theorem coveringFunctional_eq_of_isHomotheticCover {K : Set E} {m : ℕ} {lam : ℝ} {X : Finset E}
    (h : IsHomotheticCover K m lam X)
    (hmin : ∀ lam' : ℝ, ∀ Y : Finset E, IsHomotheticCover K m lam' Y → lam ≤ lam') :
    coveringFunctional K m = lam :=
  le_antisymm (coveringFunctional_le_of_isHomotheticCover h)
    (le_csInf ⟨lam, X, h⟩ fun lam' ⟨Y, hY⟩ ↦ hmin lam' Y hY)

/-- For `1 ≤ m`, `coveringFunctional K m ≤ 1`. -/
theorem coveringFunctional_le_one (K : Set E) {m : ℕ} (hm : 1 ≤ m) :
    coveringFunctional K m ≤ 1 :=
  coveringFunctional_le_of_isHomotheticCover (isHomotheticCover_one_self K hm)

/-- Antitonicity of `Convex.coveringFunctional` in `m` for `1 ≤ m₁ ≤ m₂`. -/
theorem coveringFunctional_anti (K : Set E) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    coveringFunctional K m₂ ≤ coveringFunctional K m₁ :=
  csInf_le_csInf (bddBelow_setOf_isHomotheticCover K m₂)
    (nonempty_setOf_isHomotheticCover K hm₁) fun _ ⟨X, hX⟩ ↦ ⟨X, hX.mono_num hle⟩
end HomotheticCover

section ConcreteWitnesses

/-- Concrete 1D witness: covering `[0, 1]` by `1` homothetic copy requires ratio `1`. -/
theorem coveringFunctional_Icc_zero_one_one : coveringFunctional (Set.Icc (0 : ℝ) 1) 1 = 1 := by
  refine coveringFunctional_eq_of_isHomotheticCover
    (isHomotheticCover_one_self (Set.Icc (0 : ℝ) 1) le_rfl) fun lam X hcov ↦ ?_
  obtain ⟨u₀, hu₀, h0⟩ := mem_iUnion₂.mp (hcov.subset_biUnion ⟨le_rfl, zero_le_one⟩)
  obtain ⟨u₁, hu₁, h1⟩ := mem_iUnion₂.mp (hcov.subset_biUnion ⟨zero_le_one, le_rfl⟩)
  obtain rfl : u₁ = u₀ := Finset.card_le_one.mp hcov.card_le u₁ hu₁ u₀ hu₀
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_homotheticTranslate_iff.mp h0
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := mem_homotheticTranslate_iff.mp h1
  simp only [smul_eq_mul] at hx₀_eq hx₁_eq; nlinarith [hcov.lam_pos, hx₀.1, hx₁.2]

/-- Negative 1D witness: `[0, 1]` cannot be covered by `1` homothetic translate of ratio `1 / 2`. -/
theorem not_isHomotheticCover_Icc_zero_one_one_half (X : Finset ℝ) :
    ¬ IsHomotheticCover (Set.Icc (0 : ℝ) 1) 1 (1 / 2) X := fun h ↦ by
  have hle := coveringFunctional_le_of_isHomotheticCover h
  rw [coveringFunctional_Icc_zero_one_one] at hle; linarith

/-- Concrete 1D witness: covering `[0, 1]` by `2` homothetic copies has exact ratio `1 / 2`. -/
theorem coveringFunctional_Icc_zero_one_two :
    coveringFunctional (Set.Icc (0 : ℝ) 1) 2 = 1 / 2 := by
  have hcov_half : IsHomotheticCover (Set.Icc (0 : ℝ) 1) 2 (1 / 2) ({0, 1 / 2} : Finset ℝ) := by
    refine ⟨by norm_num, (Finset.card_insert_le _ _).trans (by simp), fun y hy ↦ ?_⟩
    by_cases hy_half : y ≤ 1 / 2
    · exact mem_iUnion₂.mpr ⟨0, by simp, mem_homotheticTranslate_iff.mpr
        ⟨2 * y, ⟨by linarith [hy.1], by linarith⟩, by simp only [smul_eq_mul]; ring⟩⟩
    · exact mem_iUnion₂.mpr ⟨1 / 2, by simp, mem_homotheticTranslate_iff.mpr
        ⟨2 * y - 1, ⟨by linarith, by linarith [hy.2]⟩, by simp only [smul_eq_mul]; ring⟩⟩
  refine coveringFunctional_eq_of_isHomotheticCover hcov_half fun lam X hcov ↦ ?_
  by_contra hlt; push Not at hlt
  let pts : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hpts_mem : ∀ i : Fin 3, pts i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [pts]
  choose u huX hmem using fun i : Fin 3 ↦ mem_iUnion₂.mp (hcov.subset_biUnion (hpts_mem i))
  have hcard_lt : Fintype.card X < Fintype.card (Fin 3) := by
    simpa using Nat.lt_of_le_of_lt hcov.card_le (by decide : 2 < 3)
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 3 ↦ (⟨u k, huX k⟩ : X)) hcard_lt
  have hu_eq : u i = u j := congr_arg Subtype.val heq
  obtain ⟨xᵢ, hxᵢ, hxᵢ_eq⟩ := mem_homotheticTranslate_iff.mp (hmem i)
  obtain ⟨xⱼ, hxⱼ, hxⱼ_eq⟩ := mem_homotheticTranslate_iff.mp (hmem j)
  simp only [smul_eq_mul] at hxᵢ_eq hxⱼ_eq
  have hsep : (1 / 2 : ℝ) ≤ |pts i - pts j| := by
    fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> norm_num
  have hspan : |xᵢ - xⱼ| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hxᵢ.1, hxⱼ.2], by linarith [hxᵢ.2, hxⱼ.1]⟩
  have hbd : |pts i - pts j| ≤ lam := calc
    |pts i - pts j| = |lam * (xᵢ - xⱼ)| := by congr 1; linarith [hu_eq]
    _ = lam * |xᵢ - xⱼ| := by rw [abs_mul, abs_of_pos hcov.lam_pos]
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hspan hcov.lam_pos.le
    _ = lam := mul_one lam
  linarith
end ConcreteWitnesses

/-! ### Affine invariance of homothetic covers and covering functionals -/

section AffineInvariance
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private theorem affineEquiv_apply_zero_add (e : E ≃ᵃ[ℝ] F) (u : E) : e u = e.linear u + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd (0 : E) u

private theorem affineTranslate_inv_cancel (e : E ≃ᵃ[ℝ] F) (lam : ℝ) (u : E) :
    e.symm (e u - lam • e 0) - lam • e.symm 0 = u := by
  have he0 : e.symm.linear (e 0) = -e.symm 0 :=
    eq_neg_of_add_eq_zero_left (by rw [← affineEquiv_apply_zero_add, e.symm_apply_apply])
  rw [affineEquiv_apply_zero_add e.symm (e u - lam • e 0), map_sub, map_smul, he0, smul_neg,
    sub_neg_eq_add]
  calc e.symm.linear (e u) + lam • e.symm 0 + e.symm 0 - lam • e.symm 0
      = e.symm.linear (e u) + e.symm 0 := by abel
    _ = e.symm (e u) := (affineEquiv_apply_zero_add e.symm (e u)).symm
    _ = u := e.symm_apply_apply u

/-- The bijection `u ↦ e u - lam • e 0` transporting translation centers of `lam`-homothetic
translates across an affine equivalence `e : E ≃ᵃ[ℝ] F`. -/
def affineTranslateEquiv (e : E ≃ᵃ[ℝ] F) (lam : ℝ) : E ≃ F where
  toFun u := e u - lam • e 0
  invFun v := e.symm v - lam • e.symm 0
  left_inv u := by exact affineTranslate_inv_cancel e lam u
  right_inv v := by exact affineTranslate_inv_cancel e.symm lam v

@[simp, grind =] theorem affineTranslateEquiv_apply (e : E ≃ᵃ[ℝ] F) (lam : ℝ) (u : E) :
    affineTranslateEquiv e lam u = e u - lam • e 0 := rfl

@[simp, grind =] theorem affineTranslateEquiv_symm_apply (e : E ≃ᵃ[ℝ] F) (lam : ℝ) (v : F) :
    (affineTranslateEquiv e lam).symm v = e.symm v - lam • e.symm 0 := rfl

/-- Image of a homothetic translate under an affine equivalence `e : E ≃ᵃ[ℝ] F`. -/
theorem image_homotheticTranslate_affineEquiv (e : E ≃ᵃ[ℝ] F) (K : Set E) (lam : ℝ) (u : E) :
    e '' homotheticTranslate K lam u =
      homotheticTranslate (e '' K) lam (affineTranslateEquiv e lam u) := by
  have hmap (x : E) : e (u + lam • x) = e u - lam • e 0 + lam • e x := by
    rw [affineEquiv_apply_zero_add e (u + lam • x), map_add, map_smul,
      affineEquiv_apply_zero_add e u, affineEquiv_apply_zero_add e x, smul_add]; abel
  ext w; simp only [mem_image, mem_homotheticTranslate_iff, affineTranslateEquiv_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, (hmap x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨u + lam • x, ⟨x, hx, rfl⟩, hmap x⟩

private theorem isHomotheticCover_image_affineEquiv_of {e : E ≃ᵃ[ℝ] F} {K : Set E} {m : ℕ}
    {lam : ℝ} {X : Finset E} (h : IsHomotheticCover K m lam X) :
    IsHomotheticCover (e '' K) m lam (X.map (affineTranslateEquiv e lam).toEmbedding) := by
  refine ⟨h.lam_pos, (Finset.card_map _).trans_le h.card_le, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  obtain ⟨u, huX, hyu⟩ := mem_iUnion₂.mp (h.subset_biUnion hy)
  refine mem_iUnion₂.mpr ⟨affineTranslateEquiv e lam u, Finset.mem_map_of_mem _ huX, ?_⟩
  rw [← image_homotheticTranslate_affineEquiv]; exact ⟨y, hyu, rfl⟩

/-- `Convex.IsHomotheticCover` is preserved under an affine equivalence `e : E ≃ᵃ[ℝ] F` via
`Finset.map (affineTranslateEquiv e lam).toEmbedding`. -/
theorem isHomotheticCover_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] F) (K : Set E) (m : ℕ) (lam : ℝ)
    (X : Finset E) :
    IsHomotheticCover (e '' K) m lam (X.map (affineTranslateEquiv e lam).toEmbedding) ↔
      IsHomotheticCover K m lam X := by
  refine ⟨fun h ↦ ?_, isHomotheticCover_image_affineEquiv_of⟩
  have hback := isHomotheticCover_image_affineEquiv_of (e := e.symm) h
  have hK : e.symm '' (e '' K) = K := by ext x; simp
  have hX : (X.map (affineTranslateEquiv e lam).toEmbedding).map
      (affineTranslateEquiv e.symm lam).toEmbedding = X := by
    ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    have hinv : ∀ z : E, affineTranslateEquiv e.symm lam (affineTranslateEquiv e lam z) = z :=
      (affineTranslateEquiv e lam).symm_apply_apply
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hEq⟩ ↦ ((hinv y).symm.trans hEq) ▸ hy,
      fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, hinv x⟩⟩
  rwa [hK, hX] at hback

/-- `Convex.coveringFunctional` is invariant under every affine equivalence `e : E ≃ᵃ[ℝ] F`. -/
theorem coveringFunctional_image_affineEquiv (e : E ≃ᵃ[ℝ] F) (K : Set E) (m : ℕ) :
    coveringFunctional (e '' K) m = coveringFunctional K m := by
  rw [coveringFunctional_def, coveringFunctional_def]; congr 1; ext lam
  refine ⟨fun ⟨Y, hY⟩ ↦ ⟨Y.map (affineTranslateEquiv e.symm lam).toEmbedding, ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.map (affineTranslateEquiv e lam).toEmbedding,
      isHomotheticCover_image_affineEquiv_of hX⟩⟩
  have hback := isHomotheticCover_image_affineEquiv_of (e := e.symm) hY
  rwa [show e.symm '' (e '' K) = K by ext x; simp] at hback
end AffineInvariance

/-! ### 2. Compactness minimum attainment and strict positivity -/

section MinimumAttainment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_tuple_homotheticTranslate_coveringFunctional {K : Set E}
    (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    ∃ u : Fin m → E, K ⊆ ⋃ i : Fin m, homotheticTranslate K (coveringFunctional K m) (u i) := by
  classical
  set γ : ℝ := coveringFunctional K m
  let S : Set ℝ := {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X}
  have hS_ne : S.Nonempty := nonempty_setOf_isHomotheticCover K hm
  have hS_bdd : BddBelow S := bddBelow_setOf_isHomotheticCover K m
  have hex_seq : ∀ n : ℕ, ∃ lam ∈ S, lam ≤ 1 ∧ lam ≤ γ + 1 / (n + 1 : ℝ) := fun n ↦ by
    have hlt : γ < γ + 1 / (n + 1 : ℝ) := lt_add_of_pos_right γ (by positivity)
    obtain ⟨l, hlS, hll⟩ := exists_lt_of_csInf_lt hS_ne hlt
    by_cases hl1 : l ≤ 1
    · exact ⟨l, hlS, hl1, hll.le⟩
    · exact ⟨1, ⟨{0}, isHomotheticCover_one_self K hm⟩, le_rfl, (not_le.mp hl1).le.trans hll.le⟩
  choose lamseq hlam_mem hlam_le_one hlam_upper using hex_seq
  have hlam_lower : ∀ n : ℕ, γ ≤ lamseq n := fun n ↦ csInf_le hS_bdd (hlam_mem n)
  have hlam_pos : ∀ n : ℕ, 0 < lamseq n := fun n ↦ let ⟨_, hX⟩ := hlam_mem n; hX.lam_pos
  have hlam_tendsto : Tendsto lamseq atTop (𝓝 γ) := by
    have hup : Tendsto (fun n : ℕ ↦ γ + 1 / (n + 1 : ℝ)) atTop (𝓝 (γ + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hlam_lower hlam_upper
  choose u_raw hu_raw using fun n : ℕ ↦
    ((exists_isHomotheticCover_iff_exists_fin K m (lamseq n)).mp (hlam_mem n)).2
  obtain ⟨p₀, hp₀⟩ := hK.nonempty
  let C : Set E := (fun q : E × E × ℝ ↦ q.1 - q.2.2 • q.2.1) '' (K ×ˢ K ×ˢ Set.Icc (0 : ℝ) 1)
  have hC_comp : IsCompact C := (hK.isCompact.prod (hK.isCompact.prod isCompact_Icc)).image <|
    continuous_fst.sub ((continuous_snd.comp continuous_snd).smul
      (continuous_fst.comp continuous_snd))
  let u_seq : ℕ → Fin m → E := fun n i ↦
    if (K ∩ homotheticTranslate K (lamseq n) (u_raw n i)).Nonempty then u_raw n i
    else p₀ - lamseq n • p₀
  have hu_mem : ∀ n : ℕ, u_seq n ∈ Set.univ.pi (fun _ : Fin m ↦ C) := fun n i _ ↦ by
    dsimp only [u_seq]; split_ifs with hne
    · obtain ⟨z, hzK, hzt⟩ := hne; obtain ⟨w, hwK, hw_eq⟩ := mem_homotheticTranslate_iff.mp hzt
      exact ⟨(z, w, lamseq n), ⟨hzK, hwK, (hlam_pos n).le, hlam_le_one n⟩,
        by dsimp only; rw [← hw_eq, add_sub_cancel_right]⟩
    · exact ⟨(p₀, p₀, lamseq n), ⟨hp₀, hp₀, (hlam_pos n).le, hlam_le_one n⟩, rfl⟩
  have hu_cov : ∀ n : ℕ, K ⊆ ⋃ i : Fin m, homotheticTranslate K (lamseq n) (u_seq n i) :=
    fun n x hx ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hu_raw n hx)
      have hne : (K ∩ homotheticTranslate K (lamseq n) (u_raw n i)).Nonempty := ⟨x, hx, hxi⟩
      exact mem_iUnion.mpr ⟨i, by simpa [u_seq, hne] using hxi⟩
  obtain ⟨u, -, φ, hφ, hu_tendsto⟩ :=
    (isCompact_univ_pi fun _ : Fin m ↦ hC_comp).tendsto_subseq hu_mem
  refine ⟨u, fun x hx ↦ ?_⟩
  choose idx hidx using fun k : ℕ ↦ mem_iUnion.mp (hu_cov (φ k) hx)
  choose y_seq hy_mem hy_eq using fun k : ℕ ↦ mem_homotheticTranslate_iff.mp (hidx k)
  have hex_freq : ∃ i : Fin m, ∃ᶠ k in atTop, idx k = i := by
    by_contra hnone; push Not at hnone
    have hall : ∀ᶠ k in atTop, ∀ i : Fin m, idx k ≠ i :=
      eventually_all.mpr fun i ↦ by simpa only [Filter.not_frequently] using hnone i
    obtain ⟨k, hk⟩ := hall.exists; exact hk (idx k) rfl
  obtain ⟨i, hfreq⟩ := hex_freq
  choose next hnext_ge hnext_eq using Filter.frequently_atTop.mp hfreq
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_succ_le (hnext_ge (ψ r + 1))
  have hψ_idx : ∀ r : ℕ, idx (ψ r) = i := by rintro (_ | r) <;> exact hnext_eq _
  obtain ⟨y, hyK, χ, hχ_mono, hy_tendsto⟩ :=
    hK.isCompact.tendsto_subseq fun r : ℕ ↦ hy_mem (ψ r)
  have hui_tendsto : Tendsto (fun s : ℕ ↦ u_seq (φ (ψ (χ s))) i) atTop (𝓝 (u i)) :=
    ((tendsto_pi_nhds.mp hu_tendsto i).comp hψ_mono.tendsto_atTop).comp hχ_mono.tendsto_atTop
  have hlam_sub : Tendsto (fun s : ℕ ↦ lamseq (φ (ψ (χ s)))) atTop (𝓝 γ) :=
    ((hlam_tendsto.comp hφ.tendsto_atTop).comp hψ_mono.tendsto_atTop).comp hχ_mono.tendsto_atTop
  have hcomb_tendsto : Tendsto
      (fun s : ℕ ↦ u_seq (φ (ψ (χ s))) i + lamseq (φ (ψ (χ s))) • y_seq (ψ (χ s)))
      atTop (𝓝 (u i + γ • y)) := hui_tendsto.add (hlam_sub.smul hy_tendsto)
  have hconst_tendsto : Tendsto
      (fun s : ℕ ↦ u_seq (φ (ψ (χ s))) i + lamseq (φ (ψ (χ s))) • y_seq (ψ (χ s)))
      atTop (𝓝 x) := by
    have heq_const : (fun s : ℕ ↦
        u_seq (φ (ψ (χ s))) i + lamseq (φ (ψ (χ s))) • y_seq (ψ (χ s))) = fun _ ↦ x := by
      ext s; rw [← hψ_idx (χ s)]; exact hy_eq (ψ (χ s))
    rw [heq_const]; exact tendsto_const_nhds
  exact mem_iUnion.mpr ⟨i, mem_homotheticTranslate_iff.mpr
    ⟨y, hyK, tendsto_nhds_unique hcomb_tendsto hconst_tendsto⟩⟩

/-- For any full-dimensional convex body `K` in a nontrivial real normed space and `1 ≤ m`,
`0 < coveringFunctional K m`. -/
theorem coveringFunctional_pos [Nontrivial E] {K : Set E} (hK : IsConvexBody K) {m : ℕ}
    (hm : 1 ≤ m) : 0 < coveringFunctional K m := by
  obtain ⟨u, hcov⟩ := exists_tuple_homotheticTranslate_coveringFunctional hK hm
  refine lt_of_le_of_ne (coveringFunctional_nonneg K m) fun hzero ↦ ?_
  rw [← hzero] at hcov
  obtain ⟨p, hp⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let pt : Fin (m + 1) → E := fun k ↦ p + (ε / (2 * (k.val + 1 : ℝ) * ‖v‖)) • v
  have hpt_mem : ∀ k : Fin (m + 1), pt k ∈ K := fun k ↦ interior_subset <| hball <| by
    have hk_ge : (1 : ℝ) ≤ (k.val : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
    have hc_pos : 0 < ε / (2 * (k.val + 1 : ℝ) * ‖v‖) := by positivity
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hc_pos.le,
      show ε / (2 * (k.val + 1 : ℝ) * ‖v‖) * ‖v‖ = ε / (2 * (k.val + 1 : ℝ)) by
        field_simp [hv_pos.ne']]
    exact (by gcongr : ε / (2 * (k.val + 1 : ℝ)) ≤ ε / (2 * 1)).trans_lt (by linarith)
  choose idx hidx using fun k : Fin (m + 1) ↦ mem_iUnion.mp (hcov (hpt_mem k))
  have hidx_eq : ∀ k : Fin (m + 1), u (idx k) = pt k := fun k ↦ by
    obtain ⟨_, -, heq⟩ := mem_homotheticTranslate_iff.mp (hidx k); simpa using heq
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    have hpt_eq : pt a = pt b := by rw [← hidx_eq a, hab, hidx_eq b]
    have hsmul_eq : (ε / (2 * (a.val + 1 : ℝ) * ‖v‖) - ε / (2 * (b.val + 1 : ℝ) * ‖v‖)) • v =
        0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel hpt_eq)
    have hc_eq : ε / (2 * (a.val + 1 : ℝ) * ‖v‖) = ε / (2 * (b.val + 1 : ℝ) * ‖v‖) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsmul_eq).resolve_right hv)
    have hmul_eq : ε * (2 * (b.val + 1 : ℝ) * ‖v‖) = ε * (2 * (a.val + 1 : ℝ) * ‖v‖) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hc_eq
    have h2 := mul_right_cancel₀ hv_pos.ne' (mul_left_cancel₀ hε.ne' hmul_eq)
    exact Fin.ext (Nat.cast_injective (by linarith : (a.val : ℝ) = b.val))
  have hcard : m + 1 ≤ m := by simpa using Fintype.card_le_of_injective idx hidx_inj
  omega

/-- Minimum attainment for `Convex.coveringFunctional` on any full-dimensional convex body in a
nontrivial real normed space (`1 ≤ m`). -/
theorem exists_isHomotheticCover_coveringFunctional [Nontrivial E] {K : Set E} (hK : IsConvexBody K)
    {m : ℕ} (hm : 1 ≤ m) : ∃ X : Finset E, IsHomotheticCover K m (coveringFunctional K m) X :=
  (exists_isHomotheticCover_iff_exists_fin K m (coveringFunctional K m)).mpr
    ⟨coveringFunctional_pos hK hm, exists_tuple_homotheticTranslate_coveringFunctional hK hm⟩

/-- `coveringFunctional K m` is the least element of the set of valid `(m, lam)`-homothetic cover
ratios of `K` in any nontrivial real normed space. -/
theorem isLeast_setOf_isHomotheticCover [Nontrivial E] {K : Set E} (hK : IsConvexBody K) {m : ℕ}
    (hm : 1 ≤ m) :
    IsLeast {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X} (coveringFunctional K m) :=
  ⟨exists_isHomotheticCover_coveringFunctional hK hm,
    fun _ ⟨_, hX⟩ ↦ coveringFunctional_le_of_isHomotheticCover hX⟩
end MinimumAttainment

/-! ### 3. Gohberg--Markus / Klee dimension lower bound -/

section DimLowerBound
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gohberg--Markus / Klee dimension lower bound** (cover form): if `m ≤ Module.finrank ℝ E`,
every `(m, lam)`-homothetic cover of a full-dimensional convex body `K ⊆ E` satisfies `1 ≤ lam`. -/
theorem one_le_of_isHomotheticCover_of_le_finrank {K : Set E} (hK : IsConvexBody K) {m : ℕ}
    (hmd : m ≤ Module.finrank ℝ E) {lam : ℝ} {X : Finset E} (hcov : IsHomotheticCover K m lam X) :
    1 ≤ lam := by
  classical
  by_contra hlt; push Not at hlt
  have hX_ne : X.Nonempty := by
    by_contra hX_emp; rw [Finset.not_nonempty_iff_eq_empty] at hX_emp
    obtain ⟨x, hx⟩ := hK.nonempty; simpa [hX_emp] using hcov.subset_biUnion hx
  obtain ⟨u₀, hu₀⟩ := hX_ne
  let D : Finset E := (X.erase u₀).image (· - u₀)
  let W : Submodule ℝ E := Submodule.span ℝ (D : Set E)
  have hW_lt : Module.finrank ℝ W < Module.finrank ℝ E := by
    have hcard_pos : 1 ≤ X.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
    have hspan : Module.finrank ℝ W ≤ D.card := finrank_span_finset_le_card D
    have hD_le : D.card ≤ (X.erase u₀).card := Finset.card_image_le
    have herase : (X.erase u₀).card = X.card - 1 := Finset.card_erase_of_mem hu₀
    have hcard_le : X.card ≤ Module.finrank ℝ E := hcov.card_le.trans hmd
    omega
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ lt_irrefl _ (by rwa [htop, finrank_top] at hW_lt)
  have hw_ex : ∃ w : E, w ∉ W := by
    by_contra hall; push Not at hall; exact hW_ne_top (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨w, hwW⟩ := hw_ex; let q₀ : E ⧸ W := W.mkQ w
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hwW ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let b := Module.Basis.ofVectorSpace ℝ (E ⧸ W)
  have hrepr_ne : b.repr q₀ ≠ 0 := fun h0 ↦ hq₀_ne (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx_ne⟩ := DFunLike.ne_iff.mp hrepr_ne
  let φ : E →ₗ[ℝ] ℝ := (b.coord idx).comp W.mkQ
  have hφ_w : φ w ≠ 0 := by simpa [φ, q₀, Module.Basis.coord_apply] using hidx_ne
  have hφ_const : ∀ u ∈ X, φ u = φ u₀ := fun u hu ↦ by
    by_cases hu_eq : u = u₀
    · rw [hu_eq]
    · have hmemW : u - u₀ ∈ W := Submodule.subset_span <|
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu_eq, hu⟩))
      have hker : φ (u - u₀) = 0 := by
        simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero W).mpr hmemW, map_zero]
      linarith [map_sub φ u u₀]
  let v : E := if 0 < φ w then w else -w
  have hφv_pos : 0 < φ v := by
    dsimp only [v]; split_ifs with hpos
    · exact hpos
    · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hφ_w]
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by simp [hv0] at hφv_pos
  have hφ_cont : Continuous φ := φ.continuous_of_finiteDimensional
  obtain ⟨x_max, hx_max, hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hφ_cont.continuousOn
  obtain ⟨x_min, hx_min, hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty hφ_cont.continuousOn
  obtain ⟨p, hp⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let δ : ℝ := ε / (2 * ‖v‖); have hδ_pos : 0 < δ := by positivity
  have hδ_mul : δ * ‖v‖ = ε / 2 := by simp only [δ]; field_simp [hv_norm.ne']
  have hp_plus : p + δ • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]; linarith
  have hp_minus : p - δ • v ∈ K := interior_subset <| hball <| by
    rw [sub_eq_add_neg, Metric.mem_ball, dist_self_add_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]; linarith
  have hmin_lt_max : φ x_min < φ x_max := by
    have hle1 : φ x_min ≤ φ (p - δ • v) := isMinOn_iff.mp hmin _ hp_minus
    have hle2 : φ (p + δ • v) ≤ φ x_max := isMaxOn_iff.mp hmax _ hp_plus
    rw [map_sub, map_smul, smul_eq_mul] at hle1
    rw [map_add, map_smul, smul_eq_mul] at hle2; nlinarith
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlt; let c : ℝ := φ u₀ / (1 - lam)
  have hc_mul : (1 - lam) * c = φ u₀ := mul_div_cancel₀ (φ u₀) h1lam.ne'
  by_cases hc : c < φ x_max
  · obtain ⟨u, huX, hmem⟩ := mem_iUnion₂.mp (hcov.subset_biUnion hx_max)
    obtain ⟨y, hyK, hy_eq⟩ := mem_homotheticTranslate_iff.mp hmem
    have hφ_eq : φ x_max = (1 - lam) * c + lam * φ y := by
      have := congr_arg φ hy_eq
      simp only [map_add, map_smul, smul_eq_mul, hφ_const u huX, ← hc_mul] at this; exact this.symm
    nlinarith [hcov.lam_pos, isMaxOn_iff.mp hmax y hyK]
  · have hc_gt : φ x_min < c := lt_of_lt_of_le hmin_lt_max (not_lt.mp hc)
    obtain ⟨u, huX, hmem⟩ := mem_iUnion₂.mp (hcov.subset_biUnion hx_min)
    obtain ⟨y, hyK, hy_eq⟩ := mem_homotheticTranslate_iff.mp hmem
    have hφ_eq : φ x_min = (1 - lam) * c + lam * φ y := by
      have := congr_arg φ hy_eq
      simp only [map_add, map_smul, smul_eq_mul, hφ_const u huX, ← hc_mul] at this; exact this.symm
    nlinarith [hcov.lam_pos, isMinOn_iff.mp hmin y hyK]

/-- **Gohberg--Markus / Klee dimension lower bound**: for any full-dimensional convex body `K` in
a finite-dimensional real normed space `E` and `1 ≤ m ≤ Module.finrank ℝ E`,
`coveringFunctional K m = 1`. -/
theorem coveringFunctional_eq_one_of_le_finrank {K : Set E} (hK : IsConvexBody K) {m : ℕ}
    (hm₁ : 1 ≤ m) (hmd : m ≤ Module.finrank ℝ E) : coveringFunctional K m = 1 :=
  le_antisymm (coveringFunctional_le_one K hm₁)
    (le_coveringFunctional_of_forall_isHomotheticCover hm₁ fun _ _ hX ↦
      one_le_of_isHomotheticCover_of_le_finrank hK hmd hX)
end DimLowerBound

end Convex
