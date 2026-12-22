module

public import PaperLib.Combinatorics.Polytope.CubeCover.Basic
public import PaperLib.LinearAlgebra.Matrix.BangSign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplane Covers, Essential Covers, and Skew Covers of the Sign Hypercube

This module develops the theory of hyperplane covers, essential covers, and skew covers of the
sign hypercube $\{\pm 1\}^\iota \subseteq \mathbb{R}^\iota$, together with Bang's $\ell_\infty$
plank corollary for matrices:

1. **Sign-cube vertices (`SignCube`)**: `SignCube.vertex` embeds `ι → Bool` into `ι → ℝ` via
   `true ↦ 1`, `false ↦ -1`, matching `Matrix.bangSignVec` and the affine transformation
   `2 * PaperLib.BooleanCube.vertex x - 1`, alongside the predicate `SignCube.IsSignVec`.
2. **Hyperplane covers and essential covers (`SignCube`)**: `SignCube.IsHyperplaneCover` and
   `SignCube.IsEssentialCover`, complete equivalence APIs under row scaling, row/column
   relabeling, hyperplane parametrization invariance (`SignCube.isEssentialCover_of_hyperplane_eq`),
   and exact affine equivalence with `PaperLib.BooleanCube` covers
   (`SignCube.isHyperplaneCover_iff_booleanCube`, `SignCube.isEssentialCover_iff_booleanCube`).
3. **Linial–Radhakrishnan bounds on $\{\pm 1\}^\iota$**: row-support bound
   `SignCube.card_rowSupport_le_two_mul_sub_two` and quadratic cover lower bound
   `SignCube.card_le_two_mul_sq_of_isEssentialCover`, transferred directly from
   `PaperLib.Combinatorics.Polytope.CubeCover.Basic`.
4. **Skew covers of $\{\pm 1\}^\iota$ (`SignCube`)**: `SignCube.IsSkewCover` (hyperplane covers
   in which every variable appears with nonzero coefficient in every hyperplane), extraction of a
   minimal essential subcover (`SignCube.exists_minimal_isEssentialCover_of_isSkewCover`), the
   linear lower bound $|\iota| \le 2|\kappa|$ (`SignCube.card_le_two_mul_card_of_isSkewCover`,
   `SignCube.half_card_le_of_isSkewCover`), and the tight $(n + 1)$-hyperplane sum construction
   `SignCube.isSkewCover_sum_const`.
5. **Bang's $\ell_\infty$ plank corollary (`Matrix`)**:
   `Matrix.exists_linf_le_and_abs_dotProduct_sub_ge`, producing a bounded vector `y` with
   `‖y‖_∞ ≤ B` separated by at least `θ` from every hyperplane `⟨V i, x⟩ = μ i`, together with
   non-vacuity and sharpness witnesses for essential covers, skew covers, and Bang's $\ell_\infty$
   bound.

## Main declarations

- `SignCube.vertex`, `SignCube.IsSignVec`: $\{\pm 1\}^\iota$ vertex embedding and predicate.
- `SignCube.IsHyperplaneCover`, `SignCube.IsEssentialCover`: hyperplane covers and essential covers
  of $\{\pm 1\}^\iota$, scaling and relabeling invariance,
  `SignCube.isEssentialCover_of_hyperplane_eq`, and `SignCube.isEssentialCover_iff_booleanCube`.
- `SignCube.card_rowSupport_le_two_mul_sub_two`, `SignCube.card_rowSupport_le_two_mul`,
  `SignCube.card_le_two_mul_mul_sub_one_of_isEssentialCover`,
  `SignCube.card_le_two_mul_sq_of_isEssentialCover`: Linial–Radhakrishnan bounds on
  $\{\pm 1\}^\iota$.
- `SignCube.IsSkewCover`, `SignCube.exists_minimal_isEssentialCover_of_isSkewCover`,
  `SignCube.card_le_two_mul_card_of_isSkewCover`, `SignCube.half_card_le_of_isSkewCover`,
  `SignCube.isSkewCover_sum_const`: skew covers, minimal essential subcover extraction, $n / 2$
  lower bound, and $(n + 1)$-hyperplane upper-bound witness.
- `Matrix.exists_linf_le_and_abs_dotProduct_sub_ge`: Bang's $\ell_\infty$ plank corollary.
- `SignCube.exists_isEssentialCover_fin_two`, `SignCube.exists_not_isEssentialCover_fin_two`,
  `SignCube.exists_isSkewCover_fin_two`, `SignCube.exists_not_isSkewCover_fin_two`,
  `SignCube.not_isSkewCover_fin_one_fin_three`, `Matrix.exists_bang_linf_witness_fin2_fin9`,
  `Matrix.exists_not_bang_linf_sharpness_fin2`: non-vacuity and sharpness witnesses.

## References

* Lisa Sauermann, Zixuan Xu, *Essential covers of the hypercube require many hyperplanes*,
  arXiv:2310.05775 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SignCube

open PaperLib

/-! ### Vertices of the Sign Hypercube $\{\pm 1\}^\iota$ -/

section Vertices

variable {ι : Type*}

/-- Canonical vertex embedding $\{\pm 1\}^\iota \hookrightarrow \mathbb{R}^\iota$ sending `true`
to `1` and `false` to `-1`. -/
def vertex (x : ι → Bool) : ι → ℝ :=
  fun j ↦ if x j then 1 else -1

/-- Definitional unfolding of `SignCube.vertex`. -/
lemma vertex_def (x : ι → Bool) :
    vertex x = fun j ↦ if x j then 1 else -1 := rfl

/-- Coordinatewise evaluation of `SignCube.vertex`. -/
@[simp, grind =]
lemma vertex_apply (x : ι → Bool) (j : ι) :
    vertex x j = if x j then 1 else -1 := rfl

/-- The all-`true` configuration maps to the all-ones vector under `SignCube.vertex`. -/
@[simp]
lemma vertex_true : vertex (fun _ : ι ↦ true) = 1 := by
  ext j; simp

/-- The all-`false` configuration maps to the all-minus-ones vector under `SignCube.vertex`. -/
@[simp]
lemma vertex_false : vertex (fun _ : ι ↦ false) = -1 := by
  ext j; simp

/-- `SignCube.vertex` coincides with `Matrix.bangSignVec` over `ℝ`. -/
lemma vertex_eq_bangSignVec (x : ι → Bool) :
    vertex x = Matrix.bangSignVec x := by
  ext j
  rw [vertex_apply, Matrix.bangSignVec_apply]

/-- Affine correspondence between the $\{\pm 1\}^\iota$ and $\{0, 1\}^\iota$ cube embeddings:
`SignCube.vertex x j = 2 * PaperLib.BooleanCube.vertex x j - 1`. -/
lemma vertex_eq_two_mul_booleanCube_sub_one (x : ι → Bool) (j : ι) :
    vertex x j = 2 * BooleanCube.vertex x j - 1 := by
  rw [vertex_apply, BooleanCube.vertex_apply]
  cases x j <;> norm_num

/-- `SignCube.vertex` is injective. -/
lemma vertex_injective : Function.Injective (vertex (ι := ι)) := by
  intro x y hxy
  ext j
  have hj := congr_fun hxy j
  cases hx : x j <;> cases hy : y j
  · rfl
  · simp only [vertex_apply, hx, hy] at hj; norm_num at hj
  · simp only [vertex_apply, hx, hy] at hj; norm_num at hj
  · rfl

/-- Every coordinate of `SignCube.vertex x` squares to `1`. -/
@[grind =]
lemma vertex_sq (x : ι → Bool) (j : ι) : vertex x j ^ 2 = 1 := by
  cases hx : x j <;> simp [hx]

/-- Every coordinate of `SignCube.vertex x` multiplies with itself to `1`. -/
@[grind =]
lemma vertex_mul_self (x : ι → Bool) (j : ι) : vertex x j * vertex x j = 1 := by
  cases hx : x j <;> simp [hx]

/-- Every coordinate of `SignCube.vertex x` has absolute value `1`. -/
@[grind =]
lemma abs_vertex (x : ι → Bool) (j : ι) : |vertex x j| = 1 := by
  cases hx : x j <;> simp [hx]

/-- Every coordinate of `SignCube.vertex x` lies in `{1, -1}`. -/
lemma vertex_eq_one_or_neg_one (x : ι → Bool) (j : ι) : vertex x j = 1 ∨ vertex x j = -1 := by
  cases hx : x j <;> simp [hx]

/-- Predicate characterizing real vectors belonging to the sign hypercube $\{\pm 1\}^\iota$. -/
def IsSignVec (x : ι → ℝ) : Prop :=
  ∀ j : ι, x j = 1 ∨ x j = -1

/-- Definitional unfolding of `SignCube.IsSignVec`. -/
lemma isSignVec_def (x : ι → ℝ) :
    IsSignVec x = (∀ j : ι, x j = 1 ∨ x j = -1) := rfl

/-- Membership characterization for `SignCube.IsSignVec`. -/
@[simp, grind =]
lemma isSignVec_iff (x : ι → ℝ) :
    IsSignVec x ↔ ∀ j : ι, x j = 1 ∨ x j = -1 := Iff.rfl

/-- Every `SignCube.vertex` satisfies `SignCube.IsSignVec`. -/
lemma isSignVec_vertex (x : ι → Bool) : IsSignVec (vertex x) :=
  fun j ↦ vertex_eq_one_or_neg_one x j

/-- A real vector lies in $\{\pm 1\}^\iota$ if and only if it is the image of some
`b : ι → Bool` under `SignCube.vertex`. -/
lemma isSignVec_iff_exists_vertex (x : ι → ℝ) :
    IsSignVec x ↔ ∃ b : ι → Bool, vertex b = x := by
  classical
  refine ⟨fun hx ↦ ⟨fun j ↦ decide (x j = 1), funext fun j ↦ ?_⟩, ?_⟩
  · rcases hx j with h1 | hneg1
    · simp [h1]
    · simp [hneg1]
      norm_num
  · rintro ⟨b, rfl⟩
    exact isSignVec_vertex b

end Vertices

/-! ### Hyperplane Covers and Essential Covers of $\{\pm 1\}^\iota$ -/

section Covers

variable {ι κ : Type*} [Fintype ι]

/-- A family of hyperplanes $\langle v_i, x \rangle = \mu_i$ ($i \in \kappa$) forms a **hyperplane
cover** of $\{\pm 1\}^\iota$ if every vertex $x \in \{\pm 1\}^\iota$ satisfies at least one
equation. -/
def IsHyperplaneCover (v : κ → ι → ℝ) (μ : κ → ℝ) : Prop :=
  ∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i

/-- Definitional unfolding of `SignCube.IsHyperplaneCover`. -/
lemma isHyperplaneCover_def (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsHyperplaneCover v μ = (∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i) := rfl

/-- Characterization of `SignCube.IsHyperplaneCover`. -/
@[simp, grind =]
lemma isHyperplaneCover_iff (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsHyperplaneCover v μ ↔ ∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i := Iff.rfl

/-- Characterization of `SignCube.IsHyperplaneCover` in terms of `SignCube.IsSignVec`. -/
lemma isHyperplaneCover_iff_forall_isSignVec (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsHyperplaneCover v μ ↔ ∀ x : ι → ℝ, IsSignVec x → ∃ i : κ, v i ⬝ᵥ x = μ i := by
  refine ⟨fun h x hx ↦ ?_, fun h b ↦ h (vertex b) (isSignVec_vertex b)⟩
  obtain ⟨b, rfl⟩ := (isSignVec_iff_exists_vertex x).mp hx
  exact h b

/-- Every vertex of $\{\pm 1\}^\iota$ is covered by a hyperplane cover. -/
lemma IsHyperplaneCover.exists_dotProduct_eq {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsHyperplaneCover v μ) (x : ι → Bool) :
    ∃ i : κ, v i ⬝ᵥ vertex x = μ i := h x

/-- Any hyperplane cover of $\{\pm 1\}^\iota$ has a nonempty index type `κ`. -/
lemma IsHyperplaneCover.nonempty_rows {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsHyperplaneCover v μ) : Nonempty κ :=
  let ⟨i, _⟩ := h (fun _ ↦ false)
  ⟨i⟩

/-- Rescaling each hyperplane equation by a nonzero scalar `c i ≠ 0` preserves
`SignCube.IsHyperplaneCover`. -/
lemma isHyperplaneCover_smul_iff (v : κ → ι → ℝ) (μ : κ → ℝ) {c : κ → ℝ}
    (hc : ∀ i : κ, c i ≠ 0) :
    IsHyperplaneCover (fun i ↦ c i • v i) (fun i ↦ c i * μ i) ↔ IsHyperplaneCover v μ := by
  simp only [isHyperplaneCover_iff, smul_dotProduct, smul_eq_mul]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h x
    exact ⟨i, (mul_right_inj' (hc i)).mp hi⟩
  · obtain ⟨i, hi⟩ := h x
    exact ⟨i, by rw [hi]⟩

/-- Reindexing the hyperplane index `κ` via an equivalence preserves
`SignCube.IsHyperplaneCover`. -/
lemma isHyperplaneCover_relabelRows_iff {κ' : Type*} (v : κ → ι → ℝ) (μ : κ → ℝ) (e : κ' ≃ κ) :
    IsHyperplaneCover (fun i ↦ v (e i)) (μ ∘ e) ↔ IsHyperplaneCover v μ := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨i', hi'⟩ := h x
    exact ⟨e i', hi'⟩
  · obtain ⟨i, hi⟩ := h x
    exact ⟨e.symm i, by simpa using hi⟩

private lemma dotProduct_relabelCols {ι' : Type*} [Fintype ι']
    (u : ι → ℝ) (x : ι' → Bool) (e : ι' ≃ ι) :
    (fun j ↦ u (e j)) ⬝ᵥ vertex x = u ⬝ᵥ vertex (x ∘ e.symm) := by
  simp only [dotProduct]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (e.sum_comp (fun j ↦ u j * vertex (x ∘ e.symm) j))
  simp

/-- Reindexing the coordinate index `ι` via an equivalence preserves
`SignCube.IsHyperplaneCover`. -/
lemma isHyperplaneCover_relabelCols_iff {ι' : Type*} [Fintype ι']
    (v : κ → ι → ℝ) (μ : κ → ℝ) (e : ι' ≃ ι) :
    IsHyperplaneCover (fun i j ↦ v i (e j)) μ ↔ IsHyperplaneCover v μ := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h (x ∘ e)
    refine ⟨i, ?_⟩
    rw [← hi, dotProduct_relabelCols]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  · obtain ⟨i, hi⟩ := h (x ∘ e.symm)
    exact ⟨i, (dotProduct_relabelCols (v i) x e).trans hi⟩

private lemma dotProduct_vertex_eq_iff_booleanCube (u : ι → ℝ) (μ : ℝ) (x : ι → Bool) :
    u ⬝ᵥ vertex x = μ ↔ u ⬝ᵥ BooleanCube.vertex x = (μ + ∑ j : ι, u j) / 2 := by
  have hdot : u ⬝ᵥ vertex x = 2 * (u ⬝ᵥ BooleanCube.vertex x) - ∑ j : ι, u j := by
    simp only [dotProduct, vertex_eq_two_mul_booleanCube_sub_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  constructor <;> intro h <;> linarith

/-- Exact affine equivalence between hyperplane covers of $\{\pm 1\}^\iota$ and hyperplane covers
of $\{0, 1\}^\iota$. -/
lemma isHyperplaneCover_iff_booleanCube (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsHyperplaneCover v μ ↔
      BooleanCube.IsHyperplaneCover v (fun i ↦ (μ i + ∑ j : ι, v i j) / 2) := by
  rw [isHyperplaneCover_iff, BooleanCube.isHyperplaneCover_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h x
    exact ⟨i, (dotProduct_vertex_eq_iff_booleanCube (v i) (μ i) x).mp hi⟩
  · obtain ⟨i, hi⟩ := h x
    exact ⟨i, (dotProduct_vertex_eq_iff_booleanCube (v i) (μ i) x).mpr hi⟩

/-- A family of hyperplanes $\langle v_i, x \rangle = \mu_i$ ($i \in \kappa$) forms an **essential
cover** of $\{\pm 1\}^\iota$ if it covers every vertex (E1), every coordinate appears in at least
one hyperplane (E2), and no hyperplane is redundant (E3). -/
def IsEssentialCover (v : κ → ι → ℝ) (μ : κ → ℝ) : Prop :=
  IsHyperplaneCover v μ ∧
    (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
    (∀ i : κ, ∃ x : ι → Bool,
      v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i')

/-- Definitional unfolding of `SignCube.IsEssentialCover`. -/
lemma isEssentialCover_def (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ = (IsHyperplaneCover v μ ∧
      (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
      (∀ i : κ, ∃ x : ι → Bool,
        v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i')) := rfl

/-- Expanded characterization of `SignCube.IsEssentialCover` into (E1)–(E3). -/
lemma isEssentialCover_iff (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ ↔
      (∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i) ∧
      (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
      (∀ i : κ, ∃ x : ι → Bool,
        v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i') :=
  Iff.rfl

/-- Characterization of `SignCube.IsEssentialCover` in terms of `SignCube.IsSignVec`. -/
lemma isEssentialCover_iff_forall_isSignVec (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ ↔
      (∀ x : ι → ℝ, IsSignVec x → ∃ i : κ, v i ⬝ᵥ x = μ i) ∧
      (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
      (∀ i : κ, ∃ x : ι → ℝ, IsSignVec x ∧
        v i ⬝ᵥ x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ x ≠ μ i') := by
  rw [isEssentialCover_iff, ← isHyperplaneCover_iff, isHyperplaneCover_iff_forall_isSignVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := h i
    exact ⟨vertex b, isSignVec_vertex b, hb1, hb2⟩
  · obtain ⟨x, hx, hx1, hx2⟩ := h i
    obtain ⟨b, rfl⟩ := (isSignVec_iff_exists_vertex x).mp hx
    exact ⟨b, hx1, hx2⟩

/-- An essential cover is in particular a hyperplane cover (E1). -/
lemma IsEssentialCover.isHyperplaneCover {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) : IsHyperplaneCover v μ := h.1

/-- Every coordinate appears with a nonzero coefficient in some hyperplane of an essential cover
(E2). -/
lemma IsEssentialCover.exists_entry_ne_zero {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (j : ι) : ∃ i : κ, v i j ≠ 0 := h.2.1 j

/-- Every hyperplane in an essential cover uniquely covers at least one vertex of $\{\pm 1\}^\iota$
(E3). -/
lemma IsEssentialCover.exists_unique_vertex {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (i : κ) :
    ∃ x : ι → Bool, v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i' :=
  h.2.2 i

/-- Any essential cover of $\{\pm 1\}^\iota$ has a nonempty index type `κ`. -/
lemma IsEssentialCover.nonempty_rows {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) : Nonempty κ :=
  h.isHyperplaneCover.nonempty_rows

/-- Exact affine equivalence between essential covers of $\{\pm 1\}^\iota$ and essential covers
of $\{0, 1\}^\iota$. -/
lemma isEssentialCover_iff_booleanCube (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ ↔ BooleanCube.IsEssentialCover v (fun i ↦ (μ i + ∑ j : ι, v i j) / 2) := by
  rw [isEssentialCover_iff, BooleanCube.isEssentialCover_iff]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · simpa only [isHyperplaneCover_iff, BooleanCube.isHyperplaneCover_iff] using
      isHyperplaneCover_iff_booleanCube v μ
  · refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨x, hxi, huniq⟩ := h i
      refine ⟨x, (dotProduct_vertex_eq_iff_booleanCube (v i) (μ i) x).mp hxi, fun i' hi' hEq ↦ ?_⟩
      exact huniq i' hi' ((dotProduct_vertex_eq_iff_booleanCube (v i') (μ i') x).mpr hEq)
    · obtain ⟨x, hxi, huniq⟩ := h i
      refine ⟨x, (dotProduct_vertex_eq_iff_booleanCube (v i) (μ i) x).mpr hxi, fun i' hi' hEq ↦ ?_⟩
      exact huniq i' hi' ((dotProduct_vertex_eq_iff_booleanCube (v i') (μ i') x).mp hEq)

/-- When `ι` is nonempty, every hyperplane in an essential cover of $\{\pm 1\}^\iota$ has
nonempty support. -/
lemma IsEssentialCover.rowSupport_nonempty [Nonempty ι] {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (i : κ) : (BooleanCube.rowSupport v i).Nonempty :=
  ((isEssentialCover_iff_booleanCube v μ).mp h).rowSupport_nonempty i

/-- Any essential cover of $\{\pm 1\}^\iota$ for nonempty `ι` requires at least `2` hyperplanes. -/
lemma IsEssentialCover.two_le_card_of_nonempty [Nonempty ι] [Fintype κ] {v : κ → ι → ℝ}
    {μ : κ → ℝ} (h : IsEssentialCover v μ) : 2 ≤ Fintype.card κ :=
  ((isEssentialCover_iff_booleanCube v μ).mp h).two_le_card_of_nonempty

/-- Rescaling each hyperplane equation by a nonzero scalar `c i ≠ 0` preserves
`SignCube.IsEssentialCover`. -/
lemma isEssentialCover_smul_iff (v : κ → ι → ℝ) (μ : κ → ℝ) {c : κ → ℝ}
    (hc : ∀ i : κ, c i ≠ 0) :
    IsEssentialCover (fun i ↦ c i • v i) (fun i ↦ c i * μ i) ↔ IsEssentialCover v μ := by
  rw [isEssentialCover_iff, isEssentialCover_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simpa only [isHyperplaneCover_iff] using isHyperplaneCover_smul_iff v μ hc
  · refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h j
      exact ⟨i, right_ne_zero_of_mul hi⟩
    · obtain ⟨i, hi⟩ := h j
      exact ⟨i, mul_ne_zero (hc i) hi⟩
  · refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨x, hx1, hx2⟩ := h i
      refine ⟨x, (mul_right_inj' (hc i)).mp (by simpa [smul_dotProduct, smul_eq_mul] using hx1),
        fun i' hi' hEq ↦ ?_⟩
      exact hx2 i' hi' (by simp [smul_dotProduct, smul_eq_mul, hEq])
    · obtain ⟨x, hx1, hx2⟩ := h i
      refine ⟨x, by simp [smul_dotProduct, smul_eq_mul, hx1], fun i' hi' hEq ↦ ?_⟩
      exact hx2 i' hi'
        ((mul_right_inj' (hc i')).mp (by simpa [smul_dotProduct, smul_eq_mul] using hEq))

/-- Reindexing the hyperplane index `κ` via an equivalence preserves
`SignCube.IsEssentialCover`. -/
lemma isEssentialCover_relabelRows_iff {κ' : Type*} (v : κ → ι → ℝ) (μ : κ → ℝ) (e : κ' ≃ κ) :
    IsEssentialCover (fun i ↦ v (e i)) (μ ∘ e) ↔ IsEssentialCover v μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨(isHyperplaneCover_relabelRows_iff v μ e).mp h.1, fun j ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i', hi'⟩ := h.2.1 j
      exact ⟨e i', hi'⟩
    · obtain ⟨x, hx1, hx2⟩ := h.2.2 (e.symm i)
      refine ⟨x, by simpa using hx1, fun i' hi' ↦ ?_⟩
      have hne : e.symm i' ≠ e.symm i := fun h' ↦ hi' (e.symm.injective h')
      simpa using hx2 (e.symm i') hne
  · refine ⟨(isHyperplaneCover_relabelRows_iff v μ e).mpr h.1, fun j ↦ ?_, fun i' ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h.2.1 j
      exact ⟨e.symm i, by simpa using hi⟩
    · obtain ⟨x, hx1, hx2⟩ := h.2.2 (e i')
      refine ⟨x, hx1, fun j' hj' ↦ hx2 (e j') (fun h' ↦ hj' (e.injective h'))⟩

/-- Reindexing the coordinate index `ι` via an equivalence preserves
`SignCube.IsEssentialCover`. -/
lemma isEssentialCover_relabelCols_iff {ι' : Type*} [Fintype ι']
    (v : κ → ι → ℝ) (μ : κ → ℝ) (e : ι' ≃ ι) :
    IsEssentialCover (fun i j ↦ v i (e j)) μ ↔ IsEssentialCover v μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨(isHyperplaneCover_relabelCols_iff v μ e).mp h.1, fun j ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h.2.1 (e.symm j)
      exact ⟨i, by simpa using hi⟩
    · obtain ⟨x, hx1, hx2⟩ := h.2.2 i
      refine ⟨x ∘ e.symm, (dotProduct_relabelCols (v i) x e).symm.trans hx1, fun i' hi' ↦ ?_⟩
      rw [← dotProduct_relabelCols]
      exact hx2 i' hi'
  · refine ⟨(isHyperplaneCover_relabelCols_iff v μ e).mpr h.1, fun j' ↦ h.2.1 (e j'), fun i ↦ ?_⟩
    obtain ⟨x, hx1, hx2⟩ := h.2.2 i
    refine ⟨x ∘ e, ?_, fun i' hi' ↦ ?_⟩
    · rw [dotProduct_relabelCols, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact hx1
    · rw [dotProduct_relabelCols, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact hx2 i' hi'

private lemma eq_smul_of_hyperplane_eq {u u' : ι → ℝ} {a a' : ℝ}
    (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : {x : ι → ℝ | u ⬝ᵥ x = a} = {x : ι → ℝ | u' ⬝ᵥ x = a'}) :
    ∃ c : ℝ, c ≠ 0 ∧ u' = c • u ∧ a' = c * a := by
  classical
  have hne : ∃ j₀ : ι, u j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne
  let x₀ : ι → ℝ := Pi.single j₀ (a / u j₀)
  have hx₀u : u ⬝ᵥ x₀ = a := by
    simp [x₀, dotProduct, Pi.single_apply, mul_div_cancel₀ _ hj₀]
  have hx₀mem : x₀ ∈ {x : ι → ℝ | u' ⬝ᵥ x = a'} := by
    rw [← h]
    exact hx₀u
  have hx₀u' : u' ⬝ᵥ x₀ = a' := hx₀mem
  let c : ℝ := u' j₀ / u j₀
  have hu'_eq : u' = c • u := by
    ext j
    let y : ι → ℝ := u j₀ • Pi.single j (1 : ℝ) - u j • Pi.single j₀ (1 : ℝ)
    have hyu : u ⬝ᵥ y = 0 := by
      simp [y, dotProduct_sub]
      ring
    have hyx₀ : u ⬝ᵥ (x₀ + y) = a := by
      rw [dotProduct_add, hx₀u, hyu, add_zero]
    have hymem : x₀ + y ∈ {x : ι → ℝ | u' ⬝ᵥ x = a'} := by
      rw [← h]
      exact hyx₀
    have hyu' : u' ⬝ᵥ y = 0 := by
      have hsum : u' ⬝ᵥ (x₀ + y) = a' := hymem
      rw [dotProduct_add, hx₀u'] at hsum
      linarith
    have hlin : u j₀ * u' j - u j * u' j₀ = 0 := by
      simpa [y, dotProduct_sub, smul_dotProduct, Pi.single_apply, mul_comm] using hyu'
    have hmul : u' j * u j₀ = u' j₀ * u j := by linarith
    simp only [Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_eq_mul_div, eq_div_iff hj₀, hmul]
  have hc : c ≠ 0 := by
    intro hc0
    apply hu'
    rw [hu'_eq, hc0, zero_smul]
  refine ⟨c, hc, hu'_eq, ?_⟩
  rw [← hx₀u', hu'_eq, smul_dotProduct, smul_eq_mul, hx₀u]

/-- Parametrization invariance of `SignCube.IsEssentialCover`: if two families of nonzero normal
vectors define the exact same affine hyperplanes in $\mathbb{R}^\iota$, then one forms an essential
cover of $\{\pm 1\}^\iota$ if and only if the other does. -/
lemma isEssentialCover_of_hyperplane_eq {v w : κ → ι → ℝ} {μ ν : κ → ℝ}
    (hv : ∀ i : κ, v i ≠ 0) (hw : ∀ i : κ, w i ≠ 0)
    (h : ∀ i : κ, {x : ι → ℝ | v i ⬝ᵥ x = μ i} = {x : ι → ℝ | w i ⬝ᵥ x = ν i}) :
    IsEssentialCover v μ ↔ IsEssentialCover w ν := by
  have hprop : ∀ i : κ, ∃ c : ℝ, c ≠ 0 ∧ w i = c • v i ∧ ν i = c * μ i :=
    fun i ↦ eq_smul_of_hyperplane_eq (hv i) (hw i) (h i)
  choose c hc hw_eq hν_eq using hprop
  have hw_fun : w = fun i ↦ c i • v i := funext hw_eq
  have hν_fun : ν = fun i ↦ c i * μ i := funext hν_eq
  rw [hw_fun, hν_fun]
  exact (isEssentialCover_smul_iff v μ hc).symm

end Covers

/-! ### Linial–Radhakrishnan Bounds on $\{\pm 1\}^\iota$ -/

section SupportBound

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Linial–Radhakrishnan Support Bound** on $\{\pm 1\}^\iota$ (sharp form): in any essential
cover `(v, μ)` of $\{\pm 1\}^\iota$ by `κ` hyperplanes, every hyperplane has support size at most
`2 * |κ| - 2`. -/
theorem card_rowSupport_le_two_mul_sub_two {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (i : κ) :
    (BooleanCube.rowSupport v i).card ≤ 2 * Fintype.card κ - 2 :=
  BooleanCube.card_rowSupport_le_two_mul_sub_two ((isEssentialCover_iff_booleanCube v μ).mp h) i

/-- **Linial–Radhakrishnan Support Bound** on $\{\pm 1\}^\iota$: in any essential cover `(v, μ)`
of $\{\pm 1\}^\iota$ by `κ` hyperplanes, every hyperplane has support size at most `2 * |κ|`. -/
theorem card_rowSupport_le_two_mul {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (i : κ) :
    (BooleanCube.rowSupport v i).card ≤ 2 * Fintype.card κ :=
  (card_rowSupport_le_two_mul_sub_two h i).trans (Nat.sub_le _ _)

/-- **Linial–Radhakrishnan Quadratic Lower Bound** on $\{\pm 1\}^\iota$ (sharp form): any
essential cover of $\{\pm 1\}^\iota$ by `κ` hyperplanes satisfies
`|ι| ≤ 2 * |κ| * (|κ| - 1)`. -/
theorem card_le_two_mul_mul_sub_one_of_isEssentialCover {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) :
    Fintype.card ι ≤ 2 * Fintype.card κ * (Fintype.card κ - 1) :=
  BooleanCube.card_le_two_mul_mul_sub_one_of_isEssentialCover
    ((isEssentialCover_iff_booleanCube v μ).mp h)

/-- **Linial–Radhakrishnan $\Omega(\sqrt{n})$ Lower Bound** on $\{\pm 1\}^\iota$: any essential
cover of $\{\pm 1\}^\iota$ by `κ` hyperplanes satisfies `|ι| ≤ 2 * |κ| ^ 2`. -/
theorem card_le_two_mul_sq_of_isEssentialCover {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) :
    Fintype.card ι ≤ 2 * Fintype.card κ ^ 2 :=
  BooleanCube.card_le_two_mul_sq_of_isEssentialCover ((isEssentialCover_iff_booleanCube v μ).mp h)

end SupportBound

/-! ### Skew Covers of $\{\pm 1\}^\iota$ -/

section SkewCovers

variable {ι κ : Type*} [Fintype ι]

/-- A family of hyperplanes $\langle v_i, x \rangle = \mu_i$ ($i \in \kappa$) forms a **skew cover**
of $\{\pm 1\}^\iota$ if it covers every vertex of $\{\pm 1\}^\iota$ and every normal vector `v i`
has full support ($v_{ij} \neq 0$ for all $i, j$). -/
def IsSkewCover (v : κ → ι → ℝ) (μ : κ → ℝ) : Prop :=
  IsHyperplaneCover v μ ∧ ∀ i : κ, ∀ j : ι, v i j ≠ 0

/-- Definitional unfolding of `SignCube.IsSkewCover`. -/
lemma isSkewCover_def (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsSkewCover v μ = (IsHyperplaneCover v μ ∧ ∀ i : κ, ∀ j : ι, v i j ≠ 0) := rfl

/-- Characterization of `SignCube.IsSkewCover`. -/
@[simp, grind =]
lemma isSkewCover_iff (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsSkewCover v μ ↔ IsHyperplaneCover v μ ∧ ∀ i : κ, ∀ j : ι, v i j ≠ 0 := Iff.rfl

/-- Every skew cover is a hyperplane cover. -/
lemma IsSkewCover.isHyperplaneCover {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsSkewCover v μ) : IsHyperplaneCover v μ := h.1

/-- Every entry of the normal matrix in a skew cover is nonzero. -/
lemma IsSkewCover.entry_ne_zero {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsSkewCover v μ) (i : κ) (j : ι) : v i j ≠ 0 := h.2 i j

/-- Any skew cover of $\{\pm 1\}^\iota$ has a nonempty index type `κ`. -/
lemma IsSkewCover.nonempty_rows {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsSkewCover v μ) : Nonempty κ :=
  h.isHyperplaneCover.nonempty_rows

/-- Rescaling each hyperplane equation by a nonzero scalar `c i ≠ 0` preserves
`SignCube.IsSkewCover`. -/
lemma isSkewCover_smul_iff (v : κ → ι → ℝ) (μ : κ → ℝ) {c : κ → ℝ}
    (hc : ∀ i : κ, c i ≠ 0) :
    IsSkewCover (fun i ↦ c i • v i) (fun i ↦ c i * μ i) ↔ IsSkewCover v μ := by
  rw [isSkewCover_iff, isSkewCover_iff, isHyperplaneCover_smul_iff v μ hc]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · exact right_ne_zero_of_mul (h i j)
  · exact mul_ne_zero (hc i) (h i j)

/-- Reindexing the hyperplane index `κ` via an equivalence preserves `SignCube.IsSkewCover`. -/
lemma isSkewCover_relabelRows_iff {κ' : Type*} (v : κ → ι → ℝ) (μ : κ → ℝ) (e : κ' ≃ κ) :
    IsSkewCover (fun i ↦ v (e i)) (μ ∘ e) ↔ IsSkewCover v μ := by
  rw [isSkewCover_iff, isSkewCover_iff, isHyperplaneCover_relabelRows_iff v μ e]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i' j ↦ h (e i') j⟩
  simpa using h (e.symm i) j

/-- Reindexing the coordinate index `ι` via an equivalence preserves `SignCube.IsSkewCover`. -/
lemma isSkewCover_relabelCols_iff {ι' : Type*} [Fintype ι']
    (v : κ → ι → ℝ) (μ : κ → ℝ) (e : ι' ≃ ι) :
    IsSkewCover (fun i j ↦ v i (e j)) μ ↔ IsSkewCover v μ := by
  rw [isSkewCover_iff, isSkewCover_iff, isHyperplaneCover_relabelCols_iff v μ e]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j' ↦ h i (e j')⟩
  simpa using h i (e.symm j)

/-- Any skew cover `(v, μ)` of $\{\pm 1\}^\iota$ contains a nonempty finite minimal subcollection
`I : Finset κ` forming an essential cover of $\{\pm 1\}^\iota$. -/
theorem exists_minimal_isEssentialCover_of_isSkewCover {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsSkewCover v μ) :
    ∃ I : Finset κ, I.Nonempty ∧
      IsEssentialCover (fun i : I ↦ v i.val) (fun i : I ↦ μ i.val) := by
  classical
  let S₀ : Finset κ :=
    Finset.univ.image (fun x : ι → Bool ↦ Classical.choose (h.isHyperplaneCover x))
  let covers : Finset (Finset κ) :=
    S₀.powerset.filter (fun S ↦ IsHyperplaneCover (fun i : S ↦ v i.val) (fun i : S ↦ μ i.val))
  have hS₀_mem : S₀ ∈ covers := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.refl _, fun x ↦ ?_⟩
    have hi_mem : Classical.choose (h.isHyperplaneCover x) ∈ S₀ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact ⟨⟨_, hi_mem⟩, Classical.choose_spec (h.isHyperplaneCover x)⟩
  obtain ⟨I, hI_mem, hI_min⟩ := covers.exists_min_image Finset.card ⟨S₀, hS₀_mem⟩
  have hI_sub : I ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
  have hI_cov : IsHyperplaneCover (fun i : I ↦ v i.val) (fun i : I ↦ μ i.val) :=
    (Finset.mem_filter.mp hI_mem).2
  obtain ⟨i₀⟩ := hI_cov.nonempty_rows
  have hI_ne : I.Nonempty := ⟨i₀.val, i₀.property⟩
  refine ⟨I, hI_ne, hI_cov, fun j ↦ ⟨i₀, h.entry_ne_zero i₀.val j⟩, fun i ↦ ?_⟩
  by_contra hred
  push Not at hred
  let I' : Finset κ := I.erase i.val
  have hI'_mem : I' ∈ covers := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.erase_subset i.val I).trans hI_sub, fun x ↦ ?_⟩
    obtain ⟨i₁, hi₁⟩ := hI_cov x
    by_cases heq : i₁ = i
    · subst heq
      obtain ⟨i', hi'ne, hi'cov⟩ := hred x hi₁
      have hi'_mem : i'.val ∈ I' :=
        Finset.mem_erase.mpr ⟨fun h1 ↦ hi'ne (Subtype.ext h1), i'.property⟩
      exact ⟨⟨i'.val, hi'_mem⟩, hi'cov⟩
    · have hi₁_mem : i₁.val ∈ I' :=
        Finset.mem_erase.mpr ⟨fun h1 ↦ heq (Subtype.ext h1), i₁.property⟩
      exact ⟨⟨i₁.val, hi₁_mem⟩, hi₁⟩
  have hle : I.card ≤ I'.card := hI_min I' hI'_mem
  have hlt : I'.card < I.card := Finset.card_erase_lt_of_mem i.property
  omega

/-- Any skew cover of $\{\pm 1\}^\iota$ by `κ` hyperplanes satisfies `|ι| ≤ 2 * |κ|`. -/
theorem card_le_two_mul_card_of_isSkewCover [Fintype κ] {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsSkewCover v μ) :
    Fintype.card ι ≤ 2 * Fintype.card κ := by
  obtain ⟨I, ⟨i₀, hi₀⟩, hI_ess⟩ := exists_minimal_isEssentialCover_of_isSkewCover h
  let i₀' : I := ⟨i₀, hi₀⟩
  have hsupp : BooleanCube.rowSupport (fun i : I ↦ v i.val) i₀' = Finset.univ := by
    ext j
    simp only [BooleanCube.mem_rowSupport_iff, Finset.mem_univ, iff_true]
    exact h.entry_ne_zero i₀ j
  have hbound := card_rowSupport_le_two_mul hI_ess i₀'
  rw [hsupp, Finset.card_univ, Fintype.card_coe] at hbound
  exact hbound.trans (Nat.mul_le_mul_left 2 (Finset.card_le_univ I))

/-- Any skew cover of $\{\pm 1\}^\iota$ by `κ` hyperplanes requires at least `|ι| / 2`
hyperplanes. -/
theorem half_card_le_of_isSkewCover [Fintype κ] {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsSkewCover v μ) :
    (Fintype.card ι : ℝ) / 2 ≤ (Fintype.card κ : ℝ) := by
  have hle : (Fintype.card ι : ℝ) ≤ 2 * (Fintype.card κ : ℝ) := by
    exact_mod_cast card_le_two_mul_card_of_isSkewCover h
  linarith

/-- For every `n : ℕ`, the `n + 1` hyperplanes $\sum_{j = 0}^{n - 1} x_j = n - 2t$
(`0 ≤ t ≤ n`) form a skew cover of $\{\pm 1\}^n$. -/
theorem isSkewCover_sum_const (n : ℕ) :
    IsSkewCover (fun (_ : Fin (n + 1)) (_ : Fin n) ↦ (1 : ℝ))
      (fun t : Fin (n + 1) ↦ (n : ℝ) - 2 * (t : ℝ)) := by
  refine ⟨fun x ↦ ?_, fun _ _ ↦ one_ne_zero⟩
  classical
  let negSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j = false)
  let t : Fin (n + 1) :=
    ⟨negSet.card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩
  refine ⟨t, ?_⟩
  have hterm : ∀ j : Fin n,
      (1 : ℝ) * vertex x j = 1 - 2 * (if x j = false then (1 : ℝ) else 0) := by
    intro j
    cases hx : x j
    · simp [hx]; norm_num
    · simp [hx]
  simp only [dotProduct]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hcount : ∑ j : Fin n, (if x j = false then (1 : ℝ) else 0) = (negSet.card : ℝ) := by
    simp [negSet, Finset.sum_boole]
  rw [hcount]

end SkewCovers

end SignCube

/-! ### Bang's $\ell_\infty$ Plank Corollary and Concrete Witnesses -/

namespace Matrix

open scoped Matrix

/-- **Bang's $\ell_\infty$ plank corollary**: given a `κ × ι` real matrix `V` with unit-norm rows
(`∑ j, V i j ^ 2 = 1`), constants `0 ≤ θ` and `B` satisfying `θ * ∑ i, |V i j| ≤ B` for every
column `j`, and thresholds `μ : κ → ℝ`, there exists `y : ι → ℝ` with `|y j| ≤ B` for all `j`
and `θ ≤ |V i ⬝ᵥ y - μ i|` for all `i`. -/
theorem exists_linf_le_and_abs_dotProduct_sub_ge {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V : Matrix κ ι ℝ) {θ B : ℝ} (hθ : 0 ≤ θ)
    (hrow : ∀ i : κ, ∑ j : ι, V i j ^ 2 = 1)
    (hcol : ∀ j : ι, θ * ∑ i : κ, |V i j| ≤ B)
    (μ : κ → ℝ) :
    ∃ y : ι → ℝ, (∀ j : ι, |y j| ≤ B) ∧ ∀ i : κ, θ ≤ |V i ⬝ᵥ y - μ i| := by
  obtain ⟨ε, hε, hbang⟩ := exists_bangSign_mulVec_transpose_sub_ge V (fun _ : κ ↦ hθ) μ
  let y : ι → ℝ := fun j ↦ θ * ∑ i : κ, V i j * ε i
  refine ⟨y, fun j ↦ ?_, fun i ↦ ?_⟩
  · calc
      |y j| = |θ| * |∑ i : κ, V i j * ε i| := by dsimp [y]; rw [abs_mul]
      _ = θ * |∑ i : κ, V i j * ε i| := by rw [abs_of_nonneg hθ]
      _ ≤ θ * ∑ i : κ, |V i j * ε i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hθ
      _ = θ * ∑ i : κ, |V i j| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hεi : |ε i| = 1 := by rcases hε i with h1 | h1 <;> simp [h1]
        rw [abs_mul, hεi, mul_one]
      _ ≤ B := hcol j
  · have hmulVec : ((V * Vᵀ) *ᵥ fun r : κ ↦ θ * ε r) i = V i ⬝ᵥ y := by
      simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, y]
      calc
        ∑ r : κ, (∑ j : ι, V i j * V r j) * (θ * ε r)
          = ∑ r : κ, ∑ j : ι, V i j * (θ * (V r j * ε r)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ∑ j : ι, ∑ r : κ, V i j * (θ * (V r j * ε r)) := Finset.sum_comm
        _ = ∑ j : ι, V i j * (θ * ∑ r : κ, V r j * ε r) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hbi := hbang i
    rw [hrow i, one_mul, hmulVec] at hbi
    exact hbi

end Matrix

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace SignCube

section Witnesses

private lemma fin2_hadamard_isHyperplaneCover :
    IsHyperplaneCover (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1)
      (fun _ : Fin 2 ↦ 0) := by
  intro x
  cases hx0 : x 0 <;> cases hx1 : x 1
  · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [hx0, hx1]⟩
  · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [hx0, hx1]⟩
  · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [hx0, hx1]⟩
  · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [hx0, hx1]⟩

/-- Positive witness of an essential cover of $\{\pm 1\}^2$ by `2` hyperplanes (`x₀ + x₁ = 0`
and `x₀ - x₁ = 0`). -/
theorem exists_isEssentialCover_fin_two :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), IsEssentialCover v μ := by
  let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let μ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨v, μ, fin2_hadamard_isHyperplaneCover, fun j ↦ ⟨0, by simp [v]⟩, fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨fun j ↦ decide (j = 0), ?_, fun i' hi' ↦ ?_⟩
    · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
    · fin_cases i'
      · exact absurd rfl hi'
      · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
  · refine ⟨fun _ ↦ false, ?_, fun i' hi' ↦ ?_⟩
    · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
    · fin_cases i'
      · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
      · exact absurd rfl hi'

/-- Negative witness on $\{\pm 1\}^2$: a hyperplane family satisfying both `(E1)` (covering) and
`(E2)` (every coordinate appears) that fails `(E3)` (non-redundancy), hence is not essential. -/
theorem exists_not_isEssentialCover_fin_two :
    ∃ (v : Fin 3 → Fin 2 → ℝ) (μ : Fin 3 → ℝ),
      IsHyperplaneCover v μ ∧ (∀ j : Fin 2, ∃ i : Fin 3, v i j ≠ 0) ∧ ¬ IsEssentialCover v μ := by
  let v : Fin 3 → Fin 2 → ℝ := fun i j ↦
    if i = 0 then 1 else if i = 1 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else 0)
  let μ : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  refine ⟨v, μ, ?_, fun j ↦ ⟨0, by simp [v]⟩, fun h ↦ ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := fin2_hadamard_isHyperplaneCover x
    fin_cases i
    · exact ⟨0, by simpa [v, μ, dotProduct, Fin.sum_univ_two] using hi⟩
    · exact ⟨1, by simpa [v, μ, dotProduct, Fin.sum_univ_two] using hi⟩
  · obtain ⟨x, hx2, huniq⟩ := h.exists_unique_vertex 2
    rw [dotProduct, Fin.sum_univ_two] at hx2
    have hx0 : x 0 = true := by
      cases h0 : x 0
      · simp [v, μ, h0] at hx2; norm_num at hx2
      · rfl
    cases hx1b : x 1
    · exact huniq 0 (by decide) (by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1b])
    · exact huniq 1 (by decide) (by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1b])

/-- Positive witness of a `2`-hyperplane skew cover of $\{\pm 1\}^2$. -/
theorem exists_isSkewCover_fin_two :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), IsSkewCover v μ := by
  let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let μ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨v, μ, fin2_hadamard_isHyperplaneCover, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [v]

/-- Negative witness on $\{\pm 1\}^2$: the two coordinate hyperplanes `x₀ = 1` and `x₀ = -1`
cover $\{\pm 1\}^2$, yet fail the full-support requirement of a skew cover. -/
theorem exists_not_isSkewCover_fin_two :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ),
      IsHyperplaneCover v μ ∧ ¬ IsSkewCover v μ := by
  let v : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  refine ⟨v, μ, ?_, fun h ↦ h.entry_ne_zero 0 1 (by simp [v])⟩
  intro x
  cases hx0 : x 0
  · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0]⟩
  · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0]⟩

/-- No single hyperplane can skew-cover $\{\pm 1\}^3$, illustrating
`SignCube.card_le_two_mul_card_of_isSkewCover`. -/
theorem not_isSkewCover_fin_one_fin_three (v : Fin 1 → Fin 3 → ℝ) (μ : Fin 1 → ℝ) :
    ¬ IsSkewCover v μ := by
  intro h
  have hle := card_le_two_mul_card_of_isSkewCover h
  simp at hle

end Witnesses

end SignCube

namespace Matrix

open scoped Matrix

section Witnesses

/-- Non-vacuity witness for `Matrix.exists_linf_le_and_abs_dotProduct_sub_ge` on `Fin 2 × Fin 9`
with entries `±1/3`, `θ = 1/6 > 0`, and `B = 1/3`. -/
theorem exists_bang_linf_witness_fin2_fin9 :
    ∃ (V : Matrix (Fin 2) (Fin 9) ℝ) (θ B : ℝ),
      0 < θ ∧ B = 1 / 3 ∧
      (∀ i : Fin 2, ∑ j : Fin 9, V i j ^ 2 = 1) ∧
      (∀ j : Fin 9, θ * ∑ i : Fin 2, |V i j| ≤ B) ∧
      ∀ μ : Fin 2 → ℝ,
        ∃ y : Fin 9 → ℝ, (∀ j : Fin 9, |y j| ≤ B) ∧ ∀ i : Fin 2, θ ≤ |V i ⬝ᵥ y - μ i| := by
  let V : Matrix (Fin 2) (Fin 9) ℝ := Matrix.of fun i j ↦
    if i = 1 ∧ j.val % 2 = 1 then -(1 / 3 : ℝ) else (1 / 3 : ℝ)
  have hsq : ∀ i j, V i j ^ 2 = (1 / 9 : ℝ) := fun i j ↦ by
    dsimp [V]
    split_ifs <;> norm_num
  have hrow : ∀ i : Fin 2, ∑ j : Fin 9, V i j ^ 2 = 1 := fun i ↦ by
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hcol : ∀ j : Fin 9, (1 / 6 : ℝ) * ∑ i : Fin 2, |V i j| ≤ (1 / 3 : ℝ) := fun j ↦ by
    have habs : ∀ i : Fin 2, |V i j| = (1 / 3 : ℝ) := fun i ↦ by
      dsimp [V]
      split_ifs <;> norm_num
    simp only [habs, Fin.sum_univ_two]
    norm_num
  exact ⟨V, 1 / 6, 1 / 3, by norm_num, rfl, hrow, hcol,
    exists_linf_le_and_abs_dotProduct_sub_ge V (by norm_num) hrow hcol⟩

/-- Sharpness witness for `Matrix.exists_linf_le_and_abs_dotProduct_sub_ge`: the `2 × 2` identity
matrix has unit-norm rows, yet when the column $\ell_1$-bound `θ * ∑ i, |V i j| ≤ B` fails
(`θ = 1`, `B = 1/3`, `μ = 0`), no `y` with `‖y‖_∞ ≤ 1/3` satisfies `1 ≤ |V i ⬝ᵥ y - μ i|`. -/
theorem exists_not_bang_linf_sharpness_fin2 :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (θ B : ℝ) (μ : Fin 2 → ℝ),
      0 ≤ θ ∧ (∀ i : Fin 2, ∑ j : Fin 2, V i j ^ 2 = 1) ∧
      ¬ (∀ j : Fin 2, θ * ∑ i : Fin 2, |V i j| ≤ B) ∧
      ¬ ∃ y : Fin 2 → ℝ, (∀ j : Fin 2, |y j| ≤ B) ∧ ∀ i : Fin 2, θ ≤ |V i ⬝ᵥ y - μ i| := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ : Fin 2 → ℝ := 0
  refine ⟨V, 1, 1 / 3, μ, by norm_num, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [V]
  · intro h
    have h0 := h 0
    simp [V, Fin.sum_univ_two] at h0
    norm_num at h0
  · rintro ⟨y, hy, hsep⟩
    have hy0 : |y 0| ≤ 1 / 3 := hy 0
    have h0 : (1 : ℝ) ≤ |V 0 ⬝ᵥ y - μ 0| := hsep 0
    have hdot : V 0 ⬝ᵥ y - μ 0 = y 0 := by
      simp [V, μ, dotProduct, Fin.sum_univ_two]
    rw [hdot] at h0
    have h1 : |y 0| ≤ 1 / 3 := hy0
    linarith

end Witnesses

end Matrix
